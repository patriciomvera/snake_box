import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s30182 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033172022) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 8855464078357723643962) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167988804) (lf 7305541231908302716936) (lf 5167988804) (lf 5167988804)) (lf 3318163)) (node (node (lf 614411) (lf 810733701947621404) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 1026937270387376212) (lf 7449485359) (lf 7449485359)) (node (lf 8120901717) (lf 765688905285713932) (lf 8120901717) (lf 8120901717)) (lf 3293515)) (node (node (lf 12013723795) (lf 8486529189186280128556) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319124) (lf 1130500272888872972) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 125909316706469) (lf 8191102048734865047574) (lf 125909316706469) (lf 125909316706469)) (lf 94565113888779)) (node (node (lf 14966579351) (lf 1080966172666970166) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1130512369127571492) (lf 5033746499) (lf 5033746499)) (node (lf 16108085478) (lf 972878685991010346) (lf 16108085478) (lf 16108085478)) (lf 1117012563415990362))) (node (node (node (lf 1597573) (lf 123158187999296) (lf 1597573) (lf 1597573)) (node (lf 12416589961) (lf 8486457142587358347328) (lf 12416589961) (lf 12416589961)) (node (lf 6375989319) (lf 7305649318299359805448) (lf 6375989319) (lf 6375989319)) (lf 3293455)) (node (node (lf 112711552966797) (lf 8855446047466539712540) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 8855473103149164445786) (lf 16040583343) (lf 16040583343)) (node (lf 137453853434058) (lf 972878683977744396) (lf 137453853434058) (lf 137453853434058)) (lf 11543863340)) (node (node (lf 954862087519248530) (lf 7822257255745224917044) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576050203) (lf 1130514567077117972) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143526567) (lf 999881587628425238) (lf 131407143526567) (lf 131407143526567)) (lf 1116991672963498036)) (node (node (lf 123708011454621) (lf 1008922871206674486) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565911115702276) (lf 138001058709546) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6577340466) (lf 972874283515314224) (lf 6577340466) (lf 6577340466)) (lf 1117018061242564708))) (node (node (node (lf 4630585349) (lf 131955623329876) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 9150611986836148224064) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933395) (lf 7969849198544423469064) (lf 5704933395) (lf 5704933395)) (lf 3195173)) (node (node (lf 1302673) (lf 1008900880973873196) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 9150621013826612281444) (lf 16174686383) (lf 16174686383)) (node (lf 14967062686) (lf 792714901499101204) (lf 14967062686) (lf 14967062686)) (lf 15033524320)) (node (node (lf 85232590831888008332066826) (lf 9150503893848021368884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592311) (lf 1130534358420930582) (lf 4362592311) (lf 4362592311)) (node (lf 1621357445551800420) (lf 972865487422292000) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 1035930177937129530)) (node (node (lf 11476967587) (lf 1035953265466703926) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 138000521297968) (lf 1630279) (lf 1630279)) (node (lf 9224480056518695862450) (lf 7969876249829001691198) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 126454307012636))) (node (node (node (lf 1122439) (lf 131956831289446) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 1026932872340865100) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734747664404) (lf 6124985642184786214924) (lf 46734747664404) (lf 46734747664404)) (lf 3260721)) (node (node (lf 11879456909) (lf 8043735273822407524396) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 138001058430984) (lf 3959873587) (lf 3959873587)) (node (lf 7181492323) (lf 6494019607249497178132) (lf 7181492323) (lf 7181492323)) (lf 837755301926486044)) (node (node (lf 87971467526284) (lf 8486529193584326639668) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738289045536) (lf 1130494776672829472) (lf 35738289045536) (lf 35738289045536)) (node (lf 15906676909) (lf 101166210678822) (lf 15906676909) (lf 15906676909)) (lf 112159515033676)) (node (node (lf 99517413499043) (lf 864793390150582330) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829174317131) (lf 1130525565414785092) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056379) (lf 8781560015069509140550) (lf 2056379) (lf 2056379)) (lf 12080037940)))) (node (node (node (node (lf 286727) (lf 16107044918) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 9150620990736868098106) (lf 15503515811) (lf 15503515811)) (node (lf 13758980293) (lf 675614712641273864) (lf 13758980293) (lf 13758980293)) (lf 3260681)) (node (node (lf 1155085) (lf 1026906483658768412) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 9150621005030519259220) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930389) (lf 6272613637970259607564) (lf 136904298930389) (lf 136904298930389)) (lf 3228009)) (node (node (lf 29139004465171) (lf 1035922479409578028) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307680279) (lf 1130512367516958732) (lf 34638307680279) (lf 34638307680279)) (node (lf 1099004218327990436) (lf 972878684648833046) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1116987274916986924)) (node (node (lf 35736342749213) (lf 1008911876090232886) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 1130534359360454692) (lf 13624713411) (lf 13624713411)) (node (lf 16040902830) (lf 7453340383171314171946) (lf 16040902830) (lf 16040902830)) (lf 123154362876000))) (node (node (node (lf 1597575) (lf 131954281152576) (lf 1597575) (lf 1597575)) (node (lf 101166882275464) (lf 8412697187890150195264) (lf 101166882275464) (lf 101166882275464)) (node (lf 1974477) (lf 7305658325498614562824) (lf 1974477) (lf 1974477)) (lf 3277079)) (node (node (lf 7527046286980976582794) (lf 8855473069064303984668) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605713) (lf 9150666044325327929434) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510338139) (lf 7969849200743446724620) (lf 6510338139) (lf 6510338139)) (lf 1105974)) (node (node (lf 3691241495) (lf 7822284277342989189172) (lf 3691241495) (lf 3691241495)) (node (lf 34088820228122) (lf 1130491477466808342) (lf 34088820228122) (lf 34088820228122)) (node (lf 131407143297191) (lf 765702099425329178) (lf 131407143297191) (lf 131407143297191)) (lf 125351036895239)) (node (node (lf 1008911880453079196) (lf 1080980466318344246) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111747289283) (lf 1130514568553513002) (lf 117111747289283) (lf 117111747289283)) (node (lf 2007251) (lf 999903583229689918) (lf 2007251) (lf 2007251)) (lf 1117019160754192486))) (node (node (node (lf 10000343173) (lf 14630600794) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 1080969471202246720) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 7969885227341442498568) (lf 14698586323) (lf 14698586323)) (lf 3227943)) (node (node (lf 1302663) (lf 1116987273641377836) (lf 1302663) (lf 1302663)) (node (lf 16174686381) (lf 1080990361923174502) (lf 16174686381) (lf 16174686381)) (node (lf 53332622901280) (lf 909808493555564564) (lf 53332622901280) (lf 53332622901280)) (lf 15436144742)) (node (node (lf 18143888236565) (lf 954862084163272756) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228309039) (lf 138000118136858) (lf 4228309039) (lf 4228309039)) (node (lf 61030076801099) (lf 855785095276511268) (lf 61030076801099) (lf 61030076801099)) (lf 1080966174479351866)) (node (node (lf 12013887651) (lf 126450951569462) (lf 12013887651) (lf 12013887651)) (node (lf 1630405) (lf 138002266783818) (lf 1630405) (lf 1630405)) (node (lf 2007221) (lf 7969885257028256448574) (lf 2007221) (lf 2007221)) (lf 98967589650476))) (node (node (node (lf 1122313) (lf 136355548954736) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 9150621000632472748108) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098997070630109332) (lf 7010429357724455305228) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3277119)) (node (node (lf 1187977) (lf 954857686116761644) (lf 1187977) (lf 1187977)) (node (lf 12148170899) (lf 1130522262853320712) (lf 12148170899) (lf 12148170899)) (node (lf 15369789603) (lf 828759098391920660) (lf 15369789603) (lf 15369789603)) (lf 1035913685531148316)) (node (node (lf 4228128799) (lf 8855473082258443518004) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 1130507970812559392) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856929895) (lf 7453376409769309945894) (lf 62129856929895) (lf 62129856929895)) (lf 1117004867103031372)) (node (node (lf 11611185285) (lf 918836585679126586) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 138001997692998) (lf 58829979607107) (lf 58829979607107)) (node (lf 901214) (lf 8781650087062056714310) (lf 901214) (lf 901214)) (lf 119858847760436)))) (node (node (node (node (lf 286739) (lf 125356808634426) (lf 286739) (lf 286739)) (node (lf 12416508069) (lf 8265060184905422045248) (lf 12416508069) (lf 12416508069)) (node (lf 15906480325) (lf 7305586267904576503816) (lf 15906480325) (lf 15906480325)) (lf 3195149)) (node (node (lf 80999653353768227677749252) (lf 7527109337371195686940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8412724223781565628506) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 7010501415318493364236) (lf 1794139) (lf 1794139)) (lf 3342703)) (node (node (lf 117108525670547) (lf 1116987273641803820) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239925518358) (lf 1130485979774369812) (lf 30239925518358) (lf 30239925518358)) (node (lf 57731273482279) (lf 8191210135125922136086) (lf 57731273482279) (lf 57731273482279)) (lf 981883684142137396)) (node (node (lf 10625756950164884652048) (lf 1116998268757737526) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 1130507971215212582) (lf 15235342531) (lf 15235342531)) (node (lf 7584202800) (lf 8781505956480817807402) (lf 7584202800) (lf 7584202800)) (lf 1117015861950873696))) (node (node (node (lf 1335443) (lf 123158993305676) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 9150566950839874437184) (lf 58827026571307) (lf 58827026571307)) (node (lf 1974497) (lf 7305676339897124077576) (lf 1974497) (lf 1974497)) (lf 3244315)) (node (node (lf 385041) (lf 7822230229749414133804) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 9150612004428334268512) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510338079) (lf 999876090070286348) (lf 6510338079) (lf 6510338079)) (lf 12886040640)) (node (node (lf 10134634630) (lf 8486367063997741006900) (lf 10134634630) (lf 10134634630)) (node (lf 137451705688234) (lf 1130500273559961622) (lf 137451705688234) (lf 137451705688234)) (node (lf 1071983720075411622) (lf 792726996127137818) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9060565046)) (node (node (lf 2617548835) (lf 119853881704502) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 1130534359763107882) (lf 15369609413) (lf 15369609413)) (node (lf 2023635) (lf 108864000032838) (lf 2023635) (lf 2023635)) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 126458870415456) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 954875278302806092) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 8191264170624869285896) (lf 14698569875) (lf 14698569875)) (lf 3162411)) (node (node (lf 1187857) (lf 9150422824656682041388) (lf 1187857) (lf 1187857)) (node (lf 16174817457) (lf 1130480481410842632) (lf 16174817457) (lf 16174817457)) (node (lf 15101321433) (lf 7010483405318030360596) (lf 15101321433) (lf 15101321433)) (lf 16107233392)) (node (node (lf 17594132414476) (lf 8412697181293080428596) (lf 17594132414476) (lf 17594132414476)) (node (lf 864796144299262110) (lf 138001863180314) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 60480320979018) (lf 7969849213937586257956) (lf 60480320979018) (lf 60480320979018)) (lf 105562445267008)) (node (node (lf 29140078338083) (lf 136347495776310) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564253833) (lf 1130511271360757822) (lf 14564253833) (lf 14564253833)) (node (lf 8121024600) (lf 909831585313407038) (lf 8121024600) (lf 8121024600)) (lf 112161729380396))) (node (node (node (lf 145136138895364) (lf 8043555121041219354652) (lf 145136138895364) (lf 145136138895364)) (node (lf 1062946280693907620) (lf 8486484175180238897236) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376071251) (lf 7969660049559096819724) (lf 6376071251) (lf 6376071251)) (lf 3195205)) (node (node (lf 1543675923) (lf 8412697176895033917484) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1103463281961631756) (lf 1482805) (lf 1482805)) (node (lf 1876069) (lf 909828289731313684) (lf 1876069) (lf 1876069)) (lf 837764092583575559)) (node (node (lf 6375596059) (lf 864793387331960886) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272048) (lf 1130525562998865952) (lf 106115624272048) (lf 106115624272048)) (node (lf 7584211047) (lf 8781559997477323096102) (lf 7584211047) (lf 7584211047)) (lf 1026940570868416602)) (node (node (lf 15369281669) (lf 8855392020763685584954) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385788735498) (lf 1130534361910591562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3187075) (lf 1071967769371410506) (lf 3187075) (lf 3187075)) (lf 12080463924)))) (node (node (node (node (lf 1106053) (lf 136351925076026) (lf 1106053) (lf 1106053)) (node (lf 12416508041) (lf 9150503900445091135552) (lf 12416508041) (lf 12416508041)) (node (lf 1062962225558880396) (lf 855758700152045576) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3162383)) (node (node (lf 95118293082253) (lf 918820093004709916) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 9150593986731289870426) (lf 12819226795) (lf 12819226795)) (node (lf 51683154083914) (lf 7453250294686092181516) (lf 51683154083914) (lf 51683154083914)) (lf 136348770959367)) (node (node (lf 117110136348821) (lf 1008905279020384308) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 1130494775867523092) (lf 16711688377) (lf 16711688377)) (node (lf 61029808365607) (lf 8781541974282720559126) (lf 61029808365607) (lf 61029808365607)) (lf 1035926879670681652)) (node (node (lf 123705863954589) (lf 1035940071326974006) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 1130525563401519142) (lf 1613893) (lf 1613893)) (node (lf 132507124990128) (lf 855785096081817648) (lf 132507124990128) (lf 132507124990128)) (lf 125351439925259))) (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 8855446067257749012544) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429389968) (lf 7969786148149640167432) (lf 131956429389968) (lf 131956429389968)) (lf 3211553)) (node (node (lf 647215) (lf 8855247897879028072492) (lf 647215) (lf 647215)) (node (lf 11216124835161333661712) (lf 1080987063388291168) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 778319) (lf 7010438369321756573716) (lf 778319) (lf 778319)) (lf 14228185172)) (node (node (lf 50031738724379) (lf 8412634130898297126964) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 1130512368188047382) (lf 35738356244527) (lf 35738356244527)) (node (lf 62129454243941) (lf 104460584468506) (lf 62129454243941) (lf 62129454243941)) (lf 864793392365174842)) (node (node (lf 3422871587) (lf 1035951066443415606) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 1130512369932877872) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056371) (lf 118759604682840) (lf 2056371) (lf 2056371)) (lf 116558702215196))) (node (node (node (lf 73735) (lf 15301689444) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 8412724216084984234060) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 5534689831825006821388) (lf 48933972254741) (lf 48933972254741)) (lf 3309867)) (node (node (lf 2214731785) (lf 8486421102795223040044) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 1130493675550572552) (lf 1466419) (lf 1466419)) (node (lf 123709958062240) (lf 8781370836397368541204) (lf 123709958062240) (lf 123709958062240)) (lf 16644137080)) (node (node (lf 87971467526284) (lf 8412724202890844700724) (lf 87971467526284) (lf 87971467526284)) (node (lf 105565935485086) (lf 138003608223770) (lf 105565935485086) (lf 105565935485086)) (node (lf 16175177957) (lf 855785095410728998) (lf 16175177957) (lf 16175177957)) (lf 1026932871938015243)) (node (node (lf 10773348923200854310916) (lf 8043645209526441345082) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1777801) (lf 1130525565012131902) (lf 1777801) (lf 1777801)) (node (lf 136905708437688) (lf 999903577860980798) (lf 136905708437688) (lf 136905708437688)) (lf 125355869110316))) (node (node (node (lf 1138699) (lf 8855211860285916020764) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8486511196778003169364) (lf 1433647) (lf 1433647)) (node (lf 6376022039) (lf 675616911664529420) (lf 6376022039) (lf 6376022039)) (lf 3293511)) (node (node (lf 5570256915) (lf 9150566939844758159404) (lf 5570256915) (lf 5570256915)) (node (lf 3557064724) (lf 1130491476795719692) (lf 3557064724) (lf 3557064724)) (node (lf 57181383442500) (lf 855766396733440022) (lf 57181383442500) (lf 57181383442500)) (lf 981879286095626284)) (node (node (lf 10805829783) (lf 1008908577555300406) (lf 10805829783) (lf 10805829783)) (node (lf 106115221553312) (lf 1130496975964553252) (lf 106115221553312) (lf 106115221553312)) (node (lf 7449960527) (lf 8781650069469870669862) (lf 7449960527) (lf 7449960527)) (lf 119855827992666)) (node (node (lf 125906229436549) (lf 8486484160886587736122) (lf 125906229436549) (lf 125906229436549)) (node (lf 119860459298954) (lf 138004682096744) (lf 119860459298954) (lf 119860459298954)) (lf 3252619) (lf 12885426230))))) (node (node (node (node (node (lf 155653) (lf 15301640246) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 9150611983537613340730) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167988748) (lf 7969624018563054534664) (lf 5167988748) (lf 5167988748)) (lf 3178761)) (node (node (lf 1155211) (lf 8855247889082935050268) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 8855464092651374805076) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 792710503452590092) (lf 8120967257) (lf 8120967257)) (lf 3342667)) (node (node (lf 14161207443) (lf 1026915280154820652) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 138001058463756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 130307497435301) (lf 7453250300183650320406) (lf 130307497435301) (lf 130307497435301)) (lf 94567328989228)) (node (node (lf 14966841503) (lf 1116994970222805046) (lf 14966841503) (lf 14966841503)) (node (lf 5570650179) (lf 1130514568150859812) (lf 5570650179) (lf 5570650179)) (node (lf 131957436235950) (lf 999900283755282474) (lf 131957436235950) (lf 131957436235950)) (lf 1117012563684425818))) (node (node (node (lf 1138823) (lf 125357211287616) (lf 1138823) (lf 1138823)) (node (lf 101166882275492) (lf 954868681233039424) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731143) (lf 8191093033839028895752) (lf 7449731143) (lf 7449731143)) (lf 3326223)) (node (node (lf 6346382602072256233604) (lf 1026906484061798428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 9150621008329054142554) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 137453652033738) (lf 7231979437793722482700) (lf 137453652033738) (lf 137453652033738)) (lf 12080701492)) (node (node (lf 954862087049461892) (lf 8264979113515059462196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 32439015923739) (lf 1130525562193559572) (lf 32439015923739) (lf 32439015923739)) (node (lf 127008828350631) (lf 765699900402040858) (lf 127008828350631) (lf 127008828350631)) (lf 102263909990454)) (node (node (lf 123708011454609) (lf 1026937269984591926) (lf 123708011454609) (lf 123708011454609)) (node (lf 13758931139) (lf 1130507971483648042) (lf 13758931139) (lf 13758931139)) (node (lf 2023669) (lf 891817192172601406) (lf 2023669) (lf 2023669)) (lf 126453166194790))) (node (node (node (lf 2483134469) (lf 136353669906516) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 1035933474525855808) (lf 102815948431523) (lf 102815948431523)) (node (lf 745555) (lf 8191210127429340741640) (lf 745555) (lf 745555)) (lf 3227941)) (node (node (lf 1433745) (lf 1026915279751790636) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 1080989262411546724) (lf 132504104607919) (lf 132504104607919)) (node (lf 1843297) (lf 101165002080276) (lf 1843297) (lf 1843297)) (lf 15301927012)) (node (node (lf 85232590957989897477251082) (lf 8043735278220454035508) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592287) (lf 137999446966298) (lf 4362592287) (lf 4362592287)) (node (lf 1621361843598311524) (lf 999887085186564128) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 1035930178205564986)) (node (node (lf 12013838499) (lf 125351439925302) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 1130534360165761072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040053) (lf 8191237178713918963774) (lf 2040053) (lf 2040053)) (lf 10469851164))) (node (node (node (lf 1237127) (lf 136354877866086) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 8855464088253328293964) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530437) (lf 6272559594774731063308) (lf 119311307530437) (lf 119311307530437)) (lf 3309873)) (node (node (lf 1187981) (lf 8265096202707324796972) (lf 1187981) (lf 1187981)) (node (lf 3959840787) (lf 1130507969201946632) (lf 3959840787) (lf 3959840787)) (node (lf 7181459523) (lf 828755799856988180) (lf 7181459523) (lf 7181459523)) (lf 864776899690758172)) (node (node (lf 1302559) (lf 1026919678201331764) (lf 1302559) (lf 1302559)) (node (lf 4362584112) (lf 1130496975696117792) (lf 4362584112) (lf 4362584112)) (node (lf 15906480301) (lf 1071957877524906022) (lf 15906480301) (lf 15906480301)) (lf 1080976068271767563)) (node (node (lf 125905692565667) (lf 8855301948771138011194) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 1130534361507938372) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056429) (lf 972886378143219782) (lf 2056429) (lf 2056429)) (lf 105565196386356)))) (node (node (node (node (lf 548871) (lf 16643981366) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 1116994970223198266) (lf 15503581351) (lf 15503581351)) (node (lf 13758980237) (lf 6272568599774962565128) (lf 13758980237) (lf 13758980237)) (lf 3293449)) (node (node (lf 24740957921293) (lf 1035913683047727132) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468967) (lf 1080980466318524500) (lf 7449468967) (lf 7449468967)) (node (lf 16711885013) (lf 7010483400919983849484) (lf 16711885013) (lf 16711885013)) (lf 3309929)) (node (node (lf 29139004465157) (lf 8855473077860397006892) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307581975) (lf 1130514566540247052) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003074083391570215076) (lf 999900282413105174) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 98965375074356)) (node (node (lf 53330676293661) (lf 1026926274868150326) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 1130496976098770982) (lf 15235326147) (lf 15235326147)) (node (lf 1974385) (lf 7969849217236121141290) (lf 1974385) (lf 1974385)) (lf 123154631311456))) (node (node (node (lf 1204363) (lf 136352327729216) (lf 1204363) (lf 1204363)) (node (lf 101166882259080) (lf 8486484164185122619456) (lf 101166882259080) (lf 101166882259080)) (node (lf 1679505) (lf 7453232278088559411208) (lf 1679505) (lf 1679505)) (lf 3293463)) (node (node (lf 7527046286980775231620) (lf 1116978477548781596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 8486529217773582450784) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510338139) (lf 8191210129628363997196) (lf 6510338139) (lf 6510338139)) (lf 1138742)) (node (node (lf 10256632915856606773254) (lf 8043645206227906461748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 32438948806682) (lf 1130493676490096662) (lf 32438948806682) (lf 32438948806682)) (node (lf 135805189808295) (lf 792723697592205338) (lf 135805189808295) (lf 135805189808295)) (lf 125351036895243)) (node (node (lf 1008911880453079184) (lf 1008926169741606966) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 1130522265135022122) (lf 125907840311491) (lf 125907840311491)) (node (lf 2007219) (lf 104465953521726) (lf 2007219) (lf 2007219)) (lf 131950724382826))) (node (node (node (lf 13221568645) (lf 131956025983066) (lf 13221568645) (lf 13221568645)) (node (lf 837765199746654346) (lf 1116998268758081600) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916739) (lf 8191246156226359771144) (lf 14295916739) (lf 14295916739)) (lf 3260711)) (node (node (lf 1433735) (lf 7084387488397454164012) (lf 1433735) (lf 1433735)) (node (lf 132504104607917) (lf 1117019159479009382) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510329888) (lf 1071938082556821524) (lf 6510329888) (lf 6510329888)) (lf 15435874315)) (node (node (lf 18143888236557) (lf 8855392017465150701620) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 138000520839194) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61030076801067) (lf 7231979450987862016036) (lf 61030076801067) (lf 61030076801067)) (lf 1116994971498381370)) (node (node (lf 15235113123) (lf 1080990361923141686) (lf 15235113123) (lf 15235113123)) (node (lf 14564253893) (lf 138003206307928) (lf 14564253893) (lf 14564253893)) (node (lf 16712130791) (lf 8191246185913173721150) (lf 16712130791) (lf 16712130791)) (lf 11543167020))) (node (node (node (lf 1188959098322862084) (lf 6641602571436743295004) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390243469) (lf 1117004865827848268) (lf 97318390243469) (lf 97318390243469)) (node (lf 9002984002601856041108) (lf 7231790286609372577804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309887)) (node (node (lf 1319057) (lf 8855392013067104190508) (lf 1319057) (lf 1319057)) (node (lf 12550824099) (lf 1130525561388253192) (lf 12550824099) (lf 12550824099)) (node (lf 15504007363) (lf 7010555462912068419604) (lf 15504007363) (lf 15504007363)) (lf 85771235967004)) (node (node (lf 6375612447) (lf 1080962874132480052) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 1130511269347491872) (lf 106115691389089) (lf 106115691389089)) (node (lf 7584211051) (lf 7969885243834116915238) (lf 7584211051) (lf 7584211051)) (lf 1008922871206674439)) (node (node (lf 15369347237) (lf 8043735281518988918842) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 1130534361642156102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 901182) (lf 8191327257303536304202) (lf 901182) (lf 901182)) (lf 123157382692916)))) (node (node (node (node (lf 548883) (lf 126456320278586) (lf 548883) (lf 548883)) (node (lf 11208532105) (lf 8412634137495366893632) (lf 11208532105) (lf 11208532105)) (node (lf 13758931085) (lf 7453160220494521352200) (lf 13758931085) (lf 13758931085)) (lf 3244301)) (node (node (lf 81000833945388945089052676) (lf 8043618171436002656284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 8486511200076538052698) (lf 12819243183) (lf 12819243183)) (node (lf 52232909905947) (lf 7969741114352389636108) (lf 52232909905947) (lf 52232909905947)) (lf 3252619)) (node (node (lf 117110136283283) (lf 9150666019036560490540) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 137998641610772) (lf 12953526453) (lf 12953526453)) (node (lf 61029942616135) (lf 855766399552307222) (lf 61029942616135) (lf 61029942616135)) (lf 1008905281637974068)) (node (node (lf 87046201075363972919820304) (lf 954875276826345526) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 1130511269750145062) (lf 14161633475) (lf 14161633475)) (node (lf 16175194349) (lf 8781541985277836836906) (lf 16175194349) (lf 16175194349)) (lf 1117015860944044043))) (node (node (node (lf 1597587) (lf 125358016593996) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 8412724209487914467392) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843345) (lf 8191120055436793167880) (lf 1843345) (lf 1843345)) (lf 3277083)) (node (node (lf 647185) (lf 8412526040109193527340) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 1035951066711900256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376087631) (lf 675621309711040532) (lf 6376087631) (lf 6376087631)) (lf 13690830855)) (node (node (lf 10604437638) (lf 864790091615698996) (lf 10604437638) (lf 10604437638)) (node (lf 137451504287914) (lf 138001058545686) (lf 137451504287914) (lf 137451504287914)) (node (lf 1108012517094375590) (lf 855777391849848858) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9329000502)) (node (node (lf 2885984291) (lf 1080983764853276726) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 138001058758704) (lf 15369674949) (lf 15369674949)) (node (lf 2023603) (lf 1071965575314260038) (lf 2023603) (lf 2023603)) (lf 10469425180))) (node (node (node (lf 11074183301) (lf 15033253984) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 8855392030659290234956) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 8191327221019652587528) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195179)) (node (node (lf 1140957193) (lf 8043645201829859950636) (lf 1140957193) (lf 1140957193)) (node (lf 16174686353) (lf 1130485978969063432) (lf 16174686353) (lf 16174686353)) (node (lf 123710025179297) (lf 7305631310497920057364) (lf 123710025179297) (lf 123710025179297)) (lf 16107266160)) (node (node (lf 15944663597068) (lf 8486484157588052852788) (lf 15944663597068) (lf 15944663597068)) (node (lf 105565935583406) (lf 138001997414426) (lf 105565935583406) (lf 105565935583406)) (node (lf 60480320978986) (lf 7305676356389798494246) (lf 60480320978986) (lf 60480320978986)) (lf 1080969471201902599)) (node (node (lf 29140078338053) (lf 1117024657037197366) (lf 29140078338053) (lf 29140078338053)) (node (lf 1777861) (lf 1130512370872401982) (lf 1777861) (lf 1777861)) (node (lf 991336) (lf 8191327250706466537534) (lf 991336) (lf 991336)) (lf 116559775957036))) (node (node (node (lf 145136608681990) (lf 8412490002516081475612) (lf 145136608681990) (lf 145136608681990)) (node (lf 1062946280693907596) (lf 981901274113589332) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376071239) (lf 8191020978444014092300) (lf 6376071239) (lf 6376071239)) (lf 3162439)) (node (node (lf 1812111379) (lf 8486484153190006341676) (lf 1812111379) (lf 1812111379)) (node (lf 3557179428) (lf 1130484879725854732) (lf 3557179428) (lf 3557179428)) (node (lf 57731139264581) (lf 999900282278887444) (lf 57731139264581) (lf 57731139264581)) (lf 837764098019508268)) (node (node (lf 4228112407) (lf 918836583665713206) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272032) (lf 137999447556128) (lf 106115624272032) (lf 106115624272032)) (node (lf 7584211023) (lf 8191327237512327004198) (lf 7584211023) (lf 7584211023)) (lf 1026940571136852058)) (node (node (lf 99517413499013) (lf 9150539925943575281722) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 1130534362850115672) (lf 120410282221763) (lf 120410282221763)) (node (lf 3195139) (lf 8781650096957661364312) (lf 3195139) (lf 3195139)) (lf 131953475846196)))) (node (node (node (node (lf 1138821) (lf 112163071557696) (lf 1138821) (lf 1138821)) (node (lf 12416589989) (lf 8043735284817523802176) (lf 12416589989) (lf 12416589989)) (node (lf 5302214727) (lf 891787497707880456) (lf 5302214727) (lf 5302214727)) (lf 3211535)) (node (node (lf 112710479126669) (lf 8412670146501176623132) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 8486529214475047567450) (lf 16040452267) (lf 16040452267)) (node (lf 51683154083866) (lf 7010555458514021908492) (lf 51683154083866) (lf 51683154083866)) (lf 10470088732)) (node (node (lf 117110136283269) (lf 98963160481844) (lf 117110136283269) (lf 117110136283269)) (node (lf 136352328261812) (lf 1130500273425743892) (lf 136352328261812) (lf 136352328261812)) (node (lf 56631493189671) (lf 8191327228716233981974) (lf 56631493189671) (lf 56631493189671)) (lf 98965375500340)) (node (node (lf 123708011454623) (lf 112157300195382) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 137999850209318) (lf 55531042086981) (lf 55531042086981)) (node (lf 811091) (lf 972878686393663536) (lf 811091) (lf 811091)) (lf 125353654567012))) (node (node (node (lf 872488965) (lf 125358553464916) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 8486529200181396406336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 855785093397463048) (lf 1728595) (lf 1728595)) (lf 3244321)) (node (node (lf 81605370723245044590002182) (lf 918828887084285996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 1117015860944126048) (lf 11879702701) (lf 11879702701)) (node (lf 15034212570) (lf 738671705165348884) (lf 15034212570) (lf 15034212570)) (lf 14228217940)) (node (node (lf 50031738740763) (lf 8486421107193269551156) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592315) (lf 1130514567211335702) (lf 4362592315) (lf 4362592315)) (node (lf 66527500755045) (lf 122052770775066) (lf 66527500755045) (lf 66527500755045)) (lf 918836587893719098)) (node (node (lf 3422904355) (lf 123152416636982) (lf 3422904355) (lf 3422904355)) (node (lf 125907840311429) (lf 1130514568956166192) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859795) (lf 122058139566174) (lf 1859795) (lf 1859795)) (lf 119857237147676))) (node (node (node (lf 188423) (lf 131956697071716) (lf 188423) (lf 188423)) (node (lf 26391299309604) (lf 8855446073854818779212) (lf 26391299309604) (lf 26391299309604)) (node (lf 48384216547396) (lf 666609712409772044) (lf 48384216547396) (lf 48384216547396)) (lf 3178801)) (node (node (lf 3288473609) (lf 918828889097732140) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 1130494775062216712) (lf 3691421747) (lf 3691421747)) (node (lf 1859683) (lf 6272631656766815633428) (lf 1859683) (lf 1859683)) (lf 774704907143184412)) (node (node (lf 10738704532) (lf 1008905279691817012) (lf 10738704532) (lf 10738704532)) (node (lf 105015844126878) (lf 16845176858) (lf 105015844126878) (lf 105015844126878)) (node (lf 16175177933) (lf 891813892429758502) (lf 16175177933) (lf 16175177933)) (lf 1026932874555457612)) (node (node (lf 11611185315) (lf 8265006138411358617658) (lf 11611185315) (lf 11611185315)) (node (lf 118760544960648) (lf 138001460822078) (lf 118760544960648) (lf 118760544960648)) (node (lf 1121531563521802424) (lf 8781650082664010203198) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 126455380754476))) (node (node (node (lf 106507) (lf 810733698457960476) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1008922871877861460) (lf 3288719403) (lf 3288719403)) (node (lf 6375923735) (lf 7969669056758351577100) (lf 6375923735) (lf 6375923735)) (lf 3195211)) (node (node (lf 10134659219) (lf 1008900881645305900) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 1130493675819008012) (lf 99517816152213) (lf 99517816152213)) (node (lf 57181383442468) (lf 999881586956779542) (lf 57181383442468) (lf 57181383442468)) (lf 1008900880973791239)) (node (node (lf 12819112095) (lf 1026922976333217846) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1130500274499485732) (lf 1597507) (lf 1597507)) (node (lf 7449960495) (lf 7010555475006696325162) (lf 7449960495) (lf 7449960495)) (lf 119856096428122)) (node (node (lf 8412526040113556504708) (lf 981886980462428218) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119860392116362) (lf 5460866824533992112136) (lf 119860392116362) (lf 119860392116362)) (lf 3260675) (lf 13690830902))))) (node (node (node (node (node (lf 286725) (lf 15435874358) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 1035930175990972474) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336164282380) (lf 8190984947447971807240) (lf 42336164282380) (lf 42336164282380)) (lf 3211529)) (node (node (lf 1400971) (lf 954848888547098652) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 9150611997831264501844) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 855760899175301132) (lf 66526963769429) (lf 66526963769429)) (lf 3318163)) (node (node (lf 945853788350218387) (lf 8855464070661142249516) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1098979476296204436) (lf 1130507969470382092) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1099008066820260036) (lf 855785094336987158) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1080958477897957420)) (node (node (lf 999903581619609750) (lf 954868679756480566) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 6644392003) (lf 1130525563267301412) (lf 6644392003) (lf 6644392003)) (node (lf 16108085422) (lf 7231979454286396899370) (lf 16108085422) (lf 16108085422)) (lf 1026943869671735392))) (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 8855392024062220468288) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449862223) (lf 6272640657369000624136) (lf 7449862223) (lf 7449862223)) (lf 3162391)) (node (node (lf 7526974222789667537028) (lf 8855464061865049227292) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 1080983764853407834) (lf 1450033) (lf 1450033)) (node (lf 1126021967331868874) (lf 7305766414088694906892) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 12080021515)) (node (node (lf 954862087519248516) (lf 8486340042399976734772) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34088820293674) (lf 1130534358286712852) (lf 34088820293674) (lf 34088820293674)) (node (lf 135805726941383) (lf 855771894291628058) (lf 135805726941383) (lf 135805726941383)) (lf 105562444922934)) (node (node (lf 864779649745649808) (lf 1035944469373550646) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14295802051) (lf 1130511270018580522) (lf 14295802051) (lf 14295802051)) (node (lf 2056437) (lf 909831590682116158) (lf 2056437) (lf 2056437)) (lf 1080990363466727526))) (node (node (node (lf 4630814725) (lf 123159932829786) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649251) (lf 8855473088855513284672) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107586627) (lf 8781505937789120135176) (lf 6107586627) (lf 6107586627)) (lf 3162407)) (node (node (lf 1302667) (lf 94565113970732) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 1117018059967381604) (lf 12953460909) (lf 12953460909)) (node (lf 53332690018337) (lf 855765297221812244) (lf 53332690018337) (lf 53332690018337)) (lf 15301640203)) (node (node (lf 85232590957989897410068490) (lf 8265096207105371308084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 137999715434522) (lf 34638576148527) (lf 34638576148527)) (node (lf 1621361844068098150) (lf 7010528450110397169700) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 102263641948218)) (node (node (lf 15235063971) (lf 1080989262411497526) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 138001461477438) (lf 15503777987) (lf 15503777987)) (node (lf 2007269) (lf 8781532989073698357310) (lf 2007269) (lf 2007269)) (lf 131951865233436))) (node (node (node (lf 1368199) (lf 16107044970) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 9150611993433217990732) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307530389) (lf 6493920523659648335884) (lf 119311307530389) (lf 119311307530389)) (lf 3211583)) (node (node (lf 10805715081) (lf 8412670155297269645356) (lf 10805715081) (lf 10805715081)) (node (lf 12550840499) (lf 1130512367248523272) (lf 12550840499) (lf 12550840499)) (node (lf 15504023779) (lf 7010528441314304147476) (lf 15504023779) (lf 15504023779)) (lf 954848892238331932)) (node (node (lf 2214846491) (lf 8855464075059188760628) (lf 2214846491) (lf 2214846491)) (node (lf 4362584096) (lf 1130500274231050272) (lf 4362584096) (lf 4362584096)) (node (lf 1080994217999302828) (lf 7969849215037097885734) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1080976070084001868)) (node (node (lf 125906229436579) (lf 9150449853951027707962) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 1130514570432561222) (lf 58829979623499) (lf 58829979623499)) (node (lf 16779215084) (lf 8781623065464292442182) (lf 16779215084) (lf 16779215084)) (lf 112162266251316)))) (node (node (node (node (lf 286731) (lf 105565599039546) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 9150666026733141884986) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 7010438362724686807048) (lf 112713566560397) (lf 112713566560397)) (lf 3326217)) (node (node (lf 42333143932933) (lf 85769020948508) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449600047) (lf 1117009263874359380) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 7453205258689818394636) (lf 16711950553) (lf 16711950553)) (lf 3342697)) (node (node (lf 46732801187861) (lf 9150620983040286703660) (lf 46732801187861) (lf 46732801187861)) (node (lf 34088551858214) (lf 1130525561656688652) (lf 34088551858214) (lf 34088551858214)) (node (lf 1099008066820014244) (lf 7305766419586253045782) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 864790093830291508)) (node (node (lf 53330676293649) (lf 1035933474257109046) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 1130500274633703462) (lf 13624729795) (lf 13624729795)) (node (lf 62129856913457) (lf 8191210146121038413866) (lf 62129856913457) (lf 62129856913457)) (lf 1080987065200279648))) (node (node (node (lf 1335435) (lf 116561923440716) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 981890278997311552) (lf 1400875) (lf 1400875)) (node (lf 16175079629) (lf 8781397851398063046664) (lf 16175079629) (lf 16175079629)) (lf 3162395)) (node (node (lf 139271) (lf 810742494550982700) (lf 139271) (lf 139271)) (node (lf 62125695672337) (lf 1026943867457142880) (lf 62125695672337) (lf 62125695672337)) (node (lf 794719) (lf 8191327223218675843084) (lf 794719) (lf 794719)) (lf 12483387450)) (node (node (lf 86871553228934) (lf 8265006135112823734324) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998078634) (lf 1130494776001740822) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1108016365720846534) (lf 765703198936973338) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 126452897726518)) (node (node (lf 1008911880453062800) (lf 1026940568519524406) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182403) (lf 1130525563669954602) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056439) (lf 1071961177267748926) (lf 2056439) (lf 2056439)) (lf 136348770959466))) (node (node (node (lf 10000375941) (lf 136354072559706) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 8265096220299510841420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916691) (lf 8781541966586139164680) (lf 14295916691) (lf 14295916691)) (lf 3309863)) (node (node (lf 1433759) (lf 8043618180232095678508) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 9150666050922397696102) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332622901280) (lf 6125039689778361270292) (lf 53332622901280) (lf 53332622901280)) (lf 15436177510)) (node (node (lf 15944730714125) (lf 9150539922645040398388) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 16845832218) (lf 106115691405487) (lf 106115691405487)) (node (lf 61030076604459) (lf 7305766427282834440228) (lf 61030076604459) (lf 61030076604459)) (lf 981890277923356679)) (node (node (lf 8338730055520019054755) (lf 1117019159478976566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1777863) (lf 138003608961118) (lf 1777863) (lf 1777863)) (node (lf 16645021926) (lf 891817186803892286) (lf 16645021926) (lf 16645021926)) (lf 102266124582956))) (node (node (node (lf 1188959098322862084) (lf 7527046286976412385308) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739076749) (lf 9150666036628746534988) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098995421161226388) (lf 7305577262904345001996) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3350935)) (node (node (lf 1450129) (lf 9150539918246993887276) (lf 1450129) (lf 1450129)) (node (lf 12550824083) (lf 137997836943368) (lf 12550824083) (lf 12550824083)) (node (lf 15504007331) (lf 7453277320681902964756) (lf 15504007331) (lf 15504007331)) (lf 1080949681804935196)) (node (node (lf 2080595991) (lf 1116991671688314932) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 1130512368859136032) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929871) (lf 8191246172719034187814) (lf 62129856929871) (lf 62129856929871)) (lf 1008922871206674443)) (node (node (lf 12148056197) (lf 8412670162993851039802) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 1130525565817438282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 770110) (lf 972888577166475338) (lf 770110) (lf 770110)) (lf 125356405981236)))) (node (node (node (node (lf 548899) (lf 12483117114) (lf 548899) (lf 548899)) (node (lf 12416589991) (lf 8486421113790339317824) (lf 12416589991) (lf 12416589991)) (node (lf 15906480269) (lf 8191029983444245594120) (lf 15906480269) (lf 15906480269)) (lf 3260685)) (node (node (lf 81000834017446539126980612) (lf 837755299711893532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 1008926170412744794) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 6494019602851450667020) (lf 52232909840411) (lf 52232909840411)) (lf 3187075)) (node (node (lf 99516339626117) (lf 918833285130797108) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184565) (lf 1130491477332590612) (lf 136902151184565) (lf 136902151184565)) (node (lf 61029942616103) (lf 8191246163922941165590) (lf 61029942616103) (lf 61029942616103)) (lf 1008905281906409524)) (node (node (lf 10625756967207516225552) (lf 1008918473160097846) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 1130512369261789222) (lf 15235375299) (lf 15235375299)) (node (lf 16175194289) (lf 8191327239711350259754) (lf 16175194289) (lf 16175194289)) (lf 1035953267681312868))) (node (node (node (lf 1597603) (lf 136353133035596) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 8486511185782886891584) (lf 58827831894059) (lf 58827831894059)) (node (lf 1974417) (lf 7010555456314998652936) (lf 1974417) (lf 1974417)) (lf 3293467)) (node (node (lf 647175) (lf 8486313016404165951532) (lf 647175) (lf 647175)) (node (lf 91882494649641645491191824) (lf 8855473106447699329120) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 778331) (lf 5903633724897170210836) (lf 778331) (lf 778331)) (lf 13691314252)) (node (node (lf 32437539397651) (lf 7822338320538517733428) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 1130507970141470742) (lf 1564735) (lf 1564735)) (node (lf 1108016365720617126) (lf 891817184522125338) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 131950724382774)) (node (node (lf 6644080675) (lf 1117012562409111606) (lf 6644080675) (lf 6644080675)) (node (lf 14295801989) (lf 1130507971886301232) (lf 14295801989) (lf 14295801989)) (node (lf 2056419) (lf 999910180299456586) (lf 2056419) (lf 2056419)) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 9150539935839179931724) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 972852293282758664) (lf 1744981) (lf 1744981)) (lf 3244331)) (node (node (lf 2214731789) (lf 864785693569187884) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607889) (lf 137997836304392) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101321377) (lf 7453205263087864905748) (lf 15101321377) (lf 15101321377)) (lf 16644104312)) (node (node (lf 17594132365324) (lf 8855419039062914973748) (lf 17594132365324) (lf 17594132365324)) (node (lf 105565935583390) (lf 138002265882650) (lf 105565935583390) (lf 105565935583390)) (node (lf 60480320782378) (lf 7453250308979743342630) (lf 60480320782378) (lf 60480320782378)) (lf 1116998270033264704)) (node (node (lf 55528894341157) (lf 7527136375461634375738) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613961) (lf 1130514569895690302) (lf 1613961) (lf 1613961)) (node (lf 991320) (lf 972881980096708670) (lf 991320) (lf 991320)) (lf 119858310889516))) (node (node (node (lf 1122437) (lf 8486276978811053899804) (lf 1122437) (lf 1122437)) (node (lf 1062944631225090188) (lf 8855419056655101018196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376071191) (lf 666609717644263436) (lf 6376071191) (lf 6376071191)) (lf 3211591)) (node (node (lf 1812127763) (lf 981879283881033772) (lf 1812127763) (lf 1812127763)) (node (lf 3557179412) (lf 1130485979237498892) (lf 3557179412) (lf 3557179412)) (node (lf 57731139264549) (lf 101165002719252) (lf 57731139264549) (lf 57731139264549)) (lf 864785695783780396)) (node (node (lf 6375596055) (lf 954865381221548086) (lf 6375596055) (lf 6375596055)) (node (lf 106115624206496) (lf 1130534359092019232) (lf 106115624206496) (lf 106115624206496)) (node (lf 7449960551) (lf 972868785957175334) (lf 7449960551) (lf 7449960551)) (lf 1035947770123173978)) (node (node (lf 125906229502117) (lf 8265123232001670463546) (lf 125906229502117) (lf 125906229502117)) (node (lf 981896882577490058) (lf 138003608305758) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3219847) (lf 1071975465952804952) (lf 3219847) (lf 3219847)) (lf 136351522422836)))) (node (node (node (node (lf 1204357) (lf 116561118134336) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 8265096213702441074752) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 999873890375385096) (lf 6375989323) (lf 6375989323)) (lf 3244303)) (node (node (lf 95118293049477) (lf 954848890023739420) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 9150612001129799385178) (lf 12819226791) (lf 12819226791)) (node (lf 50033282596890) (lf 7969786150348663422988) (lf 50033282596890) (lf 50033282596890)) (lf 10470121500)) (node (node (lf 810733704834072708) (lf 1080962874132054068) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 1130507970007253012) (lf 1531963) (lf 1531963)) (node (lf 61029808136231) (lf 972859989864153110) (lf 61029808136231) (lf 61029808136231)) (lf 1080962875676033076)) (node (node (lf 106113677893777) (lf 1080976068271767606) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953868503918561476612) (lf 1130534359494672422) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 811059) (lf 7969849220534656024624) (lf 811059) (lf 811059)) (lf 1080989262411497483))) (node (node (node (lf 1409359877) (lf 126458065109076) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 1026926275271098432) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 696403) (lf 7305766411889671651336) (lf 696403) (lf 696403)) (lf 3277089)) (node (node (lf 1187979) (lf 954857684640120876) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 9150666047623862812768) (lf 132503030849709) (lf 132503030849709)) (node (lf 123160269373598) (lf 747678904554307604) (lf 123160269373598) (lf 123160269373598)) (lf 14630871130)) (node (node (lf 50031738707987) (lf 918833287144243252) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211759) (lf 1130525562327777302) (lf 35738356211759) (lf 35738356211759)) (node (lf 66528037642343) (lf 7969849211738563002400) (lf 66528037642343) (lf 66528037642343)) (lf 981886982408585274)) (node (node (lf 6644129827) (lf 1080987063388209206) (lf 6644129827) (lf 6644129827)) (node (lf 125908377182341) (lf 1130522265537675312) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859763) (lf 1071978769453793374) (lf 1859763) (lf 1859763)) (lf 123155772080156))) (node (node (node (lf 319495) (lf 136354743648356) (lf 319495) (lf 319495)) (node (lf 26391299309580) (lf 9150593979034708475980) (lf 26391299309580) (lf 26391299309580)) (node (lf 48384216547348) (lf 5903624713299868942348) (lf 48384216547348) (lf 48384216547348)) (lf 3211569)) (node (node (lf 3288604689) (lf 8855355984270085161004) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 1130496974085505032) (lf 3959857203) (lf 3959857203)) (node (lf 6913040483) (lf 7453223277486374420500) (lf 6913040483) (lf 6913040483)) (lf 810733704162213916)) (node (node (lf 10738704524) (lf 8855446060660679245876) (lf 10738704524) (lf 10738704524)) (node (lf 1581121) (lf 138004682096666) (lf 1581121) (lf 1581121)) (node (lf 16175177901) (lf 909828290939273254) (lf 16175177901) (lf 16175177901)) (lf 1035940073810214988)) (node (node (lf 12148056227) (lf 8412580091001303466042) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 1130534361105285182) (lf 1663051) (lf 1663051)) (node (lf 136905573990584) (lf 1071961172301643838) (lf 136905573990584) (lf 136905573990584)) (lf 11543593004))) (node (node (node (lf 221195) (lf 7822230220953321111580) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 8855446078252865290324) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 738667307118837772) (lf 1777753) (lf 1777753)) (lf 3244363)) (node (node (lf 12013707411) (lf 8855446056262632734764) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 1130494775330652172) (lf 101716973625493) (lf 101716973625493)) (node (lf 55531914428452) (lf 8191075027137100775446) (lf 55531914428452) (lf 55531914428452)) (lf 1008900880973791243)) (node (node (lf 14966595743) (lf 1035930175722176566) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 138001058660388) (lf 4765294659) (lf 4765294659)) (node (lf 110620845065368920025317422) (lf 7453277332776530870314) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080983764853276683)) (node (node (lf 1368103) (lf 8855419042361449857082) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 5534653800828964536328) (lf 1679437) (lf 1679437)) (lf 3285391) (lf 14227767350))))) (node (node (node (node (node (lf 548869) (lf 868406) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 8855473085556978401338) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167939596) (lf 8191020976244990836744) (lf 5167939596) (lf 5167939596)) (lf 3227913)) (node (node (lf 1663115) (lf 981870486713974812) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1035944469642133588) (lf 7449468971) (lf 7449468971)) (node (lf 15101272277) (lf 909804095509053452) (lf 15101272277) (lf 15101272277)) (lf 3211625)) (node (node (lf 1220629) (lf 9150611975841031946284) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 1130511268005314572) (lf 34638307680295) (lf 34638307680295)) (node (lf 1099008066820260004) (lf 909828289865531414) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116987273641295879)) (node (node (lf 1318945) (lf 981890277923356726) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 137999715991588) (lf 13356277955) (lf 13356277955)) (node (lf 131957436235950) (lf 7305766430581369323562) (lf 131957436235950) (lf 131957436235950)) (lf 1035951068926492768))) (node (node (node (lf 1335431) (lf 12885770304) (lf 1335431) (lf 1335431)) (node (lf 101166211170440) (lf 8265123235300205346880) (lf 101166211170440) (lf 101166211170440)) (node (lf 1843405) (lf 7010510420318724866056) (lf 1843405) (lf 1843405)) (lf 3227927)) (node (node (lf 7527046280383705464964) (lf 1035913683316555804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 1117012562409242714) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826911) (lf 7453340366678639755276) (lf 1826911) (lf 1826911)) (lf 12080734260)) (node (node (lf 1237015) (lf 8855274923874838855732) (lf 1237015) (lf 1237015)) (node (lf 34088820293658) (lf 137998775828502) (lf 34088820293658) (lf 34088820293658)) (node (lf 135805726941351) (lf 909815090625380378) (lf 135805726941351) (lf 135805726941351)) (lf 116557561364534)) (node (node (lf 1008894837821505680) (lf 116555346772022) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369543875) (lf 1130512369530224682) (lf 15369543875) (lf 15369543875)) (node (lf 2007267) (lf 972881985465417790) (lf 2007267) (lf 2007267)) (lf 1080990363735162982))) (node (node (node (lf 9463472261) (lf 125358956118106) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 9150620994035402981440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107586579) (lf 7453376393276635529224) (lf 6107586579) (lf 6107586579)) (lf 3211559)) (node (node (lf 1433739) (lf 1080958476085542956) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 9150666049822886068324) (lf 11879686289) (lf 11879686289)) (node (lf 6510329944) (lf 891794094777647124) (lf 6510329944) (lf 6510329944)) (lf 15301959780)) (node (node (lf 1286173) (lf 8412670159695316156468) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 137999849668634) (lf 4228341815) (lf 4228341815)) (node (lf 1621361844068098148) (lf 7010555471708161441828) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 102263910383674)) (node (node (lf 11476983971) (lf 1117018059967332406) (lf 11476983971) (lf 11476983971)) (node (lf 126457193447558) (lf 138001998348358) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007253) (lf 7453376422963449479230) (lf 2007253) (lf 2007253)) (lf 136349911810076))) (node (node (node (lf 1630343) (lf 16643981418) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 8855473095452583051340) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070630109380) (lf 828743704692031500) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244351)) (node (node (lf 11879456905) (lf 8486457131592242069548) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 1130514566271811592) (lf 12148170915) (lf 12148170915)) (node (lf 15369789635) (lf 7453250299084138692628) (lf 15369789635) (lf 15369789635)) (lf 1026906486276390940)) (node (node (lf 2214846487) (lf 1035926877456089140) (lf 2214846487) (lf 2214846487)) (node (lf 4362469408) (lf 138001058627616) (lf 4362469408) (lf 4362469408)) (node (lf 1957999) (lf 8191210143922015158310) (lf 1957999) (lf 1957999)) (lf 1117004866834595916)) (node (node (lf 12148121765) (lf 8043699252721969889338) (lf 12148121765) (lf 12148121765)) (node (lf 58829979639883) (lf 1130525565549002822) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449862207) (lf 999907975907491910) (lf 7449862207) (lf 7449862207)) (lf 116560312827956)))) (node (node (node (node (lf 548875) (lf 123157785346106) (lf 548875) (lf 548875)) (node (lf 11879637157) (lf 8043699256020504772672) (lf 11879637157) (lf 11879637157)) (node (lf 130305886871693) (lf 7231799291609604079624) (lf 130305886871693) (lf 130305886871693)) (lf 3178765)) (node (node (lf 42334217805837) (lf 1080949679992520732) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 9150666041026793046100) (lf 11879702699) (lf 11879702699)) (node (lf 136354476007636) (lf 7969714092754625363980) (lf 136354476007636) (lf 136354476007636)) (lf 3285391)) (node (node (lf 99516339626131) (lf 1080958476085968940) (lf 99516339626131) (lf 99516339626131)) (node (lf 34088551858198) (lf 1130534357749841932) (lf 34088551858198) (lf 34088551858198)) (node (lf 1892455) (lf 7969849206241004863510) (lf 1892455) (lf 1892455)) (lf 918833289358835764)) (node (node (lf 10625612834976808796176) (lf 105560230330422) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 138001058676774) (lf 14161600707) (lf 14161600707)) (node (lf 7584202856) (lf 855777394668585002) (lf 7584202856) (lf 7584202856)) (lf 1117015860944044039))) (node (node (node (lf 1597579) (lf 119860458373196) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 8855419045659984740416) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174915729) (lf 7010528434717234380808) (lf 16174915729) (lf 16174915729)) (lf 3195163)) (node (node (lf 253969) (lf 7527082324569524437036) (lf 253969) (lf 253969)) (node (lf 62126769446929) (lf 8855464099248444571744) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510338127) (lf 972854492306014220) (lf 6510338127) (lf 6510338127)) (lf 12886007872)) (node (node (lf 86871553228934) (lf 8412580087702768582708) (lf 86871553228934) (lf 86871553228934)) (node (lf 137451705688242) (lf 1130496975025029142) (lf 137451705688242) (lf 137451705688242)) (node (lf 1108016365720846502) (lf 855775192826560538) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 126453166161974)) (node (node (lf 1335331) (lf 1035947767908483126) (lf 1335331) (lf 1335331)) (node (lf 14295867589) (lf 138000118644778) (lf 14295867589) (lf 14295867589)) (node (lf 2023651) (lf 999907981276201030) (lf 2023651) (lf 2023651)) (lf 1117024658312331376))) (node (node (node (lf 11074117765) (lf 125359358771296) (lf 11074117765) (lf 11074117765)) (node (lf 837765199679471754) (lf 8412670172889455689804) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698569923) (lf 7969903241739952013320) (lf 14698569923) (lf 14698569923)) (lf 3326247)) (node (node (lf 783713206245867654) (lf 837764095804915756) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 12953460881) (lf 1117024657037197418) (lf 12953460881) (lf 12953460881)) (node (lf 6510280736) (lf 6272613642368306118676) (lf 6510280736) (lf 6510280736)) (lf 1138794)) (node (node (lf 18143888187405) (lf 8265123228703135580212) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405471) (lf 138001460477978) (lf 106115691405471) (lf 106115691405471)) (node (lf 58830516477995) (lf 7453340379872779288612) (lf 58830516477995) (lf 58830516477995)) (lf 1035933476740448320)) (node (node (lf 1351717) (lf 131948912394294) (lf 1351717) (lf 1351717)) (node (lf 1630345) (lf 138004682702958) (lf 1630345) (lf 1630345)) (node (lf 2039929) (lf 7969903271426765963326) (lf 2039929) (lf 2039929)) (lf 105564659515436))) (node (node (node (lf 1188959098322862084) (lf 7822194192156302082076) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 792728653582860428) (lf 8265123246295321624660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070629994644) (lf 7453151215494289850380) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178821)) (node (node (lf 1204243) (lf 8265123224305089069100) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 1130534357481406472) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1035953273856082082) (lf 855785094202769428) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 810742500255236140)) (node (node (lf 4228112411) (lf 9150666023434607001652) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 1130514567882424352) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856929839) (lf 909818391173873702) (lf 62129856929839) (lf 62129856929839)) (lf 1117009264881107028)) (node (node (lf 15369412773) (lf 8486457139288823463994) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385855918090) (lf 138002266128458) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3162371) (lf 8781650089261079969866) (lf 3162371) (lf 3162371)) (lf 126455917625396)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131953878499386) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 918839884214009920) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 8781325793804024987656) (lf 130305886822541) (lf 130305886822541)) (lf 3293453)) (node (node (lf 81000834017453136398098442) (lf 8043645193033766928412) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 8855446081551400173658) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 7010528436916257636364) (lf 50033349713947) (lf 50033349713947)) (lf 3219847)) (node (node (lf 117108525670533) (lf 954862082686631988) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 1130493676355878932) (lf 16711622837) (lf 16711622837)) (node (lf 57731273252903) (lf 891795196571336726) (lf 57731273252903) (lf 57731273252903)) (lf 1026919680415924276)) (node (node (lf 106113677910173) (lf 1026932871938015286) (lf 106113677910173) (lf 106113677910173)) (node (lf 8338874188302428700867) (lf 1130514568285077542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177905) (lf 972870984980430890) (lf 16175177905) (lf 16175177905)) (lf 125353386131556))) (node (node (node (lf 7158066364012550996100) (lf 119860995244116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 1008911876761583680) (lf 58827831861283) (lf 58827831861283)) (node (lf 16175079569) (lf 7305703361494888349704) (lf 16175079569) (lf 16175079569)) (lf 3178785)) (node (node (lf 647199) (lf 810742498040643628) (lf 647199) (lf 647199)) (node (lf 11216124835161333678096) (lf 9150621011627589025888) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376087631) (lf 6272568606372032331796) (lf 6376087631) (lf 6376087631)) (lf 13691347020)) (node (node (lf 50029725442067) (lf 8265060178308352278580) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 1130511268676403222) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870067985174806694) (lf 999903577189629978) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 136348770959414)) (node (node (lf 2886000675) (lf 1026943867054456886) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 1130511270421233712) (lf 15369543813) (lf 15369543813)) (node (lf 2056403) (lf 999917876880851032) (lf 2056403) (lf 2056403)) (lf 112160655638556))) (node (node (node (lf 13221798021) (lf 136354475212896) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 8265123241897275113548) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369477) (lf 999873891047030792) (lf 48933972369477) (lf 48933972369477)) (lf 3260715)) (node (node (lf 3288473613) (lf 9150449846254446313516) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827497320592) (lf 1130491476527284232) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101272225) (lf 720657311219318804) (lf 15101272225) (lf 15101272225)) (lf 16643981323)) (node (node (lf 88521223348365) (lf 9150566944242804670516) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299262110) (lf 138003205521434) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 58830449360938) (lf 8781415882289246978086) (lf 58830449360938) (lf 58830449360938)) (lf 1026932874287022156)) (node (node (lf 10773132750418740527108) (lf 7822284280641524072506) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564237449) (lf 1130522266477199422) (lf 14564237449) (lf 14564237449)) (node (lf 136905708437720) (lf 8781623061066245931070) (lf 136905708437720) (lf 136905708437720)) (lf 123156845821996))) (node (node (node (lf 1187977) (lf 774704904928591900) (lf 1187977) (lf 1187977)) (node (lf 1062946280693858444) (lf 9150566961834990714964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973270551) (lf 8781316788803793485836) (lf 5973270551) (lf 5973270551)) (lf 3227975)) (node (node (lf 3422773267) (lf 8855419034664868462636) (lf 3422773267) (lf 3422773267)) (node (lf 29140413874196) (lf 137998104739852) (lf 29140413874196) (lf 29140413874196)) (node (lf 57731139018789) (lf 765694402843852822) (lf 57731139018789) (lf 57731139018789)) (lf 981879282806915079)) (node (node (lf 6375858207) (lf 981886979388424246) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 1130494776941264932) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030076833871) (lf 999890383721447462) (lf 61030076833871) (lf 61030076833871)) (lf 1035947770391609434)) (node (node (lf 125905692565637) (lf 8412697184591615311930) (lf 125905692565637) (lf 125905692565637)) (node (lf 112163810721930) (lf 1130534363252768862) (lf 112163810721930) (lf 112163810721930)) (node (lf 3227907) (lf 1071978764487688286) (lf 3227907) (lf 3227907)) (lf 12482723894)))) (node (node (node (node (lf 1335429) (lf 119859653066816) (lf 1335429) (lf 1335429)) (node (lf 12416491657) (lf 8412670166292385923136) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 7969714090555602108424) (lf 7449731147) (lf 7449731147)) (lf 3260687)) (node (node (lf 112711552835717) (lf 8855392004271011168284) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 1035947768177016922) (lf 16040452263) (lf 16040452263)) (node (lf 137453853434066) (lf 855785093665898508) (lf 137453853434066) (lf 137453853434066)) (lf 11543830572)) (node (node (lf 954848892909928580) (lf 7084387492795500675124) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115739) (lf 1130512368053829652) (lf 34638576115739) (lf 34638576115739)) (node (lf 131407143526599) (lf 8781623039076013375510) (lf 131407143526599) (lf 131407143526599)) (lf 1080962875944468532)) (node (node (lf 123705863938193) (lf 1117004865827602486) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940565910645915652) (lf 1130500274902138922) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 679987) (lf 8191327243009885143088) (lf 679987) (lf 679987)) (lf 1080989264223535204))) (node (node (node (lf 2483101701) (lf 14227947604) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 8855464081656258527296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 7453340364479616499720) (lf 6107603027) (lf 6107603027)) (lf 3178789)) (node (node (lf 1187975) (lf 981879282806997036) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 1035953265735155812) (lf 12953460911) (lf 12953460911)) (node (lf 15034212510) (lf 765693303332225044) (lf 15034212510) (lf 15034212510)) (lf 15033491552)) (node (node (lf 85231410240267290920763402) (lf 8855355988668131672116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211743) (lf 137998776467478) (lf 35738356211743) (lf 35738356211743)) (node (lf 66528037642341) (lf 8191210140623480274976) (lf 66528037642341) (lf 66528037642341)) (lf 981886982677020730)) (node (node (lf 11208532131) (lf 1117015860944044086) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1130525564072607792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1728691) (lf 130854232637544) (lf 1728691) (lf 1728691)) (lf 125354795368476))) (node (node (node (lf 581639) (lf 15435907174) (lf 581639) (lf 581639)) (node (lf 24741830492172) (lf 8486529206778466173004) (lf 24741830492172) (lf 24741830492172)) (node (lf 396363501956268052) (lf 6051198665889813790732) (lf 396363501956268052) (lf 396363501956268052)) (lf 3244337)) (node (node (lf 10805715085) (lf 9150503889449974857772) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 1130500272620437512) (lf 3557187603) (lf 3557187603)) (node (lf 7181475939) (lf 6272640663966070390804) (lf 7181475939) (lf 7181475939)) (lf 85771235541020)) (node (node (lf 10537304204) (lf 9150593965840568942644) (lf 10537304204) (lf 10537304204)) (node (lf 35738356162593) (lf 1130493677161185312) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676941) (lf 972878685722574886) (lf 15906676941) (lf 15906676941)) (lf 112157300195339)) (node (node (lf 15369281699) (lf 8486367067296275890234) (lf 15369281699) (lf 15369281699)) (node (lf 50033081294923) (lf 1130514570298343492) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056411) (lf 909835983359918150) (lf 2056411) (lf 2056411)) (lf 136350985551916))) (node (node (node (lf 352267) (lf 8412526031313100505116) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 9150593983432754987092) (lf 4228259887) (lf 4228259887)) (node (lf 6510288981) (lf 747674506507796492) (lf 6510288981) (lf 6510288981)) (lf 3260747)) (node (node (lf 14161191059) (lf 9150593961442522431532) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 1130496974353940492) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 57181383196708) (lf 7305658333195195957270) (lf 57181383196708) (lf 57181383196708)) (lf 1035922481624170540)) (node (node (lf 12819095703) (lf 102261695397942) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 1130507971080994852) (lf 5033730115) (lf 5033730115)) (node (lf 132507192058031) (lf 855785095679164458) (lf 132507192058031) (lf 132507192058031)) (lf 1080983766665396314)) (node (node (lf 10846928735012479320070) (lf 1026922976736215098) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 7010393326728413020168) (lf 42336231399437) (lf 42336231399437)) (lf 3293443) (lf 14630469686))))))
set_option maxRecDepth 524288 in
private def p30182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37405d86190be2196c14085e106a60d7415b858d175d2e1e347863284630a1c03f85df083e153447a823b0ca617d430d80bb01ba2d0c24a8b70801700d400f85e3053a020c72b8271032617842ef820906a639041ad835d014e028c0b1818302fe05ec1fe814707f60de410c8599001608c45988b2b164e2cec59e82530a9a125447a423180b6396c2a68231121e15c448442318a9a107c2ef823104a62d145c28b87092a1634552423196ca2d2c56f8bbf01b208c2005c00b165d396e143807f17762e0c5b78bed04a603742128e5280172d8c5cf8b49175a2ea406e828100fa03d421284950015395e2f08e948327178c2f081931cee020c72d8e57053a39bc1388e95838e093a022c1b300fe104c2058be317e201141bf80169cff178473f4e579cb6064c2f185e11d2a058c72b8b751d0209c474cc29906b53a5e71082b09d2b3a545e18e6f8bc239bc1a94e959cb62e740c982510bc60a94138829916ba01f474a8e9301ba2dd473e8bce9d2b178414c8e770106093c0138e411c8e033c0c18bf69d2709f402e85e11d22394a72dce5b02c639dc0c98267176201fc1358bc304f6060c5fb8e4702fe2d0402d817b16ea037405d86190be2196c12882b10bc23a461ae83529cb7178472d8e8f853a0d6a72dce77032609ac5e18e8f15de036c1338bb1173a06dc02e8e5b028e2d740278e410106029413d807f04a217841a9835d0562196c2f88413081617bc3288be317e208e4020837f026a005a37bc6f70c89397e2ef8e531c8e397a733c16d0255396e72d8e671d1e2bba733ce77032639b414e8b9d04d62f0c2f0835306ba399a747c21f179d3a2e34a86449cef39dc0628e8e9cef2c3c0c98e891d022dd406a807b0bc63a2c5d882751d1e060c0bf8bf716822d740a5805b1c8e395c73b80bb0506083c5ce4e8f83263a2414985e11cde0d5a746c6970c5d3a2e58781931d123a045ba80d51cae0a4c03d82510bc2177c130824f171200d40218b5d0296024430785f10c5a3a2c1ab818302fe0fec5fb8b4117e203d424a81409d17064c7378e898bc617841398277010a0a647424e8784ee3a160e0824e9d071a5433945fd8d2e186a005c1410c5e18cc2fa85fd0c3619fc05d800b07d53a060bd85e105260db41ab419383262f3a118c0f500b601fc2f085df1cee02ec1178231027e27ec31684ab0be239e631b81909cef03d473c4e4b9c96052c0418b0e8327178473b8e7d03262f0c73fc36906a539f62f0817b06d60d5a0c9ce611762064c1298b8904aa2c3c02780831cee2dd410f8aef1cfa051c72080a29cfb016406e8e5704f601fc736818302fe2fdc5a08b5d1c8e39ee07a80bb1cf3186430d85f10bea18dc31781910952050273bc1931cc22ec42f080c3018e0a741498b9d1786094c12a8b89161e013c051814706a60d741b58b751cce087c5774e7181f604b2733c0dd1cae01740c7863b0bf2181c0394e5d8c521a3c3254871825601ac31286f78d2a180a0c9c5e11cce1bdc0c983528def177c37c8e5d0182060c0bf817b17ee2d045ae80f510e239c20c9c5e106b60d747308bb10bbe178473388cd11ea08d437c86f71cba01fc0c94e679cc2399c5d8419381860a4c5e1819316ea0dac5e74e75892a39c65f88e2908f62faa737c369179d39862f080851cc1399e731835d1cce39742ef807f1ce22fdc73680c3018e09e414e8293173a2f0c02e8e6e9ce301fc731835d1cce39742f0835b1c8e177c0638279053a0a4c5ce8bc316ba0174729849501ae39c45f84e7388160fe2738c3f908162c3a737c1931c222dd2736c5e106b539ae300864c9cd3137c2a84e67830612d45fb4e658c9a02ec30086209cc717841a94e618532092a72fce1117ed397672b8e5b96ea2f3c72cc5e106d60d4a72bc16516b939560db81fe9ca70ac4728c0bb1c9f196c726c6950c31064e2ef80dd0562196c33085f10bfa186431e80bb1c8e2fdc25e84c30326392c5ae487196ba2dd47258e4700fa177c24a8871028205740ad8633009a029c2fe83fd0cfe0fac1bf841317c5392e0a3814902962c945878e49809a028a723c5df08421074722cbeb1c522fc2721c5e10192032c1ad4e418bc2030471fc0c306b50d560f78e2686a70d5406683529c7b0a842c44d198b8e0ebc2334d179a3233fc28a8d168bb3170c18c85d88baf170c24585d69c77170c2ec41c3838600da71cc18b06c938de2e185d685ab1784197833105d60922161c2d50586033a277c031006613ba71ac19d013605722d3c5b50b4e1792719c299048d38c614b82489c5f0d041864e2d887a116a715c32f066602140e08299049138a6043838d07f5389e2e4831305fd38967128e270a7214fc5344e2794da14ec5334e2594ca298c29e8a5e9c470acc710c6451c3f1a5432d43338bc20cca70ec68f0c51071617282fe8387070c0e285c09c370bf408e41ad8922384470a41a9835a03040d445dd891a177270cc5c30bb9385e14a858687eb021c1fa4e1595ce12545754e138b9207bc2864e1182fa135425e4e0f83f2079401b4e0d8b6e16a42f24e0b87ca1262704c3e50aa9381e2b185e4893b0f9424e4e058a5237f2701c433019d3806241848114f915be225844d006d15b62b6856f017537fe17083370649359e6ed8dcb0a3a359a6fec1c7052e08326fdc4a9088612626fcc2ab04b5) (q (ReplayFast.packedGroup 6 0x21c2f0835b03060fec01a824f174e2b2623d8bac915317845d48b97010a0a641258f0104a22dbc06e816716aa0d6c03e81831d2610945f645f98be217e45e48ec90bf23abc1ae81931d8a177c714822d1ce6384475088a908162f9c2128e5a915308b42118e5b160517e603f85f11d923b1400581930bc6177c2da85ad06d6166429788a91e123904787816717de03742fc8e2908462fa2205c5df010e38a41fc840b161122a62ef8b97173638a42c68b950a262b222fac0dd01b62b5a2f8cec50016064c78185f5115215342f880dd1cc60dac78745f1832622a42a68f0d0bea3c0c20f80811d8a0a0400585f902ce05b42f88f0f06d6178c2da85ad0b3214bc78882ab159214545ad4f11948615c475545f1836e178411d86510be2196c74882b09e1f178c2da85ad0b3214bc7208b728bf3017414085e10176186430e85f10bf2196c3248ecd06a60d742b882b69153064c7628f031152398400585e30b6a16b42cc852f175e3a562c6851510c1299e21381aa915317d4781805d0326107c0408ec91d8a0a042f18251115209c410f8baf15ba163406d8e951ca122a674482511e1a3c0c0c9841f01023b1400585e30bbe16d42d682991e023c3c74980dd168616642978b730b1a145455088a915920f940508a669e1f059c0b68b429e1b3c0c0c9841f01023b24762800b0bc23c3459780850532092c78082511652037459381651d253c362a68f089e17194c75882b29e13178c2da85ad0b3214bc59f8e418b1a145456445f59d922ccc2fa816d169917d67648eaf1e020a6406385e106a60d747208f030326107c0408ec50502177c5d08e5b16062d3407a8e11179a12542fa80db15c20f6423a8bca8beb017474980bb04a2094c30d8b7d0bea013c31780a3028e0502783c25315f500f601e806a9e0b05b45a34f038326002c7628ec91e062e2c2a685e30b322e6c2c688649e072cb402d841f01020a042f080850532092c1288b4702da3c045b080dd1ca216345cd4f018bc23af277fcb970a3a2f92308c6970c21394672882b29dfb2e542898b9a9df7035c77cce7315f93bde28e851517d13bd62ef8b4716aa14747148b529de7038c778c04f01453bbe03f805d036e3b3411d86471ddb1a5c3294eeb8a5e2a7a753cea70c913ba60d083789213017476640b5921215ac05a4ee782ca052c05d80931dcb186434a860e9dc7020c02380a29dc317842b58a04915317842ef8aa1140e04e44544edf808e01240af4e9f883e108c5f246018c8a19342f886010c0619e474f4edd8bf23b6e30e80ba9db302ec30c861d0be217e430186771d3f3a7c0374ed78d2619da76ac17f1cd93b4e02e805f17293b460d7824e9cb32dc472c8bcc9d9b06dc1004ec59d8a3b260bf8ec780c604ca739c0830bbe39ca762cec91d8a2b7c06c8ec716c93b1600581931d8a3b3474c8ec901a22ecc0238b8d173e020c2f185b50b5a169410f852f17822dec28382710a2a029c209840b176e2eec27b854d157d3b365988ec9030605ec5df8b6501b23b3456f4eaf8bc23aba766c3cf1d9711ec5dc4ec99d8a020c0c98ec300162e34145805d0bc23b240668163169601f405d861d0bf219245e08515040206bc0db824f173d3b260058b8d03263b2474c8b9f036e0a2c02e8ecb16963b0c145805d0c9217e430e80bb02e239bc5df4e998bc23a62764c07d16953b1e2f08ec706a53b160c98ec300162e34145805d1d122c04730807b173e3b247668ec50176177c5a581711d9f13045df4ecd836e0a2c02e861d0bf21924765c2010a2a2f02764c5e106a62c0406a8b651d8f0dac5d94ec580f6058c0bd80bb01aa2d92761c5df083e108c760cbbb1c522ee275fc54d070212541f84e6f8bbe1302005c5e1053a002c485c16306b502d64858575121d002e0c98e6f00160a742f080b51d7b05ec1ad40b58bc23abc143807f1d12398414e85e1042208641a9835b06ba060c0bf80b51d7a396c57c8af515f608c45684ebd96ca2dec56f82311661396e03f825501ae002205ac5df016a107c21284231cb63aee7148be69cdf002c7448e61053a064c2f08e6f06b53ae62ef84251c222eb275bcb531c522d5275ac06b000604aa15ac2b501753ace04882b10c223ac634b865c9d4b021c067400b801608442f08ea502f63abe1bc83529d5b1a4c3134eab949215d45224ea98bc61662753c6930c393a9614e8e6c856b188415a8ea38c02198a750cea116b205d45934ea182da05c459e4e9f800e0f0a004c2810bbe0ac4729865b0012016c02f85f1165e2ce43288e2904763a762a68b3a9d3701f403f8b4880170a742f0800b06b53a565a4816d165d39ee04181571c91393634a86248017178c14e80831cae09c40c980c102c6060c0bf817b1cde01fc143800b16f62cac5a28b5f170a03742128e77162f020c0a381490146013458b400b83260a740418e571cde0a1c03f817b02fe060c0b1800b16ca2cc45df84250462393456f4e7780b639ea726c219176508c602d803f01b202b603580bb1c9a180a005c193053a020c72b800b1cde06cc143807f02f605fc0c181630bc609c403285e10bbe16d42d68253015a0d4c106835d056214b432d8e290be2194411d854d1676016c72d40ad8106177c05680dd046239cc5b74e6f82f605fc0c18163173e2d245978bad16c60a0403e805b084a) (ReplayFast.packedGroup 6 0x36c7bbc35f056d3dd62ef8b831c5211ec5c04f7388f63aba7b8c5df17aa27fe71489fe9edf08c45bc4bcf971208445e74ed1819a03142f08e5503fe3b445974f6d851221c27b5c0cd018a178472a81ff1ed33b445b1487180b23ad4342864d03fe004400288709d6b0164305862b1d693d9e2128e469d4f3a9c1024f658bbe178419d89769ec72dbc7148b6c9ec31a3c3344f5f9e5e2d027aec26315e93d6e2ef841d08422cec7148b389eb32ed41858b308bfb005c05d85fd0be53d5e31082390cb31a1432c4e858bc22dec5cf80851d093d567aa8b5c9e9707047a54f5586422ec27a9c3fb177518d60b7807d0c6919ae07d8f0884c7020c2f08263049518d61a5813f0cd61a1431a4ee59dca02ea7a8c61b01753d3e5cf832117693d360428f369e971784042826104992fa65f4818e9e930d1c4e54f47864204fa7a2c0f502553d0e19082389e83110c79fc4a909352a6e54d83e514bd3cf603f82389e6f178479b4ead80b203640b3818f02563ab431d4f3b8d0a185a79cc08301c209ac7784f37838e0a5c1274f358cb2005c799c6850bfd3cc659e85e716813cbe2ca85849e57188405d4f259d023a22790c2dd05e9263e4c78bdc9d7b0fec5ea4e1f97b227fe23d8bd2931f16345ed490b84222f12462c24f17451cc61ae85e10e6108be48585e1169e08bc1ae8731931e3c92117c22f12162d3c4628f21169609fc2f18e5706e21cc45a48e9b1e6209c45a3821f036e2b5411d80db0ca3194470f82b08e633c844858b4f1cae0dd4398829b16ba177c4ff4e578bc23af24ffc5e71c222d62398c90b169e3c841178e57168e3cac39889ff06e9395e7978e571e632d3c2f188c504e208445a648c58bc223144674731845e3c84797890b1e560d741b883190e613cbe2f18085010609cc38149ff8bbe05e40be819b164e2d6418589b1095626ea398cf211696242c5a7827f045e27fc3988f290c8a1a5432d82b11e5b03440674eef96ba179c5ac49ff93fe242c1a38b4e93ff3c845a5890b169e09fc11785e30bc2233c3a2897f14160c2c593812d0062093c5a482711dde07ac5ad853b13fd3cae4858b4f0bc23c9c485898f169d3ca602e85e11caa07fc7688b489d7b263c4f0490b8bc20d4c790822f16963af40048f1b0bc20d744858b4704fa017478d85df1cda39f40b1818316863c3c5ac80dd1c522d54040841d1ca53af615c8e8901063c6c2f18e571d7a08441384f21845e3c842f0835306d22d32790cf211e52263c16288c5868e23124c7c3470676263a794cf2b054a2f6c1b185b50b4a086c2f185071e5a08542d688d5147a0b2415d8a490a723ca45214f2d858a0c64168890f120614fc4884f2b9e423cac1628f2d11893cae7908f2b131e3cb61a38bc49e573c8419d8bc49e5316142974f2793c23c961a0897e845f08bc790465d847e195432986930d2e192432e8e551d9a0d042878f23856e162c2c04f218bc2205278fc4ad0bd93c765e28211042a2dfc1298bb49237102c5ea42e397aa107c5ee422f85c608ba194c04100dd0b8e1a38806845f0c9c19482e305c20b74117891b15aa2d34110821f1696094c5a2491b969e016403f85e11e36246c1ab816302fe060c0bd8b2716b22d0c06c812b0c4a18a434a868f0c06187c05d8421083a3be45aa491b969a0c4c48d4f1b85420a4c0044f1985c20d1c1934e7b81be39ea78bcb490a9a2d5278ac43f0b41385670a8ad485730ae475e4f0f8b6a16b4786c5330b113b5613d827d17153af6152800905421784731890b9d7a0de215cce61054a17844858009054239f476a8e6d02c6060c2c485851d36162c78682190a5217d41a9835d0572197c34986071e2a2cbc5698b3d04f601647878e509e2b17d402d8f1304f63944787807315d53c4e02d807315b93c3e210841d15ca3be45f24f0d8bbe16d42d68b2d17162d845cc853300b609ec06e8e291ca210745cb40b58842107405a4e49818203147244b15962a3c34579814915ed3c360a7814b16252c5658a8b43029a2be2485c90b1e0a0a840fe85b50b5a1624783c3cf0a65242e4858f05054239f473085f5054209f40fe805d0b6a16b473681830b1216142c585331d360f047838e511d5e10745d64f0980c605fc0964f07854209f402e85890b0a143c2c58e231d99242e78282a10bc2242a782c2a500113c0e16e82f29df71a543284e939d263c1c57f4ef988163b1601d806a9d5f177c5d48e29174d3a862ef83f908160ff401d80929d2b1a4c3244e9384b209545bc4be98c7621863498606807b017401e45f98a9a2e5a2f8c5df083e108c05acb971c522e52004c5e106a602d400585f1172e064c7628ec910c22fa45c5807f0bbe38a45ca84230b5a16d429b8efb165a17e42f185e106ba0dac5b08167001216645cd82330b1a144c50348618bbe38a45ca8423165a178475783531e020d7414c8f051716396c77c40b58bf217c40c98ec50016178c2da85ad0b3214bc05a8e9517dd02d62ef8e291dee218405a8e731d1121862ef8e291dee2fa4430858d1dc208cc5d74be9810e17842ef8e92915303ac26b81aa8bf317841a985f11d9217842ef85f911522cec59780871d2522a62fc85f11d8a002c0c985e10bbe16d42d688a9010e38a429b8be917163a4e14c824f006a0fea5f4c5df1c522fa414c8ba70a3a217a5f4c5df1c52))) (q (q (ReplayFast.packedGroup 6 0x398c5c7827d05060a2c5b28b6316ea39841658584971f033406280590bc22d9c1b48b6501b62e3c5ba85890b0a143c2c582b70cbe1a4c32482011d9a3da27cec24f16c52e3e2b3800886c306440668b8f1f320d845a78f0116853e660be818316d10d86066812703222e3c7b5835d0c2a03142f08e631eca0d8413e828305163e647ac4361918a01647ce82010c9a1a144ff8bd5083a0d824ffc5df13fd3e76066850f0b122f747cdc51517b50d8603e816300b2188405d80db06c13d96462816300b23e6c7b281fe9f37033406285e104fa0a0c1458bb51f332e8c5ee824b05921612314c05902c618a27b2c64d0d0a3d927b5cbd91e022dc25c7c61503221cc45c78bcb1d0a3daa7c9c163019a177c7c982050c9a1a1431080bb07ce15e45f68bf71c523c3a7c9c0cd1f253dae185828902c6033402c8f6b0d0a19341028f938a1e15d42c48bf69ed701647b2c62b1e893cee03e8289019a031402c85e1064204e45d6824f0496098c0d78251161a07fc069803b01223cec3264e8586160a240b1805902fa18a63148f449c37094411c46298c521a3c3258f6a97972d640be8b42971f0c2c25a8f648c2b064406685df168e2d84780817d17222e6430a863b092a2e5c714847b172918ee1a08f648c2b06445b0817d173202d40668f0117222d1c03e8163018a01642ef85e10c2a2e742c2858b0c762e2c127824b006a09441fd8b97092a247c1658b8d01b609fc15a491f8bbe17844c3834713b118ee0c88b6102fa2e640668f0117222d1c2ef85e1064218ec25a89d88c7703340c88b611e022e441428615173a16142c5817d173202d40cb863b171a0dbc5c7463b968e01f40b180c1018a016406d82b504a209541298afd1de22dda30ac19116c205f45cc80cd1e02080e2f38b90832306440c182030c2a2e6406c816300b201cc312c6070d2618ec25681948c2b3e4c0b180d9031e051c0ca891f0c2a060c06080c500b22f2c0a586250cbe12b43498b0d170a181c02780a500d601042098be0979712b45ac4b1980a6386a48fc5e10c2a03640b180cd018a17c430386930c76197c0ca818f0c4a2d2c13e82b104a2094c1258b488c4b051c0c18149029612b45df8b0d164609f415882511c9118560c18e7f179a11ec23a8bc7079a2f2a2f8c0591f19064610180d902c601640c885f11f2a18545a78bb501ea3d147568625028e052c34a8b050c0601b479c803f16fd18560b181910be203647b645f18322061c0938185040603640b180cd00b22d1c5c880f51e8a1854756862715fa051c0a486931632199c7248e8517160a141a2c321069506460c38127030a080c06c80cd00b217840c88b4717220c2430a8afd068a051c0a48b191c923a145c58321123e17c4406491f968e2e445c5832116322e3c2f185e106ea09c417e82f5123d3a16128805904c6099c5c68b7704fe00fc158806b0cc3218432f43458c2a2bf45a3820301b2058c06680c50bc2063c19c863d068a0c843478b8b0cc2092c131825105622e3230acb4700fa080c06c8163019a03142f0814b031e0ce431e83210d1e2e2c30a824b04a200ec04845f180fa058c06682631e722e2c5bb8285064206cc19c81491632392412882cb047216143298b9d0d2e17c47a8433981ea01f431c813e8323061c06c816300b20c2c5e28191028e3a140c783750c761a4c303806d007e086c5bf419186160642101c5e106ba080c1a9833906163a140c8c8c5169e03d403e8187024e061406c80c500b2177c7cc806d0c061a542f7801706f60fec25d8bd5098606427ccc0c1018a00e401d8041160a3e5c5e84191969e01f406c816300b201b430186070d2a1a4c2f7863b002e06441bf8f9917a1231606680c50bc206bc0db88c49f330304062814902962c74582804d1f2f104c0524e8581b2058c0a38e8503223e4e31d86930c0e3e4a742c1870bc20d4c09381850bbe3a127c9c0d91f1f016403946398bbe18bc34b86391d8b0644742c4c309750ce61ae85e104060d4c1a08b90840703640b180590672080c5a3807d1e8a189431486950d1e180c30f8e8501763b145bb8f8d807e01aa762c0d90182031402c806b007200ec57e8f3901462e341338ed49d6b00ec7c94e85819a177c2da85ad0be202d45ce8b990b12060c5c88f650e620f9c5cb8e290a65080e06c81631f2a3a145a58203168a3d2c7c68b48840703640b180cd00b206c44388eb505161a145ae864d04053a160b18f951d0a036402c8f450c4a1a543018f8f1d8a2c027cac0d904fa21c27c7c05902c63d14314868f0c96189434a860301b203347c7887100d60a2c002803f1f22080e101850f0b113e4e0a580909f232ec47a58b889f1f058c06c8f8d850621c27c5c58917850ce619c818702ba3a1602c81631f163d1431286950c0618a4347864b01b2058c066805910e201ac13e82830516001401f8e850406098c287858917613e2e06c8163019a21c413e82831696098c5a44339830e05740a380d902c601645a3807d01ea3d1431486270d1e1a4c30f8631027e050419c8e73172d0ce603e8163092a2e640c18b910e620ce41f380ba9f1301640564f87850a09ec5da4f85819a106c20f8be717ee3e0e29485889f032fdc7bfc54d17d93df602c8328816b177c05a4f7b851a2ec27bccf4d0bc6162c2cc8529174e2ee45b68bd3050a) (ReplayFast.packedGroup 6 0x2e44142827f17162e344ffc2c90495080e0c8817f040615de2bb828b051a2e422bbcb9d05122f72101c577032205e40bf836102c6033406280590bc2080c5ce8b5d16ea2f745fb8e4700fa02ec30c86950c0627fc5d8824f03823e345c449ff96ba01f40b180591c8e02ec30d86970ca618bc06080c50bbe0c840db823904a2392c09f8143000612545f883f907fa3b9c7398b0e840715dc0c8817f06c2177c1018b9917b22d644ff8bad06422cfc20f84231cb73aec5f64b3f93fe2eb40db8b5900fa058c06280590bbe02ec30d861d0d2e1a4c3298677047e15345f68e2907f62f9c1bd8b3e93ff2d6403e8163019a031402c85df0bc2093c01a81c107f62e145f6803f083e02b2101c577032205fc4ff8e5b04063ad40bf85e711893ad6212816300b201f40bf86290a3a179c28780cd019203142f08bd31746093c01a83c69ccb12545dd4e5b832205fc2f38b4e93ff06440bf81791cb60dd4212816300fe27fc5a38b4f16862d2c0db835f1de1396e212857702c6031402c85df1cb608bc7328e9b16923c5c05d854d1c520fec30e8ef516a60dec3498ea18cee0f0a732c163019a01641318af700f600ec0564e5b832205e406680c9018a17844ff8e5b16c6093c01881309cb710942bb816300b201f405d89ff0c321a54307819102fe179c03e80cd018a17845d1824b04c6094475a8b049727179c5d149ff884a15dc0b1805900fa02ec30e86930c9219dc30d86970cf6186434a860f032205e40bf80c50bbe27fc71483f907f60ff41bd83891ce6396c5c98e651612052c7504b9380fa2e4c57e80410296024a732c0591cbf14747664e5b80b22d845b68b3f8a3a0f0a4ffc07d084a177c2f085e717aa1254339c54d13f60fc41918614860f0c1c2d0456d8bbe17842b68b688ccf15344fd4577832205e40bf8361019a177c2f080d901b6034c5a18b6916e22dd45b28af904c639cc5b1856d96de0c842a6849513f506461b0819102c6033406280590bc22c9c5968b3d00fa15b47ad8577165e093c01a866716820a2c339862901b6034c7ae8b308ce70324287851d078e2ce2333c191164e0d8459e80c50bc203342bb8b2f165a092c7ad856d00fa058c02c85890b0a143c30b862904fa0b2459846299cca08022bbc19106c22cf47ad8b2d0ada2c9c03e8163019a01641418577168216242c2850f0402193434286210176185e06d8595166115de0c88b2d05060d8459e8f5b164e01f40b180cd00b2177c2f08577167612542a689fb0bce0c8c59a8f011652036405d861b0d2e19ec1f8861587060e142d045778ada2c9c03e8163018a01642ef8e2907f20fec59c83fd006600841bd83890a3a2cdc02083c30ce619d433b86950d2e1a4c33785f30c3a0e7400b80bb08aa03cc06c80d316222ca457a8157023d0d860c88181165a060c59a817d165203341b0835f0e6218ec5988f5f0ada2c9c03e828901b2058c02c85770c9a1a14310860b01760f9c2118ef9167515de14482010a2a2cfa1b0c19103022cb42b68b2700fa060c59a828902fa2ca406c8163019a01642ef83610402143c2bb858916622d0428e8b391c522cec20f80bb0c32186c34a86970c1e194c30a8b2f0642153411f45778ada2c9c03e8b2901b22cd40b18059054a0dd472b8f69168215dc778456d819a03142f081af036e093c597436180b206440c08183166a2c9c596817d165203641b0807d0512058c066864d0c8a1a1434a86210cb6185c7ac8375056e395c2c5856d0b0a2d0230bc181032205f459480d9164e01f45968183166a0a240b180590c9a1a1431080bb0c921a4c32a8617019a185459781b7064208fc2bc8f5e8c2b0604593807d02fa2ca406c80cd018a1784125826304a23ad457a436180fa0a240b180cd018a177c2f08ed10c9a191432486850d2a1a4c310865b0cce02ec1a58321165e093c125803504a20fec1588b3b1662107c7af4191832218541b089ff06163ca43148e5f06160cd409381851cb60c2c7b64f938bce2ec27b6c5df095a12d448f819b13553cee1858f6c9d0b177c20f84231ec5396e19a85e1030a2f345df836f123e3cec4b84629832218541b089ff06163ca4144805901b638843148e5f1cb62fda72fc30b1d0a3ca272dc07d0512177c2f08e5b175a0c844bb8f9312fd396e0b180cd018a177c2f0824f049600d412883fb1ca6107c5f6462980b20a2418580db1c423ca403e8163019a03143148e5b0bce178472f8f551ed709441254e21819a16242c2850f0b1638841024f29851203340628bcb1e52191434a865b0bce2d742c2858b1eca2d2c06d82b69ecb03347974e5b8bbe17845c7c4b512ed27fe5c78b4f03222da430a88c5024e03347cc8f6b06c201647b28bc51cb627fc5ee8f9b1eb2036c7b44f9b819a16142c480c50bbe16d42d685e10a6638a45ea849513b228b4164824b11a608cc5d149ff969e01f4462812702c6033402c85df051610947788f591f36080432686850c4202ec4ff80d317aa2c1424a8263145a3e7e2a68ba29de30a2c02c80db0176186430e86950d26196c32482b70402162c2b4850f1e21396e5a7807d118a058c06080cd018a01642f0819706de3d6406d827d1ed22f742128e5304a2092c5d18e5b04a62c147788b7e9ed309f406685890b0a143c2c582011c43388415b4b8f819a06441b086151e02)) (q (ReplayFast.packedGroup 6 0x108c210890b16ba2ec40c98bf71ce62f740be8181161e0c845ba8b4102960ce2462cf6500e519de1fd8ba88c4b11ec59a43e99f322f640bd8b70870739fc5e64073816a03340398383176a05fc0c1800b16622efc7c18eca870702d403980cd018a177c1c18ec3178616147c18bb9083618945dd4383816a3d340398b9f050a2d2c1908e9b02c6033402c85df0bc202ec30d86970ca60e0c5dc8e2917763e0c5e181bd8a9a27ec0ddc23f092e06f40dd85a0870b0a141908013002a05141f4823e870702d47a68e9b00e62e7c142816300b202ec30e86930cee03142ef8bc107060f0c1bd83811ea50e0e066850f0a263e2a039c0b51e9a3a6c0b180cd070616242c2850f0a52162c1c2827f00e605e40be88c5131e02d47a68e9b04fe058c02c80bb0c361a5c3178b5317ce2e9c59c832101ea0514728849504aa102c5f248c5818a177c70f8be7083a231270fc0c50bbe108420d862517d901ce1c2827f019a0e0c2c280b50b1214a428780731e9a3a6c0b180c50bbe2db44c7841b0c4a2dba4c7c0591db10e161c180b5019a162429480731f320e145b48b6d16e205fc23d8b28870b01cc7cc8383016a03342c4852902f205ec70f8b34870701cc05a8f4d1d36058c02c800b06c20e0c1c280b51e9a002c1b080731d36058c02c85e11c8e246c05d898f0c3a2d0c5b183750d260c844f086770a9a398a48dc41f1235263e0be8073016a002c7a68361070a391c74d816300b202ec30c86950cb6179c5d68bcd0422263c5c24e47816a3d3474d816300b22dd45d8817d17ee391c05d86190d2a196c5e7898f84a60ac21c2c0b51e9a002c1b080731d36058c02c85df070a263c5ae8b751eaa05e40be8b4117ee03d472380bb0c361a5c3178e750289263e02c80b500e6002c7a68361070a3a6c0b18731131e153448d80bb0c3a1a4c33b8e639236031402c85df0bce15d4742817d16de38a41fd8e6316d93a1606280590bbe2fb471483fb17ce398e1bd83c29237177c742842512350c2618485a0931f3a6c0b18b6316923ae40bc817d01762cbc5d6861b0d2e18bc7b980f5092a15240a2831f08f2168248dc42302fa396a2b9ce2917d90e167a68e9b02c60e0e7cc8b69169e2f745d18bd902f23ad459a80bb01ea186c34b862f0cf63dc42a6849507e20e0c0a283850646168209ec0b51e9a2e8c74d80c500b2177c01f81b3002e08ec1bd854d1d7901ce05a80cd00e61614005813d0ae60d7c4c7457380e602d406685850016061c1ba813d12363d341b08e9b02c601642ef85e30bc2398c2b98b5d17623d5446589d913c209cc72983e71ce62fc22b9c0b51e9a3a6c0b180590ae5398e05a8f4d1d36058c02c8bdd0ae715cc729491b819a16144c782ab1cae03342c280b51e9a15ac5d88253179d04f60c380b5019a01cc2c2800b06ea3d342ef85e11236398c51789e3149208cc5d88b491746179c09e8139068e2eb40c08ead165d398e7a6835f1e3a2e8a48dc0b51e9a0334039858500160d840c3837502c601642f18e6306be246c5a780890296057413988789cc73a6c2f082b513c629242bc8f5517b9246e1af8bdd1cc6107c211891a9cc702d47a68e9b02c6016472840738bc601cc2cc490b9d3e2fac20d8bf083232f640c08b3480e7064405a8f4d1d36058c02c8073121609ec12a8e6303062c347c78e730c062fb434a8f851da3186405d4e639f1e01cc485825504f602d406685890b16061c7a68e9b02c6016430186070d2a1a4c30c865f01763de47bb841b160a393e7398bd4921702d40c8858b1e9a01a45d6818303020d845d18b2f1eee198478940738bc602d406685890a5206442c58f4d1d36058c02c890b04e639cc0398bad174e2ea40c1841b06c23942039c27b0b1601ca4ffc00500dd242e05a858b1e9a0ae41b0807380b20acc33180730d0a182a465c35f0642232a0c8c0b5019a03142ef8191084a10742108e470b1214a4462cbe50c4b10a41fc41918b1602d47a68e9b02c601640c883610176080c30c86950cb63ddc48543619f0e09fc5d142038176394430c86950cb63ddc5d1825316fd064605a8f4d1d36058c02c8e6306ba064413d8e4f0175064605a8e6306ba05fc7a6816300d22cbc3128f12816b058c066805906c206440bf8179040616142c589ff118a2d1c5b08b91173202d403e80d90176186434a865b1da23ddc5c64ed1819a3cbc10148c5819a080c0c8817906c2031402c85e1118a3b445b880d91eca2efc1af8f69035e06dc1278bac9da327fc06682030b12143c0c8817902c6031402c85df0bc23b445a180d91d6e3bc41278035035e0fec314808116a93bc674d8b49036e18a275bc5df083a108475b4ed193fe033410185890a1e16140c8817902c601642ef807d1da23bc477c8629083a10847b14ef981b616545b24ef1819a03142f081af036e3e72768c07d118a27fc06682030b12143c2c28163018a01642ef85b50b5a178406c8533078238a476881af000a06dc1278eaf083a02b2768c58b0c52080420e86450d2a165432d8f7717753aee05d835f1c9f393c15b48c593fe033410185890a1e06440bc817f06c2058c02c8b4f16d223145ec807d01b218a475ac5df083a10845ea8b3f9c522f4a4ffc0cd040616140c8817f018a178459f828904fa0a0c5d189ff17692cfe06682030b0a06440bf80c50bc2) (ReplayFast.packedGroup 6 0x3ce472482511655387e24a8b6d17ca386e0a5840a962f01cc05a81851cfe049c0668f83178d0fa605a8073024e2de47a681351d36058c02c85df02fe04f4190828501762c5c30d86970c5e194c462813f002208fc1f48be717ee38a47bf43e9824e0fa25bcc0cd0bbe3cbc7b38be71f0a15ca58bc147016a3d34093813502fe04f414283211d36058c02c85df0176186c34b8653118a2c5c5f38bf716672dc4714814902962fb45918b0d0a9a3924128823c962f04f41f4c4950bce06f62ef8e44827b177c5e98bd91c5212545ea41359d5e12545d64127816a3d3474d816300b2231470f812716ba2d2458b82870175049e0de88c5016a3d342ef85e107d204d409e89fb024e060c5d18bdd166606462a68bd4824f177c1f481350bc204f44fd8127118a0f042da85ad030a064c2ba852d13f104f61f48135024e06f40b1813d0322060c7cc8339166906461f481271c3e231405a8f4d1d36058c02c819116f202ea0c8c13d07d2064209ec3e9026e04f21f4c127037a061c1f44135826a049c0de8e1f118a02d47a68e9b02c6016470d80bb16f2060c723cba3050e2f725bcc0b51e9a06145bc81929c3706f40b185df0c321a5431b81911d8a3e620c8c6190d2a18dc093807302c617840c28e7f16ce063e748818e824f06f470f88c5016a3d3474d816300b2049c0bf819117462f7414380bb0c361a5c33d8b331d7e2f52599c0b51e9a3a6c70f816300b206f44628bdd17460a1c05d80c50bbe0fec723838917a104d60de8135027a061c0bc83e982f618941f4413d827a060c5994b79850e2b22599c13d02fe01cc73f8b3308f62f3209ec147037a387c4628073016a3d3474d816300b22e8c5ee8b69050e05240a580bb163a2c1430d8f391c921a5c5bf82510be6194c09e4b379d362cdc0a280f51e612cde1908ac8965702d47a68e9b047208f40d98b89170a15347ba4b17918a03142ef8f1307f6391c1c48b5096070ff41fc4afb965e2bd45958e49073b06cc70d41bd816a3d3474d8e1f02c601644628b070176187434986270c321a5431b81bd17622cdc5b18e631d3e186434a860300e602d47a68059028e3ce47c68b78837b23141ce8f13016a3d3474d8e1f02c6016458380bb0c361a5c329832115f608e412881bc95f7231405a8f4d1d36387c0b18059160e02ec30c86950c0627fa0dec1bd118a0e747898321016a3d3474d8e1f02c601644628b070176186c34b862f0c321a5430180730182083c0378003007600fc09f8b5f162e2bea0dec8c5073a3c4c19080b51e9a3a6c70f816300b22c1c05d861b0d2e19ec329862f018203140bc817d037a3c745f08b3d17ee2fb41bf80f50a9a04fc11e83ed028e09441fe808f01522c320dec17d02f223141ce8f13064202d47a68e9b1c3e058c02c8b070176186c34b862f0be606f401c805500ae014458185e717e22d045c4838101ea06cc00b4b03967a2c8c58680f5029a04fa0dec17d118a0e747898321016a3d3474d8e1f02c6016458380bb0c361a5c33d86530c5e06f40d7823f1f023b2c1c08eb8837b05f4462839d1e260c840de80b51e9a3a6c70f816300b22c1c05d861b0d2e18bc06480c5006e03bc0a28ebd118a0e74789832102c602d47a68e9b1c3e016458380bb0c361a5c31780c9037a031401b80ef027e051c76c867b0ca63ca45f68b0d07023d4a0dec8c5073a3c4c05a8f4d1d36387c0b18059160e02ec30d86970cf6194c31783c10b6a16dc010837b072e3ab41908ecb1e5206f40bc817d167a2fb407a854d037605120dec321016a3d3474d816300b202ec30d86970ca6177c2f08b03030206f45f64b03864202d47a68e9b02c6016405d861b0d2e194c19a85df0bc2061458181bd16752c0e19080b51e9a3a6c0b180590176186c34b867b0ca618bc07a813f028e3b645818af916de3d4e2a6823d011e0fb2581c073016a058c5814f29864201cc05a816317ee05f40c08b7516822c0c19c81471db13b2e76581791e3b179c78bc47b16813c4e05a8f4d1e0308bc78b8b5c9d970cd40b18ecb028e3b64780814b0ada2dd2780cb0b161e12541f8c54d07e13b6606080c51f2d3b2e19081431d7b125475cc5e717e13ab62da83c1073a16dc1cb8021016a3d3474d8e1f02c601644628b070176187434986270c321a5431b80c1018a2ec459b8b631cc6104c05281471d3f2e94742c5e7175939d618f85a0974b02d47a68b4902c601645d24e63816a3d345b18b4902c6016457f814b0bce2eb45d2c181165e3d1419c8337031d2cde0bc817d15932b245974b07850a3dea1cece1f118a02d47a68e9b02c6031402c85df07f20fec2048e7307fa0e745d88ba5051a391c05d439d86f600840198e1f016a3d3474d816300b20a1405d839d1c8e2d44583803b166e3b9c0bc8b6a966f11ec59b4e478c321a543018f7c873b02d47a68e9b1c3e058c02c82850176186434a8603073a05f422ac32917c10e7605a8f4d1d36387c0b18059050a02ec30c86950cde183c0ae8e4716d62be4020839d0126115408f8b149c8f0a1470f80b51e9a3a6c02c8e4703022d645f08e631619391e14283351c3e02d47a68e9b00b206147238b3715ea2c9c731c0411dcd391e05a8f4d1d36387c0b18059050a02ec30c86950c0601cc581832916a12c0e1908339029608545814e1f918a0f0405a8f4d02c6)))) (q (q (q (ReplayFast.packedGroup 6 0x36c069832304d63d3409a817b027a0c842f0854d10290c8e11e8584824f01cc0be817b02f2011406980b51e9a177c2f08323024e2b241ce832113f618542a685e707d217dc59e46159e2e2fda1cec62517b1049e191807302fa05e40bd804501a6036c1ce83df0bee0fa424a8127177d17de23d856d9ce62c321f4c63717e1049e05a8f4d008a034c039817d067205ec1ef832102f20e7407a832301623a6c1c0849517ee1534093820f17090f7e5ec8b05092a393a1cec6071ce62bd219ccbad15fe12547398ba8864701cc0be8179008a036c06685850c2e165423d8bbe847b16545808bbf1ce639920c2c595173d01ce02280db01b22d940398e7f16cd01ce02280d901a62be47398b6f016a3d345b1807316ea15342ef85e116d20614190837f13f62dac1f1841313d1061602280d901a62be47398b6f016a3d345b1807316ea153406d8b6501623a6c5b4856d06422dc40c08b2901ea049c1078b5e824f016401f81b31e6a08fa039c04501b2033477c8584808b02d406685df024e01145a98e291f063c4a022c12700e602d47a68e9b02c6033402c8185008a05e40bd817d0c4e2de405d861b0d2e18bc329867b047a3e0c2ef823d1c52188c1188b0701ea0514190832317aa18541f84231968208c45ee423d96722e9c5e9823181ea0c840a24045830a049c05a8f4d1d36058c06680590bbe178457d81830302189c4628045047a38a4118839d0c5e1a5c30d80bb0c720b8c19089fb067215e45ba439d8282050c07a8321166908c606680b5024e060c3138f4d1d36058c02c83e907be02ea022c8c515f606040c18185024e02d47a68e9b02c601642ef85e1028e08c41ce891b1c5218e417180f5064227ec0a285790c622dd40de869302960f842fb8b0f13ce01145e7491b96da386c485439d828e08c446280cd016a049c57d81830c4e06040c280731e9a3a6c0b180c100b2177c05d86190c361a5434b86030c5e194c33d891b073a38a458380f5028a0c845ea8b1707e12c1e59a8b3b070a0fc21cecbd306420e72118c8c5019a02d40938afb0306189c0c08f4d07d208c257dc0b51e9a2bec46280cd024e189c0c9828700e639fc5d04afb918a02d4039812716f206147a68e9b02c6016405d8afb1cfe064c5888b070bbe38a405a8f4d1d36058c02c80bb0c361a5c33d86190d2a180c0c28b1d07e22f2258ec059162f001c0374b11824e2f1a583c0b51e9a2e8257dc61b0d2e19ec329862f1d36058c2ef8afb02860504009862306422f4c5ee8e2907e22f5257dc163018203142ef81470c46246c57d8bd316d238a40a4814b17aa2c74582854d009a0fbc1fe80a495f7177c2f08321073a27ec71489ff8bce3dfa48dcb7517ba392c1908251028a004411c462397463e4c5d6418f8c4602ea0c2c12700e602d47a68e9b02c6033402c85df030a05ec0be813d0c4e04d45bc80bb0c361a5c32988c5031e38a413581bb0c6f179c5f641bb864215340dd4607967a125459d426b97ee12540de418f842a2f1a0c2c127016a058c06685df030a060c0c0818f0c4e181c31b823d1c523e0c17183210c720ce413546399682107c59d423d8302060c09380b51e9a3a6c0b18b6d0c7208f231bcf4d174e3e0c1f446278c4e0a141438bd31f062f72313cf4d17462e9c7c18b068c0f063c0c281810306049c05a8f4d1d36058c06680590bbe02ec30d86970c5e194c11e8e291f060f7c303813f002203d411f8e9d1681181e0c2818f07be186434a86370306058c2ef83211d8a2da21efc61d0d26189c30c86950c6e060c05a8f4d17462e945b1423d96722e9c5e980f51e8d063e0c788c5047a09ae48d8b74847b02d47a6812707d202e409c814700e63a6c06080590292052c11e841f08162c845858f391c922e0c128803f036601b611c86550d26181c036423d829602e409b81390bc206f47258b0f07ce0f7c128826b13d208f45c480450caa152e34985f687d33abc20f8bb0831f06140c08183016a3d340c783e907db2c1c72343e9830a060c0c0818f0272051c0938073016a3d3474d81630182031402c85df0176186430d861d0d2a1a5c34986030c6e18bc329867b0c4e08c41ce8e2907d22dd47cc8b6f070a15341f6823d07fa023c12880a915f10fa609c81470302060c0938073016a3d3474d816300b2177c0a4814b07d23d1422184bb0986065457d89ff0a9615341848bd493ff02d47a68e9b00b227fc11f4afb97ba06f4398854f06110fa65888af51e722bea1cec14716da05240a58b1f16123ce4724839d170108c605a8f4d1d36058c02c80bb0c3a1a4c31386190d2a18dc0398ba316c62cbc5d88e631e723dba0c7c147024e01cc05a8f4d1d36058c0668f8316da2ce45d38bd302960a145848f3904622e020c2c12700e602d47a68e9b02c601642f0813516f20fa40c28b1703260a1c05d86190d2a18dc5958b33031e2dc2599cb2b016a3d34093813507d2061458b8193050e01cc5bc8e9b02c6177c24a8b331c522dbc73b8b3a9667049c05a8f4d1d36058c5b68e7716712cae05a8f4d1d3601cc0938b7902c6016409a83e9030a2c5c0c982870176186c34b86530bbe051c09c8b2b16662f9a595c139028e02d47a68e9b00e6049c5bc816300b204d41f48185162e064c14380bb0c361a5c32985df092a387c7148b6f167605240a58b211616) (ReplayFast.packedGroup 6 0xfe2005c06d00151bce0d786288cef187434986491762021479b8b9d066a15dc02280590bc23e4414781b1049e07fc0138031061604b45a0465d861621c22b6c13b00e62e9a09dc3c1083601cc5d4413784fe0a245c64093853604ea036c5df008a1302005c5df00da12d40498e2917ce04dc2b683e317b2002c0b28e5880172fdc0058287084601f402c81b70a3a18a21f1c56d00fa05bc19083e28adb034c2b643e397ee0a1c2ef8e2917ce108c04380590176186434a860f07c62efc739863916190f8e2ef8e2917ee2f9c211828700b202ec30e86930c9219745fb828717ce011402c85b50b5a17845cc8537036e1474103874107bf0c2c0998b3c826f01b425a8bf70bbe024c7148be70846021c03e8bad1e6e2e64145851d07be04dc5ec816f07c50f7e25a8bad0126036c1ef828f177d0f8e2ef8e29131e2f9a049c06d096a2fdc03e80450bc22fb404980d101b2036c0698b71177e2c34740808317b206ec5d6854d06421d141f185f38522033a249c51314090f8e06d8bbf01a62c340dd8bad01622fdc5cc81b7047e1954349864907c614545fa43e381620164766438397322fdc2da85ad0bc22f9c29b82638a3a28120ddc28f04c5024e25a8bed012606ec5ec400b97320e0c00541bb80da12d400480450bc20a4c2498356826f011474c409380da12d45fb841f00fa01640b7828d0176186c34b865301263d340dd8bac812701b425a8bf7083e01f40b78059051a02ec30d86970ca62e640498bad0a9a0c840db823e812712d45cc806d17ee107c03e816f00b20a3405d849701262efc09b858d17e90c1e2a485a0826f021414680bb0c3a1a4c32485e11ca2094412681af0c5207fc28c83068127021430d86970be6186434a860f096a01f402c85e1051e098c125824f161a09440d7803b012602441f18137002d18e612a86388cbb011414886168c732c0c0494617810e177c076861707f5189e28b8bf88c43064c5ee445580b20ca45f143df810e01142f080d101a60ce4127813d804e033a049c03b012901b603e804500b2177c049813d07be021c09383fb175a0e245f080411ce62c34069813504f20a5414f8bbf173209540db806c826b021c2ef83fb005204d42c243df827a024c03e805917da0f7c13c8295053e0a8414d8bbf17322f645d680db036e05bc3108be708aa0f9c32e445580b202ec30c86950792180c22a4621883618a428b8bf487bf04f45f6809300fa01142f085850b2a2efc09d8bad07be09ec06d85890a1e01642888be71f062e640db8ecd0c5219241f386930caa08fa288c0db0836263a1efc16f07bd124e1b48bcc830b0114736413d80fa05c40c28279052a0a7c1508493027a2ed45c8862517b5124e0c2829b053e0a5413c80c7092612540b8807d0bbe144471483f91ce60fec1bd86270cc610a402c85810a1e18e43108b948c7301642108edd0c71198e06d80d3160118e602c8ea08c4f12540b8807d00b20ce475780d300761084056451185360a7c14a827900b22ea45dd8b9701b606dc5f7862517ca0f245ef804100de180c34a86451d9a07fc28883068c4b036c2108517131d18860db85810a1e12dc3144185892a05c403e804500b217840c285850b12162c2ca850f027618945ea8ba917760d5c06d827b06ba0adc32f86630d261a1432486211d9a02ec5cb84211f062f92312c5df0c49061624a8093008a177c2c285890b2a143c09d81850bee189604383fb005204d22fbc0450b0a165409d85f70c4a033c03280671e1d18965dd85e30bc218920c2c49502e201f47578339030a1084069827f131d04ee2f08085049e009c09d462581062c2c13982550de517de5dd8ba9066a178c2f080eb01c62dbc1ba826b961609cc0c8c255119504d62ef8087026a0fe209dc5e30bc20214125824f019e07040c84093812604ec06582a104d62f6209dc0450bc204ec1efc35b17b104ee2f0832104d62eb40138023049d024e09c813b00fa016404985f704f20a54150829b07be2e8c75a8bb501a600ec12a8ee5012117de02285df0b0a17dc04383f907f610bc30bc029019d17de0498495008a17841ad8bd4812712542ef85e10642024c01380230052032c127867684d701142f185e1064209ac5d64135885e033a049c0450bc617841908093026a09ae042829b0496093c0e08585019e16540c8c0e304ed049e2f080850536093c01a85df07f502d6287862881270c8424a8139027601f402280590bbe0f0421080b501d601cc5d48339010e0fe4069803b019e0ff404982791dc902d621083c1092a01f402c85df00e62ea45b18339010e0fe406c803b07fa3b9c13c827f030a1612039c5b50b5a021479b829b1e190116066804501b6034c0398b4b15ee39cc7978f1280e7011406980db016a03342ef85e100e605ec0be8127081609ac19185f703222f645f68bf70642199a0c8c5f704d601140698127081601cc0bd85df0bc2185c4fd86250bce0642312c26b0bc2177c30b80cd016a011406d8127064601cc0bc8b4108ea12b45f984d713e9185e2fb807302f605e41908b350c2e11d45eb461780e605ec09385f706420f345e945f7819a02d402280db024e0c8c039817d02f60e767a68622864716147c18595177109ae093807302fa033402280db01a60c8c135817b027a102c31b812700e605f406680b5008a)) (q (ReplayFast.packedGroup 6 0xc844fd8145002208e412a840b007217e45ce403991e601f40058321028a03bc2f085df0e7a011402c8ecd007208c2003c45511e601f402c854f0aee02ec30c86950c060ca42a78b1f08aa23cc03e80590a9e15dc05d86190d2a196c191800b167e021430b80070073177c2f085750ae200e44fd4007864601f402c80bb0c321a5430181bd000e01ba59fc4550a9e002c5d8806d0ced185e04280bb0c321a5432d85e10c5206bc31d824d04a20ac222ac8f300fa01642a785770176187434986490c361a5c329862f0c321a5430183230782185c22a83211722397c31044558b5a16d429b800b00fa177c2f089fb0e7e05140a189f9002203cc0a3857504722c9422a825104aa015458780a381c6028a30bc5ad0a9e16d41e085370aee23cc191800b00fa01642ef85e10c2e2e445d18621010a147454f8629035e15ac595c24d04a2394230bc54f0c2e2c7e5ce806d15fb179c5cc46178016153c479807d00b215dc05d86190d2a196c1918b930b5a16d41e085370016177c30b851d167e0fb230bc07d064601b45fb862517f1153e47980f700fa01642a786171f0e02ec30c86950c062bf4194cbd307920ca45e84afd80fa016405d861b0d2e194c31783230016177c2f083210e7e05140a18011028e08e4128825504a62bf405ac0590176187434986490c321a5432d8e55016a0d04791461781ee011430b80931745185e479832301ee09fc5e7861691e705bc0b28b1f11e5153e2a780f71f0e0c8c005807d00b2177c2f080bb0c361a5c317865316562e44190873f028a050c00881470472094412a825315fb2bf47798b769657187434986490c321a5432d80591d9a143c28b85810b160adc31d8bda8a9f0f04191807316562e8c0b78616864703dc1918009030a0c8e07b832300da2cc2191c0f7176a05bc2a78f4d0645153e07b8bb502de002c03e804500b2177c2f081370176186c34b862f17ca2f5c0498b9f1e9e153a5f2c0f7176a05bc1e0807306470c8c5cf4be386420c2c4bb4bd78bbe3b0201cc33b056d001e03e80590176186c34b867b0c5e002c01c8007000600ec1f5814117ae2c3c1fe814704a202aa5efc24b17452f5e03e8059001618ec7294bcf808a024a5c9c58b0c760ada59fc56b153d2cc65da8b1d9786179c5df432380fa016407b8f870176186c34b862f045a002c02285df0bc23d3c39e814501de03d4191461780fa016405d861d0d26192430d86970c5e186434a865b0c06002c5c58ba3170201bc2878003000a16040a281ff0b160cdc15b43ed8bbe2a942ba8aa0864704bc59840f7801601142ef82a501ee01947a6829107da185c1918b1d0c4203b406785790ef52c767b38bce8c2f0a441e086171772242a1f6c0f7052201141f6816f163a3a0458b88f287db03dc14880450bc20d6c1f680f705223d3403282a5001601141918bdd17ae2e4c59f4bdd8c4203b430b8bdd019d2e4e2ef85e117c52cfe5c98bb08cef179c33343ed81ee0a4402285e106b603dc1488f4d001601f4022805917720fb405d861b0d2e19ec5ef8b3f00fa016407b8f4d05222ee41f680bb00ca002c02285df0bc219dc5f1c3210e7e2f8607680ce97bf2e8c310861713fe2f5233bc5e70ced2f7628d8bd497af3d345e7c00b008a2d9e2ef84c10ccf177c2f08be7175a2fdc71483210cce2fb259fc61b0d2e19ec07b8f4d008a177c1f1c4c1001601f45fb8bad07c62fb44ffc38107e123ce0b7817117b10d5e02282930bc20d5c1b48e8116cd19ce75380ba857b0a0c72a40f781ee01141498e6c81ef002c02285df01ee03b43398bb905c60af459f467381ee01142ef86730e8313045ec467381ee03b4005807d008a01642ef85e102e22ee42bb86210176186c34b867b057a2f4c0338e2917aa146c067828f0ce62e8a28dc5df010a3e7c3bd42bd8c422e442ef85b50b5a17841e0851d0a6e1dd43bb8a9f13f2033c2b5828f15422e8c15e823311e503de02285df01ee130428d45738bbe011425e890b010e1d0228dc5df17723d9c5fb8423083e15cc5b640f780da03da07cc2cb049503de5dc8ba502de01f402c8bb90aee02ec00585df0bc203dc1e08e2901f2146c19089ff13f5146e0338045070b179c5d682cd81da2e0a07cc16f00fa016405d861b0d2e19ec329862f0016177c2f08677037a03b419081b7070a0fac39f814304720ff4047814704a202a458740f7801601142ef85b50b5a178429b8b6d01ee14743ba8a9f13f20c842f3856b175a0b3455040f78c361a5c317816f001601f42ef85e10cee0c840a289f901f203dc28d85a097730a547974ba59732179c5ce454f93f605142a780f901ee16825c1c085051e033a1fcc08707f108c60978230859b0a3c1664b8180b22de605d86190d2a180c03780050c510b362f0808504960b340674b6d97ce179c5f54b3d971606ec57e4b358c4e2e72599cb0503762e8a0c2c2a103092c7e2ef8b1e965716d42d682791e192c7e7088b68963b17840b2835b16d12c5e2ef8e109623177c1fdc08707f52c1e72180ce940f17847708a0696070c2c57dc54d12fd17ce03285f29593177c7088b64940b177c7088b6303762be24facbb103762c3a40ac5b50b5a20524f4c29f1f05246e19a85df0bc22ee47088b6d06ea23161af89e0816b016405a4815852a3c323a2c0870bbe011425e8741884e) (ReplayFast.packedGroup 6 0x2f821cec4431c150dfe1ce835706fd0e762d685b50a6e177c1ce8b9d172a2e645cd84950a2626ba1cec5df073a26bc77b861517d50e762f08495092e2fdc77b89c912fa0e162a48e748707001c57785e715d50dfe16280a2863f152c30940959dca02520c2c0071d8e2ee47808185026a177c18f836197e2179c2608bec863f0c842ef85e1063e0d844fd80f70a9a0c2c5ce4361863e177c2608357892a181c1858b98863f0c842ef85e112ee25fc24a854d09822fda09ac13515c5098e2f0830b16722d0407b82628583001c2f08adb15a62c0c57741859772177c5d18bb109823a12036cbb10bbe16d42d685e1174e14dc036897d135e272418f8497060d04d61108bc4816b001c2ef85e115b62b4c5718e1517c501be190806f0a9a179c1c1406f8b5a16d429b8beb17ee12542ef85e10642179c59a89f8808b12545e6403d892a028a01cc239002206dc0a28b97092a2e62003c0071e361784022835b000d002e149835a800f001c5a7803d001601942ef8e29000e2d4c01c8007008a177c593847b09822d6201cc045162200cc097400b8bbe001c02280390982002a01cc5df007a38a40038b53030a00f409b803907ba001c02c8b5d16962d1c77a842301b62e04300800d040100e62ef8e29000e01640938b1107122d445a58b53168e2d2402080db00de180c34a864500723b3201ec0b506ae0b0405a81850aee001c0228b5d026a2d2c5aa8b53168e020420f803d1cde002a01ec0db010a001c11780590bc202ec30c861d0d2a1a4c3018649007a2c9c185867303fe15a40d78b2a807b036c003836101f600f45894361808a019c09742c1816a0b041abcf4d026903de07b8b4086532eec5cf854d17850b060c280b50aee0f0448580070bbe2d745aa8b470652147404080071696036c4c740b5800e0b0405a89e916a502d60c28137000e01142ef8b55168e1304003804501262d240db80811696036c0058b591d6e02d2160c185000e177c5a58b5504fe0204160829f0b12143c288832982d2002c7088b42858306140038b4b008a177c2608007168e020413f800b16b218945ad42319f0e0d845cf4185800e2d3c02285df09822ee40038eee826b001c78040f78a9a2cba036cbb10a3a2e2a01cc51716b5004e7418602801705dc5ac4007808a001c068800b0026198c041800905422c1a009c00b000e03641ab400b800e036c06c801300da0114005801301ee01941488bdd008a002c00380f7007203442ef85e106421cfc2f940f780720114005800701a6004c06885df0b6a16b407b8b050c42020c7398bd50a9a1de406782c1154a15c477540f7807208b40058007002603642ef85e1064227ec07b83c11c5204d42f3854d0cce38445b741358bbe011400380d10bc2002c01c83210e7e1cf406d80cf058216444fe40f78bc2177c00580390642004c4fd85b50b5a14dc4fc8575173a189c5f54039800e036c00980d9007201b65648b308073001c069801301b22814599839d000e034c59e80d9140a004c4fa8045001600e45b68067070900e62ef85b50b5a0f0428e85370eea0e12009cbb9000e036c02280d10cc6020c2f085df0016004c5da83210e7a033c14f8b8d12ee04cc7ac400781ee001c0048185000f001c07b800b0bbe178401c81351ece01b4118832113f615e45fb8e1106ea2dd4191c35f13b108c600381351ece177c1718bd91c5215ca09ac039000e0114118806513d20a7c09a832317a6106c5ea43238b0a011409a800b0bbe178419085f713f61cfc1f080cf085e279a118c007008a177c1188eb50e8108c60228e6f046217842ef800b00720c8439e804517320f7c4bb42318972001a09dc2551199028e31d891e8073001c07b800b008a00e47b3806d0146108c20f8e6f027506f61af891e8277177c72d40a38bbe18845fb8e1106ea2dd41af881e80db3b0c5e14039800e03dc022809300723abc20e806d175900e6210813b0e8a2eb2009c093173d001e07b800700120614003c32301ee002c03e804500b2177c47980071e9a0d8405d861b0d2e18bc329867b007206f411880a30c422f4c7148bd50a3615341f883ef002600541fe81410476051c1288255160a038c05440a386c223cc03e85df0bc20c8439f81450286004407981470472094412a82530146179c5b34231837a00e4479807d00b20c8c07b80071e9a0d8405d861b0d2e19ec30c86950c1e002c2ef82310c4227fc5ea80871ce618e45824231837a00e4479807d00b20c8c07b80071e9a0d8405d861b0d2e19ec329862f001601142ef85e106421cfc0a28143002203cc0a3823904a2095412980a30bce0f8a051cb25161e2e2402980a2837b00e40038f4d001601142ef8bb1174606f42608676837b001c7a68ba3007223cc03e8059064603dc1b080bb0c361a5c3178065001601142ef863b123e0dd47088133166d00e6479807d00b20c8c07b80071e9a0d8405d861b0d2e194c317829f007206f42c489e90a1e263c5e941bd853e0194005807d008a177c2f083210e7e0514008823904aa04d42c480cf0bee143c07189e90a222c2201cc29f1e9a16244f4850f131e2e9a003c8f30646002c03e80590bbe153c2bb80bb0c32186c30e86950d2e1a4c32d862f0ca619ec3248455000e00e45e986211c522f541f8837f07922f4201cc00b0aee23cc03e85df0bc2))) (q (q (ReplayFast.packedGroup 6 0xc7c2a6854917160c2c11c431f82de2e745d8830b06890b062f083291e9e3c9a0ddc06d007206ec58e41858072177c1b0806d0072177c0c284c1037509ae2a482399cea25c20ddc06d00720e0c11c81bb174908e65ba85e716e106ee1ba85df06be06ec11c8a2d0ad63aa4517423986ea179c1af83cf092e16d42d685e10a6e2f9c28e89df070a290a0ddcbf7092a06f20c2c5df1786179c767413580ba080207cc0850bc61784743824a816b001c2f08aef15ba2b5c2a68321118900e603685e30bc200e4042829b0496093c01381c104ee02d406f80cf00720a6c05a85b50b5a1624783817d02f2001c56d8e1515d604d456940b580da00e4042829b0bc2093c0d785b50b5a024c2c4806f1e0e001c56d8ad70bea01741af8f6880df001c2da85ad1e0e2b7a01cc06d007201bc5cb8ba9016a05e40be8b3b01f22fb205acba9036e01745dd8b6f06be03747b4406f807203342c485b50b5a01bc0bc817d030a3c1c05a418582fa05e45c58bad165e125409ac30b0c763db2037c039019a162403685b50b5a0dd40378181026a0c8478380070bc22b6c56f8ad715a60d7c1858970826b060409b8b9f17162d8c597805d06be03741858e2080df01b41ba82c100de0c8418f83df17321254191406f863e2e2a01cc06d026e05bc03e85df00de2e5c5d4805d036e0c840dd82391c22001c5738321172e04dc0b780390d2e199409a80e5030a06aa09ac00715ce01840b7835d068a0c2c0998b3a8073001c57380e500fa18bc329803904a23b8c73d8147026a2c8211ccba91776177c2f185e104e62c2c12a80d7119a08e432986970c3602ec25b8e1117d906ee5d483211776177c1ba8b6f06be130409d41858b6a16b41e78431037504ee2ef85e113b212d45f6409597522eec2f185e104d501be03685df0b6a16b42f183e31c2203ac1f7840b012a020c09d8047030a0fc40374185864203ac2ef8e11026e05bc24a8b9900ba061434b86470cca0d5c22a83411ca9115619080eb0bc227841f28a6713a90d5e03085df1c2204dc0b7835d068a04cc1ab418580fa18bc3298185007104ee07585df1c2201b409b800715b602d470a81b700de028c0318083064205bc03e80070b4a16d42f1812d0062007407781450c661a3c32b823904a2094c0538ad908260c4c28281fa812b0c84036813702de01f42ef85e30bc209cc09d809504aa035c46686f1119e12541f38b99017606dc7ab413b800e177c2f08e1502762b42205c32101d6177c70880070bc617842db8adf177e1254037873f043e09c45bd88cd04ae2c0402380a71cf60f541ec8d1916362edc5de845913d50fbe07585df1c2204dc0b780070b6a16b42f18add173e2e2c5d6805d083a125403783ef0106011c1f8c21f079e09c429980a7085216021f7c00715ba177c7088bad01d601f457f80d70176186430d86950d2e183c31783ef034e135c5d58473079e2e9a1f7c0d700fa051c0a0821f00063a4c04843e380da177c2f0837507c62e2c5c68b6106420d7c4f089d907ca12544ea8b99084e12f21f1c5df09820c7a1f0c61f01750c7e02e806d06ea04dc0b7807d0bc20b040c8831f06420f7c191849516e20d7c06e89e107ce02ec30d86970c5e194c01c8253170a087c5e6432386ea16942ef85b50bc6178403789d906be0f5410f850b16d62d7c1918b7287bf16942ef85b50bc617845df849500de0f5410f8bb70a162dec5e0832389ee27da18fc08906ea2e7c5b18339037906462f185e104e6057418f832106460f7c24a8b7103222c321efc5df0bc22764466835f04aa2be2191c5df0bc22d945808bbf02961254449431f8bbe2e7c57f8b63175a052c1af8495112d0b0600385df0bc22b7456f8ad71c2a0c8419141bb8a6616020c2c2511dc639ec0a38b23026b03cc09f40958bc609cc2ef85e116022c3424a88cd1d26087c037c371014501b600385e1030a0314066816300da2d3c5aa8ad5168e020402e828917723c045ae8f4b0376092c20f8b4515ee0944021806f012a03545e58b4302f20f64593847516ad01be0038ad507fe0f545a8406d80de01b40038ae704422f22036cbb90aee01b40c2831f026a05f41608f4b037605741e7807d000e177c56d8ad315de2b5c56c8ad100ba0c2c20f8043029603544468ee707ca221a160c31f177201b41e782c086ff15347934135977204d4036431f977201b40c28181026b0f3c1c140f98616177c2f08321171d01b6036806f800e04d2036c5ad030a20542da8537019a03142f0806d172e2fc477f80f9102a2fc40c0863680db061440a85770b5a16d429b890b1da601f40b180cd018a17841ef806f02fa0dfc036822d1e9606ec125824f02ba09440d783e107c62e545968b61167a2ddc1c080f50296010c06a8017063e02421f1c30b16722ca457a851d01aa18a21f0c2631dfa3bdc131c5df0bc225f44d78139111501b62d685b50a6e17840368263172a2e2c5cd83210a9a124a1bfc5ad0b6a14dc2ef85e1173a2d045f5830b17f2145c4be89af1eaa04e40dd815d111501be1ef8185102a033406285e100de188c1bf824a87bf061440a817903020e0c1108373008a028a07ccb3b061625f44e48321067615ac5d4898d01f2272a131c30b04c60c84597406d8bc201b41e0c32115f50b060038add06420b020c2c5e1030a0214147824f004e) (ReplayFast.packedGroup 6 0x2a2097c063025d0fbe2e2850487db171428643e98b8a14221f3c5c50a150f8e2e3846e87bf171c23543c78b8e119a1e0c5c708d90c062e48300860b172418242ff8b920bfa1c2c5c30bb50cc62f08330865b178419643838bbe1292022c3dd00890dfe2e58e36838b17240e2436180ca37f2003c00715dd0d5e0038aea868b001c5744339800e2b9a194c00715c90c8e0038ade863f001c56e4309800e2b6a171c00715b10b060038ad684d7001c5694263800e2b42125c00715a908f60038aec84630a84067422f8ca208ea101c55f0bc901ae5f4806a840305e40dec0631ce106ee07d813180c604c20dcc5e50abe0c4c0fd40a380c6028a0d6c56304e1064e0c9814b029231ba0c9cc8d029a33520c8c27f01ba0d7c15841859d62194a09dc16f00ba0c2c7a2413789ae06a2099c05900d504b60be84d3034d03e603383c681ef05f425f40bb9aba0c2c683404580720a4c2f083530bbe16d42d680bb008a0b442c28aa50a5e03dc0c940458176011411740bb807239fc5a68039052617841a985b50b5a011416885850175011601c82930bc20d6c0c18e7f008903de2b88a9e81ab19b434140bb8a5e064c2b583ec816b1a5431640959caa08cc74b4091802e3ccc326406d800e2b82025c5a50b6e0f5409183d908cd011e02d805d165900e60038039008e2b5410c8b4c808f00e4003804b008e00e47a685df0bc601b404880950432084c1388bc91c220c842ef85e117662f3424a88cd04a62df204ac091064201b402380391e9a001c04a80b504222b8205ac00715be177c2f185e115b209c407b40a382f204b204ac0070359024601c8f4d000e2b7410c8ba080db00e410b806c80df05e4067406d800e08545704047808e00e4003804b95c608645e2404780da0dd401c8f4d000e178c2f0804b15ce2eec5b78ba9012a0d7c19089e10276011c5f8856b0b32278a023c0471e9a178c14f85850176084c138404b80da0dd401c8f4d0bc6178405a804b00de084c13882c101f22dd45c48253119501be0b783751e9a08c474d85e3173e2ec45b1841f01ba0d7c1098599175e16343a98202809700e40368375016a05bc7a682311d36178c14f89e90b0a162c03781330642012c10c8213014609c409b81850176024406a8b6501ae2be206ac0dd01aa2c020c2c41b07ce246a09bc05f178d02ee07485df0106029c21684ba812302ec30c86950c1e04dc5b28b7b1602052c0218257012104de7498e508097177c2f185e10092011c76f804b162a1064449889507ca2242099cb9f16c615b45d380dd00be3aea037c29f0b0a0dd47a685e1032202240518495067208f45b8832106be01bc4f040b59e9a001c2ef85e115ba2b7c56b8321016a0d7c14f89e113b21614037c3e508522752036c039000e01bc01c800700da2ee401c8217000e2bbc0038f4d15ba08541b980f880df085c571406d842e2b9a01cc5df00da384401c8b59000e2b541ec8b57079e11cc5a9406d80722d1c02e8b55010201b45a78137169608bc2f08375168605a41af80dd00de04cc7808b5d010a107c05d86190d2a196c7298f7704a215a4379824c82672d3c5a3822f02660f9c0de4133810206ec06e816900ba3aea037c06d00722d3c5a3813716962d0c06e8b55010205a402e8b591d6e02ec30c86950cb63ddc2c5806f16ba16345ad406f80ba16142c0829b0a1e3bc201cc06d0bbe00e45ea806f1c22080458b8bd9092a2f140038ae30b4a16d42f1821f07aa2f44285813316fe2ed42ef85e3174609c412988f109ee2f6a037c03900da2f545b4806f05c618845da80dd02ca2e4413e805d00fa16d42d685e30b3214bc5ed81850a2a390424b86290a9206e42d0420197b212540c2c621176a16d42d685e30b3214bc5ed858d07d901be5e28bb516d203745c8827d00ba001c57185e100de087c5bf81b1030a162c73780c5019a162428782010c8a1a5432d82b304a2094c5ef4239853616220c2c5df030906ee2ef858b030b161406684c080df2da40b2800715c601f45ec841d00de04ce1e7807280df001c5718bb501ba017413e80bb0c3a1a4c3248ba300de087c101406f84fa01742c585810a1e3b3201cc5df00de384401c40f98bc20c841bf403d892e168201cc03907d203e401c806d007a2c742f38b990b6a16b42f185990a5e2fd42c685151d560cec503403d807a2fda07cc03907d201b41b8806f007203e457e80f9163a16d42d685e30b3214bc2f38bf50b1a14547a48a0681f3001c2d285df0b6a16b42f18aef173a2fdc10f84950b3214bc2838bf902660c2c5a0817901f104ce4d789b30a7226b207cc00715de018409940f784a62332037c03900da04dc0b7807d0bc20dd40c280c5019a01bc5cb8bbb17e22dbc02e835f01ba3ae45f681811676395c1858971064215e42b58ba91ed60ad2037c185019a031403683750072178c2f081bb094e060407b824b01f201bc5b08b7516520c2c11c8731067616642b5898080df09440518497026e05bc03e806f06be037472b83e704d615241318b2d061208e2135cb9d04c70174729406f8146125c2f08b8d17863d6411c87311c160cec4b980a10aea01bc13142398146125c2f0826b1cad03de1ba81370bc20b0407b8b6116c62dd4594830b078103de051849702de01f42f0835f01ba395c1f380f700b602ec30f868f0cd2)) (q (ReplayFast.packedGroup 6 0x2c1406380c5010a0d6c6bf4b15961e1eb2589c4e10b412c3e1708b0d868e0c92585c087081501ae0b2806a9613172c71d4b07820e1182581c39b08b52c062ac85e495ff0f946fd4aef83de11a20dcc3190db206e435082c515ae020c04282730ac22bbc3694afb890e0f1a577c5d315c714fc3634adb83d609ba56bc083010a0b2c56b476185b60bd2385c08302bd06e6356831303721d843858aeb1e411d8656e836f06d62c143b08347010602146bd8259192d1d861898f030d4d06e6189825115de2b24041802b003600b408e8b0706de0dac34e8ae304662bfc5848b0315f62b9c56d85c7042206e4580808f0ec12c26015801b023a020c09c8321161631a412a8cea95ff08cc3994ae386d60dbc355802b003604740418085161204e457f8b0b18c609645714b0b95ce2b9435e4ae395c6339466d830b0422337a584cc8119ee34c4699830b04b234b41088d28960f1a74189802b0036047456a8b0584661b3a581c08318b6095412b8cc1043632ea580cc7918fe0c2c6424aff8106021464a814d19c12bf612b825319352bee041825704a6320a57ccc9104aa351a57bc4df09f52bd61198ad5810a2b5457a814b029a333a57acad501060214631814919112bbe06380c5010e0d6c01c4aed83420572575c08315d3041c0af4ae5810e2b62571cae315ca0dac65c4ae78d3a1a9c08686ba95cb32cc62c814b19692b8e65b832119652b8611983e51b12340c1858d5495bf137c11983e50aad2b76041815c95b7020c0428c7d1a5209546954ad988920fc256bc55d04e52b5604180851902348c0a78cbe8ca3106c3284ad383ce09d2521c083140f290c5038cd1029a322a521ca431a492b462e485e4959300ac062812e94cf10fc22e4a43998a053c6424a078292052c6344a0580a2029a4ffc5750bd50c96119832493fb12fc4fdc0c1087127e6076843893ef020420e850882ef0a240bb8eda84c305ec0674247851e09840e0824689ff14fc27f49f589be13f24f5c361044927a6155836293cf014c09149e38a5208324f0c16d01ea04fa4ecc0850532033a078c0f101ea316a4eac1b304ae3cf20c2c27b0562061479e498f8846144c1e14977811e101a4b9c55312e30cd4116832c923f08cc2b58d90896f12dc2bc85e8923702840b04665866a1992485c43d08fe1172479c4dd09f523c61628378919f0c6470c412583ce0bfa090c125003a0482466c56b0bd5232e2dd83ee918b112468c489785320d6244ac449078d224e07180a6912338dc2d78468911b0b6c17948878892115240ac2e506651de60fa83028eeb02840af475385a216623a2c4850ba91d061d983e28e7b07bc1824731894e17a2379c2db06820c3a378c48108b91a5e2b585548d2b0cd41974693895a131a348c4e9006d1a3e16883788d1b13a427380368d1711241c14689810201fc2aa419f833e0664067468582320c0a341c4810ba919ee0f782fe8cf30ecc1e3467785ba0caa339c1c1049119c6040807b080519b6040807f0cc519a624185d48ccf0b141b84665830e0dca21bc437019d198e26f85568caf017433c8ed71cd63b6c00681348ca7020c06f80ce82eb0144052416f82de05b4329416f82de33e40ba8d3682df05cc0b7817719f5194e0b8816f1a2119461c080128c9b05f4324c0eb019d0d2e13f835f0695191602080db0265190e02080138786004c0994641852a16542c1463d8ac6106231dc0c30b0918e60b9830b025508ee12981b30475024604881348b47168c2f2452582f606aa28fc03301fa03fc07c851f0a4a170231bc5c70bc918ce14982d683ff1bdc09a413b861604ec72e81fe817702ec6d2462f8b5e38ea316c4d5035501be031806e8c5303340d245978b2e1792313c491028918962ad85e48c4705ec0d24621869e033a30fc29303062f8230ec1830461186e08f812501fa0bfa035c03b029601aa2bec27d0a2a16342be461985c20c9a30bc5c30bc9185613e85150b1a388c09a46138a1239e2307c2a10b0d181e08781dd006d180628780f8847709ec785823a8bff0a841ac41018062040418081fa8b4f0ec42af85a707dd17ee18e835d06a117de0718413014d08be12a827b00fe17dc002822e8bf301fc12981b3045d09b613685e48a17075c2858654812b017404a422f84f608ba2fbc07b1d6517be02e86288bcf01747b4404b8092012a288c0810a21177613e86248bb7017c30045a580fe3d0a2bbc27f1eed15ce04089fe8adb1784715454f80ce2f822a5c1671f29146e2e185dc80e30164038413f80fa04fa0ffc05d03fd08ee03f823a828301f40a0414580fa05121e1c05f0785050e03e8142840f0174103420580ba0812095c05b02550fae04083ea812f01ec04b423f80fe08fa286c6930d11142e34986428a131a54768449f8d2a127a283c66d0d211416336868c89a71a1434544bd8d1e18f2252c6970ce1128e34b8640802f17fc00b44a18bf6005a24fc5ef002d01ae06c805900d50af602e82bc892f03d402d8e6689273c6c736446f8b96175a236c0851c6111ae0428e328157020c05540a78106029a234c5c50a0d0c0e2e4830288cf019470243f7810e0fda106c0650419093e042824e848f02141234249810a0922126c08504990cbe2f0832e88ab171c234442d8bbe127a205c5df09410fc62ef84a2814b020c05240a98106) (ReplayFast.packedGroup 6 0x21fc047840312710a1e68d855d0ab6357468d855d07ba0c742ac855b10d622cc14388ae9adb12b42f44d5d8ec61d7a348c88d11090eee1f6846907761a42473c8e519be239a598c2d106e114362868eda8137336c3af842d0b7616fc2b6832f07ce0a6420683bb0492057404d8027166135562de856c9a8f26fc67e88fe9a6f12b4698c32f1a5b0cd42f64c7986823c7a04dc09b18f134ae0ea8bc69a530be417a859f08c213dc2e94d2585360cb2691c3dd0cc63486116875e9a372ce42d4842c9a2b123471b4d0b811e341e1ee8402949f24f452781d505e60b6c4c94d0185b638ba453c1d50736340445584fd0b36137422d88a71a0711f41bf4d0189fa166c240845a99fb07544464cfb8b661762667c39b0cc6101412b8ba6968b0e4c5a248db91b6333c4814a5f94ca2d7452f4a59886204343a282f903aa29625eccbd907ed142e27085750aa10a1e331839b1cd20a1c2028ba7011e02340d9850b13a924f604784028ec724f43b18bb918f12f065e0824892c7023c12f493d80660fda45bc8b712c624f41cd808f080933e602780a499ef0b6c66c4ceb854a09c2672c10d05ea167c2304ce181c6029266fc5751cd12d761bf847d16b92f265e483e699b3073c1794ccb999633640a58c7699b711442164cd587361002668c10d199f0e6c21e8460998b10f422e4cc1887a2c0a65fc4ad099132ee1c683f699733c7c55d4cb783d609c265ac2db08861682659c5ab0665326e0c5884e992b171c59c4c8d896a17b23e1c18b0f85322e25a85e8991300cc1fd4c858856033a641c18706c931fe08382f498fb0b2413b4bf192de2fc44af4c798246057a5f9c1ab02b92f661ca8bf297830a3c5e041cb83962f62629c53d0ba12fe61a089d097ef0ec45954bbf8bc22efa5fac4a909912fce1c483ee97e32cbc4ab4bef87622f125f6c4e517c92fae26e853909f12f0e1628bc297d3062c2654be78b862ce25f2c5cb0a592f8e2b5857512d12f7e08687b48de310f43784bdd819a06aa5edc56b0bd11bc608686f097b307042344bd7885a16a45eac5df0bc92f4e086876097a3043422e4bcf8ae217aa5e6c1cf05f12f2e08682f49793136c2ab4bc7821a0be25e2c1eb07d92f0e0f5827697830a6c2cc4bbf8b8a17925dec1c7052e093a5c6c3cd0a612d7622e859f05e92d5614d858496a712143fa4b4b86521792303c1ed0c0d040607d810095fb14ec2e94af995fa2be20bbc05d02ed04ee144813a845f035c1174b498b7a0cba597c56b165d2d1e0b88b4a8b4b0a142d2457781ba15da2b9c41b0ae5278e0bf8e8e91e714e4479473d853e278a2ffc1830bfd14de189873c824f01f42ef808116aa38a45a9807f16923d345a3812716ba16d42d685368653032403080670652177c5c684c106ad2eee172832c84d3103c1348bb98eb21d8c0534bb787f20fdc224838907811e761fc83f7072610b23ccc51d00251d8e01083f68ebf10b42df83328eb3030c124803507ed1a9614d80ce8ce313842ab45378a3a14dc365466d8d4a19c4040807f0cda15642af875f0d2e1d8a336c66d0eb2156c3ce8799010201fc34b466d977219b42b18bb6977301fc03d870183aa097a336c66d0e012ede336875e976b172c2ec4bb389160f1c2d88e36976316f42994baf81b6004a5d6c2e5065d2eae12981908bb70a6c2c140138026176a103c1b7040d2ea619b818b19a12e9e1cd89f4974b0e6c4bb4ba38db2120435d4ba1896a0e72534ca89073629a25cfc449085913b62768036973b0ccc1ad446d838e11b25cdc1bf04192e6616d85a096a314745a84b97887e116a5cac42d07f52e4e6de8db50a9a360a5c8c2ab06cd2e3e2d88454971b018c030847b04d52e2e185854a971315645954b85846637fa5bfc57116fb0d042f54b7b88f634725bbc1b70bdd2dd614189d496e7075417c4909850624225b8c55d0bc92dbe1a88c3c840717141014b6d89a212fa29ac4e508d106360c685ee8a6314d42d7853096d706c45ab4013802a00140094b678ab20fba5b2c2cb06f1190e2b085e486fb0df43214b5f96ca2d9c18c8b5f00ca2dac6b980631a36032c06486a906160d646e94b6b96be2db45b78b6b00c6032405f81ab19fa036435f847f0d72018c0338d1500ca34042e780bf00c23e3c1ed8d210c160ebc28b84d30872162c2a24b6f86322d9a5b6cb67063211dc03380c900ca35b406586a906160d646e54b6b80ce018c0308c53182a11dc6254b6796be2d945b34b698ae217a25b3c06300ce36dc6d784771a152d9606484be96c72d8c6bb8d6d0a2635e25b1cb631bce14546f44b638a2e14746fb44cd830e13325b0c3410bd92d7e23e84c70d7d2d6e152822496b3019c03284e50a650d2e0b4834a96af09f42f745db8bb604d25a8c28b02692d3e1e38122969b030c2c44b4b892a05125a2c3950b81081e14182069687071c1244b41820604ba59fc7ed0f7e043441d4b3d900a14ec4014b3b8272126a59cc5e10bc92cde07c83da966b122c68c4b3389be13e2598c17b13b12cbe24c859b0aa12cb60ae815b009a029a595c4e507dd2ca61748113060512662558498964f158c0508272964b0e9c1db803696470d041b24b21963e2c5a0fac083010a15840fa8274963f020c04282c503ce09ba58ec1e706092c6e1d983da83ff07fc0994b178d5a1aac35081b9068e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19bc53d8a7d0952026a3c7cd7705e91d7e26784c7030e129c0ae875f1772102a3b6c8bb07e11dae083815a8e2b0b6c1558d788cdf393c2ac8b6703960e9c2df850d87ee0fc204dc09b081512a62b58730893b0cc4116855281e703cc24e89570e3a1a0c4a1449d8e3a03cc24e894d1ae625044af843f095225b224ecd7301e6127438e850d0e8a19ba389c399172d19be57f89348a1b1c743a28948894334c449a449d8e3a1a0c4a2440592b61c4c49b87151b6a257409fc5590396355417582ed164903ce38e8d73027e03cc53b8a9908fe1c740798aa714ee26d421e82db08b62c4c1cc8d5d1545074e286854281e7101424e847f080a1274250843f028e0c7452e87930f1e23fc4df888d05b6074c0e880f305e9128623f8aba893b10145cb8399088e127472b8aff1cbd127652e83e51b6a22bc5c48abc888f128455d44058e3a29fc5468aff14a904fe09f84050e8a1c7441b44058e3a1a0c537413f9ae61a0c09f439f8ab214d20b8c4b5093504fe334871d028e13c418e876d0ed6238c53d8a4d07ca268416d82f505e6074c0e880f30b3611142238557093e095c337839f080903ce70585a1093a05c427180f3027d35762728d5c9cbf29ac4cf849909560b6c01e85490bd1128625584c6827f04fc5c384a09cbb056c0af80df014d396e2ac81ca9cb3129c4354e57887e3cfa72ac1f107d9394e2f484ab106d393e2de84e914bd392e0918e469c93008c7204e119c560cb2702c027039a09140674d07805a297a38ec3b30e39072e52f81cb06652fc60628dae976704441e0456989c215a42a9471d9c2a1c72480c5330a5a082c2c2471d976624047088e050e3a04645f88c530ba925ae49f89551a6225aa629c4830fd52d661b9821b06e91c761f183c1089a112c2dd870b1c0a384448083e90e3a383c05f84388e3b2fc42d8847d0e3a2d640ef8d068e3b1c7462987ee9c8f388c1978e4582f6056a683c1f10add1c760f8871d1a0d2fc64b6895712820f945f84def895615d41f28dee9c870b942b64e41865e0cc40428e2a9c6702141984e31817a03140d58adc9c570bac17680369c47056c0af80df035538864da899f13a212a62548e0a9c3f0fec20c4e1b957223ec4f48a369203240470acae5173e36bc25f4d3187ca12625dfc3e5165d2a7e1088e3a92030ecc480497389c215d44b985ea920334c470a8901177e386c54f8d038ad635b254fcaa7095a2da42638d03153d386e55284ad10d62a8427283e919ee26ca698c9010956131c23e83c70b7e34c2580c5e11601385633489009b7b10ec2cf8dbc9c2315646aa4da585b20bca4ddc5590c2d2406480884488c716c42318e3688cb16c42328e36920338444dd8901177e38241dc8a5b1b4a2af41f2850b176a2ad2708c9bb177e38147088e098ad6322a6dac56b1b6a3822508ca1116fa2652708cba114b538162af8d5587de35541f64dfd87ca10026f4c3e50d2e08b41968335119926ee5df8ab9152a240455d84b5088626ec16d85ed0b420cd426d8b690bd22acc2b385cb0a5e11b41984bcd96c226ea480c3b30baa240423e85bb07c60fa40838bcc977f15645df4de796fa26aa6d7c0cd03060b525fbc55f17ed126625584990b36155c6d785ec9b7b31fc1e04db5919a36be11689029b4b2a5c51c89bd1b2312d45b0465382be194c0ad4d8385b62ba617b825f01122ba26bcc2f506ce35de083818702b535ce2e2855f1671357644681cf07d1348e23f86929a430aac2c8476389ca0fa204dc75f0ec6157c04d4d1b89562da2685c5711ad9341e0ef856e99bf157c1f74cd591f62ab4667ccfd13752f662ae8b38949f0e241fb4287949e2e7c1434b7383aa22da5aec9b5068228c255bc4ab16c1298667e89be949f293c1fc486f90de297e199832f0532092252cc55b1671293e143893d8ab63252481c335066124061e388e788fa175245bc2f7116e13f246dc1070ec1236627481df08d122ee2ac8bd883c713a40f18468916f0e6408383c0916724e404788b2915f142c55b48a791d2075444689a691470d041b1489d8b6614ca44dc48314f10a1e143842907f122662ad86169103168416d899490ef137c5cc88c090df16cc296486b8aea17a23dbc39b08c11a462d985bd0a590a1e1438d1b0ab615642ae8d5d0f6e1a44528889d11d2023c54081d51a42097a348c7b71a3615742ad8d5d050e21ac2ac889b0aba21bc0ea869090eb11ec639487390ea268a435c7b7050e346c2ad855910d60f74527486b8aba15642ad886b19760f7473488e70ace22ba435c3dd149e23923dbcd1b0aba156c6ae8287116224d443e808f0ab6341c49a42879a36156c2ac855d07ba357414387b71146220443b88a711311ede2ad85590aba1edc45b810d16e6043446d47b794c224f4481428787ba21ac3db8ccf1a3615642ae855b1aba21cc143888910eb0b6c59f82f490e71edc685886a8f6f346c2ae855b1aba21cc2ad87b690e70a1c4358d1b0ab61564695810d07ba142c52c8a5e90db167c17b486b90d621b41ee8cd490db346c2ae855b1aba0a1c436810d0ec222ea435cd1b0aba156c6ae828710d61564439810d0de22d74483486b8aba0f7443588d919a2142c43a48d98ab6157466f88d890d715642ae850b12010a1e68d855d0ab635742ac83dd050e348c43548af8a6211b43af486b9272) (ReplayFast.packedGroup 6 0x132a3bec2db173210ec45b44cb899622bc6fd877d0f1208b42ce82ed0fb9132e26f879d095a2f6c26588f719fa26ca457c9b119fa23d20c6c4050b7e297c22485e11132063241fc1d51b051e2e0e5878b0ca612b43f887e510d62ed44a947e589be1e763c484988ca7072c3c584050b7e11242288a5f004e007c197834d069e048c329478f894e17b23c5c71503951c761f2866289970c641688d2d06e10b5623f8cc08397026c25081cb05aa132c423878b1065132e51e8a131a6228a216ac09b03960b5438e878f099612ac6988b6109563c7c3be8dfb0bd20cd423687890ace136c26e832f139216cc29747899e3e3d043c4803c8f1f1e3c3ce8d3111a91e76698893303aa3c7c19a8da5065d1e3e2558a1709be110c2f685a10f130cd416c832e8e3b0b540e584a10e3a24ac5078a2d11a60754256886b174e28ac2378a1a85ab1e2416a478b895634c45b088068f1312ac25485ec85ab0b54250871d895a2d843ff42d58f12072c40d871d05ca341c40e811905a91c7623f871c8f13128440f477d92063c7a3b7c4ab0bd10e1618b83848cdf0e6427e44658682270a176c1d515d1072e0e585b31c6e072c17282ed08c90b560ad82d51c451196718848b0efa03cc16ac0cd02f60b520e5c4650ada072c59a876e88cb391c2508a5f006a00c423284528943128420284490cdd1016202842c8f03137c2a944cd894e133407944a185ca12823bec8a901e51dbe4a08a5e8ecf11fc716475980ce033a3a6c1d505e51c761cd8b96899720cc3f287d119fa1fea250c56d03970c5c0e2418d803e00c40e940f382b6057402681228137026c0e5818d01e5111e3ce840a813703cc38e809b080b2fc425f418d85ca15b45d68333038a06345d682e5128506361a7836b165a1d640b8c4bf081504fe075843881e735cc09f85cf01e60b9472d8171027e173c07982e5031a2a5454b840506aa289a202c56b1bcd06360b8871d027e06343418a7a831b05c438e813f0b9e03cc3c782e51bd220c20b8cd73027e1c740b88745107d05c609f85cf01e60b9472d871d027e173c0798171031a0b942b5874511c234841aa8a1a831b1d1453a41718e3a04fc3a284ab17b60634529413f827e214c09f81710e3a2a34553847f088d05c60b884cb0fe104fe20284a101e623e43c0874d027e2aa23a6c2e50ad634841aa8a30894305c426587e8880b35cc250840501e629743c8813f05ca37a455e440582e2132c20244a19ae612843a680f305ca0d523a6c4a102e21c542f0874d13761fca3a6cb2f07ca1f9238ac2e5062a1272257c4ab0bd912866b9871d094203cc2578a550ede0f94597813f151d12be25080f3095610fc38a84af027e382c3b3471589422cbc389c3e5106912be21f8e0b14d912860b8871d0996128425785b30b7a1c544b58e3716ce11f4389471589562f6a257c47f095613240c384ae89970b94265413f85ca341c09f44cb862e19ea258c1ef07d112be59680c1112d072e172855f039512a619a8bac893b15b417f42ad822a07e4181425d803e00c409141d3824639720b8c2f1099605c472785d90632233c2d9856d14be0ccc1f481c707ae089a0c6cd3114e905c638e81710136393c5f888af112e16fc17683f107ee00841c4825d1cb905c60b884a90e3a1c543c4849d0a1e172c5fb85cf09e21e2c0c6856b0d121df446989870e9a2f6c2f584b1095e163c2c88349055a074a3becb7d1a4222fa0c6c9b311ee1df451782db031a22323c5c49909560f943c58bdb14a512763c4871502e222bc4a689a70aea138424e85ea934f2a844d78a2b133315ac5be494d893212ac1f2886b142a2d844cc4789895217844dd418d96fa2d847178b2303a215ec2bc84b103191d7e2d98e3a8e2b05c4254871d0f121d7c2e5894d0f162a9451688f50e2a26c23c5c43f095638dc23e845d1aee13223afc7890ebe1e2c5528a2d0e2a23d23c5c4ab0f1525365398a23156e269a4a1c897018205ec59648978666225c1974941803e00c4725478b8f162d8478885e88f17273c5b489c888b70e6422d475f9362273c68d89c88d2f0edc1f4466f8b7e114452f801f1c9509764f383e882e31c74254825d0cde1e2c3af856b02e236d44228731013505c638e84a904ba35cc337878b0ebe15ac5268bdb0bd6129c19a809b0662295c1168171092a1a5a3afc4a904ba35cc337878b176a1d7a3c5cab90bb216cc2e5832f15660cd45e7475f8e3a1e2c55a8e59013519be2ac8cfb03950976337871d04ba1e243af809b094e2f6c4a0449d866a12724a0c4a714722d844de475f8f121c744a089430ad628446da875e92871e2454b8a5b087e12d47054941949a29f46da8a6e8f172a5c52d8ab507ca142a3c4ce4f0ab2072c23482d919b1097638e8a370f12097404d84a71799097647d8a3715720aac38e8a7b1c9e2a5421f878b045a096c12e81cf01120fa41cc8b0702bd1e2e19883351c351e263c4878b027d22be2af83b11aa91e4e147832c82e310fc0b8475f9bce289a337c4a90bc2157c30b44a98e3a35cc07984cb095225344af8b530ebd12a633484a8899735cc38e80f30cde026c25384cb0f2622bc23f84c6915f2a345ed8a8e8f272aec5ed8abc89971c74079809b094e35cc33784a90e3a1d142658bdb0f1f38042ea44cb934e0b6c3c784ca89531a0c0798d730e3a)) (q (ReplayFast.packedGroup 6 0x368a509c4ad0fd5012602481228caf03940d545ef871a03e2007c6570786003c00a85ee8ea715643a94a1180b601741884a0f8aba09c202bc05703f5282618b81ef0ebe0bfa4fac531079e08a24ebc7d7090a1f4a4dfc56f078d26ee168839f0b320fb42c4829f07aa08924dac51d0a2a36c2308c27d175d025e1c0841b00be02040b6818f1ea20354776861107d63cf409c8096935f021414b80ce935726bc4d549b19abe0c2c6d349af89061b524d5c5d50da9269e065855d0b05265635f866913290c9e16e8326932b1b544c3c6bf095a2d7a4c1c3b316cd25c616e85a092df1574165859892db029413b496b80ce0194298495f8ab20ecc595463d814218f24adc5611789078e2b081e2812b08d404a49578c96182409980050269253e0f58534929b134471b494987de2364592494389ca2bba4a0c0cd0b0910660418087083124de04383f08ca7020c05e80c50ca504162d885b3020924ce06280c706b239221d6c4e7075a0fba496c0c5097d149e29385c082c306840b0492b86761fda48cc57f049d240e0618bdc85730154091426386460ae413148fd87f200e247dc085066523e66c08d9b04aa328247acaf91af6325c12c8d44863f060c19742b99cc20ae412a831e91df070412648e385ca0c02470c2330ced235614c824e91a72c4401c48bf896a12b454c454b9a8231546d08d1d0a9635d2457c33b06c91436228850c907f19bc41f48a7870e17da44cc33b13fd220623485bd09ce13a41818877821e00da2fbc2e705d200da028c0510bed21be71e8038907f27941a389908fcb2ca418182e7006d1f765058575141118d631a882a8f3b15bc01b811108a91e4624289748f1712b425a88448f13275c1a389848cdf0d0419d898281fb03f407f85c08ca706ac0ac4621869a188231ac481103915262df83c68997109c04d44a1818603041ac449b86261a3a22cc29306b10c1e3a682fe84b7006c091870a831b0c541b9413d8b96345204dc25b031a096c09e809b060e2b14241809b027a096c18385d51589101616d866f0ba90c1e334809b04b604f418384590b7e101454e84ab1a62299449e8bdb158d116612d849a887f25c41b1425b8a92096c172843f12b6333c47d443f8a92096c2df843f094211f41e3839908b21e243eb44a18baa132a22cc25b05ca15243f5443f8f16194c2a4863508b2238c477843f10ed116622c84a08f17137c2a4825b05ca0b644a286351e2a253a2a4c13d0a921e2c24188668f1717543c88549027a24443c5825b0b7e12623c8c54904b60b9409e85d512d91e2e2a4825b05ca0c1c3298485114e252231ac63504b51e260ea89f48cdf11f463f84548a9319a4265c13d0996137c12d8549119218d465a88f88a93132c18384df04b60b642df8b728997096c172878a84b7152412d84cb01363352265c25b0fae1e242a4866f09961752276c4eb09d91e2612d813d1a8e152222cc1d508b119be329830704b61df2329c5d5060d15262a4865318a619ba2a4c5490ca6096c337877d890220e21d4c3a9078119be2ea865384b604f44af825b027a0c1c08c83030f22194c6838788899711f40ea82f913ea041c176425b8cd2096a24cc1d505f20bcc083859d0cde0f02176c39907c5096e09e84990efa1e2c199822d05da137c12d81d5196a2322176c911107e274212dc78b09220c1c2e3813d09be2bdc2a9825b111a232212dc2ed04b6167c16d858d1c422964265478b827a1fd23bec307027a126470a88f9154e255c0ea89b509be1df224cc4990a9304642a4478983da07743a6856f074a0f023a6c1dd03da00da38ac3c50a6512663348306861b0d64150829d0a610c1e09e809b061a2ac45428ac50e2a16fc16c85ab0b7a0bac3a68a9d087e1264183876e8e9b2b1421683f1094e21ac5ed85e915822b1c2b38a59197621ba38ac30d093704f404d8d3715610c3609e830d11fe126c530895e861b0c3409e87de861b0c3424d8d3705b216fc3a6813d12da137c2028f1512ad18d62df84048937126c31a857b85ca15ea31ac13d0c6a1c544e887e513691c5631a882b068217b4255884c8c6b0b946838333112e08b46d7840b07ba198c433457b8ada389a186c13d108507f6186836303fa2d6a2a4c56d0605132e4b78cfd13a511664fa845905f1126e09e8856839715942f2413d827a072c0c6c09b109d04f609e81cb10a504f609e81cb031a152438a84df088612d47058881126d06360e5813d099615242f088990e2a0c740a3835d09be110c25a8c8d0b4206342f4849b05be0b6c2bd86348e2b137c4a788ef1356075416d85a10efa10f453745498e2a132e0e58549027a137c3c584cb11de364446044cb839604f42a484cb09be1e2c3ce81d50f1222345d089948f3b253c6c889188997072c2a4813d0995194e0188a5e8997178444c879d0ca6132c70487888f3b289c7048a388f17289c4968cb513111e264a78cfd13551526172854912862eb22a4c5e11132072c41085490ca723044cc88fc8a93072c09e85e1113220843298bbb045a1e042b585488ca7178444c833513d215264de8d91152d132e4de8cfd12b9128667e89a0831b2f6c4ae413d8b86026c25087151672063420285650b7e38d4683832f14be0d3c1a6813c8397026c0e588590136072c32984ad108e12642f485490f11072e0e5878b0ca6) (ReplayFast.packedGroup 6 0x50229ac0490046050c29a825901761d3a29ac0490046031c12c858901760fac2ac85988177031c2c4802d041a02ec55a43eb818e16243d3872f0f4615ac1a08c4484b3031c5f6803d0ab21612045c08b01761e8a0b7c08518622aec60d40bb8a2e05ba01ec4e50b9614cc54f85348047008c1f585731592021c042833b0b4a09641708a090c8e087c1098cf71c7602ec38d85cb037208cc38887191a66138401e46478106021447a4259810602143998233192e35ec12c8d45043e35fa2d2c5450d4115ce71986ac87d738cc0a1873902861d4439282e10a8a2c3437a4143810602147198adb162d008e3d68737018e008c017801b010a00b402f87550a8a1c240a1820d04260e7c3d78e4105561d2c19b82331af5050e2a2870900be1d543d6873707d61ea40a18b850e950fae3aa808507d60cdc198874a8a8b020c0428ada80bf2adc33340498092017a1f5c083010a277c10f83ea8093012436c43ff818e031458b835087d709bc47a8708829716cc5d84143810a0cb45a4889c8093012418b8142809301240a1c3d91c3101260a1802b0632052c1f580490916175c2d883d5078d0fae062808302b210c432b414b863208640a1801b017a162c062802b034a04740a58ae70916175c2d883d507bd052e00d802b023a1a740418ad5149a052c28b89090a8a141432743c398be13dc63541b9810e16c41f84143810e0f0c2d8814307e22af20a1c02b018a0f0c09780c7005a172c1068581010a16cc5ce832d0b62021c041838307b23864110821f03720c5c1378143084e0ffc52983eb0ae60f943b985390efd15ce3cd85390f550ffe063802d041a021c04287770e861cbc3ae87a315c21bfa0a1c0870b620e0c04280c7018a16cc5ce832d0b961604041802b0286195c59a804902b22b9c1ff87430e5e1e1c3a78ba90dd10ffe1ff879f0e6a1c7c67e870487ff020c0ac85390ae2332c37341438b02050a1e1c3d91c6d050e0a183c307d71d6c29c87648787021c1e1878d0f5637bc3bf43c38a721e143cd8bbf0ee5050e3d387870f461ddc5df875c80bf017c32380c7018a050c0b785170f521e8c1e18e330bb20d621e1c0c7018a0d6c045430d868e17b2142c0c70b1105be0638589018e00b41068087185602140b78c2d0a261e8a0a1c5b3018e00b410680c5010a2e74196808b0e661e8c3a38517068e309a045cac9018e00b410680850b12022c0a1816f0a2e1cbc1a3874282df30942a68c2c828730bc2a68c448117031c016820d010e30fc6098c2b149e0c2c397405f818e0314042805f011603562d98b9c8117017c06380c5010a022c06a852c8117022c063858481ab16f45ce408b81aa2af4045805f0c8e031c062801b005a0c341ad8ad7102a2ed439081fb08f6308a06ac05f018e0314043808507e216fc5ce408b80be0314043808b157a12fc1f885b10b7614b42188a3881172b242878647010e302460a8c13092a10841c0808b07d619f476b83c2811730540438c13181212540458b0b0f05022e2e580871826020c5fe802f00360ff41ff8c0f0bae0efa02fc64700be021c0418079010a1b64564894d125a05bc33a8c0917fa302c60a8c13092a10841c0808b0ae60fac60b83ff15660f4c607408b850a125419086810cfe035432c8b87031e2d1c0a1808b0022169233acb091592253428780830056021423d8c05183a30cc1908285158e19d47768e8d13aa27846118147029a2c646034ac7810e31441c0841b078525364968c0d08f6310a496c5cb129a24b255cc3411875199e7198667162d2ade0428331037120560428814945f1c143d582330e91191e55b8647145e2ae449b8abd818a130255dc32118792ae606380c5010a16fc5ce8c1b010a30c461e832d157128be60d8087145d2ae6190874a8c8f172c71d85cb010a30c40418bb5062e191c10a8211186e09bc61082530d41191e2878c1b010a30c406380c5003600b46148533036e24242de86471dda2ae461081fb04a20ccc2d28b6e9573021461881b71836020c60080c7018a095c5ba85a5063a2dba55bcab70d991da6017801b0ed20efc1f28ae50f0528be2058a2f0f052ade063802d0b12083455acc4d0a2a30a2559c0c706fe1622554c0851862021c6238c4d0a9a1eb45f687a28777157c1dd4aa5889e0fc2551c1e704e10b7e16f810905e905d60d084d881c7038c20981749543060c26c4a9d8fea075442e4a99890a21420fec2db068222340e781fc952b15fc2cc4a8f868e17aa542c313166129fe19b8dff06c608b46754a7d84860cca53dc1d51e0529de0f5856108d129d61dc83c694e70c6c111496780b229ca492c8b5124a08cc4b34a7380b6017c60846618cc217c2537c5c717a9013e027889294db01541e34a658ad6154a4a7c561129d29862af83ec94bb03fc2164a5b810a0a6c32449df9b46145c6ac498d93be0d1c4c6479988461e6252cc0d30265295e14d824e94ab122471b4a53949e35bc6ef851d1be1293e5278d690a2635c2527c5170a2a37820a5c14b18d929365268c608297334c0a58cc6949b32f40a58ccc8e431e8438481d50e4128e61508584946f00c408e4a318812293a517cc4b092a311a330c661056128b60c3878f09b128ae28b8012944f023c3ef4a2383023b1a0c2c1b304a606122fccc6518be17e46314a1b8a9a08ba50bcd5b0616))) (q (q (ReplayFast.packedGroup 6 0x23c35041438abe050a11bc1a504b508d604181590dda28bc56a41a5817a2b740d2821781ae1a9a0d2c0bd034a034c40a808b042e08dc11a4381817a205404582378d5a034c06380c506a2290c19b86aa846b069457286e50d06008a10bc08b0dc62b5440a8739046a085c1198750842f126c37a41a58852069410b8815046a1a8435b86c70d7a1b3c56f86ac846b020c042855d15a5085e21480d7017a00ac00d8216834b10a406b80bd0056006c0d28217823a064a0d2c42903ea1af434e86a1102a069458286ac834b205435b8087010602140478c9919020f9409c874680f3205403c83e083271c4436e870f0e360f940a7412383de0e7a06bc0d705e202f4015801b02462b9410b8147023a053c21486bd0d6e0f94367414f810e020c0c981a51a4e053c6434217817a2b7434e412385e2006c0158123042e02f4041815915ce008c36382f505b634a43934217817a035c178801b0056048c041815915ce156417a859f05b60be40e783ed0732118439341a5810e020c0c98cc881af008c2ea80230b9e2e8c01186d30a7e0bc4015801b01ae0474363847d0e81050e1dc841881af2b7405ec2350da602f4011853f011a1b1a06ac0230e3e14fc29e871717ee1c6205ec235028603540c38023010e020c015801b046e02f438f87110e1e14fc29e87170e32139438d8a7707ca1bbc06b81a1023a1b74190808f15ce31ba06bc70d0556085a05ec0c5017a035c0d28aeb046a035c06a81870d621b4c35e86b70d9e0f9417a83670b3a16342a840d7846e06841c080d7003600ac0a1811d15ce0c86243874081af006c0158143046e068408e80d5010e021406b8cc319c633c41f5836d066233bc190873f0e760f943a343eb8106319c0438cf1010a338c674854504aa1c0c37c83e187ca1f421c0c23504b71b4c5718022846f008c11b8ae3046a1b4a11bc0c5017a06ac11b808304b315845e14237818a02f40d3809b018a02f458b81aa846b031405e84310356069c56b8b1715ae026a10bc3670e1906e624384548287031405e808b035610c401181430d8e14fc369414381161ac406a808b018a02f40d5814303ea031c16b8427010e021435086d30d9e1af435b82ab04660f946be4143902a1ab206ac0c5017a03540d2808707e216fc47d805f818e03141ad805e81af0dac55b40d5804603540d08b0b094e2b9406b8b610d61035e341872681ab03140158ae5017a06ac045825a81a72b94041802b0036025e0ae811e8047008c36c4049902a2c5a011c023005e03e401183cd06fd00ee2ae82c90b31008e0698097102a031c062802d041a022c1a880230e961ce43a1831701ae277a011c0970116034c011806900761d54024874e81172054590403b81a6025c011806906ba00ec36c8049818e031440a8351005a08340438085062e089c0a181e701aa38ec0dc84c10b12294c0248d67092a022c37c403b818e031404b881506ba0d44069802d041a008c03487a90e5e0c5c19b82270076079c37f82330f45034e04b80d302df0c5c584414381ae0d1c392403b8106021401d40d38a1e025c40a8023010602143a58737028614c4348816f162e1c241ff8755066e1eb4119803b992e00ec0698087010a36243288d8682df020c04281e7024a085413741438046025c39b88150e96143c17880c7018a021c04180850ace050c1288b1f03ce07d43aa835104ea1e8419b85630f5a085c0b782370f01085e3d080870106329c648876909ee328a0b7c0d30076296430284a303ae35343288d4e82871cdc3a58b150e11050601d854714b214143064097812e1b6206bc33b06821c8a06acd350a2e34ba04bc09715ba035406b8e370b9600bc00d89330d621ab436688990d9d035e06288a8812f035406280bd034a025a06ac0c7018a02142ec80d500bd025e00d802b023a025c573848b01ad025e00d802b023a025c06bc0c7018a020c34e88cf0d560d643588341140d025e245848d0d76242c360408d8abe0ec420c408b8e7e08cc3bd407984661cfc1f2873a8093012428a85131aa501266c985171aad008e02480c70046022c03c821d042e0e7c05d407989ca29dc04b80d7018e02f416b808d073e083c03c40d789ca031c06280851c662e742d982d11201025e272809714ee2c5a05dc5850a61025e27280c7018a0d4453b808d818e02f416b839f0436096439b8ab90ea9022e06b809707fe0124011808d018e162405d808b1551025e02485c5017a031c06b8023012e2c0416b40978092008c06b808d010a2c5c04b833281af01242b08023011a031c0628083010a2f0c53b82c90b7a0ccc1a880bb07d61d3a046c083010a02342b08bc314ee08842de85af06660502046c21d0442031c05e808d05ae156423485bd0b5e035c0a0ce3b018e03141a8802d041a1cdc3aa874b0f520cdc4ef40d7818e0314042835906590236042866705a22c5c19a83330ebe1ea45e787ae8047031c062808500460cd404680d7173a16cc2ec87ad13fe1ea206bc0c7018a0d6204bc0bb0b6617643d4408d804601242e280c7018a0214272854507fe2e742d98b01120101e606380c5010a052c5ce40238092021c0418079010a050c01185350d321cdc3d687551c662b243a5816f066e30646178bff187e30d46068235046608dc06b841b070205b407a809707c217f41f28b87011a) (ReplayFast.packedGroup 6 0xcbc12740e78a4614ac2e040e5800a11ec6398477097e134463840ad804a00ac07480ce80bb01740568c7705020ffa05acc73168e31ba056c05d04f200940158031000a033c056824f18c609ec63280b503b2183205ac2d30b0502b60158279004a0174019801d00622bcc5788e2b015a08342908526815b017413c8031000a040c2288c59041a14a4636847b098231ca02ec02518c2004600282cc801f001414a846101cd00160078c65000a08845fd400f98ea00145fd800d18ba0394630816304fa03741ec83cf18e231b428b800f084231cc0c0847718b1001663a80e518c2004406c8c5d02f205ec62c8c5b18d20c2c118813b1c3a00143048070802300440728c6102c601746368517001e0a243268c6880bb0174637808101ca31840be8c7300220f346388f8f10c205dc634817f08ea316202ec0e518c205f40088163079231ac7c780410c06181430580b5094a134c06a8c7700ba0a0c13e8c6318ca03d4320405d81ca318402e8163083202b206ac28b01a903d628783c918d60f346388cbb1c520ff407a81c10786150c24083a081eb12440b180cd049e0c7462d842d028a16fc07a832f02fe3162008c0b302fa31cc2108c6d002206463018f8e82fb039463081630302060c62c8f3b18d1004674580b501720394630817d0a1e242409a820518c606bc008819118b20c2c634818318e611d41e5419182c603340c08c5b18e61074637838d049e0fec18e862682fb02cc0728c6102c60644634817d18e6060479d8c588323060c639817d883a17bc63740e587fe0394078c0dd01b631740068bfa81cb0334633821904222fec62f828d0c163a8c0df8c6901ca31640bc8c5d175606446318251168503966338219037e31a413f8bfb051a182c751817d18e6218402c821118be125c05a8e4d01ca15f463b8c5d01e20ac423d825318da119c63141bf82fe193462c8c6d01ca31dc0df873c81e3058c0bc817b0462316462d80f118d20cf419b807d028a12cc76d464d82fe060c43a8c58892f180c146864c856f0a0415b428d87fe036c7c7423182f2125c62c417d830605f414640e581ca05ec1188c5c8c9b01bc5fd40e580de1064072428d8afa3172072cbfb18d20a342be8c5d02fa316c63984250c9a00fc62f820f01ca036c632464d82fa31cc212828d00b6058c05680db07ff141c632423180de060c639842518b6058c5fd80d907fe08c22bec5070af9125e24b8c5a8afb0334632857397f631a41af827f01b20d4462f866104a2094c5a18c628a0f085463342b78b1a0ada072c07d02c603947c4423188f608c463643ff851a31a40bf818318b231cc23d847518da0f2e1e68c70846301f47c48475008231c41e58c6a838f019c01180cf13b209e414e829318c6318463281b7046204d406d864f0a0e15f42a683ff18dd06fe0e38c63037e317c01680270c9a14a40ec857318d9193601a80f918da11ec23b8c7318e2060c5b640b184f2019401180b10a1e0d841068c63006209ec6328f0918b211ec076861d18e502c6058865101cb00fc306406f8432319a006c00d07b231c2006cc75079e31b401180e500c201bc0668477001901be326806f18b211d46394231804614541188c76894701fc0db8b5683b307640748bfa83b306cc0e7852918da31d428780d1007e04cc328860518de03b42518c6504a6076451883c28caf0da42ff45fb84f6094c33085fb1e79191e7c78bfa8c1b319c1088c5e81cf018407380ce8bfb05a413f8508859b09f41418c65059a318a2ecc6f71f1d16960b28c5a8b3f145c63a45738c3a21d21b7c36f18cd154663282218442319a2a3c2530565151603f8b768a6b28c463544d58c3a11860118c74883301f462d40d58a2a000406a43ff80ce14544ec8c63036e242430a8e8b04a6180c62f8cbb081231ac3228bfb03ff087c633400d9d8e3162000c001001a07fa1f5c17d09aa12fa1f0c65d18b10e060978c5886a30844633425b82c63b1a11bc55d05922a8a11ac23513160d1c4ee423586820cec4bd4217931a0d0419d897c834b2e6c115419383260cec05e83410f21064e3c4848502b326241a389da82a7275c3ef414f967a202a0a1c7d30f6204343e440d794d22b0206ac28b1701034e49587f8817b0cec1a08978812f0464385407989ea1682011c023010602f406b81a5046e01e404b80d50e221c7c38d80d30a7a056438c86dd09ca2b5453b82330ddd035603c8237034a02f401180830056006c06a80d304b61dfc29e87770ec605741d9811e81ab08dc03c81ef060616fc49b86bc812f01e405e8217102a1cfc56e808b0dc20e0439c4079817a00ac00d849100f2035456e811c80f301e411b81a5017a008c041802b003620543a487470a7a1d0c0f78bf70ec61cec0ae83b307ca1b8408f814e80f3124404b807901ab02f40418159034a035c06a819280f302f4041809702b208dc0fa808b00f21bac36d86e3170a1b7a03cc0c7012e022c062831d046e02f40fa8023034a08d429e814312860d442af849115aa053c52186b100f20cdc39941438106056437487a315ea1bfa04bc1a5017a020c0a1809702ba1bb204bc143046e035c05e8023010600ac00d853d02a6025a12dc1ef046d054e041815302ba1b720a9c1190dd207bc1d987628287041c11b802b0036051c09c811d023e07d40a181530d6e)) (q (ReplayFast.packedGroup 6 0x600a8005000631dc0348c6918c209f40068bfb01e20004097807080d3004c6368041001a058c5fd4041802631b40338003002a318413e800d17f603c4002813b00e231a44ec8c6300d231dc1e48c6b008204cc3018c751d161454484406980d231cc001801518c209f4078800d17f604ec0388c69002631b403384d480d3000c00a8c6104fa03c40068bfb027601c4634801318da019c0028425083a31dc63782a11d49004e0008005002602dc0978068802700345fd800301e20054630827d0b3e004a034c003002a318413e800d17f603c462c80690a1e01bc63b8013084231cc015847718e2057c096406f801a2fec001801518c209f4078879880d3000c00a8c6104fa00345fd80f100b201a463b851d08461b2c5bc406998b2000c00a8c6104fa00345fd80f1000a31d428b86cb0c2214442ee8c6f18e600ac034806f18c501a652d85db005210a41fb401580d20a5c631829f18ee000c078800d17f631d42c6835118be08ec00a854d0cbe31bc4308a310c8a31aa034c06518ea001401180ce807f0944236401584f6151a001cc6518ea05e40018023000a145428b8c7718da0a543ac4003801a2fec001806300ca019c62c806918c231b404a872d061631a4633821b18be00fc0998603002a028c63b409598ce000c04a806700ca14c4636806318b2028e32b8874812b00345fd806518c2018c0348c69051201c2037c5d91211000e0bc8023001a00145c180cf18c6000c4848e8b0c06191c006c55103fe31d404a8c77004601840748005019e317c0378c750b1a09e4078800d18ba14540d881350c2a3a54129865f18c615dc14c8c68812b31d4011806101d2001406780f1054a003462e8001053e0a6c1508c6118c631a41af81ff18be17e40c2809506160e0200ace8b1d062d4400a898e80e331640b983e080d3316401180f118ca001403480030a9e31b406c8c5d01a201c4316887480e303c463280d906de3172001cbfb027631640788c65052231841498c6906160a5463b8515051e318c4848e8b0c06192c70e80af0256000c038405d98ea008c1e48c6b17f601640338001000a3184008805d18de02b463b805b18ca19143018e8b016631a405a8c5d14b6318c15e830b0146316205ac0f1000200140b4812f07c102ce0028c750046019c02d8c6501e20a8432480cf190a380c62e8435016627f463940b382d627da056c05d18de019c6308bfb079231ac63a8023000a107c05680cf01a203ac06a85a518b902b663a8c610a2a107c5fd8041000a030c0e38c690166318c1478c6501e2035403ec17304b6316202ec06718c200445fd83c918d6010463a805d18ee145403e80ad18ca0a3c63180b392123a2c3018070815b31d4630851517f60a9407886450b1a0894301860b039e3a2c751890904be0aca03ecc750046019c002807c80bb0e340338c750046001402e807d990a32ea02ecbfb18ea0f2463580050046019c02d8c650c8a180c745829b18c61804484402b98ba2fec02e807d18ca319c01580b3016e019479d8c6080bb1184002805b00b901f605980b7000a01946308b8b18d23e3c2ff860906ba12f40ca84c3097d017662e8bfb18ca01f463080ad17f601742b940ad98ba2fec03e8c61000a017425f800509a210dc638860f0a5211dc636407d80ba02cc05b80b9000a2e2c63485ff06ba12fc2618437032a183c25e850f12ad017614f82a118c22e2c634405b852a2f82015c65718d1003e148820c800304ec62c800101ca31b2000c13b18b2016c02e81770302003c0008c610a5231dc63a8c5b00fa05b40568f2b1d4600ac634850718ca0d0415b402b8276316402d800f15e22bcc0c0800118c2316c0b6805d00fa02b47a88e8d041603bc019801d004a00ac002835b063a38ac07384511c52130405a40ad83020004630820b004a00ac0028f2c800304ec62c817f005604ec62c8177061631a402e81810a1e003c0be80050002153c6324001815a2fec00781810a1e01740788001170105f6149829918ca318c0788544815b05dc09d8c5902fa00140c0800f027631640068c5d02ce02b4287829304160a646328c6118c603c4251417d98d20c2c037c06f18c1003e00783cf17f5003e00780b31f1d003e09d8c5902ee00141e68c7118ea11d4639817d18ca003c21984be801f182c75186031d1602cc0c08177004a00ac00280cf035e3184294829d135e31dc6348c63056e0cdc00741af8302143c0bb813b18b20094002830b121231a44ec8c6282fb04ec62c8025005600140be4181806603e20bec61f01da31a42f9830b18c105de0be8e1d0c120f3c5fd817718ca03c47c7417d827631640be817f82da316a0bec13b18b203bc0954177827631640778177052a0a44149828f18ee31846348c6318ea14541038e6b0c5618e20bbc02b000a153a007c17718ca003c0bcc50718c1003e09d8c59061606dc0bb8c6502e601fc02d805d006605e432a8edb047e15e463b800f10e22fea0bbc17718b505e674a8601040d05de077813b18b205cc0bb8145092205e4630830b096a31cc01980f90a1e081c32583eb1ec20d2c62e417980fe05e409d8c5902e6016c02e8edb10c2319c10c821117f617c462f4179806605e429480f882f331dc20f8e2918dd05de3188861079e191a06ac0d518e9058e00281c718e904ee0028ec681eb) (ReplayFast.packedGroup 6 0xff600c84ec81d30064074405b8032016a002c01900090fd600c868c87c300644df43cb80323842058c01901610f0e00c88808777006431043a180321e721c0c0190bed0df600c87e486df0064642435f80321d321a8c0191c550d2e00c8e40866f00641dd432980322c92193c01913b1067e00c819e863b0064303430d80321872185c0190c3d0b0e00c82c2860f006470740cf8032033a15ec0191c0500de00c803684eb00642b7426d826a132a0a5c5930bc902fe119855280cf11f47164065820e1dd2031c55b15a1018616282ea80af158c050827480530e6c5f5402780320c1a012c019022a21da00cc06300320c644ca8019091a386400cc0630032009c16280bf132a06842138b2c80331b5400c8025005204740138063058a019c030869f0d36175423e82bd07b600ac1cc89770d6900a6031831300520c1403280670602052c0e78537004e018c16886d10d8623cc36440298daa009400c811f00c6009c16885d508fa1b4418e86c30a7e0c9a013c6d50696239c4ca806700c20f6c0328225005200642138027077e17142818b4a804f10c4033806107b60e640328225039e0ca40128019004e171c1d98057169609b419b8351023a221c22a830b061a269c57e8a530eae1dc41f2879686a32bb4031434b80c60194030831304510cf62ad86368193032418143378052158c1fb43278ba61b5218ec06700c22c6a15ec4810d710ade52a8489171d032e24883f4819316fc1e04063932a0324031848d0da90326473806380c6032415b406380c61b22064c4310d7e018c03380650d9214c42b38d6c80c70c7403186c3019603241ac850f0b0e1abc36886a90a7215c41a08ddc80c70af436a831d00c2019c1ed83b1017e10e468a85af00c6032c032831714ee0b5c11281cf0d522234351431d8862265215ec2bd0da214f42e942bd95fa019c03085d507b60af436183b30d710a361468d10861b1e9427f8794861716ec2d8806700ca14ca175c0a10ac609da031c30b0d720bac24380630d510bae35f82eb13550c2e17586830da9018e35780cb01920d041ac806285ef26c468442d382320f042df830080c7018c1698d0508ee369a169c06700ca018c16942eb8a36261a169ca171a190b362ae8ad0857b121421886be856f032c2c2896a856711ec68f42b1851a343a150c5b1091619e214dcddd1ba215346c74299977a09c214bc08f00010a4e24383e2852315bc1e0428f8736101a146c28d08f611d46e4428d9b9611dc6e94289878a1a42141c5df0b8209fe228844f006d09ee240884084f30214352426b9b7e26d46b042638f8a04343f942618ffa120440542198ac208640f18b2484b716fc225844d0e9a1a1211fc47308ea3432051c68b07ee028c5db423b890e2bec1f1844d023908c609c8f18843308641f74221820e3c8210cc68d03ee0fb2103c1db03d200da102c837021a1fa20ffc8430f8e04343fa41d993e214f44f741c7813e04720e1c36104dd05e60bc88528293052445741c186760c9a0dfc0eb000906f61f98aa4836f15644dd41af8ac62fba0d2ce8904c5055e1658a0e803700bc00d40b782ae02da0cac5ad0b6a160429985df1c5228e401c41918b6a16b429683cf0a5e17842ef842907f200e44f1843109760d5c1e6834508ea09aa0c2c2eb1c09040600e81008037006c4994181834a08a2029c053038505fe08b811109d905f62408e2c82f31f0c41341778aba18da0b9cb350b62175a0b6c2cf033a0de20b4c4ad0619040e06084be81f703ec081845482cf2d040de845482c71dac533414d8ae2163a09dc89514621a2a09ac563167104ce2e28642825f0a7c114412d87722e22095c561058a32da087c10f159a15d4567410f8ad615c4565405d8ae20172078c29d041903be09c861881d30b0c1ba40e7859e0de2072c3b114c1037e03388a681b3007c018811e81ab030c31440d385fa279a068c7c1107a04343f740b98aba29ba026c04d19c102de06f80a5809a029205ac75f060102ce2ae81e918f902c64a488d90d1a2c9472a40af87d216f418140ad89ca1a5a051c0330042047204aca99113501fe2568a9280fb12b454b407180e2215c23f884280e3120c3be406f905a20c4242883480d30b2c1b8405d8a72163a02cc2dd03aa23841198701029a0bda01fc2e9021e1de2015c3af07c500566ba830b1a39004e22a83d3078100460c184be801b22fc2f4400585420982001c0d306820d1c406400180060044630800118d209fc1ff400180223184283801118c200345fd8003017200040688c65050209ec0028c7718c631b463a83610162143c637837d0a6900460018001017e0042002c00304f6318c1408c7704fa119c6304003800203ac001800d18ba00ac636805d0c1a00345fd801318ca000406880c3000a17c4301860b1df63a8c01f8c6317560054634403f8c163a8c0098c65000600ac636800101a2119c63b8c750b1a00fc159402b82763164000800d084610840758c77005631ca020c2e5060500560d985fa800704ec62c8001083200540b38002802b0004068800d17f601642848190802703b4000400381d63172000c041002631b40338003002a318413e800d17f603c402c8005000231d401180cf0536318c03f80691db6218432283c918d501a6000801318da019c0028c750046033c150807d18d1)))) (q (q (q (ReplayFast.packedGroup 6 0xb7c00b85590046260c1d980530b762ecc1fa401788620b7c0c785590046005c1b382ad03de0f0a00bc42905be17142ac8b39002e173c01185d502a6025421a80b111b20074019850d049a029c0db83530636064c2f58c9f1afe145412a82571ab236641078d48836f1d4c0db8567039e0bb42f58801111a0d1c491407f896a01fa1b3c5bd05ce0ba41948b6685bf10c40c7834d002e175423e8429167a10d41b3811905bd0d9e23283b706cd119629d87db19fa1fba222c31305210d36218801705e70d342ea42a9997628c41ed418f886205142ea847d031e0ecc1dc418f8baa005c0a2818f167a0aa429d82f30a1621ac2ba83dd094e2df434584bc855320941a0852106c9063e00b85d5167a0aa40a2818f0a760ede3f6858310b1063e59e818f06cf120c555418f8552063c3f7434d812a14ec27f42f385e6119451e4343937212144d242f38af22ab42628a3c85db121472942a989360c4c542817b054e01dc0d342a785a2096e115822917360a741b840178862005c14080230baa11f4153811904b50a9e14085d5002e257c153809b08fa314c1548f211e06041c4438455087625c427a823509d90aa640882a919fa1f32153c2810baa11f421480170136008c03782df020e314c79082a685bf0f8c502815e854f314c4af8811054e10ec154888d09ea2e62154c48312f10a9e20284990f950a4608c82d3060206261da83a50701045608a81ed03ba0622140c4310289045617f8305022a0e020c4c02507020c020a2c5cf00e21752074c2d116620de40bd835b0afe082c4fa406f818603040ce835b01d1005e00b8123086205142e7806f0baa11f403882a90f6505160a287b500df10c42e7801700de0b9414085d508fa01c4154869503110a060a2806f0baa11f42918281066a0a9c2f64281975a005a037c29100de0a042ea847d05530a9c5b042818522051400181899c722002037c291028a0aa42ea88a30b162d841a084c50bd62c8c212828101ba0624214806f0dfa1bec728406f8b9e01bc41c8ba519350aa62ea81930d06164a148c1450522000c2ea85ed08fa0a9e253813b0f150a4629185d483a30b9424e4145802e126c542817b086210d40d3414385ce0a4200bc01717ee2e241cc8143028a07442188b890732257c2ea817d0b0d0746011801702862e241d383b7073e10d43a9857f0ce611844af8bf717120e640a287530ace05f42a84145922a21ec4bb88ac8287005c1cf81cf12be050c44686831109050e00b839f039e2e241cc8bf712be22340e78bc7117a25dc4c94017802e17542188c52802f005c21886690f79005e0a18431028a0b6c214850f0b16063c2a085d509a60bd423e81070212042c50882f3110e005c0e887d8802f20cc42c884f0d8a211c2558017088a382a0c7c2db05e613d40a8c57d0b4105161a684290a1e162c1768541132e230c4e1872b0e52262c343850505be023c74684d106ce22bc1b28151054e0aa41a18145096e063a268c18b086226da176c2ed0cd210c446042ed828607542ea82f905e611f4083859d05da13f21a6c143086210a41a68669136d0d363e581d509a2266c4b1822d1e060bcc4bf82d9069a0cb2268c1d505f21754083847d110e1fec047896309a239a41f287fe89a31534201414388521a0c0a1894710fa22c43f88935122e2c3c49084d10baa10c42c344d192ee13dc4b1822d06620d36011834f069a13422c9c9851c7226820a1c68310e61a0c0a1858f911a1ff20a1c1d5028622f22c6c10d10da2f422c3c929098a25120a1c2db02860bd22c1c2db162615f621d8404865711a4138413982720caa262cb61068213141b2441f8682107a2bcc98b111238e44db4573918622244bb89968adf0e643b14001824200020b0c05102c1154654789208a8f2c3c50045458342026a14ac2950451150e1d58cde8a6b03f408f45338fe20ef429e893b07ca254a297c3b3090e0ee2294c1ef015d0ee601183b9078e112c22681de89d316f426d8553046625cc49343bd927e1fc41f2895483bf07c40ef80368573279c15c83e886170dcc18584d887730fa42dd83c6815f008c1f480af09ce13a423d43ad818610e2029c01d077a0ee41d685c500460fbc2dd85b50b5e014a293c78b1b6d148e2418481143914863e0818b10a111a667c82728773008c1f68469077a0fd20dfc3b9119629d2034cb65004625bc0df80688a3b10bc0674511916621fa284c4811079141e54d8abe89ff213c242883a87430e941d044ed8bda3c7c272c4b5152113560cb8b2c8323171c0cb83750b2a06442cb4143967e07540a142c380460b0c54a80ce82ff16ec0bf801289a310d40674243848609c225eca330ede28a223dc11b08f512ce536845480a7014c1e044a589021f9a251c48310a9125e334895c88f7044c01b4467890220ea0d1c443096a2cea073c1a301cd11861dd83ca886f0b94189812488670d1c2574423950a126c210c17b1c7e069a20fca2d06c9106608c809704b5101e050815c87ff08cc3c04303868e17b42538b9e84b7096c22a41f38b8e2f620f0c177013503261e080c9089a112c0f981e1006d0b1e15d82c7019d0a4606c830281c30384054401980320a4213cc01904f10a0e00c828284ff006413f40538032014a12dc01904b5081e00c82068433006410c417f803205fa0dfc019037d) (ReplayFast.packedGroup 6 0x23c04e40a38182135204ec145013a016c051852f0baa11f44a785cf094a1d844468107039e1d8c0b0841f0c69028e29780730a7a14242ea409d813a008c05183550b9e175431a847d083d027601183b306422bec057811308960c1a048ca8b11d62c3c4f84073802e027400b8809002e0244085807302120542085c52f012104262438418814716f417382e9065212c2039c0170146016c03983b30a51028e00b80a3101103ee07d8130814702440be8017090e028c4148b61096a129c09d884a8147005c3e2805b0122005c011817d015a038c0518981034626ca051c0170046016c048817d015a028a071c487112a2314059cad9074a0fda051c0a3102d02b624383130b922ce421b81c50aca07740f682751a31028e18182311095027625185d4812b07e40564091802e01ce13d85d480d3120c400405b80d201cc2af805b11ce06fa02dc06900e60ec466f84e709b603940e78017084e2fdc215805b004607c4048853d012a1fc445a8be314ca3484116892508c224c204ac88d111626941a1858c8123073c04888b90fe225a45f184e88123024444f87451141024644689bd135212142c6407380d201cc047c3b311ce0ee2039c0730d061f9a039c0730a7a016c0348079011e175424087b8811f0b6c2ea87611796042c084888d039e023c5438a5111d215bc4bb408f97b615ac466868906920b6c508847108ea2e6418881b509c6024203cc5cf04c21752039c01700e601e4341894a80f3175403c8481113d01e65e9884080e724744d486f1111d01a6034853f019201cc21380790166175423e80e280f326dc68189c280e7032402d80690a7e01cc3f889390a222f6c20184a707ca028c4a84073819201cc243806900b614fc03c84050892064a03cc57313860e642b58895191626b2039c0c900d214fc00b89fd014617542418aad1c122a42034c07300d2005c21383af012a125c04782db111a36f403c4095937a055c349408f812a1752039c069002e016c03988b90fe224fc4b2888312ee023c27b840312c60ef42a68731014501ce00b805b00d201cc2ea8761111a11f40838887013a0e6427b82930129027604e8cfd121e23746fe88f6813b298c0db88a480e7231c4e2888f133a273c0ea808f12c6100c2a683e50bd226cc25380a280d3005c02d8073084e01a2039c09d02fe22e449f896500e6252a0bfc2db111a05fc0ea84f710f23394475409d938a231c04e888f174a26720dbc9771209038e46d802a80e72e94441405b80e6038c02d418f8776054a0bfca8317962292039c0730192121c213817f05522b640c7853f032721644198ba1108d063e0648017101205463f982db10ca216c26f815080e7016c03980e392b6038c12c417d8baa005c2514157890626f2059c7f11a06256204ac483155d01a600b80690ba9016e02d8095084e02cc1d7815711ce34642258b3682af0f640c940b3835e0bca04ac0b3012a0ecc4ad409580b602cc04a848702fe0aa40be839915b2005c2e78e2502ae10020bec487166e112c57d4157802e055c29985070a7e29140fe89ca82af14ec29e818f12c902ce02d85cf019207ac4ad839901c602cc0db82a5002e05f40ab41b784de0d84539417d82fa076419d8788816703244ad805b03c6008c194856103d6173c0a980b3066a0a940abc01706c6055c29e86831449055e3418a2080b7253c0ab805a83270ebc2b18d1900562314225844d038e387a0abc42700e7005c0c985d480b7055c0db817f036e175423e894f002e055c02d83c507922bec1498895020e01cc0f4853f0fe60bd479082db130101ce011844d040e16fc2db85c70b9e0c6c115833304ca179202dc0170b9e008c03985311282016c18d822880e701cc0ab85d508fa0f6c1da82a9036e253c00b8023041209d40dc810707e207a429f87f31e4210144c041e9846a07a2039c1570baa11f41ed83a5076a005c01180730a6228e45aa83ca80e7055c01183b50baa11f415481b7129e005c1058209057a01cc12a8153066a07a429f88090fe607f441441e9991a211a0dbc0170baa253c0c9c4a3032314fc241884e831f28fc0fe89c482ff01d41ea823a82af253c064c0170baa119c29f827a813b26a429f89a280d3380429f84fe802f008c00b828100d2055c08c80c9076a0e940f3837c80d3005c03482810aba10a404e80b912de0fe44378636813b005c1648069050215742e7802302ae027405981db04ea004c088831b040e0e941f083d900da18da0abc0170aba01a4164842902ae10d411c832a82af00ec00b4069885201a2039c11d006e0e9400c4069802e0b24140855d004610d40f98073032625bc03482c302ae05fc31b81910b5a3914088804b036e084438a820682af0b242ae8157031e24620c9c0170b9e07cc16482810aba008c0c9809d0532076c13a80130222081c1d288e707c1064e0f98017086a0a042e78023055a07a467c81db04ea10d4164855d03260cac5de8531171a0f241e342ad8592157414c41f3802e07cc14040738aba0b240f38237036e2ef41e7853100e62b42059ca7306c209c204ec09d01650a6614c8a7284ab0fc420585bf063d06de14c822483270b242ae827704e6076c48c418f803e076c4b641578aba11a40ab4153806600741a540958cd2213c29d885080a727b44d18a8111ca2e1450f4017831e)) (q (ReplayFast.packedGroup 6 0x389c2de85bf05ce023c2d985b9002214d403a82bf054a07941898e270b6638ec1e6847d0d2200962b3802480931f1c426880b01de2062012c5d503f900460738ee9058a00360d085e502ba1054596400b862607c40ee81e703de07b4005830111c616cc71d800d08520b443478b310846067419a846b021603a405382a707b201c46dc834d11f23c7c47f400d8626002c18085b31c7607c40f3804903da0e042de85b90b7e07742e4806b00f203c4006810b091e01c404b8229079e39740af85e507460702006c06b0626002c47181f103ce0c0402481ed070201e400885b31c7616fc037838d070606d479c800d004901be189800b11c606d418981f103da002c18081e700920e0403580110b6638ec2df821d00de123c05d83db14620e0a037c0c913f101ae189800b013a0c042d98e3b03e2079c02481ed070216fc47181ef03ba01ac085848f00e201e4037838d012e0ddc0cb84bf0706149a04bc2bf059e033c05181f480df123c0378377032e06741268581012e0a8c10983db07460eb204bc36f014e057a037c20f012d01ae189800b013a0c042d98e3b03e2079c02481ed070216fc0f781dd00d601bc03c820d0202025c06f83df13f201c40de81f482030ddc07b8455085a060a04bc21d07b60e9403882f7029e36e203cc5bd0b660f14480406f8626002c0f881e7060216cc71d80490b7e123c0c483c080d70afc0d3402586ba08741b684bb0f1632c462b8d4300d634ea005c1f105f607bc0f381dd06260d742e48049001610a4168868f166202dc0bd8079028e009408c809b00de11ac1ad80e90022001478d82a707b2233c03885cd168a05c404b88bf069a36846cb8caf036e08ba03cc31300162cc4347817b00f1002e0f881e700920774080802503da002c051827f02f9002e18981010232002c467818380e207d204bcd9f1bd632b46f98a1b1b29002e18981010232025c005847d091e06e41b88187066a060c03e84c910a9060e2f6807f979e01fa04bc1f10116040418e81e7012e113c051817d897e10b204bc101012e0c4c5848071091e07d2080c1f100160bec0f383130ada06d204ac2290a560f6a022ca79095e29c2005c1f103ce011404d808b03e2011418e8097041e07bc0f38313013a025446780711b7207d4051800b05ee202c404853f1005028e227817d014502560458045012e0b3c15f8313091e38ec2d88095019e065c21681830319025618981f1008a025c2478e3b0b5a079c0f782bf048e022c18e85c9012a081c18981f1012e123c25d81ef1612073c0cb8e17031a0cd4104820b032204041c68b9282030c4c71d84bb0b5e16b42d8810107462b440ae81c1881e0e5a080c3f91725025618984bb0381011615f808b008a02540fc854e8177123c0388526812b011405d8313012a2c2407c409583e2091c022808b01760d7c18981e703de04040ee81ed012a083c16782bf043a17242478071068a36e428f81cd019e297400b818305ee202a0e6c071091e38a425d8017039a22fc0ec41f9869e2eb2022c1f1011602ec18981ef03ba07b404a8f39043a17240fc83db077e102420880450bc907e60f881f901ee00445ac41f983e2079c2bd81f8841712b403f853909c9082678f885483f30c4c0f881dd03da022c05d8095091e2c241af80ff03de385c5ca8383048e073c3c58b93032102ee0f88f39043a022c17d81ed0b9200cc08f8027074a02ec46781f907b502ee0f881ed0066047c245808b004e172417d821d1e7207e4189847d0175081e2f2836f0ac907e61e285ef0722173402285c0817700cc08f820f057e087405d85cd03f2161456c8207001b005c087800c840f12ec2e8810f117e37da0fec59110d107e61ca806d0b8107d625d852683e7244c5678a0d161e274a0f8c31305fe16cc71d831303d7071402d8819101605a442b41e98f961f343eb84330fa9069648289c50a8e2b0a022c039067206941078044839b07344e841e585fe089c173820c82cb059412541b79bda06dc6cb41e18bbe23f20eccdeb1be615346ca40159baa00542a541cd9156282c1188aa6838f12d442641a7834e0dda04ac381012907063c58dba837f16c41cb41bb8376145428b8db28377356c2898d6283730c541bc419190ca064442f41b78a9a37d20d3c0c3019a069a0dac37908420dc20d1c55f0c6d064e2de8396812b11ec180407d896a01f200cc3b3012a1d8c17e8018832323cc42c405580aa0c120c2c5df026505260e081491e4100660f2801882530cfc094830e82ff00d416482070aba090a0bec3f307e105d65ef881c82c32b0c5bf8abe82af098c42040f581ea0cb20a8c5591c2500fe0fa803f043105163df8c9b1045025e04b8444827717840f0411381c60cda085c09705210426019850c81c7139c2a140c988960ea2057c02d030902b606e85fc80ab015430d409d837604c41748300812308240e6405780ae0bac15d824e811f01a457d407981d6069a039c0911351009e18985bf089a112c0134069876a0e9423d82750371016e2e98017802e016c034852f00f101a600b80690ba9016e039853f1006005e2ea8073011e064404e808f090e01cc29f801700b621645ed88cd094e0d040ba8822802f01cc047853f015e01cc29f808f013a005c0848023015a038c40887bf0462211a057c8591332208a04ec0c9011f) (ReplayFast.packedGroup 6 0x32008ca391a490036003816f00b620fc00682ff024a23bc33d83530116159c433881910ba0ffc3ef400d82de00940038079022a031c02d85850019002e012800b05ca049404d400b804a001c005806e801b008c043808506a61eb441f829a8017002c00681e700e900360058011004a042c022800d1c3238ec23e85b30602041c6628f1f107100461d38150801b0094003835300c6002c01a824d008a00bc02d843500be00341cc8389070e0e8c50285eb0fba004426e84f909fa144c6e38d87194a153412b8910801b009400380630016016c0858353008a00d4126802f086a0dec010842906a6017c05385eb0fba003400884dd00920e6c27c8d8509fa328c0e78042809328644cf88df170a29aa017c05b02160f140478071091e00ba022c025000e016c085883f1c3238ec23e85b3019e0c02017c06910cd00464868acb161e2732006ca8d0aea2a22005c00d0746018c0068025006a00bc0718011000e01240058053008a0692029c007001a0d4c024801101c606f425d80531bb2370c27b84f30175014e03f807c8017038c1a98ddd037a002c25d8dda808b15ac51e8161138500be0f3805680230034031802509d60e8c1e280c917ca023a006c035000e0d4c0068045009200440f38053014500460068045000e00bc1e78011075a153c0c0405385fe16cc00783d1070901161e2800d806a0114006805500a604940f385b3001e0f5c1c24053808a003400383d500a5015600380de801b01141c5800700b6018c5f28289107e049400681f2808b0094085807700c6025417f81ef0192027402280b5070901160128077012a0bfc003812500c6032408581ef013a0c0408381cf08fa03a4022862f072d014e1d680550301011601a8021005e10ec13f845d008a014c4798072819313ac0df852c816b16c42d78396813b001c02d810f107e0d4c04a8dc5024a035c5e781f2812b16fc0c9407780c60e5404a8be5013a01dc21c409d93f20eb40c04095804a001c03180df011f0e2416983950a620a2429682ff091e084c107809480c70094003806300df38c408a4063804a018c03780350e7a023c70c8e3b0b9616241e88294811f001c02d838f107e0fc405a406f810e0e3408a4063800e0d4c037809d0072018c047405f9406271c02f8906811f023c0b78580811f001c1a9809d007201bc568805b0c76250441f808f082e00940038bf2811f0094169848f011d02760378429004a001c2c2863b12820a7c04e819515a102762078bf280df159c0038025013a01bc70c8e3b08fa16c42d985af0b960c04083811901de0e5c1cc85eb019210f422f40ef850a0452067c10701d101be003806e813b0094043811507120b4c003809d0602041c0778e190ace033a077c56708fa17ac074ccc50191033e02d80ce81cf008401a808705060fe204ec025010e04541c485c90b7202740a5843900ee0f6a04ec5b3004a021c08a838905a6027203dc5ff04f20cb202ac0ed05ad010e02d807b107e0d4c17882ff1a960b6427a804304ae06cc02a870703ae18fc2d08441093d037e02d810f019f20fc2f540c98f120cec1a08974801f08ac00782268183016c0878a4716fa273205ac8bf0bd9017e5878ac480ab017c476402580d6015428d8007004a04942df800300b6206440587c7046217b442684a70859009600380248147016c013c581004d022e433881910d2247c3ef405580aa079c72180a3016a001c02a800303ce07b40ee808b023e030407f824d01921e3c21640c980060d4c0d484bb0f1607a469f8d8d046605e205dc4fb001617b2051c0a305ca01540f3856c814702ec003808b00060d4c047405581160bfc02a80a281833c7c40740bb8116123a051c5bd0962001c0e283530b6606a40518385000601c46a88dc11a7a375427b8144814716cc04ece3b091d023e0388da68117022c0f681dd014602ec180808f102a0272047c08b0146001c0ee81ed1c3202ec180809d0046023a04ec2750139023e1a9808e817716fc17d84548147028c04581e703a1028e045848b000e079c012409d88f60e941e3409790ae062c415408b85fe022c0e280070b660e141a985490312008c047cdab0ba620fa045c487091607aa03ac2c9046e2ef4111406f80b620fc78f885680230334008818080d70b9409281d080d3373c6c5854d1bad017e546832513e501260038002804f043c6d6402580b6005e40c880b05c2016c00187df10320c944334011819a030416b400d919a32e2005c20b00f9001e00384310015001e189800b0b92001c29b8b1d060216e421381ca800f00440f383130016039c2e480071dd20874036800c800f00440f3857b00160c4c0088007043a0dc404581dd004e146c19a81ed023e03fc019805b00920fc43c78b94800f00440f3857b002207740f3831305f6001c1b8837908d605ec5ce829d0451001e005808b06260afc003806f0615001e00881ed00160774045802703de0c4c012851b0b9a047c2e4801709de1604087800701f9005e28d85cd023e17242778017047a03f2012c01100160c4c10782a508fa146c0128b8c804f01a40138afa8023002c18985c91c4e07142df85b90b6616f4173805f011e004429a807500d60c4c115406b80160c4c0e2805f00d6025c1b6830a812f0afc02f837300df066c15e406b8626002c0e2805f0b92))) (q (q (ReplayFast.packedGroup 6 0x137c003805d08862e644054011805e00440d7883480230094426803f10d210c4008402f804a042441a8043005e027c201402f820600fc017886882070094084804310ce00fc434800700ba036404581031e0619c442e81cf073e218a084c8670fbe00fc434800700ba156c084885d0b8a2ce406c82dd0cde0c92084c8670fbe001c02e84df03aa040c26587c71a560be427e8843020e0e6405a83e282071f7c003805d020329ec06c40c7839e0402059c0d9000e03ba012c02510d200fe4338999101500b64a78862804b031c01f800706ba00b40598431020600bc3e3809f004a05540ff84490ed9040e063803f005a02cc36c8109043102ce063803f005a20d42ef800700ba217408187df01661f1c6688177108502ce01685df000e1b6408480b317b205dc65980f30482067a081c85d000e01740ea8101911a202a063c00700ba031c0a487c6818f0cec00380c700b900ae05a802a81ff219c41a884d038e0e72059c857106a217405982d5108502ce42b80b5002e02cc44a40f180b603c2031c48700c503c607886d6806f044401b40f1824e001c3368616811f17840474037806e0d4453e40ef9e060172011c12100462b9c67a40ed9e060362074c22d0271037e1378bbd0449036e2b589c881b3036c23e80d90d26203a06dc03f01b6233c40640db8fee036463c880e81b300fc24688cf01b210c440b40d9807e04f4409880d16fe1fda06bc4ad000617b2048c0910345033e1a088a306ca0abc16d8b7d16c22234717842502d62daa05ac8e70916121c42b84ad11ce122c243885708fa131a057c76100b902a6003805d81b2036c06b80af0fda016c3fa80a900b902be05a847d015e233c06c40af8fc6035c3f987e1068202bc3f187e101ae1fcc4a78b7f0fdd02d606780df14ee16bc68a80b481bf033c3e480d70fe6037c3f182ab11461f8206fc0e30169035e06f80d681c7123446740df81b2036e024848b0152036c06f40d7886202d63f387eb016a1a4a02ec4f100ba035c3f740df942617b206dc05b0fea1f841a088cf0fc5035e1bf847d01ad02a609e87ef08621fcc054814c810f373c6ce8c411b92359420d8086817b344c6e684771ba902b62c787e68087010c433409f906a289c3e34085837609aa040c081083602b2016c02d1966177c312402d805a156c5eb8bc1048a0724042831f0a3900b6016855b0bbe17942d5831f065e0ccc2178326805b036c66d8b0b070616a422780bd013e00b205ec2550ab6177c2cb80bd0a39036e0038286800307fc00040d980b61fd206bc6930fd5033e2ea87f4817f13842ba80be815b15dc056865a819309fc1f8408d82ca0b0203bc407014201dc003808d006600841d5863d09ae0e4c5a7815e811b02842b085c50bca3c9446940778192038c046807707f603dc66d40c9876218f2063c365030e0152060c2211906246a05ec24104e501f603e82b08177001c3f8405d8fda01743f940b588fe1faa057c9e90f9102a63f687ef0a721fca053c01f146d029656e830c814711cc5bd409d80461b3c59986c6812f35ac23a8cfe812b04cc048c5b514ed023e1a9803881171f7c1198818810f036c13e8a2a80ff20041a0882080fb08fc146407b953a1f7a03cc031003a07ea03bc1e3006e07dc08940758fbe20d409081ff01520a5c3e34073895a32fc33285ec80df045c1da83c0805b00b401b406b810a020c1394069819a1622031c3a107c1017e209815c80af16b42d140558ed63c82029c66b02b500b6016817e80930a842eb4009858a0022021c713109901060388cc5108500660e182248023004442b4017906a2134008caff10cd002e6478c9d1806324c63d8b8b1951001e00c801100160c5c031805b000e079c2ae881914fe202a003c00b062e016c00c8007002d00fe02d8818806b02f40ac4019803200442f082cc80330044017801100320b940058317000e10c402d805510c625cc4e88179164500662f080110b922dc40088019005f10c404d4019802200640f382c90aba010413b84350852029200cc01102460b942f0800b062e001c021857f066619cc1168249003200d419e83f70862016c017803f0d160954081807a807f016c01f40438022048c21882e50ada001c005831700b6004417280530a6200bc1e28435102a010400c8b2908f6046c1fe8091015e08b418f842907ee1a2c01fc8bf00b617b402180490e3a2d72017cab1138e31e4520401985ca050c52f401180160c5c02d8869000e002c18b80110032016c41f806880330044017800b062e001c4a7805b107e017c00c89e911a22a3c464401980b6009a008c05b00160c5c00c8011021e12a42f54011805e07bc01f801080330064172800b062e001c0354019805e07bc02082e5102a002c4a7801900ad01ae197833500d32f3c0604063800e002c02d8317105501565258973148d00be003800b062e016c017883f00a900be00582e5062e00bc199405f80b6292c4c888d7161e279202ac0270bd50046172805300aa0f3c29880110b09015600382e500a9015e06c8a5e80ab0114112405388da0cca024c99f06822862022c0ed0c661e4c16b402f845a00ba021cbf9149500be02d8867004e1e0442e402790ce15ac4344025812e1f1a007c599025e0602006c3d9001d002e005843100d6001c02d800b0a3620fc1a9802700d6) (ReplayFast.packedGroup 6 0x166046880100b21fe43d984ad17d1016609d80d6809f023402c804f0a7226e406d8d6c809f01642c5808d076627044db804f1ad9016604683c907a60ecc02c858b119e016c4fd83ad06b202442b58f1106822d84253816700f9024629c8b7d119e35b451a4059919e016401e8a331a1628ea02cc059000e2dfc4b0408d811a02a401388db056d02361d98431100a200c29c88088117124426040898922114a000c40b0001021e1f880008103177c000400f86da003a028c39500a100be1a0802f06c9005600a80870102345a043c5130145005600a8d1708ea3792040c09708ea14546f1406b9c76009a029cb09004d012e021805c808f34e46ec84951ba100e666d800080570e0c0004009973e0002002c0050bc60b141388f4d05d600ac0048222805700142f182c50056001c13885e106ea2354249803100963912015c0050bc60b141388f4d05d60d74191806d05c60c240d8800906ea17d478285e7012500262ef836b11f900162f1802b043a01ac10f837906e205b40028008805701b401580390bbe0fe42ef805b01423224069815e8057177c128835d06d605741b4821100a6023404c80a104ce0c8c0238ed51e0a17d405283571472162c1fc802b083a0ce2028c05101cd01fe0288b7080f70144703407780a203f203ac05117b101c60288b3880df01442cb406980a21792031c0510b81016e0b9802680ab03bc06c4001804e000402d88cf091a009c00588451096340c424400180aa009c000848d119e207a000c7ff004e016c467848b108e211401388cf08fa20dc000816901b10006028843d000209b4581882e80b7207c02ac0a900aa1f5402d81d5111a1ffa02dc849004e211c3ff800b1332212a02ac055030e0d941a087fe80ab016c000802700aa2f9c06c405b8aba016a030c05104d9017e037806280b7017c42540018002212c218805a8003001c000805d103e017e01e87fe80b71ffc02d878b16c1010e021802c80b7000440f402580a204d2000c05b0002233c245848d0976001c0128121063221142568cf280b3001c49740518b86009a027c571138900be1a08e2f02520d8c5b08b7d0516037425c802e808713745cc86f3008311e45b0403f976a009a01ecb7f007d002e0058431097e002c062855911b210c421480b1097622ec00e80c8802b11cc159400f82f61162005c5590016003c10d889107a60fb2007ce3b0b5e2d9c1e98e188017002c1ec800b079a156401e800f0632166404a85cf08621714278858b002a0fb41f785bb0852013c59c842d1c7a000c3c58042802b0f4c005c5590b3210c4448837f1c6e073c2d78b67079238f40348ec70016001c467804900fa02b423f807e801715641bf8e370b5e2d9c1e48e191122087c2cc80691d8e259c2188b4d119e06ac5188e3d012a014410885cf09e2162c0058041002a050461c8c1f189e020462440439956310c0a08dd88083021c6ea402d96fa2d84212834105b60d8c1b2888d1c5e03740b5802c807f03c4067402f81e2184a016c0f116d500ae07882b4804f016c0004025840a1eea00bc95b0135004600883d9119d004658482c504b500060008017089200441ee83f08023004441a8001002e10041cc80b51129005e0158857002e00460008867004a24f4008885d025a218c27085750122022c2a94011800e017400080111056009449e80d905ba156c43384df004e38345b988b70fbe073c16582ea804f219c003805d000200444158025127a036416e87c700b21f7c78180b90596073c42680e90359009643388690056340c42b4001800e00040ff802b00810006015800700020f744218857004e2134012818700e2058a012c00700ba00ac43380250136036404588570cee00041ee8027109a125403884c8804f0fc4205807108a21332012c001004a01dc0c28042804b009420381870056215c03884ce804b217441a802b10860b5442b40018002009c4348025045a219c017801110560b2c2ae86d9086a08640188599031e295a013c025045a000443386630ad200b442e4025802220ac0008843004a073c013885d058a06b4137883501120a3a013c011105604ac000402580020094008812b10550096008882b0002217416288671086001c02e8ba7106a0be459381fe800300ac433800700ba1f7c00080270116095c012402790ce001c0158843007e009c03d85570b361384431876300e2116a013c00700ba009c076403f800e017401581cf004a073c059402f8cc62172000c7df10ce00040e7802f0116097a017c1cf004f001c02e802b004b026c0ff82f8800300ac43380010136022c0178025004e1552012c00700ba219c3ef802b0136022c380885d0ab60ec403087de80031f7c00381ff0242000401f80250156038401083f719ba094c6764025800e07fc02f840d004a298403d403f800e00043ef803f00be103c206806184be219c0038bc900f5017e003812103fe3374072807a807f001c09081ff00ea02ac061801f004209241fb8ce6805f100c41a402b805603fc017843110d100be433856b005617a42538446805700bc008882b000e017401580610fbe00fc42e84cb020100fe008882b005e00ac0d082030abe16d402f83e68057001c02e802b0ec2202a015c007020e00ac0ff402f800e031c02e4025800e0be402e4011804a2134433801110ba)) (q (ReplayFast.packedGroup 6 0x3600184311a462002005c00b0007001c001800d00220174009856b1a4200f43e54013807a201a008c09500250036001800700ba20241a0886513fe00b2001c013002215840388003129e003404f40118156001c009805d011a001403c80c317a61d840568107014a2c3c46680d9066a1784038820300222e840584013800e017400a80af002601e40ea888d0119004e00a801b0026001c02e808d00ca1d8200ac0150036004c003805d002e036400180c0802f0054012801a802b005c003805d003a036400f803d0132005200fc7d900861f2a00ec05d1e0600f404c401b802e004c003805d0036007400f803d1005007e2618147003e1fec35982db005d007e002803d0ffa00a406d8804803b0014003805d002e006c01e80588037001406180af01620e6c00d87670151006e00280c30052006606d809e802f001c02e880910b6010c0554013800e005c009800500120174086812100321d84401401980120434672842701662f1c3b084f7011a20040c58cd6802f1f14056800700ba00f43d940138012001c02e8013015a1ecc01e87c48027001c02e8ce5021a331422b876110061edc3fd4011865e0cc42df815f04d2021a006c00f0bd50026006800581a6002400880190012001421880e10b6601cc26c801300360c7c1638044802301cc00b83c7074a016c25980110026020c026803711250066004843100b601240398017078e0f541cc8013013a007464a805f0032159200ec0050012016c0398017078e0f5415480110966004c003811d010e022c0a94009801202d4067801d002601d42d985e1066615b403789ea803b02d406785b300b6004c4fd80d6802f16c405a80ce801302d41ea80088027000c0094005816a00140044013817202d407d80b5019e16c41e383c9002602f2004c009078d00566d28090801f003c2ba8806801f003c2ba80ba801f005400785750ae2159c051803b00f1003e67e8575002a031400a85710aea003a00ac2db1a02146437980410b41003e00580a2800b001422a80098b62033a002c3c907aa00241d2805b0196005c0028215040200041f580cf0c8216cc00a800f065d001600e801307d6001421880b30276009c0018046800b016c06785b307d603ac024813f000e00042c08201003e03540538005041a03d400a401f802e00042c080b7040201a40cc856501ae037c1088014803b16b4067400987d60022000c04f01da013c26b8001003a009c00f81e100fd007e000813f003b007403d4001800210a4027847d030e007a00ec01701d203242da808f1cfa234c1c684291201000600b80e9019200042dc808f1cfa01444694001800200cc00e804f08fa061c01380f7069600e45fa80208003013c23e8187000216ec275809b07ee03dc0108bf50055008601a8030800300fc02780b50192000200fc4cf000e008a000c021003e001c04d83f705de018c07b8089000100fe0278007016a074a018c3650151008e054805d004600f442a4023937a2e444604017812603440298023012e008c00b81311d92288c0298da902a6038a011c017026200c40298ec7019a083401980f90b12021200bc04b0046001c01f80dd0016014c0e78057002e015202bc093016a073c003805d014201f417c4023807e012c06e8093016a14041d3802307ae01b4281806b00ae01da035c10500d5008e00381df0572039c01140dd8096024c03585af07a60fa2025c03f01de012c02cc0dd1001012e049847d00b2012c34980a881e3200c02cc059015d03be05a809281bb348c3fe407d821a003201fc0d10125009e06e803e802b02e403e80e3002a2d8a005c00b004d0016002862281db001409b40e9800a240a047c005011d039e0028652806b001401a4045800a0112072c00502e9035600280d481c7001410b4003800a000a070ca55004d006e002801a81bb001425040db827a009a06bc005112d034e237802681a3123401340cf9c6e009a064c5cb004d031e0028a34818b001451e40c3800a207205fc005142902e60028352816700140d440b1800a206a057c005104502b600287b48157001441440a9800a2082052c005104d028e0028a48813f0014412408d800a1fe203cc0050f9d01ce2448026809f0dfc013403f800a1492008c2b7004d00360028027103a003400580a90ffa010c41d400d800e017442087fd000a00f440e4005804e0c64008804f000a02a400687bd17a62002006c027002200fc00288cf08fa001c04f800d01a23312006cd0b00190046006809f009e00fc41c8d0b10790036008809f001a2102008c027119e0f64046400d809e0014003809f02ae242c42a4005804e00440068545000900360138011000a068400680d900e605a43eb80bf10a501ce01380050342233c23e8073100100360138b09000a068406c885102d22012002c8f1000a05b45964005804e027c00380050b4e2c24467815b01e6028c03c800c800b001403d40a3800e027c12e408d804e2ed404640a18f821f1468587bc813f009c24588ce81331f2c0ea8802812f12b442840939c32009a024c049004d0206040807e81172a84045409185560242045c08b09b1024621f8df8809f038c01340138026009c1e9837e8033076c00c4013804e013c23180070026041c057404b800e012a02ccc79109d013e027880900b20f54046c319054d) (ReplayFast.packedGroup 3 0x900160014001800700020174009804e800b002c001804f0022003a001c0050862000a002c00d10a2348c002401180160044068800700ba03c4009cd2301a2010c40040118016001c000400d800e0032002c0051079003e002883a8003000402e800501ca0bd416d808c80030044000800f015e0184203805d020201e2008c00d013d003e00280af001e030c0068011002602fc16a80c6802700140618067009d004600280af01860e6c058400f80320036002800f09ba0034001805d002222345cc81d5088602043e94011887a13745cc400f801a002c057800f16f9003600680050ff9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30182 : (runProg 6 (evenMask 217) (s30182,get4 s30182 0) p30182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h94 h100 h103 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30182 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z5574,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6724,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,Z3326⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4948 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5775 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2245 43),(R Z6920 u77 77),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3668⟩,⟨⟨(R u65 Z427 65),Z5298,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1337 u94 94),Z6060,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2596,Z7224,Z2596,Z2596⟩,(R Z4239 u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5428 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z6376,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7648 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4642⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4831 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1013 84),Z5612,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1995 7),Z6799,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3388⟩,⟨⟨Z293,Z5039,Z293,Z293⟩,⟨(R u71 Z1175 71),Z5829,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6997 u28 28),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z5330,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1461,Z6148,Z1461,Z1461⟩,⟨Z2652,(R Z7290 u116 116),Z2652,Z2652⟩,Z4308⟩,⟨⟨Z800,(R Z5466 u91 91),Z800,Z800⟩,⟨(R Z1738 u36 36),(R Z6456 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7728 u116 116),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,Z4688⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4865 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,Z5641,Z1051,Z1051⟩,⟨(R u57 Z2093 57),Z6852,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3489⟩,⟨⟨(R u71 Z320 71),(R Z5215 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1215 84),Z5855,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z7057 u77 77),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z621,Z5371,Z621,Z621⟩,⟨(R u63 Z1560 63),Z6232,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7484 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4402⟩,⟨⟨(R u65 Z843 65),(R Z5494 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z6528 u116 116),Z1765,Z1765⟩,⟨(R u121 Z2964 121),Z7772,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4895 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5739 u117 117),Z1103,Z1103⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6888,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3548⟩,⟨⟨(R u71 Z363 71),Z5269,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5992 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2518 57),Z7107,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4068⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5403,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6300,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u126 Z2816 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4540 u117 117)⟩,⟨⟨Z895,(R Z5517 u117 117),Z895,Z895⟩,⟨Z1874,Z6620,Z1874,Z1874⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7822,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R (R Z4784 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z947 84),Z5579,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1951 104),(R Z6748 u77 77),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3355⟩,⟨⟨Z247,(R Z4960 u91 91),Z247,Z247⟩,⟨(R u7 Z1146 7),Z5781,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2280,Z6934,Z2280,Z2280⟩,Z3795⟩,⟨⟨Z446,(R Z5303 u117 117),Z446,Z446⟩,⟨Z1353,Z6076,Z1353,Z1353⟩,⟨(R Z2610 u116 116),(R Z7253 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4248⟩,⟨⟨Z761,(R Z5436 u91 91),Z761,Z761⟩,⟨(R u65 Z1692 65),Z6400,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z7654,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4835 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5626,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6811,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3427⟩,⟨⟨Z297,Z5048,Z297,Z297⟩,⟨Z1196,Z5835,Z1196,Z1196⟩,⟨(R u43 Z2402 43),Z7005,(R u43 Z2402 43),(R u43 Z2402 43)⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨(R u43 Z512 43),Z5342,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6176,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2658,(R Z7308 u77 77),Z2658,Z2658⟩,(R Z4345 u91 91)⟩,⟨⟨(R Z807 u76 76),(R Z5470 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1743,Z6472,Z1743,Z1743⟩,⟨(R u121 Z2952 121),(R Z7738 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R Z5647 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2115 121),Z6865,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3501⟩,⟨⟨(R u71 Z327 71),(R Z5220 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1221 84),(R Z5863 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7062 u77 77),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z653,(R Z5378 u117 117),Z653,Z653⟩,⟨(R u63 Z1571 63),(R Z6248 u77 77),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2731,(R Z7522 u28 28),Z2731,Z2731⟩,Z4412⟩,⟨⟨(R u65 Z854 65),(R (R Z5499 u91 91) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6548 u28 28),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7778,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4901 u12 12) u76 76),Z141,Z141⟩,⟨Z1112,Z5745,Z1112,Z1112⟩,⟨(R Z2185 u110 110),Z6892,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3610⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5273 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1271 121),Z6016,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2542 121),(R Z7118 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4104⟩,⟨⟨(R u7 Z713 7),Z5409,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z6316,Z1637,Z1637⟩,⟨Z2826,Z7612,Z2826,Z2826⟩,Z4548⟩,⟨⟨(R u84 Z902 84),(R Z5538 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1888,(R Z6648 u116 116),Z1888,Z1888⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z7831,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,(R (R Z4791 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4820 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),Z5601,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1962 104),Z6757,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3373⟩,⟨⟨Z268,Z4968,Z268,Z268⟩,⟨(R u71 Z1161 71),Z5817,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,Z6950,Z2295,Z2295⟩,Z3825⟩,⟨⟨Z473,(R Z5308 u117 117),Z473,Z473⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z6104,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z2617,Z7262,Z2617,Z2617⟩,Z4284⟩,⟨⟨(R Z780 u12 12),(R Z5441 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),Z6416,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z7659,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4852 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z5630,Z1027,Z1027⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6822,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3445⟩,⟨⟨(R u7 Z305 7),Z5198,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),Z5841,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u63 Z2411 63),(R Z7034 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5347,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1497 u77 77) u94 94),Z6192,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R Z2662 u116 116),(R Z7332 u77 77),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4354 u91 91) u117 117)⟩,⟨⟨(R u1 Z814 1),(R (R Z5484 u91 91) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1750 100),Z6492,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2956 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4884 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5713 u117 117),Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z6871,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3517⟩,⟨⟨Z334,Z5233,Z334,Z334⟩,⟨(R u84 Z1226 84),Z5956,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2485 104),Z7073,(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5391,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1600 u91 91),(R Z6264 u77 77),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7535,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4456 u117 117)⟩,⟨⟨Z869,(R (R Z5504 u91 91) u117 117),Z869,Z869⟩,⟨(R u100 Z1853 100),Z6572,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z7785 u116 116),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩,(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4929,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1124 u94 94),Z5763,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u43 Z2190 43),Z6897,(R u43 Z2190 43),(R u43 Z2190 43)⟩,Z3633⟩,⟨⟨(R u1 Z389 1),Z5286,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z6030,Z1288,Z1288⟩,⟨Z2560,(R Z7131 u28 28),Z2560,Z2560⟩,Z4197⟩,⟨⟨(R u7 Z720 7),(R Z5418 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6340,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u63 Z2830 63),Z7622,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4626⟩,⟨⟨(R u84 Z906 84),Z5548,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1897,Z6672,Z1897,Z1897⟩,⟨Z3318,(R Z7842 u116 116),Z3318,Z3318⟩,(R (R (R Z4795 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4824 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1004 84),Z5606,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1975 u110 110),(R Z6770 u77 77),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3382⟩,⟨⟨Z287,(R Z5008 u117 117),Z287,Z287⟩,⟨(R u71 Z1169 71),Z5821,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6976,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3966⟩,⟨⟨Z485,(R Z5320 u91 91),Z485,Z485⟩,⟨(R u84 Z1438 84),Z6120,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2626,Z7277,Z2626,Z2626⟩,Z4296⟩,⟨⟨Z788,(R Z5459 u91 91),Z788,Z788⟩,⟨Z1712,Z6440,Z1712,Z1712⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7688 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4861 u12 12) u76 76),Z35,Z35⟩,⟨Z1044,Z5635,Z1044,Z1044⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6835,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,Z3470⟩,⟨⟨(R u7 Z316 7),Z5205,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1208 u20 20),(R Z5847 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z7044,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z609,Z5367,Z609,Z609⟩,⟨Z1555,Z6208,Z1555,Z1555⟩,⟨Z2667,(R (R Z7368 u77 77) u116 116),Z2667,Z2667⟩,Z4372⟩,⟨⟨(R u1 Z825 1),(R Z5489 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,Z6508,Z1755,Z1755⟩,⟨(R u121 Z2960 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5732,Z1088,Z1088⟩,⟨Z2151,Z6884,Z2151,Z2151⟩,Z3524⟩,⟨⟨(R u7 Z339 7),Z5263,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5976,Z1235,Z1235⟩,⟨(R (R Z2503 u110 110) u128 128),Z7081,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z5397,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6284 u77 77),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u126 Z2809 126),(R Z7588 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4531⟩,⟨⟨(R Z887 u20 20),Z5513,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6592,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7794 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z4934,Z194,Z194⟩,⟨Z1129,Z5769,Z1129,Z1129⟩,⟨(R u43 Z2202 43),(R Z6901 u77 77),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3649⟩,⟨⟨(R u1 Z405 1),Z5290,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6044,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7179 u77 77),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4224⟩,⟨⟨(R u71 Z736 71),(R Z5424 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6356,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u63 Z2839 63),Z7631,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4634 u117 117)⟩,⟨⟨Z910,Z5561,Z910,Z910⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z6712 u116 116),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,Z3322,(R (R (R Z4800 u12 12) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),Z5575,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6727,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3351⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4949,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5776,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2248 43),(R Z6921 u77 77),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3670⟩,⟨⟨(R u65 Z428 65),(R Z5299 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u94 94),(R Z6064 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2605,Z7232,Z2605,Z2605⟩,(R Z4240 u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z5429 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1677 1),Z6380,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z7649 u28 28),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,Z4644⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4832 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5613 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1996 7),Z6803,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3390⟩,⟨⟨Z294,(R Z5043 u117 117),Z294,Z294⟩,⟨Z1177,Z5830,Z1177,Z1177⟩,⟨(R (R Z2346 u77 77) u110 110),Z7001,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),Z5333,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1464,Z6160,Z1464,Z1464⟩,⟨Z2655,(R Z7295 u77 77),Z2655,Z2655⟩,(R Z4316 u91 91)⟩,⟨⟨Z804,(R Z5467 u91 91),Z804,Z804⟩,⟨(R u100 Z1739 100),Z6460,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2949 121),(R Z7734 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4866 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R Z5643 u117 117),Z1054,Z1054⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6853,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3491⟩,⟨⟨(R u71 Z321 71),(R Z5216 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,(R Z5857 u117 117),Z1217,Z1217⟩,⟨Z2454,(R (R Z7058 u28 28) u77 77),Z2454,Z2454⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z623,Z5374,Z623,Z623⟩,⟨(R u63 Z1563 63),(R Z6236 u77 77),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7486 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4404⟩,⟨⟨(R u65 Z845 65),(R (R Z5495 u91 91) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u36 36),Z6532,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7773,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4896 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5740,Z1105,Z1105⟩,⟨Z2164,Z6889,Z2164,Z2164⟩,Z3550⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5270,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1254 57),Z5996,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2524 57),(R Z7108 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4072⟩,⟨⟨Z705,(R Z5404 u117 117),Z705,Z705⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6304,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2818 126),(R Z7596 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4543⟩,⟨⟨Z897,Z5518,Z897,Z897⟩,⟨Z1876,Z6628,Z1876,Z1876⟩,⟨(R u126 Z3197 126),(R Z7828 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4786 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z950 84),(R Z5582 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1954 104),Z6752,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3357⟩,⟨⟨Z261,(R Z4961 u91 91),Z261,Z261⟩,⟨(R u7 Z1148 7),(R Z5783 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2282 100),Z6937,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3799⟩,⟨⟨Z457,Z5304,Z457,Z457⟩,⟨Z1358,Z6080,Z1358,Z1358⟩,⟨Z2611,(R Z7254 u28 28),Z2611,Z2611⟩,(R Z4256 u91 91)⟩,⟨⟨Z774,(R Z5437 u91 91),Z774,Z774⟩,⟨(R u65 Z1695 65),Z6404,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2878,Z7656,Z2878,Z2878⟩,(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4836 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5627,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6812,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3428⟩,⟨⟨Z298,(R Z5052 u117 117),Z298,Z298⟩,⟨Z1197,Z5838,Z1197,Z1197⟩,⟨(R u63 Z2404 63),Z7006,(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z514 u12 12),Z5344,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6180,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2659,(R Z7309 u77 77),Z2659,Z2659⟩,(R Z4347 u91 91)⟩,⟨⟨(R Z809 u76 76),(R Z5481 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1744,Z6480,Z1744,Z1744⟩,⟨(R u121 Z2953 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4712 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4880 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1073 u117 117),(R Z5648 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2117 121),Z6866,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3503⟩,⟨⟨(R u71 Z328 71),Z5222,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1223,(R Z5864 u117 117),Z1223,Z1223⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7067 u77 77),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z654,Z5379,Z654,Z654⟩,⟨Z1574,(R Z6252 u77 77),Z1574,Z1574⟩,⟨Z2732,Z7531,Z2732,Z2732⟩,Z4416⟩,⟨⟨(R u65 Z856 65),(R Z5500 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1846 100),(R Z6556 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z3046 121),Z7779,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4769 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4921,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1114,(R Z5748 u117 117),Z1114,Z1114⟩,⟨Z2186,Z6893,Z2186,Z2186⟩,Z3611⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5274,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1279 121),Z6020,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2547 121),Z7119,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u7 Z714 7),(R Z5412 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,Z6320,Z1638,Z1638⟩,⟨(R u63 Z2827 63),Z7614,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4561⟩,⟨⟨(R u84 Z903 84),Z5543,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,Z6652,Z1893,Z1893⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7837,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,(R (R Z4792 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4821 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),Z5602,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1963 104),Z6758,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3375⟩,⟨⟨Z269,Z4971,Z269,Z269⟩,⟨(R u71 Z1163 71),Z5818,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2308,Z6967,Z2308,Z2308⟩,Z3854⟩,⟨⟨Z476,Z5310,Z476,Z476⟩,⟨(R u84 Z1431 84),(R Z6108 u77 77),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2619,(R Z7263 u116 116),Z2619,Z2619⟩,Z4286⟩,⟨⟨Z782,(R Z5454 u91 91),Z782,Z782⟩,⟨(R u65 Z1703 65),Z6420,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2907 104),Z7672,(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4667⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4853 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z5632,Z1032,Z1032⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6826,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3446⟩,⟨⟨(R u7 Z306 7),Z5202,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),(R Z5843 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2412 43),(R Z7037 u77 77),(R u43 Z2412 43),(R u43 Z2412 43)⟩,(R (R Z4005 u12 12) u76 76)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5348 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z6196 u28 28),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R Z2663 u116 116),(R Z7334 u77 77),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4356 u91 91) u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5485 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1752 100),(R Z6496 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2957 121),(R Z7753 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5714,Z1077,Z1077⟩,⟨(R Z2131 u107 107),Z6878,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3519⟩,⟨⟨(R u7 Z335 7),Z5239,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1227 84),Z5964,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2487,Z7075,Z2487,Z2487⟩,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5392,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6268 u77 77),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7571,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4457⟩,⟨⟨Z881,(R Z5506 u91 91),Z881,Z881⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6576,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z7791,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4931,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1126 u94 94),(R Z5764 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u43 Z2194 43),Z6898,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3642⟩,⟨⟨(R u1 Z392 1),Z5287,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6032,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2563,(R Z7134 u28 28),Z2563,Z2563⟩,Z4200⟩,⟨⟨(R u7 Z722 7),(R Z5420 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6344 u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u63 Z2833 63),Z7627,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4628⟩,⟨⟨Z907,Z5549,Z907,Z907⟩,⟨Z1902,Z6700,Z1902,Z1902⟩,⟨Z3319,Z7850,Z3319,Z3319⟩,(R (R Z4796 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4827 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1007 84),Z5609,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1990 7),(R Z6772 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3384⟩,⟨⟨Z288,Z5015,Z288,Z288⟩,⟨(R u71 Z1171 71),Z5823,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6983,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z486,(R (R Z5323 u91 91) u117 117),Z486,Z486⟩,⟨(R (R Z1443 u76 76) u91 91),Z6128,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2629,Z7287,Z2629,Z2629⟩,(R Z4300 u117 117)⟩,⟨⟨Z794,(R (R Z5460 u91 91) u117 117),Z794,Z794⟩,⟨Z1729,(R Z6444 u116 116),Z1729,Z1729⟩,⟨(R u57 Z2945 57),(R Z7693 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4862 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z5638,Z1046,Z1046⟩,⟨Z2083,(R Z6839 u28 28),Z2083,Z2083⟩,Z3471⟩,⟨⟨(R u7 Z317 7),(R Z5211 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),(R Z5848 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z7054 u77 77),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z615,Z5368,Z615,Z615⟩,⟨(R u63 Z1557 63),Z6212,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2668,(R (R Z7395 u77 77) u116 116),Z2668,Z2668⟩,Z4380⟩,⟨⟨(R u1 Z828 1),(R (R Z5490 u91 91) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1757,Z6512,Z1757,Z1757⟩,⟨(R u121 Z2961 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4891 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5735,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6885 u77 77),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3545⟩,⟨⟨(R u7 Z340 7),(R Z5264 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z5980,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2507,Z7083,Z2507,Z2507⟩,Z4056⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z5399 u117 117),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z6288 u77 77) u116 116),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u126 Z2812 126),(R Z7590 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4532⟩,⟨⟨(R u84 Z891 84),Z5514,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6596 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z3120 u128 128),Z7795,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4937 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5770 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2207 43),Z6913,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3663⟩,⟨⟨(R u65 Z415 65),(R Z5294 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z6048,Z1322,Z1322⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7185 u77 77),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4225⟩,⟨⟨(R u71 Z739 71),(R Z5425 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z6360,Z1659,Z1659⟩,⟨(R u63 Z2840 63),Z7634,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4636 u117 117)⟩,⟨⟨Z915,(R Z5562 u117 117),Z915,Z915⟩,⟨(R (R Z1923 u103 103) u117 117),Z6713,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,Z3323,(R (R (R Z4802 u12 12) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R Z5577 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6728,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3352⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4956 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z5777,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z6923 u77 77),Z2254,Z2254⟩,Z3756⟩,⟨⟨(R Z436 u77 77),Z5300,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1340 u94 94),Z6068,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2607 u116 116),(R Z7248 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4244⟩,⟨⟨(R Z754 u77 77),(R Z5433 u91 91),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u1 Z1678 1),Z6392,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z7652,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,Z4652⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4833 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5614,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6806,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3422⟩,⟨⟨Z295,Z5044,Z295,Z295⟩,⟨Z1182,(R Z5832 u117 117),Z1182,Z1182⟩,⟨(R Z2347 u77 77),Z7002,(R Z2347 u77 77),(R Z2347 u77 77)⟩,(R (R Z3987 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),Z5335,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6168,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2656,(R Z7298 u77 77),Z2656,Z2656⟩,(R Z4320 u91 91)⟩,⟨⟨(R Z805 u76 76),(R Z5468 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1740 100),Z6464,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2950 121),(R Z7735 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4698⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4876 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1060,Z5644,Z1060,Z1060⟩,⟨(R u57 Z2100 57),Z6855,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3498⟩,⟨⟨(R u71 Z324 71),(R (R Z5218 u91 91) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1219 84),(R Z5858 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2461,(R Z7059 u77 77),Z2461,Z2461⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨Z625,Z5375,Z625,Z625⟩,⟨Z1564,(R Z6240 u77 77),Z1564,Z1564⟩,⟨(R (R Z2691 u20 20) u36 36),Z7503,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,(R Z4406 u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z5496 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1794 100),(R Z6536 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7775,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,Z5741,Z1106,Z1106⟩,⟨Z2166,Z6890,Z2166,Z2166⟩,Z3608⟩,⟨⟨(R u71 Z365 71),Z5271,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1268 121),Z6004,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2535 121),Z7109,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4084⟩,⟨⟨(R u7 Z707 7),Z5405,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6308,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2821 u117 117),Z7601,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4544⟩,⟨⟨Z899,Z5519,Z899,Z899⟩,⟨Z1879,Z6632,Z1879,Z1879⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7829,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,(R (R Z4788 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4813 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),Z5584,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,Z6755,Z1957,Z1957⟩,Z3359⟩,⟨⟨Z265,(R (R Z4962 u91 91) u117 117),Z265,Z265⟩,⟨(R u7 Z1149 7),(R Z5784 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2285 100),Z6940,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3800⟩,⟨⟨Z459,Z5305,Z459,Z459⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z6092,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R Z2612 u116 116),Z7258,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4264⟩,⟨⟨Z778,(R Z5438 u91 91),Z778,Z778⟩,⟨(R u65 Z1698 65),Z6408,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2885,Z7657,Z2885,Z2885⟩,Z4664⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4849 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5628 u117 117),Z1023,Z1023⟩,⟨(R u104 Z2070 104),Z6817,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3441⟩,⟨⟨(R u7 Z303 7),(R Z5193 u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1198,(R Z5839 u117 117),Z1198,Z1198⟩,⟨(R u63 (R u43 Z2407 43) 63),Z7031,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5345,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1495 u94 94),Z6184,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2660 u116 116),(R Z7320 u77 77),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4350 u91 91)⟩,⟨⟨(R Z810 u76 76),(R Z5482 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1746,Z6484,Z1746,Z1746⟩,⟨(R u121 Z2954 121),(R Z7740 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4881 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),Z5710,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2119 121),Z6868,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3505⟩,⟨⟨(R u71 Z330 71),Z5227,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,Z5866,Z1224,Z1224⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z7069,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z657,Z5380,Z657,Z657⟩,⟨Z1581,(R (R Z6256 u28 28) u77 77),Z1581,Z1581⟩,⟨Z2735,Z7532,Z2735,Z2735⟩,Z4437⟩,⟨⟨Z859,(R Z5501 u91 91),Z859,Z859⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6560 u28 28),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7780 u116 116),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R (R Z4770 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4926,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1121,Z5750,Z1121,Z1121⟩,⟨(R Z2187 u110 110),Z6894,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3613⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5275,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1280 121),(R Z6024 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2548 121),Z7122,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4112⟩,⟨⟨(R u7 Z716 7),(R Z5413 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,Z6324,Z1640,Z1640⟩,⟨Z2828,Z7615,Z2828,Z2828⟩,Z4563⟩,⟨⟨(R u84 Z904 84),Z5545,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,Z6664,Z1894,Z1894⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z7838 u116 116),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,(R (R Z4793 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),Z5603,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1966 104),Z6761,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3376⟩,⟨⟨Z270,(R Z4975 u117 117),Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z5819 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,Z6971,Z2310,Z2310⟩,Z3866⟩,⟨⟨Z483,(R Z5316 u91 91),Z483,Z483⟩,⟨Z1433,Z6112,Z1433,Z1433⟩,⟨Z2620,Z7275,Z2620,Z2620⟩,Z4288⟩,⟨⟨(R Z783 u12 12),(R Z5457 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),Z6424,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2914 104),Z7682,(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4674⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4857 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,Z5633,Z1038,Z1038⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6830,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3447⟩,⟨⟨(R u7 Z313 7),Z5203,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1206,Z5844,Z1206,Z1206⟩,⟨(R u63 (R u43 Z2413 43) 63),Z7038,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨Z605,Z5363,Z605,Z605⟩,⟨Z1553,Z6200,Z1553,Z1553⟩,⟨(R Z2664 u116 116),(R Z7363 u77 77),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4360 u91 91)⟩,⟨⟨(R u1 Z821 1),(R Z5486 u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1753 100),Z6500,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2958 121),(R Z7756 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4886 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5715,Z1079,Z1079⟩,⟨Z2136,(R Z6879 u116 116),Z2136,Z2136⟩,Z3521⟩,⟨⟨(R u7 Z336 7),(R Z5243 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1228,(R Z5968 u77 77),Z1228,Z1228⟩,⟨(R u104 Z2489 104),Z7076,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5394,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6272 u77 77),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7572,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4464⟩,⟨⟨Z882,Z5510,Z882,Z882⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6580,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7792 u116 116),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,(R (R Z4776 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4932,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1127 u94 94),Z5765,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u43 Z2196 43),(R Z6899 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3644⟩,⟨⟨(R u1 Z398 1),(R Z5288 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6036,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2564,(R (R Z7135 u28 28) u116 116),Z2564,Z2564⟩,Z4204⟩,⟨⟨(R u7 Z723 7),(R Z5421 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6348,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u63 Z2836 63),(R Z7628 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4630⟩,⟨⟨Z908,Z5559,Z908,Z908⟩,⟨(R Z1919 u103 103),(R Z6704 u116 116),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3320,(R Z7851 u116 116),Z3320,Z3320⟩,(R (R Z4797 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4828 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),Z5610,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),(R Z6776 u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3385⟩,⟨⟨Z290,(R Z5017 u117 117),Z290,Z290⟩,⟨(R u71 Z1172 71),Z5826,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6988,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),(R Z5324 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1447,Z6136,Z1447,Z1447⟩,⟨Z2632,(R Z7288 u116 116),Z2632,Z2632⟩,Z4302⟩,⟨⟨Z798,(R Z5461 u91 91),Z798,Z798⟩,⟨(R Z1734 u36 36),Z6448,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2946 57),Z7701,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4683⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4863 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,(R Z5639 u117 117),Z1047,Z1047⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6849,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3472⟩,⟨⟨(R u71 Z318 71),(R Z5212 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,Z5850,Z1212,Z1212⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z7055 u77 77),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z618,(R Z5369 u117 117),Z618,Z618⟩,⟨Z1558,Z6224,Z1558,Z1558⟩,⟨Z2671,Z7457,Z2671,Z2671⟩,Z4390⟩,⟨⟨(R u1 Z830 1),(R Z5491 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1758,Z6520,Z1758,Z1758⟩,⟨(R u121 Z2962 121),(R Z7767 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4892 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5736,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6886,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3546⟩,⟨⟨(R u7 Z342 7),Z5265,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5984,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2509 57),Z7089,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4060⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z5400,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1606,(R Z6292 u77 77),Z1606,Z1606⟩,⟨(R u126 Z2813 126),(R Z7591 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4536⟩,⟨⟨(R u84 Z892 84),Z5515,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,Z6600,Z1871,Z1871⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7796 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4942,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5771,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R Z6918 u77 77),Z2242,Z2242⟩,Z3665⟩,⟨⟨(R u65 Z421 65),Z5295,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z6052,Z1328,Z1328⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7199,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4227⟩,⟨⟨(R u71 Z740 71),(R Z5426 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z6364 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2848,Z7637,Z2848,Z2848⟩,Z4639⟩,⟨⟨Z917,Z5563,Z917,Z917⟩,⟨Z1924,Z6714,Z1924,Z1924⟩,Z3324,(R (R (R Z4803 u12 12) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,Z5578,Z943,Z943⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6745,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3353⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4958 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5779 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2279 100),(R Z6926 u77 77),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3794⟩,⟨⟨Z440,Z5301,Z440,Z440⟩,⟨Z1352,Z6072,Z1352,Z1352⟩,⟨(R Z2608 u116 116),(R Z7251 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4245⟩,⟨⟨Z758,(R Z5435 u91 91),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z6396 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2876 u103 103) u127 127),Z7653,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,Z4656⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5625,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6809,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3425⟩,⟨⟨Z296,(R Z5047 u117 117),Z296,Z296⟩,⟨Z1184,(R Z5833 u117 117),Z1184,Z1184⟩,⟨Z2401,Z7003,Z2401,Z2401⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z493,Z5337,Z493,Z493⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6172 u77 77),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2657,(R Z7301 u77 77),Z2657,Z2657⟩,(R Z4332 u91 91)⟩,⟨⟨(R Z806 u76 76),(R (R Z5469 u91 91) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1741 100),Z6468,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2951 121),(R Z7737 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4700⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4877 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,Z5645,Z1070,Z1070⟩,⟨(R u57 Z2102 57),Z6863,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3500⟩,⟨⟨(R u71 Z325 71),(R Z5219 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1220 84),Z5860,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z7061 u77 77),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z652,Z5376,Z652,Z652⟩,⟨(R u63 Z1566 63),(R Z6244 u77 77),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7513,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R Z4408 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5497 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6544 u28 28),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7776,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5744,Z1108,Z1108⟩,⟨(R Z2183 u110 110),(R Z6891 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3609⟩,⟨⟨(R u71 Z366 71),Z5272,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z6008,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2541 121),Z7112,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4100⟩,⟨⟨(R u7 Z710 7),(R Z5408 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6312 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2825,Z7602,Z2825,Z2825⟩,Z4546⟩,⟨⟨(R u84 Z901 84),Z5534,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1885,Z6644,Z1885,Z1885⟩,⟨(R u63 Z3231 63),(R Z7830 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z4789 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4819 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z997 84),Z5600,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1960,Z6756,Z1960,Z1960⟩,Z3372⟩,⟨⟨Z267,(R Z4963 u91 91),Z267,Z267⟩,⟨(R u71 Z1158 71),Z5786,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6942,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3823⟩,⟨⟨Z472,(R Z5307 u117 117),Z472,Z472⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z6100,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z2613,Z7261,Z2613,Z2613⟩,Z4272⟩,⟨⟨(R Z779 u12 12),(R (R Z5439 u91 91) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1700 65),(R Z6412 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7658 u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,Z4665⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4851 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z5629,Z1025,Z1025⟩,⟨(R u104 Z2072 104),Z6820,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3443⟩,⟨⟨(R u7 Z304 7),Z5197,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1202,Z5840,Z1202,Z1202⟩,⟨(R u63 Z2409 63),(R Z7032 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5346,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1496 u77 77) u94 94),Z6188,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R Z2661 u116 116),(R Z7323 u77 77),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4352 u91 91)⟩,⟨⟨Z811,(R Z5483 u91 91),Z811,Z811⟩,⟨(R u100 Z1749 100),(R Z6488 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2955 121),(R Z7751 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4724⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4883 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1075 u117 117),Z5711,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2126 121),Z6870,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3506⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5231 u117 117),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u84 Z1225 84),(R Z5869 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7070,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨Z663,Z5390,Z663,Z663⟩,⟨Z1582,(R Z6260 u77 77),Z1582,Z1582⟩,⟨Z2738,Z7533,Z2738,Z2738⟩,Z4452⟩,⟨⟨Z864,(R (R Z5503 u91 91) u117 117),Z864,Z864⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6568 u28 28),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z3071,Z7783,Z3071,Z3071⟩,(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4927,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1123 u94 94),Z5761,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2188 u110 110),Z6895,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3632⟩,⟨⟨Z387,Z5285,Z387,Z387⟩,⟨(R Z1282 u91 91),Z6028,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2556 u117 117),(R Z7128 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4192⟩,⟨⟨(R u7 Z719 7),Z5415,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z6328,Z1649,Z1649⟩,⟨Z2829,(R Z7621 u116 116),Z2829,Z2829⟩,Z4582⟩,⟨⟨(R u84 Z905 84),Z5546,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1895,(R Z6668 u116 116),Z1895,Z1895⟩,⟨Z3317,Z7841,Z3317,Z3317⟩,(R (R Z4794 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4823 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R Z5604 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,Z6763,Z1969,Z1969⟩,Z3378⟩,⟨⟨Z271,Z4983,Z271,Z271⟩,⟨(R u71 Z1167 71),Z5820,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2313,Z6973,Z2313,Z2313⟩,Z3868⟩,⟨⟨Z484,(R Z5317 u91 91),Z484,Z484⟩,⟨(R u84 Z1435 84),Z6116,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2623,(R Z7276 u116 116),Z2623,Z2623⟩,Z4292⟩,⟨⟨Z787,(R Z5458 u91 91),Z787,Z787⟩,⟨Z1706,Z6428,Z1706,Z1706⟩,⟨(R u104 Z2920 104),(R Z7683 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4678 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4860 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,(R Z5634 u117 117),Z1041,Z1041⟩,⟨(R u104 Z2076 104),Z6832,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3469⟩,⟨⟨(R u7 Z315 7),(R Z5204 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u20 20),Z5845,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u63 Z2415 63),Z7041,(R u63 Z2415 63),(R u63 Z2415 63)⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨Z606,Z5366,Z606,Z606⟩,⟨Z1554,Z6204,Z1554,Z1554⟩,⟨Z2665,(R Z7367 u77 77),Z2665,Z2665⟩,(R Z4364 u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z5488 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1754 100),Z6504,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2959 121),(R Z7763 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4887 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z5725,Z1082,Z1082⟩,⟨Z2138,(R Z6881 u116 116),Z2138,Z2138⟩,Z3522⟩,⟨⟨(R u7 Z337 7),Z5245,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1232,Z5972,Z1232,Z1232⟩,⟨(R u104 Z2498 104),(R Z7080 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z689,Z5395,Z689,Z689⟩,⟨(R Z1603 u127 127),(R Z6280 u77 77),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7577,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4530⟩,⟨⟨(R Z885 u20 20),Z5511,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1859 100),Z6588,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7793,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4933 u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1128 u94 94),Z5766,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u43 Z2198 43),Z6900,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3645⟩,⟨⟨(R u1 Z404 1),Z5289,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6040 u77 77),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2576,(R Z7176 u77 77),Z2576,Z2576⟩,Z4221⟩,⟨⟨(R u7 Z725 7),(R Z5423 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1657 u128 128),Z6352,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2837,(R Z7630 u116 116),Z2837,Z2837⟩,Z4632⟩,⟨⟨Z909,Z5560,Z909,Z909⟩,⟨(R (R Z1920 u103 103) u117 117),Z6708,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z3321,(R Z7852 u116 116),Z3321,Z3321⟩,(R (R (R Z4799 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4830 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1010 84),Z5611,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),Z6789,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3386⟩,⟨⟨Z292,Z5018,Z292,Z292⟩,⟨(R u71 Z1174 71),(R Z5828 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6992 u28 28),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),Z5327,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1459,Z6144,Z1459,Z1459⟩,⟨Z2651,Z7289,Z2651,Z2651⟩,Z4304⟩,⟨⟨Z799,(R Z5462 u91 91),Z799,Z799⟩,⟨(R Z1736 u36 36),Z6452,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2947 57),Z7727,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4684⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,Z5640,Z1049,Z1049⟩,⟨(R u57 Z2089 57),Z6850,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3488⟩,⟨⟨(R u71 Z319 71),(R Z5214 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),(R Z5853 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z7056 u77 77),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z620,Z5370,Z620,Z620⟩,⟨Z1559,(R Z6228 u116 116),Z1559,Z1559⟩,⟨Z2677,Z7458,Z2677,Z2677⟩,Z4392⟩,⟨⟨(R u65 Z840 65),(R Z5492 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z6524,Z1763,Z1763⟩,⟨(R u121 Z2963 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5738,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6887,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3547⟩,⟨⟨(R u71 Z362 71),Z5266,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z5988,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2512 57),Z7095,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4064 u91 91)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z5401,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1614,Z6296,Z1614,Z1614⟩,⟨(R u126 Z2815 126),(R Z7593 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u84 Z894 84),Z5516,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1873,Z6608,Z1873,Z1873⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7821 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4946,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5772,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2243 43),(R Z6919 u77 77),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3666⟩,⟨⟨(R u65 Z422 65),Z5296,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u94 94),Z6056,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7220,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4236⟩,⟨⟨(R u71 Z748 71),(R (R Z5427 u91 91) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z6368,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2858,(R Z7643 u28 28),Z2858,Z2858⟩,Z4640⟩,⟨⟨(R Z938 u20 20),(R Z5573 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z6722,Z1931,Z1931⟩,Z3325,(R (R (R Z4805 u12 12) u76 76) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30182 ok30182)
