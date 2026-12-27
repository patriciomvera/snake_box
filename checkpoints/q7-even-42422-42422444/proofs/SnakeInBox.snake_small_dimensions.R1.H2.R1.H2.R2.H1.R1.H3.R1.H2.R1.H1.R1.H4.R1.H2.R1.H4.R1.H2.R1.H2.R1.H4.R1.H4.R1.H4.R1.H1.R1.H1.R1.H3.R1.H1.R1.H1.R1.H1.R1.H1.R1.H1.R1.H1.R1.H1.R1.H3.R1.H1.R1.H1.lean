import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37381 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080969471201902599) (lf 828753600296828940) (lf 57349)) (node (lf 125906229502117) (lf 8855392013067104190508) (lf 999917870841004112) (lf 125906229502117)) (node (lf 972888033719779464) (lf 8855473088855513284672) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056419) (lf 1130525562596212762) (lf 2056419) (lf 2056419))) (node (node (lf 221195) (lf 125353654567012) (lf 999900282681540634) (lf 221195)) (node (lf 11879702695) (lf 12080463924) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1080976069211586636) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 1130534359494672422) (lf 3326221) (lf 3326221))) (node (node (lf 1269907) (lf 13422362648) (lf 7231979452087373643814) (lf 1269907)) (node (lf 34088820228122) (lf 116556688949302) (lf 34088820228122) (lf 34088820228122)) (node (lf 123709958062240) (lf 1117019159478976602) (lf 123709958062240) (lf 123709958062240)) (node (lf 3342681) (lf 1130522266879852612) (lf 3342681) (lf 3342681))) (node (node (lf 2214846487) (lf 918820090991296540) (lf 972886383511928902) (lf 2214846487)) (node (lf 97926681115943860034904068) (lf 737338) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61030076801099) (lf 1103512759717183496) (lf 61030076801099) (lf 61030076801099)) (node (lf 94567329153068) (lf 747672307753074696) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 1204357) (lf 1026932871938015243) (lf 101164465651724) (lf 1204357)) (node (lf 12416508041) (lf 8855473077860397006892) (lf 12416508041) (lf 12416508041)) (node (lf 113263322349706) (lf 8855392028460266979400) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986798647) (lf 1130512368859136032) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552966797) (lf 131949851967495) (lf 999900283084193824) (lf 112711552966797)) (node (lf 11879702701) (lf 109955995090998) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 1026937270387376212) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 138001058758704) (lf 3293467) (lf 3293467))) (node (node (lf 116558702723204) (lf 1035944469373550616) (lf 104465953177642) (lf 116558702723204)) (node (lf 105565935485086) (lf 1117015860944044086) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139264581) (lf 1080989262411546724) (lf 57731139264581) (lf 57731139264581)) (node (lf 85771235328024) (lf 134703731245130) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 12819095703) (lf 10470015004) (lf 130854232637544) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 1080989262411497530) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856929895) (lf 1130507969470382092) (lf 62129856929895) (lf 62129856929895)) (node (lf 98965375664180) (lf 891813890416492552) (lf 98965375664180) (lf 98965375664180)))) (node (node (node (lf 4630585349) (lf 1138778) (lf 8191048005539336503318) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 864790088797077556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129756131049612) (lf 9150611991234194735176) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007277) (lf 1130507971080994852) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 94564040146968) (lf 891802890870800420) (lf 1302667)) (node (lf 3959873587) (lf 105559156588598) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007636) (lf 16107044954) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195179) (lf 138001461477438) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768329) (lf 123153758814232) (lf 111056043720746) (lf 18143619768329)) (node (lf 106115624272048) (lf 136347898544182) (lf 106115624272048) (lf 106115624272048)) (node (lf 65427989127239) (lf 1130480481410842632) (lf 65427989127239) (lf 65427989127239)) (node (lf 774704907143184412) (lf 138004682096744) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 123705863954589) (lf 8486313016404165951532) (lf 909831585313407038) (lf 123705863954589)) (node (lf 8486430125394151096454) (lf 8412616123096857378880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957436235982) (lf 1103472078725873686) (lf 131957436235982) (lf 131957436235982)) (node (lf 9329164342) (lf 882780299124572168) (lf 9329164342) (lf 9329164342)))) (node (node (node (lf 319495) (lf 1032203) (lf 7231979443291280621590) (lf 319495)) (node (lf 96768634421388) (lf 8855337974269622157364) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714443) (lf 136353133035596) (lf 16040714443) (lf 16040714443)) (node (lf 3285391) (lf 138001058676774) (lf 3285391) (lf 3285391))) (node (node (lf 3288473609) (lf 131948911968280) (lf 8781505953182282924068) (lf 3288473609)) (node (lf 34638307581975) (lf 1117002666804314166) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034212558) (lf 136354877866086) (lf 15034212558) (lf 15034212558)) (node (lf 3162439) (lf 1130511271360757822) (lf 3162439) (lf 3162439))) (node (node (lf 711654513434574986) (lf 774704906270769180) (lf 8781623053369664536624) (lf 711654513434574986)) (node (lf 13624729795) (lf 109957203165242) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 138001058430984) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 94567328596012) (lf 7010456377123196321800) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 6644129827) (lf 7822284272944942678060) (lf 972885277557784644) (lf 6644129827)) (node (lf 57729796874309) (lf 131954281152576) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175186096) (lf 1130525562327777302) (lf 16175186096) (lf 16175186096)) (node (lf 9329000506) (lf 972852293282758664) (lf 9329000506) (lf 9329000506))))) (node (node (node (node (lf 548869) (lf 918844284475113544) (lf 891789696731267084) (lf 548869)) (node (lf 10847144907794593103878) (lf 123156845821996) (lf 999917871512141912) (lf 10847144907794593103878)) (node (lf 58829040083011) (lf 1116998268758081600) (lf 58829040083011) (lf 58829040083011)) (node (lf 1728691) (lf 1103472079396962336) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 125353654730852) (lf 882790194729222170) (lf 1269899)) (node (lf 16040452263) (lf 8412724202890844700724) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 125358553464916) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 138001460477994) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 1035937872303685656) (lf 8781505954281794551846) (lf 12013723795)) (node (lf 35738356244527) (lf 15435874358) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 8456585306) (lf 1859683) (lf 1859683)) (node (lf 3211625) (lf 1130514570432561222) (lf 3211625) (lf 3211625))) (node (node (lf 4228112411) (lf 864776896402423836) (lf 972888582535184458) (lf 4228112411)) (node (lf 117111747289283) (lf 1032250) (lf 117111747289283) (lf 117111747289283)) (node (lf 60480320979018) (lf 1130488178260787212) (lf 60480320979018) (lf 60480320979018)) (node (lf 98965375107124) (lf 7453232278088559411208) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 1204359) (lf 112159515033676) (lf 7231979437793722482700) (lf 1204359)) (node (lf 12416589961) (lf 1116987273641803820) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 123158724870216) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528440295513) (lf 1130525562998865952) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7527046286980976582794) (lf 864776894657298456) (lf 855771895499833376) (lf 7527046286980976582794)) (node (lf 12953460909) (lf 6040272950) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865689) (lf 8855473099850629562452) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 1130512369932877872) (lf 3244321) (lf 3244321))) (node (node (lf 116560313417860) (lf 15435874328) (lf 12348882986) (lf 116560313417860)) (node (lf 105565935485086) (lf 1080989262411497526) (lf 105565935485086) (lf 105565935485086)) (node (lf 57181383442468) (lf 1080989263351119972) (lf 57181383442468) (lf 57181383442468)) (node (lf 9328607256) (lf 138003205521488) (lf 9328607256) (lf 9328607256))) (node (node (lf 1318945) (lf 1008892085552283676) (lf 8191237178713918963774) (lf 1318945)) (node (lf 8412670172896167501956) (lf 1080990361923141690) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826572574823) (lf 1130512367516958732) (lf 69826572574823) (lf 69826572574823)) (node (lf 112159514787894) (lf 999900281473581064) (lf 112159514787894) (lf 112159514787894)))) (node (node (node (lf 9463472261) (lf 15301927012) (lf 828752501456273430) (lf 9463472261)) (node (lf 1417261) (lf 98964502691892) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 9150620998433449492552) (lf 5436465227) (lf 5436465227)) (node (lf 69826975096895) (lf 1130514568150859812) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1433735) (lf 94566456066072) (lf 1071946878649974820) (lf 1433735)) (node (lf 98968060313746) (lf 105560230330422) (lf 98968060313746) (lf 98968060313746)) (node (lf 52232909905995) (lf 126458870415456) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211569) (lf 134703731900490) (lf 3211569) (lf 3211569))) (node (node (lf 48380659310600) (lf 126450951569432) (lf 855785096081817648) (lf 48380659310600)) (node (lf 106115221553312) (lf 12885426234) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808136231) (lf 1130488177992351752) (lf 61029808136231) (lf 61029808136231)) (node (lf 900805696709787676) (lf 7010393326728413020168) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 123708011454621) (lf 11543167020) (lf 1071961172301447230) (lf 123708011454621)) (node (lf 1646665) (lf 9150503900445091135552) (lf 1646665) (lf 1646665)) (node (lf 131407076245678) (lf 1103478675795738646) (lf 131407076245678) (lf 131407076245678)) (node (lf 112159514787898) (lf 7453376393276635529224) (lf 112159514787898) (lf 112159514787898)))) (node (node (node (lf 1368199) (lf 126453166162010) (lf 7453205266386399789082) (lf 1368199)) (node (lf 1062946280693858444) (lf 112162266251316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1071978770998051014) (lf 9150593979034708475980) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3350935) (lf 1130511269750145062) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 109955995090968) (lf 909818389160345638) (lf 5436219409)) (node (lf 531454995955236886) (lf 112156226453558) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 123160269275294) (lf 1032298) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293511) (lf 1130522266477199422) (lf 3293511) (lf 3293511))) (node (node (lf 1286173) (lf 8486313007608072929308) (lf 972881985465417790) (lf 1286173)) (node (lf 15235375299) (lf 954875276826345530) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 1103490769484300296) (lf 57731273498697) (lf 57731273498697)) (node (lf 11543863340) (lf 693629114774667272) (lf 11543863340) (lf 11543863340))) (node (node (lf 1351717) (lf 9150449846254446313516) (lf 999906876395864132) (lf 1351717)) (node (lf 57729259970569) (lf 1026926274868363328) (lf 57729259970569) (lf 57729259970569)) (node (lf 974899) (lf 1130491477735243802) (lf 974899) (lf 974899)) (node (lf 9329164346) (lf 693631311247785996) (lf 9329164346) (lf 9329164346))))) (node (node (node (node (lf 286731) (lf 1026930672914726923) (lf 76972793610252) (lf 286731)) (node (lf 15503515811) (lf 94565114265644) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 1116998269160849472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 137999447048224) (lf 2007253) (lf 2007253))) (node (node (lf 42333143932933) (lf 1117019160754192486) (lf 828753601639006240) (lf 42333143932933)) (node (lf 35737416622125) (lf 8486529193584326639668) (lf 35737416622125) (lf 35737416622125)) (node (lf 5906276434) (lf 136353669906516) (lf 5906276434) (lf 5906276434)) (node (lf 3227927) (lf 16442327082) (lf 3227927) (lf 3227927))) (node (node (lf 12147990675) (lf 109959619084312) (lf 8191327237512327004198) (lf 12147990675)) (node (lf 69823216705591) (lf 1032246) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 8855473106447699329120) (lf 7181492323) (lf 7181492323)) (node (lf 3244399) (lf 1130525565549002822) (lf 3244399) (lf 3244399))) (node (node (lf 6375858207) (lf 864776897476165660) (lf 122058139484240) (lf 6375858207)) (node (lf 125907840344261) (lf 131948912263226) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177957) (lf 1103473177566429196) (lf 16175177957) (lf 16175177957)) (node (lf 12080701492) (lf 891787497708011528) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1597579) (lf 112158642372619) (lf 7969849200743446724620) (lf 1597579)) (node (lf 101166211170440) (lf 1116987274044571692) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336164282380) (lf 131954818023496) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121024600) (lf 1103473179177041956) (lf 8121024600) (lf 8121024600))) (node (node (lf 647175) (lf 85769020735512) (lf 891800694129475616) (lf 647175)) (node (lf 16174817457) (lf 7114014774) (lf 16174817457) (lf 16174817457)) (node (lf 66526426767385) (lf 1117009263874359380) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195173) (lf 138000521101360) (lf 3195173) (lf 3195173))) (node (node (lf 84022336846697872777953286) (lf 1032216) (lf 909831583300042794) (lf 84022336846697872777953286)) (node (lf 4362584112) (lf 1080990361923141686) (lf 4362584112) (lf 4362584112)) (node (lf 1099008066820260036) (lf 9150666050922397696102) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1105944) (lf 134706147213392) (lf 1105944) (lf 1105944))) (node (node (lf 53330676293661) (lf 1116978477548781596) (lf 891817185193279550) (lf 53330676293661)) (node (lf 12027736542807803314182) (lf 136347495776314) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438324327) (lf 1130525561656688652) (lf 69826438324327) (lf 69826438324327)) (node (lf 126453166161974) (lf 7305766411889671651336) (lf 126453166161974) (lf 126453166161974)))) (node (node (node (lf 1155205) (lf 868363) (lf 855785094336987158) (lf 1155205)) (node (lf 26941055082509) (lf 8486367063997741006900) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 109959619362888) (lf 5302214727) (lf 5302214727)) (node (lf 69826907979838) (lf 1130525563267301412) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1695919) (lf 3892756504) (lf 792723701350400036) (lf 1695919)) (node (lf 434212) (lf 954873077803057206) (lf 434212) (lf 434212)) (node (lf 51683154083914) (lf 15033417824) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326257) (lf 134704671424600) (lf 3326257) (lf 3326257))) (node (node (lf 50031738724379) (lf 136347495776280) (lf 999900284157935664) (lf 50031738724379)) (node (lf 5033746499) (lf 1035933474257109050) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 1130493675550572552) (lf 135805726941383) (lf 135805726941383)) (node (lf 85771235835932) (lf 675614713715015688) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 1008911880453079196) (lf 94566456148012) (lf 999903577860980798) (lf 1008911880453079196)) (node (lf 40136939708425) (lf 8486457142587358347328) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 1130507970141470742) (lf 62129856716849) (lf 62129856716849)) (node (lf 9060433978) (lf 891787499989942280) (lf 9060433978) (lf 9060433978)))) (node (node (node (lf 79791760533807327459983364) (lf 9329164378) (lf 7010510430214329516058) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 8265096207105371308084) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 9150611993433217990732) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260681) (lf 134701315129382) (lf 3260681) (lf 3260681))) (node (node (lf 10805715081) (lf 8456192024) (lf 882806693175001126) (lf 10805715081)) (node (lf 16711688377) (lf 112158642372662) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 1035951066443415642) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293515) (lf 1103512763341062206) (lf 3293515) (lf 3293515))) (node (node (lf 2147721228) (lf 900805692213346332) (lf 891820490707484740) (lf 2147721228)) (node (lf 46734412161093) (lf 112157300195386) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642341) (lf 134699301863432) (lf 66528037642341) (lf 66528037642341)) (node (lf 1035922481624170540) (lf 7305631303900850290696) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 12148056227) (lf 109962706092076) (lf 108858631127110) (lf 12148056227)) (node (lf 57730333745161) (lf 8412724209487914467392) (lf 57730333745161) (lf 57730333745161)) (node (lf 64877763379250) (lf 1130500273828397082) (lf 64877763379250) (lf 64877763379250)) (node (lf 12886007872) (lf 7453205258689818394636) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 548899) (lf 109960223506504) (lf 7969786150348663422988) (lf 548899)) (node (lf 12416508069) (lf 1026915280154820652) (lf 12416508069) (lf 12416508069)) (node (lf 927853687049044106) (lf 9150503904843137646664) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147495) (lf 138001058627616) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 131950724382826) (lf 855785095008075808) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 98964503085108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368581) (lf 8412724220483030745172) (lf 14564368581) (lf 14564368581)) (node (lf 3162395) (lf 16442523690) (lf 3162395) (lf 3162395))) (node (node (lf 14295474309) (lf 1080976068271767576) (lf 909823886718533674) (lf 14295474309)) (node (lf 96111964126363120197550110) (lf 131948912263222) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 1035953265735155812) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 1130534361642156102) (lf 3252619) (lf 3252619))) (node (node (lf 14966595743) (lf 9150503880653881835548) (lf 118759604682840) (lf 14966595743)) (node (lf 125908377247941) (lf 1117015860944044090) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 1103478675124649996) (lf 15906676909) (lf 15906676909)) (node (lf 1035926879670681652) (lf 7305703361494888349704) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 7158066364012550996100) (lf 1026937272601968724) (lf 76972793921548) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 12080037940) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886871693) (lf 1008916276150272072) (lf 130305886871693) (lf 130305886871693)) (node (lf 1121531563521802424) (lf 1103478676735262756) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187975) (lf 94561892663320) (lf 7010510435711887654948) (lf 1187975)) (node (lf 1466419) (lf 900825483422728246) (lf 1466419) (lf 1466419)) (node (lf 136903762026697) (lf 1117009264277127252) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260711) (lf 138000521297968) (lf 3260711) (lf 3260711))) (node (node (lf 86871553228934) (lf 1035951066443415576) (lf 1071961172301299754) (lf 86871553228934)) (node (lf 106115691389105) (lf 136347495776310) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820014244) (lf 131949851967594) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 9329000472) (lf 134705073422430) (lf 9329000472) (lf 9329000472))) (node (node (lf 87046200935750735069642768) (lf 810742494550982700) (lf 8781541996272953114686) (lf 87046200935750735069642768)) (node (lf 127007083520195) (lf 136347898544186) (lf 127007083520195) (lf 127007083520195)) (node (lf 110621361578709332567638062) (lf 1103466581167652886) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 136347495350283) (lf 855758702970912776) (lf 136347495350283) (lf 136347495350283)))) (node (node (node (lf 1613957) (lf 16107266160) (lf 972878684648833046) (lf 1613957)) (node (lf 26391299260428) (lf 109963242962996) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731143) (lf 8855392030659290234956) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 1130534359360454692) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 442392) (lf 7305766427282834440228) (lf 2214731789)) (node (lf 1098979476296319140) (lf 1026930672914726966) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701915) (lf 136354743648356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178821) (lf 16443179112) (lf 3178821) (lf 3178821))) (node (node (lf 85232590831888008332066826) (lf 136347898544152) (lf 8781505959779352690736) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 105561572507706) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 137997836435464) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 85771235967004) (lf 675614716265152520) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 2885984291) (lf 94564040261676) (lf 7969885260326791331908) (lf 2885984291)) (node (lf 57730333745223) (lf 12885639232) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192107185) (lf 1130514567211335702) (lf 132507192107185) (lf 132507192107185)) (node (lf 126453166161978) (lf 909801898499457032) (lf 126453166161978) (lf 126453166161978)))) (node (node (node (lf 13490069641) (lf 123154631311456) (lf 909811792090578970) (lf 13490069641)) (node (lf 7449468971) (lf 12080332852) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 9150621000632472748108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195149) (lf 1130525563401519142) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 105560230330392) (lf 972878685722574886) (lf 1812127763)) (node (lf 34638576050203) (lf 1026937269984591926) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332622901280) (lf 1035953265466703962) (lf 53332622901280) (lf 53332622901280)) (node (lf 3244369) (lf 1130514570298343492) (lf 3244369) (lf 3244369))) (node (node (lf 10805813389) (lf 1035913683047727132) (lf 999906881764573252) (lf 10805813389)) (node (lf 46734412128261) (lf 1026937269984591930) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282160193960349040712) (lf 1103503963624030216) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1080958477897957420) (lf 7010501413119470108680) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 15369347237) (lf 8486421102795223040044) (lf 111057654382666) (lf 15369347237)) (node (lf 119310502109321) (lf 1008911878103760960) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056439) (lf 1130512368456482842) (lf 2056439) (lf 2056439)) (node (lf 1026926277485690944) (lf 7453223273088327909388) (lf 1026926277485690944) (lf 1026926277485690944)))))) (node (node (node (node (node (lf 90117) (lf 1080969473014235200) (lf 792710503452721164) (lf 90117)) (node (lf 125906229436549) (lf 9150539918246993887276) (lf 118754235842640) (lf 125906229436549)) (node (lf 118760746303624) (lf 9150620994035402981440) (lf 118760746303624) (lf 118760746303624)) (node (lf 2056371) (lf 134700510019610) (lf 2056371) (lf 2056371))) (node (node (lf 352267) (lf 1080989262411497483) (lf 101165405372442) (lf 352267)) (node (lf 12819243183) (lf 131953475846196) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1117004866230616140) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 134701985955882) (lf 3162383) (lf 3162383))) (node (node (lf 1466515) (lf 109957203165208) (lf 7305766428382346068006) (lf 1466515)) (node (lf 32438948806682) (lf 737334) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101313184) (lf 126452293746778) (lf 15101313184) (lf 15101313184)) (node (lf 3277151) (lf 1130525565414785092) (lf 3277151) (lf 3277151))) (node (node (lf 4228128799) (lf 85767947239452) (lf 108864000032838) (lf 4228128799)) (node (lf 112713432342723) (lf 15301640250) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030076801067) (lf 1130534357481406472) (lf 61030076801067) (lf 61030076801067)) (node (lf 98959670804487) (lf 828753600028393480) (lf 98959670804487) (lf 98959670804487)))) (node (node (node (lf 1335429) (lf 1026932874555457612) (lf 972878683977744396) (lf 1335429)) (node (lf 12416589989) (lf 9150620983040286703660) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 9150539933640156676168) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 1130514567882424352) (lf 16712130791) (lf 16712130791))) (node (node (lf 6346382602072256233604) (lf 131950724497520) (lf 101165808025632) (lf 6346382602072256233604)) (node (lf 12953460911) (lf 112155286782006) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332377) (lf 9150611997831264501844) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326235) (lf 1130507971886301232) (lf 3326235) (lf 3326235))) (node (node (lf 116560313417874) (lf 737304) (lf 12348686378) (lf 116560313417874)) (node (lf 12886466734) (lf 123153758814262) (lf 12886466734) (lf 12886466734)) (node (lf 57731139264549) (lf 1117018059967381604) (lf 57731139264549) (lf 57731139264549)) (node (lf 94567328481304) (lf 138002266128458) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 14966579351) (lf 85770363420700) (lf 7305793463174249873470) (lf 14966579351)) (node (lf 8412634141899923931268) (lf 1117018059967332410) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826572574827) (lf 1103489670241091596) (lf 69826572574827) (lf 69826572574827)) (node (lf 9328607286) (lf 909828288926007304) (lf 9328607286) (lf 9328607286)))) (node (node (node (lf 2483134469) (lf 15033491552) (lf 828750302432985110) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 900818886352912436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062962225558880396) (lf 1026930674659786824) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16779215084) (lf 1130511269615927332) (lf 16779215084) (lf 16779215084))) (node (node (lf 1433739) (lf 1008900880973791256) (lf 909817289648717860) (lf 1433739)) (node (lf 3959840787) (lf 1008911876090232886) (lf 3959840787) (lf 3959840787)) (node (lf 136354006204616) (lf 16643981402) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244331) (lf 134703329247300) (lf 3244331) (lf 3244331))) (node (node (lf 48930482233367) (lf 1035953265466703896) (lf 999910174259494954) (lf 48930482233367)) (node (lf 106115624272032) (lf 900825483422728250) (lf 106115624272032) (lf 106115624272032)) (node (lf 57731273252903) (lf 1103464381204840456) (lf 57731273252903) (lf 57731273252903)) (node (lf 810733704162213916) (lf 5534653800828964536328) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 123708011454623) (lf 94561892745260) (lf 972881979022901310) (lf 123708011454623)) (node (lf 1035937878814244998) (lf 900825487046672448) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131957436235950) (lf 1130493676490096662) (lf 131957436235950) (lf 131957436235950)) (node (lf 105562444922938) (lf 7969876220142187741192) (lf 105562444922938) (lf 105562444922938)))) (node (node (node (lf 581639) (lf 1138814) (lf 8191210135125922136086) (lf 581639)) (node (lf 129754184655012) (lf 9150485879449511854132) (lf 129754184655012) (lf 129754184655012)) (node (lf 14966972615) (lf 13691240524) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 1103486373450989606) (lf 3293443) (lf 3293443))) (node (node (lf 5435957257) (lf 136347495350296) (lf 792724797103882278) (lf 5435957257)) (node (lf 65425170161703) (lf 109959619084342) (lf 65425170161703) (lf 65425170161703)) (node (lf 123160269275294) (lf 15436071014) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211591) (lf 1130512370872401982) (lf 3211591) (lf 3211591))) (node (node (lf 86871888846986) (lf 810733698457960476) (lf 891817192172601406) (lf 86871888846986)) (node (lf 14161600707) (lf 1026930672914726970) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1103486371437723656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 864785695783780396) (lf 7231817306008113594376) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 11208532131) (lf 864785692495446060) (lf 999906875724660804) (lf 11208532131)) (node (lf 44535120437257) (lf 136352327729216) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175169712) (lf 134700241584150) (lf 16175169712) (lf 16175169712)) (node (lf 131948912001031) (lf 999873891047030792) (lf 131948912001031) (lf 131948912001031))))) (node (node (node (node (lf 286727) (lf 954873081494143048) (lf 909804095509184524) (lf 286727)) (node (lf 10847144912192639614982) (lf 131952938975276) (lf 8781650096957661364312) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 105561572851776) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 1130493677161185312) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1663115) (lf 126453166194790) (lf 882790196339834906) (lf 1663115)) (node (lf 16040583343) (lf 8486511179185817124916) (lf 16040583343) (lf 16040583343)) (node (lf 116562394103954) (lf 126458065109076) (lf 116562394103954) (lf 116562394103954)) (node (lf 3293455) (lf 138001863180330) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 109958276907032) (lf 7453376409769309945894) (lf 14161207443)) (node (lf 69823350956091) (lf 868406) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 131949851967578) (lf 6913040483) (lf 6913040483)) (node (lf 3228009) (lf 134703462613062) (lf 3228009) (lf 3228009))) (node (node (lf 6375596059) (lf 8265006121918684200988) (lf 999910180299456586) (lf 6375596059)) (node (lf 125907840311491) (lf 123151745499194) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320978986) (lf 1130491476795719692) (lf 60480320978986) (lf 60480320978986)) (node (lf 864790093830291508) (lf 8781397851398063046664) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 1597575) (lf 1080976068271767563) (lf 7305766414088694906892) (lf 1597575)) (node (lf 828759099600830600) (lf 94566456573996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388872717) (lf 125357748158536) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528373178456) (lf 134700912672800) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 7527046286980775231620) (lf 10469212184) (lf 7969849211738563002400) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 123151745237046) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769417) (lf 9150621005030519259220) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 1103492971191943216) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 868376) (lf 130854232637482) (lf 1237015)) (node (lf 12819218590) (lf 1117018059967332406) (lf 12819218590) (lf 12819218590)) (node (lf 55531914428452) (lf 1117018060370149476) (lf 55531914428452) (lf 55531914428452)) (node (lf 105562444922904) (lf 138003608223824) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 35736342749209) (lf 9150593952646429409308) (lf 882809987549134910) (lf 35736342749209)) (node (lf 1630279) (lf 1117019159478976570) (lf 1630279) (lf 1630279)) (node (lf 62129856897103) (lf 1130514566540247052) (lf 62129856897103) (lf 62129856897103)) (node (lf 1105974) (lf 101164197412872) (lf 1105974) (lf 1105974)))) (node (node (node (lf 1122437) (lf 15301959780) (lf 828753600967917590) (lf 1122437)) (node (lf 26941055131685) (lf 105565196386356) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1035937873914544200) (lf 5436465223) (lf 5436465223)) (node (lf 69826438225983) (lf 134701180911652) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695879) (lf 12080021528) (lf 7010555471708161441828) (lf 1695879)) (node (lf 1482805) (lf 1116998268757737526) (lf 1482805) (lf 1482805)) (node (lf 52232909905947) (lf 15033253984) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244337) (lf 138002266783818) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 1080990361923141656) (lf 909828291610361904) (lf 1269787)) (node (lf 1597507) (lf 105559156588602) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1103469878763061256) (lf 131407143526599) (lf 131407143526599)) (node (lf 918820095219302428) (lf 7305541231908302716936) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 123708011454609) (lf 1035922479140749356) (lf 8191327250706466537534) (lf 123708011454609)) (node (lf 44535120453701) (lf 918839885556187200) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 1130500273559961622) (lf 1974385) (lf 1974385)) (node (lf 116557561364538) (lf 891787498379329544) (lf 116557561364538) (lf 116557561364538)))) (node (node (node (lf 1630343) (lf 9329000538) (lf 738675004102967322) (lf 1630343)) (node (lf 1433647) (lf 8412634130898297126964) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 8486529206778466173004) (lf 44535523156041) (lf 44535523156041)) (node (lf 3178761) (lf 1103490771497566246) (lf 3178761) (lf 3178761))) (node (node (lf 9731940489) (lf 475160) (lf 1071947978161602598) (lf 9731940489)) (node (lf 12953526453) (lf 1026932871938015286) (lf 12953526453) (lf 12953526453)) (node (lf 14966964382) (lf 136355548954736) (lf 14966964382) (lf 14966964382)) (node (lf 3342663) (lf 1130525565012131902) (lf 3342663) (lf 3342663))) (node (node (lf 18143888236557) (lf 810733703289798684) (lf 999903583229689918) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 112156226453562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 1130512367248523272) (lf 66528037642343) (lf 66528037642343)) (node (lf 94567328858156) (lf 8191047997842755108872) (lf 94567328858156) (lf 94567328858156))) (node (node (lf 55528894341157) (lf 864785694911365164) (lf 909835983359918150) (lf 55528894341157)) (node (lf 57730333810761) (lf 105560230543424) (lf 57730333810761) (lf 57730333810761)) (node (lf 811091) (lf 1130493676758532122) (lf 811091) (lf 811091)) (node (lf 900825487650652224) (lf 6493947545257412608012) (lf 900825487650652224) (lf 900825487650652224))))) (node (node (node (node (lf 548875) (lf 1035937874518523976) (lf 1071933684510441484) (lf 548875)) (node (lf 15503581351) (lf 8412724198492798189612) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 112163608428616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007221) (lf 1103478676466827296) (lf 2007221) (lf 2007221))) (node (node (lf 42334217805837) (lf 126452293746699) (lf 855771894291709984) (lf 42334217805837)) (node (lf 35737416605713) (lf 1026919679543509044) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704925252) (lf 14228111444) (lf 5704925252) (lf 5704925252)) (node (lf 3277079) (lf 16844980266) (lf 3277079) (lf 3277079))) (node (node (lf 14295474323) (lf 13690830872) (lf 101166881308714) (lf 14295474323)) (node (lf 69823216705583) (lf 123151745499190) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504023779) (lf 1035951068054077536) (lf 15504023779) (lf 15504023779)) (node (lf 3285391) (lf 134703462809670) (lf 3285391) (lf 3285391))) (node (node (lf 10805829787) (lf 864776898818342940) (lf 12348883024) (lf 10805829787)) (node (lf 125908377215173) (lf 8456454202) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177933) (lf 1130494775330652172) (lf 16175177933) (lf 16175177933)) (node (lf 12080021515) (lf 909801896485928968) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 1335443) (lf 112159515197516) (lf 8191210129628363997196) (lf 1335443)) (node (lf 101166882275464) (lf 98959939256372) (lf 101166882275464) (lf 101166882275464)) (node (lf 43985633050636) (lf 136352864600136) (lf 43985633050636) (lf 43985633050636)) (node (lf 136905775325369) (lf 1130494776941264932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647215) (lf 1116978477548142616) (lf 87967910199328) (lf 647215)) (node (lf 16174686353) (lf 131948912001078) (lf 16174686353) (lf 16174686353)) (node (lf 12691792317210304249880) (lf 116556689129556) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162407) (lf 1103500667773452336) (lf 3162407) (lf 3162407))) (node (node (lf 10256524826167014998022) (lf 136347495645208) (lf 972881979022753834) (lf 10256524826167014998022)) (node (lf 4362584096) (lf 1117019159478976566) (lf 4362584096) (lf 4362584096)) (node (lf 1099008066820260004) (lf 1080990362862747750) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9328869400) (lf 138004682096720) (lf 9328869400) (lf 9328869400))) (node (node (lf 35736342700049) (lf 85770363551772) (lf 7969885257028256448574) (lf 35736342700049)) (node (lf 12027736546106405347334) (lf 8456585274) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826438324303) (lf 134699570495500) (lf 69826438324303) (lf 69826438324303)) (node (lf 9329000502) (lf 7453340364479616499720) (lf 9329000502) (lf 9329000502)))) (node (node (node (lf 11074117765) (lf 1138794) (lf 882806692101259286) (lf 11074117765)) (node (lf 26391299309604) (lf 864790092957876276) (lf 26391299309604) (lf 26391299309604)) (node (lf 6375989323) (lf 9150666034429723279432) (lf 6375989323) (lf 6375989323)) (node (lf 69826371108926) (lf 134701181108260) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 7600842271574581133446) (lf 105557411676184) (lf 855785095276511268) (lf 7600842271574581133446)) (node (lf 12416622771) (lf 13422362678) (lf 12416622771) (lf 12416622771)) (node (lf 51683154018330) (lf 126459138850916) (lf 51683154018330) (lf 51683154018330)) (node (lf 3244351) (lf 138003206307928) (lf 3244351) (lf 3244351))) (node (node (lf 50031738740763) (lf 8456585240) (lf 1071957878195994672) (lf 50031738740763)) (node (lf 5570617411) (lf 105560230330426) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941351) (lf 1103473177297993736) (lf 135805726941351) (lf 135805726941351)) (node (lf 1008892087766876188) (lf 828744803935240200) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 1008911880453079184) (lf 864785690750566444) (lf 8781650082664010203198) (lf 1008911880453079184)) (node (lf 48933703852103) (lf 954868681233039424) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454063665) (lf 1103489670912180246) (lf 62129454063665) (lf 62129454063665)) (node (lf 9328869434) (lf 8781541966586139164680) (lf 9328869434) (lf 9328869434)))) (node (node (node (lf 9740205138888510980100) (lf 1026943867054456843) (lf 792718200034115610) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 8412670159695316156468) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 1026932873683042380) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293449) (lf 137999850012710) (lf 3293449) (lf 3293449))) (node (node (lf 11879456905) (lf 12885426200) (lf 891813892429758502) (lf 11879456905)) (node (lf 136352328261812) (lf 14227767350) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332689952801) (lf 123152416637018) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342667) (lf 1130534361105285182) (lf 3342667) (lf 3342667))) (node (node (lf 10805813403) (lf 918820090991263772) (lf 909834889216999492) (lf 10805813403)) (node (lf 55530505183301) (lf 1117004865827602490) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227529) (lf 137997836746760) (lf 62129454227529) (lf 62129454227529)) (node (lf 94565113888779) (lf 720650712538939400) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 15369281699) (lf 900814491930394668) (lf 8191327255104513048646) (lf 15369281699)) (node (lf 119310502125765) (lf 8486511185782886891584) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023669) (lf 138001058578458) (lf 2023669) (lf 2023669)) (node (lf 12885426187) (lf 738667307521572876) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954875280517398604) (lf 792710507210866700) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 8855464070661142249516) (lf 11208532105) (lf 11208532105)) (node (lf 927853687049044106) (lf 116561655005256) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147447) (lf 1103486373048336416) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017453136398098442) (lf 136348770959466) (lf 882806692772347936) (lf 81000834017453136398098442)) (node (lf 11216124826914795126800) (lf 9150666023434607001652) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098997070630109380) (lf 8486511196778003169364) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195163) (lf 16845176874) (lf 3195163) (lf 3195163))) (node (node (lf 14295670941) (lf 14227767320) (lf 972874282441244714) (lf 14295670941)) (node (lf 96114251527134608856825886) (lf 8456454198) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007331) (lf 8855473108646722584676) (lf 15504007331) (lf 15504007331)) (node (lf 3187075) (lf 134703731048522) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 125354795368476) (lf 1071975470918910040) (lf 10671579287)) (node (lf 125907840311429) (lf 123153758814266) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 1130500272888872972) (lf 15906480301) (lf 15906480301)) (node (lf 98965375500340) (lf 7453277314084833198088) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 1089541) (lf 116557561544788) (lf 8191327223218675843084) (lf 1089541)) (node (lf 58827831877675) (lf 1035926877187260468) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 8486529204579442917448) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521802424) (lf 1130500274499485732) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302673) (lf 864785690750451736) (lf 792723697592254500) (lf 1302673)) (node (lf 3691421747) (lf 918839882200645686) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930377) (lf 15301640282) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309863) (lf 1103512762401538096) (lf 3309863) (lf 3309863))) (node (node (lf 86871553228934) (lf 123152416636952) (lf 909834881834975274) (lf 86871553228934)) (node (lf 106115691389089) (lf 8456585270) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 136347898544234) (lf 1892455) (lf 1892455)) (node (lf 131950724382744) (lf 138003608305758) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 87046201075363972919820304) (lf 7084360466799689891884) (lf 909831583702794302) (lf 87046201075363972919820304)) (node (lf 127007486189767) (lf 7822320312737077985344) (lf 127007486189767) (lf 127007486189767)) (node (lf 110621361578709332299202606) (lf 1130488178931875862) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 136348770959414) (lf 8781505937789120135176) (lf 136348770959414) (lf 136348770959414)))) (node (node (node (lf 13221798021) (lf 16644104312) (lf 999900282413105174) (lf 13221798021)) (node (lf 97318390243469) (lf 8265042163909842763828) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 9150539935839179931724) (lf 7449862223) (lf 7449862223)) (node (lf 3219847) (lf 137999849701414) (lf 3219847) (lf 3219847))) (node (node (lf 3288473613) (lf 123151745204248) (lf 7453340379872779288612) (lf 3288473613)) (node (lf 34638307680295) (lf 1035937872303685686) (lf 34638307680295) (lf 34638307680295)) (node (lf 12913153249393756454942) (lf 15301853284) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195205) (lf 16845832296) (lf 3195205) (lf 3195205))) (node (node (lf 85232590957989897477251082) (lf 6641602571436743295004) (lf 972874282441506864) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 918844280247222330) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 1103478674856214536) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1080949681804935196) (lf 8191029983444245594120) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 2886000675) (lf 94565114003500) (lf 891820485338775620) (lf 2886000675)) (node (lf 48933166964745) (lf 123158187999296) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175186156) (lf 134700241387542) (lf 16175186156) (lf 16175186156)) (node (lf 7114014727) (lf 972852292208951304) (lf 7114014727) (lf 7114014727)))) (node (node (node (lf 900799099506311300) (lf 1080987065200279648) (lf 882806692369694746) (lf 900799099506311300)) (node (lf 4228243495) (lf 123157382692916) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 1035940072937799756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3244301) (lf 134701315325990) (lf 3244301) (lf 3244301))) (node (node (lf 3422773267) (lf 1116998268757737496) (lf 999900283486847014) (lf 3422773267)) (node (lf 32439015923739) (lf 1035944469373550646) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332220182560) (lf 125352782102618) (lf 53332220182560) (lf 53332220182560)) (node (lf 3293521) (lf 134703328395332) (lf 3293521) (lf 3293521))) (node (node (lf 87971467575436) (lf 1116978477548355612) (lf 107764488405060) (lf 87971467575436)) (node (lf 97926090784102505085681668) (lf 1080980466318344250) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196222757368004680) (lf 1130525561388253192) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 1116987273641295879) (lf 7305649318299359805448) (lf 1116987273641295879) (lf 1116987273641295879))) (node (node (lf 12148056197) (lf 9150503889449974857772) (lf 8191327257303536304202) (lf 12148056197)) (node (lf 118760746303684) (lf 1026926275271098432) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023651) (lf 1130514567479771162) (lf 2023651) (lf 2023651)) (node (lf 1035933476740448320) (lf 7969732107153134878732) (lf 1035933476740448320) (lf 1035933476740448320)))))) (node (node (node (node (node (lf 155653) (lf 1116998270033264704) (lf 101164465340428) (lf 155653)) (node (lf 8412526040113556504708) (lf 954857687458938924) (lf 1071975465952673872) (lf 8412526040113556504708)) (node (lf 118760746287240) (lf 1035933475868033088) (lf 118760746287240) (lf 118760746287240)) (node (lf 1859795) (lf 137999044902938) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 1117018061242564708) (lf 7305766421785276301338) (lf 614411)) (node (lf 16040468655) (lf 136351522422836) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 14227816532) (lf 5704933395) (lf 5704933395)) (node (lf 3211535) (lf 138000520839210) (lf 3211535) (lf 3211535))) (node (node (lf 1728659) (lf 1008916274136809496) (lf 8191210143922015158310) (lf 1728659)) (node (lf 1564735) (lf 15033172022) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 131948912394330) (lf 123709958062240) (lf 123709958062240)) (node (lf 3318163) (lf 134703328591940) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 1116978477548388380) (lf 1071965575314260038) (lf 6375612447)) (node (lf 117111478853827) (lf 16107044922) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 1103464381473275916) (lf 61030076604459) (lf 61030076604459)) (node (lf 98959670804491) (lf 7010510420318724866056) (lf 98959670804491) (lf 98959670804491)))) (node (node (node (lf 1597573) (lf 1035940073810214988) (lf 999900281742016524) (lf 1597573)) (node (lf 11879620745) (lf 1035922480751755308) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 954873080621727816) (lf 44535388921925) (lf 44535388921925)) (node (lf 16645021926) (lf 134700912476192) (lf 16645021926) (lf 16645021926))) (node (node (lf 7526974222789667537028) (lf 136348771008632) (lf 1071957877122252832) (lf 7526974222789667537028)) (node (lf 16174686383) (lf 116553870164022) (lf 16174686383) (lf 16174686383)) (node (lf 66526426865737) (lf 1026937271729553492) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 1103489672657010736) (lf 3178785) (lf 3178785))) (node (node (lf 116560313335940) (lf 15033171992) (lf 118759604551722) (lf 116560313335940)) (node (lf 12886466718) (lf 1035953265466703926) (lf 12886466718) (lf 12886466718)) (node (lf 57731139018789) (lf 125352782151780) (lf 57731139018789) (lf 57731139018789)) (node (lf 98965375057944) (lf 1130534361910591562) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 14966841503) (lf 8412724189696705167388) (lf 882809985938522174) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 125352782102586) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856929871) (lf 1130511268005314572) (lf 62129856929871) (lf 62129856929871)) (node (lf 105562444922934) (lf 101164197216264) (lf 105562444922934) (lf 105562444922934)))) (node (node (node (lf 4630618117) (lf 15033171979) (lf 8191075027137100775446) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 12080070708) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129756131000460) (lf 1035937872572366920) (lf 129756131000460) (lf 129756131000460)) (node (lf 69826975227999) (lf 1103490771363348516) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1695883) (lf 1035922479140667416) (lf 972867685371428900) (lf 1695883)) (node (lf 12148170915) (lf 1026926274868150326) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007624) (lf 1032282) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309867) (lf 134703463465030) (lf 3309867) (lf 3309867))) (node (node (lf 48929945346057) (lf 125351439925272) (lf 111057654333482) (lf 48929945346057)) (node (lf 106115624206496) (lf 918839882200645690) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808365639) (lf 1130485978969063432) (lf 61029808365639) (lf 61029808365639)) (node (lf 85771235573788) (lf 5682227753418909384712) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 106113677893777) (lf 864785690750533676) (lf 999903577189777470) (lf 106113677893777)) (node (lf 1035941177416278150) (lf 7822338327135587500096) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131957436039342) (lf 1130494776001740822) (lf 131957436039342) (lf 131957436039342)) (node (lf 109960223064122) (lf 8191237149027105013768) (lf 109960223064122) (lf 109960223064122)))) (node (node (node (lf 1122439) (lf 123154631229530) (lf 855766399552307222) (lf 1122439)) (node (lf 129754184654988) (lf 900818889976905780) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040714439) (lf 1117004865827717196) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 1130507971215212582) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 8456159256) (lf 101166210170918) (lf 3288604689)) (node (lf 65425170161687) (lf 954875276826345526) (lf 65425170161687) (lf 65425170161687)) (node (lf 15034212510) (lf 16107044970) (lf 15034212510) (lf 15034212510)) (node (lf 3227975) (lf 1130514569895690302) (lf 3227975) (lf 3227975))) (node (node (lf 85772310036618) (lf 810733698726395932) (lf 909831590682116158) (lf 85772310036618)) (node (lf 15235342531) (lf 1035937872303685690) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243941) (lf 1130507969201946632) (lf 62129454243941) (lf 62129454243941)) (node (lf 954857688331354156) (lf 7305604282303086018568) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 12013838499) (lf 8412580083304722071596) (lf 107759119499332) (lf 12013838499)) (node (lf 57730333745221) (lf 12885934144) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 137998776467478) (lf 974947) (lf 974947)) (node (lf 131950724382778) (lf 675616912738271244) (lf 131950724382778) (lf 131950724382778))))) (node (node (node (node (lf 548871) (lf 13422878792) (lf 76971182997516) (lf 548871)) (node (lf 10847144912193109417990) (lf 136350985551916) (lf 1071975465952804952) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 9150666030031676768320) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040053) (lf 1103473178908606496) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 1080990361923141643) (lf 84669375315994) (lf 1155085)) (node (lf 1071961176731410598) (lf 9150593965840568942644) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 14227947604) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 138001997414442) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 1080973869248479256) (lf 909818391173873702) (lf 12013756563)) (node (lf 69823350956087) (lf 16107044918) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 1026943867457142880) (lf 7181475939) (lf 7181475939)) (node (lf 3309929) (lf 138001997496390) (lf 3309929) (lf 3309929))) (node (node (lf 4228112407) (lf 8412580074508629049372) (lf 111063023288394) (lf 4228112407)) (node (lf 125908377182403) (lf 126450683035706) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320782378) (lf 1103472078054785036) (lf 60480320782378) (lf 60480320782378)) (node (lf 900818890580885556) (lf 792708304429465608) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 1204363) (lf 1080976070084001868) (lf 7453340366678639755276) (lf 1204363)) (node (lf 101166882275492) (lf 9150666019036560490540) (lf 101166882275492) (lf 101166882275492)) (node (lf 43985633099844) (lf 126457259802696) (lf 43985633099844) (lf 43985633099844)) (node (lf 8121139304) (lf 137999447556128) (lf 8121139304) (lf 8121139304))) (node (node (lf 139275) (lf 1026906483658555416) (lf 8191210140623480274976) (lf 139275)) (node (lf 132504104607917) (lf 125351036928054) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287234073) (lf 1035944470984310868) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326241) (lf 1130514568956166192) (lf 3326241) (lf 3326241))) (node (node (lf 30238247673875) (lf 16107044888) (lf 882809985133166634) (lf 30238247673875)) (node (lf 1581121) (lf 125352782102582) (lf 1581121) (lf 1581121)) (node (lf 57181383196708) (lf 1080990361923174502) (lf 57181383196708) (lf 57181383196708)) (node (lf 109960491499544) (lf 16442523728) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 35736342732825) (lf 1008892086894460956) (lf 8781532989073698357310) (lf 35736342732825)) (node (lf 12027628456416746422278) (lf 126452293746746) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129856897071) (lf 134699570298892) (lf 62129856897071) (lf 62129856897071)) (node (lf 9328869430) (lf 1071957875511640072) (lf 9328869430) (lf 9328869430)))) (node (node (node (lf 11074084997) (lf 15436144742) (lf 792716001010860054) (lf 11074084997)) (node (lf 26941055131661) (lf 864790090541957172) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1080973869248757832) (lf 6376005711) (lf 6376005711)) (node (lf 69826908110942) (lf 137999715794980) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 1433759) (lf 1026919677798285336) (lf 7453277329477995986980) (lf 1433759)) (node (lf 3557179428) (lf 105561572507702) (lf 3557179428) (lf 3557179428)) (node (lf 52232909840411) (lf 131956428636256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260721) (lf 16443179088) (lf 3260721) (lf 3260721))) (node (node (lf 32437539397651) (lf 126452293746712) (lf 101166881570864) (lf 32437539397651)) (node (lf 4765294659) (lf 1008911876090232890) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 1130491476527284232) (lf 131407143526567) (lf 131407143526567)) (node (lf 954848888546885643) (lf 7453115184498247565320) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 864779649745649808) (lf 94565113970732) (lf 972881980096708670) (lf 864779649745649808)) (node (lf 48933166964805) (lf 116561118134336) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856913489) (lf 134702523662358) (lf 62129856913489) (lf 62129856913489)) (node (lf 475147) (lf 7969885227341442498568) (lf 475147) (lf 475147)))) (node (node (node (lf 1122313) (lf 131950724382810) (lf 747682203357724698) (lf 1122313)) (node (lf 3288719403) (lf 8486421107193269551156) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 1026932872340865100) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211529) (lf 1130512369261789222) (lf 3211529) (lf 3211529))) (node (node (lf 10805715085) (lf 7114014744) (lf 828759099599880230) (lf 10805715085)) (node (lf 136902151184565) (lf 1035940071326974006) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 16107159664) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 134702925938750) (lf 3195211) (lf 3195211))) (node (node (lf 2147721242) (lf 85765799723036) (lf 104465953521726) (lf 2147721242)) (node (lf 1613893) (lf 1026932871938015290) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 1103492968507588616) (lf 62129454243913) (lf 62129454243913)) (node (lf 1008900883859898412) (lf 693629116385280008) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 10773132750418740527108) (lf 7527172396562072010796) (lf 8781560015069509140550) (lf 10773132750418740527108)) (node (lf 48933703852041) (lf 1080969471202115648) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 1130494776270176282) (lf 811059) (lf 811059)) (node (lf 918839886428602432) (lf 720652909012058124) (lf 918839886428602432) (lf 918839886428602432))))) (node (node (node (node (lf 286739) (lf 1035937874786959432) (lf 828759097855049740) (lf 286739)) (node (lf 1035923583015338118) (lf 8486511174787770613804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 918844282260521032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023543) (lf 1130500274231050272) (lf 2023543) (lf 2023543))) (node (node (lf 80999653353768227677749252) (lf 126453166358630) (lf 909815090625462304) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 8855473082258443518004) (lf 62126769446957) (lf 62126769446957)) (node (lf 5906276420) (lf 1026937269984641108) (lf 5906276420) (lf 5906276420)) (node (lf 3293463) (lf 138003205521450) (lf 3293463) (lf 3293463))) (node (node (lf 14295670931) (lf 1008918473160097816) (lf 855780690384781354) (lf 14295670931)) (node (lf 69823216705567) (lf 125351037190198) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789635) (lf 9150666047623862812768) (lf 15369789635) (lf 15369789635)) (node (lf 3309935) (lf 138001997692998) (lf 3309935) (lf 3309935))) (node (node (lf 10805829783) (lf 109961632350236) (lf 130854232637520) (lf 10805829783)) (node (lf 117111478853765) (lf 1026943867054456890) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177901) (lf 134699569987596) (lf 16175177901) (lf 16175177901)) (node (lf 98965375369268) (lf 999873890375516168) (lf 98965375369268) (lf 98965375369268)))) (node (node (node (lf 1597587) (lf 14228185172) (lf 855760901994168332) (lf 1597587)) (node (lf 101166882259080) (lf 864790088797044788) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886871749) (lf 13422805064) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905708437720) (lf 134701180600356) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 81605370723245044590002182) (lf 85770362912792) (lf 747687700915863588) (lf 81605370723245044590002182)) (node (lf 132504104607889) (lf 136347495383094) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709622493385) (lf 9150666041026793046100) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211559) (lf 1130525564072607792) (lf 3211559) (lf 3211559))) (node (node (lf 10256632915856673923078) (lf 8456454168) (lf 999903577189629994) (lf 10256632915856673923078)) (node (lf 35738289045536) (lf 126452293746742) (lf 35738289045536) (lf 35738289045536)) (node (lf 1099004218327990436) (lf 1117019159881777254) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 123154631229464) (lf 1130525566756962392) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 53330676293657) (lf 1080949680932519964) (lf 8191246185913173721150) (lf 53330676293657)) (node (lf 12027736546106338197510) (lf 1117024657037197370) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324271) (lf 137998105378828) (lf 69826438324271) (lf 69826438324271)) (node (lf 131950724382774) (lf 855758701360300040) (lf 131950724382774) (lf 131950724382774)))) (node (node (node (lf 13221601413) (lf 16107233392) (lf 909828289865531414) (lf 13221601413)) (node (lf 26391299309580) (lf 7527172400960118521908) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449731147) (lf 1080973870188331080) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 137999715991588) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 109955995058200) (lf 101166076264484) (lf 1187857)) (node (lf 12148170917) (lf 109957203165238) (lf 12148170917) (lf 12148170917)) (node (lf 50033282596890) (lf 15301689444) (lf 50033282596890) (lf 50033282596890)) (node (lf 3277119) (lf 134705074077790) (lf 3277119) (lf 3277119))) (node (node (lf 50031738707987) (lf 1117024657037197336) (lf 7969849220534656024624) (lf 50031738707987)) (node (lf 5570650179) (lf 1080969471201902650) (lf 5570650179) (lf 5570650179)) (node (lf 131407143297191) (lf 1130494775062216712) (lf 131407143297191) (lf 131407143297191)) (node (lf 1026906486276390940) (lf 7010438362724686807048) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 1008911880453062800) (lf 900814488306401324) (lf 1071961172301643838) (lf 1008911880453062800)) (node (lf 57729796874311) (lf 8855392024062220468288) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129789796400) (lf 1130511268676403222) (lf 62129789796400) (lf 62129789796400)) (node (lf 123154631229498) (lf 909801896888844296) (lf 123154631229498) (lf 123154631229498)))) (node (node (node (lf 9740205143287027277830) (lf 1026943869671735392) (lf 101165404864538) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 9150539922645040398388) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 1035940071595622476) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326217) (lf 1103500667102363686) (lf 3326217) (lf 3326217))) (node (node (lf 11879587985) (lf 1026926274868150296) (lf 909828290939273254) (lf 11879587985)) (node (lf 34638576115755) (lf 116554273030198) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287299617) (lf 1117015860944044122) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178833) (lf 1103490773510832196) (lf 3178833) (lf 3178833))) (node (node (lf 88521223397517) (lf 1008892084880850972) (lf 107764488208452) (lf 88521223397517)) (node (lf 55531042054213) (lf 112158642372666) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 1103500665089097736) (lf 66527500738633) (lf 66527500738633)) (node (lf 94567328989228) (lf 720650714149552136) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 125906229436579) (lf 112161729380396) (lf 972886378143219782) (lf 125906229436579)) (node (lf 110514274869385) (lf 1008911876761583680) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056437) (lf 1130507970409906202) (lf 2056437) (lf 2056437)) (node (lf 12886040640) (lf 828752500785184780) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 1106053) (lf 112159514902604) (lf 882806691430170636) (lf 1106053)) (node (lf 12416589991) (lf 9150611975841031946284) (lf 12416589991) (lf 12416589991)) (node (lf 113263389532298) (lf 8486457146985404858440) (lf 113263389532298) (lf 113263389532298)) (node (lf 8523800679) (lf 1130507970812559392) (lf 8523800679) (lf 8523800679))) (node (node (lf 95118293082253) (lf 9329164394) (lf 101165807829024) (lf 95118293082253)) (node (lf 91882494649641645491191824) (lf 1116991672091082804) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1777753) (lf 8855446078252865290324) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 138004682096682) (lf 3244315) (lf 3244315))) (node (node (lf 14295670917) (lf 1008922871206674456) (lf 96764002959402) (lf 14295670917)) (node (lf 96114251527134608588390430) (lf 1026943867054456886) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1035953273856082082) (lf 9150621013826612281444) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3219847) (lf 138002265931850) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 131951865233436) (lf 122058139566174) (lf 12819095707)) (node (lf 125908377182341) (lf 1035953265466703930) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080994217999302828) (lf 138001058463756) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1080962875944468532) (lf 855785093397463048) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 872488965) (lf 1080980468130512980) (lf 693636808805924886) (lf 872488965)) (node (lf 58827831894059) (lf 98963160481844) (lf 58827831894059) (lf 58827831894059)) (node (lf 129756131049668) (lf 1026930673317609544) (lf 129756131049668) (lf 129756131049668)) (node (lf 136905573990584) (lf 134702523777060) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1433745) (lf 900814488306286616) (lf 101166075953188) (lf 1433745)) (node (lf 3959857203) (lf 954868679756480566) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454554312) (lf 15435874394) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326247) (lf 1130534360165761072) (lf 3326247) (lf 3326247))) (node (node (lf 10134634630) (lf 1080987063388209176) (lf 108858631045162) (lf 10134634630)) (node (lf 106115691323553) (lf 1117024657037197366) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 1117024657439916144) (lf 61029942616135) (lf 61029942616135)) (node (lf 136348770959384) (lf 1130534363252768862) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 87046201075363972919787536) (lf 7379508371979579588652) (lf 7969903271426765963326) (lf 87046201075363972919787536)) (node (lf 127007486173379) (lf 109964048269376) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507192058063) (lf 1103469879702585366) (lf 132507192058063) (lf 132507192058063)) (node (lf 8456159239) (lf 7305793433487435923464) (lf 8456159239) (lf 8456159239)))) (node (node (node (lf 73735) (lf 16643981323) (lf 101165136936982) (lf 73735)) (node (lf 130304007577741) (lf 8412616116499787612212) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 13691076684) (lf 13893198023) (lf 13893198023)) (node (lf 3227907) (lf 1130500274633703462) (lf 3227907) (lf 3227907))) (node (node (lf 5435957261) (lf 125351036895256) (lf 7969849213937586257956) (lf 5435957261)) (node (lf 34638307680279) (lf 109958276907062) (lf 34638307680279) (lf 34638307680279)) (node (lf 105785658228184424664121374) (lf 15435907174) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227973) (lf 134706147819630) (lf 3227973) (lf 3227973))) (node (node (lf 85232590957989897410068490) (lf 7084324429206577840156) (lf 8191327243009885143088) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 954873077803057210) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 1130500272620437512) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1116978478823964700) (lf 693629112224530440) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 3422871587) (lf 94566456180780) (lf 909834882237677636) (lf 3422871587)) (node (lf 57729259986953) (lf 125357211287616) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507124990128) (lf 137998776270870) (lf 132507124990128) (lf 132507124990128)) (node (lf 9060565050) (lf 999873890375827464) (lf 9060565050) (lf 9060565050)))) (node (node (node (lf 1138699) (lf 1117015862219309152) (lf 101165405175834) (lf 1138699)) (node (lf 7449468967) (lf 125356405981236) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 1117004865827848268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260685) (lf 137999850209318) (lf 3260685) (lf 3260685))) (node (node (lf 5570256915) (lf 105561572507672) (lf 101166210678822) (lf 5570256915)) (node (lf 34088820293674) (lf 1080980466318344246) (lf 34088820293674) (lf 34088820293674)) (node (lf 123710025179297) (lf 126450951569498) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342673) (lf 138001863278660) (lf 3342673) (lf 3342673))) (node (node (lf 1302559) (lf 85770363125788) (lf 1071964475802632260) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 1117009263874179130) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196226605860044872) (lf 134699302060040) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1116987274916986924) (lf 7453223270889304653832) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 15369412773) (lf 116559775957036) (lf 8781650089261079969866) (lf 15369412773)) (node (lf 972888033719779464) (lf 1026926276613275712) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023635) (lf 137999044706330) (lf 2023635) (lf 2023635)) (node (lf 105560230330375) (lf 738667311682322444) (lf 105560230330375) (lf 105560230330375)))))) (node (node (node (node (node (lf 286725) (lf 105562445430848) (lf 855760899175432204) (lf 286725)) (node (lf 10846928735012479320070) (lf 11543461932) (lf 122052770775120) (lf 10846928735012479320070)) (node (lf 1663051) (lf 1080969471202246720) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 1130534358689366042) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 125352782102539) (lf 8191210137324945391642) (lf 1155211)) (node (lf 12819226791) (lf 12080627764) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 123159530176596) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 16845832234) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 1026930672914726936) (lf 855775195645329446) (lf 10403111059)) (node (lf 35738356244535) (lf 15301640246) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101264032) (lf 136347495776346) (lf 15101264032) (lf 15101264032)) (node (lf 3178857) (lf 1130534361507938372) (lf 3178857) (lf 3178857))) (node (node (lf 2080595991) (lf 85770363158556) (lf 111063023091786) (lf 2080595991)) (node (lf 125907571876035) (lf 16643981370) (lf 125907571876035) (lf 125907571876035)) (node (lf 58830516477995) (lf 1130485979237498892) (lf 58830516477995) (lf 58830516477995)) (node (lf 98965375074356) (lf 7305658325498614562824) (lf 98965375074356) (lf 98965375074356)))) (node (node (node (lf 1138823) (lf 112157300195339) (lf 1071957875780075532) (lf 1138823)) (node (lf 12416491657) (lf 1080958476085968940) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 13422510152) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 137999447359520) (lf 2039929) (lf 2039929))) (node (node (lf 7527046280383705464964) (lf 85765531074584) (lf 7231979448788838760480) (lf 7527046280383705464964)) (node (lf 132504104607919) (lf 475190) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972287513) (lf 1035944469642133588) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211553) (lf 1103490772168654896) (lf 3211553) (lf 3211553))) (node (node (lf 954862087519223940) (lf 15301640216) (lf 122058139484202) (lf 954862087519223940)) (node (lf 105565935485086) (lf 125351439925302) (lf 105565935485086) (lf 105565935485086)) (node (lf 57181383442500) (lf 9150666049822886068324) (lf 57181383442500) (lf 57181383442500)) (node (lf 9328574488) (lf 134704670638160) (lf 9328574488) (lf 9328574488))) (node (node (lf 8191210140627843104918) (lf 8486511165991677591580) (lf 7969876249829001691198) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 126450951569466) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929839) (lf 1103490769752735756) (lf 62129856929839) (lf 62129856929839)) (node (lf 109960223064118) (lf 972878683709308936) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 4630814725) (lf 15033524320) (lf 738672805079711766) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 98963160514612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8855473093253559795784) (lf 1695823) (lf 1695823)) (node (lf 69826975227967) (lf 1130512369127571492) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1302663) (lf 1116987273641295896) (lf 90166933143588) (lf 1302663)) (node (lf 12148170899) (lf 1035933474257109046) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454554312) (lf 125359358771296) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178801) (lf 138001998348358) (lf 3178801) (lf 3178801))) (node (node (lf 48930482233353) (lf 125352782102552) (lf 999917870841004074) (lf 48930482233353)) (node (lf 869299194036617376) (lf 954868679756480570) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 65428391780423) (lf 1103466580228128776) (lf 65428391780423) (lf 65428391780423)) (node (lf 864776899690758172) (lf 630578717441228808) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 123705863938193) (lf 900814488306368556) (lf 104460584615998) (lf 123705863938193)) (node (lf 1035941177349128326) (lf 8265060184905422045248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080995317645164718) (lf 137998775959574) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 109960491499578) (lf 882780300735184904) (lf 109960491499578) (lf 109960491499578)))) (node (node (node (lf 1237127) (lf 125353654517850) (lf 720660605593452570) (lf 1237127)) (node (lf 129753983254668) (lf 7822338320538517733428) (lf 129753983254668) (lf 129753983254668)) (node (lf 16040845519) (lf 112158642487372) (lf 16040845519) (lf 16040845519)) (node (lf 3326211) (lf 1103489671985922086) (lf 3326211) (lf 3326211))) (node (node (lf 5436088337) (lf 105557411708952) (lf 891803990382428198) (lf 5436088337)) (node (lf 531458844581576742) (lf 13690830902) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 123160269275294) (lf 16643981418) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260743) (lf 138001460625470) (lf 3260743) (lf 3260743))) (node (node (lf 86871821664394) (lf 7084360458003596869660) (lf 104465953325118) (lf 86871821664394)) (node (lf 14161633475) (lf 109959619084346) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 1103489669972656136) (lf 66527500755045) (lf 66527500755045)) (node (lf 11543085067) (lf 7453178234893030866952) (lf 11543085067) (lf 11543085067))) (node (node (lf 15235063971) (lf 864785693569187884) (lf 972885278631592004) (lf 15235063971)) (node (lf 48933166948361) (lf 1008911876090445888) (lf 48933166948361) (lf 48933166948361)) (node (lf 974931) (lf 1130534358420930582) (lf 974931) (lf 974931)) (node (lf 136348770959418) (lf 5903651734897633214476) (lf 136348770959418) (lf 136348770959418))))) (node (node (node (node (lf 155659) (lf 109960491647048) (lf 972854491231895564) (lf 155659)) (node (lf 88859811120685952352403462) (lf 11543756844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 1080969472141819968) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 1130494776672829472) (lf 2007269) (lf 2007269))) (node (node (lf 42333143965709) (lf 1080990363735162982) (lf 8191327230915257237530) (lf 42333143965709)) (node (lf 1450033) (lf 1008905281033994292) (lf 1450033) (lf 1450033)) (node (lf 48384216547396) (lf 131955623329876) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162391) (lf 138002265882666) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 1117002666804314136) (lf 8781559997477323096102) (lf 14161240211)) (node (lf 34638576148527) (lf 16643981366) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806339) (lf 1026943868799320160) (lf 6778806339) (lf 6778806339)) (node (lf 3342697) (lf 1103500669249847366) (lf 3342697) (lf 3342697))) (node (node (lf 6375596055) (lf 8486367050803601473564) (lf 118759604551760) (lf 6375596055)) (node (lf 117111747322053) (lf 7114276922) (lf 117111747322053) (lf 117111747322053)) (node (lf 58830449360938) (lf 1130493675819008012) (lf 58830449360938) (lf 58830449360938)) (node (lf 918833289358835764) (lf 855758700152176648) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 1335435) (lf 1117004867103031372) (lf 855760900383555596) (lf 1335435)) (node (lf 96768164659336) (lf 1080958477025542188) (lf 96768164659336) (lf 96768164659336)) (node (lf 43985633099788) (lf 13422641224) (lf 43985633099788) (lf 43985633099788)) (node (lf 8121139288) (lf 1130534359092019232) (lf 8121139288) (lf 8121139288))) (node (node (lf 647185) (lf 1035913683047514136) (lf 891800692518862880) (lf 647185)) (node (lf 12953460881) (lf 126450682773558) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769369) (lf 1080980466318524500) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178789) (lf 134701986218032) (lf 3178789) (lf 3178789))) (node (node (lf 30238650343447) (lf 16643981336) (lf 891817184522125354) (lf 30238650343447)) (node (lf 35738356162593) (lf 126450951569462) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 1117019159479009382) (lf 125909316706469) (lf 125909316706469)) (node (lf 112159514787864) (lf 16845176912) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 53328528777241) (lf 9150620974244193681436) (lf 7453376422963449479230) (lf 53328528777241)) (node (lf 98531217785703672605851654) (lf 131948912394298) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574799) (lf 137998105182220) (lf 69826572574799) (lf 69826572574799)) (node (lf 123154631229494) (lf 7231979435594699227144) (lf 123154631229494) (lf 123154631229494)))) (node (node (node (lf 13221568645) (lf 15436177510) (lf 909809593067323414) (lf 13221568645)) (node (lf 24741897609229) (lf 8265006135112823734324) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1117002666804592712) (lf 7449747535) (lf 7449747535)) (node (lf 69826908110910) (lf 1103500666968145956) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1695903) (lf 1035926877187244056) (lf 7969786163542802956324) (lf 1695903)) (node (lf 434226) (lf 918844280247222326) (lf 434226) (lf 434226)) (node (lf 50033349713947) (lf 136354475212896) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309873) (lf 16845832272) (lf 3309873) (lf 3309873))) (node (node (lf 50029725442067) (lf 131948912394264) (lf 972878686393663536) (lf 50029725442067)) (node (lf 5033730115) (lf 1026926274868150330) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 1103472077786349576) (lf 127008828350631) (lf 127008828350631)) (node (lf 10470121500) (lf 8190984947447971807240) (lf 10470121500) (lf 10470121500))) (node (node (lf 1008894837821505680) (lf 1116987273641377836) (lf 8781623061066245931070) (lf 1008894837821505680)) (node (lf 57729259987013) (lf 8412670166292385923136) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913457) (lf 138001058545686) (lf 62129856913457) (lf 62129856913457)) (node (lf 1138746) (lf 8191246156226359771144) (lf 1138746) (lf 1138746)))) (node (node (node (lf 9739988966106397196292) (lf 136348770959450) (lf 828753601236353050) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 116560312827956) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 8855464088253328293964) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227913) (lf 1130514568285077542) (lf 3227913) (lf 3227913))) (node (node (lf 11879456909) (lf 136347495383064) (lf 855785095410728998) (lf 11879456909)) (node (lf 16711622837) (lf 1117004865827602486) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018385) (lf 16644030584) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260747) (lf 138001460822078) (lf 3260747) (lf 3260747))) (node (node (lf 1946370060) (lf 864776894657511452) (lf 1071961177267748926) (lf 1946370060)) (node (lf 55530505150531) (lf 1035940071326974010) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500755017) (lf 1130514566271811592) (lf 66527500755017) (lf 66527500755017)) (node (lf 1026915282369413164) (lf 828750301493461000) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 10773348923200854310916) (lf 7822320301741961707564) (lf 972886377069412422) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 105561572720704) (lf 57729796874249) (lf 57729796874249)) (node (lf 679987) (lf 137999044395034) (lf 679987) (lf 679987)) (node (lf 954868683447631936) (lf 7010483400919983849484) (lf 954868683447631936) (lf 954868683447631936))))) (node (node (node (node (lf 548883) (lf 1117002667811340360) (lf 7010555458514021908492) (lf 548883)) (node (lf 11879637157) (lf 8486529189186280128556) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 8855355999663247949896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523817079) (lf 134702523744288) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000833945388945089052676) (lf 131948912394251) (lf 7010555469509138186272) (lf 81000833945388945089052676)) (node (lf 62125695672337) (lf 1035926878798266420) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564368595) (lf 1035944469373599828) (lf 14564368595) (lf 14564368595)) (node (lf 3326231) (lf 138003608223786) (lf 3326231) (lf 3326231))) (node (node (lf 12147990661) (lf 1035940071326973976) (lf 891809487940616234) (lf 12147990661)) (node (lf 69823216672815) (lf 126450683035702) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789603) (lf 1117015861346893920) (lf 15369789603) (lf 15369789603)) (node (lf 3342703) (lf 1103512763877933126) (lf 3342703) (lf 3342703))) (node (node (lf 12819112095) (lf 900805695837372444) (lf 999917876880851032) (lf 12819112095)) (node (lf 125907571875973) (lf 123152416636986) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676941) (lf 137998104870924) (lf 15906676941) (lf 15906676941)) (node (lf 1026919680415924276) (lf 7010555456314998652936) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 1597603) (lf 116557561413716) (lf 891789697402585100) (lf 1597603)) (node (lf 32438747504683) (lf 918833285130797108) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 109959619231816) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905708437688) (lf 137999715483684) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187979) (lf 94561624227864) (lf 828753601907441700) (lf 1187979)) (node (lf 8855301943827497320592) (lf 8456192054) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930389) (lf 1080980467258097748) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227943) (lf 134701986414640) (lf 3227943) (lf 3227943))) (node (node (lf 10256632915856606773254) (lf 1026943867054456856) (lf 104460584468522) (lf 10256632915856606773254)) (node (lf 4362469408) (lf 131948912394294) (lf 4362469408) (lf 4362469408)) (node (lf 9003074083391570215076) (lf 1117024657037197418) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 125353654517784) (lf 134704670769240) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 87045020344130017658339344) (lf 1116978477951549468) (lf 891817186803892286) (lf 87045020344130017658339344)) (node (lf 113812943986883) (lf 131949851967546) (lf 113812943986883) (lf 113812943986883)) (node (lf 110620845065368920025317422) (lf 1130534357749841932) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 136347495350279) (lf 8191210127429340741640) (lf 136347495350279) (lf 136347495350279)))) (node (node (node (lf 1351813) (lf 16107044875) (lf 101165136740374) (lf 1351813)) (node (lf 24741830492172) (lf 7822320306140008218676) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989319) (lf 1117002667207360584) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 1103512761596231716) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 112155286749208) (lf 7231979450987862016036) (lf 1140957193)) (node (lf 12416622757) (lf 1008916274136809526) (lf 12416622757) (lf 12416622757)) (node (lf 1826911) (lf 131956697071716) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 138003608961118) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 131949851967512) (lf 855780693203468336) (lf 85231410240267290920763402)) (node (lf 6644392003) (lf 1116998268757737530) (lf 6644392003) (lf 6644392003)) (node (lf 135805189808295) (lf 134699301552136) (lf 135805189808295) (lf 135805189808295)) (node (lf 1035913685531148316) (lf 7453160220494521352200) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 2617548835) (lf 918828887084318764) (lf 891820483728162884) (lf 2617548835)) (node (lf 44535120453641) (lf 954868682575216704) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129386946608) (lf 1130512368188047382) (lf 62129386946608) (lf 62129386946608)) (node (lf 125353654517818) (lf 8191264170624869285896) (lf 125353654517818) (lf 125353654517818)))) (node (node (node (lf 13490004101) (lf 1035951068926492768) (lf 855768595756826650) (lf 13490004101)) (node (lf 4228243499) (lf 954862085505450036) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 8855473095452583051340) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 1103503965637296166) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 1035933474257109016) (lf 101166210482214) (lf 1204243)) (node (lf 34638576115739) (lf 1008922871206674486) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332622901328) (lf 123153758814298) (lf 53332622901328) (lf 53332622901328)) (node (lf 3211601) (lf 1130512371275055172) (lf 3211601) (lf 3211601))) (node (node (lf 10537361549) (lf 1026906483658768412) (lf 972885284000301124) (lf 10537361549)) (node (lf 55531042086981) (lf 14227767354) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 1130522262853320712) (lf 66528037642313) (lf 66528037642313)) (node (lf 1080958476085461003) (lf 738665108498317320) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 12148121765) (lf 8412634126500250615852) (lf 1071965570348154950) (lf 12148121765)) (node (lf 119310502125705) (lf 9150593972437638709312) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007267) (lf 1130511268944838682) (lf 2007267) (lf 2007267)) (node (lf 105562445135936) (lf 7010501415318493364236) (lf 105562445135936) (lf 105562445135936))))) (node (node (node (node (lf 1138821) (lf 1008918476045942860) (lf 909828289194442764) (lf 1138821)) (node (lf 11879637129) (lf 1035922479409578028) (lf 11879637129) (lf 11879637129)) (node (lf 112163810721930) (lf 954873079279550536) (lf 112163810721930) (lf 112163810721930)) (node (lf 8523800631) (lf 1130511269347491872) (lf 8523800631) (lf 8523800631))) (node (node (lf 112710479126669) (lf 1117024658312331376) (lf 972878685319921696) (lf 112710479126669)) (node (lf 11216124835161333678096) (lf 105557411708982) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287332425) (lf 8486529211176512684116) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 134702523875376) (lf 3277083) (lf 3277083))) (node (node (lf 98966516678788) (lf 1026937269984591896) (lf 1071953475719790634) (lf 98966516678788)) (node (lf 96114251522628260181950494) (lf 1035951066443415606) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 1035953267077333092) (lf 1876069) (lf 1876069)) (node (lf 136348770959367) (lf 1130525565817438282) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 14966579355) (lf 136349911810076) (lf 1071978769453793374) (lf 14966579355)) (node (lf 8412670172896167502018) (lf 125351439925306) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 1103486371706159116) (lf 1957999) (lf 1957999)) (node (lf 1116991672963498036) (lf 882806691161735176) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 2483101701) (lf 737291) (lf 7010456384819777716246) (lf 2483101701)) (node (lf 58827831861283) (lf 98964502659124) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713499443340) (lf 8855464086054305038408) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056429) (lf 138001058660388) (lf 2056429) (lf 2056429))) (node (node (lf 1695889) (lf 11543085080) (lf 855774093314965540) (lf 1695889)) (node (lf 3557187603) (lf 12885426230) (lf 3557187603) (lf 3557187603)) (node (lf 123159866671304) (lf 868442) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162411) (lf 134702926594110) (lf 3162411) (lf 3162411))) (node (node (lf 10604437638) (lf 1117015860944044056) (lf 1071965570347876394) (lf 10604437638)) (node (lf 106115288670369) (lf 131949851967542) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 1103458883646619656) (lf 61029942616103) (lf 61029942616103)) (node (lf 9329164312) (lf 134706147213416) (lf 9329164312) (lf 9329164312))) (node (node (lf 106113677910173) (lf 98967589650476) (lf 8191264200311683235902) (lf 106113677910173)) (node (lf 927851487757353094) (lf 8265042170506912530496) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 132507192058031) (lf 1130491477466808342) (lf 132507192058031) (lf 132507192058031)) (node (lf 8456159243) (lf 7453367386077380771848) (lf 8456159243) (lf 8456159243)))) (node (node (node (lf 188423) (lf 16644137080) (lf 1071957876451164182) (lf 188423)) (node (lf 130303739076749) (lf 8486403092794760036404) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 131955086458956) (lf 14966972619) (lf 14966972619)) (node (lf 3252619) (lf 134702523793446) (lf 3252619) (lf 3252619))) (node (node (lf 2214731785) (lf 126450682740760) (lf 855774096133701668) (lf 2214731785)) (node (lf 30239992635415) (lf 1080973869248479286) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913288357382577569822) (lf 131956831289446) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3342661) (lf 138004682702958) (lf 3342661) (lf 3342661))) (node (node (lf 87421711769747) (lf 9150359765465805717532) (lf 972874283515314224) (lf 87421711769747)) (node (lf 15235326147) (lf 13422362682) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 134702523547656) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 810742500255236140) (lf 828747002958528520) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 3422904355) (lf 7527136367765052981292) (lf 909834883848290372) (lf 3422904355)) (node (lf 48933703852101) (lf 12885770304) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507124990128) (lf 1103500666028621846) (lf 132507124990128) (lf 132507124990128)) (node (lf 7114014731) (lf 74773770665992) (lf 7114014731) (lf 7114014731)))) (node (node (node (lf 106507) (lf 125351439925259) (lf 972878684917268506) (lf 106507)) (node (lf 7449600047) (lf 126455917625396) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461164236816) (lf 9150666036628746534988) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3293453) (lf 1103512761730449446) (lf 3293453) (lf 3293453))) (node (node (lf 1237139) (lf 918844280247222296) (lf 1071957877524906022) (lf 1237139)) (node (lf 34088820293658) (lf 1117009263874179126) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101313240) (lf 1080990361923141722) (lf 15101313240) (lf 15101313240)) (node (lf 3178841) (lf 1103500669115629636) (lf 3178841) (lf 3178841))) (node (node (lf 2214846491) (lf 864776894657544220) (lf 108863999836230) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 116556688949306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860028488) (lf 137997836943368) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 94566456066059) (lf 8191093033839028895752) (lf 94566456066059) (lf 94566456066059))) (node (node (lf 15369281669) (lf 8412670155297269645356) (lf 1071967769371410506) (lf 15369281669)) (node (lf 110514207752328) (lf 1035933474525855808) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023603) (lf 1130522264061280282) (lf 2023603) (lf 2023603)) (node (lf 105562445267008) (lf 747674506776330252) (lf 105562445267008) (lf 105562445267008)))))))
set_option maxRecDepth 524288 in
private def p37381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4496fc7190d0d0a76345829d25bb199436752db80120eba005c27305324a0c363800b00be018c32b8dc71bae1afc925824325b316146ec52d78102020c6f752d581d203846b9400d850e003419552d39be2061c6e552d19bde061c6e352cda59a38fa967c08702f249da966c24b1d0d4b2e38d868e801b11b40be81a5034206740cb8a11010609e40068e3b1b8637ac7058e5101ca116c95581411c7e08846a852c9810e05a493b400d88da284413c8083032e06840d2817d001a38546e58eb508b64b1c9648d5ca557017c95552c984423a82963c05f007e037c0a092c580de49f605a927d0cd500362368287001a28440ec82790106065c0d081a502fa01a430085f904964b141918215065a0a642ac86c72496195c35f82430b0a376402f9296a58b03940748e269423065c0ce81a1034a05f47428def1b8e3a5c70882730102017c22d80e5016a1a0c32b86c704e60c8c196829f0d3f173c74d42398e261a7a006c033254600dc011863f050e021c131846d04220c8c937832b065a029c05180cf02fa06940d08197084605a421083490442177400682391b96370c6dd8dd91bc2092c2c284cd142108e602f92970b0a08e45158a270b52287a11cc58508aa08e41258deb1ca2395426685cf1a0908e670a8df11aba3ad40a080df047100360068dc69c87390c6a883d11c8d4a5e13c80831d5a39247118f1f0496039422d9282801b38447428def1d2e3a3c0728273010203e422d84cd00191a6629d83b488db11b475e9297064511b623686990c7e0a3c13152c184de0184946928288db11b40be92c10d323a74041825b1d7a09b40d28f3d24ea06846f3805f032e38bc07280b50d06195c363824925270a64946c32d064511b62369285850e0caa236c46d02d249bc76f92851c5e0cec0e65285a5821a6412d8ebd1d3a3a04030826d01060924946928506454a4694986b282eb05d4956446da52211b49628d8288db4b0434c8e9d06560a1c74080c904b63af4136808306460cb423652c5844e3b7a961c71b0d654b066db8699257a4acc71780d900fe18fc74e8267258206940d0819d1e7a379c70392c502824b0a962c05f24ea4a3495380b504ea085c74052c18d324af414192c0a58708946c152c1a52e0c9a95fc71d0d354af631f8264a577117c27552b98e361b8295bc44b00c6062c05a86870cbe1b941d652b582b202d4377c69b0cc31c74342400d82b21a6c34f865b0cc21a1437780b5001a1042959c197140f0a0c19e83268d33281c76f423981f2017c04192a7016a08dc11c8bb302ae2e3c34c84d90cae1a940dc52a781f2017c95352ad8112058a93cd27902d6021c6db52a186560a0c1a44a079d3a281c03280c70192360c19392af067238bc9568ebc940f4a849578a071d7a4ac619c8322a55f065c19d8326940f3a74503824b1cb24a8471782271b064ab602e80e5251a09b4041832b034a06840ce8f3d1bce381c93a8141255703e4954c0b5254f1a1c952c65f0d2204ca951c19d24cd4a865038e9d010602f406180cd04d60a1c1418e811d7a092c1268e591b6e014c051816906460cb419d8e2f08da089c6c1446d88da05046f3929f81fe04e2236c0e5251a01840db86a50d521aac32b865f0cc21a0c33786cd016a01d414f846d1e654a76098806f0d1e4a4e38d866a940f281c74e9293141d4a5e19c8edea527020c191832d252e4a4c195826b050e0a0c7408ebd00c249ea94dc6650d754a662868588a52f06940cb8f3d09b2140c50452958d7602d4332868aa5274a34948ce2f1dbe4a3e19d8322a51b05f40bf81811c0e379c945c089250d4a260ed8206a50f041c0b35285865a49ee93d8f32a5070a64940c0b524ff1b1c93ec71b0d0549ee07482990d8e195c34180b50892112c939527982d205ac6db927780a2028a93ac45708a649ce78c924b1e4949c606380c9065549be05d926d817a0caa935c61d0c9d49a60fe8c6ea4cf02240b3526588c613aa192c6170c590c8e19280cd0645498e308838f0935498630682f10c6d18d630684b90c69497e0a8816ca4bb185c328525b8c1a18da0f2c1e50071496630f8650a4af06d4199525583620cca929c60d0c690ad60e48506854f0ad415380d28a3b00cc01a851c813f027c0e3817aa4a318042fb8642a49f165c1cc843ca49b008401a83a088330d8420c524b811611741b0842098df184c17582d898d731ac63785650ae231e2637cc7f0ace31da635cc7118de15ac6354fcda4963f6c1ea8fcca49748fc7ef83d91f95492614d92478d66491638d86c6a48702ec05f84e2a48302fc06781cea47f0fac1e98fd0a47b01ac1df523b80ca03c403d523980120014000844b07a60eb409992378dce48d6389869283cf0314065803883cb07940f3860aa46701ac22e83bea4630b5c08f522f8bb6178c142922d88ce034a915c19909c518ee311863a88f7112423d522981e201941fc807a83ab03fc09041d183aa02ec0e8463d897618f2913c60d0c79489607a82b6a44711dc910c6e1243f1c6c37a521d850a171a20cc08b08ba106290dcd6f099a35ea272c61303fa14e2270c4e5019e1382101c20303ea00e290cc61b095e18ba90bc59b0c85485630d862ea427121c2448038a42318bc2f482cc8b4f16942d380b4a41f0b0418382fca20b474c8da8549220931a6238847518d1) (ReplayFast.packedGroup 6 0x4af615e82cc911b492c9a292d504e622342e7932504763a6a446c0611a66223499885b31ab23a346e38e9b25a20f747089323032e4abc19d8d97017a4bfa058d2930cb61c44006846d0c7e18042fc85dd0ab602c472a85cf0a7e098c71b9331143d02c630085f50c7e14cc11792bd263e098c05885cf0b423a6c1258a1e8163022c058824b04a23a346cb8e9b0a9203ac0248d1b014e149421b8e8aa63f18fc9a3931f04c6287a95ec06524963c8c98f85cf0a7e02c468d92bd0a4a03ac0248ef907ea01ea98fc24b1d1d4a4e19192930cb6003423686010bf23a3c9258563263e396a9a9c0cf06554c7e9258e8d2583152466e52938cb64a4c765800d25264b9497a80d1018611b43888421006a4a8c73085f90c02492c2b1863f0bbe09cc76385491a5a4c7c99c52938106196c9698711001a11b431f86010bf20cec2ee855b25264d4c99f935703023c8c07292c12496116478a530ba4963c32949ce6f1cfa492c2e78e6d0a7a34b2947c0e501c2353232dc711001a11b4947930b0cb6161494980e506460cec9ab529388da196c2c2935526164a3c22a80850e2209cc00692c102fa06040c39293049a4d5c19d863f0c0217e42ee855b26b20a54696853f1b6a05d4702535997fe30042d48c0aa527076c12186bf0cae1b1c94953578c7e18042fc85dd0ab64cfc71652c180c209cc96080b504961a0c34386570cbe1b1c35b930325120b7c191832d05d60a7c2d492ef859a2a6232dd35526164a3c030846d08aa0214388827326ae196c7088181016a1a1c32f86b725a235641138e9b1c6e14fc0eb8208a5a301840c080b50d0e197c35b86830cae19ac0a0806f000e3a6c29f82088cb711b438892d308aa4a3c985935526ae4bbc0308273032e4abc19d80bd01a207340b48173010a4b446f780b50d0a196c34d8159099a13ac74b535781d23a4a9aad28f08da4b4c388800d1b8e16149a952e78d824b9c14d53538c7e18042fc85dd0ab6379499fc5cf0a7e34b2985d2d31b9e4b9497a80d1032e0c8c99f8187031e37cc9858ed6a67f4b4c9728323065a065c23684550e223a1c94b8d9d02ea4cfc6f95351899a32fa9a7c16902b14cfe2368e870b0a4a3c22a80850e2209cc31f85df1d9e03a42e8933ea69b092c6c7534b809648ea59bcb3b166e16a4597528f801a4a3c7305349830e063c6f68e7926174c2c956528f801a4d249478e0ea69311b4006871125a6396c2c28dc500be115404282730c7e03940c085dd1cfa173c940824b1c66089c6aa8141129d4d1e73785491e1119e638e8678a5034a0414d53458a9214fc78a533f83b60184682933f0cae1b1c946829ea68737b46fd8549249637e29a0c0e91ce54cfe34186bf016a054c123533d9e1a4994795533b80a6028a99cc08300c2076c98182430d6a4cde38e86c0a5bf4b7c35b533583920d22999c06126054c7e13985d1264a0a5c11d8cfd01064c347398f0d1bfa4c0c22c931f0d6d4cc697e8d2ca65f168c68152499cde35bc98180e12491287e50f8a250b4602c2996c6830e3619da995c055014d4ca606d825105354c9e043804901454c965d685a3174d4c8e01e931d00e6082433580190cae1b841d7532188aa1164784531f8cbe054c98d46698dd602d4334868ca63b1acc35d86570cca19ac37492daa6371a1c05a5319a5aa09cc96b8def1d1a3a4c6ac84590ba233fc5d48153262f02d434186870cae197c33586e525b74b6c0395315816a0ebc34393138e321b92988c1a106554c3e35d87050dd14c3603080631cd94c1e0418273260e113c2e88d2d19fe2ea411d829b0d8e195c34186b3016a4c0c0a98deca60f39cc786930308b21aec33286e9075e0d4495d8f1ca60b38a49478ed6a607076c10452d383424a1e033813e8e234a1c3888d5d01be4b4c70a52ff82f20732388c00d08da3a8472e8e8503b64be413e80610c7e18042fc82270bba156c75c82630a7e082435b865f0e223ac42e68a210b6e4bf611d8ba8a5f70d441da528788da4be40068e5d04fa0184943817d033a37c404092fca50f4bec0068e5d08da4c14742832b01a24c0c94392fea607076c13e806126064a2c6f892f904fa018435b865f0d0e4c1c05a53098a920eba982c0831d094bfe97c827d00c24bf605a86870cbe1adc74281db26054b4e97e8322a50f021c94392d302ea385297dc46d25f2003472e827d00c2366c03f8e8506464bfc98292fb016a0cac06180d1250e38549848dcb25a6063c9568eb526170724273528782fe06046f892871b954c269458df1260f062c2758eb4a60b076c13e80610d0e197c35b930384124c0629f8eb8a5ff0c8c6cd80d91c2a4bf619d8ea0a5f701fc0be8197016a036470a52f988aa116497bcead24963aa2517c58506a2133420b400d850e00340be832a942317442e78f2e816328845178a26801b11b4508800d050e02c497ac197065528be2d88a2e81634b9413c8083050e0864110832306560cb40d281a101624bd494b8d8b1b0e363c9638d40a5eb385471d8d5d258e372a94bc083049a036c00540b18162115422d8459252e4bce9258f1094230a1c2368a1106554bc62278e92a5df03dc07c92a31bdd4bb6037800502610a7614e80b4a5d7025414c92e98cf24b9e38e86c8801b003410c9285032e4b961a48322a5c71c643484c01981e301c2d88c00a5c3)) (q (ReplayFast.packedGroup 6 0x374402f8e551c3a06045cb80cd019e067c7758e8901ca020c1368b9f1de617142e485cb0a764a0499c84571cca15547714b9f88b62e7a5cbcb9726e94bbe2108ee4973f09b404180e5173d491631f9354973f2e7c9404e55972e4dda5ffcef3173f174477348ed8c7e1f744768a27068a064c0ba8264945727346fa8a2b0fbb0cb43ee9389176528ae0b189cd1bea23b411b8df104e218fc51383411bde4b5c5cf82631bda089c0ed8d490486038435fc6bf248a0a624f3c5d1175d276e4ed8a2b0616279a5cfcdf50c7e23b413182191be523b647689da972f18fc04382650ee92dc69c38bb2948f01849448dee944f1f745a949cd846e4cc49ab8df0846f058c11b933102c608dc150c323067237ca11bc23705421f7415488ed94560c444e647dd8fba0c1c1888c0a8fbb2cec1858ac885431f741478eef066218042fa82230c7e14cc476821d0bf2279c5fd82ab0542301c2b286c917fd23b615482f10562289c50c857114511f7611b87dd055228ac47689cc8fbb08dc3ee8ac9181623b61888ec08fbb08dc760830b060e2cea11bcbb313b60aac15482a116a608dc9c28baf176617d430085f90c7e0874111853315622e7c1868eef0aca2e9c364c55b0abe11942e24237864e06743ee416382c64cc40b186c9046e1f766f992b31bd24da4114931125de23b20b1c6c9046e2ecc2fa86030c0218fc0b18df51be6088c6f58533173e07ac5238c6f270d058e5d98e551562058c9c18b5282c71f743f08b8f176618fc1a182a305620abc0c98baf02c605d406981c9172e136476b845f08823b3c2398b709cab0a3c5d985f50c0218fc111853315622e7c9578b5305e20bac1588bb1148e39545d752af861a0cc2364c23717664abc36493791d464dfc9c3d38916a54dfe742928b1b963a8c9c383451562064c9bf82e1043239729bcd3870fc24de45a982f1068a2ac45d888ed0326058c0e49219172d4de65d9937927130c3455853799d1209349bc538797660d045a9938595624e0e1868ec08d9337cc6f886c91bd64dee1258dee8fbf07241a246c9846e4abc6fa8df126f608641138d4901c237b40688df51be209c43ef87db176637bc14681db048e1b0c36087190e3a1adc364928926060c3429d937d853e172c2e0537b84e208dc3ef87db176637bc125937b1bd6352410c80e11bda38140ed82470d861b0438c871d0d6e1b249449303061a14ec29f829f1c0e172c2e152afa6d24cc46f78df3255e4c449bd88ed1bd24bbe6dd81411a9136767608219043a39041258ea29617114c22b844d15334c2c7724a3d9dca115477942ff833a0caa11bc2ff060a08dc18182c1057a37bc59d830b153228f45644a9981124df45644237846e2c2c54c8b3b061636746f9937b0432088c6a48ded1c0a37c402e80e125121acc38d86c7053e174c6fe4d9d9bd637cc2fa86010c7e14cc5648b2703d628f254ccb0b060a0924188830718162a646f982231be20d1412692cf1b112a662fa86030c0218fc6f58c6f153207ac2998d2496170bd418285f50c06180431f8b0b06220c1c60592ef18de2a646ce82f11a764e040c98345056234e42998d251cab07ac2b88e54a70302249ba537f867e05d49378d9b049e38ea6cec343032605d46ce824f1c7d4bbe04492ef26fb4ddc1a152ef83d20bac977536b832605d217fc2ff06020b0c16082bd046e4daa9b9d2cf06914dae9b59373266235246f9937b8452089c6f8824b1bd54dce6fa8d6526e64de69b78da0a6e7093c1268e41044a3a8a9b5d36b1bea02249b98e1d26ef064c9bac10102cd4dce9458dd101be05049b9528b83364a2a9b9d37100ba01bc335871b0d664a24732936f1b42093c1268e41042e3a8a9b7c08926dd4dc6044803d1b424dbe080817702c94dae02e808326d24cc49b5832702fa06840d281971b7638046f480df028204c434987130d1202d49b6c45708a611349858dfaa6d737cc51ec2eb14794da61459367850602c29b2c28b06554d8e160831105fd4b3e07692cea6c337bc2c28dfaa437486c6a4535f8c7e119c9aa535d8c0217e49adc55f0b914d66136826f1cb54d5e147863f01620a2c19580cf26ab178c2e2534d88ae114c32d534981d64c9a998c101254549de05d80c124ed4c8e2e185c90b96111c14e531f851e02c2937d26f269a365a97fc14100dd4b96747924b1d194b86196829ea5a3076c2a4820ea5271c6435b526f84a2093471b52498e3219ba446cd6f249635aa388c5851cdd199622a84590cb739bc9258e6c8caf017c05a92e1026d02c619180b1001a196c737846d0e224b4c32b8e5b0106492c73684590bf218042b193411b8a4a4c31f832d0676383c0c0800b0bba39f411d85cf0a7a2ea232bd24b1cda11646e2805f268209cc9728323032e4bd419680d12692396c04180b50d0639cc32b85d10cbf1b1c14f40b1a5a611b4388827300c202c493892e524de4bd406180d1111a492c2108025006a0d2c1ad92a30cbe375c6ea8dc708b2152498186bb0cca1ba41d783c907a201ec6a2465fa5ae492c03082731d0e3b1c6f981db08b215240c382090d6e197c3438ecf143f03a405a488d8162196c76540b180c24a4c32d92d308da1c44139800d0c7e18042fc80b1044e17742ad888d1e46173c29f8e8f26624922446c22703d2492c9a2888d143e07dc5088ba9152a) (q (ReplayFast.packedGroup 6 0x50406f813102fa0174184820b1bda02049c5868f0d261c6c389866b0d124f0c05a93c51c664f1e01f806ea78b037c02e806f007a364c99893591cb94f0e06780cd0c0217e4332934d1d0239e42e481a51cca4ed43ee840d1cde492c2af53c18282037c137929c9cd3172475e43098612082e02e814102fa39a49c5868f0e3619ac34987130d72050406f817d019e033402e929d00de09d413e8007041614ec2e48e9c9cd3050406f813102fa4a7413a8dee861306a4098817b02d2050406f817d019e030402e8ded010203e49c5868f0d261a4438d87130e3219ac344869d02ae05641848e6f2496107421b8e6d1ce639a41eb804100e10c26040817d099a39e40d28e650fba0c2420680b4a5ff09dc1368ea28763037c0b2c0e31c4d04c60b281310326067c0ce817d019e033406380c100ba4bfc73c8eeb1c52037c0a08e971dae020c13b82191ca200fc963806f0cd61c6c37093bb1e3e492c2108f11006e0d2c1ad82151e0614ec1e883b0a777033c066845108aa3c4479e93b98aaa17229b5c5851e3d4bfe09892ff1cb604c49dc934d02ca064c7078141033a39949b5817d00ba020c13b92c4a77300f49b78d92a5ff033c06692ff08b6113422b9275270b17242aa8f0ca5ff05940c9819d00ba4e14370871b0cd64ee401f93bb25fe38729ddd3b9007e4e14370871b0cd605940c9805d2776384497fc0df25fd4efe13f8e9ca7774e1437287190d0e064c0be805d00da020c13b93c1016a037c947821d1c294ee69c286e50e321a1c0c9819d02fa01749dd821927723904705808304ee4efa9ddd3850dca1c643438193033a05f474393bb01064f0472053bb9d0e052c0b180cf019a031c31f81e3042a085c9dd8ecb0b0a4d549d953c180ba09dc70c93bf81be02d29dec32f053d4eee06780cd0c0217e492592450ab14ede31f85e2a70b033c06680c7018201749c293b71c86078c10c82151d9614ec92584211db63b1c1a583dd075d390e06780c100ba01b4724924b0842391c1a5835b1c860eb29dcce87043238da9dbc05d033a4e1434c80cf01824ee474792e508424edc74d4699819e033406380c11dca492c2108ee3006e0d2c34c8214a773020c9c28165032605f406780c100ba09dc9638e23249610847168e21276f0d2c1ee83aca70b05940a58163032606740be8085270a16147448e1104fe3a1c10c93a9a58e38da9c2c05d270a4ea429d92fb2766155472382191d8d4ece72c82191dbd4ea606780cd018e08542e481e31cb14e160428165032606740be80cf019a4ea42e4808500ba14ec97d85551dc638849c28e8ca7533bcc7178e9d270b09dc96341658262052c0b18193033e0674945817d00ba37146df8dd11bc2037c9d88dc7010609dc05a86830d0e1c6c38c866b0dca4e146ec858502ca379a9c2c0cf019a031c060805d249610846eb803706960d6c10a8dd50a764b6e1e883ae82cb033c066805d0b92155429d8dd71bca0f7496d413589e611f2098c193033e0674945817d00ba05940988dbf1ba2378406f827b27624ecc05a86870e321adc9448dc68263064c0368131026a037c9478e14826b05940c9819f02fa017409a827b253a0504714936f1b1601fc97686bb0e0a4e12976d2891c214a7602e92ed0e0a1aec1038015000e4a72098c1650326067c0be805d026a09ec9d481311c52050497687050d764a2474b52ed80ba19cc34a92eca753064c06f80d726e34dbc6c54131826a09ec0b2817d019e033402e81310e261a2435c8207041a004429d80b50b92169e22d9274826304d413d81650296058c0c9817d019e033402e813127524dc43df93b70556171459f8e2f0b42169c96fd2df04194ede55b89d1047638429b8c1650326067c26c8503160904c63558693026a05940c980cf019a2c6c9da864b158204c415885c51c5d04d60b2819d032605f402e93711c3a037c0a0806f0cd61c6c3478134a76b2c6c1858aa8a75b388c9258e20a7531a4c0be805d028204d218ec0b5063a1a2438986d4826305f4060805d028204c40db80f7275905969d4928b033e37849d8819d1ba209ec0c98dbf01be05f406780c100ba4ecc05a86830e3619dc9b78d87007a04040b28169012e108c20e8dd9084e37729d9c0831b8d4ec622984571bb2492c6eb53a98326067402e82e126e2387406f814100de19ac38d868327524ebe13a8e88a75b05a40b253ab88a602d29d4c19d0326387406f819f1dd605f402e936f1b4201fc58580b4a74f3a8c1708dca85ff0a0c17f4661803602d433086588d8b1c1436253a581fe4e829d1c2850b914e7e9cf8e06a743019c0d1813aa73f0be474e539d88423ab236ec7190db91bae36b86eaa65b4cb405a539b8e3a4e6634280b48ddf0be405a86ef02ad487e05a921f08ed4e5e05a847d243f487c3415395850a176a9b5c0df01ae383c9b58d92a7273a1417c8ea2a7232cc41888d328d9318042fc86c8a71f0be40ab538da49219ea9c5c0f902614e2617c8240a70f020c12053858d1602d49c1c44d08a6115c9858e22a6ff017406f8181036e04c497186a8a6f31bf436b8680a6ef1b14382867ea663021c077825b26754c461e88df68cc71c143314e559bc2192c6f34b9f8e261a225cbc483145712a424849cd8d1602d2476cdf52516374211bc2bd059d058e0b18237139a28ac94588ed1d46) (ReplayFast.packedGroup 6 0x1b046e382f90b0a091a18ec1db1b8d0c660d181bd033236fc06f81311b7602046e281a51ba209ec0be805d0d761c1434580b50d6e1c6436986c3019e033430085f91b8e076c17c831b048e16cc6f385c90abe377492584491bb10c2617c8dc6837b06f41848ac117d60c741708a47060a04ac0988319034e4a5c719431982fa0b8413d8a4700ba066497686b70e321b4c18c82f91c21491e22a8459275938ce1828131034e3b5c75a833f276a2a7a18ec1bd06122b045f582e1148e017414780e1063a38cc1708a47060a06641a285ab253a2b22719c08104f63a5c17c8aa9156e4d74558431d80ba09ec17080e11c66291c040813102fa2a9c9cf864b08b60c72719c0cf019a17242e2853b0b96491c1064a4784f604c47198a470d761c143458673026205f402e8dfd1c0a038c22683ef016a000c0395297954e0be47428e87067e16ac566815109b225bc0e08ac297d704c49ee8df5037a387418493d3025603349ef93c7158201749e68ec1252e4cec7798beb274e03849f04beb819e03342e285c90c0217e42af924b1dca13345a58beb0556278c11d8e88a67704c46fa93d300ba09f49eb82090d761c1437493db1dca13345f585851d114a5e0988df501024f4c0be80bb018201740df833f274e038413793e11de6116c94182491d124a5c1258da1267639029f0c26f019e03342e485c50a76172c1049247a48e0a7a9eec0cd037a2b0418492f506464f7413a8e10a7bb033c066805d1c320ce470a80e127ba38bc2e485c50a76172c14f86cb0e321adc9818e10a7bb167c0584ac1837a04c40668ac127be4f746fa92f51bd14f7e0cc81a51c394f7606681bd15824f1c196830906464ebc9e980f9010205f406780cd018e017477380e3089a02d434186850d0e1c6c38e87190cd6196434d86ed0d6e082429d85c91de61524771924b1dca13340ac816927ba0d2c00483c1079201ca9eec0bb0182017400d8411007600f421180a51b414f6e06780c124961084771834b08ae0ed29ebc53f1ddd4f369e980f902fa01749d782070d2b1aec3828695026d4f1e77592f51c512b065608308a6bb05f406780cd278e083435d87050d1602d420685b31e3e3cf4925935ca78f033c066853b0b62172479e53b585f23a5a94ec2e104f64a729bdc1db05f24a9e1248240a53b066404092a71c42389c0cc817d00ba038c225929ca54f0664040817d00ba492c711840d1c4e038c94ec0b50d0e1c6435b92ec9c6738040cc8de895830b84553830b16210c260de8131019a37b470792f51cca0c2472d82f9154e0c345c446b9a76a0c1c1868b9286130c2472d45ab95822fbc1888b4a861306f470780cd25ea39940988ded05f22d2406681bd1c1e4bd47328277019e0c2474085c50b96066473c934d037e16ac72e868f867e39822d5c1311bda02040be80bb01820174070829d049209341258d93267638ca184c1bd1c1e066473c80cd25ea39940988ded0c96396c105c2f9171106f61058309037a16ac9588e608b570c2406780cd0c7e4d5405841bd8282037c02e81bd0d521c64337869100de05040be805d000a04ca0ded2a7034a050406f817d00ba06f40db8169253a1a3c349871b0e2619ac36386890d7201bc01d8003000e00f42d58eb509e63ac22d5c17d019e02ec06680c104de0a6414f80b5041209242e585ab014617146db529d82fa037c0a081b702d24a7419181a9254e0d24098805d278e37ac09980f72463015c918529da54e050406f813100ba4a74335866f0e361c6434786cb278e37c4137937b05314f1e0be80f902654a9e0d292b11dae04c46f980810282037c0be805d1d0e4a9c13a80b5089a114c22b930b1d954a7602e93c68613082c0a080df026205f402e8309279a4f0494e8df51d4603e49c5937f0d1e05a40b5871b27a236843358071266200fc720529d82fa0c249e6814101be09ec94e53cd861204c4105814102fa01746f68e6527161a4438c86d31cb609dc332c2f906310c260d4812b0262069c105814101be01741848ded1cca0b749eb8d93279a05a493b8e5b05f24f6c33288e6a7b704c46f68e651cb60be4730863f068a098c16b82cf14814f6692486caa79b04c46f6814101be05f49e653d7826237b40a080df02fa05ac9e6d27d254b0be472d4665810205f406780cd2662396c719827705f2076493b8249055a09042e286c11d021c743329398a4fb03e404086a702ad0c26098814101be05f402e82e11bea03e41848169254a06da184c13105c237d404093d301be04ac0be80bb018201749e88ee727aa00ec01e803f008236847208ee1014602949988249086e4e9c772826f08924a0a105c14101be04ac098817d0176030402e832d04160c8c18482e11bea02049e693d127a63b9c9ea803b007a00fc0208da11c823b840529331086e4e9c772826f089249f403a53d5826237d407c8081035204ac0d3814101be033c06380c100ba01c4335871b0caa006c1a5842109c23b94283834f06a23b8477183f3077d4f4e0ed8e88a7a34f4477353cd82620c8c1708df501f2050406f817d00ba05a49e681b9254b4a9435453d18792033c06383d707c63b8c77093cf86b20efa9e6c1a902620c8c09593c3034d4f2e06f93c980ba01d2353c69b0e3a1a9c9e2c1b9278713b42704309865a082c19181411cca0c1c18688f08417)))) (q (q (ReplayFast.packedGroup 6 0x4c441d64c0f85ca033c060805d0c9616c45ff81991c46492c2108e2106960d6c1d783d11c3d2ffe06780c100ba3c7c92584211e220d2c1ad92da85cb491c22d8bfe85bb0b9416e85f0980f4b5c0be8e111bde4bc40ca8199016a371c74b868701f2192c38c8691026e0c1c5c44bff88b206649794beda4963c7a54cd2d702fa1a7e9ef8e1d1bea3bcc7448eeb032a2c2c6e880b501f21a1438e869b0dda1a642c284cd082e0d54684815d06ae191417d85f08d3305f458580b50d0e1c6437286988b5f3a2409892d7019e030402e803f03b2006c121834b0b0a4bba2d2c06f019e03349db85c5001a2a642d2832f17fd16969db806f019e03342e2800d03520d1454c869f063a04c496b817d00ba49ec09892d702fa017494185a50b5e302a34fc0cf019a17145ff8295144e0a5406780cd0b8a01bc34f8b590b463a7412593b28d3f033c06685c502624e7c11d869e953306a403780cf019a4edc2e2800d068a04c454c8d9d181e2fb45aa8c0704763a746f78e890c9605540a883111d2e068c6e3814126fd36761978d9d1d112a6603780cf019a4edc2e2800d063a06a41a2813102fa017454c92d7053a303c5aa8c070b664e7c7794a99865e3bcc9f0844f08aa116454c53e182624b5c0be805d25014c869908f1908a23c929eeceeb034637429dec68301694d360038072a613274c4f58311138938ce19782f913a50c7697f82711d110c6605a92810d061c6c36393bd1d12092c720406f863a06540378e0f01be04c46f68081261205f402e83191cf24d3405a86830e361bd406780cd1c6617142e58e7d1ce64e0e27983ef08f901be98480cf019a38cc2e4853b063a065418c813100ba01bc7008e290102037c9c193db819e03342e486010bf2157c795924b08923c7a9c1c17d016a1a1c38c86b726063a5a037d309019e033471985c90a760c740ca813102fa01740378de901be4db40ded2d71bde05960ed8a4680df4c2406780cd1c66172429d831d032a05f402e808100de06f40b29383148d06f60ed8e1080df02040de9309019e033471985c90a7605f402e86010bf2037c2af83ab24964f6c00a800703b64b9422984cd016a1a0c34286870d121c6c38e87190e2619ac34d86b70e0601bc0ae8159041a0c440d784dca7b7291c22693d388a63c7293fc0b5065e49fc14f53cd87ae11f29e3c2f9171506f698480cf019a38cc2e4853b063a06540d08319037a05f402e88ed1c3a4f4c775808101be2c2c5235309863a0684984827b275d4c2618e81a11cca09dc72d4e33863a068471992f5a5ea09f413f8e64a5eb3a0413d8ef29c6738cc18e819503420c6497a8e811c5e3bcc79e8e9d0262381c040817d00ba49d405a86850e3a1b0434d80cf0176030417c81db0482092493c815702b6005c2668f252496108478c835b1e0e0f4495b8f32a5eb38cc18e81a1063204c497a8e791dd6380474b82f92612115422c92f3a5e63c7a984ce9703b604c4700808102fa033c060805d016a1a14343871d0e321b0437282470b0a3c7c92584211e220d2c1ad854925b74b6c78152f588b638cc098817d019e030402e92f502c64b5c6f79361016a161492584210d0e4d0c6fc834b06b61c646fb86e525b54bd618e819525ea384422d8e3302fa017404080b50d0e1c6437292f526121a243898703063a0684744864b278e133474753c782fa4ec626e84f31d254eb632584cd09bd4c2606780c100ba101c210834b06b63a2c72d933b25c94bd622d8e3302fa017404080b50d121c4c36a86850e3a1bb418e81a10c0217e497a924b0ac64c229d3c54926054cee2a492daa6130304067831d0342065422d817d00ba020405a86850e3a1bb434487130daa4bd4210834b24961a1c38c86e52676383c7138e2107ae4c2299dc319063a065428180c1019e068422d817d00ba020405a86850e3a1bb434487130daa4bd420e842324961a0c38d86f52676192c17c8bad173613cc985935d8a9239ca99dcee71dc613cc1eb8476a5eb020422d817d252e3b942668585171e342420b929d85f62b063228ac0a52f192c17c8b93063e2ecc26684cb0b0639bc171c2e305b617c25f5cbeb1c394a562c28b8e9c670c740ca83b097d7388c17c8585099a2e3a18ec1bd063a371a523d29504110c760de83191bc24ec46e2831d026236ec040817d019e033402e8275148e379c2e4853b04121aec382868b016a038c6ee4a47837a371413a83191bc24ec40988dbb010205f4066805d148e376426685851a122e3c322864b05f6374497a8dbf01be02d4342871d0dda105c560c35506ae17c2523c1311b7602040be80cf01820174925841d0842375c2118035004a0d2c1ad85491baa01041e883af0dc21b9438d87190db21a1c1bd80b5091a037c06b8dbf1b0e05e409046d39bce18042fc8247174e1b042b1871d24961a146ec845501690c660de81a31b8a0c740988dbb010206946e8827b033236fc06f85f902fa033c066805d0c020c643ee86b90da6379c2e4853b0412157c6ee86bb24961c146ec868b089202d2369c31d026236ec040827b01be05f402e86d30d761c1434580b5081a113c22c930b1bb11b4e13d82090a7e379218cc1bd0346371418e81311b7602040d28dd104f606646df80df02fa033c066805d0632082429d85c91bce15246eb924b1bb2115405a86850e3a) (ReplayFast.packedGroup 6 0x3a747498e111c3e49f474b864b09e6137271bcd8f026201bc96b8b6302fa01740f092db016a1a1438e86c10d36002c17c8157002a090412492c89c3f363c09892d716c605f402e81e125b602d434387190d221a0c38d86f50d4a033c0608e931c220f5c93e8e97099a13cc74784771c17108c20e4d8f9c1605a409892d716c605f402e81e125b602d4342871d0d821a6c00580bb0182387c17c938b02ba4efc00a939d048209240518d8f07ae36ba70fc16902624b5c5b1817d00ba078496d80b50d061c6c37a866b001602ec0608e931c220f5c0b58d97266201440528e37084600fc23b81af00e1382e70f8503034604c496b81e125b62d8c0be805d016a1a1438e86c102a2002c343871927164efc0a781690d22382a16ec58305b9387e2708e1e9c1704c496b817d27c64f546c58e1127c2382a9f1cdc71b0e370c9f0d277254f076495353d580ba050409953bf82d6384470581d9049e090270fc00b02624e2c0b48305034e387c0b5800b00de17d430180ff273a047c10e82d8a767033c05d80c1083a02946d584cd1b614e760f092db16c604c496b817d00b201449bf8da49c3f078496d830516c604c496b817d019e03047178e111c524dfc5f58e1f272f0d6c210538b842e01ba964cd8f07ba3b6e10e8eda9b1f04c403792d716c605f402e81e125b602d4342871d0d361a0c38d866b001602ec10b8073000a00f401f81572592363a9bfc05d1cd14d3e02e803b00e5077e32381dea62f04c4988c16326c2381a978c585082d49f60988def02fa017493e49a39c2204c46f7817d00ba365c0bd816b13463a5c93ec1a31b8e05049c5927d060e06da4d1c64b099a268a977c17d03324eb474b52db84ee4efa734c0b517ff1a0c38d866b00ba01041e8807296c7078422c844b1e650c5e0a0927c83c30eac005813102fa033c060806d0bea180431f81e108ae11442258f2b1d2637f47978f1d033206940d183dd083a10847138ee71bba0d6c17c814107fe14c477e844524fa2d8c0b48525266239320f0c0cf019a17142e585c90a7604c496b817d018201740f083171d363cbc13b83d7016a379434384790e32108c372841d075e0d44791431783c2033c06685c50b96172429d813125ae05f4060805d07ba37947348bff07664b5c0be80cf01821b9437387190e261a1c34980b504ee38446f78e93032a11e46e3842301f2107409b8e8f062e0c3c2668b9297ff017406080cf02fa04c496b80cd0b9214ec0f083dd1bca17142e58bfe9cd3017406080cf02fa04c496b80cd0b9214ec0f083dd1bca17142e592db17ff39a423e84ed17fe1b9438c8687016a09dc2708e9697ff01741d7835109c22ffa734c3dd03c2033c06685c90a7604c496b817d1cd14b6e02e80c1019e05f409892d7019a172429d81e107ba37942e285cb026a39a674982770b49379637c86fd0e321b5c372868d075e02d41a5835104ee1b862108e8e854313cc9cb41e1801604c40f082a11be9078606780cd0b9214ec0be86e11dde3cbc0cb81a107ae38b40f08de48dc3002c06780cd0b8a172c2e4853b02624b5c0be80c100ba0f74734927525b6387477381951ba203e41d986e10dc61c6c38e86f50d3611e423e842309da10747608ee5067e13349a781d0a5b7002c95881971c3149d69ef8eeb032e38a2734c3dd019e03342e285cb0b9214ec02e8e6909ae06949ee8ee724ea0ebc370927b8e361bd49e1847ca4eb002400c93d49cd3002c7348eeb248f4ac476b4e6987ba033c06685c50b96172429d817d00ba491c0d08e6903c303e40f05247819e030477384f308fa1be438c86e5075e0d2c1a892ee9cd306a40058131034e39469588dce981f492437c41e180ba0504607400b80de04c40be80cf019a01740058df103c23a8c0cb81a1034a003470a8dcb1d6a17249dc814101f214ec75c8ea907ba115c607c133246e0eca0f0c00b019e033431f81e125f24d5475e41e180de002c7428277026237c417c92d702fa033c066805d016a1a1438e86c1181e3aa49258ead27723af42c28bb3171e091c32384cf03bf07840ef85f0881f09dc17c8017003205742078246981f04c496b800b1d0a09dc0be805d016a1a1c38c86e5019e030475c83dd181e0ebc1a583512739303e06780cd0a7614f47344a998c962e22005c0cf019a18fc9aa800a8d3f0f742d2c05d262d082e33483b280171694098806f25ae05f402e800d063a1a7c105806f001a0c742d2813125ae05f402e924705ca02d400586871bd238441a2871905f22d645a986e50b0a303a172c45505c9002e0cc85a500de003418e820b248e04c496b817d00ba02d4341871b0d8e002c3258e971dae086454c8e50801704c403792d7001a0c740be805d016a1a2438986d504160c6c341871b0d8e06542d292470c7e002c743821904c60a64967926e801704c496b817d05f2058c11d800aa48f04c403792d702fa01747178e9d03323cf493a80b50d061c6c36393b31533092c14c420b80de003418e85a502624b5c0be80cf0182017454c820b1c0e38bc9cf81950332379c79e80f924ea02d434286870e3a1c6434d86e502ba1334792924b08423c641a5835b180f0eb41e88f0684170174098806f0b4a003418e8a9925ae05f406780c10fba301c2c282e5016a1a1c38c86e5181e082c6fd924b084237e46cec34b06b6)) (q (ReplayFast.packedGroup 6 0x38ba0a7c12b16c602cc0a7815102d2002c09892d7019e031c02e816b1b4a113c22a930b1bb236ac7848141266249dc7248249007e076412086c30e321974337801b00e20d2c1e483be9b4b49cc2248f3296c74b9422a8e9c80eb04ac005813100de4b5c06780cd00ba4ee478a8e211bae3a3478683ef0282268c361871900e90c6e0db81a3034a0c6c5b18d8fa5b639525b1c1b7034a068c18d815102d204ac005813125ae05f405d80c100ba02d434286870e3a1c6434d86c10dda1a4434989a324962d8c71793df1c46103c2c28413048a108c04982490152362a5b1c14f02a205a40d1800b02624b5c0be816b27aa361c99893e2934705a4710816b1b524cc493b92a71c8d1a4e09892d702fa017405a86870e321a44341871b0d4a04ac0058e8925ca38446e38e9d13464cc49d4431b82d204ac005813100de4b5c0be80cf019a4ee47108dd71d1a3b8c0b582771b524cc49638e46836f04ac098806f25ae05f402e814d145e0c6c0d385af08da09e405a86830e361a943498b631bc206dc7144b6380de04ac0a681310636069c2d7846d04f228bc96b817d099a363c9258e2316c637626c7c12b02624b5c0be8e211bae2d8e0a092aa8d2704c403792d7025628bc0be805d029a0c6c0d385af08da09e405a86850e3a1b040b4815116c61a4c7884b6382a205a4098806f25ae002c0958a2f02fa01740a6831b034e16bc2368279016a1a1c38c86910dca1a1438e86c1099a2d8c9258e2302d636ac9988e4324ed2d8e0a7817d1c424f546eb45af801601bc09881a7256204ac06780cd27723b1a03ac66f00e90c6e037812b145e053409892d702fa01740d0815505f209dc05a85af0d061a1438d871d0dea1a6c36081e102ae001400a8241048e092418d8f111e7a492c9b5431b826201bc96b817d00ba02d434587050e2a1a2438986d50d061c6c335812b001602ec06685f50c0218fc26692730c960c6c19682b7042e3b6c2e580730a6616ec2b48ba4945f033c0668a2f0b4e3c449dd8bec945f4ee4788844d1e1916be0b4812b029a06840aa827705f204c496b817d00ba02d434186850d121c6c38e87130dea1b0436a81e10b5e3c4479e86939c52492c0b58f1f1b62161493b8249048916be0aa827705f21334939864b063616bc710924b17d516be0d688f083c304ac03780cf019a17149dc85cb1e22388478a93831e1905567718eeb24961334772414da5ca133474b412b82624b5c0be805d03c22d8c0958e071bde387c13c80b48257363c0f08155029a16bc5c7812b034a3a247798e370b6b1614772412b82aa05342d78b8f172604ac0f083ab026218042fc81a708da16c42ac8b8c8b5f05540a6812b1b1e05f42d785b5034a4f7c18b8dd08b6b05540958b6303c204c496b817d00ba069c23685b5016a09e434980f91b8d16d62d78155145d16be0aa812b16c607840a785af034a1a4c6d241559b1e07840d4819724ea3a247798e371dca16149a8414d829a04ac6c78b6303c204c496b817d00ba05546ea80b5251a069c2da846c9bab04ac6c7800b02624b5c0be86850e3a1a6c0ac80f91ca237420aac14d0256363c5b181e102624b5c0be805d02aa375405a8693251b069472ace8904f23bca349c13102fa033c060805d034e11b413c8e111b8e3a5c26693d51d1e1a4c210871306960d6c37383ad07a23a2a6eacd8f02fa1a0c38d86a5145e135c0d293df17ff4f740a093c4945f1a0c38d86a50256002c098817d034e4ac470c8a2f036f050494681b6945f04ac06780c11bc213346ec842117fe0d6c6ea412b9b1e2d8c0f0813125ae05f402e812b03424f747448ef304f202d4342871d0dda38dc5178ee49c6f04c496b8b6302fa01746c781e11de63a2413c80b5019e030434cc42117fe0d6c770414d9b1e0784098806f25ae01740a8814d1c6e06a40cb92751d123bcc13c8cbf0b0a1a6271bc1e10b5e11b46d285b5997e16d46624da58b5e068400592b116c604c496b817d00ba02d434387190d2238649ea8dce8b5f05a46c78b6303c2002c09892d702fa01747448ef31c3a09e40b580b51b421a1499892770e3a390412486590d8216ba6c7cb6303c2002c098806f25ae05f402e92db016a1a1434386890e3a1c64389869b0d821b943818e1f1b1e06540cc8e551b4a4bbc0ab8e37002a03e41208249042e4b3c6e1824f1b0d4bbe09880cf018201749cf82f925de3a4c74783d708420d2c1d64e55a5ae4e5c5c9815d01f239529cbd39f05f23a5c9c5c64b09bd36960b4813125ae2d8c0be805d03c24b6c05a8e1f02a23692721c2491c853ca606780bb018218fc05180a9004a0154210843c9b4b05f4037813125ae002c5b181e125b6017405a8e1f1b1e066471b937f0d0e1c6437286850e3a1b0406780c10c7e085c794939d2766390c12492771b4a4e5c2204e4382624b5c120824503b239642c28e429e530334037800b03c204c496b8b6302fa017496d80b51c3e363c10b80bb0c7e02341338f290386176c15b4f2983c204c496b8b6302fa4b6c01e937f27160f241ed83d71e523bf49dfc499097d4e2e09892d716c605f402e81e125b64b2605a86830e3619ac0394e379d3a2a6474b4e1f83c204c406780c1262e10845ff835b1bed363e09892d716c605f402e81e125b602d434487130e061a1c38c86910d061c6c3528d8f1c6e) (q (ReplayFast.packedGroup 6 0x38c22681db016a291c34286870e3a1c6436086b7048e081c28882e280df02a4064806e8153002c31f85b50152022c2d740a98b6a171409580a9099a002c7728f1d064e4edc95986450a06388c27987d48c8b49c415345b581521334005846103c102a6005863f0152022c23085af883a108401585ae8153268c13b8645099a062c095808100ba2ffc78e80f901c6113405a86830d0a1a1c38d871d0e3219ac37a869b0d821b9435b81570152172429d86a71e124ee473782e103b6083a054cf1d01c6031405f84651e120f5c2da80a90481268e2668e8f00de022c230802b08411b861268e328c8b019c095800b0c7e01bc13b86450116118420e84210b5f034c1ad85af08891916266818b0102017478e80e3089a02d434387190dca1adc32285c90a761a9c78493b9260639ba353c44d0d27017432ec3d70765191604084cd1e3a038c0c5805d089a02d4342871d0d821a6c341871b0dea19ac033800b018a02fc2328f0907ae16d412080a902ae03dc09d45b580ba4d32054c1690c7e09242da80a30152015421e45b59e3a113431f84411b56024c5ba84d908ed01be266806f25c904ae09585b505164ed477545b580164ed41d8c32b1dd507861958ee48257078404083b101161184210834b0b6a09ac1458ee7025605522dac63f0762022c230841d08420d6c222802b0016034c2d7c0ef24890ec60f084cd00164d9477241e1899a0be40f080270056032c37041e185f207840a6431b8b920c5e29d8a4683c30be4037c4cd001618fc747808b08c21074210834b06b61114037814f9d2604c6040812b81c60f5c95b406f84d609c406980ef1d09002e098800b01c637f418d8b8103c20334067806f0016038c0a7938506364c2c095819705f20c5c77941e1819a033c037800b01c6053c9c2831b025606640cb81e08637002c07180cf029e4c2c0958199032e01bc0668155029a0be49c2866f06362a6478f431b8256133400580e303323caa18bc5b5197d07867448e971d3a192c662414f8256065c00580e31d26053c77381a185f22e020a7c00b01c63a4c09581971dce0be4095800b019e06641d580e301ae03040368f2b1b5e3cbc26683dd1e3a2d7c20e843707fd04ae1d8800b80de04c406780cd0256002c6fc924b27724c5a005c12b026201bc96b817d019e033402e814f001606540cb81990d2228bc05a86850d121c74389869b0d821bb438181a12772068492581e100ea1a4c07c815d05f20bec7758ee50b0a4bc45608d0885cb19142f840759bce01d477941e19d124b9474b93ad1d3906866eb8e8d1dc601d607c82f902b9002e0a7812b026201bc96b817d019e033402e81a1034a068c348807500160c6c92581e105ca1a6c38e8685016a1a9c51e82f917262e3c18b85b31c5d0b960ac815b01f20be46e841e1819a033c037812b034a1a4409892d702fa01745b1865d0169002e03a81a1034a053c095816903c2002c172924b147a0be45c98b8f0b663692172cf192642113c985400b82d2078403a80cd019e01bc09581a1034a1a440d1814f001604c496b817d0176017405a86830d0a1c6c38e866b0d361b0437682e50b5e492c34980f902ba0be470e8ee527a20504978800900e11a4e6e88dd9081e4bc22d7cee305f2268a0f0c075019a033c037812b0342069434881a316c61a4a03ac0cd019e01bc09581a1034a1a440d193b91d1a0c6c77182f900e9068603781a103c20334067812b0d2211b413c800b05bb4ac474341a183c201bc005812b145e053c09892d702fa017405a82dd2562068423685af1d0e3864925813125ae05f402e80b50d0a1c7437686830e3619ac0a78dcf0282387c9788eca9c3f033c063805d069600241df83c900e116be0958ec685bb1a2438987030d0a1c7437686c10d364b5c0be82dd02b6056400b85af05f23b8c779924b25e23b922d7c6890e261c0c7448e111d2e3a7432593b085bb05f405d80c102d20b7417285af1dc63874925816b1dca36842c28051082a108c05245af85f2268c5c98b8f2496192c9b542e59c5e3bcc93c82f90492057400a824085bb3a247088e971d3a192c26e81af12690786037812b145e04c496b817d019e033402e81e10b5e1bf40d086d70d2206de34680b4829f04ac005813100de4b5c0be80cf019a01740a78195032e06640aa8691029a28bc05a86850d121c7438986c10daa06dc172924b0cde2ffc17c8dd51e3e132c3258bb305ba0c7a6eac2f903bf16142678bb303be091a5ffcde1099a3762337cf3d099a49ca172c21d1d8d06de098806f25ae0334067812b029e065c348817d00ba066451780b50d061c6c37a80c10b8a4ee42e58f151e223c341f784cd08f2382c784414f825601bc0be80cf019a06dc0d281a3029e1a443378bff0636492c9dc8a3d05f21a9c18b82e48d4f379c22a8dd88637068c0d2812b02624b5c0be8e211bae0c6c0a086a697ff3a349dc8b628d231a4413b82791dc64ee477946919d123a349dc92da8cdf053c0db81a3034a04ac098806f25ae05f406780cd00ba02d4342871d0d361b0418d924b277219743378157002a03e412392d91bcd19be0db814f0cba1a0c38d86a5034a135c0be82f917fe387232ec6870e321a44341871b0d4a0694744927d1c210c6e6eb8e8d1dc603e49c7414f836e068c0a8831b016601d40a782e585ca) (ReplayFast.packedGroup 6 0x2e9a2dcc563076315245d3431f82563c7c18f83b11dd516be73c924700190ec6037812b0162002c14185af064d0c7e037812b1e7a1154040805d031209fc05a86850e3a1b046ea8e96829f16042f8412b80de04ac0a78c0707620c7c06f80e31dce3bcc006431f829e01bc0958c07076238dc13c85a70316020402e80b50d061a1c345871b0e321c1437a86e50e2a0c7c0068ea302aa3b9c265ccbf0ba216942dc431f80de169c040818b029e04ac60383b11c6e09e402e80b50d0e1c6437286830e361bd414084cb0d86492c7818bb3063e1696045805d07ae1a4c2d0865c899702040c582790996054417d85a50d873b9c9588ece8b4b0a0402e80b50d061c6c352924b001639542d285458a8e15142f8465d88f2108c1d6834b083d0ec60c5808105f20ec41408dd107620a0413b85a700ba02d472886870c961c64372865c8763492c36180e31e66192c1d880e324963c34910c53d1e5d0ec630085f907611b0e13b86c28cbb197431f85df1d6228445db465d9766492c2d3805d0c7e177c5db85a10ba219747544e518b4e09dc02e80b50d0e1c6437286830e361bd4925863f1e323af47998cbf0bbe2edc721c5d31e811b0e2d3805d016a1a2c3828715249618fc721864b17661b0c2d085db176d1b0e2dd85cb0d85390e2d3805d016a1a0c38d866b00d2492c78c8f3307ae169429d821503c6396401f80728b4b0f5c2d24c07829e04ac0378e43180e394407080e31dce0a0c7584e5180de04ac0a78e43180e022c068842106b60d2c13585a70316020402e80b50d0e1c64372936700de38dc02e81551cca4cec7704c0781160344210835b069609ac2fc924b0c02158c2d3818b0102017418282f9051a301c05a80e326163ccc325935d1759301e2fc86010ac6301c3258bad176616841528bb6980f1a1c38c86e50b4e01746038f189c8739447218efd81be03840718ee71d623bce9598e269c87053c0378e510256492c7218ef30b4e02040c58e3704f2017405a86870e321adc9d380b11cc93bce0588ee29c8701bc2d380810316053c7288e3704f2017405a86870e321b94341871b0dea17e4095924b0c02158c7798f031c862eb45d985a11dfa0c7e77192b31c42140c18f4efd87ae152409a8e652566383a721c081031609e402e80b502a23bf47214f03a496002c65f8ec79dc60c9c19c8ec69dfb1a0c38d86a500163bf472acee31caa4acc2798e209c87002c7328e43064d3bf634387190dca15243494ef380160cac7734e559dc60c9c959832d03763882728c06f0256053c0c5808105f239547284edb86b639a607784449cab192c5d985f9249618042b18bad0b422edc31f85da9ca339440718f329ca33a0413b85f9249618042b185a700ba02d434186870e361c6437a86e524963c642d38e511e6632fe02e83d7197d39465d68e478a863d0265fc08b09b20eb423b834b0846107a0a7c00b197e053c9428e889c870ce47304e3788da3bca0a7ccbf1d1205940378e9d1cb609f40a6812b01160344210834b029d374607080e31d6132fe0378cbf1ba2053270fd24b0c7e176c3614dd19d26169c040818b00ba4b6c05a86870e321b9474e86931b4b14f474d4cbf81c63a4a5b1c03d01312b062a485a4953314f479146c3976618042fc8bb70b420ec62ac8bac85c73c9430085f9076104ae03784cd0b4e062c040805d1e3a038c171826b016a1a2438986d51d1e04ac9b48ee48257133478e8f250c7e0be4325812b05021b0a095c4cd02563c921d8c563268e2eb2171c4cd1e3a038c0378f250996169c0c58081001601741d88e8f04f202d434286890e3a1c4c36086d505c601a40f08f1d1e4a18fc17c864b0fd2034c2c180f50d87177c75685d1176d160e78e85031c460c7e2798b9a85c7002c0f08e6f03b609e40c5808105f2192c123831f0b060b8a1d8c4cd00de002c23483ab1d1e0ec41958154876313347928f1d0c7e0be432585db176e1734791412b831609e494b406f80de04ac045924b08c210742108f1108460d2c1ad8f0300820f441d88f2a8d3f492436143b181020174071844b076209ac1458eeb03124b221d8c44b01c617142e485cb0a7611e491089a282630384228869e825701bc78f84cf0256020402e8f2b01c61124098826b05120a2c73c8eeb1d2e076c0c480b50d0a1a1c38e87190d821adc12392890b0e0b8a098c06f1e56002c0988e97153206241d84a9980de3c7c0058a2f07611916224805d06a21912517c5c90a761124071808100ba09dc05a86850d0e1c7438c869b0d821b9435b840f13463c449dc93031cf1268e02e864587ae0eba098c06f1e3e3cac09881651dd516be19c8ed682cb002c195413180de119478883d706a202fc062844901c604ac040805d03123a5c13b80b50d061a14343871b0e3a1c6437a86c10dca0ebc29d85c30b9611e4211840b084a109c1228f031b6202a6124932a80df02a4145826b01a2030c266806f02aa3b947738421069604c2037c0a905120a1413580d10186132c266818b0256020402e806f0b5e492c20e842108460d2c1ad81650a7617042e586451d623c3477e80e108ae39a2322c18b01020174071844d026202d477b868307c61c6c2dac6f508f105960c5808102ca3ac47868efd01c2115c1e885a482cb062c040805d01c6113409881651cd916be02e8f1d1cde))))) (q (q (q (ReplayFast.packedGroup 6 0x4cac992864b1a1230dc1dd8d030b42176c6855325888e01bc0409324a6571a1438e86ed0d36062422380bf018a01bc04092731d3a104417c8423084a109c0ad8f071b6e05a402a80a4a64b3c7c9788e96a6331a0c38d866b24e94c5e19f81cca60f01bc96dcf111e32192c5c982f91d193bde0c48447010211842328f091cda09ec05a86850e3a1a6c36086ed1b5210442078e8c9b5309ec05f80c50102108c21284271dee36a402a8e8d26f6029a105c08100ba0eac22583d70416488497a93071dd6062c96d53078756082c91092f507ae112c040805d03124b6e05a86870e321b9496d5305a5e2396a977c50300de3cf47178e9d09e64f1a96dc3ab075a0ecc1a5835104f24d1c792420b87ae112c040805d25b63bac732818b25de38dc97a854904154bbe225808100ba118477292ef0c8a150c77752ef8dca1c6434393af01694b6e22583ab010201740c492db25ea11a405a86870e321b94342871d0d361a0c38d86f50cd6062405f80c507ae112c0378081001601741d683b30696002400b841f00e205740ac842305f205a423b8e9d09da06bc2a481cf1c1d4b6e230818907ae112c040805d1dfa02d413b924584f6396a77ec05d0d0a1a1c38e87190d361b941d68ec7831201bc040801706a20574057c2f91d1d01be0578efd00dd0596145816483c30a2c9aa406f80de002c0f084ea9c3f0d2c1a882791e3934e605a86830d0e1c6c38c866b0dca49141d6454782fe0cac70e42dda5663b9a13cc08b08410786057806f08c6119c0f08ee30162002c06880af00de118c76381e1815e01bc23381e11dce02c400580d1015e0784773832706723b3a0f0c0af00de119c71b845f088e135c040805d0c7e0b7413c81e10bbe387c0068ee51d4616142e88baf1a72054c05a86870e321b9432285470ca1387e03784670c7e07842ef80af1c6e0b7413c83d708be118c22380810296017430085f90ac6387c2c28545016a054c96cd2c9176616a45d74e1f801601747569347260d151634387190dca1a0c38d86f507ae19142a48e5d09c2174470f41e1815e01bc22f81e11dca4ac476541e183c202bc03784671c6e0b74231863f0b0a2ecc2a28ba70b52176c5d745458c0217e42ac41e180de117c06880af001607842238081015e01bc2338e3705ba09e402e8153016a1a1c38c86e505f6133c2a2864485bb01bc23380af05ba4b640068e88a5b301bc233863f05ba177c1eb80af1c6e118c0a586010bf2158c95b52c9a64a2ea2963c27304fa397295bc05d00da3a1472d854926310b7605782dd1d11091622f8e8e815f01bc005824501c602bc5b2527185c23c062c28ab096cb135c99e43fd88c63c32057c06f048a037c06b80e31b5e021c0708eb11d260be406a800b00da18042fc83ab015e139c955922124e23ccc2b1841d1c4e39cc21b84fd0a923c041fe8b64a55701a414080d2815f01bc22f80aea4e30eac91085b99e3a3ccc2c285b8a44318042fc9270815f091407180af00de017472a8f1d06a23a4c0ef871d0dc64aac91083aea557038c953c3dd1e5d077e36081de8b730eac30085f90b7239ca780c3db07a23c02122c06f00164aec122529787c611da734c08b08420d6c015841d0c7e0a0473480d2848b01bc0058245088e13aa946c28927713bce1978b52997f18042fc82850b9249942af4245997e09dc0c4806f0102002c02e80b50d0a1c743608245251a077c779528d848a01bc0059285953213aa93ec00b09ce13b4144935f1e2b0a049c293b90b8a172c23e83ef1e2949e602e831682570624040812a8637017418d4a9988c6119c78c4245997e09dc040818900ba02d4342871d0d8209140ef8f1d07ae02040c4805d016a1a1c38c86e50d061c6c33592751532268a93ac05d248b00240394e1f89da11f20efc2f904ee02040ef424580de18fc70f9245048a3c94233924785124d52922ccbf04ee02040c4805d016a1a1c38c86b7248e39bc98185431e45387e65f82770102062402e80b50d061c6c37a806f001649d414082451e4a119c2e284e70b963c7427693cc848b32fc13b80810312017405a86850e3a1b04341871b0dea19ac17c806f001649141eb8e1f0846102c213934f0fc209142758249017e119c0538db6a4eb0eac03786010bf2491c792846724e30a149ad5247997e09dc040818900ba02d4342871d0d821a0c38d86f505f201bc922800b1c3e102c12384eb03b6119c7405245801613ac72ac4671e65387e1eb93c308ed32fe0378cbf00164aea65fc06f001616bc65f8e1f04fe062403780810016017405a86870e321b947478da51ca93c0e00584ea9b4b3a4c6d286449de749947844e5184fe02040c4805d016a1a1c38c86e500163a3c72d8e511cab49947464e518a9219147494e1f80de16bc74e4cbfa4ca4c8209cc1391bcd1b0e138827b1cb916be005831f88ce13aa095c0f905c2195a037c06f02560c7c9258f11197e1b0c6038eeb0b5e05fc98245af9e7a16bc13c8459010201740ed8549148d301e361808103120be46034dd58c7e17442ef8bb71ba316c45d74c07a496301c79e8f1108b209e402e80b50d061c6c34387190dca1a1438e86c10dea3cac6e889a30a7a3cea6e8c27901160d2c00c841f048e108c70f85a308f132fe0958e96980f492c78883d71e550c7e095831f0d87038c795465d8a7a) (ReplayFast.packedGroup 6 0x3b926d4c6850e3a1bb400584eb180f01bc0408f3d1d2e301c77b8f1e945f0f5c1d580cb05023c0c775806f00da3a5c51782f9254e3c7a34cce5100de020402e8da91b1e02d4342871d0dda21c47448e371dee3b94045869890e33944065828100d201bc0a5800b1b6a03d406987d310e2192c9cf4db58d121c4c38184d700de4bbc3258b9309ba0be42798e109b530f5c72880cb050201a403780810016017431f85c50b9636d46d48e1d01ea034c043808b1b4211047728de5884e20726d4c4d71b520a826dac0cb050239442e4853b0b8a172c034806f0102002c02e8db501ea034c04587d310e22fb418980b49b6b135c1eb83ab00de020402e806d0a0637946da8e11016a0be45f692a78fa62d8420e8421254b0e0c1ff4de589e604d44328de49ca3032c140800b0656394277bc35125e1394677b8e5103123a2c2318ee29ca33bdc7288d8f00de020402e80b50d0a1c7437692a51d123b8c71b924b08c63b94775929d8b0a4c1c5c7929d1a114a967288d8f0102017405a86890e261c0c77b806f0c7e4cac78392a505f22e3c5c985a30bb62e42952ce9708c63a32783c64b17260be49d692e49def032c77b81891e0d3bde7288d8f00de020402e80b51dee1a1438e86ed254a3bac71b845f1dca0d4498352a59ca2363c040805d016a1a1438e869b0d061c6c3358ef707ae01bc6d282f924eb057400280729b4b3a5c22f86870e321b9474e8da51d1d3bde72880cb1dee3c1e10e8ec09def020402e80b50d0a1c7434d83ab09ae11a41eb80c500de3b1c17c8b9326fe2d840ad815d0c963c1c0b480f706b6107c02c838f02413b1e34487130e0601bc9c58e9c9ca301bc040805d08ce11842328e8b1ca23b8c7468f111e123a5617c827701f72e3c5c980b50b0e1924342871d0d3603ec0ae4e8b8312062c7754e518102017474580b51ca23a5413b8ec09d2b39447434da9835213cc2818da89d17394423083d71dfa3b02728c21d019536d670e82771c2136a65c58cf719e608f41898e8897db1a1c38c86e50d0a1c7434d864513463b1c7724ac180160a0c19383392566386254cd2df01690c6e13a92888197032c005831785060caa065c0cb1dce032c037800b062e111c275831b0b4e3cf422c845517da4b6a18dc4472442492c9e98f2a862f0c5c0658f0300de18042fc846308ce117c72a83fd1ce63c742b1854919fa161472843178312020402e80cb062e0c6c97a80b50d121c4c3818f331e560624037938a86370a147398e9304f6076c18d4317819601bc18b8f2b01fb3ccc3258b9305f23a4a07dc0fd01f617c218bc1890196020402e846108ca3c747398f0d06a209ec05a86870e321b940d092a7075d06862a18f2e8197068406584471e05032e0658e650342002c275806f0102118c233845f1dc638dc772854906a2191498382e58dc6082e38e86ec8197068400580cb088e112c2278449197e49ca065c1a10016032c275413981161072065c189034201bc040805d08c6119c22f92f5016a1a1438e86ed019639b47378e8106a24c12065c0810312017405a86850e3a1bb4360845f08c601bc06583d715323c246d484150b0a3a32065c0810312017405a86850e3a1bb436086830e3619ac2fc84670c02118c2b1845f019601bc09c8f091b5249d420841398102062402e80b50d0a1c7434d806f0016082c17c815d171a03dc07c85490271082e040818915823a720d0c06f0102017410582e505f606847758e651dc6062c035924b1dca36d497a8e37016a1a0c342871b0e3a19ac37693070696006493a83c9062d36d614285c90a763bbc74483ef04ea0d5a17dc44d08924bca0d0c2e5041601bc0d092f525b60bec73c8e810c964a945c94c3781ea034a17dd24b0102062402e80b50d0a1c74376806f05f630dc74582f9172636d40c4808100de1a1438e869b05f2057407b806b001601d609d80749d171a2438987030d0a1c74376818900de020499e8e9c986f0f240358081031201741a58019062f0c5c1e042fba4961a1438e86ed0d3606240378081263230dc17c8b9302b605a417d8db5a5e24d3217dc00b25de0bec76f4c378d121c4c38186850e3a1bb40c4806f01023a7474b864b09ba30dc27792e51d2a10441f984251d150bee07a9316834301bc91082850b8a1724035924b0b9614ec17d8db50342396a6dac18900de0204005805d04f602d4342871d0dda0d5c1f78f231d36104421382f91b6a1f4c07780d286af017405a86830e3619ac0398007148d0bee0c4808100ba005c17d8e791cfa0fbc72d835704ee02d21abc06f0102002c34186850e361c7437a869b08fa04d40ac84ed1c1e05a41aac0f5039d0bee00c81890102017413d8a4685cb082c037808100ba111c77b8eeb1dc6062c92584651dca4bd471b80b50d0a1c7434d86ed260e005c1aa835702ba3a2417d858505ca3422983d2f11d113bde223820b00de020402e81891dee4bd405a86850d121c7438986ed0e064c1c925932526564cec99e82f925e22e4c9a6c64b1e3d4cf674b864b09ba11bc20892e4a677082c02e806f1dee111c040818925ea02d498386890e261c0c925933b264a0f2434387190d6e032c1a58019078614ec104532b8d0a1c74360869b031202049398e9d081e4caa99dc189088e39e473793ad1d014c9692586850e3a1bb4037863f2632)) (q (ReplayFast.packedGroup 6 0x4c2c03a87111d0101d600685af010201bc17c815d01ee1f445c9800b00ba4c0c03a85b10b5210545c7469980ba02d434387190d6e1a0c38d86c7251249e4186937c8cb700342d7808100ba032c16e92ff016a1a0c38d86c7081e28bc0f0806f1ce63b9c0ed92791a7217022d7c1891dcd103e16e80cb25fe0034040805d1ce63b9c0ed81890342291a16ec00d1d25078600680cb1d6102a62ad8d02801b0034225844f08920bec2d7927280a70be41708aa8801b032c02980b1019618fc02985df001a01bc00580a905ba103c0f080fb1b6907860298d8f01020174037800d019618fc2ef80a9081e062405a86850e3a1bb4360869b0d061c6c335814b03c11056185829e85bb02a4065863f00a6177c006806f1b1e103c0c482dc881f38dc7718e890ba2492c5f642dd8102017405a86890e261c0c342871d0dda1b0434d86830e3619ac065863f00a6177c006806f02960b742318c371e0e078216ecf191d1a174417c8b9083c349cc74e939f081e2d945c88471082103ee2e8864b1a1502a6065863f00a6177c037887080a7002c9b2800d019601bc040805d0152014c603831d08ce11842328e8b1e123c4477180fb1d19014e00680a90016078434c800d01520784037808100ba0b747718e65249609bc7728e89016a076c34292790e3a17242e0869b0dda030c05e85cb25020924126824b1b42390402980a70146108c0b484150476056a16ec0cb0c7e178c040805d001a02a413880b50d0a1c74376869b0d061c6c33581e100de170416e82f916ca05745c88017002a11c493c84110cb50b7600680a903c20b741f78e9a83c301bc040805d01a2119c2328e8b1cda3b8c13d80b50d061a1c38d87190d8e1adc0f0853b0b8634e62e586b9053d0786736805d26063a32054c0cb010218fc7518ea9031211949468e851cba1b0c0ed92790bc61702006c0cb00de18042fc863f075607842ef80a9001a11b42b18cff0d2239742a4932f19f902a6054800b0d3207846c7806f019618fc2ef887101520f5c040805d016a1a0c342871b0e3a1bd43768d391c6e3a242e88ef710da11e47058ee49a7307846c7808100ba02d4342871d0d361a0c38d86f50cd601bc065863f0bbe21c405483d7001634e417c8b649a733a742e88d0b08fa192c27684e71d2d33fe2e88690848b192c2a48d0283c302a4065863f03c2032c0548c0700161a641224c078c7e491a122c3d70196020402e824525fe34e2122c0cb048a301c361826f1cc9301e12280a907ae0b76040805d016a1a1c38c86b70d0a1c7434d86830e361b1c335806f1cb63a241ab80730a76001400385c102ba081c2e58307053d09160658e848153032c037863f05ba02a400685df10e209140c48e8b1c6e3a2422f85d117db3b942c28d04848b01bc06582dd0152003431f85df10e2363c1eb808100ba02d434186850d0e1c6c38e87190cd61a6c372824516ca0be471b85d11a1634142d883b296cb01bc040805d24e921c69c98ebd171e2e4c2a2c5a31721091631f85df1d123a1474e85d11a16341432585b11d2e191412242dd8756032c03786010bf218fc05485df0ac615140c48e370d22174416e8ea28d23342c68285b119fd151606580a90162032c05488710d22020402e80b5075617e430085630c7e177c1eb8bed16ca39e47328e8108be0be42a2934725912fb6065887100de2d947328da51d012d96040805d016a1a1438e869b0d061c6c335806f02960d5c0398549000a38dc9cf815c90e34bd4963846c8d23032c0a583d701520eac2fc86010ac618fc2ef92b71d3902a6068800b08ce02a41958e8a81530344005832b01510b7600580fd81a20caa054c3d701fa118405f80d1018a0f5c065808100ba4bfc05a868317da1c6c29d86f50b86172c23c8efd08463b947518427084a4a046d080a91dc103f623080cb010201747428e8904e23bf405a40cb8016032c14080fd088e0b74348938510e238dc22a854690e3169c037800b16ca30da348c2dd088e11442a3ce691e390b76223844b089e1124939928d1cd23c2207ec0cb0502002c34880fd03120b742a340fd81960a04005832b10e21a44065828100de0ff49c28ee701fa38821fec3fd145e3a4c6038ee7186e369617c864b1725301e7998a2f88ca3c32438c0cb0502002c195869101960a04040805d10e2301c6c780b51dce36a4040805d01960a043488871180e363c51780b4980f01742e48e930a763b9c70f8f2f04ee0f7498a48718d22020402e88711ca2363c05a8ee70d0a1c7437686911ca201bc0408da5180e117c72a8ef71e3939462338f2a90e31a44037805d10e2363c773808100ba02d43488a2f80de3b1c17c8b930c963cca438c08108c23c747738e951d2503ee17c80fa8d23032c140800b1ca21a440c4854725661a662758e8a8d231a44065800b05020caa348ce5101960a04040800b00ba1a6434880b50d061c6c37a8871145e388477592651dc53886037800b1b6b13ac61bcf111d2e3cf492582f9252a3c7a517d28d24fa3c42438c08100ba394406582810d321a4405a86850e3a1bb4341871b0dea01bc51788711d1238dc771924b253a3b92517ce5101960a04034806f00164a3478a8ee31d1a13cc17c8e210fa630da34cce51019601bc040800b00ba1a645178d8f016a1a1438e86ed1b523a2471b8ef71cd2) (q (ReplayFast.packedGroup 6 0x1a66073939b03bd0ff626683fd0d26387471b84f30b0a33ca349c2f91b4a2e2c2798e2e8cd3157c2e1465b81ce291a310cf1d01ce388a2d2c00b1a9a039c6b944cb899609dc13a8e648997491474444c98016103c90d82291d9610862668ed686af13342074313848200540ed815d1cde133473c40118d92170a006c4672441002e006936900160cac006c00d0016004432d406f88ce301a008c313001a002c0378011063a13241ab924b0116101c006800b0c7e132c93992f71bf2059c01a842108be3c342ef92f30ba2192c67644cb8116002c9ba84ca8a8f174423c44cb801a01746f892d71c0e038422c80b50d061a1c345871b0e321c1437a86e50e2a132c6ce82788997003470384591be2038431f845f1bfa177c70084cb01f513262308c06802301bc006800b00220d5e95d8544802301bc925808b001a002c334831300de022c005801102ce00d4419842080231b0c2648407001a01747038df11bda4d0c22c80e10a8e09e41ad8df707a20d5c98e80110411151e006845f0a8e37f2264d24b001a002c02e846104f200d41ad92671bee37c46fc8ded1bde01041e880e100e619ac38d86b30d4e4c0a037c06f112510763498de685b73ab474285851d7901be189806f180e0c4c03786b90d8600340058dfb1bda13ac0068def03b6058c2c380851be2038402e85451c024db452380b524f21a6434385c10e32172c35b9281251208ec31082db1726105626485f080df0c4c00580c526ea01ba18ed2ff063a3a12037c00d08ce15143888465088e02fc06880c5001601746f88dfb1bfa38046fc8271010a105403783d7016a108c21284270a761a0c6fb8d890b861c6c02a80a70b961bd4124847d026a4c8c2768de9065a074a189c00d0016196c189800b0c7e1694376938110e2022c20e84211db64aaa376c5a5001a002c3768a2f0116492c2108df9006a059a517c3131127002c9c088708d73022435c46ed8b4a002c27585f9062618041d5856325ea1694006800b00ba151437684070116108401a834b06b6499c6fb8e071c024d0c1e884590c960ebc44986e50e321a1c38880b48ddb002c51793810dd928be189800d0a8a4bd4005938101c60eac990800d1c0e37b46fd854900dd21c600693108ddb00346fe45a5801a1694062800b0dd916962d28313018a002c9ba800d02c637e4703924b26c1169618985a51067031435cc00b26e91a4e2c28dc68b5f3a742a48e5a8b4b038c223800d02c60174703827f25ae4d8422f8545016a1a0c343871b0e321bd437285a48a8f00347038ded0a920eac2fc86010ac609fc071844700ba1514700864b112602d434387190dca1a4a189c00d0016196c006800b0b5e0c4c2a3800d0fa220cc14286b90b8920ce14283130b8a151c005922100d60a9c20747d18c7e0224043808b1b1211046f28dfa8d73002c15992aa8627151c388800d00160314223846108ce151435c87d11bfa3c749458167010a377407b8cc517020c4c41946b988ca031435c47d1801a119c2a28461088e03142a3871100161f447478dfb010609dc94581671bb203dc6628b8110670c4432b47d1818a002c9ba800d08ce151422380bf018a1c441428def04ee10540378423084a109c29d8df71b12170c02a82ab014d1a9e2a18e048a8f003400585470cb74e046fa4547801a002c2a385afa70237f22a3c7110cb6003400585470b5e4a349c08df88b5f0a14388865b0b9214ec2d78277001a058c02e863f2442492c3538089010e37b46fd84410892102c3e48833062a06f2353c7110cb64884925806b0a8e0a142e285c90a7616bc13b8083001a002c02e8cbf01a6151417d80f5016a1a0c38d86f50d4e39bc79183ef06ad1a9e2e58711001a058c205847b08f20fbc79d84f31c59151e14287110cb617142e585c90a7616bc13b8083001a017422583d71e06151405a85470d061a1c38d87190dea1b9435384791c023c7c211808908391c46006800b01be035c0718e271b5e05d46fe465b801a119c2a2846508c2111c06285af04ee0a1400586b90cb61bb69ba8dfc8d7300340058669a6ea37e232dc00d0016151c9ba8dfa8b5f003400593811bdd16ae95c866a8a8f00340b1840b082915160c681911bc24a2c7004415810a0f5c02e806f016a14ec34185c30e36172c2da406f80ba02143348644801b003407080e31d6201bc00680df158106867328e370c0217e42b18ee30a9233f2065ce811c8e3c62037c00b00de003407080e3019618042fc8eb11dce3ccc74982f91b4a2e3c5c98f2b0b0a16c478e8b8d2496117c2a3856282cb4afc37140cb801a038c06b80e101aa01bc0058eb11dce36bc749828505f2021c3e880d30196087476740cb88ca28bc30085f91ce606842af8b8c801b032c00680b102ca003216ec32f16950036006844700160b7458584eb1dd50b7616e82f900de2e02207c6b90b55078619785aa80eb4be475e400d819600340588165001b003477382dd00ea0034065806f05f22e4c5c7863f0bbe15147994075801a16bc040805d03c2032c03a831d016a1a1438e86c10d363a4c773800d019601bc04082f90fa605740ad801502d20904124824d049636bc7268c0700ae02fc0514075801a16bc0f0808100ba196c97a80b50d061a14343871b0e3a1c64363869b0d6e103c16e8ee700de003497a82f9171e) (ReplayFast.packedGroup 6 0x3ac03081890102091417c81db082a1a1438e869b0d820904124932705c605a40ad815701f22ffa20ac3b11d62389c79580e527550ec622480b501d2039c70a42e380ca4a7a122c5031d0a384474b8e93065e13342798be6837b00341a2863f088205ec18f863f04ca140c0de82f90cba13344c18b6b17162d2c4ec80930362362a0dec5031d0a365c7088e971d26109c19784f3178d053636181890102002c6aa8d731ab2357403080e908920be40ed80b50d0a1c743608241049209346a092cf05f20c7c184400d801a05346fa93111bf637f422480cd019e172429d8ded02fa06f406e80e71b1237a40bc8244837b09ec03081bc829b05341714245819e033434785c4829b05340058d6f04523b2a0d3c63f0bb63ccc6db8f410343109c635414d801a069c0d0814d25ea0ec412243bf8b0a2dc21d8c6490c0217e431f85db0ab60ec417c85830c0217e42ad863f0bb63a046f38f4105c22abc17a8ab3087a15b41fa8aa087633a7472d83b10a7e3a6a0d3c1a1029a09141d5800d034e105417c8711077d105674e8e5b1b8e0b8420a43bf95622aa42c2866e834300340d18195029a0684114834309910bee2668da50d250686281800b1b06486c6bd8d731a9a192c2798cf6829b0914040800d02fa033c06685c90b8a14ec2e5814d1cde3c8c030827b0342376474782e101f209ec03081db0d2a083a0d0cf1d075605f406780c7032a068c71186211e3e0bec05a86830e361bd409a83c907c24f3c77c414d8cb6003406680cf0b9214ec2e28245010205f4265814d033206841d882f9077e37147398e0f00be03e422480e7016a1a1438e869b02ae05a4347c2ab1e510efe0cc800b077e0b843d48d44877f076c03080cd019e172429d817d018e18fc17a8ab11552083c21e840d0d760d64382868b016a16941fa83be87630664040817d1d26384472d8dc70892039c03082e11531068631f844102f6068417c82f50d1e0b847398e0f0762364a347cdbf1bba0ec46c341a19d26384472d8d971b8e109c0b582e112e5053632d82450756003406780c7001618fc0d381a10d1e103c90d814d0dda0be417a843d07ea4f3a347c0cf019a17140df82ad1e51068631f81a108821f4417c82f50dda0b8434747d19d26396c6cb814d084e0b84574465b801a068c0ca82450756020426587d105f20c243ee8e7903b6196a3eec195099a103c11483428cb701840d18195019a033c2e4853b02fa4f6c714865b1e551f462818e931c22053474b84f3162633dc1888b8a8cbb36c47148f2b076305ac21389808613140c005921b1af635cc6a684f317150bd65588aa908162a8a122c24505c7002c36942458bf2003406792210c02158c1228e6f1e4a4d1c1d880cf24423c940d18f1f0c9602bc1714245801a033c91082450fa217e4300856305ea0c247368e5b1cfa0be42c2865c8fa317e430085631d02379c78c82e11e82150c9cf8aae848b00340679221032a068c122822906861eb6210840e8763376417080af155d0c26170830907610bd617a86e585f23c02324c00b1ab20be4324468f8d1e103a2d7c5af166e16c42d08b3e8b5f2c5c597840b15d909162fc86010ac6002c6aa8d831ad6486c1228d7a87fb037432b41a18c7e11045ff8ddd1b0e032e2138b6b18ce0c445744053a65a0262006c6010bf2014c006931103123a2c7728e651d1238dc93285850ac63b8c0d0854902a62e9a006c0cb1bea00342a240cb9d160036932800c80a74b5c005928700a64c442d780cb0da60be41fe8e6f1bb23c941708ab70c96499478f43fd85f20eac37283fd0f5a2e3c20e858505c23a023d6c3ab0dca13ac37647a98452373a1fec3ab08c60ff4388c6ed186e103c6d2833f1dbd1bb62668bff05c239e2372c2f915522ac42668585250a3cf2065c00b01961b4e3d48d64819717e402986010ac616bc988928705f2032c7378dd91e4a4d1c1708aae819716bc0299311250e132c96b80ca8d3325b4186897e81970be434c80cb0bf218042b183b11d0216143ee8e61067e2d4a1d8c2e11bae379c20e83b08d330be434c8b8f155216143698e808d330be4990930d01961b4c7408e730d32383a369d30d03b60b846eb8dbf1bba379c20e854901ce1b4a065c5f90c02158c5588aaf0b0a032a324c00b1aaa35149388d828b5f014c98892871d123a3c72d8dc71d3a0b8417a83ab24ca105674b814d0c962c6a17ace9d0c0217e474685630b5e2abc58b8b35165e053e17b84cf0c8e053a029d287001618fc142805302c637d46fd8d491bda37bc6dd8dfd00ca03cc17082f508ca034c04386ed0fa10bd66f68dbb05c2058c2c3800d1c022c445538b0302ab192417a841480a74a1c372871100d60eac2329265050a18fc02980f301a6021c22087ad1dca05547738de51b411eb617c87a30fa61f843e48bff08160b847374711801a014c38887a984523b02388c00d05f22e045ff87a90e2239ba3d4cbff099a39e4388c2e1154d014e0058d551a8a359490d80528dcb0a14005863f1ab23a247478e5b1b8e019407982e10dca119406980870f661eb4376c44108161ea2372c00d1d2e133458146938d263cf235cc2a301a51a9e15280d28d27140c3498f328b07161496c43fd88d20eac1fe8ee51e3e3c9417c864b0b050ff6281844709960ff47758e791e7a38a47958c3700c2)))) (q (q (ReplayFast.packedGroup 6 0x1a42054cec11d4638740728e6504de01840058d650152119c1138e4103ae032c2e584eb019a172429d82090d661c6c363829b04963a22065c467019504ae23385cb0197171406684ea815338740bf80811d460394030826f1dd6114c05a86890e261c0c2668ee709e6136a03ac081001a002c0c486c3019601d40548199025635bc7378ead1e4a3c74030844f01d2174405a86830e361b1c37a828d048303c403281d3009613b4120428da5c23ab2095c00d019601d4054819902560b8c14684550c7e177c36181890102002c1ab82fb1aaa4d04739806501e217440e9804b09da01ec1e4847d0dfa1b5c34685830fc60c2c45042fb801a032c03a80a90c7e177c095819905c60a341ab86010bf2156c5089265268a0bea1abc6010bf2156c5088c00851b0a3475042f585ea0c2c57842f785f20efa171c6c30312020475e8e811e66018422480e9016a1a0c38d86f501d2002c6c180f100ca074c7a0804b09da174c120c07b079211f2095c63f0bbe06643618189010218042fc832d068204ac146855b14220b8c9a08e73053e1b3c382868b0482160a171c19905c634cc932934485c70b8c1888dd125910b8e59885b1166d0a3631f85df001617d430085f91aba397475882271c76156c2998eb90a7e17349648d331a361a4417b86470a46091626785f08347002c6ac8d7305f216144f3412b865a002c6c18ebd1e66089c22480e91cb209141258e9c8153032c00680a91e4a3c7c3258f251d5a39bc30085f90c7e0a32054c12b0196003417180a9034639e430085f90c7e17742ad8f3b0b9e14fc60082fba5920c2c69941a38c0217e431f81a285c70d5c79e412b8196003430085f90c7e04ac7378ead1e4a3c7c325828d8bba156c79185cf0a7e34ca095c00d068201d406586010bf218fc095828d1cf2068e2ee855b03450a3609580a90c0217e431f85dd0ab6068c79d85cf0a7e4e4496441a3899a192c3488d09029f1684681412b801617d430085f90c7e360c7408f3d044e13342ee855b0a663d040a782e11bce0654095414f962e2c642b28b148257002c1718d8281533af475a84cd0c963af472e86010bf24c0405440af8496276203ac0cb001a1b0c1a2814f00ea39bc7568e2300c20cbc072828d1e3e068c6ec82e1015e2a7a03ac14f001a032c03a81a3025509167408061250504ae1a286c302b604ac7078e111c5e36fc17086e48257103c0c48081065e0394513840d083a017c05a86890e261b5412285850256396a122c1891d023a74170866482b70b6c9c98b7080eb00341a280cb048a0be40ad80751c5e2fac7144075865e01d20adcb4b16a613342c28f3c80eb0b6c03a8ebd1d6a1f6c0ad414f801a053c32d428d9c463c940c480810b4e192c05a8bef16b21a0c0a8871b0d4a06ec2798f1c848f0be45a44241a4ca4c320efc0610411056e3618189010213343258bef126a06d40d984dd016a2e7c381414f801a0d1406586c30312020430085f90c7e0a34235815b037a01940a7808701d6034c23185df261a158c12082f905f6160c342871d0d361b04123801503b605740ef8e80848f091c2c28e2f065e390c5aa42419d3a3844749832f0ba230020a7c00d01960d14235863f04ca05ec0a78415001a032c1a2846b02f6053c17c863f04ca19240ad84eb03b6018417c86c30312020423182410e3a1a141d882fb8b723c32120c2f901021b040ef8241049a36da0a7ce9d1c22365c197816b131225fc4c9814f132106f60058d831ab235342c282f91de5056e00680cb068a09140de814d0d86056c17d8e7888d71b0c16d8e5d1d0a4e4c75e87db17662e3c5a9864b061a077c75a871d0d6a49949688ea88627119430085f90c7e178c33440cb8196033c06683130b89105670786e11b250c4e00693b6848b00341a282448197003436181890102002c31f80cb1ade39bc747806103b60be432d846b0626119c20a8263044e3b2a189c2f91cde018475686c30312020478f83130e3a1a1478e84c981d2113405a431381021a6c36084c9062511ae7478ead001635bc31f82651b56093406d82410d821c7434280b51e3a110422589d71e1211ac21589d507ea3be232dce8f05f23ab41a28e23065e2d2216ec689016906f631f826502f606f417c82dd0c92133471486e11b6119265a589d9065e09346c542dd9c2a366c75a816b099a260a0dece851b2e384474b816b065e13344c4414d801635646ae8d4d24360be416e40cb801a18fc0a680cb1cb60be40de864908ce196c20a8263044e398232dce5d1cb639cc31f82650882364c213824d13ad192672d82f90c9239e20dec0cb1cb60be40068e5d068a383c1978b4b099a0c7c73c40cb801a05340de831f0195160e2248a1e882b012404380f100ca18042fc863f014e10f403d83f50bc6157c2e040cb80c21b0c0c480cb082a0be40ed86491e5611242c14649899a2e022c1c0811d6a03a405a86850e3a1b0412084c984924b3a20ac049010e03c403286c30312020431f8e851d2e3a4c0748453099a02d42648683044e1c6c03d82630dea0f240538e9b0846174c23c40cb8c7e099422080cb05f2160c20a8eb11e56093426689d88b0718fc1328d9b1b6213344ec926f044e13261a0840e882b109c4eb8b6b049a133475a40cb9b2e3a5c74984cd019506f6006814d0d860d140de831f02b7) (ReplayFast.packedGroup 6 0xc8c30085f9015e0ac42e28010815f0034141832b034a4ac421040a98b5233f2029c6d70de500462ad846d0d22168c0a7400d80a63b2c00880cb001900460298ec1001a004402981dd010a052c0b18341081e1034057821b063a02a418e8ea11c32063402f80e5065e4b3494140a9810a4a2c6df8dcb01f60cbc05440af801a052c945805302c600441a081a3001a18fc0de405380220034945800b00a635bc7728ead1bb2088411386c300be39bc72482e103ae081c35d87050cfe02bc0c98175255a36ac0b4807f01b609440218094815f00340088053001635bc1108e6f044e39240eb8ee50d864a2c6ec805f05c2081c359871b0d8e3ab40a58163068a388c072832f153e0a6411d8e8e80a702bc110822701964a2c03a80850296014c4768e651c3a3a8c7778e41030209bc07281d70202499c06680cf033e3bac5858a470a7614fc2e48e3680a70d149458075010a052c0b186c3081e103420580fb031a014c70a8e0f05c24bb435d87050d1602d406d937080a70634361928b00ea4dbc0a68053065e49bc94140539b3638ec742824f0086014a0aac01b0cc61aea07dd28b1b7e372c6e1818301ca0cbc941824b1b8d02be0058d6501960d1405740cb832605cc95640a980c61ff46eb80a9083902be0058d5d1a9a0cbc0058d591aba18fc9b781011a820994933824d13b6278c0cf89eb13a6161c0aa8d7a8023002c008821d043e3582037c035074d0046006800b00de132c369819301ea05d40a58163251602bc065801101f618fc22081e0802317d4945814b02c6064c0ba80af0bf2077431b8601044a18fc29980cb05460ac400886c91d9618fc22085af034d02be19f8229015d03ee044816701ee00a40a58163251618fc14280d30882111c233854501f63a3c6ec8f1d1b56020c1fe40fb81f6103a065c0cb1b9d07760058d60815f103c005863f1aaa35bc6a282e108161104057406f801601bc36941a38346103a037c00d00de08a40ee41e19d96103c20e840b015e0b8472d85851d0107761a1800d1d96103c945814b02c618fc2058dcf019602bc0ded36f0881068e2058dcf019602ba07dc40b015d032e1708e60815f0bd455d407580be01846e2406f8296058c945800b1aaa35bc6a68d4504f6060c170806f1b0616146ac406f810a01840058d730b4a112405a86870e321adc037820f03b63562037c285001614ec2e484651afe150c6b5400d801600340378d49044237ca037c00d0016032c03a800d0c7e03ec0de82f9015e088410d82631d96068c2f1806f03ba18fc2f181990bf2180493285591dbe3b3c6ea92c883bb3ae416d8ebd1d6217345d741a385f23a8476b84cd13b2092c71f40af837a0be407d800d0016068c0ee80af04323582057c00b1aba18fc6a88263015d0776005806f2435068e0058d5d1ade18fc6c185df034506f6006800b1ab2088474340fb801a087c07d415b832a034a0a9c037074d03ee005821d1ac101d603a800d0016032e6b282211d8101d603a834501963ab47118e8f065e091a065c075068a003431f80cb01f6054c10d826302b60bdc7178e59049638ca0a9c189068a0c7496b863f1d0a3a74708845501ca0cbc10d85dd1d36173c4008318829b039406c8d9a81f7003403a83450196301c23382210f59032e0058d5d029a01bc0de4075801a002c07d800d0016032c03a800d043e002c6c1800b1ab208741a182f680eb003400580fb001a0a0403a84670b8a172c05492d70312054c7478f1d0c423c24791827700c6112c1ea80b524f61a0a0a9c189001a0a0403a84670b9214ec05492d7043e002c6ac85a51ae635ac6bf82770892018c1a8812b87aa4c5203ac00d001601d407dc21f1ac9032e10f8d6e80eb003410f80748153119494640758016356417c8308801b18fc00680751bea37ec6f886c3010a032c0548dfd089203a40ee8e070bbe17446f98e071bda01840058d490c0217e41138deb0ab638140eb853f1a66291c18a92c88153032c03a8ded00c237ec042800d1bea1b0c2a28e010152381c3258dfb010a37c40058d4902c618fc2ef8dfd01f603a426485d108161a0c640871b088210f437a8049245211ec2778dfe815338049b68df50a8a37b403086c31be2002c6a4863f1bfa03a426486830e361bd40548df3044e37ac2f18e0503ae174c52382410a7603342e140a99bea15146f880611c021324341871b0d8e03a419680a9053d032e03a8dfb001a37d43618df1068a37a406593111bea37b40b1812b081a0782095c085025603940c1806124fd032e00680751bea0d146f686c31be237a40728dfb010a060c0308e0126da02d4341871b0dea0cbc7008de901ca37ec0b18dfd0a0613cc5f3840b08f602a62e98e0480eb003431f808100ea3b947328ea30152032c71b8a3d0412066477385df01d2054c1468ec082a738dc73286010bf249942b18ee319fe15240a992c8851b002c6b282271c82075c137806127ae291a104c2090197032c0eec199063d032e73280811d163bac2298ec11d46002c6b2822704de01847738ea301d23904744824b2502174c77740a980ea00347728e1d015228f471b8ea301ca05fc732826f00c2020430085f90c7e17742ad8eef0196173c29f933f099e34cc5238a990b02077430f85f084133bac26680cb9c6e3a8c30085f90c7e17742ad8eef0b9e)) (q (ReplayFast.packedGroup 6 0x41cc83b82e104a241b410c906a90a708ec4294cfda06a093c86f4cf7849e092c80b4cf3810e0224127824b1fd533167fb824d219532fe04580870881311e286852890f3030c060808b06560032432c1c902f51ebe04587af10ca311c43c4c81894223b2635d0bf208e0b8485a4c478476102c623913098cf08ec20590c2988f413c17090e8986f143411d840b0b1d300624184a309212ffe043808902f52fbe2ca826497db2fb43e0830b0f492fb618388078622201a5f5c03d0e2f114438b4be783ee099a5e3c22506912ece3098642974f00f4038938d0b0d2e7e1838332972700b4060813a9723120c2484b8f89b21f4a5c6c055014d2e2e2d8926a970308ec17e441788a20d441da82e5082d2dc603081d708d52dae0cb80d2886b10d43214b6581ea2d8e0cc80d296ab11941d8404d809a01ea5a9c5750ae2311a5a5c56b0ade159c61f4b3f8a1a14aa388c7110759198e2e885850cc52cde01e8427012d2c661268b189637015c0924b19812a4ddc9c34b138aaa0852585c2390cfa025a574c18701f2055a560c10d24cd2ace02f92a8956307641279386848709b40ec824b04852aa622c853d075d2a862e8829e93b711744ed425d84ba2a6607780a6948f08ec2d19138947b119c90e4a2f8a1614a2513c2a90691287e1789226825307dc16c4123825200840914a118b46193a4f3c605081d278e23385c693b70d841e043a98b22178a1cfc39f004a0ea24ecc6010c85275e1ad83a093ab0aec16643c78c0e0f1a4e9c30b060120ce30b883293470e641e34989893a13fa4c1c5a30b1926060e4834292e7145c01c44d389b2134a26ac081010a13524b6c6170c5d24d6158834891db1244450c5e70c5d224e0da84fa911b145c28a803890e3071c0e080d290671274317480183fa0b62181c2bd06051ff604280830fa11f8e30a862e8fbb0aa41a047db88e610ba3e8c50d0b1d135624184d48f5b021422a85388f530d641f9923c8e3b0154052471b8e3a061c38d471d8e3a40fc0c790868e3b06340c4819120811c6e0c5818920c51c6633c86e28e2f0d441ee8715875e16ac039471380be16e491b81368e2316ac038470f80920292386c59b08851c2e08681608e0b064c0b981608cc7092c0ec86628e0717cc3214701807e01ca2a8c0350206041407d854b8a96154430546fd8c22190a379c36506c6182a377c08304ee1bba054c0a922c91bb61ae83a08dcb48bc27f46e18bf6496a36fc3f700f51b6e22685388daf00f41f1842b00e21b569c6809682b7019c0ad46d3819a0732367c5930c851b2617c818902ad1b1e2ca82668d67069435946c3824204a408182d88d830d341d646bf86ba0e9235dc1df00320eba35bc46301f51ace145922c8d63118c1d846aba792303c23b469f88c648f234dc42b012d1a561d286938b2e1102348c66b2596199a347c35924791a3630686428b6b14e42da468b8516171a344c03304091a1e08881f100711a161ac80fa86374a4418d4683a49201ca33fc46506b20f02337c6130c1a0bca334c34d075d199e0c380f9026519961c7843c8cc709b497382428cbb0e442cb865ba4a2103a32cd249279118f61ac83a483c3093413680830c7a001c0f046558d3e01ca1aec35f06ba182a324c18b0a71097e12f864282eb01440ba420d841a191e98783ae83c309b40f0463d80fe4baa31dc061148d04c604281308c73018c98e463781064e22310c0e3252d04d622681348beb021497845b988a64bea189c0d1062516be0c093d48b4f06049e045a58896268a2c3c07f16c5160e13a93388b030fb491f45638c1a18f2039c05d00e501c602e807082af02040ab420780c2081a04cc07f0131090e041824282b302040ac415d810205721d7c063075d025603f80948827021420943ad80c60eb21dac06307690ece03183b2841b0184106413780be04da099c05f026510460428410812f01fc04b409b80fe026a20bc085082d151638c870a8a731c6c9de446b8e3611aa29bc6d70e2d14d636b870e8a671b5c38045318dae1bf226ec6d70dbd136e3828714899f1c1438644cb8e261c0a264c7130d5511b638e846c89371c7436d447b8e3a1ac200dc667003511b632c801a88d7195400d431b80c20c6a210c6230c69107e306863a8157021c05540a7810e029a20ec60f0a65106e045841a882b022c20f421580d208521e0c06b078101ee032807a814b021c05240a3810e028a09dc0670275103e3078530881b183c29c43fd8c1e14d21e3c60f0a6d0f16308849a85b3184c16c43c38c1a18e20b0c08902c10efe03583c2876301ac1e24011880e00421abc1890a89002e005888c863b188c929431986c248ca18ac04f24510c260058d8285ff002c6bd42fb801635da17bc00b1ae50bd60058d6e85c7002c6b542db8016357214cc00b1ab10a360058d4c848f002c6a2424180163522107c00b1ac908260058d7e82eb05e40ba41e18d7e090a0dec5970c85069e07f813d80ce04f20d1c6430b2e0bac102417581da021c05292170145059e13880e5065e0a6209fc067032a04fa0a7c59b087905360cc84fd039d03ee03583c6816b066427540afa48213a2054d0f505c24152008c00d05fe0034141832b019e0c8c30085f9002202bc68482b10b8a34142ad80a908d902be00880af02c5004600692b11be60034141832b019e) (q (ReplayFast.packedGroup 6 0x44ec7c983e30a4a20441ff82a508c6034a2c6c083010a17842cf858c9c771e4c41084231307117c09c48879042215c21187778eee1674042807f0106095c218858f03d20db428483fc9107118c3d448578b3216543fe88828ecf1d9c418c59510ad1dce44b85950ee51dfe3c9877f10a120ae25a84fe904f0724281477f9042209c04280830ffa260c3bf8599110d209e04280830b1a021403f808304aa17442174821810a020c41085910b2e209c41589831061208671d88210b26220c43f80850106260c4434e3b9c8638fc2cd8e3a9c87020c03f8e4183d6095a71fc7fd0ee538ee3fe88269c6f188c9304e338c0e157a31cc7150c7138be8c691a10b0a44a2716c377167d38a651785290a1a31d2628c5730ada15dc68e4c4b87ae3782622cc45189616846284c458b52168c6224e059bce3f322c0cde71fbe16047f04de79c0a379a63cccab06ee31e2624c5650ae615c46244b4b98822d2c61d4e2783ae09ec103470f81d61c3a711c19f2559388628d80389c3f0d3c21284109c3b011c1f0852506f9170e0f182148b83170406885c29c3301540514e15810203e40c386609633152458c4e118906123a707d19f231616148934e0b831e04ca6f6c295066d37866f683e307d247c26e3c3e91de915862b08dc700d601946f08fbd1f960f847e84de180ca37846f28fc69bc30f3c1e58de09bfb0f847e54de587aa37926ecc2e10b4d15866fe83e907c637642b04e0184a202626fecdd91b8e01ac6f6cded23ad37ae2c88d7e9bb30f741eb83d123ca371e6e38dfd079200ac014801d093237ac1d2812505ae10743008dd89be708ec9074df18b520c349354dc780ca37c46e38df31f49371e6f883d71b8d37c6032806b1f4237c48bf4dfd80d6019470085811c1637f47e54e0b87b20f6c7ef4e019c1638046fe4e0b80d601947e68fe09c0f076c31d4e0587b638061ee83d7240537fe13a93329bfb01ac6f34df98b2a190a6fbc3211f61376624c8dd91bd712646f54df580220bd26f9c3dd232537c61f791829bdb0fbc8ed4deb805600741d28597074137a62f482ce9bcf379c1f683ef23e9379e8f783f123e1003e3739313246a4c6c00781329bcb0f3c7e04de180ca3f7a6eec51308393766014801d176604926ebc3d123c9158603591f08abb15842fd855c9bab00f49624dd1a0a6050484d4dcf8c2e19326e5c3510821371e03580651f420f547d547158032001c38a412f8b22103a096c12f025a198238cc719012d371603580650805370e9ec829a9b7f126c1bd4dbb9f4e050c7a94db7828242826dac30d24b10f1e2cc8201078e0b626d8c5130abd36be33886e707ae0eb400480708c7318e40ef4b1984fa077a378c4770d071a0c37c46c5809203ac03d46a188ca0f022dbc0cf017e074a209c35b0835055e20985b709b61bc200ac2f9049a1a840ab8005002a2c62350c6a104721b1433e8637000e02520aec4cd02b92c661368b18826f061c07c81369b530da430546bd80b20e8c1d385838932100a29bc18d026d0a5e2a480850b0a076c31d81df0b061af414b85370b6d369630d8b0c9b43101c2c44d9d916e024c4534d9b91be159c46e4171812605c26c9c4b924c5363e1ba8d8b8a1a149a6c4c3730aea149a6b7cd6f0bd616226c3c17b1b0701440534d7f8a26103a6bdc5691aef142c29349d7883a103c02d89d69ae7024c2194d6f89b213426b5c59b014209926b2c387072e00e2037c02100dd358618683329abb01540554d59a2fa3eb41e891849aab214c2714d51810e1664100826690a7021c154884183ee09823a7c391087d138e3e784e30ed2068c3a7813110820544429808920e91a5604580870062007c34a843e9a9b226c4528d4985820c445c04d4184a24012271c131108e350406280c1010e02240bd876909c64094840912705f209348b5833d22a135063a788470262031406080891082138c6a048479082211c26c88629a8b188c92d4d4182a2420269cc02d003e0482523c311148d33fe1bb852699e7164432147af8562178a3c3c28f04a904c6178885f02621ebc3c3876898d7120c3b549cd8b2632fa3c3c2a90e4a021c13282610b3207a43c382eb257a1e72432c4b507891e1e0f48786903f186c316478785d6207c30d92bd0f0d207e316857110951ebe09882f110be021c3d187610c361c943f2862d0ae20aa43eb87ad83f20982392c087055a2fba187c2bb059d04c609887ce8347021c044886482630bc442f88791726021c04482eb1a722ffc19f833b19e6068c0988cfe834708dc3c3413185d62ffc19f833b19e6030c045808700fa00bc0d1830f02621c941288fe505c23ffa392d04d05c2438a098c215044204c2187c087222a094480341318a76062418783110f5a402c7f2900320223d1c02f813101c240242aa90130b9e1c923d6c53b04a2010c8268f8d223a446402f80d70e2e445c2aa911f0f5a1c94335857700e51c9622a865f8b76136c4e641a385d62ffc19f833b19e60cb4061808b010e00bc0d190bf18d6411c7f990c32176062418782150442017c06d90c70a763ddc09890c10aaa43242e787ad0cbd068e0d192bd24321c920d1c249003e00bc102860f04322ffc0e4833b03461ebc40f4cf3810e08ec67982f919ee3502679c23b19e6350695e879a9a730bac684c02d003e047a67fcfe9207a) (ReplayFast.packedGroup 6 0x15a469852978816318294ac1c925194a46786862aa51b0bac49a5237a46e18aa944d26505b136966d2862e97b3120c5ec4c1986ee3062942c01f02492a6e51681eb153549fe30f8b0ea4fb0bb41a1527b8c463a7293cc30f14b149d605f84ea98330dd460c527386ea15a46c545d58aca16842ea5271895e249a937c96d19b5388628c8e208ccb164c332526583e207ec01c52518776157a923c32905160a1c2ae52458b26111291fd37908ed48de2f285288bab311c2ea824b228948ce2548924912711cc449522f8b3a190a916c61f19a1305e1bb8375182d48a626b8650a443015c344521b836a358227dc47309f547f62518872a3af0bbc1e1519fa31a36d4586518d89b233028c5c30d164d45f630f8a3892471364491516589b22f628a8c2f106854516286858aa287102c94c513b8ad228ba50cca19052a2fea894c3770929449e37980faa23f05ec88bc051024943268648c1aa197432c61450e9880e10f2871c1fd07f9432e2538924a19312b448d50c18b46390285dc30f157d42d62d18e6ca15317fc92d509b804600cc0924397872e0ff2843c45f083541e67ff9079094237a283cc30f15e541d62af821b080123b625488eca0e716446ee506d8b3e41ae26b8dcea0c7164420648a19142123a546c023006e0e8253ac04f045d29c60ff840c94c72c8424f8ae094b732e46588b8b19551bc63788a63151a127c53a46f194b61bc42558a5694b7296c2528a709d5b2bdc2528ad6912f3ab444b901719213ab66438ead199d3c3630b8f0c901b158440650558a2216842c550538c3628e2827c55f0ab2084c2e2504d950e136453c47e38fc6182a820d04114f5411e1a182230689410625788caa07f25b454b4a5f8aee297a81ec4d90b62102c8fe5017895e12ac4805013816e03040e98bfea01324942588c28a00b40148e284f52159401627884ef2151400e85591c309e6472a7ffc30f16093fde30d8b0499e7183c6794ff38b46187c326479388161e4a7f5c21924b53f9625789309f9b157c2ad8fcb88ca48f272ec5971cb93e361878b109eef165c1cc8d7e8b13168c2c485e50c9d10be2398093085d3d4e28983fc9e8f06c419b4f4184a20b42626cc4d0ae215dc61e4c4d9a4215d46264f3d8c2e33a279dc05101453cce1cc8f2f8b2e103a795c4d90ca13ca62e485e09e4b12dc27f4f2389b232ea78fc0511e3b03bc0514f1989b2333a78ac96d150d3c4603d82349e1b18646714f0987d60f941ec91d69e0f145c0f9841c9bd337a43174f039796024c4f54f0192da2f9272dc5911cb53bf62f0855d043e100a77cc5930bb53bde2418cc29de7118409c4eef8b261a3267dcb9119f53bae1bb837518293b9e1bb848e9dcb016c1d24ee18c3218ba76fc377092517b62f685889db717cc2fb85589daf3ad47434ecb8bfe181c2ac4ec78562178275ec59f0bc125ce206841d073625ca75cc2b106813ad69ca85e29d63176c9d185e29d5b12946144ea985621dda751c2b30bc13a861878b1c8d4f0acc3534e9d8976494a74dc59f051e17826d4c3671b513a5e2ae82170bc13a560f582d0931326243174e938a2216c42c44e8f83d62752746c46101a5095e04982568863024c21845ef859e17bc2494e8b83d20b32744c4a112d93a1e23085c8855b0ab42f14e85836206b449b48f591ea2632740c4610bc122c60d888b09cfb15c42b98c4e9cf3009408f48178ac2205a3f5c5610fd539ce254862e9cdf0aac1344e6d8c3e0c343274e69806a00940924e6583a605ea72dc3691cb539761c88d7e9cb70d6c2074e5988c2171272ac3911add39462898e469c9b142c2b28526998b0aa46624e059c0a32ba724c4bf244d391e31185589c0b16a46534ca98b4616c46544c8589b23212443c4a3110d160670285808bbf11842ef4e43819a074a720c5a1195938fe1858b849c77168c6e74e1f897613fa700c5a924d537960c980d29b5f07a41684d838ae20c922f6c5ed059d1e362b0878c9adf07e42064cf786ea2cfa662c1f904d123d60d788f496a715cc6c74b1388ea13ea550c60f0c85049e0808126912f127c2508c32910f127c480487f8556178a439c4910bde0b3a378c49f0942298a22ac0e30de1055e22a8156852f09b414b401584e20052343c1fb0d0d1bbe0c486ee90af038c6d7485199ee3312418c3731af520860748aa08e27063c389455188ca15420f0c0db03c120460218e008ffb0f746f247938b4635ba0aec18b02b91dfe2b38b528d37037434d47778b26178a36bc0dd0dad18de13b8636826b039c09a45f588aa17d22dcc0630b711dce2248e1e82c3067c0b047678aca28ba2c3c289162502b606b8586803b0074056807f0106021480540ad8f261dfc4288821084620c43bb801d00fe020c3b9846108ba402403f8083202640343b380ad0026000c03f808307ae01cc33592b9155240423b9c7931042108c09c47679e8e40142c6c2290bc100763c9877f003a214441084230ece215c3bb858d01da140c4288085010616448a19141212a13cc3fe88728ecf1e4c3bf88210846163405f81388b1b208421188311b0500763bf879300fe020c00e88970ee61644720887e803b1e4c3bf807f0106221c71d801d03d2095c3b3401d810202140419079033e01fc80585911042215c211807d21861634077825d228a45045c6801d0092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x436429291a2931f269c45781b5131d36de85c8525220135fe078819503a535be8029002935b012c092494181e2074a22ec45d06c203ea45ac8b517f223f40d78992916b22d44d681ad128122d60da81b111692efe1ad908685d3017c03082e8963303846e1807294e30a242e1415380b6054c10249d7889211e24d1c05b0409215e17781fd104342a416c48178ae248da326c9fd141913de07881ce836f13dc2e6864c81370d442288063010a061c0db939900a64cdc33c8411270e054404d454781d2151a408c0e9053611e429886d08fd711441a883ac8f8b43e417091688f230384039478d83d208c2388d05b1b6e3ea2386c791061e1eaa29bc45903ae14da372c06900ca0ac4119412f872604ba173c2c1060e0b9a364c5910d430e4c6bf415583ae0554713469d8896215a323c273104118ee050870c8b7f16646b745af8b2e268a2a9c0db102104b602f812c801f017c00745378a92191c58c452f87c6010403840058282215c1eb92350b5e005c002871089573d0419b439b855607dc11a430383f23772159c04b00f5057e109855a82af01641d0414b852a0cd2087c28516c9043626c9258821702f405f85c48213033406785c48053183c2c8802903fa2762014c591005600a405081f91cdd00a601585910f5e176c2cf810902160e64014410b8fd6205c2b088190f8a185c185864e8213164475a85db1bd63a1c21e40298b2200ac01489cd0bc60acc26186e4805300ac1cd85911e0e00a41cc8beb081a07a408981070f1a00e2083c0870116110a014c02b0736041c0148124820f16440158107098e1ebc22286c5112e1384179832322ee46648b48fa7232e0fa45df8a70820f00ac3d7839b0b223c1c08385130a5e0bcc08480bd054a3c42084c2f3042a275c159822c820f164420e81e909561644083841d0f5e433c07b84c702d2042429d84e105e60c8c83f9125232e45a4364869d252637fc87c82170436396c8a78fa723120174070924c82131ebc86784c70c1e0424015838b0b22041c20e87af219e03dc263842302d2164478385cb05e60c8c83f912520b245a413b86c90d3a4b8c29b82e121f2085c10a8e5b0d420a240ab41098216042498241078b2210740f484ab00561ebc1c590cf021e0434083815f005a052c263860f0aa60bcc1818ed30c2a182a2a9c4e10c1e4c3429d82f3064644948b49059232e3b4c980808304ee06343058fcb0b7e154c2de918121f2034c22b81db01aa18ea986c60f260b0bcc3128ed30c154bfe15285bf0bc1493622986ee94e34bfc67743038c5e0c0a1cdc591073629c23d7c5910f5d00ae2c8860f005607e44ecc9d90839408e07580a697d714541c6840e9543072449a401581b60052015c5910bc616440158ddd044a088c0ee8aa0805700ac531c22504460774679402b854a0acc158802b0b22103420e839d0a2e08544ebc2f300f608c232dc49d0a0d00ae2c8802b0cb51bc606084e88ddb13ac2804303a5ee0c0a015c5910056178a31cc5530c1500ae15986f10b221bb40ff852f044a085c11183a113ae00c401583590c721274372c50703821b9231ccb8d098618e2468c30b11a118e68cc9181224a408c7d3918921f211441ee854301ae09d431c46f1875249342c8860f05662e3437681e903fe14bc0f98225044612ac1d089d7059207741ac835d0c4a14ec25e9023233246248c08fa7231e03745f546ed85620a942c8860f1bba107430086070bf6145c3768215009e298a255c6f113aa12aa531c2f304611e363c6856113aa1e9a255c4ab14c5446e05e8e42a22705ec0808b1aa19f016409250cda60a304280cc17b022240624e9c23b13a5431611d8252a1874d5c16d50bd84960cc280cc08900713fe67fc90cd049a430a807c591083935068898d4121793c664289115200e094485f4e8181163c6272dce5b1d0209e27fdcffb2236406412790ce9ff73fec1258251201d3fee7fd824d2189270e186830b13854c2e1838a3ea60f4e040bd52979c86172234dc0450d35330e661929719cd3c661ad80389d5b09e40064ae19e32330a255cead09562b8296fc65124b24b7a93ac0bb24e94bde97b8a30a60b2ee41838b40a6070c2c19946a18d421782980d169232e192c8cd45df8bbe04e2570cad115ae128457052e78222080a96cd2d925cd4bfe90a8ae282af466c8cc9125230246241a8853d0b0a055a5dfcbbf25f70c2c5af52f986b24bba804d01720114bde69d823b17714bd61ea83ef1f414bce20e85150a2e4bc60888038a5df0b141638038a5db3c3431752eb817a02fc2e44bbfa2ca2efa973cb5706222b2a642cc85190d2a765d885b1175523ce4798be286072ee41818a9ca5cb0c2c1868aa694c7298c57f52e189422a9296fc61d16652dde1858b76a19345a48a7832f213d23c618388f09247248c4924887910e432296dcb4706222af296cc30d06162ad2081c103020a182a93fc61724fd4b5e8b28b4ca5a30c2c700449f88de127a51aca350622290224fc371093e4782479cbcd095223ca646c463080530be6178c8ca59b324449784a718654b2625292c8a50b00b494249fd93fa12a445f52c98962246a963c609078930be49584a7185d4b1627584fea57725b490a8b10a56f06a428352b3817a02ec19452b18382140a954c359077d4a9e0bc843ea53f08cc026822ca53b) (ReplayFast.packedGroup 6 0x17ec92d80c301820c8401782150f7620143f38891060e2d82048c0c301820ca203ec07d011e057417c407d811e022c043807d0112105c05485110e3e1eec44d880517261f9c17e83071ec23e3c7a48fb31f2e3d5411e823b047e036c2288351030e03e404d82dd0cc2102c11c809102b1144604780a9082e144412281650ff5144604780a9018a030c12285c902ca137c2c885dc82cb030c06285c9005e08540b28fd289bf030c06285c9111e22543d8888b0b460c347dd4245818a030c72882450b22171209bc13702ca222a17ec0891f2237dc7b241658a860592122c5130c46157c7f58ddc8153217c17e87cf1726022c04484df061616e437382c10c3e215c374822704361bc492d80a90f36188c11d87950f3241dc28882448de307a495e46e9810e3c62373c0870f6608ec803911504a242fc11391208b7305743b444df8f82137c0ae878089bf37cc44e42fd882e1f0c20b87ff0f4a0b040ae87630476201c17e44cb8442157a20bc0870f5a138a0aec0870f5904c60988f4a811f023c0ae885e85f3030c06084e30641076e2ff8e3282bb057406280c303b60bbc92d85ff0c4617242f0822505b1076e0ae801f016e01ec06280c303b6496c2b186230b923b1c8098d0883b7007c05b807b02ba00b44d684b9266616320aeced303b602dc00f82f9244e0bbc03d8e1f003e02dc03d85fd0c4600b40ae8d9313590be606180c1065602dc00f86331e960be42b1807a85f302dc016801f00f6404c25c812082bb17040ae41dba4b6494c05b802d003e0bbc03d84b9135905760ae81db1046159441641db8116076c451887b113240f443641db8aca222443a88810f26219a0aec88f10ee222c44a88690f262092047c08f03b605740b2c0c3018a1724061802f042a022c7c481651f1614f4445415d8a86213a09bcb93018600bc10a80c50b9204dc0ae81650a861ec444a83110fb105967c085851f1505767c785851f7504de061802f042a022c7d98f571f12400c17087b0811f023c06092471c6e217a096c16b037104ae24c83a4811f14ec0ed808b010e01f404486e9172604b4769871b011e3d0c7a88f5b1eae09dc22b83511eb2018c06e812a811f35145c9812d0a76021c0168089011e3d3c7b58f9505f209dc09b86e3266e4afc5588ae91efe05a4918413781163f5c1a884510769023e0c686230a76022c018801f0112115c0478f671f260be413b8137076a0ecc1a683c91f7e0e9483f8846826f022c7c980871e9a115c031807d0dc64c4c99b931b1562036c7be82231f35023e29d8087011216e437192bf026e023c7a282f901f2057209bc5b90dce132c91a8457031a02247ae80f9099a04dc0b2831109bd023e29d85b92626115c0c6806300fa022413b808f263603747b4412d8a76022c043807d01123d247d98f611f1e04b47aa808f1f6d04b60458fb3010e3d243118031003e04b493d907f074a1ff47d7843f08522022096c0c50de1023e0c380f906a2114426687130b72105c37186e7257e082c91a815d02b21044099823d047e023c048812c8dd33e1c452853b03b61eec0988805061a0bcc0458fb306a211447c780871e920b2c1da86e30dd211ec94d8dff1f0a086410e8f7910a2010c0ec81ec9f0f22943dd8f7b1e9620127bdc30d1f393d2e3ee84e282cb02247ae8f950b7205940ae46378ef2226411d87e483b74ce40ed86371da7031406084ea9bef0be47d8463781123d940458ed283b7188c92d8e3705de3e6429d80891eca3e4406180c1003e00bc7c381db1bfe1ad499b8df71ef6081412486369bef3e440ed80891eca021c7a580c30182093c31bc6371bed3e667c88087043a08647cc82611ef6092c3b45339a672213a99dc82f081621ba769ced310dd4ce606280c3005e172410a8fd39fa614fc7c35333818a030c18e85c89f933e440458fc91fa6161444d8e51111525ce2cb8972a65f111420693310eed4cb601b803505914cae2ca868ca64f07dc13142bf857e0b3a98ecd7d263a3cb2992c0f100994c461eb83e326214c8e320808704ca138a392c72509c54c8632085e2a6234c44789531d87ae3c4a98cc0e301c23aba955d2ab0ab54c5e25488caa62b072428053119e0a016c98041df84de077a911d2230fd54c3e21b83a68e3303743f584270e3114be071852ea61b109c22a5305809e18f2980c60f0c2218f2926c4a1095224e291bc10f0bb547fe2548926a3db248c49851898c3e0c443275181a1fa4174170916ca2ef0bac75c514f87ee48f21b3c36704f1443e081803883f307e42cc841c821f119c087510d874e12d41d15045830e05fc0c59044a04713646e740498092408a67fcead06b60032287c50d19fd0dbe18882c105f90c0e2cc83028033094400c80090d6a19e423d855303de143c1b78526980b165c2064b61a2c6150c8774b51980a2d441888ac696b708ec5ad840b16c1442e06b8072a0ff12dc9294d8b8ae2362a71fcbe11c7e33b2802d003221a47ac2a491fea007400c885853d221d400e2a1853f23d93fe6442877d03d61e7a7e7c28b0b891b360dd84c90d9936ee6dd8147028241627d3c1a90932141a7a0c40b1ff13c46019811e9da73f3c2668fc89d6b0bb49134e8786a211441d74e6f807a01c272dc62f1c4f186c5694dc3806e00d4164835c83c316140f04db789ba1a024d3cdb70a86)) (q (ReplayFast.packedGroup 6 0x24c0458087186e102c39481ad1fe112ae3a887450eaa1d2c3ac8c370e8110b6043859517cd0d46045808910ce1f5c39b8881064305440d6840b20d108f611d832682c700b400f811f1a7216444e6802b0116354419081630e421d143a587590e8208ec2059095047a1d4c0da8d550e8d08f60458d510e821d643a2823b0b2202dc00f823d00f61d247c983ef07d210b20b1c08b0112058c4fa87750ec2102c0a88dfb1765058e045808706a2105c04981630fc2102c6d58bb282c7054411d81631765105e3e4823b10510d4604483270f9205446f78bb2864f022c04380890126402c7f4840b02a21f82190c0870ea220743b580930136365c5d942dd83fa41ca15ec4b50a0d08f61c989e710c9023e165802d003e023c08f416581f60fea083c399020d023e5ff802b80562164047807d0ae215dc2b5884b02ca1cb440a880f0a263cbc1b68399064e202a047c02b011e06a403e802d003e0b7415e879d0ae215ac3cb87990a2607e43af83510f160a5411e42bd80560c8416782bd02b90c8603e802b064206a420b84ab09f61fb4416856b104a144c0fc8ded13e913ee03e840b0ffe22642b5888b066e144c14a81f90ee912ae03e87f710da15ac434851303f237b43b544178642105c16782bb0f65105e015885900fa00ac04780b70352189c061808b0ad6105c19b87fb0a2607e415b82f32295105e2e785ec8643007c016808f06a20b760d4807d0642105c2b8873710ea0b744114417805601f439d887b095e48543da4321818202dc0e98321010e16646624321818202dc19042dd895e13ea015c0c1016e00ac39281d285a312bc4b6423d866e1e2a015c08f082e0b744e6802b047a12ac14781a90a2216e4168875e8b73022c19b87f70ff21d8c3e187ff03d6319a255c0870d8d08f600f802f04790b76015808f003e00bc25582dd040912ae20b808f00fa189c17984aa85a30b443c5878906660c2c3d042d1859e0af416881eb0fad14463c782370f9112ae4e6802b082e023c0d485e10b3e12ac043826101161fdc3fc87ed0ffe1d8c3c581eb1e8112ae25587970f361e548a1878e8957021c13084ab0eea1dac4fa91430edd12ae6a084ab0496093c80a44ab89563fd220bc08f005a007c1a8c1c9023d00ae3928591018202dc0e689cd011e06a403e8627018a00ac2f18eb1051e37ac1b68393066e1cac3fb87ef064f12a4708408f818a030c06080310c26355420b808f0b220c9c7568642811f030405b8d55039a046c20b89cd06a201f428885b9106e206c41d808f186e1d922dcc417139a01f447687330e5e120c76f44179aaa030405b81cd023601f420b85110ae21cec4368b971079144639b8867172e20e226fc07d0ff215c44014417818202dc6aa81cd023601f420b872b0fee2e5c3f744179aaa030405b81cd02360d446a880c3056e06a403e808b010e137c349841689bf20f46f68764882f022c20b84df0e761ce4399872f052a08ec205911889bf12a46f68da4882f1c8c6358a2a86a301f43e58729172e1f4a0aec07d0fae15c43f2407d80fa057443742f982424064092423f804e021c018801f005e40620aec07d047e1d740ae82f91aaa404a17cc07d047e1d745ff807d02ba1f9c43e80c1016e022c0e982f906a20a3c154877d047643147fc82b10152227c417840b08e645021a8c07d0fce1e7c15e808706a23a2c1304351818202dc0ae832189c6074a17cc07d113508fe03e889b00fa1cf40ae887d035e030405b8169039e0be40438089081620bc11f906706421f9c11d877d0b362f9a190c1691a110be6045808920d208fe0a887e6847b0aac10241658116021c3a7407d80fa031401880fb00fa0314018923d05fa0c7425c928482bb01f4062803110be48f493d80fa811f0aac16e407d847e057406180c1005e08546aa832100fa1f9c3e187d905de1fa411e8b6080fb05746aa823f00fa01b40b28805011e1fea0b2c23f02ba01f4036832d05f2217c047c0c301820c840178215018a022c04482ef04622fb40fb816509d61724802808f220a133404d876a85f3030c060815d065a0c8411f802f042a01f403688910f620bbc183823105f207dc3b8823b111508fe0ae823f05fb0bbc6a242f9810e0d4211fc53b02ba01f404387e70f7608fc2ae8ecb05fa138c3be82f9100a0c1c44d823b06a3401c01e80d7011644c438b912e85fb021c0fb8129043a098211fc07d02ba1eec3f3853b0596030c060808b010e167c17e824910a607dc6a88805064209841338885060e0aac2cd889f113615cc20b8351047e451220bc08b010e4cec816435181ae00f4885866d08f607b486c871721b50bf63dd87e71a9a1df216ec08717dd091684c814120a108f6185830d0f450596842854320e105766848bff026206a43e787f52606218a09bc3dd1bc104c606180c1065604c2054c597197d026e3e9823b10d5023e047853f0a7a439a047d13f0a8643aa03ec08f018a030c03e809b0152089410f9073026d02a628980a903f2138a09bc5c50ab902a628980c301820c840fc80c3016e0adc8398223048a1eec4028f7b1149026e05482f9011e01f404d80c5018617240b281371f9102a6047859900fa026c06180c1010e3314155832102ca137c3fd409b810e02a42cc8cc503f208a404d40a9844a08a406180b709c60adc2c8841d0137) (q (ReplayFast.packedGroup 6 0x3660bf80d8904b06d4981420784f6081a03ec3d500f9151e07093c88313113c2a3401583120052411c4511b951cde1f78736903b166c72a46c188961b023a3c08b0e8d206e06b8e6e902b00f4885476b82f21daa407c5f90c0217042af846524963f3c006480b9dc6492c00646c7a4ba4b7a32fc05f1c290a5e22c82968c971f64966427d863211020f2c6c7046504b602b81e481b30364096420d84fa0832288c3cf0a2106460c8864b0cbd201e40381af036a2642403c8b111f1201631585e51b11200e2ca86fc8c6b364c2fe86348fff0abc0e283488ff7188c6ee82191b611fe62028685080502be0cc80ae8fef119c2e2414f8632053a3fac4b7143d1fbe685815113691fb68959027049a454a3f2c7e51a6216c469b47e58b4616a469746b59a6a34f42d08d3a848b09147ce446da14a417c0a08fac857f01fc02e80d71ba900660eb806104a2010c03f86b5003211ec23682bf03d9083622c85490419096604982588fc3324c25489308fb34b2448084a918351f5e91b85e28fa7221c8658c868f9f12643c9412b80b204aa3e5c0f503a51f2699686f28f8f424482581411f051f0e14382148f830bb43da47bb835a497a3dac2d90bfe0f0a3d9c4b7244d1ec622584788f5b01141bd8db7012d0a9e15383448f4b42dc86982e120911e8e2b9857118ad1e8660b8c2106e631623cfc2af06911e760d2831e800b112c002479b830206e23ccc5d90c851e5e1c88c048f2b01ac97c479380b239a41d2478f8de648f2369c0bd0da500ce0198037151a25cc1d2478b94ba1e2652a837714ad1afe02c86be8f030b5c58d477fa4f6188c362934b24b641fc177877982461dd64d6810102f51dc6215842923750ed622b83b48edf0c1c1888bc28edb08ec82a476b81da029602880a48ed322d40e8909e8ecb4b9455f476389b213e23a7c74f18a21d8c2ba856f1a351d8e6288d270a3e314494e4159808a03640b58b0b02b11cbe2ca872e8ec322341fe42ad8b2a0ab21cbc513072d1d7e0d683328ebb166c134475b86b609e23acc0351cf1128e25184a9095e321a3abc08b00d20a247464755a49a322a3a9c08b08be2d8a3a8c75120363ff412590108947333c2518c908dcf1b9c497419f833e499a373c6e724662472373c4a112350cbe03f826d049a4a0213ac275065d1a4e6dd86928dbf069427446a3889a064429c441185162daa11fc23f0dce0c3418888e68473012c36f4053889a037421384cd02b21a8c11c80530cfa104400480968ea31d4488e824f21a11d46128824d218d1b6e07386da8e9f2d2c3bf8c4918a51d2e2508bcc8e9301041f186cc8b3301041f185988d7709bc22583d50a86136c37c931325261aea3a3c461050a1ce2334c44b079619a231cc2810429081e17082068a9f153c2ab860a8a9b153431c42a1830a0a823a2c44f04fe4c6a3a1c14700e1003e00783ac8e83009403d473d8a6211da360c3cb0d811cee01a813c8dd71a5c37583b282b703d40ad44838ba6120a150c44d05411ce603280f301a509de041827726351cde01f86cd81c601ca26dc0e90ba611f21b3c45f06cd0cbe0418e068307136c37d416782ce0cbc0c186cc8e5f164c6c3472d99f63292395c4a9095e3262392c2c117011c8e2ca82ab264d1c865a88bad060e2cd238fcb2d17fa0c1c5d247138e262b141888b4e8e270c341858aac8de32d44186830b155d1ba698489c313a20c1c4ee46e7847e23c447e46c78b8608d211fc23f11c91a4e84f8f6f028a410a341d2d92199198696c86610616058c18692e08cc34b6c2508637958617b61888b4c8b7337447cf459981c61a0c2414511869a2aa227dcc791a39137e79f8f130a9239ea268c05b074d12ae06b8ba680ab0154307861106b64c3a241c42513ad10b6216853f0a863c5a216ce7f0a7a39aa20bd37908f10d4602a9300864f4c741ea83ef1ad10c86559800f05f3005c1d6423f91a2234a11ec48309a1058e185830d155505765808b7f060e2f5a04dcb8916220c1c5f2408f809e01ea03ec3d707963f1a016c3e123dd00ae1588234804f023c0138795004e057404d802b00fa021c016801f011208fc43685770ad6203c0b18868804f00ac016801f004e2ffc08f4027804e057404d802b00fa021c016801f01121f942bb856b0f8e1f640fe81639ea605ec1c98120804f026c047802b004e021c018801f005e058c11e879d20321d6a11ec16302ba023c015807d004e021c018802d003e00bc2bb856b047a0be211fc1fd02b908f60438089047a05ec3a1423d82361d243ab81fd07263d4a0b1c15d013601f4016801f02d2054408f81211aa2041c11f856b24be05bc0b1872f01261c8a0b1c107047a06bc1908d5502c50c866a887710eda144c7d390e2847f1de431b83271059041e2cb8106847b06b40b6415d813608f40ae807d109615c411f875b0e76355426f81ad06660c1c3da423f847a00ac11f423d8136023c03e879d0ae21e5a04dc02b17fe026a0b1c7ff0fee1fb411e87c2813700ac4e681631a12026c2168321251a1ffc3fb87ed0ff230dc3e14321a51a1d8a04dc02b139a058c684808b011210b4255809b13ea1dd43b5872306421d8204dc41701360d4220bc089103a1f24397841702a206b4833409b810e0224049809b09f61ce43f081ad02a23f9a04dc0870e66026c0d68fec89f7) (ReplayFast.packedGroup 6 0x17962f28303151904de09b87fd1bfa3ef246ed2f51f4a0f748bf48ab8d8a08d22f2cb89151a37ac1b685131e66189c01482dd0bca12c41f588bf122635cc45545e58b22176c2cf85e520e520965628b1d165a23744128aac90ff0c3443f4977958a25dc92a8b1c951b2eb42588a8c975b48542ba8b06974f12c43174ba582120caa443c1fd110d2e8690881e91ea60db44504b898fb24aea5b5cd4917412d9e476855a96cb02fc15b4b63850a08ca5b0c38b1e5d17960f485e496a32ef42bb8be0948b040c09045e5a4222a0431785e50b16291411d89be952b144c6d883591f9929861c984b50c01297e530856b14bd2986530856f152929de0fe85168c03009c3008a7707892d3e0f4860094ef121c2448038931302fc051403983fe07cc01c46059636433c1fe460187fa18141e24517804e0ff4206c5150a2e28ca1cecf0d1d62119c4c4412d80420e742068beb0c1e009c20786050c0217ec096498f8c9618ba49cd21114ed24de8f691968e971d2c5ed441d931e06b40d88938881b009c206841d073a223214bd08f23e647ec888915d228e482c822829690d33be42c9893710d12d3601382bd096a220443386a7057a178436985c8969747fc6444b439aba01242024b0b922e38b44a44929991612a44944ae99df2164c76b8868926f167c6d0491f926e128448f4ae3a19e26b42024ab19562178255cc6bd07fd2ace5f8902317d12ac660393210a9928ce08e8a32955f415c0a08fa495574adc1994aa9804e164c3ebc4ff0fae141a53ac05b14e92a364808575124d29ce275850294d7210c2834a5d893a484252bcfe519a1295611d9124949b11741ff4a41999a12bc4964a33822a00e2466ca9305a22332515c1cb0f3d27c614792ae93cf0c4408649dd909e30ca4ebd177251a26560cb926d039d213e4278ad3186a2d7c4238c26909f213c4ca487f866606a443f484f909e396c80b8c28909f213c0e48c350cb625b24dacc2709b230a2427cad30f8a1dbc42783231856046c1798ec1100626d2427c84f15a521fe9148500909f192c90a47a3814205ea044c7a3011230aa3d1c32515c6207c62187a318a91dbe4278ab9109e1dbc5a1484f909e0c1c97d8ae28b2b165443f49c38c3621ac31749b594b23a3c4f849a9835a37b24b9d22503c924ee071871685cb13341724429885224ec2138425203924ee8b9842b203d10a68109187085245d248ec26d21c90e8e6e183a2923708c411688fd81e601ea478d32d0f1d1ae615786b8811315c4618406580ca0222096c06502591f5e03287d68d4f0194353476180ca1d823a9c0650ea500ce032803291db019471042a780ca0a9a208c06508212236032888c8d73019435c410f80ca043a472c06525e523460328e8090e30194973485b80ca4bba42ac06524c921360328d64909301945b2484380ca21c2343c0650d0d1ace03286b28407019410140d380ca034a01cc065007120d603292129033396c61947c5986230ac61985710f89204e30986ce901b184c90b47f18b36028413347c5903e2b4a3d5d1e923be133484547a798463064620475d80ca4a22386c19302e60732372c389078904163b58179023e048c082926280d7019408b92f080cb01ac032870d05da2084032806b05e207a4386806500d6351442686e510ae21543b388488e631304201469d869a0dea2b0c34d0a6d032691a869c80cb019438682ef00d7216c03580c8865347548848543237103266e2880c818f0c1c85e920e817302843ae406580ca1cc2034c49d24290196032870c80cf1f1482c406580d2216c03287ab242a12a441a4065818e02e4032811b03990196034885b00ce0194349806b893a48543d540698fe2032406380b900d2019c032832900d6158c42187ab0e62074c0da87c7048a0b84821406b8192031c19487f100d601a42b087a710320c34468925b0c462d8440948d180d2019c8c0407d80fa3f7c6eb91f080fb312c03e8fd0916347548e08585226d22962e685d322c1228e6268d231cfa34da044c0891bc91e2e3c58a7306e229aa44fd04d14f5227644e902101d2405244ec0db01ba453244cc3a50742221e2cb8ddc86430d641fa80bf247900b61e7802c8027479c8fa83cb2405003e1908013001d1bae37581328b774284812816b2101060e44381830b75225622c83b28b77113c13985d10b751b9e224842708ee4de404c44a389461b9a448c3b91d95223e59e8c0d060e2ed2445c59b088922262d191ce910f113c2e8847c910b03d419e82b69103141c0cc84fe905b12c4496448381d20f8424146498102192234cc699105a261a43ec4d9186921ee032804b221d21de5168a311c02288a43acaf311b212a4587486fa40a173c8ad486d9a6a34f42b28d2a9047288c516856514391fae26083fa8fcb020c136931a8d6b1f9435a42e590460b943f548698bc61104077886890d740244978c33095a333a434c4411c3210f2433c0bf019e0732431c4610825217e43288598912047a429c61d1e550546526896702a22902428c55325d24ca2427d2fb16cd20162ba8804909711ac35781ee908f05449b1483d85560ea234cc699105b20b44c9831112dd20ee1e4807290730c341858a32906f4c2c524482d86160c1c4be4807a2ce45242e8916e8e3f201c5fa89a9035a24ea389c7130e3d20a630d86171621)))) (q (q (ReplayFast.packedGroup 6 0x251a2c7ccad09522532286c395073205442868b4d12da12740a883950a1a15e62bc856717ba1c4c5554579893a163c2b785788b1f2bec2548d9a8af32f4425488f68a1b0e544b6849d056217842cf906b09fd0e560a88f0d072a295c3174431965a159c59a4395873210244b6849d072a10761c98600872b25b40a8839509e210742b384310b6239b4559441d883a23dc2578bf2883b0c3420e8332872b05444b6839909e20e5428685670aef15dc1878a888aef0c3c466450d89e20e5428684af061e2a2a286c30f119d13c66cd84af163e159c58e4433a5d63a8a1d4c7550ace0ea2218c43123162fea218c9771a1a13c45fd44098c4e128c12b43a98e56247a1cad28d05d645dc0cb818300f2073a12bc15125d9060e15882350466170c143834082a30e640a88183004e0e5425a8256872b05440c1811b0732060c95d9041046e41043648b83061e186219bc395070a216a153cbcb060e2dd2149c5bd108509b63438254830705440c18399004e4aec24e8257a5fe29ac2de83bb1df9060e0c181cb8c4e128a0c1c1831bd641cc1b681e903fa25b445089388307060c0e5425585b2045c42d41cb92da18bc90a85e7165a2bc47738b0082db0ac475c816d0691071605e80bb017e071419582a683070e643138ea90946397490a8593081220940c18b0116462adc59d89d10942228411d836d21d21f420d6c3b907fd060e313861712da19841988e9b0c9d05460a882dd0396060c0d6899312c225f44d98df3130d06b60d681cb030625b424e82550d322aaa12ac99112ba25bc6a4897e835b060c4d081ad030609b44ba82d1114d06b60e5818312de262c90c88a8830706b40e5818304aa4aec24e809b155509560d6818312da12749728aaa8307072c1cc81ad09da14ec1e48337093a18a45548b4304ae2d645fe89eb18163c0c286823b04aa40342c580e90305095e0e583990526009c1d48e7304ae20ac15e883d0332219c353425784ae278219bc1cb1e010a4e54f8ac515922714286823b10d2162c55d859f01261e1c2f0426d93e209b212ccd9d11ad06b60e58259035a0cdc147826d116a0ccc183823f24322e6a136cebd1cd906b612c81cb0a76172c13681ad047e0a4c2578b22835b0ccc92a81ad11b50a4e11f84af02c509b6149826c866f4abc1988337060e06c45cd42938c5e25b42f48f3d0f7e2cb43de89d1156e2c8c148829304762e040d884f9228a064622d819084db25b47a38b2284b3072c1cc826d0862186c219857704b110c65668ac305a2234a136c431051e09b4219825924b245945ed4433847e48642f68bf88863102430d874b0c5d10265668ac31d122af21d4c8f911763524473426d958a271454f8ac90a1a08ec2c78255080e024c3328aba84b32d6456689eb0e4a302a12bcb471a922f4a0e5c151251a45dc0b6c19725fe0caa0a8c39902a239746f5836d20e607a41e4853b0b96147c2bc87070e12082c0e58a8104ae05b44b5895b150235244b2416d8732054472e8deb06da41cc0f483c90a76172c28f85790e0e1c2410581cb1502095c2c8816d0bc60a3c1d48a87255e26ea12bca3712c61e143c189b9147e024c30b84330862096412b80e9081610242fa826d1b9e1a8c32741cb82a236bc839416d8f5e05460e587db02a2259c4b19215093a186c44f887f12d505461cc81230fb6072c51c861b0c5e127444f82bd035205b40a88d61106e2aaa44fc8af151e293c44f8db4915f186c3178a8709e2292a0e5c7db0732048c0e58a38909f410431741cb8c3618bc0e590408fb70c3c3ed483d905641b42f047db8c322c1a0e5c2b1004e12d415e888125fe17840e585e48c333a544e445779d7a193a2b7c30d1555129692583fe875329a42f1828f04b10e661d4856b094a0e6461843a9875230b4252c577073215bc1d48b310fb6252a1ccc02707520e64252883d0b223c1c0fe900f0a2a213c30c8a330c4e263a427cadb121248542548a33183920f642784a587321c8c01384a5151a16440fe84b1822e2392252c4a50ade0ea425887d98c5e186c58444a587522ba21ccc4a507322962252c30f15a60e6625283a90c4e15d42b787d914be2a4401485750ade2a4441e856f12d227041cc8a6d012622bc1f283eb086522be2b7903e873315bc2ba839915211f662b785770752337c3ec862700522a323edc61b174d1f663ec883d15191f6625283a9151a0e643ec84b18ade0f9425883eb115e245c6b988c48fb30ea490a856f11be12c46f443998b220e6499744a58fb225c41d4856f0fb61294258892092e348541d48ee115b51f6e2b783a90fb640fc2b785770752485457d8b31242222840f4836d20c51f6e2b78575242a2c921d4c3a906062ef22f2c5bd01a50ea65c483a9023626f21d4c5e50752290c3ed8ad31c4e18bc24e8c3116a221fc4f989111352265a3edc5e50752189c5c480891eee270c56e89c715be25c456787db15ad290e5c485e50c4e0ea40448aad137b2edc2f292788fb7024c3ed840b15a90ea65de907303fa2ef42f28b891eee41cc0f483a913aa2a044de8a651a92290a1d4c6270052271c4b88acf04b20a3c1d44bbd8bca213e313884e976f1794569482d8b7a1782278cdb5061a13c419945e58bca15dc41685770bca36925d6d2750a051fbe3f78bb6955b009c53b926912270e343fec2c51465) (ReplayFast.packedGroup 6 0x2e123d7c60706d5146e28c851b146517a697e8a208227044c24e8eb50c95044e3d78c3305d6044c3d784c309ca17a43df87db8ae633623dfcc911b1e3362089c7af09860bac0898a2d14aa2ed23d7c2ed0f5e1efc6a285c1188a46841768d4510ae30ac2b28c2c8fb3242445e85d5120d1efe3df87ae8b4735642d085a319c51efe1768e3710ae17043df87d90ae615b466947d9a3422d4c3ebc5a119a51efe2e08c890ae643048d047bd96f208ec4ff47af9862323c71b885719be49cc66b479792b2345c0d789b68f0f08ec5014785a31a33b236fc0d126a503f60d280fd0dbd1e0e16c805703a91db63b389448eab329c3b38ca08e971c8466e472b994e380465944e58d6a1392390ce0119d11b1e5ef86c719cd1c266278d37114615b455685e91a5d04ae02c812b006a0482378c6b106d51b6e46e85ec8bd7464c7d283e922e90f1e24c83c684030f1c100856e891f0dd429385eb091d1b260d78b128d8f339442b8e3724c217fc63781e90d4733543b38cdc84cf021c13346a197b22f32332cafd15f62a949688b008cc32bdc57d8b0110a62bd2316cd211a3237c469245af93c22f545e8876d168d13962e0919a881b164427241078b5e041c20646298d62140a300c6011d0a23d45f84089877e0d8c1e240338c4e0222017c02f0065186e1e4861a800b037c0024515833a4ab2197c2831109062e28a8b6082ab01840aa40db81b60cba019c0230065059e0c286da81cb03940b340538316014a30dc3ef262118664948ce08c2f21c412a4601931a22b40da89a48bdb45ec8c183cb232517a6175851303fa438c2b7c0590d85044e15482eb03ee044c2b7457785d60aa42bb45bfa36e3ee41e891aa89170ee4245457980b20e9a2bbc1f7115621022b7c2350e1e2102265c593139a1f5a257c1f310c9128692081cf01e22ac4119448986ea0dcc5b4442f89fe219c05a441d8aee2bf21ccc49d0a0e128a1cac4cb07fd0b26034881e84070bac3048489090e1d720e5c069039507fe318862d0c363fdc25788d883e70e1451941cb905218b2096c8a510dd044e2cd842e80d30e64096856b040601a40898a61059207cc1cc82030226072c0348a6103fd07ce089839900d2080c53081f2839701a40898399025a080c2b58a6103960b2657d88df09521f620e5c39900d2080c0898a61039607ce3138874822704b42b58069022607cc57d8c81163d07ce034811303e6080c1ca81ff8c5e414c5d08af283e701a40898395073204b42b58203004e07cc58f88df03fa179c3cb8c6f15da224c56341f3822601a410183950397144c871836d11422bca089c12d0ad610743ec820307320e4c7a984a103961a8431f8513083a183c01381ff03e620d408982c90fc51076101841d073112862b78203825a15c458380698c3618bc09680690af20e641018069096a186c09685710942072c66a8cdb1c76284426b830d262a2f72250c12d0ae201a4101811b1706266c66d88471975080e0349215094204b2034c20300d20e622b7c5bf0731080e10185ec80d30e4c03486008a2f32cc5bf8bd71be62812101c3990406072c28b812d0c362984317849d0606189c4fe82b511e64adc6f645178732298428b42038732080c01385e724d2189c90a849d11e615bc3f04517825a15ac49492148407009c1c988650a2e045424382028aef32bc65b8a011a922dea1cbcd290ace34ca096c12d161a0e5c0968577023617a22fac1a5062d179e30382c5058e2134871425b84b62a622dfc39314ed15de096899d025a2c340968ced170a211c660442f83ee0aa413141cb8732072c217857714c2414c2fa8a6e885f15dc30c842f0aef15dc2b8812303960e64530830f160d15de1878616872f04b4166857683ff07fc1cb44a18ae22d2a166cc8f095224b20e5c1cb20a6213a0e5c1cb0bce15ac1cc8661094218a41c985bf05991986250839903960e4c28983fd03d2297430044a19bd2179c2b892711d41072e83c81cb1e290e561ca84a115e518a61c98e5d0b2e493c222845d07fe20749a445e7825a2a0c2f38de8885f04b454142cd859a25e458f8aed13962cbc2178b168c3315c453e441d893a1072217c40b085d185e0968b0c86ff4854470401b803613741bf42cda42a0aec24e8b4f059917d698b862e8bdb189c25192148bd30c3c54145798ae215e22f3c12d1481163e66f856719ad15e69388cc68aef04b46d2450da0a205147ce44f1871e1112096c595025910c62b3839c8813100c20283b9074d0ea66428650873b1bc4390431f861e236212bc567124d05465bc8af9194227fc6f98bce825b054412b8591073a04b2097c027075104b61cc831f04ae10242c88027025e04b4089888c875307f4472439591b612a457b42d1997a1364664425782a2095c218831f0752046c1688567061e2a4a168c5e71449095e18f83a902a20e6412b882b096a0ad426b839484af0ea412b831f02a213c408d85770ace0b4446284af14290b467478a8b05a2233a1d4c1510752163c12b43a9863e05441d4850d12da12742bc43958c4e0e54363450d90660ad21d4c151075225b2252c5930706129421e43958e26159c378431f82a20e5418f8591073b0e742ed431f872a0e64286882b096a22040a88b4d05620c7c2f045e79a3e3a3c54b450d82a21434976858f8b1e159c2e1cca50952)) (q (ReplayFast.packedGroup 6 0x21ec12a80790bce182411c836b080e11c403486b519ce4a6466c447180560bac16c81ad0c26180c2ff8607058a355443d825524b612742e0929108e109561dc88ba835b0bac11a802b05d60b646aa82a3035a046c12a873108d9227e270893690ff28b469b8bb5167a352469e47318bfe496c1dc8730835b0bac16c85ff24b60bac01581ad098215bc20241ad85d60a8c23682d9058a35540158a33066e06b243ec8b71172230c46089e711912026045808708522022438cb6d15d631b44fb8d4918e521a65688c25183e291c5ae47c18f82286a40ccb1d172a34345098a471a1d1f063e08b288f8b32841b88c6c8f8334a45b58d208f3f18fc0068cff10f9004600682f52186085c00844718d6a46821c6c38d167111b616c823107430b1410a438b873e228a123c6df248249f2120c17f03020904945824685db13347ec41df83be1f041f883e507d63f02089c2ed02260f441f191b085db46947d783d72345077e3e081df07ce0f7c7ef41df9f8e0fb48f240a9806a0e92015c2eb015200ac08b934b0f3e01ea054c38b10ae02a20d1c1a5256102a601581df01520e2c1d082ed023612fc0d181a7130207a40e485030f3a3514358875d08e2207c23641a385da26040d181c904aa0b6430486030c0e1a343e2817b087610e471b86f10a050e86015811707160e841768981266a072440c825b108305ec0ce930690330bb44c0933503920b64301868d04ba05ec3e2c19d15810e8601580a9023612fa1c5c7c501533ad4015884107420bac40c838b0152185a40cc84100b200ac08d83a510e227721d0c8410056046c325805907422062427c11b073d2106015811b0c9620643e0c8a10f820f841f18fe08f833f6c1f4920283bf1f04015884f0f8a210417681de909f3ad4015811b005600a43e0864b073e0bec40947c18f8200ac08d8841a52a12fa3e2c02b0236130a3e0c02b1d6a0bac01485eb8bd627723dfd1fb241616148a3402b85d600aa3b0c90d11fe11cc48246c9823a1d82089cfb107963ed2015c11300561efc15780f10691189e4bd8b210d922cf22bbc4e103ea47b49004471921a24243b3890683eb233449e84711229077e24c92268057044c2bb81df05b2138c30182c5176628cc0fa8389122600ac2ce438d9a7626c45d888471a0d07d6089838d03be0b6430483c5096e180c5d9811d0c0e15dc11a82b107fa189a0efc1df056207d41194213914a3e0a0fad17703e205b60b687c283bf15dc089821309c607d42bb84e302260e34109849903e2077c519859d06b62ecc0068fa721860cf41464213822615dc10983c509c6080a109c577071a044c08e84b703fa07c4109874f107a08245d986278c4e2072109c11303e20e3408e8d55146607f424b8577042608cc151884f063220746fa8bb28427085c10983490682070c1954627863201f43e245a390fe43f2250d33126e50e362bb8113071a0b6416284e3146612841c682d9022618241e2889f0989128624c835912261f04442438d82260e3494691770562214c9208197039e02dc10185e10b920b54250438d871a189c2d1886b03fa1d3c4208fe110d24aa46f34137826e242a1c6c1130c4e107c0f881cb071a355451983590b0230ca1c6c1130c4e355410183c483eb07d41c68a328d8f0d243b582608c4f13142d1c62702260cb42d186c6918b0c6403e486990d6170440f920c908321044628868908321ac42084e12411233623784751231231680484ac917b47b48ce48bb843e076a457c5fd06d522b62148c12915743e40a2904a806700cc48748a9915214fc2a19184915343cc29e90fe914f243448489110b52229a24fcc6918fe32d424f8d14914f23a446a91891221229687983d721ed228e03e89dc83070bb41a441138226060c9a5928c8307060c08982eb005522868f391e107de3f0a44fc2ed1041224e02c8a44910301641d241838226060c11393251269060e17581831d6a044c15881fd0466178444088858b022772440c55516a9060e08984c305da35140c1487f9c5e460c96091a08e1345ac82d82e121f51a8e658837118f9044e08982eb185e1a8c26187088d47044c1758c2f24b6351442b85ff05b207a435147098e124662351c6a3195e2e44682476d929e1db44a4470980d21c2243ec4450271044e08986270c96130c03482eb233121a68f388691fc10e861d0887186b21602437c035004a0482434c3e32405214e05e80cd039d213e28c855d1cb20daa3c7c55f0de6079c3c7428b85162e92420c9b5184e21f461c483d84661f663e18340826f1f64486407d826e01f2419c349132a0d023f1c7e307de0f7481b47e38fc60f5c81c48258ada15cc5928a171a3e35245ce481d8b3a3c7421f47fd84323f323f1d1f723d6161489e45eb8bd61f8c1f783e11f3d1f8e7d583e322f51efe08e807a8ebb23743f144ad999e12b449741df84060f141c481150ffa1d7200cc1d70032077a37ec5970df904b6096920d22be174490145a38f7e168c40e481f988a30c240ece37186231145698c3523122d7a3dfc4b71d69168e17692270b461efa3f1cfab23260f5c8c145a39c6e17041768e370fc649f492083b124b617fc16c93250932168a3f1ce3705da1b7c1d8925b0bfe0b640fd84990b4648ec5e347858f0a33323dfce3710ae15dc6768cdf19ae282c2d891450476) (q (ReplayFast.packedGroup 6 0x1c4412280fd0f0a15cc3894397887e276c36d433d85661b14079826086571dbc12288a6864b1dbc8b44317873a15a43894305873a1c4c2b485ec806700d409e886b098a1a4c01986e50aed0bae0fa91c485a3033405d82b68547085448d428783a227744358ffb2192277c506880513c90956389876f0dd215cc3a842479dee1242101d27f03e7284467341c59a6e311c69341c3988e14b47148a2f06ee329a0dbc3970ad615c468f41838b461e12035c2eb00d6059675c8935032e0ac49b285e0826316a4327412d8852316c5c88c6480d70bac035818300d604c40f88d55038a07f4175802b0386158c11283410692065c182821b03f60484080803503ee12840f48a2b0c261b7c195841126d205941b683f9074e0fd421a855d09fe147426b81030c2a07cc1a0830500d204b43b691990406362c12a412d80d2420c0db812d095238bc3aa41b7864a1fba0b2c28700d60bac09881c3044a0d046aa86df03e207140158563060a07ec0908035048e059424e8cef036e33aa123c287026207f403581f11aaa071417581c3044a0d0436f802b03f6048401a80fb07f61274123896d1a162e4465b428780d60bac09881c3044a0d041a48a2b1aaa1b7c20881f70056158c182821b094215740e58286852f49fc3284287a4960e3421f8cef19d6330c2c441c385d6070c1a08349032e0cac143823284ab19442e14203a4ba255a0f9c25510ed070e098806b1aaa00ac0e184ff054617d48238c8d1091070e09881fb00d607c46aa81c503fa0bac0e1802b0ac61894090861303e614742e086b50612040a0f9c02b0ac6189409086130a3a01a41048102838704c40358297005612740f88d55038a0bac2b182a31456411c0e180d307760ffc1b681cb092a32420e2c02b03e6080c432413180d600ac175861318de182430185ff0c0e0b1409884af0306291403b81c505d608d20e2c1c5052f0cf418b81a50a0601aa0f0c42918c10716175806b026200ac3098c6f0c0e182416284af0bfe180c0c18a4500ee0a8c4498a2b0686070c06981c5077611b20e2c3ff0055060e4c0933503920c5c0d2850282db34ec6418cb91c5a34aa035c16d03ee0bac271806b056224d475c8183038a1b7c20885e08307275c03540af847616c42c5406b85d6069c272811b022205b40fb84e303e201ac0b4854d015e0b540fe832d0c2613840c18a1f0946189416883410f861b7c951868b01621bcc6d4829702f213e48ae91fb2076482c0f0914689f30d1c2d19290852f138414b85a323310b4650f84a309c219820c1c2eb09ca046c0b681f709c607c4035854d015e07f40f4802b093a130492d8183107a0d042fe85fb0c2a06a41fc83f7060a0dac20385570d0e0b4466d84f90ece18aa343c68719a10b463288e0105a11a1e7008cf119360b4411e45578f0a13e4666454d8056139408d82eb1a8a184c0b681fb05aa35540888687094613040d388ed015e07dc27081cb10fe0d1c79a915d2412155c2e785fd241615341458067161d155e1dc835d20e9091e1239290880308cc2ab84008cc31e148cb44e585d602bc41941b79c0206da0b8c9b70f2e05c4641410d8cc2326c0868c9684ab1ad43f642478ae215ac4a18c9f172e33e2057cd5502da02bc343802b02360abc151822505d6069c1238a1f09460954349889e84ab06fc06983b70805091e175816d015e046c26081fd1a8a069c6aa8687042e13841238255062e0bec2d187091612159458342fb8f0a1c24586425585d605b408d84c109c207f46a2822503d2033c0df921d24fa067427285a30e221db412a83611c1d0956175925b09c217ec2fc85fd005609541c18bb302f610e41b542558272383a123c2eb02da00ac057811b0982496c2fc81a71aaa1a1c15782a3044a07f40fb8613048e034c32183b700564a942ce424785d613840df80fd117906de6808b91195503f67d590a302824172057c0af04aa0bac07e8d45048e03ea07ec16d015e355412a885505d607c451982250c26130425182fb2332154425184c124961384034838d068e1efa057c16d044a00ac201816d036e02bc07e90468b47168c31585651e46336a315c2d119c5168e2d18565198d168e1688d1289cb1e14388892c836f0bac0b681f11aaa095451984c124b618540158d45093a21540fb81fd01fe085c1128247243a0ffc1b682790b4613940d4833d0c5606dc40c872d092a1d8c64a41b78aca125464d8cad190a06da315c78509f2125464e44e5842e08940f484e523da383c3b644e58e2222a41688cad1722340a12ac16d044a355416a81fb0056184c01a812104060e1412a8a1f035b06b42004255805605b40fd803502420e146aa8203044a0b5430984b907fe06b61dc845d06ca1894008860a82eb0774305416d85d60b641628175056245dc0b6822c82eb09541758175035a02e4363434795c233ba0d6c2eb106505d61758255045a139408d82d90bfe496c25184c1035a0b143ec82eb0c260b6430185ff0c0e0b146aa887b0056496c1dc8ecb0516072c1a381751ff62832272c2eb04aa20ca238c751141a20a43154255805611c408d82eb05b206b430986030bfe181c1628d5510f6095492d84c10946466403484e488e30bac6aa802b035a01dc16c86c3066e18241e2802b05d60b642ff925b1aaa06b403b86c3066e184c3018607058a) (ReplayFast.packedGroup 6 0xe742b381b084570b1430385ff019a033c827821484030b6400884b9096a01ac01983f700f2069c24e81db045a0b4415b80d109d20c8c17582fb0d060e742b581b08067004424c82d9058a00cc05b80bd14660ffc11883b9042900ce24c8011096a01ac19182d9058a08041ff8231046a0a9410a83b9006628ca100c06b046208d414082b683c30f2c8d5409187aa0f3c8d2401181220acc00881c5a6962eb20d8c6310d0504ae4e78acb052a2cf2083c0cd05a20792048c011012201ac06080b7039a03145394091820e024403583230256215c0fe856f20c63d4c0e585c10d061ad432591ce8257024443781071102489c0954137a37a44cc2c291ce825b32c45c08b7c825727740ef8107812201ac24e8107025207dc10086030d8615bc01280510256219c4068279039604b417e83bf115a0c8c0ba8112825707dc36180250ade0e6c03584c305fa069c1df86db0361041e09b8091020e215c095806b0da60bf44338323259e1e7c30981c50d9e25ca0e2c06b05fa219c1d892cf0db6304c09c8428826f024408388570256041c17e81c515d2041c17e81a710ae01ac19181e10ede091409b41e1820e0bf40d38857012201ac19181e1048a24ac493822b03d22082115d13b19ee24820f0c857034e01ac12a415d82ba2ddc96d41c5820e0bf40d3885700d60244191925b0bfe0b640f481fb024200d41df83bd064609542df8245124e15a4585892083630c8c19541758e260e7418b850b0a4e20c41ba848915ca0c1c5e2413b8d06047635a916e820f130c048c09103ee041c3da8091020e04a4304811d078a1e542508884820f0244094860300d600440fb84b70932041c0d48867101a1dac13081cb02720a3c3418115066a23ea08ac42902ea2662083c06b096e069c19181cb0d0604ea048c091002201ac21780110a0e024600884b700d60c8c24c809110ce1b4c967879f03961a0c0838cf303fa3d4c91282d9074208aa083c1cb13ba044c18c843f03c1024624c8011096e01ac191809103961a0c2f5820f19e502460088499092e047408a809103fa041c7a9888d05b2216c0a5c50313061bc2048c011034e12dc03589dd012207a40e58323071a33ac3ed813b188e1c4a048c011096e277424c811d05b2024442d413b848a24ba048c1cb0db60d8411a8f1f103a11040f0401180d6004405b8091056600ce5c980c5018207442738033048a1c445f687d5171e1fa2019c7270e6a1cfc39489e70e65004603581cb002204a42ff803302760f0c0a5413b897e00ce008812903ee17fc19e839b058a01ac0e88a33027612841e18609006504ee008812903ee0cf41cd806b06460b1c24c813d0886138409d91ed047e47148d483e31f6d04ee1e3812900d60b1c09e844303a2138421a4011802204ec03581cb244e052e44b832322d24b643b4413b897e0046008922700d60c8c0e581d1022a052c9a4927702761a4c11f88c7116623bc49f88fb12a208ec0d890928297047408a806b0296004491383230396074430981c503e207f416a8855106a277437282a3027a05c434991670566089405f85e122da1e7c97583eb07aa152c8d941c5823a01ac008922706460b640e2860910b6128415980f30dca0a1a151c1cb04b323bc47182c10155071608e811500d60c8c0e581d105b2182415c85ff10b6496c37280ab02e21a4c9d08d6f173233d45fb87bb135502ae0e5823f118e23bc5c08950802307140f881fb146600d40a5806b093200449a480ab24ee164c09d843d0886492c36d4011838a0b540f881fb146600d441a806b0646052c30980110566089410d80bf0bc21e7c975851b09ca1e3a008c499248a0b5401a81fd03e201ac19181d10c2604f422186db06c20d94008860b09c213941d880d1042a095412291ed20661c2412c4255847e0c5c07e41c585b217fc92d84c482eb2dcc63287bb1791052e035825503d207c40fe81fb106a28cc01a81750566086c05d813b05461b940a592270389052e19181cb083e27740a5886b00ce189a151c175056609540f881fb1466086c0fe806b054507160e589dd0e9e464c63481c4854702ec08580bf03d2126415184e524860ec419182eb060a1dba151c03506462d9c27482a305d745b40c1916a85470e243b7417584aa07c4519817503e207ec41a81fd00d60c8c0e8873b0d2608fc0a5841f026e0bac1e2417580d609540fe81f103f60a8c2218613093205d42fc84e50c86167436d839713120ec2272c623098905d624c825505aa01ac0fe81f103f60a8c2218a33106a07a4191861302ea0e2410786f30db50e26389839d062e28ba0bac6130a3605d2151c73b1465095603583230396074416c811d0bfe0b1412a838909ca0acc07980bd05461b14035841f10d63fec86489e889cb069c34944a18c12244c1e243898786052a175c38903ea1384250414b847e072c46388b312aa24fc47d81b10295095616c811509320bac15986c904a905c637492d902e1095608586c501761c2c035832301e6490c12a846c894347b48e2446d900e1e148b5425583a21a6412a87850b750bae24c82d9058a045451986c900d6069c22182eb1e3e08d2221c32303a20ef63b7824512010bae11a806b034e126408e86db05d60ec40688b6485d70b4424c832303a21b6c1b083bd103a110c2748435047e47b417544358646))))) (q (q (q (ReplayFast.packedGroup 6 0x2cac0558a1c82e305c417e85c0862f0bec642865282e301ac19181cb0d06004408d84c102e1042603b8109062e3bbc2fc925a862f00440358077011609b40e5835b02361a0c08487eb0b260c8c26388971dd22eca084c01100d6022c136803508c21714085810905120c5c4078bb2862f499c21c8e6480ef167c035832300223bcc03b922724b617f42ff85fb0c4604a416c81a703e207ec088811b097e4bac183836b07f2026c18b82450b6e4a5a18bc8eb117e185427091ed0c9e44d411d8952860f09b40f380c30b910c1601f893a84c32e6c5fc8307164508ae05e80bf0b8d07e6427831680ef01dc391806b00220cac08d80770252128c30381f7064607e41b88403045609840bc90c9057b072c5f1422b917628f415e407780d60044195811b1de608ac0248077044a072c34184a303430c8c1bf9155206209348994077845601ac008832b06463bcc03b836d0092046c1c6821f0396069c2518067066901de0358011065601dc1fd81a0845701ac008832b00ee100c0d0c11b112e00a4182839f002501de03580110656046c7798371080601dc024807907f60db41c4838d03d207f410d83a706be128c0358323072e08ac8de91c3239a0684818422b84560cda1cbc06b0022046c191855f034e1854033862f06690e3603580110236128c7fd837e87130a1415b437f86461ba48de91c32062109c4fa437180d60044195811b112e0c142c0810b05650cde2968712866b125457f432b8022046c2604325a15204a217dc5171601026e17d809a862f0fec00989dc860b0c8c19242fb8eca0c449728b4885d732dc7208cb28027004c78482eb23ca0f4c8ed402d987630fc6218ad91be22f02009c013005a47841ea91d885d70f7c1e691f085a330746108c25177637c456842cb9f6e46d41eb91c4825b12f444b84e1068e472a095c12b025a328a140c495050232e2163c1cb0d06028a0f6c1cb25ee01fc341832305960b6486b82b90a46010c12781d900661dec4e781ed0c3e1abc2f8848508d50a5e3958cae850f072c35a8683050e49ac69d8cb90362143c6414231846a18e4118417582ea1dba143c1cb0d6a34d46018e6d166508fe1a384e1226a0a5c97b40a397462cac69182c10145080e8d391330d4604ac3de812d86e20dd4638412b86e60dd462d41158efa08ec3f340ab9a92348a051cba317022872019c12d1405004600880a30ac600cc0e588ef11c625644598847126500ce00880a30066158c05581f70ade1b0c028888b00ee21bc035832303961a0c0d3824510ce106c08a40ab814602ac03581cb0d0633bc93f86510502135c2cf85e10a060a3c0d4833517c502ae01980ab03d207f4095892f04060b345a58d830fc1080e1bf881724dd08068a4916d21de459c35d916283ff080c675412b815607f40d3806b006607a40ff8323040206b4112821b025623cc8288143066504ae191806722aa4aec0954201802200cc03580ab03d207f40ff849d04024aec10d83f719de0a042cf855d19d63804670420180d602ac0f481fd006607fc191849d25760804369922519d608fc6778281a4fe193a11fc59f100d07fe389868303fe23cc43a830d0fc107fe40b8e3e836f072c08ec5c1023906c60db886c835b14348b440ab80d606b416c82b9015506b6035801100661b0c03b81b105b2181c2b790e30646069c0d6824483631b4c9128234835b1c4c341823504620a0491280fd0ae238fa051c06b035a028c0fb88eb047e0c8c0e884e123da21f4856913504761c7a051c287036206b401981f700d60c8c0fd81d1034e07fc92d84330c2a028c1638245044a17842cf864f116a425c7f79093049a283a163d227093a057404d849125ca1a820ffc1fd00d60c8c27081ff05d50af68cc8183232d04360868cac854b14a40c182958ca2496414a42a38c3e0a5630e8b08850f0bf40d841ff813607fc3b28311061a4b5a0ffce3f0eca36d47f98bde836306c4035803303fe08fc19181708403091416a878283ff06b4035832303a200cc0d881a70d26128c112821b2192019c55f41ad8066004416c856f035a1b0a0d8c033098106b603b860721c601ac19185ff03a2069c0d6869323ae08fc25190dd234e42ac8e685250c0106b62ff925b098105c625191688067004401981f103f605c40d880c5018212d403581ad00f2073437641b1906a12ba0d6c56305aa12d40d881ac82e30044019820100d607c40fd922703fe009c0b841ff906a07fa0b8c32302e1095689b9157049a40d2115c71308621a0a0d6c613146620d41c281ac840301ac00884b9064613840e58683068e45aa0ffca33070a0f12019c2d9058a1824008806b006612bc0d8c0b70182073415e403380220b64019806b0bfe475c19192c7066e009c0b8d16d03fe1a0a019c2d90c0e004425a84b90932069c87180330e4601ac0e883230c0620340e58683125e09148b6870f07ee05c410f826082e3072c0ed85c1040100ce0358011096a12e424c832305b20b14303860900664d241fb81b1248a08ac10f85e1051208542de81cb02e245b40138a3302720daa115c2d90c0601ac30981db045a1e6419181cb02e245b4100c8a919c106c6008803307ee01e49a4806b096a126425c849d05b20b1430385ff0c12080410f822b03621d5c1b58471004e28ca0d8c4e10646156423687130d06) (ReplayFast.packedGroup 6 0x89410f8361050e0da44d38183014504de19180ab014e04dc05181710306142c0c583770a4e44b4295902903d207b20c5cbc915de27ec6f98c7c826f46b489c8c7924d64bda086c1cb023600d41dc889106e2157416c821b094604f42608136805300b4391806b002200b40c5802913ba01dc0e58683064604341b6835b06b20d7c0d680ab03c2028c6bd818283c347542b481c383062eaa0dbd1d523720f747dd41ad806a1574765855905b2139410d84ad027a04de0d6813712a1062e08d8e48821b01ac0e583230236103472489dd0d0602ac44b84bd234e04348994183944634bc69a8d49166505c66588cab0b6232e2086c37503e5028e54e8bb8805b01dc0358011005a028c0b6818b02e20db408d8383021a0a5c0db881f03f215cc2b48d2d14422ea45988d491a6504361ce8713021a15a43b7417180ee00b4008816d0316028c0358175030605c40dbc1e10f8105c60358077005a004401b816d03160c8c0ba80a3036e060c0e586b5054a04241db817103d20b440e1922685a322c45178cdc854b062c27082d1236a47448d4853d0a4a14841528ce285a31e1431585a10e41060e0c5832323aa060c27091d2836f01ac191818b02da06dc3e081e122dd06de08d816d00d60c8c168881f036e0dd48d5912d0ad215cc2f48d2c85a301ac14bc32322dd07e640f81b70fa6123a0f9ccb10f0e2df20f0c7d717f618b459341b1836230820dbc2eb195238120d8c86913dd05b60fb87f0821b1c4c6bb839c814700b403b80110a32028c1c183b903f2391c1b840a380ee00b4443801100d6072c19182fd13ba1a0c051810906b218ec08d8897097a21fc05585732399028e2ae8ecb05b2085c25684c522aa473c8e685cf19d500b601b806b064604340b6802d02ea028c0fb8171036d028e086835906ca438c0b6802d00d6004403b8109076e05d419180a30f82206443884730362070c2028049234a1dc481741b1916228642eb40a380d60c8c086836506b2438c01b816d005a004403b8109076e05d408d81cb0362028c0b881e90386475c30a831703c20ddc62f856518ea284463d41e1852e16bc20e82fb216a19920e1c3f7020e13a40c191bf238a474c7db91a90b9a16620b8c17105b106c603581cb0236042419191ab2382475435a81b123ae17fc16c81e9038506c61fb8231238e07a42128e2882eb01ac04d41718bfe08c41fb91d6805b05b4086836506b2438c008811b00d6042401b807702e200b40fb833c805b0c8c016817503621f042b688251a3106c62b9856918ee1e84688846f234905d68d591d511621f147758e0505d505c6035817482db04341b2835921c6004408d806b06460ee40e5817113ba225c25e816c82e30ee40b8416d8d06127c8e1410d806e01dc00881e1021a05b40f981b1025207dc2ff823107f2475a0d8c1e1002201dc086816d03e600d401b8031109a0db40d8806b06460b448eb85ff05b207a404d8403044a0c5c3e08cd511621f5c8e485d322b10c5e59f874b19c90b460f0810d002201dc0b681f306da046c035832303620034309849d013642a41ae8615092a0c5c1d482ea83e700d401b8031109a046c03581cb06461a0c35a80a303ee08c41fc833682db00d401b81e100620434426835f0022046c03581cb00ee391c44885590d0604a416c861510fe07a40f9816c821b004408d81b100ee08fc16c81fd03f20b44086832523ad043600881b1047e0b64035812900ee07e408d81fd05a207a424e809b021a1b841b541518a7e14f4881410d8902124408681510ece10720fcc519115e15620f0c06b064606c40068011039601dc1bf81f90236215c34186b503c107e6008884f03f10e3605e81e486ff184c7658801025248ba0fcc1b100ee004408d823f05b207f40fc82d1097e0f0c192c5fd0bf60daa0fcc5191c8e07e2168c06b03961ad43418323047e46b409484fb10fe44e470092f6847f18243d7402d8646207c11f91c9235a44e4168802d1dd610945ad89ec83c3131c44b91ce836306c419281e0841b0da41068525234614dc8804369a35a14948704287a3aa46dc86f8537220d07861ad807706d206c4723828707fe215c01a813d03c20042106d0b921b21e94106428780ee0da40d88e4710ae00441ad811b00d60a1a19ec33d04610a1e2038323047e026c048423f8ede0c8c40f82d1005a4a648d68377182906c6008835b02360da4203806b039601dc1918683047e438c1b886b5050e46b48ea81f709f606c48708e930a4a348a1b8c35b02360da42ae88910ab20b64260821b042e100219bc4a3239d0a1e0e580a38d060a1c05141e189c201ac19181690092026c0f08183236a47148d491d3206614f42e6842b18ed078627091d5236e471c8d5903523a24194031845900fe037434d862b0f0a063c33b85ad0a7102460f0809123460f848d841e1a36e07848e34335a06a471c21591aa847f046c87181f9897a07e203bc01100d601dc096d01304d901de03b8465006e161c096823f244e496c31192eb0b9208e45b1423f8e4601ac0e583230d0608fa096c077006e161c008812d08ca0cd41dc921d04660fdc913433588ca0ec40b8c11b097e107a096c01100ee046c03583230396170434183b902590426045836104d901de035832300ee0424006881302e10cae8d991c307aa4732055cba31a56)) (q (ReplayFast.packedGroup 6 0x7d43b040298ae2163a008c09f00d60044177807700ce07f40e58683201e14242c882dd20c60c8c0148ae91aba02ac0518a31136e4bdc6418093200d028e06180a3018a1d7c4d880af135d03163af895e81472ad40518e6c818723bc46388e30e4a2542055c1cb13d2300c6048c11015e2d5a014c1fd0962045c097808700521df204fc59500ed019e035801100ce0bbc0e5868280cf01dc2ca81cb00220bbc677801105de072c04f806b064601dc061806702d203142c980ab15de1edc55a87b91656273c59c8333035606cc11d8331228a2e043e882910b660b0c20592b513a502ae03b801105de072c061809f0b96031c66c8333035606cc160861f0662193c328827308b60b9c174836f010609d40559280818f004417781cb170d03165d9820f0452178a033c0c3013e004417781cb00ce1d7c4bd40678186027c00882ef039601ac033875f13621c944af40c380220bbc0e5806b04b102d613081630c6d02ae285861f0c9e0b9c063853f0a51027e035801105de0af2048c56b0b1d01de00882ef039633bc035801105de072c34181fe80cf2614477875f16ad014e1668cea806705047d740318986077a016cb550bb500a667e9136803f007c188830d1689007e551830b157500460358613003e072c191803100221b3c2fc925b0d06083c11287768023007c019803103f600b401485630c4a07f4008811b00d6184c0e5868303e20c8c08882d500ce08942f185e10c7e0c1c029835d07f61274341824714b5019e107805307fe0d74886840280a71bcc0f39126805b0044088801f0066046c014803103f607f40fb809f005a13fc20480b5044a20b2016c0110c2600a400f806b064600c40fb80330222027c0bc92ff0396158c34181fb03fa014c112820f0f3200b474b8359221900b601882d50022044408d83ff091600b2029c1370bc2009c149402d80d6004401486130396158c341832307fe083c1dc854b005a09b2019c06b0052004401881fd03ee07ec0d3806700661ecc92d809b02220e7c2fd85fd00ee489c0f8832302d2030c02981e70782105404880ab1201014e04d839f093a0c8c0a584fd0e0a03140298139118a118461d8c3d188616c48b740c5873e026c19180c500a745b48b5842900a6304c1f483ef234903161cf88c5182644a460d40338646072c0194067806207f40fb801100d60c8c0e582fd00671a0c08d8066806301ac19180110052184c00f81cb05b2046c08886030bfe0b146fc86cf19e6496c3418067006210cc118810703960c8c34180670572027c163803303823bdc0624107802200a400f806b0c26072c19182d90c061b3c67985ff24b61a0c08d8df900ce00c41628111022e09b4183802c818b0f240d38107018a0db424940c5818a08fa083c3b704724b12062c34b06c204e40688461042a083414340318c26180c6fc81110236027c97f85ff24b6045c0bc81c1038e00c413683a7004e0cd4417403180621794448409f8a0649d40cf8d8680cf0e7c4ee84c30c96080a00fc067005201ac19181cb0b82007c2b1813a803f004404f826d003e21e408d80c5016e01ac0e5832300ce0f04159810710ae1a341d2809b021205b4089880882131a542ce41078d060c8c08e409f80d6072c014809f0ac61a0c19180670239027e014810b10ae00d4035832300ce004408d80c3025a04a404d820f0d1a1674913925b020e17f42fd9267013e043408483590d6210fc0bc8502821b00d4933849d0b3a04f401885c1064605a40b8810d06da0d6c21d817b09fa11a4069826b02ea06c4708890282eb1c6c0db82cb08b624ac02982bf0fc504361b5807d080e242c086890882e317040b4916d048a05e427e916b22de207c048835b00a60fbc1ee91b0825b42a408540539f663d547b08fb51e9203e4029410d9d262442085c0670b8201ac0e583230275030e0e282b2815709140bc8113115901de12d80a700920e32033c06b05fa004406180110156046c0d3806b06460bf430981cb0d06042c1d583630772202c32584c30a96153c0338076821701ac055812900220b64085802905fa200408d81cb0d06043419184ed0c2604b410d8200826f0954506412d841e4a94917410b842e15740858388821b0c8c4ee864b09860caa055c2fd002201ac05580c384da031406181cb0b8a00b2055c2fd002201ac08d810d0772192c26180aa821b004408d803105fa01ac76581db0512072c0858e590d0608fc08685e7110e0c0c32584c3056e2e340d0410d9d96076c1448e59047e0db400887f700520bf408582d5004a043415983f909fd043608d806b03961a0c085859f046a0e240b6838b0812127414040ab8646026c8b440778646072c3418b39167a22245a04029802201ac014812c805b009c045832311361a0c4584029805a1c8c0168029021a004403b811b00d60c8c0ba80ab1df2489c92d849d0c2a188c8b7813702e244a46698cd51716336a0b8c17118ba16c4631417198ea27e45b78aed1a9231ea09bc3a905f504361c3840c81570044035832300ee00a40168175021a072c75180ab026e0db41ad835907062e340b880a30306142c293852b0a7a46bc897902b0b0a093c51441718646475489c91b925ee070c2a0864e826f00440358077005a00a40e5811b01560c8c0ba810d1d460f241a58025026e164c25285e1087a) (q (ReplayFast.packedGroup 6 0x4c4c44a4105a1e6037403f84ef020a1d1c87a84272445041687f88a90b9a0412093c0b1015a412c02f900101ba030c8488001140e43bc09381cd0f961c340b484fd20de43ec07c8148824f030c848805d21e202c45038499024e26040fb41278162030c84880ad2096000402e90f1140e43bc02f900101ba073c0b4817320de03e409390fb0293113406d412781ba220c879844b01b71bbc87240d581fe06f2058d0ed00ba43c48008001002208cc02790fd253e174c1fa90f300c6112c056904b01aa047c08080b081ab030c848805d21e20fd4879844b00c643f42e9900102e602c6837818701b64392056c0c3027e4242038c0dd082e025a02ec05d07c243f202ed00108560114058807101aa017404590f5069e0dec008848d250901761478f8300ba10ac02280dd01864244076874908aa19b433a924909da19e4298869b015a11e40b482490b960d54197817d21de09dc3c6825281ab02c47c1900109ba07ca038c0b11f0643b48008071085619ec0f380ac8163012c000807b200210ac02280dd21fa035411290b70a4a049c87f85cd01621be498986dd0a8a14441c0857f21e612a41fb90f8824f030c84890fd004e000403d80d501da400411290b70a4a0044036842b008a397c730810f21f6049c36e8e1d07020d3424690f307ee154457141278856037437c847709de0522076c44f089a43fc08790fa81ab43f4008900108560db406e80c32122000487685d301aa41bc0c980ed08f21bdc33c869b02d2073c42f812681db112c22480ed21e503562e9802708560374061909100020354241818908fe11e487a90ff09da111c226841121f643bc3a9885302d2005487240d58856011406e86f70cf2079c04c40c3800207c47c181a72096050c87c823903f2012c87990f121ee0d341e5844b0022039c87e81fd20de03e40b6900102d610ac0ed869b03f6030c06a84f30d0208f48768531090505b60d3904b03e23e0c0258001028643e40fc90f121ee08e4879834d0796004407381fd20de03e4040844b0302017c00d81ff01ab069c82581f11f0600040a190f903f243c487b823921e60d3487e8225216e387406a86d8803743f40008423014e09240b68225003642dc872837706f20764425401b844a42dc87280470a4a076400d41ff810205b687e90ed0ba624740b641fd8202047c092816902ee123480081fb88561eb20fcc3f9009e246c112929e83ef004409141f5802204920f9c675102907c603681a9034e1f1a0c2c05d030a11343f292492795076e215923f0d3503ae075817a8367112487a41679cbe39843214001a4ea000206ad2b90d8102c622781b2800713b49214001800243dc87d84f3212203c407a8232800343ec00090f30006400406a909101e2059c05890f482cf03c47c1803d21ee11340f8845521ee02fc211842b03e5035603f806321ee11340f880d5030a07d4063931b03b63e0c079816721d907d60fa8f8301e6247487641f5a1ee11340f880d5017e076c37c84770846109c21590f503e7104c87841db80da06a40f880bb2492076a0f0c4230825059e2e990fc800703bc0758232800343ec000800301db492c87a4071a4922052001d0f7089a07c405d80030df21bdc924820b0cf201c487680ef01ea03cc0f0900080e307c487b827121de01c480080ed21e220541908f8281db1dcc34d84cd02d21454837407183e203ac0768f830a8e4b4c3e3400383e243dc06a8477084e400407781f321d9000687b90fb089a07c4000900101d603bc07690ed03e63e0c02e909121ee11340f880d50dea000c32487c7251641ba001c05d0df21bd49248167000601c2000d0f721f611340f880d500fe0004825805f031e14e437a8477016f108c213841921e9000687b90fb089a07c406a80bf017a02dc000909101e2056c7c190ed007a01cc33a853103e7136c87e40b19f0600f487b844d03e24c32000c07f21ee43ec22681f103e6059c02e80011f0603cc87681f521ea079c05841f580ba3e0c03c831883e707c487b80d5017e19ac37a84770856109c87890f50f520c6487c83f51f0600f43a141f1a1ee02fc1e481f121f20f7c1e990f10d1e43ca0f8d0f7017e07c487e83e10f5243c20f8d0f721e60f5487e41ed87e243f20f4c4ab03cf093487241e19f06076e40d92870f8d04c61868130838b188c26141c384820a320dec499219d06de04f84fe8047008c78841b38b9a11e20d8c1cb167906b628986230ff906ae0d681aa835f06bc92f41ad861e2b4a0d5c01114b106862b2837c833f3e8c7d484cd1ebd064600882f283170c8c006418391e248f20bac60f037905c61e587b082db03a494085b50492108c0244163a5964ae422b82f91c1502a62db822b1c86171a010c021015105661d883bf017e1d0208ac1151135052e24e82b5094504f622e92a9087904ee4688440826f0dd4533405780ae0812097c08704c9033606680cf0b9104b642c92628257303c9e44129949a10f208ed2a10685045e2fc8702822703fc88f4111a36e1524883410d871e20ac25a88650a0e0d9c967843e8217015c344811e821300445434107802228e2082c27f0321031e07382a0818b014408240c382fe0562058c0dd0dcd02be0e48d868157183c4ec40a3855202c2049c0931405027e64687f880ef04ac3d3406b99d633642b28ce080cf) (ReplayFast.packedGroup 6 0x2142248425243d000600280170002412c09f850680030004878801721f2003c1f290fc801f006c837801721f2003c00284ed00ba199c34b8533096612340fb401b8196006c00b85050009006e0078e22800343dc0008067091a43cc00b90f907a6112c00284ed00ba06ac259856307261bfc87e92b901620eca000c0590002048487b80a52002006c05b805d002e43e41f6881b0cea14c433884c901ae003c00284ed08ee113422490fb21ea058404581e920de43b406c80ed2121029600b90f900ba43dc0528f8301c60fb409580ac814b0164000814c80370164007800509da017400080f701fe0404825906f030e006c80080a521ee029c09986970a6202b403d8f82815b003c87b8001014a005c87c800509da038c1f680ac814f01741e483f51f06038c0b1401b81fe412c080906f00ba006c1e483f51f061a4440d401b81fe412c080906f030e03dc00b90f9000a13b402e813325c648d4354867101b242449a58f8303da206a00bc0c10186029c00b90f100b212641ac863d02ae165c13e4017a1ee029c0608001000a003c00b8f830036112406d40c3800a000400780a51e76030406184b50932053a061c001001e029479d8e61101a048a060c001000a003c00b8f8309da43cc05390f70426112c071801b21e21264061842308ee030437c40c3803643c4071800f000a13b402e80010e3a055c800835b103643d433a84270e79029e00284b500cf003c0fb401b801e0014276805d020a14bc6078620802f0acc25a81f6801f0014276805d000205a4007900100a205e40bb909120de02040bf801721e243dc07381b90d5249242978f8300ce43e411c80c3024e43cc8258063069a112c07c801a80cf0014007900102f2196a00bc00f200205e4848817720de05fc0b4800509da017487b80e703721aa49248067002e3e0c10993ca802f43dc03390f30896003c800817921220014276805d02d2039c00081f921f214141e98017014d019e007900100a200040338121829a3e0a033c00f200205e4848817720de05fc00284ed00ba05a487b80e703721aa49248067279502b62118437036611da033d0f707de43f2007c00f024243c40b480051f0613b487b90fd007a035c02e83ef00ce206c21184270cea43d4298841310c6111c87f85cd08f9003e09090f102d2001402e800103f243e40a590f702ce42440b9934b20de0f241fa90fd21e6009c225813f2096061c07c800f24721bac1358719115202b44214167800a0484878800103f24ada00bc1810f36005c352414d87ea01ea090c1210297037487b4127856612d406441218242069c825412182d2048433e869b21ed04860b4800509da017491a84c90cce1e6c83781732121019e40d80d70da9001600290f902ce049c87b814b09ea42440a690fb0332019c00081210805059e87b814b000a43e427a9091029a43ec231922a802f4ae496583ad002e04ca0b1c423086e43d422486aa829b001487c90f709de052e02e8924824313dc0e98a1f0295032607f804b03e903067c1805d0cb1001687b81270792019c02e8001018242440028f83047243cc0088123135a05a407f904b0192138487d401b81ce01743cd81db0d5a4004298801b08ed032607384f302c61a943cd4005800a0322082c001084610ac0529000800b017400290f10a5e19c4264866b2596424407381690dae40040bb906f02fe06e427990fb274a199c8254005a1220014825801101a9001609383f321e60fe40028f828193019c0fb40c1a1ee049c1e4806700ba000406090f100b20fe41f98f8321e604140a6812103aa43ec07b904b0192382a082d0fd004e43dc7c180e321e601740b48179200200f440d866b0cda19e404b8b37084643d41ad86bd0c2e03548258163177e43ea060c1270792019c00080c11f0608e487990fd00220d34225812302d205e4800804508561a6c03881050cf619a436e81a081830174000852f0cd64b2c0b381cf032a064c060904a82cf01740b481790dae40020a4c72f0d19049e09380670fa643e2093c4bf00cf43f4033805d244e043e034892e814f4e948254067814e019a082c34d0dc64c4c24d86f91c3a42dc11290ed01d2174c0b84067820a108c0334105a1ee126487880c3091a017400082b31f060104297866d09361a741bd90f3069e036e18c90f4818700041e583e321e608e47c140a7893a017425c892f12da24c2033c49921e243dc246805d0002019c879823906323e0c87a83e3008214bc212834f014d019e24c90f121ee0f2c03340a79b7e19b2033c05d0002398447f84c500ce10ac80080512656029a060c66720dd02c612b892e80bb017487b40ad88c243d202fc0690af9017602e80c321221dac967859b02cd017602e90f1015a0414067810f1f0622ac3d4900101864244082819320de066487d90f3021e084c056904b024e43d402e90f11f0622ac24c80f9032e43bc05880c101da033c02f80dd029205a406d414990de09e2087c0c3212204140cc90fb032641bc06780b100ba43c48008001009e089403d8011216e0f241fa90f3021e048c1c7841321ea049e21382e4821f010c06781690e321d6c87a4105815a412c058805d21e240040619091024e43e44558f83269643f41e483f5020a281c8774105a1e6009c076805f01ba01fc0c6810521f6043c87f88a90e8a)))) (q (q (ReplayFast.packedGroup 6 0x9447e401b805a00bc01b80050c1e17dc2f9860d0abe1d3c15580311ad23c2c11280d1003500c6002802f006e06ac1ea80311ae100b601b802c805f00dc02e4021806e0084016c21f043a357a010c087000a183c306864100ee08a4010802d0e9e3b62010c087004200140d5860f0c1a00bc3a7842d055633842ba8a16805f00bc03bc077006e01a46be4077810e00dc002860d0c82338403b813d02d5021e2fb85f30ab6021c76d4077806e0014307860d0c2201da043c641000a00dc307860d0c22087c10b8d811afa353c034808704fa01de1cf80771acd021e0348037000a0c646b6860f0c1a0d446b38d570a4a16146914037806e00143208319010e037413e40878c1e1844002839f01cd00de00281ab0c1a184401b8f1307b6021a01bc611000a06ac30683f107ba130c7874021800a06ac30785f70be618443098249004200dc1128ee5042e3f341df809081db0f942618d7481cf00140d5860d0c22192c2618eff07d23cda048c0ed0122371c6b44091879e0f746b3402181ce0084018c2291d9900860738021012200140d580311ae203be78583dd1e59039e0108091049200140d580d1064e00c600281ab0c1a18441a8803081a30014320804901a20c6406ec351087903461148ec5045200140d583d51db1024600281ab0c1e18443208dad0122368c1cf827d0882369c1ad83d7074a013c69f4091800a06ac1f08db28043023400281ab0c1e184432080210122006c13e839f01a2034c0b68d6681a70fa41f08d7081a3183c30880050c8202340108091003609f41cf81ab0c1a08a476183e507c2130c793401b8356183c30886411e160f841f78ef5003635a2048c021011a00140d5860f0c1a18443208f2d1e2609f41cf8f0507be021e2618f36804300140d583ab004201b41ee931c8043008402ecd7d005f08a476c4021811a00140d5860f0c2219041e783d51df635c400dc39f004200bc027813a800b006c00280271db1006e0028641004e021c1e4860d043a08a41118e7b1afa3a646d98267022a0b2402e40058c22184c0918091003608a405b83c90c1a1844320861302d203d46a580052516350c0a18d75020205dc26081bd1a7e11142768d6707fe35c406e8419089235b2002c01b0452087407a8d5300c202446a582231a9e02dc06883c90c1e17dc2f9860d0c22184c6a3817b1cd2034c0bf80ef1a86050c6ba84c109da039c6b8850309ae044c2af855b07e61acc6b38d630a4a0b8413d8af9162a001411e41138d6e35a4087c54302c9039e0738d7081eb024400d8223043a0f2407a8e091c1a034c6de810f01c63892087c1d70c1a1c0433592c3040e386c19c819081eb024400d80b7028e050406f816904460f2430686110c26034c6ef8dc109821c04276866d0ce219e426480f5020205dc0de8d851ba61a6c6ed40f581be05a43068db902fe06ec079c32d0321034e30886132516044a068c6110c2638ac0c48de32516034205bc60d01e9006e048860d003602dc07a86110c2605c40cd80d181fe04ca05bced90bee17cc10f8001016e3b142a1855f02c902de306861107ee0e64768401b8c1a3b6404880d1021e02dc079821f0002063467080d3003506360348ed8821f183408740d18122183406880b701eb072c49740d181a217dc2f9821f24a21ce205bd28702e102462fb85f301ea02dc76c818d00d2006c048853b07763b142af8edb042e087c2308e3d1abe3b341828ec8812303d405b860d031a3b64034801b088e0f2467080d30002085c10f8e3d1abe060415881d31d9a13b439b80e3181e02420c0c60f0c1a00a2069c5430a7e3b142328edc803717dc2f986b90d4e034c00d8180831b066476a81870382063205bc60d016d02463068ce10c1e024423e418d8c1a072c1a3417182e237320c4c141045235f20c3c6110c26048a068c5f70be6034400d41818c1a0a0c142817d8d061ad477841719abe050470b416f9e5a35f40d5931d0cfe0f8c782416d87de3bea0b5cd531ad215246c04161831e05820b3c165022304441944165802229fc167801114fe0aec584415185e20592088c151022104161108104818f4acc3cf401d803a031a0aac01d02a9058e00e8b7082c3007432b4157803a0a720a7c01d250504de3c48373026d05360a6824f04a23a0a0a6ce35049a38e20a5c3450cdd04ce88f812282571e0416b922082430fa40d54085810a454c2e99194810b17342e7914c810715a40d54081824206aa03fc43b02f604040de401d839600743e6807f0102020c180407f8fe6218418587cc803b021442e8a1f096e020403f8133003a05bc3a6401d943e12ec01584b70392029c095801d0d1904ce26a883e8257020c14c4085908a20fc042808109a62182093c3ff035503ae9a580eb00f504862c092a903bd01ae3ae81aa805300a403540918aca3362014c0290122334a08fc5e30ac649ec25d8229036d04162898623152a0ff2076cd7d1e260f4478240e18db606aa06ec0dd03b5036e00884b901b32c3c1878a84818712ec50f40c187ba06aa055c5910bc6298c05540b7867e0642055c591015502c60cb885309ee0792056c0490ee9029e3628774814b01440808177023d022e289840f0f521fea01bc037004a0812033c0e1048600fc32a405d8636205200dc0bd050a4aaa00bc3e30355003e1f781aa800b) (q (ReplayFast.packedGroup 6 0x1304768860d0c22128a003c0030c1e1844766800703563b641f083d51d864c1476240079db2001474f8ecd000e13b4001860f0c1a174c00e83f707f23b1476186bb0002086c71e852500d2349a00ec0051d3e3b342e98027000e000c306850709fe03c435983411d7e01a444740038006001e00293208007001c02a8003000a007498c8037006200bc3088613004a00fc7388e25163603fc6ed85a705be050416788ca807f183c30886130ba617447158e7b1e7e048c58d812b250a444c07f809d1bc63a646ec8141030a3bb43598f38800f0154002802f045e001430786110c82184c091812b02f20992001c005005e08cc003860d0c262a0c002801d263200dc018802f000609bc337832d053e06c436592490e022752001c005263239c43378e0d000a0cb41a29323007e01cc339867525ba14c414f8647026a02cc73f8e7708fa000c359403f8c1e1844309803b008200f401f8e671b2238c40928123014a04ac3d1806e800f001400e9319006e00c4017805500b60cb419d80071cc609c414f86cb2492205402e400784de0a7c36592492526205403980070c22184c091813f02f236141038d9e80bb1844309805d1b21016e306819100ab00140178232803b016c02a8d67006200bc6a9826f00c235c401b86110c2639a4091801d1af2019c6c0844f00be108c21290871ad9019e02d86110c1a019c0298d7480cf00dc6b8802f1aa60184018826f00aa359c02d86110c26048c00e8d7902d2357c002860f0c1a08bc260812b09da13f41248d4b01ca1e746b1405f9abe016c018802f1aa609bc6b880e9006e11e437d92dd053e0cb4337401d82d2113400e8d4b02f234fc215804500e1016e018805b1ae101566b8803100aa016e2e98d7c80ab00143208055006e35c401880e9004a34fc02d802f1aa609bc14d86d10a62099430686130c1e18440a98a01145a108c640847e80b709346ab40559afa016c6b880551ada11240128031005e354c13780e9006e183c30885d310220a6c21186cb09a24c4c1ac8d690a863a1a02dc0250c1e184c12492210c22184c58d4037805e001411783c90c1e184401b805b1ace35c477283591ad20f546be405b806e35c41f08d7c806f00dc02d8efb01a63cb202ec1790245016e01b83c901de183c308802f000a29d431e40378c3600960178024806300147578d5b263202dc018866d0cf2001430786110c2639a40918169006e366401e869b012e3a942118578806f18443098123000a445c0bc80ff1c2605046e44031800a183c30886130e923a940188701102a38e46cc8e9f025639a409180a10af100c600287491d4a183c308864107920f5c1cf8ea706a209f2017c00500623abc01b802f04963a42017c005005e00c4796805d043219041318066806300bc02d80310302001475b8e5304963a62018c05b000a00c498c802f0c82098c0338eb71ca63a6402f83c9263a05bc4ed8f3f0cc63c8202fc005005e190402d826300ce017c01840678c1e1834034882280bf001475b8e5300ee170479f405d80b6001411a405b8432078c01780050c1a29c43e1883d039605f2018c0310432357a018cd7d00d2183430780051ab635c42e98d270c2619046a78263153500be0178d7d000a017c018802f0a76190479680671e7e1554789931d00ba3b6410c805a80cf17dc2f9859f010e156202fc031005e017c03385551e5a3cfc043c0871ca6086476c40878ba209cc307861100ee0f241f18f05073e0d4421188511b6501de01f860d0c26174454182730c1e2c640f581cb1a4d019e002805f26320844018802f0a76183c3098f2d1e263b6c98e805d0896167c4d187151ca600fc3c8866b0cda4ae423d8e871e42015474c875100ce4a640f7405f805e35f202ed31d024d016e1348e5300aa00fc3c88f210b561912018c02f000a3ada017c031000a00bc10c8e9e806300c4002802f1ab63abc1f7853b1c721cdc33984cf00bd00c6002802f1ab63abc1f781ab01c614ec30686110c82173475d85551d4e0ffc201844b093a00c410c87151c721cdc01f866b0cda1c5c95c867908f63aac2d2805506a63664134802d03de026404a85710922024a018c0051d3e00be29d802f0062173c2e98f310aaa3c2c1ee81ab07fe001498c8037007e1c0438b866d1e3619e423080551b5a07842a94031805e14ec01883c900b609cc02e821900be001498c853b0e0e14d495c867500e61c0400480371cae16942aa8e4480bb016c139853b005e00c41e48ecd00ba3b7438385350aaa4ae433a8ec50d9a00242d2405b8a7600bc01882110c26001498c860f00b608d402e85450d960a6c124805680bb0f2429d805e80b70f2400293190c1a017c2a286cb01e60a7a01bce4b04323b32018c60f0c2206ac06983dd07de3c2c77d863d0aaa0e7c1a8805b1e62108c6d680311c9500be30786111ae2174c01781ab01a60f546b38d69073e0d4431e8555084634fc02d8d811a9e00c61398850805f35c42e9853b0062072c6ba83c91ae2174c002860f0c1a1904309857d1a4e1c1c95c8d5f0432353c0178a9b07e609a46b480551d0e35b2018c60d0c22014a017cd4f0a4a359a016c005029a36646c6824b1b290096002822e804310b426f401b8a863382002c0050c1a184401b8025035600bc00d802108ca1a3c0768d66804b0084002801b1f96) (ReplayFast.packedGroup 6 0x42748c78143034e415a00ac01d01e200542b182b2802b002c0e88179003a03c4810801500760114021807b22ea43541fc83f50436464c20f917f021e000200ac00b204225040cb91670b6e03c488d806520fa07440b4804d0002087c8a680152245013600e9227001635fc82b8941032e459c170827b0b6e03c488d806520fa03e40cc9191062a45d405890d5044a013444e83f700ea45fa058c2e102aa0d2c1a6914f22fd022603681a7155d01ce954808880c3358451c40538016014a01bcaf300220c3c537400b8016008e1878237154d002e00e8151003a00440058a6900c2030c53d8a8308e62a0405881650b420bc42e09194801b04dc3c5400b803a008c50f800d00e63aa432e800b00222a0453e89bf150600742ea8e3702c9002e0058036816338dc00e40738022008c0914061803a008c50f800d801a12fa02cc059113100e606b883a8047007450f8499004500ae6a2801c8047007417880b10692007450f84b9055e0acc00e80b324c201cc27185f905e238dc0308a1f097200ac3ac80230462042c01c86fd0202001420a85f500b502ce00e9151016300741788e3700c2287c25c87f524820ec4049d34b01c101ce00e8e3705e201843fa82a9144e02c43ee4061803a0bc4030406380c6003c04280951f79018e0318fc7012e3f42033c0b30411016e039809300b6031409080671ed103168ee84cd2111016e007808500b5024e049800f010a3f12049cfdd0242478a039c0c50f56005c0394063802e024c8ed4061803a037450f84b91a8a018403180cf023a4a9c22e80e0819f007406e8a1f0972018c6a280cf07620382030c01d24b6046408b8061037e0d0c1a4819d04ba05ea030c11d003a037450f84b90fea4d2c00284e1003a12e4070831902e6018405b40dd803a0bc400e8a1f097235143ff808f00d74aa403540db8142036c8c140d381a624c206dc00f22fd03660b981d081a7136449240d1a44e0072064c1a509d5031e2709190816f05cc053c025000901860308017033d028605080c1012a3e92050c0a11f5501ce8469207099a47e2034d057231e05140a18fa526964272033cfd5099a3f72031c7ff0565009605b9186801b003400ec01100d20c3c031400d8fea0bc4008800d24c217ec09186050ffe00740808072801b031c06187f505e2004406481c900ce029c0ee8025001a1672064c7f503ed031e3fa82f100222a8409140c59fc60bb47b640b9817242bc85980c11ee502e605c8093012a3dd205ccf71001e42c205bd191099a41f2059c2e3012a0bda057cfb7018246d2052c011061e232a051c01114a102860499192813b130c0e2925a80df0f24037409987920eba04bc3cb035502561ea81aa81270f5c0d5409187ce06aa043c3d9035502161f081aa80ff0f3c0d5407d894e06aa03bc475035501d622b816080e7019c057401387f6004c0d540718396036a037c1cb0af501a60e58b0e80c7072c542405f817e031a010c01f054d003650f81ab0c7e1fd40e48021014e017a005c00b0c7e0aa413480b90ed60aa41a280a3055a0a2a005c63f0016089410d812f044e0d241a087ff01460c4c208400b83ba0cb4034820f001a0aa4203800b00c6092416d827125aa35ac09c898305ee111c230835702ae174418440698c7e0924196833b10820ce410c92d30386028416d807526b24c7c947879d05fe01a42e585df02ae114c17a406980ea0cb47e78447029d019e03382a90dbe1f7a033c2a90fbe209c0d184ea80c345e48b984cd20f5017e28184b70792004403e8e690d3d0176232804080b73d8c2668fbe80ab01f40d54053802242ec525400380060e8a028c0030f9101060018182807f000c35f40378006485a018c003020500be001825e805318d4014402d8646026c0b3402983960014016802f125e00a4667402f805e166c086402f89e2014425a802d002204b2016c1cb02360362014c99f035e2e1a012c0030c8500860018643039201fa00ec1750bf2498200dc56d0355001e1ba81aa800b004453c830f1605000e0178003003a127430686110c26048c94283fb000a0eec00d83991086128a002c003003a1274017861107f6184c734860d09461adc27f4003800600bc00383f51db6001432085dd003a183430880530c32008411080851db1007600380050c82177400380030c1e17dc2f9860d003a009479b8ed10442156c0144025800600b41138024805b001c00183f71db6183c30680291db1009600183f707f20f24003802d004a3cfa016c00700060fdc76d8180804b000c7898f051ca608842b08e7a803b183430884c3000e000c30785f70be6183479b874f0ab60884768401b800e17dc2f9815e800f000c0038227005e072c0038003000a183c3068641005a088400e8eb31c9e3cdc00d83f50bc63c9c77f85d30a4a349a00dce751e6e17dc2f9860d1e1e157c00d401d800e184c0018611135a040401780c9044200141fb83f9003a3c1475b8e531e5a39ec6f18e031e26011c074826f03ae0d34225865e803b184430684c1000e00bc012801d0a0500b6002860d0c2219040188269005a1932018c49d005e18343088613018a007428084a2805f00bc00186110c26029c0c3402fa696000a012c003062a000c002860f0bee17cc306864107ee178c1ca8028803b001c002879d0295001e3068611000e))) (q (ReplayFast.packedGroup 6 0x126400b803d056600e4362804b017a02fc79485c5013604440104013809a011c0398081007a012c15980bd017e3ca42e3802c8017004c050800b0051004e009800b801600d2009c01100522c1453d80130156331c74785951411004e6688b05245a33345088cca801700bc00a84ff0146004c005802a805300bc283401f80ae01a402a809e80170e1400a800b01f61adc04c807880170e4c1b68015006200f40258011000a002c04c807b019a00b2005c029002a135c0cc803b09d6119c22f85e1003e00fc08882371476002c6da8a96807f08dc004401f82ca4014088808d003e102c7268bae800300fc0004025804a000202ac58d0001012e1108000808b012c000403d8452000201cc227000100c62c1802b802a4d2c040401787fe015200ac047002a00f400880870245005600a8091002d008600c801b8036021403f91b08037469404a91a28033441c81a90df0032455a00bc027008e005403a84fd0042015418c801a801f003c0158085002e3ee2015cfb50242471a00dc1730035003e8d28faf001e46aa010c047002a021c015807500221e4a00ac031004e01e401c8045002a4d2c010404580f248aa01cc02700624efa010c02100a900d60088fff14f500c60138071093a06a40028b9101120ccc022402b8002009c0238513002200ac037807100f2022c31f80310c0900ae00080470056021c01a80111cd100d605380591ea500ae00080110a2602ac013804700f2022c31f8041209d008618c87a90037016c0024001834e014c0158165002200047c68a8680030004055801b161a39b42d88ce4803700d40318001015600846668b050b52006c186916d0162468201ac0010156008401a8ccd1be22c1201ac00101a201c4055803515e637c46474035800202ac8cf80351be247f446c40358022000430e80ab150604c408340018072014c0008011004200d41878a7a806b00d490d8001802228e40008021160a47f45794039814a2362000c00100a623640108001006a248c6da400181a201c401580210022000403c83b10f9e024a000c02b01a201c401c8159000201b48c1808500d501b60688071012a025c24c917a80d7034424c91708073004406880710f9e16e4000808501f900d6010803500723344676806380ee000201cc021006a04240688039097e17e45888cdb1d1e200c507403592620084068807119263344600800480430044068802f02460084035809d01a2015c010803501c2015c31440358042034400081c109fa027402b806306320efc002803524ce016a010c0d100ae1b14017801100420c543ba402181a2015c04e81590d8a00bc0088775038e00040368020813b03440178057013901b604b80852305008603680d100ae008404a917a80d703440178057013a01aa041c083000e35da058c6df0d1500ee36f80c8804345c40478fa08013002441b803a803f008400f8af0807f1e4c169803e8147118c07d8685090e0f12005c00b0145017e005805e8043002c010402d801600b2054c00b0315007608f801c8117022c00e40a7835a0072050c00b0169026e005809a803f002c00f40999e4a0072048c77f0039023600587128113002c0ae4087a0fe007203dc00b128101e600585b680eb3a7400e406fa4f60072034ce1f00390196210801c80af12ec00e404da4a60072025c6330039011e311801c808b002c5e6404380160c8a01ec00b03a100ee0058a528073496c00e402f896e0072013c31d0039009600e82270209005600580d88013002c41c8a3480030074004856300020012004c009231e00548bf80872325005600a802502b23e92012c0150012463c04892a922e9005600e8009083d000600080d3018d002600e8009004a351400a4025803a00447348d45077e002200ac01d096e000435891ed232100268bf80112326028403f804b22ea126402181bc800300547d2800100120c6406d400980124274000802500d2009c27e80cb014d009e0058009213a07442db922b016d009601780098002004400a8fa5028e2abc8c780d501fe03849d083192516029a000c00b003a004400a8fa50ac6000400485b7027e415c0a2918f097239a46a280fa801300547d2808921390006008801507fe100c000909d01aa2aba000c00b003a45fc8c980090a7a46542a18001051214ec2b18015080612e40fb80270b6e02a40558f29004a056c82b4009803a005420184b903ee45fc1ff91931f4a00ec28f839100de1c1c29a92b90cea00f404c8009007220ec81080df0ed6427201ec01d002a100c25c81f700760ffc1c8917f08ae11448c88bbf230d00ee00a840307fe004401280d520ad00be09f909c804b00740b48015080612e40088fa5028242740bc8e691572408421180d7007a1b5401c4015803a00447678015007600942b1807907f212e41fb919303ee45d44d6909b22fe0d3407b8101008a40840a4804700ca086c0008543009a147c017805680cb00741a691930ac643541168525009a14ec29e91950512171c4f18461014d0136037870725720ed40634047869a464c112821f21aa000429280470a86058c383806e808b023400e8015002200ec01284b90ef1009600e8011009600ec01284b7135a010e091810101d5009601d84bf093245d415980bf0176464c274807f22fe48f418c8035000a499c012403b802a) (q (ReplayFast.packedGroup 4 0xdc000800b10e6127403e80271285001e0018037000e000c00480368017002c18780008017002c0098b068017001429d8083001600341b68008801b00343bb803d0b2604a2005cae706ee00262f78001801228fc02988cb000229ec0da8b9f1491002600c80018006048c00680ab002e002c77c84cb0eee011401e80090086083c02e80008017000c00680ab002e002c1cf8009008646ac00a800f02b2006a00ac003001a010c00480ab002e002c1cf801d1196005485381a7015a00cc830401d8b2a003200bc017150e006602988cb14f606d40304017801a01bc02b8595003e007426584ff0f3a176404f80390092002478c89be8003000c00b80670001004e055800d8022008c5408009150e45f45088a828017000c0064005806e000e00580030136004c00a82a31e560012009c00b01360062001c0030016004c03284d701360a5400cc05324ae24c2009c00300e2002c021809b1add000e00193c30015000e010802b013614ec0088013008a002c0218029007a1b1401c804b004a00642ae801b0d8a013c04780bd017e017c00187770b8900a601480b88057004c022801100860c640548041017e026c24c82b3001d008600980450022008422e83bf01520142010c021002500a601484f3015e4742014d1b1238e03047da40218086) (ReplayFast.packedGroup 1 0x50016001c0088001001201bc013849d10e6000a005c011000247f418f400982ca004400540078022004c00340038006321a003c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37381 : (runProg 6 (evenMask 217) (s37381,get4 s37381 0) p37381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h74 h76 h84 h85 h91 h93 h94 h104 h107 h109 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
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
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37381 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4457,(R Z6961 u28 28),(R u1 Z3 1)⟩,⟨Z908,Z5274,(R Z7843 u104 104),Z908⟩,⟨(R Z1868 u116 116),Z5644,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2958 121),Z6284,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4680 u117 117),(R Z7359 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5751 u127 127),Z2083,Z2083⟩,⟨Z3380,Z6448,Z3380,Z3380⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4840 u43 43) u76 76) u107 107),Z7597,(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5472 u91 91) u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5830 u109 109),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3732,Z6616,Z3732,Z3732⟩⟩,⟨⟨(R u7 Z710 7),(R Z4968 u93 93),(R Z7750 u28 28),(R u7 Z710 7)⟩,⟨Z1738,(R (R (R (R Z5551 u43 43) u93 93) u107 107) u109 109),Z1738,Z1738⟩,⟨Z2731,Z6026,Z2731,Z2731⟩,⟨(R Z4252 u127 127),(R Z6806 u85 85),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4531,(R (R Z6996 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),Z5304,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5669,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3033 57),Z6324,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z293,(R Z4725 u127 127),(R Z7450 u28 28),Z293⟩,⟨(R u84 Z1209 84),(R (R Z5419 u91 91) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2254,(R Z5775 u117 117),Z2254,Z2254⟩,⟨Z3447,(R Z6496 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4863 u76 76),(R (R Z7643 u28 28) u85 85),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5492 u91 91),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2563,(R Z5857 u117 117),Z2563,Z2563⟩,⟨(R Z3976 u76 76),(R Z6666 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5028 u43 43) u107 107) u127 127),(R (R Z7768 u28 28) u116 116),(R u71 Z748 71)⟩,⟨Z1760,(R Z5574 u93 93),Z1760,Z1760⟩,⟨Z2826,Z6068,Z2826,Z2826⟩,⟨(R Z4312 u127 127),(R Z6841 u28 28),(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4592 u43 43) u107 107) u109 109),Z7185,(R u1 Z39 1)⟩,⟨Z1044,(R Z5327 u93 93),Z1044,Z1044⟩,⟨(R (R Z1974 u104 104) u110 110),Z5696,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3204 126),Z6368,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4776 u76 76) u109 109),(R Z7505 u85 85),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R (R Z5435 u91 91) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R (R Z5793 u43 43) u107 107) u109 109),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3519,(R Z6536 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z551,(R (R Z4888 u76 76) u127 127),(R (R Z7673 u85 85) u104 104),Z551⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5508 u91 91) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2621,Z5956,Z2621,Z2621⟩,⟨Z4056,(R Z6712 u116 116),Z4056,Z4056⟩⟩,⟨⟨Z788,Z5203,(R Z7785 u116 116),Z788⟩,⟨Z1814,Z5592,Z1814,Z1814⟩,⟨(R (R Z2872 u117 117) u127 127),Z6178,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4368 u91 91) u127 127),(R Z6858 u104 104),(R (R Z4368 u91 91) u127 127),(R (R Z4368 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4619 u43 43) u107 107) u127 127),Z7257,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1123 u85 85) u94 94),Z5360,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u71 Z2019 71),(R (R Z5723 u43 43) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3324,(R Z6412 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4810 u76 76) u91 91),Z7538,(R u7 Z340 7)⟩,⟨Z1358,(R Z5452 u91 91),Z1358,Z1358⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z5809 u43 43) u107 107),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3642,Z6572,Z3642,Z3642⟩⟩,⟨⟨(R Z646 u93 93),(R Z4936 u127 127),Z7729,(R Z646 u93 93)⟩,⟨(R u65 Z1698 65),(R (R Z5524 u93 93) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),(R Z5992 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4200 u93 93),Z6770,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u1 Z830 1),Z5237,(R Z7808 u104 104),(R u1 Z830 1)⟩,⟨Z1830,(R (R Z5622 u43 43) u107 107),Z1830,Z1830⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6224,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z6879 u116 116),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4472,(R Z6975 u85 85),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),(R (R Z5278 u43 43) u107 107),(R Z7849 u116 116),(R Z940 u20 20)⟩,⟨Z1877,(R Z5648 u117 117),Z1877,Z1877⟩,⟨(R u121 Z2963 121),Z6294,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4692 u127 127),(R Z7372 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),Z5397,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R (R Z5755 u43 43) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,(R Z6460 u85 85),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R Z4844 u76 76),Z7604,(R u65 Z427 65)⟩,⟨Z1555,(R (R (R Z5476 u43 43) u91 91) u107 107),Z1555,Z1555⟩,⟨Z2507,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2507,Z2507⟩,⟨Z3794,Z6632,Z3794,Z3794⟩⟩,⟨⟨(R u7 Z719 7),(R Z4983 u109 109),(R Z7755 u28 28),(R u7 Z719 7)⟩,⟨Z1743,(R (R (R (R Z5558 u43 43) u93 93) u107 107) u127 127),Z1743,Z1743⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6040,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4260 u93 93),Z6812,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4540 u117 117),Z7001,(R u65 Z25 65)⟩,⟨(R u84 Z1013 84),(R Z5308 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,(R (R Z5673 u43 43) u107 107),Z1931,Z1931⟩,⟨Z3079,Z6340,Z3079,Z3079⟩⟩,⟨⟨Z297,(R Z4738 u76 76),(R Z7456 u104 104),Z297⟩,⟨(R u84 Z1219 84),(R (R (R Z5423 u91 91) u93 93) u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2258,Z5780,Z2258,Z2258⟩,⟨Z3471,Z6508,Z3471,Z3471⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R (R (R Z4871 u43 43) u76 76) u107 107),(R (R (R Z7650 u28 28) u85 85) u116 116),(R (R u74 Z492 74) u76 76)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5496 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5861 u127 127),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z6676 u104 104),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨Z758,(R Z5038 u117 117),Z7773,Z758⟩,⟨Z1764,(R Z5578 u93 93),Z1764,Z1764⟩,⟨Z2830,Z6076,Z2830,Z2830⟩,⟨(R Z4328 u91 91),(R Z6845 u28 28),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4598 u43 43) u107 107),(R Z7205 u28 28),(R u65 Z62 65)⟩,⟨Z1076,(R (R Z5339 u93 93) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z5700,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3230,Z6380,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4783 u76 76) u127 127),(R Z7511 u85 85),(R u71 Z328 71)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5439 u91 91) u117 117),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2306,(R (R Z5797 u43 43) u107 107),Z2306,Z2306⟩,⟨Z3546,(R Z6546 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R (R Z4894 u76 76) u117 117),(R Z7688 u28 28),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5512 u43 43) u93 93) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2632,Z5968,Z2632,Z2632⟩,⟨Z4076,Z6722,Z4076,Z4076⟩⟩,⟨⟨Z800,(R (R (R Z5213 u43 43) u91 91) u107 107),(R Z7790 u104 104),Z800⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R (R Z2877 u117 117) u127 127),Z6190,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4380 u93 93),Z6863,(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4632 u109 109),Z7301,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5364 u43 43) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2024 u104 104),Z5736,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3328,Z6420,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4814 u76 76) u93 93),(R Z7572 u85 85),(R u7 Z344 7)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5456 u91 91) u109 109),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R (R Z5813 u43 43) u107 107) u117 117) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3649,Z6588,Z3649,Z3649⟩⟩,⟨⟨Z652,Z4947,(R Z7737 u28 28),Z652⟩,⟨(R u65 Z1704 65),(R Z5532 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,Z6002,Z2669,Z2669⟩,⟨(R (R Z4220 u43 43) u107 107),(R Z6774 u104 104),(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩,⟨⟨Z864,Z5245,(R Z7815 u116 116),Z864⟩,⟨Z1834,(R Z5626 u109 109),Z1834,Z1834⟩,⟨(R u57 Z2941 57),Z6236,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4420 u93 93) u127 127),(R Z6920 u85 85),(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4491,(R (R Z6980 u85 85) u116 116),(R u1 Z13 1)⟩,⟨(R u84 Z947 84),(R (R Z5288 u109 109) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,(R Z5652 u127 127),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6304 u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z265,Z4704,(R Z7413 u28 28),Z265⟩,⟨Z1184,Z5403,Z1184,Z1184⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R Z5759 u43 43) u107 107),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3425,(R (R Z6474 u85 85) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u74 Z472 74),(R (R Z4848 u76 76) u127 127),Z7627,(R u74 Z472 74)⟩,⟨Z1566,(R (R (R (R Z5480 u43 43) u91 91) u107 107) u127 127),Z1566,Z1566⟩,⟨(R u57 Z2518 57),Z5844,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3821,Z6644,Z3821,Z3821⟩⟩,⟨⟨(R u7 Z725 7),(R Z4987 u117 117),(R (R Z7760 u28 28) u104 104),(R u7 Z725 7)⟩,⟨Z1750,(R (R Z5563 u93 93) u109 109),Z1750,Z1750⟩,⟨(R u126 Z2809 126),Z6050,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4278 u43 43) u107 107),(R Z6822 u85 85),(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4551 u127 127),Z7005,(R u65 Z30 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5312 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5677 u43 43) u107 107),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6350,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4747 u76 76) u117 117),(R Z7472 u116 116),(R u7 Z313 7)⟩,⟨(R u84 Z1226 84),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2262,(R Z5784 u117 117),Z2262,Z2262⟩,⟨Z3489,(R Z6516 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z514,(R (R (R (R Z4875 u43 43) u76 76) u107 107) u127 127),(R Z7654 u85 85),Z514⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5500 u91 91),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2607 u116 116),Z5866,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z6686 u104 104),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z774,(R Z5052 u117 117),(R Z7777 u104 104),Z774⟩,⟨(R Z1789 u43 43),(R (R Z5582 u93 93) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2836,Z6092,Z2836,Z2836⟩,⟨(R Z4352 u91 91),Z6849,(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z4607 u43 43) u107 107) u117 117),(R Z7248 u28 28),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1088,Z5347,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R (R Z5704 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6392,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4799 u76 76) u91 91) u93 93),(R Z7520 u116 116),(R u71 Z332 71)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5444 u91 91),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z5801 u43 43) u107 107) u127 127),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3551,(R Z6554 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z609,(R (R Z4899 u76 76) u117 117),(R Z7694 u28 28),Z609⟩,⟨(R u1 Z1672 1),(R Z5516 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z5976,Z2656,Z2656⟩,⟨(R Z4092 u109 109),(R Z6752 u85 85),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5221 u91 91) u127 127),(R Z7794 u116 116),(R Z807 u76 76)⟩,⟨Z1822,Z5612,Z1822,Z1822⟩,⟨Z2888,Z6200,Z2888,Z2888⟩,⟨(R (R Z4390 u93 93) u109 109),(R Z6867 u116 116),(R (R Z4390 u93 93) u109 109),(R (R Z4390 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4648 u109 109) u127 127),Z7323,Z163⟩,⟨(R u7 Z1137 7),Z5375,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,Z5741,Z2042,Z2042⟩,⟨Z3355,(R Z6430 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4825 u76 76) u93 93) u127 127),(R Z7589 u28 28),(R u71 Z365 71)⟩,⟨(R u84 Z1438 84),(R (R Z5463 u91 91) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2461,(R Z5818 u109 109),Z2461,Z2461⟩,⟨Z3668,Z6598,Z3668,Z3668⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R Z4954 u91 91),(R Z7741 u28 28),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1723,(R (R Z5538 u93 93) u117 117),Z1723,Z1723⟩,⟨Z2677,(R Z6010 u104 104),Z2677,Z2677⟩,⟨Z4236,Z6786,Z4236,Z4236⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5249 u43 43) u107 107),(R (R Z7825 u104 104) u116 116),(R u84 Z892 84)⟩,⟨Z1838,Z5632,Z1838,Z1838⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6252,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨(R (R Z4434 u43 43) u107 107),Z6940,(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4510 u127 127),Z6988,(R u1 Z17 1)⟩,⟨(R u84 Z998 84),(R Z5299 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1919 u109 109),Z5661,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3020 57),(R Z6312 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,(R Z4712 u117 117),(R Z7444 u28 28),Z270⟩,⟨(R Z1203 u20 20),(R (R Z5414 u117 117) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u74 Z2177 74),Z5768,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3441,(R (R Z6486 u85 85) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u74 Z484 74),(R Z4856 u76 76),(R Z7637 u85 85),(R u74 Z484 74)⟩,⟨Z1574,(R (R Z5485 u91 91) u109 109),Z1574,Z1574⟩,⟨(R u121 Z2547 121),(R Z5853 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,Z6652,Z3854,Z3854⟩⟩,⟨⟨(R u71 Z740 71),Z5010,(R (R Z7764 u28 28) u116 116),(R u71 Z740 71)⟩,⟨Z1755,(R Z5570 u93 93),Z1755,Z1755⟩,⟨(R u126 Z2816 126),Z6058,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4296,Z6832,Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4568,(R (R Z7029 u104 104) u116 116),(R u65 Z34 65)⟩,⟨Z1027,(R (R (R Z5318 u43 43) u91 91) u107 107),Z1027,Z1027⟩,⟨Z1960,(R Z5692 u127 127),Z1960,Z1960⟩,⟨(R Z3120 u128 128),Z6358,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4770 u76 76) u93 93),Z7492,(R u71 Z319 71)⟩,⟨Z1235,(R Z5431 u91 91),Z1235,Z1235⟩,⟨Z2282,(R Z5788 u127 127),Z2282,Z2282⟩,⟨Z3503,(R Z6528 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4884 u76 76),(R Z7659 u85 85),(R (R Z540 u76 76) u91 91)⟩,⟨Z1637,(R (R Z5504 u91 91) u117 117),Z1637,Z1637⟩,⟨(R Z2612 u116 116),(R (R Z5870 u117 117) u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z6702 u116 116),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨Z780,(R Z5193 u91 91),Z7781,Z780⟩,⟨Z1794,(R (R Z5586 u93 93) u127 127),Z1794,Z1794⟩,⟨Z2849,Z6170,Z2849,Z2849⟩,⟨(R Z4363 u91 91),(R Z6854 u116 116),(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4612 u43 43) u107 107),(R Z7253 u28 28),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5354 u43 43) u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),Z5714,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,Z6400,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),Z7532,(R u7 Z336 7)⟩,⟨(R Z1336 u94 94),(R Z5448 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2404,(R (R Z5805 u43 43) u107 107),Z2404,Z2404⟩,⟨Z3632,(R (R Z6562 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z621,(R (R Z4903 u76 76) u127 127),Z7704,Z621⟩,⟨(R u65 Z1689 65),(R (R Z5520 u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),(R Z5984 u85 85),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4108 u117 117),(R Z6759 u104 104),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5227 u93 93) u109 109),Z7799,(R u1 Z817 1)⟩,⟨Z1826,(R (R (R Z5617 u43 43) u107 107) u109 109),Z1826,Z1826⟩,⟨Z2908,Z6212,Z2908,Z2908⟩,⟨(R Z4404 u93 93),(R Z6872 u116 116),(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4660 u117 117),(R Z7337 u85 85),(R u84 Z186 84)⟩,⟨(R u7 Z1145 7),(R (R (R Z5382 u43 43) u107 107) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,Z5745,Z2053,Z2053⟩,⟨Z3373,Z6440,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4834 u76 76) u117 117),(R Z7593 u28 28),(R u1 Z398 1)⟩,⟨Z1461,(R Z5467 u91 91),Z1461,Z1461⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z5823 u109 109),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3691,Z6608,Z3691,Z3691⟩⟩,⟨⟨(R u74 Z689 74),(R Z4961 u91 91),(R Z7745 u28 28),(R u74 Z689 74)⟩,⟨Z1730,(R Z5545 u93 93),Z1730,Z1730⟩,⟨(R Z2689 u20 20),Z6018,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4244,Z6797,Z4244,Z4244⟩⟩,⟨⟨(R u84 Z903 84),Z5263,(R (R Z7835 u104 104) u116 116),(R u84 Z903 84)⟩,⟨Z1859,(R Z5637 u127 127),Z1859,Z1859⟩,⟨(R u121 Z2954 121),Z6268,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4448,Z6953,Z4448,Z4448⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4460,(R Z6971 u85 85),(R u1 Z4 1)⟩,⟨Z910,Z5275,(R (R Z7844 u104 104) u116 116),Z910⟩,⟨(R (R Z1869 u104 104) u116 116),Z5645,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2960 121),(R Z6286 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4683,(R (R Z7360 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5387 u43 43) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z5752 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,(R Z6450 u85 85),Z3382,Z3382⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4841 u76 76) u109 109),Z7598,(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R (R Z5473 u43 43) u91 91) u107 107) u109 109),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z5831 u109 109) u127 127),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3754,Z6620,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4971 u93 93) u109 109),(R (R Z7752 u28 28) u116 116),(R u7 Z713 7)⟩,⟨Z1739,(R (R (R Z5553 u43 43) u93 93) u107 107),Z1739,Z1739⟩,⟨Z2732,Z6028,Z2732,Z2732⟩,⟨(R Z4253 u91 91),(R Z6808 u28 28),(R Z4253 u91 91),(R Z4253 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4532,(R Z6997 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),Z5305,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,Z5670,Z1924,Z1924⟩,⟨(R u121 Z3046 121),Z6328,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z294,(R Z4728 u127 127),(R (R Z7451 u28 28) u116 116),Z294⟩,⟨(R u84 Z1213 84),(R (R Z5420 u91 91) u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2255,Z5777,Z2255,Z2255⟩,⟨Z3449,Z6500,Z3449,Z3449⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R (R (R (R Z4868 u43 43) u76 76) u107 107) u109 109),(R (R (R Z7647 u28 28) u85 85) u104 104),(R (R u74 Z489 74) u76 76)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R Z5493 u91 91) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2564,(R Z5858 u117 117),Z2564,Z2564⟩,⟨(R Z3984 u76 76),(R Z6668 u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5035 u109 109) u127 127),Z7769,(R u71 Z749 71)⟩,⟨Z1761,(R Z5575 u93 93),Z1761,Z1761⟩,⟨Z2827,Z6070,Z2827,Z2827⟩,⟨(R (R Z4316 u91 91) u93 93),(R Z6842 u28 28),(R (R Z4316 u91 91) u93 93),(R (R Z4316 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4594 u43 43) u107 107),(R Z7192 u28 28),(R u1 Z41 1)⟩,⟨Z1046,(R Z5328 u93 93),Z1046,Z1046⟩,⟨(R Z1975 u110 110),(R Z5697 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6372,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4777 u76 76),(R Z7506 u85 85),(R u71 Z325 71)⟩,⟨(R u57 Z1254 57),(R Z5436 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R (R Z5794 u43 43) u107 107) u109 109),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3521,(R Z6538 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z553,(R Z4889 u76 76),(R Z7675 u85 85),Z553⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5509 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2623,Z5962,Z2623,Z2623⟩,⟨Z4060,Z6714,Z4060,Z4060⟩⟩,⟨⟨Z794,(R (R Z5208 u91 91) u93 93),(R Z7787 u104 104),Z794⟩,⟨(R Z1815 u107 107),(R Z5597 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6180,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4372 u93 93),Z6859,(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4620 u43 43) u107 107) u127 127),Z7262,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1124 u85 85) u94 94),Z5361,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u71 Z2021 71),(R (R (R Z5724 u43 43) u107 107) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,Z6414,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4811 u76 76) u91 91),(R Z7567 u85 85),(R u7 Z341 7)⟩,⟨Z1359,(R (R Z5453 u91 91) u127 127),Z1359,Z1359⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z5810 u43 43) u107 107) u127 127),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3644,Z6576,Z3644,Z3644⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4937 u91 91),(R Z7734 u28 28),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1700 65),(R Z5526 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z5994,Z2665,Z2665⟩,⟨Z4204,Z6771,Z4204,Z4204⟩⟩,⟨⟨(R u65 Z840 65),(R Z5239 u109 109),(R Z7809 u104 104),(R u65 Z840 65)⟩,⟨Z1831,(R (R Z5623 u43 43) u107 107),Z1831,Z1831⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6226 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R Z4409 u93 93),(R Z6881 u116 116),(R Z4409 u93 93),(R Z4409 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4476,(R Z6976 u85 85),(R u1 Z10 1)⟩,⟨(R Z941 u20 20),(R (R Z5282 u43 43) u107 107),Z7850,(R Z941 u20 20)⟩,⟨Z1879,(R (R Z5649 u117 117) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2964 121),Z6296,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4696 u117 117),(R Z7375 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),Z5398,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5756 u43 43) u107 107),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3388,(R Z6464 u85 85),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4845 u76 76) u117 117),Z7612,(R u65 Z428 65)⟩,⟨Z1557,(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),Z1557,Z1557⟩,⟨(R u57 Z2509 57),(R (R Z5836 u109 109) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3795,(R Z6634 u104 104),Z3795,Z3795⟩⟩,⟨⟨(R u7 Z720 7),Z4984,(R Z7756 u28 28),(R u7 Z720 7)⟩,⟨Z1744,(R (R Z5559 u93 93) u109 109),Z1744,Z1744⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6044,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4264,Z6817,Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4543,Z7002,(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1937,(R (R Z5674 u43 43) u107 107),Z1937,Z1937⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6342 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z298,(R (R (R Z4742 u43 43) u76 76) u107 107),Z7457,Z298⟩,⟨(R u84 Z1221 84),(R (R Z5424 u91 91) u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2259,Z5781,Z2259,Z2259⟩,⟨Z3472,Z6510,Z3472,Z3472⟩⟩,⟨⟨Z493,(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R (R Z7651 u28 28) u85 85),Z493⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z5497 u91 91),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5862 u127 127),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4000 u76 76),(R Z6680 u104 104),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨Z764,Z5040,(R Z7774 u116 116),Z764⟩,⟨Z1765,(R Z5579 u93 93),Z1765,Z1765⟩,⟨Z2831,Z6080,Z2831,Z2831⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R Z6846 u28 28) u116 116),(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4600 u43 43) u107 107),(R Z7217 u28 28),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1077,(R (R Z5343 u43 43) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z5701 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3231,(R Z6382 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4790 u43 43) u76 76) u107 107),Z7513,(R u71 Z329 71)⟩,⟨Z1288,(R Z5441 u91 91),Z1288,Z1288⟩,⟨Z2308,(R (R (R Z5798 u43 43) u107 107) u117 117),Z2308,Z2308⟩,⟨Z3547,(R Z6548 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z599,(R Z4895 u76 76),(R Z7691 u28 28),Z599⟩,⟨Z1659,(R (R Z5513 u93 93) u109 109),Z1659,Z1659⟩,⟨Z2651,Z5970,Z2651,Z2651⟩,⟨Z4080,Z6724,Z4080,Z4080⟩⟩,⟨⟨Z804,(R Z5217 u91 91),Z7791,Z804⟩,⟨Z1819,(R Z5607 u127 127),Z1819,Z1819⟩,⟨Z2878,Z6192,Z2878,Z2878⟩,⟨(R Z4384 u93 93),(R Z6864 u104 104),(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4636 u109 109) u117 117),(R Z7308 u85 85),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z5367,Z1129,Z1129⟩,⟨Z2031,Z5738,Z2031,Z2031⟩,⟨Z3351,Z6422,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z4817 u43 43) u76 76) u93 93) u107 107),(R Z7577 u85 85),(R u71 Z361 71)⟩,⟨(R u84 Z1431 84),(R Z5458 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z5814 u43 43) u107 107),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3651,Z6592,Z3651,Z3651⟩⟩,⟨⟨Z654,(R Z4951 u127 127),(R Z7738 u28 28),Z654⟩,⟨Z1706,(R (R Z5534 u93 93) u109 109),Z1706,Z1706⟩,⟨Z2671,Z6004,Z2671,Z2671⟩,⟨(R Z4224 u109 109),Z6776,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩,⟨⟨Z882,(R Z5246 u127 127),(R Z7821 u116 116),Z882⟩,⟨Z1835,(R (R Z5628 u109 109) u117 117),Z1835,Z1835⟩,⟨(R u57 Z2945 57),Z6240,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4422,Z6921,Z4422,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4494,(R Z6981 u85 85),(R u1 Z14 1)⟩,⟨(R u84 Z950 84),Z5292,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,(R (R Z5654 u43 43) u107 107),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6306,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z267,(R Z4707 u127 127),(R Z7425 u85 85),Z267⟩,⟨Z1196,(R Z5407 u127 127),Z1196,Z1196⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R Z5760 u43 43) u107 107) u127 127),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3427,(R (R Z6476 u85 85) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u74 Z473 74),(R (R (R Z4850 u43 43) u76 76) u107 107),(R (R Z7633 u28 28) u85 85),(R u74 Z473 74)⟩,⟨Z1568,(R (R Z5481 u91 91) u109 109),Z1568,Z1568⟩,⟨(R u121 Z2535 121),(R Z5846 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3823,(R Z6646 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z733 71),(R Z4990 u127 127),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z733 71)⟩,⟨Z1752,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1752,Z1752⟩,⟨(R u126 Z2812 126),Z6052,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4279 u43 43) u107 107),(R Z6823 u85 85),(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4552 u127 127),Z7006,(R u65 Z31 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5313 u91 91) u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z5678 u43 43) u107 107),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z3107,Z6352,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z316 7),(R Z4749 u76 76),(R (R Z7481 u104 104) u116 116),(R u7 Z316 7)⟩,⟨(R u84 Z1227 84),(R (R Z5428 u91 91) u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2264 u43 43),(R (R Z5785 u117 117) u127 127),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3498,Z6518,Z3498,Z3498⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4881 u76 76) u109 109),(R Z7656 u85 85),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5501 u91 91),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),(R Z5867 u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R (R Z4020 u76 76) u109 109),(R Z6688 u104 104),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨Z775,(R (R Z5053 u117 117) u127 127),Z7778,Z775⟩,⟨(R Z1790 u43 43),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2839,(R Z6094 u116 116),Z2839,Z2839⟩,⟨(R (R Z4356 u91 91) u117 117),Z6850,(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4608 u43 43) u107 107) u117 117),(R Z7249 u28 28),(R u65 Z67 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5351 u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),Z5705,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z6394 u116 116),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4800 u76 76) u91 91),(R Z7522 u28 28),(R u71 Z333 71)⟩,⟨(R u74 Z1317 74),(R (R (R Z5445 u43 43) u91 91) u107 107),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z5802 u43 43) u107 107),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3609,(R Z6556 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z615,(R (R (R Z4900 u76 76) u117 117) u127 127),(R Z7696 u28 28),Z615⟩,⟨(R u1 Z1674 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2657,Z5978,Z2657,Z2657⟩,⟨Z4096,(R Z6754 u28 28),Z4096,Z4096⟩⟩,⟨⟨(R Z809 u76 76),(R Z5222 u93 93),Z7795,(R Z809 u76 76)⟩,⟨Z1823,(R Z5613 u117 117),Z1823,Z1823⟩,⟨Z2897,Z6202,Z2897,Z2897⟩,⟨(R (R Z4392 u93 93) u109 109),Z6868,(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4651,(R Z7332 u85 85),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),Z5376,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R Z5742 u127 127),Z2044,Z2044⟩,⟨Z3357,(R Z6432 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4829 u43 43) u76 76) u107 107),(R Z7590 u28 28),(R u71 Z366 71)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R (R Z5464 u43 43) u91 91) u107 107),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2463,(R (R Z5819 u109 109) u117 117),Z2463,Z2463⟩,⟨Z3670,Z6600,Z3670,Z3670⟩⟩,⟨⟨(R u74 Z679 74),(R Z4955 u91 91),(R Z7742 u28 28),(R u74 Z679 74)⟩,⟨Z1724,(R Z5540 u93 93),Z1724,Z1724⟩,⟨Z2678,(R Z6012 u104 104),Z2678,Z2678⟩,⟨(R Z4239 u117 117),(R Z6788 u104 104),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u84 Z894 84),(R Z5257 u127 127),Z7827,(R u84 Z894 84)⟩,⟨Z1846,Z5633,Z1846,Z1846⟩,⟨(R u121 Z2949 121),(R Z6256 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4435 u43 43) u107 107),(R Z6947 u85 85),(R (R Z4435 u43 43) u107 107),(R (R Z4435 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4516,(R Z6990 u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z999 84),Z5300,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1920 u117 117),(R (R Z5663 u43 43) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3022 57),Z6314,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z271,(R Z4716 u117 117),(R Z7445 u28 28),Z271⟩,⟨(R Z1205 u20 20),Z5415,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2183 u110 110),Z5769,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3443,(R (R Z6488 u85 85) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u74 Z485 74),(R (R (R Z4859 u43 43) u76 76) u107 107),(R Z7639 u85 85),(R u74 Z485 74)⟩,⟨Z1577,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1577,Z1577⟩,⟨(R u121 Z2548 121),Z5854,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3866,(R Z6654 u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5023 u43 43) u107 107),(R Z7765 u28 28),(R u71 Z742 71)⟩,⟨Z1757,(R (R Z5571 u93 93) u127 127),Z1757,Z1757⟩,⟨(R u126 Z2818 126),Z6060,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4300 u117 117),Z6833,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨Z35,(R Z4576 u117 117),Z7031,Z35⟩,⟨Z1032,(R Z5322 u91 91),Z1032,Z1032⟩,⟨Z1969,Z5693,Z1969,Z1969⟩,⟨(R Z3121 u116 116),Z6360,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4771 u76 76),(R Z7501 u85 85),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R Z5432 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2285,(R (R (R Z5790 u43 43) u107 107) u109 109),Z2285,Z2285⟩,⟨Z3505,Z6530,Z3505,Z3505⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4885 u76 76) u117 117),(R Z7661 u85 85),(R (R Z541 u76 76) u107 107)⟩,⟨Z1638,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1638,Z1638⟩,⟨Z2613,(R (R Z5871 u117 117) u127 127),Z2613,Z2613⟩,⟨(R Z4040 u76 76),(R Z6704 u116 116),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨Z782,Z5195,(R Z7782 u104 104),Z782⟩,⟨Z1797,Z5588,Z1797,Z1797⟩,⟨Z2850,Z6172,Z2850,Z2850⟩,⟨(R Z4364 u91 91),Z6855,(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4614 u43 43) u107 107),(R Z7254 u28 28),(R u65 Z71 65)⟩,⟨Z1114,Z5356,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3320,(R Z6404 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4806 u76 76) u91 91),Z7533,(R u7 Z337 7)⟩,⟨Z1352,(R Z5449 u91 91),Z1352,Z1352⟩,⟨(R Z2423 u43 43),(R (R (R Z5806 u43 43) u107 107) u127 127),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3633,(R (R Z6564 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z623,Z4921,(R Z7723 u104 104),Z623⟩,⟨(R u65 Z1692 65),(R Z5521 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),Z5986,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4112,Z6761,Z4112,Z4112⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5231 u93 93) u117 117),(R Z7801 u116 116),(R u1 Z823 1)⟩,⟨Z1827,(R (R Z5618 u43 43) u107 107),Z1827,Z1827⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6214 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4405 u93 93) u117 117),(R Z6874 u104 104),(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4664,(R Z7354 u28 28),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),(R (R Z5383 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,(R Z5746 u127 127),Z2054,Z2054⟩,⟨Z3375,(R Z6442 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z404 1),(R Z4836 u76 76),(R Z7594 u28 28),(R u1 Z404 1)⟩,⟨Z1464,(R Z5468 u91 91),Z1464,Z1464⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z5827 u109 109) u127 127),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3694,(R Z6610 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4964 u91 91),(R (R Z7746 u28 28) u116 116),(R (R Z702 u94 94) u110 110)⟩,⟨Z1734,(R Z5548 u93 93),Z1734,Z1734⟩,⟨(R Z2690 u20 20),Z6020,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4245,Z6799,Z4245,Z4245⟩⟩,⟨⟨(R u84 Z904 84),Z5266,Z7837,(R u84 Z904 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5639 u117 117),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2955 121),Z6272,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4452,Z6955,Z4452,Z4452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4464,(R (R Z6972 u28 28) u85 85),(R u1 Z5 1)⟩,⟨Z915,(R Z5276 u127 127),(R Z7845 u104 104),Z915⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5646 u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2961 121),(R Z6288 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4688,Z7363,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5388 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R (R (R Z5753 u43 43) u107 107) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3384,(R Z6452 u85 85),Z3384,Z3384⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4842 u76 76),Z7602,(R u74 (R u65 Z422 65) 74)⟩,⟨Z1553,(R (R (R Z5474 u43 43) u91 91) u107 107),Z1553,Z1553⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z5832 u109 109) u117 117),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3756,(R Z6622 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z714 7),(R Z4977 u93 93),(R Z7753 u28 28),(R u7 Z714 7)⟩,⟨Z1740,(R (R (R Z5556 u43 43) u93 93) u107 107),Z1740,Z1740⟩,⟨Z2735,Z6034,Z2735,Z2735⟩,⟨(R Z4255 u91 91),Z6809,(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4536,(R Z6998 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),(R Z5306 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,(R Z5671 u127 127),Z1925,Z1925⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6330 u104 104),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z295,(R Z4732 u127 127),(R Z7452 u28 28),Z295⟩,⟨(R u84 Z1215 84),(R (R Z5421 u91 91) u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2256,(R Z5778 u127 127),Z2256,Z2256⟩,⟨Z3469,Z6502,Z3469,Z3469⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R (R (R Z4869 u43 43) u76 76) u107 107),(R (R Z7648 u28 28) u85 85),(R (R u74 Z490 74) u76 76)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z5494 u91 91),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2576,(R (R Z5859 u117 117) u127 127),Z2576,Z2576⟩,⟨(R Z3988 u76 76),Z6672,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R u71 Z751 71),Z5036,(R Z7771 u104 104),(R u71 Z751 71)⟩,⟨Z1762,(R (R Z5576 u93 93) u127 127),Z1762,Z1762⟩,⟨Z2828,Z6072,Z2828,Z2828⟩,⟨(R Z4320 u91 91),(R (R Z6843 u28 28) u104 104),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4595 u43 43) u107 107),Z7199,(R u1 Z42 1)⟩,⟨Z1047,(R (R (R Z5331 u43 43) u93 93) u107 107),Z1047,Z1047⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5698 u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3228,Z6374,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z326 71),(R Z4779 u76 76),(R Z7508 u85 85),(R u71 Z326 71)⟩,⟨(R u121 Z1270 121),(R Z5437 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R (R (R Z5795 u43 43) u107 107) u109 109) u127 127),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3524,(R Z6542 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z555,(R (R Z4890 u76 76) u117 117),(R (R Z7676 u85 85) u116 116),Z555⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5510 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2625,Z5964,Z2625,Z2625⟩,⟨(R Z4068 u93 93),Z6715,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z798,(R Z5209 u91 91),(R Z7788 u104 104),Z798⟩,⟨(R Z1816 u107 107),Z5598,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6184,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4374 u93 93),Z6860,(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4624 u109 109),(R Z7263 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1126 u85 85) u94 94),(R Z5362 u127 127),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u71 Z2022 71),(R Z5730 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z6416,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4812 u76 76) u91 91) u127 127),(R (R Z7568 u28 28) u85 85),(R u7 Z342 7)⟩,⟨Z1360,(R Z5454 u91 91),Z1360,Z1360⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z5811 u43 43) u107 107) u117 117),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3645,Z6580,Z3645,Z3645⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4938 u93 93),(R Z7735 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1701 65),(R Z5527 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2667,Z5996,Z2667,Z2667⟩,⟨Z4216,Z6772,Z4216,Z4216⟩⟩,⟨⟨(R u65 Z845 65),Z5241,(R (R Z7810 u104 104) u116 116),(R u65 Z845 65)⟩,⟨Z1832,(R (R (R Z5624 u43 43) u107 107) u127 127),Z1832,Z1832⟩,⟨(R u57 Z2939 57),(R Z6228 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4412 u93 93),(R Z6905 u85 85),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4478 u43 43) u107 107),(R (R Z6977 u85 85) u104 104),(R u1 Z11 1)⟩,⟨(R Z942 u20 20),(R (R Z5283 u43 43) u107 107),(R Z7851 u116 116),(R Z942 u20 20)⟩,⟨Z1885,Z5650,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6298,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,Z4699,(R (R Z7390 u104 104) u116 116),Z247⟩,⟨(R Z1177 u85 85),Z5401,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2136,(R (R (R Z5757 u43 43) u107 107) u117 117),Z2136,Z2136⟩,⟨Z3390,(R Z6468 u85 85),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),(R Z4846 u76 76),(R Z7621 u116 116),(R u65 Z430 65)⟩,⟨Z1560,(R (R (R Z5478 u43 43) u91 91) u107 107),Z1560,Z1560⟩,⟨(R u57 Z2512 57),(R Z5839 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3799,(R Z6636 u104 104),Z3799,Z3799⟩⟩,⟨⟨(R u7 Z722 7),Z4985,(R (R Z7757 u28 28) u116 116),(R u7 Z722 7)⟩,⟨Z1746,(R (R Z5561 u93 93) u109 109),Z1746,Z1746⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6046,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4266,(R Z6818 u85 85),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4544,Z7003,(R u65 Z28 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5310,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z5675 u43 43) u107 107),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6344 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4745 u76 76),Z7458,(R u7 Z302 7)⟩,⟨Z1223,(R (R Z5425 u91 91) u93 93),Z1223,Z1223⟩,⟨Z2260,(R Z5782 u127 127),Z2260,Z2260⟩,⟨Z3475,Z6512,Z3475,Z3475⟩⟩,⟨⟨Z496,(R (R (R Z4873 u43 43) u76 76) u107 107),(R Z7652 u85 85),Z496⟩,⟨Z1606,(R (R Z5498 u91 91) u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z5863 u117 117),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4004 u76 76),(R (R Z6682 u104 104) u116 116),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨Z770,(R Z5041 u127 127),Z7775,Z770⟩,⟨(R Z1787 u43 43),(R (R Z5580 u93 93) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2832,(R Z6082 u104 104),Z2832,Z2832⟩,⟨(R (R Z4340 u91 91) u109 109),(R Z6847 u28 28),(R (R Z4340 u91 91) u109 109),(R (R Z4340 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4602 u43 43) u107 107),(R Z7227 u85 85),(R u65 Z64 65)⟩,⟨Z1079,(R Z5344 u109 109),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5702 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z6384 u104 104),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4793 u76 76),Z7516,(R u71 Z330 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5442 u91 91) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,(R (R Z5799 u43 43) u107 107),Z2310,Z2310⟩,⟨Z3548,(R (R Z6550 u28 28) u104 104),Z3548,Z3548⟩⟩,⟨⟨Z605,(R (R Z4897 u76 76) u127 127),(R (R Z7692 u28 28) u104 104),Z605⟩,⟨(R u1 Z1663 1),(R Z5514 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z5972,Z2652,Z2652⟩,⟨Z4083,Z6725,Z4083,Z4083⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5218 u91 91) u117 117),(R Z7792 u116 116),(R Z805 u76 76)⟩,⟨Z1820,(R (R Z5608 u43 43) u107 107),Z1820,Z1820⟩,⟨Z2884,(R Z6194 u28 28),Z2884,Z2884⟩,⟨(R (R (R Z4387 u43 43) u93 93) u107 107),Z6865,(R (R (R Z4387 u43 43) u93 93) u107 107),(R (R (R Z4387 u43 43) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z4640 u109 109),(R Z7320 u85 85),Z141⟩,⟨(R u7 Z1132 7),Z5368,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,(R Z5739 u117 117),Z2036,Z2036⟩,⟨Z3352,Z6424,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z7578 u28 28),(R u71 Z362 71)⟩,⟨Z1433,(R Z5459 u91 91),Z1433,Z1433⟩,⟨Z2454,(R (R (R Z5815 u43 43) u107 107) u127 127),Z2454,Z2454⟩,⟨Z3663,(R Z6594 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R Z4952 u91 91) u93 93),(R (R Z7739 u28 28) u116 116),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1712,(R Z5536 u93 93),Z1712,Z1712⟩,⟨Z2672,Z6006,Z2672,Z2672⟩,⟨Z4228,(R Z6777 u116 116),Z4228,Z4228⟩⟩,⟨⟨(R Z885 u20 20),Z5247,Z7822,(R Z885 u20 20)⟩,⟨Z1836,(R Z5629 u109 109),Z1836,Z1836⟩,⟨(R u57 Z2946 57),Z6244,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4428,(R Z6934 u85 85),Z4428,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4496,(R Z6982 u28 28),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),Z5293,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1895,(R Z5659 u117 117),Z1895,Z1895⟩,⟨Z3018,Z6308,Z3018,Z3018⟩⟩,⟨⟨Z268,(R Z4708 u127 127),(R Z7428 u85 85),Z268⟩,⟨Z1197,Z5409,Z1197,Z1197⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R Z5762 u109 109),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3428,(R Z6480 u85 85),Z3428,Z3428⟩⟩,⟨⟨(R u74 Z476 74),(R Z4852 u76 76),(R Z7634 u85 85),(R u74 Z476 74)⟩,⟨Z1569,(R (R Z5482 u91 91) u109 109),Z1569,Z1569⟩,⟨(R u121 Z2541 121),Z5850,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3824,(R Z6648 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4993 u43 43) u107 107),(R (R Z7762 u28 28) u104 104),(R u71 Z736 71)⟩,⟨Z1753,(R Z5566 u93 93),Z1753,Z1753⟩,⟨(R u126 Z2813 126),(R Z6054 u85 85),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4284 u109 109),(R Z6826 u85 85),(R Z4284 u109 109),(R Z4284 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4554 u43 43) u107 107),(R Z7007 u116 116),(R u65 Z32 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5314 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1956,(R (R (R Z5679 u43 43) u107 107) u127 127),Z1956,Z1956⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6354 u85 85),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4750 u76 76) u127 127),(R Z7489 u85 85),(R u7 Z317 7)⟩,⟨Z1228,(R (R Z5429 u91 91) u93 93),Z1228,Z1228⟩,⟨Z2279,Z5786,Z2279,Z2279⟩,⟨Z3500,Z6524,Z3500,Z3500⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4882 u76 76) u109 109) u127 127),(R Z7657 u85 85),(R Z518 u43 43)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5502 u91 91) u127 127),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2610 u116 116),(R Z5868 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R Z4024 u76 76),Z6692,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨Z777,(R Z5055 u127 127),Z7779,Z777⟩,⟨(R Z1791 u43 43),(R Z5584 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2840,(R Z6096 u116 116),Z2840,Z2840⟩,⟨(R Z4360 u91 91),(R Z6851 u104 104),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4610 u43 43) u107 107),(R Z7251 u28 28),(R u65 Z68 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5352,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),(R Z5706 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,(R Z6396 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z334,(R (R Z4801 u76 76) u91 91),(R (R Z7526 u28 28) u104 104),Z334⟩,⟨(R u74 Z1322 74),(R (R Z5446 u91 91) u109 109),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z5803 u43 43) u107 107) u117 117),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3610,(R Z6558 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z618,(R Z4901 u76 76),Z7701,Z618⟩,⟨(R u1 Z1677 1),(R Z5518 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2658,Z5980,Z2658,Z2658⟩,⟨Z4100,Z6755,Z4100,Z4100⟩⟩,⟨⟨(R Z810 u76 76),(R Z5223 u93 93),(R Z7796 u116 116),(R Z810 u76 76)⟩,⟨Z1824,Z5614,Z1824,Z1824⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6204,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨(R Z4396 u93 93),(R Z6869 u104 104),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4652,(R (R Z7333 u28 28) u85 85),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),Z5380,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,(R Z5743 u117 117),Z2047,Z2047⟩,⟨Z3359,Z6434,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z368 71),(R Z4832 u76 76),(R Z7591 u28 28),(R u71 Z368 71)⟩,⟨Z1458,(R (R Z5465 u91 91) u109 109),Z1458,Z1458⟩,⟨Z2472,(R Z5821 u109 109),Z2472,Z2472⟩,⟨Z3689,Z6602,Z3689,Z3689⟩⟩,⟨⟨Z680,(R Z4959 u91 91),(R (R Z7743 u28 28) u104 104),Z680⟩,⟨Z1726,(R (R Z5541 u93 93) u127 127),Z1726,Z1726⟩,⟨Z2680,Z6014,Z2680,Z2680⟩,⟨(R Z4240 u117 117),(R Z6791 u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z899,(R (R Z5259 u43 43) u107 107),(R Z7828 u116 116),Z899⟩,⟨Z1848,(R Z5634 u117 117),Z1848,Z1848⟩,⟨(R u121 Z2950 121),Z6260,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4436 u43 43) u107 107),(R Z6949 u28 28),(R (R Z4436 u43 43) u107 107),(R (R Z4436 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4524 u109 109),(R Z6993 u28 28),(R u65 Z19 65)⟩,⟨(R u84 Z1001 84),Z5301,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5667,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3029 57),Z6316,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z287,(R (R Z4720 u117 117) u127 127),(R (R Z7448 u28 28) u104 104),Z287⟩,⟨Z1206,(R Z5417 u127 127),Z1206,Z1206⟩,⟨Z2242,Z5771,Z2242,Z2242⟩,⟨Z3445,(R Z6492 u85 85),Z3445,Z3445⟩⟩,⟨⟨(R u74 Z486 74),(R Z4861 u76 76),(R (R Z7641 u85 85) u116 116),(R u74 Z486 74)⟩,⟨Z1578,(R Z5488 u91 91),Z1578,Z1578⟩,⟨(R Z2556 u117 117),Z5855,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3868,(R Z6656 u104 104),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5026 u43 43) u107 107),(R (R Z7766 u28 28) u116 116),(R u71 Z745 71)⟩,⟨Z1758,(R Z5572 u93 93),Z1758,Z1758⟩,⟨(R Z2821 u117 117),(R Z6064 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4304,(R Z6839 u28 28),Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4580,(R Z7176 u85 85),(R u1 Z36 1)⟩,⟨Z1038,(R (R Z5323 u91 91) u117 117),Z1038,Z1038⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5694 u117 117),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6362 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4772 u76 76),(R (R Z7502 u28 28) u85 85),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R Z5433 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2289 u107 107),(R (R (R Z5791 u43 43) u107 107) u109 109),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3506,Z6532,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4886 u76 76),(R (R Z7671 u85 85) u116 116),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1640,(R Z5506 u91 91),Z1640,Z1640⟩,⟨Z2619,(R Z5872 u127 127),Z2619,Z2619⟩,⟨(R Z4044 u76 76),Z6708,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨Z783,Z5196,Z7783,Z783⟩,⟨Z1803,(R (R Z5589 u43 43) u107 107),Z1803,Z1803⟩,⟨Z2857,Z6174,Z2857,Z2857⟩,⟨(R (R Z4365 u91 91) u127 127),Z6856,(R (R Z4365 u91 91) u127 127),(R (R Z4365 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4615 u43 43) u107 107),(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,Z5357,Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R (R (R Z5721 u43 43) u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3321,Z6408,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4807 u76 76) u91 91),Z7535,(R u7 Z338 7)⟩,⟨Z1353,(R (R Z5450 u91 91) u117 117),Z1353,Z1353⟩,⟨Z2425,(R (R (R Z5807 u43 43) u107 107) u117 117),Z2425,Z2425⟩,⟨Z3635,(R Z6566 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z625,Z4924,Z7727,Z625⟩,⟨(R u65 Z1694 65),(R Z5522 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),Z5988,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4116,(R Z6767 u85 85),Z4116,Z4116⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5234 u93 93) u127 127),(R Z7803 u104 104),(R u1 Z825 1)⟩,⟨Z1828,(R (R Z5619 u43 43) u107 107),Z1828,Z1828⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6216 u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4406 u93 93) u117 117),(R Z6875 u104 104),(R (R Z4406 u93 93) u117 117),(R (R Z4406 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨Z194,Z4668,(R (R Z7357 u28 28) u104 104),Z194⟩,⟨(R u7 Z1148 7),(R (R Z5384 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,(R Z5748 u117 117),Z2055,Z2055⟩,⟨Z3376,(R Z6444 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4837 u76 76) u127 127),(R (R Z7595 u28 28) u116 116),(R u1 Z405 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5470 u91 91),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2487,(R (R Z5828 u109 109) u117 117),Z2487,Z2487⟩,⟨Z3696,(R Z6612 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z705,(R (R Z4965 u91 91) u127 127),(R Z7747 u28 28),Z705⟩,⟨Z1735,(R Z5549 u93 93),Z1735,Z1735⟩,⟨(R Z2691 u20 20),(R Z6022 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4248,Z6800,Z4248,Z4248⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5268 u43 43) u107 107),Z7841,(R u84 Z905 84)⟩,⟨(R Z1866 u104 104),(R Z5642 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2956 121),(R Z6276 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4453 u117 117),(R Z6957 u116 116),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4468 u127 127),(R Z6973 u85 85),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5277 u43 43) u107 107) u109 109),(R (R Z7846 u104 104) u116 116),(R Z938 u20 20)⟩,⟨Z1871,(R Z5647 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6292,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4691 u127 127),Z7367,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5389 u43 43) u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R (R Z5754 u43 43) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,(R (R Z6456 u28 28) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R Z4843 u76 76),(R Z7603 u116 116),(R u65 Z424 65)⟩,⟨Z1554,(R (R (R Z5475 u43 43) u91 91) u107 107),Z1554,Z1554⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z5833 u109 109) u117 117),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3793,Z6628,Z3793,Z3793⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4978 u93 93) u127 127),(R (R Z7754 u28 28) u104 104),(R u7 Z716 7)⟩,⟨Z1741,(R (R (R Z5557 u43 43) u93 93) u107 107),Z1741,Z1741⟩,⟨Z2738,Z6036,Z2738,Z2738⟩,⟨(R Z4256 u91 91),Z6811,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4539 u117 117),(R Z7000 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z1010 84),(R Z5307 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,(R (R (R Z5672 u43 43) u107 107) u109 109),Z1928,Z1928⟩,⟨Z3071,(R Z6332 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z296,(R (R Z4736 u76 76) u91 91),Z7453,Z296⟩,⟨Z1217,(R (R (R (R Z5422 u43 43) u91 91) u93 93) u107 107),Z1217,Z1217⟩,⟨Z2257,(R Z5779 u117 117),Z2257,Z2257⟩,⟨Z3470,Z6506,Z3470,Z3470⟩⟩,⟨⟨(R u74 Z491 74),(R (R (R Z4870 u43 43) u76 76) u107 107),(R (R Z7649 u28 28) u85 85),(R u74 Z491 74)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5495 u91 91) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z5860,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z3992 u76 76) u91 91),(R Z6674 u104 104),(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨Z754,Z5037,Z7772,Z754⟩,⟨Z1763,(R (R Z5577 u93 93) u117 117),Z1763,Z1763⟩,⟨Z2829,Z6074,Z2829,Z2829⟩,⟨(R Z4322 u91 91),(R Z6844 u28 28),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4596 u43 43) u107 107),(R Z7203 u85 85),(R u1 Z45 1)⟩,⟨Z1049,(R (R Z5336 u93 93) u117 117),Z1049,Z1049⟩,⟨Z1977,Z5699,Z1977,Z1977⟩,⟨Z3229,Z6376,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z327 71),(R Z4782 u76 76),(R (R Z7510 u85 85) u116 116),(R u71 Z327 71)⟩,⟨(R u121 Z1271 121),(R Z5438 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2294 u76 76),(R (R Z5796 u43 43) u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3545,(R Z6544 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z564,(R (R Z4893 u76 76) u127 127),(R Z7682 u85 85),Z564⟩,⟨(R Z1657 u128 128),(R Z5511 u93 93),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2630,Z5966,Z2630,Z2630⟩,⟨Z4072,(R Z6719 u85 85),Z4072,Z4072⟩⟩,⟨⟨Z799,(R Z5210 u91 91),(R (R Z7789 u104 104) u116 116),Z799⟩,⟨(R Z1817 u107 107),Z5601,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2876 u127 127),(R Z6188 u85 85),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4376 u93 93),(R Z6861 u116 116),(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4628 u109 109),(R Z7295 u85 85),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1127 u85 85) u94 94),Z5363,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u71 Z2023 71),(R (R Z5731 u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3327,Z6418,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4813 u76 76) u93 93),(R Z7571 u85 85),(R u7 Z343 7)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R (R Z5455 u43 43) u91 91) u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R (R Z5812 u43 43) u107 107) u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3647,(R Z6584 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4939,(R (R Z7736 u28 28) u104 104),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1703 65),(R (R Z5531 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,Z5998,Z2668,Z2668⟩,⟨(R (R Z4219 u43 43) u107 107),Z6773,(R (R Z4219 u43 43) u107 107),(R (R Z4219 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5243 u117 117),(R Z7813 u116 116),(R u65 Z847 65)⟩,⟨Z1833,(R Z5625 u109 109),Z1833,Z1833⟩,⟨(R u57 Z2940 57),Z6232,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4416 u93 93),Z6917,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4484 u109 109),(R Z6978 u85 85),(R u1 Z12 1)⟩,⟨Z943,(R (R (R Z5284 u43 43) u107 107) u127 127),Z943,Z943⟩,⟨Z1888,(R Z5651 u127 127),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6300,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z262,Z4700,Z7392,Z262⟩,⟨Z1182,(R Z5402 u127 127),Z1182,Z1182⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z5758 u43 43) u107 107),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3422,(R Z6472 u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),(R Z4847 u76 76),Z7622,(R u65 Z431 65)⟩,⟨Z1564,(R (R (R Z5479 u43 43) u91 91) u107 107),Z1564,Z1564⟩,⟨(R u57 Z2515 57),(R Z5842 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3800,Z6638,Z3800,Z3800⟩⟩,⟨⟨(R u7 Z723 7),Z4986,(R (R Z7759 u28 28) u104 104),(R u7 Z723 7)⟩,⟨Z1749,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1749,Z1749⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6048,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4272,(R Z6820 u85 85),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4548,(R Z7004 u104 104),(R u65 Z29 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5311 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z5676 u43 43) u107 107) u117 117),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6348,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4746 u76 76),(R Z7469 u104 104),(R u7 Z306 7)⟩,⟨(R u84 Z1225 84),(R (R Z5426 u91 91) u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2261,(R Z5783 u117 117),Z2261,Z2261⟩,⟨Z3488,(R Z6514 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z499,(R (R (R Z4874 u43 43) u76 76) u107 107),(R Z7653 u85 85),Z499⟩,⟨Z1614,(R (R Z5499 u91 91) u117 117),Z1614,Z1614⟩,⟨Z2596,(R Z5864 u117 117),Z2596,Z2596⟩,⟨(R Z4008 u76 76),(R (R Z6684 u104 104) u116 116),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨Z771,Z5049,Z7776,Z771⟩,⟨Z1788,(R (R Z5581 u93 93) u117 117),Z1788,Z1788⟩,⟨Z2833,(R Z6084 u104 104),Z2833,Z2833⟩,⟨(R Z4344 u91 91),Z6848,(R Z4344 u91 91),(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4604 u43 43) u107 107),(R Z7232 u85 85),(R u65 Z65 65)⟩,⟨Z1082,Z5345,Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z5703 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6386,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4794 u76 76),Z7518,(R u71 Z331 71)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5443 u91 91),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2313,(R (R Z5800 u43 43) u107 107),Z2313,Z2313⟩,⟨Z3550,(R (R Z6552 u28 28) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z606,(R (R Z4898 u76 76) u117 117),(R Z7693 u28 28),Z606⟩,⟨(R u1 Z1666 1),(R Z5515 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z5974,Z2655,Z2655⟩,⟨(R (R Z4088 u43 43) u107 107),Z6728,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨(R Z806 u76 76),(R Z5220 u91 91),Z7793,(R Z806 u76 76)⟩,⟨Z1821,Z5611,Z1821,Z1821⟩,⟨Z2885,(R Z6196 u28 28),Z2885,Z2885⟩,⟨(R (R (R Z4388 u43 43) u93 93) u107 107),Z6866,(R (R (R Z4388 u43 43) u93 93) u107 107),(R (R (R Z4388 u43 43) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4644 u109 109),(R Z7322 u28 28),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z5373 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,Z5740,Z2041,Z2041⟩,⟨Z3353,Z6428,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4824 u76 76) u93 93),(R Z7588 u28 28),(R u71 Z363 71)⟩,⟨(R u84 Z1435 84),(R Z5462 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2459,(R (R (R Z5816 u43 43) u107 107) u127 127),Z2459,Z2459⟩,⟨Z3666,(R Z6596 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R Z4953 u91 91),(R Z7740 u28 28),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1718,(R Z5537 u93 93),Z1718,Z1718⟩,⟨Z2674,Z6008,Z2674,Z2674⟩,⟨Z4232,(R Z6783 u28 28),Z4232,Z4232⟩⟩,⟨⟨(R Z887 u20 20),Z5248,(R Z7823 u104 104),(R Z887 u20 20)⟩,⟨Z1837,(R (R Z5631 u109 109) u127 127),Z1837,Z1837⟩,⟨(R u57 Z2947 57),(R Z6248 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4432,Z6937,Z4432,Z4432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4506,Z6983,(R u1 Z16 1)⟩,⟨(R u84 Z997 84),Z5298,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,Z5660,Z1897,Z1897⟩,⟨(R u57 Z3019 57),(R Z6310 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z269,(R Z4711 u117 117),Z7435,Z269⟩,⟨Z1198,(R Z5411 u127 127),Z1198,Z1198⟩,⟨(R u74 Z2166 74),(R Z5763 u109 109),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3430,(R Z6484 u85 85),Z3430,Z3430⟩⟩,⟨⟨(R u74 Z483 74),(R Z4854 u76 76),(R Z7636 u85 85),(R u74 Z483 74)⟩,⟨Z1571,(R (R Z5483 u91 91) u109 109),Z1571,Z1571⟩,⟨(R u121 Z2542 121),(R Z5852 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3825,Z6650,Z3825,Z3825⟩⟩,⟨⟨(R u71 Z739 71),(R Z5001 u127 127),(R Z7763 u28 28),(R u71 Z739 71)⟩,⟨Z1754,(R (R Z5568 u93 93) u117 117),Z1754,Z1754⟩,⟨(R u126 Z2815 126),(R Z6056 u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4292,Z6830,Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4560 u109 109),(R Z7017 u104 104),(R u65 Z33 65)⟩,⟨Z1025,(R Z5316 u91 91),Z1025,Z1025⟩,⟨Z1957,(R (R Z5686 u109 109) u127 127),Z1957,Z1957⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6356 u85 85),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4769 u76 76) u91 91),(R Z7491 u28 28),(R u71 Z318 71)⟩,⟨Z1232,(R (R (R Z5430 u91 91) u93 93) u127 127),Z1232,Z1232⟩,⟨Z2280,(R Z5787 u127 127),Z2280,Z2280⟩,⟨Z3501,(R Z6526 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z519 u43 43),(R Z4883 u76 76),(R (R Z7658 u85 85) u116 116),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5503 u91 91) u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2611,(R Z5869 u117 117),Z2611,Z2611⟩,⟨(R Z4028 u76 76),(R Z6694 u116 116),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨Z779,(R Z5056 u127 127),(R Z7780 u116 116),Z779⟩,⟨Z1792,(R (R Z5585 u93 93) u127 127),Z1792,Z1792⟩,⟨Z2848,Z6100,Z2848,Z2848⟩,⟨(R Z4361 u91 91),Z6853,(R Z4361 u91 91),(R Z4361 u91 91)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4611 u43 43) u107 107),(R (R Z7252 u28 28) u104 104),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5353,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),(R Z5707 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,Z6398,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4802 u76 76) u91 91),Z7531,(R u7 Z335 7)⟩,⟨(R u74 Z1328 74),(R Z5447 u91 91),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2401,(R (R Z5804 u43 43) u107 107),Z2401,Z2401⟩,⟨Z3613,(R Z6560 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z620,(R (R Z4902 u76 76) u127 127),(R Z7703 u116 116),Z620⟩,⟨(R u1 Z1678 1),(R Z5519 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2659,(R Z5982 u85 85),Z2659,Z2659⟩,⟨Z4104,Z6758,Z4104,Z4104⟩⟩,⟨⟨(R u1 Z814 1),(R Z5224 u93 93),(R Z7798 u104 104),(R u1 Z814 1)⟩,⟨Z1825,(R Z5616 u127 127),Z1825,Z1825⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6208,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨(R Z4400 u93 93),Z6871,(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4656,(R Z7334 u85 85),(R u84 Z183 84)⟩,⟨(R u7 Z1143 7),(R Z5381 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,Z5744,Z2052,Z2052⟩,⟨Z3372,Z6438,Z3372,Z3372⟩⟩,⟨⟨Z387,(R Z4833 u76 76),(R (R Z7592 u28 28) u104 104),Z387⟩,⟨Z1459,(R Z5466 u91 91),Z1459,Z1459⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z5822 u109 109) u127 127),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3690,Z6604,Z3690,Z3690⟩⟩,⟨⟨(R u74 Z683 74),(R Z4960 u91 91),(R Z7744 u28 28),(R u74 Z683 74)⟩,⟨Z1729,(R (R (R Z5542 u43 43) u93 93) u107 107),Z1729,Z1729⟩,⟨Z2683,Z6016,Z2683,Z2683⟩,⟨Z4243,(R Z6794 u85 85),Z4243,Z4243⟩⟩,⟨⟨(R u84 Z901 84),Z5262,(R Z7832 u116 116),(R u84 Z901 84)⟩,⟨Z1853,Z5636,Z1853,Z1853⟩,⟨(R u121 Z2951 121),Z6264,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4440 u109 109),Z6950,(R Z4440 u109 109),(R Z4440 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4528,(R Z6995 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z1002 84),(R Z5303 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5668 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3031 57),Z6320,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z288,Z4724,(R Z7449 u28 28),Z288⟩,⟨(R Z1207 u20 20),(R (R Z5418 u91 91) u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2253,Z5774,Z2253,Z2253⟩,⟨Z3446,(R Z6494 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z4862 u76 76),(R Z7642 u85 85),(R (R u74 Z487 74) u76 76)⟩,⟨Z1579,(R Z5489 u91 91),Z1579,Z1579⟩,⟨Z2560,(R Z5856 u127 127),Z2560,Z2560⟩,⟨Z3966,Z6664,Z3966,Z3966⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5027 u43 43) u107 107),(R Z7767 u28 28),(R u71 Z746 71)⟩,⟨Z1759,(R (R Z5573 u93 93) u117 117),Z1759,Z1759⟩,⟨Z2825,Z6066,Z2825,Z2825⟩,⟨Z4308,(R Z6840 u28 28),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4591 u43 43) u107 107) u109 109),Z7179,(R u1 Z38 1)⟩,⟨Z1041,(R (R Z5326 u91 91) u127 127),Z1041,Z1041⟩,⟨(R (R Z1972 u104 104) u110 110),Z5695,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3197 126),(R Z6364 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4775 u43 43) u76 76) u107 107),(R Z7503 u85 85),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R (R (R Z5792 u43 43) u107 107) u109 109) u117 117),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3517,(R Z6534 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4887 u76 76),(R Z7672 u85 85),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1649,(R (R Z5507 u91 91) u127 127),Z1649,Z1649⟩,⟨Z2620,Z5954,Z2620,Z2620⟩,⟨(R (R Z4048 u76 76) u127 127),(R Z6710 u116 116),(R (R Z4048 u76 76) u127 127),(R (R Z4048 u76 76) u127 127)⟩⟩,⟨⟨Z787,(R (R Z5199 u43 43) u107 107),Z7784,Z787⟩,⟨(R Z1813 u107 107),Z5591,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2858,Z6176,Z2858,Z2858⟩,⟨(R (R Z4367 u91 91) u127 127),Z6857,(R (R Z4367 u91 91) u127 127),(R (R Z4367 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4616 u43 43) u107 107),(R Z7256 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,Z5358,Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R (R Z5722 u43 43) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3322,(R Z6410 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4808 u76 76) u91 91),(R Z7537 u116 116),(R u7 Z339 7)⟩,⟨Z1355,(R Z5451 u91 91),Z1355,Z1355⟩,⟨(R Z2427 u43 43),(R (R Z5808 u43 43) u107 107),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3641,(R Z6568 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z626,Z4935,(R Z7728 u116 116),Z626⟩,⟨(R u65 Z1695 65),(R (R (R Z5523 u43 43) u93 93) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),(R Z5990 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4192,(R Z6769 u28 28),Z4192,Z4192⟩⟩,⟨⟨(R u1 Z828 1),Z5236,(R Z7806 u116 116),(R u1 Z828 1)⟩,⟨Z1829,(R (R (R Z5621 u43 43) u107 107) u117 117),Z1829,Z1829⟩,⟨(R (R Z2928 u104 104) u128 128),Z6218,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R (R Z4407 u93 93) u117 117),(R (R Z6876 u104 104) u116 116),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4679 u117 117),(R Z7358 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5385 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2056,Z5750,Z2056,Z2056⟩,⟨Z3378,Z6446,Z3378,Z3378⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4838 u76 76),(R Z7596 u28 28),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5471 u91 91),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5829 u109 109),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3725,Z6614,Z3725,Z3725⟩⟩,⟨⟨(R u7 Z707 7),(R Z4966 u93 93),(R (R Z7749 u28 28) u104 104),(R u7 Z707 7)⟩,⟨Z1736,(R (R Z5550 u93 93) u127 127),Z1736,Z1736⟩,⟨(R Z2692 u20 20),(R Z6024 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R Z4251 u127 127),Z6803,(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩,⟨⟨(R u84 Z906 84),Z5271,(R Z7842 u116 116),(R u84 Z906 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5643 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2957 121),Z6280,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4456 u117 117),(R Z6959 u85 85),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37381 ok37381)
