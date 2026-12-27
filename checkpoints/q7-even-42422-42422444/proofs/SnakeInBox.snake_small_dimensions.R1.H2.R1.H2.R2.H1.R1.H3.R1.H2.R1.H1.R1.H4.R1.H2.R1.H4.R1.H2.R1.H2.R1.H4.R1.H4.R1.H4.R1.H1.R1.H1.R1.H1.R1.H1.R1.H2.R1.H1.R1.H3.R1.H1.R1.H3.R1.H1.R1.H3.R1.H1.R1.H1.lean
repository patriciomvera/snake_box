import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35024 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770966892568) (lf 828753600967917590) (lf 90117)) (node (lf 55528357404677) (lf 7114244120) (lf 55528357404677) (lf 55528357404677)) (node (lf 8117504253868195217548) (lf 1117004865827848268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 891789696731021320) (lf 2056403) (lf 2056403))) (node (node (lf 42333143965709) (lf 94565113888779) (lf 891809493980594208) (lf 42333143965709)) (node (lf 7449600047) (lf 94562832252972) (lf 7449600047) (lf 7449600047)) (node (lf 1835225) (lf 138001460477960) (lf 1835225) (lf 1835225)) (node (lf 3162371) (lf 891803990382395400) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 126453166161992) (lf 972891879862042662) (lf 29139004497941)) (node (lf 11732417495893935505438) (lf 7114129460) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9445746397715736690848) (lf 1130534358420930582) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3408169) (lf 7231790286609372577804) (lf 3408169) (lf 3408169))) (node (node (lf 4228128799) (lf 864785690750451736) (lf 972891881875308612) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 918839882200711232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032805) (lf 16845832368) (lf 8121032805) (lf 8121032805)) (node (lf 3424599) (lf 7231844334202947633172) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335431) (lf 9060384792) (lf 7305793441184017317910) (lf 1335431)) (node (lf 7046733833) (lf 8264916049926136627228) (lf 7046733833) (lf 7046733833)) (node (lf 14027448523) (lf 1117019159478976596) (lf 14027448523) (lf 14027448523)) (node (lf 974951) (lf 999880487445102600) (lf 974951) (lf 974951))) (node (node (lf 7527046286980775231620) (lf 123154362794036) (lf 8560289137286418513952) (lf 7527046286980775231620)) (node (lf 11363716796102272647188) (lf 918828887084433452) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1126021967399051466) (lf 1130485979237498892) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3227913) (lf 14496956424) (lf 3227913) (lf 3227913))) (node (node (lf 47830836387863) (lf 7114227723) (lf 127555698294888) (lf 47830836387863)) (node (lf 141300197744801) (lf 119852807929908) (lf 141300197744801) (lf 141300197744801)) (node (lf 107598678058756990325784612) (lf 138004279394330) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506485) (lf 882782497342177292) (lf 3506485) (lf 3506485))) (node (node (lf 53328528793629) (lf 123151745187864) (lf 8560289163674697580624) (lf 53328528793629)) (node (lf 57729259970569) (lf 1116998268757917760) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545428901930) (lf 138002669437008) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375461) (lf 7453232284685629177876) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483200005) (lf 85765396856843) (lf 96767760924698) (lf 2483200005)) (node (lf 102266058326154) (lf 837755298235498524) (lf 102266058326154) (lf 102266058326154)) (node (lf 5436448785) (lf 1026940568922259546) (lf 5436448785) (lf 5436448785)) (node (lf 9445854497302812360888) (lf 87963077918728) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 927828394321723526) (lf 102263641767994) (lf 891813892295540772) (lf 927828394321723526)) (node (lf 1107989974287270054) (lf 8486484153190006341676) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 105784551419033653416149022) (lf 1130485979774369812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 936856480001851400) (lf 3195157) (lf 3195157))) (node (node (lf 50029725442067) (lf 1035947770391609434) (lf 1044957171152650334) (lf 50029725442067)) (node (lf 5033730115) (lf 125351439925300) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 1130496975964553252) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454621) (lf 918839882200645656) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291233317385788735498) (lf 125351037141064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960527) (lf 138003206406212) (lf 7449960527) (lf 7449960527)) (node (lf 3457393) (lf 972881983049285652) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1368199) (lf 1008892084880637963) (lf 107764488110106) (lf 1368199)) (node (lf 130304007577765) (lf 85769021194268) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151171) (lf 138004682154094) (lf 5839151171) (lf 5839151171)) (node (lf 1941725) (lf 118757993480200) (lf 1941725) (lf 1941725))) (node (node (lf 1543675923) (lf 105562176667712) (lf 118759068319782) (lf 1543675923)) (node (lf 1126004373065261226) (lf 105557948629044) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 123710025179345) (lf 137998775828502) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326235) (lf 1044949469739221000) (lf 3326235) (lf 3326235))) (node (node (lf 1279038238836817932) (lf 136347495776267) (lf 1044946176573243466) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 1008908577555513402) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 1130511269750145062) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 7231799298206673846292) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 136347495497752) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301387) (lf 126450951569480) (lf 121510062301387) (lf 121510062301387)) (node (lf 958547) (lf 999913474338046032) (lf 958547) (lf 958547)) (node (lf 3391869) (lf 8560289130689348747284) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548875) (lf 94560952975371) (lf 972870988067061782) (lf 548875)) (node (lf 125355869642914) (lf 119853881704472) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854109071898083468) (lf 126450683002964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 81365605449736) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 102258474123275) (lf 891813892027105312) (lf 81000833945388945089052676)) (node (lf 11879678096) (lf 1008900880973856812) (lf 11879678096) (lf 11879678096)) (node (lf 16644833497) (lf 138002265882632) (lf 16644833497) (lf 16644833497)) (node (lf 3227907) (lf 1071947978161569800) (lf 3227907) (lf 3227907))) (node (node (lf 83417800140907063963435012) (lf 981896874993221643) (lf 855780697632653354) (lf 83417800140907063963435012)) (node (lf 105565935583390) (lf 1008918473160097844) (lf 105565935583390) (lf 105565935583390)) (node (lf 6778806339) (lf 138000118136858) (lf 6778806339) (lf 6778806339)) (node (lf 3195179) (lf 972858892767887372) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 981879282806915096) (lf 1044953873959944260) (lf 6375596059)) (node (lf 113263053914246) (lf 105560230395968) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121032777) (lf 138001998282822) (lf 8121032777) (lf 8121032777)) (node (lf 3440987) (lf 8560009907512451268628) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597579) (lf 9328836632) (lf 7674737329858134196246) (lf 1597579)) (node (lf 58826892337187) (lf 864776894657495068) (lf 58826892337187) (lf 58826892337187)) (node (lf 13893198023) (lf 119853881704534) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 720658405899026440) (lf 2040055) (lf 2040055))) (node (node (lf 385055) (lf 126452897726516) (lf 7305658340891777351716) (lf 385055)) (node (lf 12416606359) (lf 94563772039212) (lf 12416606359) (lf 12416606359)) (node (lf 14832853197) (lf 747674511809495052) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 111063023042568) (lf 3195149) (lf 3195149))) (node (node (lf 10256777031044682629126) (lf 119855827861590) (lf 936856486444400708) (lf 10256777031044682629126)) (node (lf 106115288670369) (lf 7114244148) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909316706469) (lf 1130496975696117792) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440955) (lf 999876089398640652) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293661) (lf 136347495333912) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101532530700077023240) (lf 9150566950839874437184) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906676909) (lf 1130511271360757822) (lf 15906676909) (lf 15906676909)) (node (lf 3506533) (lf 8560036929110215540756) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 837755301926486044) (lf 118757993480218) (lf 11074117765)) (node (lf 164929764409380) (lf 918820090991411228) (lf 164929764409380) (lf 164929764409380)) (node (lf 123709085573325) (lf 1117015860944126048) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056379) (lf 12348243976) (lf 2056379) (lf 2056379))) (node (node (lf 5435957261) (lf 1026922978950807610) (lf 972881984123027492) (lf 5435957261)) (node (lf 1107989973884518550) (lf 9150593961442522431532) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1008928926708908190) (lf 1103473178103300116) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 909835981346619400) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 123152416636939) (lf 909834889216999492) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 864793387868880954) (lf 13356277955) (lf 13356277955)) (node (lf 65427854647335) (lf 1130511269615927332) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211591) (lf 792727002301153292) (lf 3211591) (lf 3211591))) (node (node (lf 1008911880453079184) (lf 1008911876090232856) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 927853687049044106) (lf 119852807929928) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902862) (lf 936857581996605510) (lf 16040902862) (lf 16040902862)) (node (lf 3359091) (lf 8191237155624174780436) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4899086345) (lf 1116978478555529244) (lf 936856480001851418) (lf 4899086345)) (node (lf 130303739076749) (lf 1026906483659030556) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 137998641561608) (lf 14698569875) (lf 14698569875)) (node (lf 7986864223) (lf 765702099425329160) (lf 7986864223) (lf 7986864223))) (node (node (lf 5570224147) (lf 1026926277485690944) (lf 891813892429758502) (lf 5570224147)) (node (lf 12685107373) (lf 981890277923356724) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490593) (lf 1130496975025029142) (lf 141302345490593) (lf 141302345490593)) (node (lf 3490077) (lf 1044957166320730120) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638221) (lf 837755296490422296) (lf 1071971072872398928) (lf 103914654638221)) (node (lf 125907840311491) (lf 1008908577555529786) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1130517866820010022) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178833) (lf 8559964871516177481748) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 1035940071326973976) (lf 15235080355) (lf 15235080355)) (node (lf 130305886871749) (lf 1035940071327039564) (lf 130305886871749) (lf 130305886871749)) (node (lf 811091) (lf 138003609223262) (lf 811091) (lf 811091)) (node (lf 3506557) (lf 6125039690877872898070) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102258473893899) (lf 118759068188694) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 1117015860944044056) (lf 125355869642884) (lf 125355869642884)) (node (lf 6376005711) (lf 1117012562409111636) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 96766955520008) (lf 958549) (lf 958549))) (node (node (lf 95118293049477) (lf 9060286516) (lf 7305793446681575456800) (lf 95118293049477)) (node (lf 3959857203) (lf 8412553061706957799468) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275530) (lf 138003608223752) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 891806189405683720) (lf 3318163) (lf 3318163))) (node (node (lf 85771907383428) (lf 9060401236) (lf 1044931881982558250) (lf 85771907383428)) (node (lf 175926223028256) (lf 1117004865827602484) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 138001863180314) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 792716007184711692) (lf 3375405) (lf 3375405))) (node (node (lf 10805829783) (lf 94565113888792) (lf 8560226107782356140102) (lf 10805829783)) (node (lf 44535120453701) (lf 1008911876090396736) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093924) (lf 127555160940648) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277151) (lf 7674584206371291693076) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 126452897726488) (lf 7674755344256643710998) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 85767678754844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 1117018059967332438) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583272) (lf 101165136265224) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187975) (lf 136348502523956) (lf 101166882258980) (lf 1187975)) (node (lf 16577405095) (lf 94565114216492) (lf 16577405095) (lf 16577405095)) (node (lf 14832738461) (lf 138001058463756) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 127555697704968) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 125353386082390) (lf 118760544796742) (lf 13745439023113)) (node (lf 7121298999747529801888) (lf 1035947767908483124) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003074085041039229124) (lf 1130511269347491872) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277119) (lf 828750301761896460) (lf 3277119) (lf 3277119))) (node (node (lf 87046200935750735069642768) (lf 102260353220632) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829174317131) (lf 1116998268758081600) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960551) (lf 138003206357054) (lf 7449960551) (lf 7449960551)) (node (lf 3441003) (lf 118759068172308) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221798021) (lf 85770967351324) (lf 101166210138138) (lf 13221798021)) (node (lf 97318390292645) (lf 918820091528314908) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912791199888) (lf 16845283354) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056413) (lf 127550328356872) (lf 2056413) (lf 2056413))) (node (node (lf 10805715085) (lf 102263910383674) (lf 8560181053094384680996) (lf 10805715085)) (node (lf 34638576050203) (lf 1116987273641803820) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610177917086) (lf 1130507970007253012) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408153) (lf 1044943972181000200) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 1035953267949748324) (lf 1044942878038360132) (lf 1286173)) (node (lf 13624729795) (lf 102260219117626) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 1130525563267301412) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 118759068106764) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 1116998268757737496) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 7114244168) (lf 1679437) (lf 1679437)) (node (lf 7449944145) (lf 1130525565549002822) (lf 7449944145) (lf 7449944145)) (node (lf 3408249) (lf 8191246162823429537812) (lf 3408249) (lf 3408249)))) (node (node (node (lf 106507) (lf 837764098019508268) (lf 792723705108398112) (lf 106507)) (node (lf 8707709976289488486540) (lf 9150566931048665137180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308434414017740820) (lf 16844537864) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014640652382) (lf 882795691481792520) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013707411) (lf 1116998270033264704) (lf 999900283486847014) (lf 12013707411)) (node (lf 12684992669) (lf 105560230330420) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 1103489670912180246) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244321) (lf 666609712409772044) (lf 3244321) (lf 3244321))) (node (node (lf 990879889489035404) (lf 85767678558232) (lf 8191237178713918963774) (lf 990879889489035404)) (node (lf 1026932878448541828) (lf 8412697184591615311930) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 138001058709546) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 882786895388688404) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 123151745450008) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 1117004865827684428) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 1130534363252768862) (lf 2023669) (lf 2023669)) (node (lf 3408255) (lf 7305631311597431685142) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 9060286488) (lf 936849887629803542) (lf 1335429)) (node (lf 126455045701766) (lf 136347495776280) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731147) (lf 1117015860944044116) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 891794094777597960) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 9328820276) (lf 8191246169420499304480) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 864785692227010604) (lf 12550824099) (lf 12550824099)) (node (lf 12765570287405265141786) (lf 138004682096648) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3514795) (lf 12349472776) (lf 3514795) (lf 3514795))) (node (node (lf 10470203524) (lf 123154631229524) (lf 107764488994884) (lf 10470203524)) (node (lf 106115691389105) (lf 125351037141044) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 114357061681178) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 747674506507796492) (lf 3375413) (lf 3375413))) (node (node (lf 14966579351) (lf 112155286732824) (lf 8781695123058330501190) (lf 14966579351)) (node (lf 44535120453641) (lf 981890277923536960) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 134703329247300) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440993) (lf 6272640663966070390804) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 136347495104523) (lf 999917874599149590) (lf 4630585349)) (node (lf 102815948431523) (lf 1035913683047710748) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465225) (lf 8412724223781565628506) (lf 5436465225) (lf 5436465225)) (node (lf 141303956185273) (lf 936831191234035720) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695883) (lf 864793392365174842) (lf 909823892758544420) (lf 1695883)) (node (lf 12013854871) (lf 1035922479141011500) (lf 12013854871) (lf 12013854871)) (node (lf 6510338135) (lf 1130514566540247052) (lf 6510338135) (lf 6510338135)) (node (lf 3260687) (lf 118760006991880) (lf 3260687) (lf 3260687))) (node (node (lf 1261025489527685128) (lf 136348770959446) (lf 1044949474571255888) (lf 1261025489527685128)) (node (lf 9445602264933327044768) (lf 1035951066443415604) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003074085041038983332) (lf 1130517866417356832) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440961) (lf 792723703766220812) (lf 3440961) (lf 3440961))) (node (node (lf 123705863954589) (lf 1035930175722176536) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829979607107) (lf 1035940071326974024) (lf 58829979607107) (lf 58829979607107)) (node (lf 909391) (lf 1130512371275055172) (lf 909391) (lf 909391)) (node (lf 3285391) (lf 909828289731313684) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 85767678558219) (lf 936839987327189018) (lf 188423)) (node (lf 130303739125925) (lf 981870486714220572) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 138001460928574) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 101165807435784) (lf 2105533) (lf 2105533))) (node (node (lf 14027071633) (lf 105562176553024) (lf 792727004045983782) (lf 14027071633)) (node (lf 1414162721943142426) (lf 102260353220660) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 193520556818464) (lf 1130512368053829652) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162395) (lf 999910174259494920) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 1117018061242564708) (lf 118760544862278) (lf 18143888187405)) (node (lf 15235375299) (lf 102261695512634) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 101166210785318) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162443) (lf 6051207677487115059220) (lf 3162443) (lf 3162443))) (node (node (lf 3422904355) (lf 119852807815192) (lf 3422904355) (lf 3422904355)) (node (lf 44535388872717) (lf 119853881704520) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337872) (lf 1130517869235929162) (lf 202317522337872) (lf 202317522337872)) (node (lf 3539321) (lf 8560226080294565445652) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1155211) (lf 94563637493771) (lf 7305658338692754096160) (lf 1155211)) (node (lf 4228243499) (lf 9150620974244193681436) (lf 4228243499) (lf 4228243499)) (node (lf 65426780905495) (lf 138000118136840) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018081) (lf 1071946878649925640) (lf 17249018081) (lf 17249018081))) (node (node (lf 945853788350218387) (lf 9328836680) (lf 7674728331454972461094) (lf 945853788350218387)) (node (lf 35738356244511) (lf 119852807815220) (lf 35738356244511) (lf 35738356244511)) (node (lf 9445746397716005191888) (lf 1130514567211335702) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227943) (lf 6272559594774731063308) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615890572) (lf 1035913683047514136) (lf 972886384317087812) (lf 8117414157133615890572)) (node (lf 1630279) (lf 1026922976736215098) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 1130514568553513002) (lf 7047274597) (lf 7047274597)) (node (lf 3490133) (lf 6051252713483388846100) (lf 3490133) (lf 3490133))) (node (node (lf 3557138469) (lf 136347495596056) (lf 3557138469) (lf 3557138469)) (node (lf 130306155323533) (lf 9150566957436944203852) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 720652908340805640) (lf 2023651) (lf 2023651)) (node (lf 3539327) (lf 792723704437309462) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 85763786211339) (lf 7231871356900223533078) (lf 155653)) (node (lf 125905692565667) (lf 136347495612440) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707800064226900869260) (lf 119852807929940) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 118756651139080) (lf 2056371) (lf 2056371))) (node (node (lf 42333143932933) (lf 1116987273641295883) (lf 118759068270624) (lf 42333143932933)) (node (lf 106114751766673) (lf 94563637559340) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644833497) (lf 138001863180296) (lf 16644833497) (lf 16644833497)) (node (lf 3187075) (lf 936839987327189000) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 9060565064) (lf 999917875672891430) (lf 46731190542357)) (node (lf 12953575611) (lf 136347495497780) (lf 12953575611) (lf 12953575611)) (node (lf 9445746396616225063072) (lf 137999446966298) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3424553) (lf 7305577262904345001996) (lf 3424553) (lf 3424553))) (node (node (lf 6375612447) (lf 94562832187416) (lf 8191291225207982391364) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 105558754000960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258185) (lf 138001461411902) (lf 7047258185) (lf 7047258185)) (node (lf 3490135) (lf 7305631310497920057364) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597575) (lf 5637341195) (lf 7674728322658879438870) (lf 1597575)) (node (lf 162734700544008) (lf 8412490002516081475612) (lf 162734700544008) (lf 162734700544008)) (node (lf 14027448519) (lf 136347495776340) (lf 14027448519) (lf 14027448519)) (node (lf 974935) (lf 1044916484389896200) (lf 974935) (lf 974935))) (node (node (lf 253969) (lf 123154631229492) (lf 6272640672762163413028) (lf 253969)) (node (lf 1387172460461588500) (lf 94563771940908) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1126020867820241098) (lf 137998104739852) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260681) (lf 127555160834056) (lf 3260681) (lf 3260681))) (node (node (lf 10256524826167014998022) (lf 136348502523988) (lf 130854233178222) (lf 10256524826167014998022)) (node (lf 106115557171377) (lf 123151745466420) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604253569890156580) (lf 138004682096666) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522869) (lf 891789696731136012) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732825) (lf 125351036878872) (lf 8781695128555888640080) (lf 35736342732825)) (node (lf 57729796874249) (lf 8412697187890150195264) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630361895557480490) (lf 138003608961118) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391845) (lf 7674593213570546450452) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 85771235524636) (lf 101165807435802) (lf 4630683653)) (node (lf 1417261) (lf 864776895999770652) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 1035947768177016922) (lf 6510223433) (lf 6510223433)) (node (lf 9445854497302812229816) (lf 90162369609736) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187857) (lf 102260219002891) (lf 936849888569327652) (lf 1187857)) (node (lf 1107989974287270038) (lf 9150566939844758159404) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123710025195727) (lf 137998641610772) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 118760409694216) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 119853881704459) (lf 1071984266475061352) (lf 50031738724379)) (node (lf 5033746499) (lf 126450951569460) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 138000521789476) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 7010510422517748121612) (lf 3178821) (lf 3178821))) (node (node (lf 864779649745649808) (lf 105558753935384) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 120410416455883) (lf 126450682986568) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960495) (lf 1130525565414785092) (lf 7449960495) (lf 7449960495)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 1026906486007955484) (lf 108863999754266) (lf 1630343)) (node (lf 103915728511117) (lf 1116978477548601372) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586627) (lf 137998104625160) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 999887084514967560) (lf 1941693) (lf 1941693))) (node (node (lf 1812111379) (lf 105558888153099) (lf 1044931881714122790) (lf 1812111379)) (node (lf 1126003273486450858) (lf 918839882200645684) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025179297) (lf 1130491477466808342) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375389) (lf 122060286967816) (lf 3375389) (lf 3375389))) (node (node (lf 88521223348365) (lf 136348770959466) (lf 118761215950928) (lf 88521223348365)) (node (lf 55531042086981) (lf 1026922976333430842) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 1103490771497566246) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375437) (lf 7305586274501646270484) (lf 3375437) (lf 3375437))) (node (node (lf 15235063971) (lf 112155823800344) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323595) (lf 136347495776328) (lf 130306155323595) (lf 130306155323595)) (node (lf 974947) (lf 1130525566220091472) (lf 974947) (lf 974947)) (node (lf 3416479) (lf 747680004065935382) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 9060122648) (lf 101166882144278) (lf 286739)) (node (lf 1026915284114751620) (lf 1117012562409111576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 136347495612500) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 720657306387382280) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 102263909990452) (lf 936849888300892192) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 94565113954348) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794139) (lf 138002668584968) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 96768432095240) (lf 3252619) (lf 3252619))) (node (node (lf 83418980732527781374738436) (lf 1008918473160097803) (lf 891809494651682858) (lf 83418980732527781374738436)) (node (lf 1581121) (lf 1026932871938015284) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 16845766682) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 8191020978444014092300) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 1008900880973791256) (lf 8560289157077627813956) (lf 4228112407)) (node (lf 126457193447558) (lf 918839882871832640) (lf 126457193447558) (lf 126457193447558)) (node (lf 991337) (lf 138002266718282) (lf 991337) (lf 991337)) (node (lf 3473755) (lf 792723704303091732) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 119852807421963) (lf 972886381230080022) (lf 1335443)) (node (lf 58827831877675) (lf 85766739230748) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1117012562409111638) (lf 14966972619) (lf 14966972619)) (node (lf 2023655) (lf 738672804676943880) (lf 2023655) (lf 2023655))) (node (node (lf 647215) (lf 126453166161972) (lf 7453232293481722200100) (lf 647215)) (node (lf 12819308711) (lf 981879282807242796) (lf 12819308711) (lf 12819308711)) (node (lf 14832853149) (lf 1130494775330652172) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 114361557975048) (lf 3244301) (lf 3244301))) (node (node (lf 10671546515) (lf 119852807929867) (lf 118760410579012) (lf 10671546515)) (node (lf 141300197695665) (lf 136347495612468) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132933) (lf 138000521756704) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473723) (lf 1071933684510310412) (lf 3473723) (lf 3473723))) (node (node (lf 35736342700049) (lf 102259413696536) (lf 35736342700049) (lf 35736342700049)) (node (lf 12101532530700077006856) (lf 8412724209487914467392) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906480301) (lf 1130512370872401982) (lf 15906480301) (lf 15906480301)) (node (lf 3424615) (lf 972870987932844052) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 864776894657298443) (lf 747687700647411738) (lf 13221601413)) (node (lf 164929764409356) (lf 85767544700956) (lf 164929764409356) (lf 164929764409356)) (node (lf 123709085556881) (lf 1117019159479009382) (lf 123709085556881) (lf 123709085556881)) (node (lf 3113076) (lf 107756703137800) (lf 3113076) (lf 3113076))) (node (node (lf 2214731785) (lf 1035930178205564986) (lf 7674728330355460833316) (lf 2214731785)) (node (lf 16711688377) (lf 1026915280154820652) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373598) (lf 1130494775867523092) (lf 123160269373598) (lf 123160269373598)) (node (lf 3227927) (lf 936857579513495560) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 1117015861950873696) (lf 936856486981271620) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 864793388674187322) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 1103490771363348516) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 101166882062348) (lf 3227975) (lf 3227975))) (node (node (lf 1008911880453062800) (lf 1026926274868150296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 981897982156300426) (lf 123151745466440) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1958094) (lf 1130517868967493702) (lf 1958094) (lf 1958094)) (node (lf 3424627) (lf 8560172037099036901396) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4899151881) (lf 1116978478823964700) (lf 1044942872669356058) (lf 4899151881)) (node (lf 6936768500368374268044) (lf 1035913683047989276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119860928987282) (lf 82471224000520) (lf 119860928987282) (lf 119860928987282)) (node (lf 7986864191) (lf 96768029392904) (lf 7986864191) (lf 7986864191))) (node (node (lf 3422773267) (lf 1035933476740448320) (lf 909828290939273254) (lf 3422773267)) (node (lf 12685107357) (lf 1008911876090232884) (lf 12685107357) (lf 12685107357)) (node (lf 123709890961617) (lf 138000521674774) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522845) (lf 1071978764487606280) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 864776894657298456) (lf 122060287705182) (lf 121506840682637)) (node (lf 125907840311429) (lf 1035930175722405946) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 1130525563401519142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211601) (lf 738671705165348884) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 1117004865827602456) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 1117004865827668044) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 134705745428584) (lf 811059) (lf 811059)) (node (lf 3539325) (lf 792721505414021142) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 102263909990424) (lf 999895884366594070) (lf 1106053)) (node (lf 3154436131) (lf 125351439925272) (lf 3154436131) (lf 3154436131)) (node (lf 7449747535) (lf 1026943867054456916) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 101165002031112) (lf 958517) (lf 958517))) (node (node (lf 112710479093893) (lf 9328721972) (lf 8560172043696106668064) (lf 112710479093893)) (node (lf 1532083) (lf 8486340038001930223660) (lf 1532083) (lf 1532083)) (node (lf 1558297154224275482) (lf 127551201411080) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 118758664650760) (lf 3350935) (lf 3350935))) (node (node (lf 10470203538) (lf 5772050443) (lf 936849888971980842) (lf 10470203538)) (node (lf 21475368992) (lf 5772050484) (lf 21475368992) (lf 21475368992)) (node (lf 15369789603) (lf 138001997414426) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 7674521151578461880332) (lf 3391789) (lf 3391789))) (node (node (lf 12819112095) (lf 1116987273641295896) (lf 999917877820375110) (lf 12819112095)) (node (lf 57729259987013) (lf 1026926274868314176) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638249700) (lf 138004279984232) (lf 15638249700) (lf 15638249700)) (node (lf 3318163) (lf 972867689397911572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 7113736203) (lf 972888580253368342) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 981870486713958428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 126450951569494) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 882787994900283400) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302673) (lf 136347495333899) (lf 855780697230000164) (lf 1302673)) (node (lf 16577405079) (lf 1116987273641623596) (lf 16577405079) (lf 16577405079)) (node (lf 1826911) (lf 1130507969470382092) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 130854232637448) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768329) (lf 125353654517846) (lf 999907980739330118) (lf 18143619768329)) (node (lf 9445602264933595545776) (lf 119853881704500) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041039229092) (lf 1130512368859136032) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 7231844329804901122060) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 981886979388424216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 50032947060803) (lf 112155823800392) (lf 50032947060803) (lf 50032947060803)) (node (lf 909419) (lf 1130525565012131902) (lf 909419) (lf 909419)) (node (lf 3457387) (lf 1044931880506163220) (lf 3457387) (lf 3457387)))) (node (node (node (lf 882795696851353733) (lf 85767544340491) (lf 882796790993436698) (lf 882795696851353733)) (node (lf 97318390292621) (lf 8412634117704157593628) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322190992) (lf 137999716098084) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056381) (lf 130849265893384) (lf 2056381) (lf 2056381))) (node (node (lf 11879456909) (lf 1116994971229945914) (lf 972891879727824932) (lf 11879456909)) (node (lf 32439015923739) (lf 102259413696564) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 1103489670777962516) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 1071965570347876360) (lf 3424537) (lf 3424537))) (node (node (lf 18143888236565) (lf 125351439925259) (lf 1071964475802632260) (lf 18143888236565)) (node (lf 14161600707) (lf 102260353335354) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 1130534359360454692) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424585) (lf 1044931879969292300) (lf 3424585) (lf 3424585))) (node (node (lf 2886000675) (lf 112155286896664) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 136347495612488) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317522337872) (lf 1130531063107223622) (lf 202317522337872) (lf 202317522337872)) (node (lf 3424633) (lf 8560181044298291658772) (lf 3424633) (lf 3424633)))) (node (node (node (lf 221195) (lf 864785690750451723) (lf 7305649331493499338784) (lf 221195)) (node (lf 8707709974640019669132) (lf 8412724189696705167388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531287650685190164) (lf 137999446966280) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 210014640652350) (lf 936838887815544840) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161191059) (lf 9060384840) (lf 1044936279760633894) (lf 14161191059)) (node (lf 864795044787617948) (lf 112155286896692) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709622460577) (lf 1130511268676403222) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277089) (lf 5903624713299868942348) (lf 3277089) (lf 3277089))) (node (node (lf 990895282853224596) (lf 981870486713761816) (lf 8560172060188781084734) (lf 990895282853224596)) (node (lf 125357547602052) (lf 8486484160886587736122) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870067985174806694) (lf 1130507971483648042) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 891794094777647124) (lf 3391829) (lf 3391829))) (node (node (lf 3557072931) (lf 125351037141016) (lf 3557072931) (lf 3557072931)) (node (lf 130306155323589) (lf 8265123241897275113548) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 666609712007053320) (lf 2007267) (lf 2007267)) (node (lf 3441023) (lf 7674566193072293806102) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 9328721944) (lf 118759605059606) (lf 1597573)) (node (lf 2617548809) (lf 774704901304713244) (lf 2617548809) (lf 2617548809)) (node (lf 6375989319) (lf 125351439925332) (lf 6375989319) (lf 6375989319)) (node (lf 991351) (lf 909808493555515400) (lf 991351) (lf 991351))) (node (node (lf 7526974222789667537028) (lf 9060401204) (lf 8560181050895361425440) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 8265006130714777223212) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 666609718516678668) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 104465416306696) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 125351037141003) (lf 108864000622662) (lf 1237015)) (node (lf 106115691389089) (lf 126450682986548) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731139018789) (lf 138002668584986) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 765688905285713932) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 5637570584) (lf 8560226109981379395658) (lf 14966841503)) (node (lf 57729259986953) (lf 1026926274868330560) (lf 57729259986953) (lf 57729259986953)) (node (lf 58830516477995) (lf 134703463465030) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490145) (lf 792724803814735892) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 774704906874748956) (lf 1071975468637208598) (lf 1409392645)) (node (lf 94569476931722) (lf 85769020932124) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750395977) (lf 8486511200076538052698) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956054201) (lf 118757322309640) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302663) (lf 102263910105146) (lf 118759068303396) (lf 1302663)) (node (lf 12819161239) (lf 1116987273641639980) (lf 12819161239) (lf 12819161239)) (node (lf 6376087639) (lf 1130517865075179532) (lf 6376087639) (lf 6376087639)) (node (lf 3293455) (lf 1044939574134423560) (lf 3293455) (lf 3293455))) (node (node (lf 1261025489527668744) (lf 1008926169741606923) (lf 122060287639646) (lf 1261025489527668744)) (node (lf 9445602263833815416992) (lf 123152416636980) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 1130525562998865952) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 7231862344203410636812) (lf 3473729) (lf 3473729))) (node (node (lf 123708011454623) (lf 102261695397912) (lf 123708011454623) (lf 123708011454623)) (node (lf 99739700883462732043010058) (lf 112157300195400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909359) (lf 1103496271069052996) (lf 909359) (lf 909359)) (node (lf 3375473) (lf 936849887495585812) (lf 3375473) (lf 3375473)))) (node (node (node (lf 319495) (lf 85771235803164) (lf 1071947978161569818) (lf 319495)) (node (lf 130303739125901) (lf 1008892084881096732) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 138001997799494) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 882793492458504200) (lf 2007277) (lf 2007277))) (node (node (lf 14027202705) (lf 918839882200645643) (lf 828755801064947750) (lf 14027202705)) (node (lf 105016045559979) (lf 981886979388424244) (lf 105016045559979) (lf 105016045559979)) (node (lf 193520556703776) (lf 1130514567077117972) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195163) (lf 1044946171204288520) (lf 3195163) (lf 3195163))) (node (node (lf 10477894764999764770828) (lf 126450951569419) (lf 999907981276201030) (lf 10477894764999764770828)) (node (lf 1613893) (lf 8486421110491804434490) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 134702523793446) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195211) (lf 6124994653782087483412) (lf 3195211) (lf 3195211))) (node (node (lf 6644129827) (lf 125351037042712) (lf 6644129827) (lf 6644129827)) (node (lf 1495239061920104460) (lf 1035951066443415624) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 24696914000) (lf 138003206455370) (lf 24696914000) (lf 24696914000)) (node (lf 3187075) (lf 999917874464931860) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1400971) (lf 94567060389932) (lf 7674593220167616217120) (lf 1400971)) (node (lf 7449468971) (lf 1116978477548781596) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248672326) (lf 16845766664) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018049) (lf 96768163627016) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220629) (lf 123154362794056) (lf 8191237165519779430438) (lf 1220629)) (node (lf 4362592315) (lf 123151745351732) (lf 4362592315) (lf 4362592315)) (node (lf 8302034753247350751392) (lf 936831193717538838) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260711) (lf 792714907673067532) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 85769020735512) (lf 8560181070686570725444) (lf 1302559)) (node (lf 47834058006599) (lf 1035930175990972474) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274569) (lf 1130517867088445482) (lf 7047274569) (lf 7047274569)) (node (lf 3539285) (lf 6125039689778361270292) (lf 3539285) (lf 3539285))) (node (node (lf 6778363941) (lf 119852807929880) (lf 6778363941) (lf 6778363941)) (node (lf 121509793800333) (lf 8486511192379956658252) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 96766418583560) (lf 2023635) (lf 2023635)) (node (lf 9059893259) (lf 828752501456273430) (lf 9059893259) (lf 9059893259)))))) (node (node (node (node (node (lf 548869) (lf 85771235328024) (lf 7674593214670058078230) (lf 548869)) (node (lf 125905692565637) (lf 1008926169741606936) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898132620) (lf 123151745466452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 1044912086343319560) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 1116987274916986924) (lf 1044931881311469600) (lf 42334217805837)) (node (lf 105564995944592) (lf 94563771777068) (lf 105564995944592) (lf 105564995944592)) (node (lf 2031833) (lf 134703462531080) (lf 2031833) (lf 2031833)) (node (lf 3195139) (lf 118758396182536) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 112159246434380) (lf 8781695105466144456742) (lf 46732801155093)) (node (lf 106115691405471) (lf 112155823800372) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 137999715434522) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 7453151215494289850380) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 94563637493784) (lf 8560226106682844512324) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 105558888218688) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 860261) (lf 134703329181764) (lf 860261) (lf 860261)) (node (lf 3359067) (lf 7674566191972782178324) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204363) (lf 9328820248) (lf 972885281718435862) (lf 1204363)) (node (lf 162734700527624) (lf 8486276978811053899804) (lf 162734700527624) (lf 162734700527624)) (node (lf 14966989007) (lf 1008926169741606998) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 1071938082556772360) (lf 7986798679) (lf 7986798679))) (node (node (lf 385041) (lf 125351036878859) (lf 792724804888477732) (lf 385041)) (node (lf 12819308723) (lf 1035922479140896812) (lf 12819308723) (lf 12819308723)) (node (lf 1126021967331868874) (lf 1130491476795719692) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326217) (lf 107764488110088) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 136347495596043) (lf 1044939578966605886) (lf 84023517438318590189256710)) (node (lf 106115557171361) (lf 125351037157428) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134604255219358924836) (lf 1130493677161185312) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3359035) (lf 909804095509053452) (lf 3359035) (lf 3359035))) (node (node (lf 53328528777241) (lf 126450682724376) (lf 53328528777241) (lf 53328528777241)) (node (lf 12101532530700077023300) (lf 8486484164185122619456) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13355938164155175485482) (lf 130854232694894) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424613) (lf 972868788909555732) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 837755301658050588) (lf 882793492458504218) (lf 4630814725)) (node (lf 24741897609229) (lf 864776896133988380) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416017) (lf 1117012562409242714) (lf 5436416017) (lf 5436416017)) (node (lf 9187586568371679461560) (lf 93461307146248) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1140957193) (lf 981886979388424203) (lf 999900283352629284) (lf 1140957193)) (node (lf 1107986675349635222) (lf 8412724198492798189612) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123710025195679) (lf 1130491477332590612) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326229) (lf 999906875724562440) (lf 3326229) (lf 3326229))) (node (node (lf 50031738740763) (lf 119856096428122) (lf 1044939579503476798) (lf 50031738740763)) (node (lf 5570650179) (lf 1117019159478976564) (lf 5570650179) (lf 5570650179)) (node (lf 65428391780423) (lf 138001058660388) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342661) (lf 7305658327697637818380) (lf 3342661) (lf 3342661))) (node (node (lf 1008894837821505680) (lf 105558888153112) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120410282221763) (lf 7114227784) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902862) (lf 1130534361507938372) (lf 16040902862) (lf 16040902862)) (node (lf 3506545) (lf 7674728321559367811092) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4899020805) (lf 1026906483658555403) (lf 114361557975066) (lf 4899020805)) (node (lf 130304007577741) (lf 981870486714236956) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 81371712356360) (lf 6107586579) (lf 6107586579)) (node (lf 1810621) (lf 1044923081459761160) (lf 1810621) (lf 1810621))) (node (node (lf 1812127763) (lf 981890277923356683) (lf 855785095410728998) (lf 1812127763)) (node (lf 1126004372998078634) (lf 105558753935412) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 141302345490641) (lf 1130493676490096662) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440925) (lf 127557845188616) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638229) (lf 774704900767711256) (lf 999913478834339920) (lf 103914654638229)) (node (lf 97926681079912863791333380) (lf 1035930175722389562) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 1130512369261789222) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457357) (lf 7674521155976508391444) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 981896874993221656) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 1008918473160163404) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 1071971068376105040) (lf 974931) (lf 974931)) (node (lf 3441021) (lf 891795194289274902) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548883) (lf 9328558104) (lf 882802294054748182) (lf 548883)) (node (lf 125355399856260) (lf 1026943867054456856) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 1008926169741606996) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 738671705165299720) (lf 991349) (lf 991349))) (node (node (lf 95118293082253) (lf 105557411659787) (lf 1044936279357980704) (lf 95118293082253)) (node (lf 12886352016) (lf 837764093523214380) (lf 12886352016) (lf 12886352016)) (node (lf 52232909840411) (lf 16443441160) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 101166478606344) (lf 3260675) (lf 3260675))) (node (node (lf 83418980840614172431630340) (lf 112157300195339) (lf 909823893161197610) (lf 83418980840614172431630340)) (node (lf 21475369022) (lf 1035940071326974004) (lf 21475369022) (lf 21475369022)) (node (lf 6913024035) (lf 16845832218) (lf 6913024035) (lf 6913024035)) (node (lf 3260715) (lf 8559955859918876213260) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 1026915279751708696) (lf 8781695121958818873412) (lf 6375596055)) (node (lf 126457663250566) (lf 8412634137495366893632) (lf 126457663250566) (lf 126457663250566)) (node (lf 860233) (lf 138002669371472) (lf 860233) (lf 860233)) (node (lf 3490139) (lf 828752501322055700) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 123154362794008) (lf 8191246163922941165590) (lf 1597587)) (node (lf 58827831894059) (lf 918820090991247388) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1026943867054456918) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 747680004065902600) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 7113965575) (lf 8781397866791225835556) (lf 81605370723245044590002182)) (node (lf 12819308695) (lf 1008900880974118956) (lf 12819308695) (lf 12819308695)) (node (lf 15101305037) (lf 1130496974353940492) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 14497021960) (lf 3260685) (lf 3260685))) (node (node (lf 86871553228934) (lf 123154362794070) (lf 999906881227702340) (lf 86871553228934)) (node (lf 141300197695649) (lf 1008926169741606964) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307766132901) (lf 138001058627616) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506491) (lf 6051252709085342334988) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293657) (lf 918836583665713176) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 8486511185782886891584) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 1130514569895690302) (lf 130307430383788) (lf 130307430383788)) (node (lf 3359083) (lf 101166882127892) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074183301) (lf 864776899690758172) (lf 96768029392922) (lf 11074183301)) (node (lf 1351104630041640972) (lf 85767678918684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123159329751244) (lf 137998105485324) (lf 123159329751244) (lf 123159329751244)) (node (lf 2105595) (lf 108856348983304) (lf 2105595) (lf 2105595))) (node (node (lf 5435957257) (lf 102261695397895) (lf 8560172045895129923620) (lf 5435957257)) (node (lf 16644571321) (lf 1035922479409578028) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926708908190) (lf 1130496974890811412) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 118760543928328) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 1117015860944044043) (lf 118760410644548) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 864793388808405050) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 1130512369127571492) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 882802293383659532) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 1035933474257109016) (lf 1335331) (lf 1335331)) (node (lf 981896882577490058) (lf 125351037157448) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040902862) (lf 134704671539270) (lf 16040902862) (lf 16040902862)) (node (lf 3252619) (lf 7674737328758622568468) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760533807327459983364) (lf 94561490010123) (lf 936859778536783898) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 8412697168098940895260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531287650685304900) (lf 134700240912392) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7986733119) (lf 101166075904008) (lf 7986733119) (lf 7986733119))) (node (node (lf 5570256915) (lf 105560230330379) (lf 936849888703545382) (lf 5570256915)) (node (lf 12953559213) (lf 1026926274868150324) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961569) (lf 138001058545686) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178785) (lf 1071984262045827080) (lf 3178785) (lf 3178785))) (node (node (lf 103914386137229) (lf 85766739034136) (lf 127557845844072) (lf 103914386137229)) (node (lf 125358017388738) (lf 102261695627322) (lf 125358017388738) (lf 125358017388738)) (node (lf 8781695141208057757862) (lf 1130534359494672422) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244369) (lf 747678904554307604) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 5772050456) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849485) (lf 981896874993303628) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 138004682965102) (lf 679987) (lf 679987)) (node (lf 3359103) (lf 828750302432985110) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 105562176487448) (lf 882806692101259286) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1117018059967332376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 1035951066443415636) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 855765297221763080) (lf 2040053) (lf 2040053))) (node (node (lf 112711552835717) (lf 9060384820) (lf 7674737335355692335136) (lf 112711552835717)) (node (lf 1466531) (lf 864785691287486508) (lf 1466531) (lf 1466531)) (node (lf 1558297154224209946) (lf 134705744510984) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3449251) (lf 999892582073188360) (lf 3449251) (lf 3449251))) (node (node (lf 10000416900) (lf 119852807913483) (lf 1044936280029069354) (lf 10000416900)) (node (lf 106115691421873) (lf 119852807913524) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 111058526748698) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 8559964867118130970636) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 102258474123288) (lf 1044953874094161990) (lf 14966595743)) (node (lf 40136939708425) (lf 1035933474257272896) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644907238) (lf 138004682637422) (lf 16644907238) (lf 16644907238)) (node (lf 3375457) (lf 8191093040436098662420) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 136347495104519) (lf 972891878788300822) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 1008892084880834588) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8781650092566125297862) (lf 1117019159478976598) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775456473) (lf 891795194289242120) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695889) (lf 136348770959412) (lf 882802294994272292) (lf 1695889)) (node (lf 12819259559) (lf 981879282807259180) (lf 12819259559) (lf 12819259559)) (node (lf 53332690034775) (lf 1130511268005314572) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 882809985133166600) (lf 3211535) (lf 3211535))) (node (node (lf 18143619751945) (lf 7114244107) (lf 1044943977013116998) (lf 18143619751945)) (node (lf 9445602264933595545760) (lf 1117012562409111604) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003056068993060733092) (lf 1130514567882424352) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375425) (lf 7305631306099873546252) (lf 3375425) (lf 3375425))) (node (node (lf 87046201075363972919787536) (lf 1008908577555300376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979623499) (lf 112155958018120) (lf 58829979623499) (lf 58829979623499)) (node (lf 909415) (lf 1130531062570352702) (lf 909415) (lf 909415)) (node (lf 3506539) (lf 882806691967041556) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1105927) (lf 85771235786780) (lf 891803990382395418) (lf 1105927)) (node (lf 130304007577771) (lf 8486421093999130017820) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329751184) (lf 137999850315814) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105581) (lf 747685501624123400) (lf 2105581) (lf 2105581))) (node (node (lf 14026940557) (lf 1116994970222805003) (lf 8560226089090658467876) (lf 14026940557)) (node (lf 1414164371814629402) (lf 918836583665713204) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 1130511268542185492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490073) (lf 936859778536783880) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 125353654567012) (lf 909835988728627270) (lf 18143888236557)) (node (lf 15235342531) (lf 981886979388538938) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 1130496976098770982) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457353) (lf 882806691430170636) (lf 3457353) (lf 3457353))) (node (node (lf 3422871587) (lf 5637734424) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921869) (lf 1008926169741606984) (lf 44535388921869) (lf 44535388921869)) (node (lf 24696963176) (lf 1130534361642156102) (lf 24696963176) (lf 24696963176)) (node (lf 3449251) (lf 972888580119150612) (lf 3449251) (lf 3449251)))) (node (node (node (lf 352267) (lf 864785695783780396) (lf 792724804620042272) (lf 352267)) (node (lf 8707709976289488437388) (lf 8486511165991677591580) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 47834326425623) (lf 137999715434504) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640521278) (lf 118758261948424) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013723795) (lf 5637734411) (lf 1071957877524906022) (lf 12013723795)) (node (lf 1564735) (lf 5637734452) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 1103490770423824406) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326241) (lf 6051198665889813790732) (lf 3326241) (lf 3326241))) (node (node (lf 990895282853224588) (lf 1008892084880637976) (lf 8560226103384309628990) (lf 990895282853224588)) (node (lf 1026932878448541828) (lf 981886980462428218) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 1130511270018580522) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 118757188124692) (lf 3424597) (lf 3424597))) (node (node (lf 55528357404707) (lf 126450682986520) (lf 55528357404707) (lf 55528357404707)) (node (lf 114912724033677) (lf 8412697194487219961932) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 675616911396012040) (lf 2007219) (lf 2007219)) (node (lf 3473791) (lf 972865490508840982) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138823) (lf 112159246352408) (lf 1044936278686892054) (lf 1138823)) (node (lf 7046750245) (lf 7084324429206577840156) (lf 7046750245) (lf 7046750245)) (node (lf 7449731143) (lf 1117018059967332436) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 936830091722391560) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 5771788299) (lf 972891879459389472) (lf 7527046280383705464964)) (node (lf 1387172460461703204) (lf 8412580083304722071596) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029675210) (lf 1103463281961631756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 108863462883336) (lf 3178761) (lf 3178761))) (node (node (lf 17044108140563) (lf 126452897726548) (lf 114361558761552) (lf 17044108140563)) (node (lf 106115691323553) (lf 7114227764) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604255219359170628) (lf 16846094362) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3424565) (lf 101164465209356) (lf 3424565) (lf 3424565))) (node (node (lf 999903581619609750) (lf 5771788312) (lf 999917878491463760) (lf 999903581619609750)) (node (lf 57729796874309) (lf 1035933474257289280) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545429098570) (lf 138001998348358) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3514795) (lf 828753600833699860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 774704900767711243) (lf 8560289131788860375062) (lf 2483134469)) (node (lf 102266125508746) (lf 1116978477548339228) (lf 102266125508746) (lf 102266125508746)) (node (lf 5436448841) (lf 1008926170412744794) (lf 5436448841) (lf 5436448841)) (node (lf 136904835801273) (lf 999881586956746760) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1695879) (lf 918836583665713163) (lf 1044931881579905060) (lf 1695879)) (node (lf 16577257623) (lf 8265123224305089069100) (lf 16577257623) (lf 16577257623)) (node (lf 6376054863) (lf 1130525561656688652) (lf 6376054863) (lf 6376054863)) (node (lf 3326223) (lf 891820483057057800) (lf 3326223) (lf 3326223))) (node (node (lf 32437673631771) (lf 1026940568519524363) (lf 127557845778536) (lf 32437673631771)) (node (lf 1597507) (lf 1117015860944044084) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 1130534359092019232) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506497) (lf 6272640659568023879692) (lf 3506497) (lf 3506497))) (node (node (lf 106113677893777) (lf 1116994970222805016) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291179273090748661770) (lf 5772050504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960551) (lf 1130517868833275972) (lf 7449960551) (lf 7449960551)) (node (lf 3408241) (lf 118759605043220) (lf 3408241) (lf 3408241)))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 936842186350477338) (lf 581639)) (node (lf 103915728511141) (lf 1026906483659014172) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 138002668888144) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 891800691847462920) (lf 2007261) (lf 2007261))) (node (node (lf 936845490254913676) (lf 105558753935371) (lf 101166882275366) (lf 936845490254913676)) (node (lf 9224227824150620029098) (lf 1008908577555300404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025212121) (lf 1130525562193559572) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244315) (lf 118761215098888) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635348) (lf 1117019160485757030) (lf 1071965575314260038) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 918836585679126586) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 138001058676774) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244363) (lf 792716007721582612) (lf 3244363) (lf 3244363))) (node (node (lf 11208532131) (lf 126450682888216) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 123152416637000) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974965) (lf 1130525565817438282) (lf 974965) (lf 974965)) (node (lf 3219847) (lf 1044953870738718740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1663115) (lf 1026915282369413164) (lf 8191102054232423186464) (lf 1663115)) (node (lf 4228243495) (lf 837764092583641132) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856248672278) (lf 16443179016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248821441) (lf 101166210138120) (lf 17248821441) (lf 17248821441))) (node (node (lf 46730922074131) (lf 125353386082376) (lf 7674737338654227218470) (lf 46730922074131)) (node (lf 4228341807) (lf 125351037042740) (lf 4228341807) (lf 4228341807)) (node (lf 9445746397716005191840) (lf 1130517865746268182) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309863) (lf 828743704692031500) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 1116978477548142616) (lf 7674755369545411149892) (lf 2214846491)) (node (lf 56630687899719) (lf 9150620990736868098106) (lf 56630687899719) (lf 56630687899719)) (node (lf 860263) (lf 1130525563669954602) (lf 860263) (lf 860263)) (node (lf 3359063) (lf 792721505279803412) (lf 3359063) (lf 3359063))) (node (node (lf 6778429477) (lf 123151745466392) (lf 6778429477) (lf 6778429477)) (node (lf 130305886822541) (lf 1026932872340865100) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 101164465094664) (lf 2023603) (lf 2023603)) (node (lf 112159246352395) (lf 7231862349700968775702) (lf 112159246352395) (lf 112159246352395)))))) (node (node (node (node (node (lf 155659) (lf 94567060045848) (lf 8191102048734865047574) (lf 155659)) (node (lf 94569074278532) (lf 1026940568519524376) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854107422429315212) (lf 125351037157460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 675621309442588680) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 102263641554996) (lf 882806692772347936) (lf 80999653353768227677749252)) (node (lf 12886352044) (lf 981879282806980652) (lf 12886352044) (lf 12886352044)) (node (lf 16644833497) (lf 138001997414408) (lf 16644833497) (lf 16644833497)) (node (lf 3219847) (lf 1044926379994693640) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 112155958018059) (lf 101166882308138) (lf 46732801187861)) (node (lf 12819325087) (lf 981896874993221684) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 137999849668634) (lf 7181475939) (lf 7181475939)) (node (lf 3522857) (lf 7674512144379207122956) (lf 3522857) (lf 3522857))) (node (node (lf 4228112411) (lf 94563771711512) (lf 999917877686157380) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 1035933474257174592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258185) (lf 138001864065092) (lf 7047258185) (lf 7047258185)) (node (lf 3391835) (lf 972865490374623252) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335435) (lf 9060401176) (lf 8560172038198548529174) (lf 1335435)) (node (lf 1400875) (lf 837755296490618908) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 1026940568519524438) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 82465117093896) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 125353654517812) (lf 828753601907441700) (lf 647185)) (node (lf 12416606375) (lf 94565114118188) (lf 12416606375) (lf 12416606375)) (node (lf 15101305051) (lf 1130493675819008012) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 108863999754248) (lf 3178765) (lf 3178765))) (node (node (lf 10256777031044749778950) (lf 136348770959444) (lf 891820490170613828) (lf 10256777031044749778950)) (node (lf 106115557105825) (lf 126450683002932) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425541) (lf 1130494776672829472) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391803) (lf 118756651253772) (lf 3391803) (lf 3391803))) (node (node (lf 53328528777233) (lf 7113965592) (lf 53328528777233) (lf 53328528777233)) (node (lf 12101532526851584983048) (lf 981890278997311552) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906676941) (lf 138004682702958) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 8191102047635353419796) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 837755296490422283) (lf 891800691847462938) (lf 10000375941)) (node (lf 1351104630041640972) (lf 8412580074508629049372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553310987325458780586000) (lf 9150612004428334268512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056411) (lf 11811373064) (lf 2056411) (lf 2056411))) (node (node (lf 2214731789) (lf 981886982677020730) (lf 1044936279626416164) (lf 2214731789)) (node (lf 1107989974287171734) (lf 8486511174787770613804) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123160269373646) (lf 1103472078591655956) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162391) (lf 1044942872669356040) (lf 3162391) (lf 3162391))) (node (node (lf 50031738707987) (lf 1117012562409111563) (lf 891820490707484740) (lf 50031738707987)) (node (lf 6644392003) (lf 136347495776308) (lf 6644392003) (lf 6644392003)) (node (lf 61029808136231) (lf 1130507971080994852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 7453232280287582666764) (lf 3162439) (lf 3162439))) (node (node (lf 1008911880453079196) (lf 981890277923356696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8043708269824413548682) (lf 136347495596104) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958118) (lf 1130514570432561222) (lf 1958118) (lf 1958118)) (node (lf 3539313) (lf 972885281584218132) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1677860873) (lf 85769020735499) (lf 936853181466918938) (lf 1677860873)) (node (lf 103915460010125) (lf 1008892084881113116) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 134700106678280) (lf 14698569923) (lf 14698569923)) (node (lf 9445858999802391134396) (lf 747687700647411720) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 3422740499) (lf 1008911876090232843) (lf 882806693175001126) (lf 3422740499)) (node (lf 12953559227) (lf 105558888153140) (lf 12953559227) (lf 12953559227)) (node (lf 123710025113761) (lf 1130494776001740822) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473693) (lf 130856380121096) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682645) (lf 85765396856856) (lf 1044949475108126800) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 981886979388653626) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 1130514568285077542) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490125) (lf 972859992816402452) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 1026932871938015256) (lf 12013854883) (lf 12013854883)) (node (lf 121509793849541) (lf 1026932871938080844) (lf 121509793849541) (lf 121509793849541)) (node (lf 974899) (lf 1130534362313244752) (lf 974899) (lf 974899)) (node (lf 3473789) (lf 936831191234068502) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548899) (lf 102263641554968) (lf 936845489583292438) (lf 548899)) (node (lf 1026915284114751620) (lf 1035951066443415576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 1026940568519524436) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 747678904554258440) (lf 958565) (lf 958565))) (node (node (lf 112710479126669) (lf 105562444922932) (lf 7305766425083811184672) (lf 112710479126669)) (node (lf 1466419) (lf 837764094328520748) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 16846094344) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 882798990016725000) (lf 3293443) (lf 3293443))) (node (node (lf 85771907383428) (lf 1117004865827602443) (lf 118759068352554) (lf 85771907383428)) (node (lf 175926223028256) (lf 112157300195380) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 138001460477978) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 8781316788803793485836) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 1035922479140667416) (lf 972891882009526342) (lf 6375858207)) (node (lf 1035941177349128326) (lf 918839884214009920) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 138003608895582) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539291) (lf 7305649324896429572116) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597603) (lf 125353386082328) (lf 8560181045397803286550) (lf 1597603)) (node (lf 58827831861283) (lf 85767544537116) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972615) (lf 1035953265466703958) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 96767089754120) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187979) (lf 7113965579) (lf 792727003911766052) (lf 1187979)) (node (lf 12416508055) (lf 1035922479140995116) (lf 12416508055) (lf 12416508055)) (node (lf 15101304989) (lf 138000521592844) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 122058139484168) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 123151745466379) (lf 936857585956028486) (lf 18143619768341)) (node (lf 141300197630113) (lf 1026940568519524404) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474179749) (lf 1130507970812559392) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522875) (lf 792721504742932492) (lf 3522875) (lf 3522875))) (node (node (lf 87045020344130017658339344) (lf 102260219002904) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 50033081294923) (lf 9150620994035402981440) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1130517868430622782) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 891809493175287828) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221666949) (lf 918820090991050763) (lf 765703198936973338) (lf 13221666949)) (node (lf 164929764360204) (lf 1035913683047874588) (lf 164929764360204) (lf 164929764360204)) (node (lf 1008921229322190992) (lf 137998776573974) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056429) (lf 114354578210824) (lf 2056429) (lf 2056429))) (node (node (lf 5436088337) (lf 102261695397899) (lf 972886382169604132) (lf 5436088337)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 123160269275294) (lf 138001058529300) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326231) (lf 999907975236206600) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 1117015862219309152) (lf 999906881764573252) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 918836583665827898) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 1130514568150859812) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 891809492638416908) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 105560230330392) (lf 2617548835) (lf 2617548835)) (node (lf 981897982089117834) (lf 126450683002952) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040902862) (lf 138003206422598) (lf 16040902862) (lf 16040902862)) (node (lf 3375481) (lf 972886381095862292) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1138699) (lf 837764092583575563) (lf 1044949469739221018) (lf 1138699)) (node (lf 8707655931444491223180) (lf 8486484144393913319452) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531287650685304852) (lf 137998775795720) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7449862207) (lf 855774093314916360) (lf 7449862207) (lf 7449862207))) (node (node (lf 10134659219) (lf 1116998268757737483) (lf 118759605190694) (lf 10134659219)) (node (lf 12953559197) (lf 1035933474257109044) (lf 12953559197) (lf 12953559197)) (node (lf 123709890896033) (lf 1130507970141470742) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211553) (lf 5534689831825006821388) (lf 3211553) (lf 3211553))) (node (node (lf 846764701413179532) (lf 85767544340504) (lf 7674728344649111994430) (lf 846764701413179532)) (node (lf 112163408068740) (lf 8265123232001670463546) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076843046387410583718) (lf 138000521838634) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342673) (lf 101165002080276) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 119852807913496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871693) (lf 1035940071327055948) (lf 130305886871693) (lf 130305886871693)) (node (lf 13651122103079349665842) (lf 1071978764957499486) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3383707) (lf 7231844335302459260950) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 105562444922904) (lf 891813891356016662) (lf 1204357)) (node (lf 15503515811) (lf 1117019159478976536) (lf 15503515811) (lf 15503515811)) (node (lf 6375989323) (lf 123152416637012) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 882786895388639240) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 5637570571) (lf 972886381901168672) (lf 112711552966797)) (node (lf 1466515) (lf 864785692092792876) (lf 1466515) (lf 1466515)) (node (lf 1558295504352788506) (lf 138004279394312) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3482023) (lf 1044928579017981960) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 123154362794068) (lf 104465954111550) (lf 85771907383428)) (node (lf 106115691421857) (lf 123151745450036) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007331) (lf 138002265882650) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 738667307118837772) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 4832264216) (lf 1071975471858434118) (lf 12819095703)) (node (lf 57729796874311) (lf 1116998268757901376) (lf 57729796874311) (lf 57729796874311)) (node (lf 16644907236) (lf 138001461477438) (lf 16644907236) (lf 16644907236)) (node (lf 3408225) (lf 8560027921910960783380) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 136348502523928) (lf 8560226081394077073430) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1026906483658752028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 136347495776342) (lf 1712209) (lf 1712209)) (node (lf 136905775325369) (lf 909809593067159560) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302667) (lf 864793387331960843) (lf 891809494249029668) (lf 1302667)) (node (lf 12819259543) (lf 1026915279752052780) (lf 12819259543) (lf 12819259543)) (node (lf 6510338139) (lf 1130512367516958732) (lf 6510338139) (lf 6510338139)) (node (lf 3244303) (lf 936853181466918920) (lf 3244303) (lf 3244303))) (node (node (lf 1261021641035644936) (lf 136348502523990) (lf 118761215885392) (lf 1261021641035644936)) (node (lf 9445602264933595480224) (lf 1026943867054456884) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003074083391570215076) (lf 936836691275677728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 972865489837752332) (lf 3408193) (lf 3408193))) (node (node (lf 106113677910173) (lf 1026922976333217816) (lf 106113677910173) (lf 106113677910173)) (node (lf 58829979639883) (lf 981896874993221704) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927727) (lf 1130534361105285182) (lf 7449927727) (lf 7449927727)) (node (lf 3539307) (lf 891813891221798932) (lf 3539307) (lf 3539307)))) (node (node (node (lf 73735) (lf 85770967367708) (lf 909818389160312858) (lf 73735)) (node (lf 95119232770189) (lf 85767679016988) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329734800) (lf 16845766773) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105565) (lf 96767760924680) (lf 2105565) (lf 2105565))) (node (node (lf 11879587985) (lf 1116994971498381370) (lf 8781695104366632828964) (lf 11879587985)) (node (lf 1414164371814563866) (lf 102260219002932) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 193520556818512) (lf 1103490770289606676) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522841) (lf 118760812396552) (lf 3522841) (lf 3522841))) (node (node (lf 15944730714125) (lf 1117018060974129252) (lf 936857586492899398) (lf 15944730714125)) (node (lf 14161633475) (lf 1035930175722291258) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 138000521805862) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490121) (lf 891813890684928012) (lf 3490121) (lf 3490121))) (node (node (lf 6644097059) (lf 5771952152) (lf 6644097059) (lf 6644097059)) (node (lf 42336231399437) (lf 1035947767908483144) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696963152) (lf 936859781019861066) (lf 24696963152) (lf 24696963152)) (node (lf 3473785) (lf 972891878654083092) (lf 3473785) (lf 3473785)))) (node (node (node (lf 614411) (lf 94567060275244) (lf 828753601639006240) (lf 614411)) (node (lf 3154468903) (lf 1035913683316555804) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 137999849668616) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014103650366) (lf 1044925280483049480) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14161207443) (lf 9060401224) (lf 7305793449980110340134) (lf 14161207443)) (node (lf 35738356244527) (lf 5771952180) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345375905) (lf 1130512368188047382) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211559) (lf 6124985642184786214924) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651824268) (lf 1026906483658555416) (lf 7674737355146901635140) (lf 990895282651824268)) (node (lf 125358017388676) (lf 9150566947541339553850) (lf 125358017388676) (lf 125358017388676)) (node (lf 7047274597) (lf 1130512369530224682) (lf 7047274597) (lf 7047274597)) (node (lf 3473749) (lf 1044916484389945364) (lf 3473749) (lf 3473749))) (node (node (lf 55528894275619) (lf 7114227736) (lf 55528894275619) (lf 55528894275619)) (node (lf 121510062301325) (lf 8486484170782192386124) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056439) (lf 76967558873096) (lf 2056439) (lf 2056439)) (node (lf 3506559) (lf 8560009908611962896406) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 112155286503435) (lf 972881983183503382) (lf 1204359)) (node (lf 7046750217) (lf 774704903452196892) (lf 7046750217) (lf 7046750217)) (node (lf 7449862223) (lf 126450951569492) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 118757188075528) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980976582794) (lf 119852807651339) (lf 999917875270238240) (lf 7527046286980976582794)) (node (lf 1387172460461703188) (lf 8486367059599694495788) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1126021967399051474) (lf 1130484879725854732) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211529) (lf 114361021104136) (lf 3211529) (lf 3211529))) (node (node (lf 47830433718291) (lf 126450682986507) (lf 14497022128) (lf 47830433718291)) (node (lf 141300197744817) (lf 136347495596084) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604255219359170596) (lf 138003608223770) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3473717) (lf 855760899175301132) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 119852807651352) (lf 1044953874765250640) (lf 1318945)) (node (lf 44535120437257) (lf 105560230510656) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098538) (lf 138002266783818) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539297) (lf 7305658332095684329492) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630618117) (lf 85770967089180) (lf 738678302235164698) (lf 4630618117)) (node (lf 837764100167843978) (lf 837755297430192156) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510223437) (lf 9150593986731289870426) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812360920) (lf 1044917583901540360) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1695903) (lf 918836587893719098) (lf 882806693040783396) (lf 1695903)) (node (lf 855785096216887446) (lf 8412697176895033917484) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6376054815) (lf 1130534357749841932) (lf 6376054815) (lf 6376054815)) (node (lf 3178773) (lf 909834881834975240) (lf 3178773) (lf 3178773))) (node (node (lf 32437539397651) (lf 1035947770123173978) (lf 130856380661870) (lf 32437539397651)) (node (lf 4765294659) (lf 1035953265466703924) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 1130494776941264932) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 792724803277864972) (lf 3522881) (lf 3522881))) (node (node (lf 123705863938193) (lf 105557948629016) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291233317385855918090) (lf 123151745450056) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833839) (lf 134704671522884) (lf 61030076833839) (lf 61030076833839)) (node (lf 3441009) (lf 999900282278887444) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1237127) (lf 981870490002604060) (lf 114361021104154) (lf 1237127)) (node (lf 97318390243469) (lf 1035913683047972892) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 138003608412254) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 936836688792256520) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 105558888153095) (lf 891809494383247398) (lf 1204243)) (node (lf 1126004373065261234) (lf 102261695397940) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025212113) (lf 1130534358286712852) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277083) (lf 999913472794427400) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635340) (lf 1117019160754192486) (lf 936859785516154954) (lf 1279039888305635340)) (node (lf 55530505183301) (lf 102260353433658) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 1130507971215212582) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260747) (lf 828744804740546580) (lf 3260747) (lf 3260747))) (node (node (lf 11476967587) (lf 7114129432) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 1117018059967332424) (lf 114912724082885) (lf 114912724082885)) (node (lf 958563) (lf 1130534361910591562) (lf 958563) (lf 958563)) (node (lf 3375485) (lf 1071975468502990868) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1155085) (lf 1035922481624170540) (lf 882802294725836832) (lf 1155085)) (node (lf 7449468967) (lf 864785690750517292) (lf 7449468967) (lf 7449468967)) (node (lf 16644833497) (lf 16845832200) (lf 16644833497) (lf 16644833497)) (node (lf 141303889002688) (lf 855775192826560520) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 15944596496389) (lf 125351037042699) (lf 972886382303821862) (lf 15944596496389)) (node (lf 4228341791) (lf 126450682888244) (lf 4228341791) (lf 4228341791)) (node (lf 9445746397716005126304) (lf 1130525562327777302) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375401) (lf 7010429357724455305228) (lf 3375401) (lf 3375401))) (node (node (lf 2214846487) (lf 94561490010136) (lf 8560199085085080240196) (lf 2214846487)) (node (lf 56630687883331) (lf 1116994970223198266) (lf 56630687883331) (lf 56630687883331)) (node (lf 7047274569) (lf 1130534359763107882) (lf 7047274569) (lf 7047274569)) (node (lf 3408215) (lf 828750302298767380) (lf 3408215) (lf 3408215))) (node (node (lf 55528894341157) (lf 126450683002904) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898132676) (lf 9150621000632472748108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 882782497342062600) (lf 2056419) (lf 2056419)) (node (lf 9060401163) (lf 7674584207470803320854) (lf 9060401163) (lf 9060401163)))))))
set_option maxRecDepth 524288 in
private def p35024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c463098291053d4c3e1e78daca61b180c2fb82c8a4470c646864725861a488c392530b8c4612e433a530985220a72983cdad083236da942c0d1250948ce21385ca8fdb1fbc3f692328d831b043ee869ea60b34242cc8d16a393472463853038866172a980c0e525cd4a6e21380c0a50301646be8d772536063494052e98836105c974524d816602dc9264cc5998a4c0464f815319454c060ac8155198533166628d0302ae3292971c61305224b8a96dd2db19c205f467152ff9a5205f468452fd824603940708cc2a5f7191c6bc92091aed4be632383cb25ba0f440198088a5ef074c2a38214a5eb1f3437c52f38de21a863e686a0a5e3191c6449209190d4bbe0398d06a5db016409152eb8c8e106420e92e99ace48246b252e780b202b49488128a5cb039468352e3853a07a416a52e18fde1c9296fc0d909e6072296ec64700fa48241e58cb707ca372a96dc17f030a340a96cc6030bee498c16252d79ace151c6e352d58fba1aa2969c6471a0e345c2a392091a2546ee2f7864b23761f22968c69b0ce94b3e306869b24654b368d587a0a597372c9608de2a593012404c52c78dee4b163ee8708a587070419d52c1885e4aa295fc17d02aa02b404492bd8d661f6c35352bb8c9216cc5bd51e78842479a95cc419083a371a349c751015a1a4c35e468b8d164ade35b80aca56b02b41c186b725671f343a552b180b601746b252af839a0902956c2ad1b45479e03c864723cd4aae1a18477070d4aa632384d0a54f151c1c152a58c8e106420e92a39b1648246c452a18b320d0c24683c0a53f48246e8529d8d96048a94dc0e51a114a660729297a51e02b294ac7cd0d954a4e23b8ceca5231b2c3e686b6a51f1ae48fb8122a51b06140c48cfea517166467c528980e601d468452878092081a942c07902c64932941c7db0d8d498602c9260a50311dc094527f855635c236fc7b90dbd49661558d80a4a316d45664d499a9231d41ca8d4ca46f19240f282409b4f48dc341404583a201d41fa83e51b8a377c022834100211a0e3418d531ada086c64c46838d06369c12f8d948d0f06140914683997e369c93d92651a7a031c03892590336065c6f88d011a460554341813319311a0e072805924a2048c36386c90d061a1c37686db036212dc0a552599b4e49ec3249259061149f63ee86daa4f7194c327864904e209d493bc07b24ed49e613a927783be090293ac1930c92191c26381c1061149ce1e8864724120fac1f28dd51b8a379c19f839124de37c4938c42b09a11d1e3ed8746a4df103c02e8189015a1acc35b86830d161da43a58447096a0e02936c6db24d71f7435a52658326192418e83089b4f49946d3475f8dbe1ee43af52698dda06c2927d24f02aa01e465f52678c0617dc02f8061058949963248d9506320c240598284a4c719240c9831b0611498607280ad0d661ad435b86830d0e1a2c37686db0d9606c40a584b50249497e36687b90df5497636387db0d39496e3ee86c0a4b30c646d3525780f608f28f3c3e507951bf603e91e68d231a4437e52558fe21ebe3f187aea4a7034c14442118dfa02b434886ba8413082400c8210a4a305f4691524f82a2054c0aa8cdf197e49360238098a497191c20d8417249337549048ddea48f01840ee8218a48b1fd43e0c5d50d2f1a5c3e046958fa61a543df85d4a487186c3399241a35a18ba91fc06306920e2a91ec01b247700bc103469b8fda1a6c3efc7df0c9548e621784d0a35f186c8d752378556369a8f6c0bf061107a68f6872483cf079c0f4860aa4270bbc2589212a46b069426c415d82860572919c61b0ce948c63f1871aa45f184422d846ea45b18941be847aa457066c18452298c52185433d82cb0c85489e0f18030a44b06b426c52238d361cd23ccc4d90c22116c3cc86d508dd48860d6830ea43f135c3b987e30f2d47b63f787188eeb0a7c38ec64b23da1c72319c60d0c651b563ea87748d331a6436a521d8ee21e163f787848f9717bc3c487d50f951df63f7877ca437192416f82e1053208ea90cc6e5242f1f5438e52158962023c0df8174a42706f4047817488af0bbc333444d889a02d422b52118c22116c236520f802e00b41b7520d83c2077c901520ba40601ec0ef823aa3a70d448e9520980fa10a41a883cea40f3b741cb8ecca40b043c015820c85c7192417482e2a40719241715201816602d426451ff85da199a8fec0b5017e07128fdc063071147e63a691f78f721b328fac54f0ab2182a8f9c0b9017a00c28f8c60f0a4a47be32587a523db1f543f241e383c2078c30551eb80c610a41c451e980fa32448f3c42b079d479631e8488a3c710cc06051e1895a10128efc02d022d072e2568408838f072c05981c6a3bb16ac33351db89ce47662128454a3af035c8eac3290519474e03e8429078d474627b84ef0ccd473e27284df0ccd47362128455016613328e4cc89091a3242265c07d06964722263c4cb017e131a8e5c19509ce109426651c987be10841e351c78c960c343f087e30e6d471625882f10ccd470e2588666a3830ed48dfc491237b192c3c291bb8fde1f7a3d1c7e30f4546e612491b78c961c543e187e6a36b12b433351b3876a125a8d8c60d0c3615bc2b985750b5e46be3188673235b1f3c8d5c7ef0fd946a6306861f0c65469e25a91a588be1242317c60d0c5d) (ReplayFast.packedGroup 6 0xe0c3a4874b0fba1f3434286b7002202b407180cb018a33046718ca102c604429c0c6030bee066c0cc82c8a6c702dc32481cd03a60904674530d8c8e106420e93628d8f1b1c98653418b3235ca363c11b0d8e4b640598d2d268e34aa977c195033634ba974c1d305a24b9612182308df713cc22a46c7a7021b1c98686fb033635ac97492e525de341c09980cb02f602fc02b931f0e361b340aa87b919561ae49a280ad1aaa09ec9a05381a61a1b1c37d8d56a4d70d241b74d0d809a043a37dc6fb1a16343418c93808df705ec09980cb00ae01cc072931f0e361b340a881550f724e0435c86fb043649ac18c8cb110663512986c11b26194e161688300a6fb02fc2e5534981ca01cc9758148a64f067c08d819d0c8e4c9c6d784c709c236c2993c0bf01760e641cf8dab264e36a2975c6470db61f743778d49a64606c2363c30b0266032c0bd80b300ae35249c08d0700e64c7c36386cd0fb61ee435386b925d602b49c28d3f006e355c6ae82852692090c9be8caaa70b341c039830b019602cc6ab8833050a32ac121938380664df29c0c0b327020a34685538182f604cc065805700e64c7c36687b90d721bec17f821b24d54dfe29d85cea6fb055404352fd9afe4cd46a9526b82f602fc6a181d304ee02b410a92a50a7636f62e78d949a930c2c0cf86530ca205d49be8dbd00e6194c328819f02ea015c099817b1b7a4c7c10d86cb0f9a1b7407281511a92052c0a4848d24d6350c6c7822703364cf2935d345259235446a0819b24d6351a6dec21b25f935260a88133019605ec02b86471a921ee436686f3263e049c0d88d1709a648242638d1308ee347a6a4c19f0266032c3518dbd1a914bf697e8d0a9b7b1ae43298651033e05d4065817b017e02dc02b86470c9200e49bf92090796479c1f580971b7236f411e840f1aea09dc056537f806e4dfa6a4c6530ca205d40b9805700da086c6a4937f9a9e4b246c54d49808e02fc05b864724120f2c1e783eb1a92025c91d537d8ca619440cf817502a204cc065811b02f602fc05b80570c8e341c03980e5263e1b1c36587db0f9a1a7436e814b26fa359c90483cb23ce0fac6b28d691ac20e6401c806ca6fb180c2fb848d1ad6066c164537b84f2360a9bcc0bf082a10646e88df126ef159c2e753758b3237729b9c05700720e8403652e98c8e4ba29b8c2811afd4dbe05f80b700ae191c6a79209079e353419e834b08ee35241c04dd38ace4d9c6a682211ba54db61ca8382a6d714ec10c536986160a329b3c0bf0aae173a9b2c41f24954d8e69a92091a654d8669493351a494d7e185935d84860a1293bc647082e106c67c920919ed49ae072818500ea0b440a4931f252a1b723c9c011015a49ac342470f8f261c3a667c6030bee04d40998ccf19da03bc02f812d032e0b026a1c6491a8649dc6b7535b81de4d629abd3571a454cd60ef9334a6b3017c0cc812ca6af0b446bf5355879e362a9a9c10302022b5a9a6c05f01de4d329a8c1df04e14d3e02f934d832204b29a5c7330ea14d2606993451aaa09e46af934786320a329a2c0790c92094c11e534381de0452975c40b25d64d062e58d6ca57b4af4056533f8d6a02b2936c2d1015a49b40a446c1806a015c065815300da1b04084533d9ade0b446c1533b80f648da99cc72706254cde0a88155106632c299ac64900f6094411f533385560cda998c2d102914cbe02b80c5010e01b4995c6a10d554c7e0728122a6330b441184d2188be12d42494d1d8b963652661c60d2631314617d830c94034c7498c47e18fc61f84325471b80ae032c0bf81af02464a5437842ff81660a320f9cd0b18e21c6c911871b03e6314430185f70c92280467082c305960ca46818133137628644d38291053e1c8c3a087d905fd280638d81f3198603bc32986510c0617dc99582c11a0e0ca410d8d05009a043c0ba80d3263d1c6e68e8a010e364cac30185f70582341c10f8d21265b18f4166532b855e343238dca010e3633840998a611a054c5639986b09403280402b86470c9249946818309262a032c0bd81970336338468f813300da1a743ed86c70eb2049c0918477000e003468992091a2e105c25d83c094031924035871b0612066c5008d1e8e37343c324871aa653018c211932786920e22992c04d02291abe38787930d5d4c56019803719464bf668292c981a6097c1424a6181ae0a32419c07901a6097c96441f39a1a07cc63847278fa61ce20f9c72703e6192456f8af1134e0bec09893151a1d1c9e6868c710e4e07cc16688330262338468e82af0c7a341c10f8d20906719244dd89cf05f64b8a393c1f30c923434638821b1a0e0aac1578d0f19c204c438dc9bb05f6273a0f9cc711a1a0b2c07d8c510c9229844dd8833134e28640f987e30fa20bfe2c5931883e70a4402b8c510e361c9c14e82d505b207cc0fc821b05fa0bfc1198d070e160abc3e68ce10d964bf2530c1351a060ca4685497b92f6269c58e8103147525ee4bd8101020a29824bdc9f7020e25ea991c4d3098d1a3e38780110f261a3a990ccff0cde340298fc25f051118c6318931d8c961f443f187e08e0b1c7c3e18704a637172c68053198c3618c23c3c7f10fc61e1a98bc5af0ad54c561568ce09403191c50484bb14011f4e3ea87d28d771aec056527ba4ca49ea989c7830f3a1fda3b9c7e30ee5)) (q (ReplayFast.packedGroup 6 0x544670806526764a249c9817b00ae4df49b680ad0d661f6c3b4869d18ae02cc05b8d7b1a520e640aa8cad1066011c04d8d4107a200dc22381a500d90c06032933b25124df49b6939302f6015c056814318ae1ae43dc873106014e761e88446a72b33a46508ce5249a4b960e892e4a6d3015c09981248603019499d936d02f602cc1804ce180ca4cec944939302f6015c9be936d015a1adc3e686cb19c235fc9ca939c99c34df467093a305a2019499d9289272605ec02b936d015a1ae43dc873118ae02cc99d936d06034da418053ab80ca4cec944939302f6015c9be936d015a1ae43dc873118ae02cc142830b06014ea602b80ad0d721ee439886b70f9a1d2c35a87dd0e120e5419f83830a7608640e6935f84624d7c18053a7803208629d2c47719f14e8e032933b274307cc9828d22a73f16641e0539980ca4cec684817b00ae4e629cec06526764e6e6948d0902f6015c3378d7d273306649cbd38919d14e560ca93718cde35f29b6c27926e133869c9937d00ca4cec944817b017e02ec05b80570c8e0eb41e583cf07be479c1e88ce11afe35d41408dc30159338600d802d005e4e4c9be806526764a240bd80bb00ae09e40568ce11b8619bc6e24dc38d6e1f343a5833d005e015c1ca936b07053386032933b25124e4c0bd805704f202b435b87cd0e9602ec670819526d64db2670c06526764a249c9817b00ae09e405686b30fb61a9c329865102ea33846988ca5007202240888cc499c309e49c9806526764a2402b8ce10332347c6e193971979338613c939300ca4cec9448057272a33cc6508ce1272f00e495f539580ca4cec944939302f6015c13c80ad0d6e1f3436586b30fb61a74099931f1a2200e41ca806ca7274df41bc8065267605ec20e841b081e4ae46918d7f1b4e37c46f391e71b6e06540cc8cbf05a234f46808155269304cc9a45391879e35e29aad2ef1b66064c69d52a5855633b26c9c6a10ed9315e0328c571a3b49646c14c57817e315c9528d1c98af019499d8d6f04f2342c1688c57251205ec05f80570c8e192405686b50fba1c246c98d892412362c9bb8d950b322dd411b866b091e36f60ed81d923750ee613c82d1001a003c0a783b9046d364e032933b251235bc13c817b00ae02b435b87cd0e9602fc05b86472722364c1cd8dbd07060cf41a193549b7b02fc29d853d1b794e4635b87cd0d96342c032817b00ae4d9c6ca93911a5619bc6c78199271233aa9c8c195271f19bc6c7530d88324c329b6c0bf016e015c3238ddd24120f3c6e8833d06964db2986c647261a107c20e8195253d4e369048ddc8d8f05ec36386471b5a48246d5847725cd4c3e032933b1ae64a2405f80b700ae191c01b81d1002208cc19e8599261d4a7609980e50f9a4a729c5c1330e354e26099931ea5734ae46ea84151bbd4e1e6d9819919dd4e0e35980aca703479c6d65361855e365a032c0bf0b96019293bcd930aaa3622937c2d116dd1b1e3238417083636b49048daa80cb1b1c0cb80652497492c13f82811abd492e6b6827d1b6d019693b86c70322065c9c080b70c9201946b68d3d1b6e37c49258d7f0482077c10d8d52a497348c039817b00ae492c05686b50fba1c2436d80bf016602dc32382d103a608c4121924f029205340068003091a377c90483cb079e37541e8834b257e371465f839523ce49bc6f34065a4ee1b1c0cb93810c8e01946b58db31a3e4d846be82d12706106420e929fa53e37729c1d3611afa074c68f807302f602fc05b80570c8e02b435a86b70fba1f34384874b046e16646ee9209079e374419e834b0a8e4db69b68dc2a6c302dc32482411ac3077c10d8d5080cb358403292f99aae4b4e10d8d4280cb35840328d0a9ac3107c93b817b017e02dc02b86471ac207cc6838d052512342498280ad0b3248241e786b725a6344c19e834b0f9a34443a5936c9a0b4cd410d8d049ac31b1c0c880651ac2349c10d9360a54f086c6534d61a4ee019436381971ac219bc6af4d61883e05ec02b8073015a1acc3ed86a7016e192465a823d268a4cd4121821b2706329a65ac66f1ae5019620f927702f6015c03980ad0d6e1f343a586b50fba1d6c35987db0d4e1b1c0c88197017e02dc323938724120f2c1e783d1067a4a9c1a5843723ce4e2465a8065196e055497c4cb580e63584655803902aa0222032c07300ae151c1c18065072a4afc65a538980ae349c6998d310a8e4db2953c0b7017e191c36381970322107c0bd805700e602b435a87dd0eb64e1c1e7833d24121adc3e6874b2712349c69c8d3307324a9a9c4c6c7016e191c05f8197083e05ec02b8073015a1ad43ee875b270e0f2c1e892090d661f6c3b4866f1b5e36ac26a8399088d4e1e039841f0c8e19243378c591b5a12342cc8b7507824d8e169931b8cd24e1a627c6470c92313c69752d98b322dd293bc6c70322065c9c086470c92032c06280cd1a0634bc69d8d3d1a56329469c934523ce34a4627cd3505a216642468b748d8f1b1c05b864919ce313c674824103be086c6724c4f8d8e02fc98d86c719ce09dc9c08cff24ee33840398c4f02f6015c323864926c633e4246859916ea19a433782d319de4b6467180cb015a1ad43ee875b07824e1e1a2834723754d8e9b18ce100e605ec05f80b700ae191c90483cf19ee00b400d833d0696151c6798039072a) (ReplayFast.packedGroup 6 0x5ec05f8647033a066c0cc804519821c2c66d83af24124ddc98382d11a924d240554d499a02106467c43af8332066c180806526764a240bd8d3319ee0ebc09992ea99b74cec6bb937719a93306660827904f636ac9bb8db699834cec6b98d7726ee4db2385c045033a06640cd830100ca4cec944817b017e015c32380ad0d6a1f7436d8709075e48249bb83b70e16052400580e5046e4a2c680470b833a01141db86b30fb61bb40cd84b302f6191c1688d491a5d0ede35b87cd0d96019499d93991a510ebe67b8d771b560394998404599824df402280aba61a34f2022c06526760c0466a80ab0282050c0a88c57251202fc05980bb00ae054c0aa80450826106496e8cdb1972371c419924d1a9e090c01b81d104621c2c3e6868900220e2619e8388808b0554055814102861924679924f197e10341db83af0486097c6f38b5d046a354c022870b1aeb1f343444cd5a5f610646bf4cc1833a066c032933b19aa3304688d36d270d33060ce819919aa050c0a8830118ae019499d928902f602cc05b80570c8e02b435a86b70fba1f3436d87090eb61b2c66e8cd92412330469e92ef1a6a0ee42cc83bd046a0f440428243013e3292660c14302a2066462b806526764a240bd805702a605549c48cc1194220cc9ca4cd982a234cc0a9815519b232dc419924d25ca353266ec06526764a240bd8057015a1adc3e686cb272e34a266ac1510602315c03280bf0b9e4ddc6998155196e20cc6e9419d8602019499d928902f6015c3638dc31a2206746ba8da704f602b435b87cd0d96335467f93891a75335666a806526760c043638d11033a35d46d3827b1b864a240bd8647091a49249048d3519ba33e2924c30100ca4cec944817b1a6633dc66ec13324c13356032933b25120c046e1817b00ae1b1c688819d1aea369c13d80ad0d6a1f74384864702a2050c66a8cdd1ba133560a1815100ca4cec9448c570602370c0bd80570d8e34440ce8d751b4e09ec05686b70f9a1b2c3a586b50fba1c24323848d2492482469a8cf902a6055466d8cb9106649341218cd4a49305040bd8d3319ee12ec9b44d7580ca06741558301017e4ddc6ce4d1180ca0c046e1933b0d8e4a240bd80570c8e065c66282d104f202b46ba86b50fba1b6c384937d0292002c11b8d111ba237c490493749a230c046884dc3817e191c2e593651ba24de49c64d7582a2019499d83010d8e065c662827905a24a240bd80570c8e02b435a87dd0e124df46ba8dd11be2337669d920902a605546ee8cdd197a16649268243046935d66628d11891a19bc679c647249133163238dab1b6648242468dac8d8f4bec2468d7c8603019499d928902f6015c9be93930602348c6848cc504f602b2180c30126fa019499d86470c92370c3638cf316ea34440cd8d731b6e4dbc6a0c5991b5934463238dc30d8e19246798b7525424df40ce85b31b4d33ce6e186c725420c040bd8d1119e6066c977934919dd33ce6e192a127264df4032933b251205ec02b819d1b4e33cc056827b1aea03946744cf39b8633ca688cdc325424e4c9be81411a22066c6ba8d409b874a84180937d00ca4cec323819f03264d546b98db726de33bc23b8dad0b32123461446c78d8e4a84180939326fa019499d928902f6015c6e192a5015a4e6c323819d261e369a952d2a10602019499d928902f61ad43ee86db029603949528cee9b871b1c950830127264df4032933b251205ec02b81471b8602b46ba939b83364e1e6b9827b1b6d35d6032933b02f602fc05b80570c8e06746d3827b1a5233a46be8477091a4da46bc86cd079e1ee419e834b0e9a0e041ca8d749b870c040bd86470d661f6c3768cf30966066c9778d49a70e04cc6a44cf38d6e1f3436592a100ca05ec02b819d055634b49c492a12726019405f80bb016e191c67f848d19f20f3c6e1834b19e54a86180939326fa019499d928902f6015c08d8197270e35cc6db827b015a1ad43ee875b26de4a846d6536f80ca4cec944939302f6015c180937d1b6e35cc13d80ad017e02ec05b864726430f3c6e1834b1b511b1e180937d00ca4cec9448647028604fc990819f0322064c9aa8cef1ae636dc23b827b1852166436353219a22066c9be8d111b4e065c032933b0c8e3504987c27b19d235f423b85c318513506688819700ca0aac9c9933b251205ec02b80ad0d6e1f343658d2d19da4da423b8da29a230544180939326fa315c032933b251205ec02b8d731b6e34bc13d815302aa02b46688cb30d6a20cc92687dd1a8e090c3428709261d33869448ce1029e03949904ce1a6ae0b449b84cd580ca4cec9448231046a07446a98d510b324dba180c06518ae4df417a933b25124e4c0bd805726da02b466283010322180c2fb91d7058533169c9937d00ca02fc05d80b70c8e4e8c1e78dc306963442180c06526764a249c9817b00ae4df49b680ad0d6e1f343658301273635fa180c30100ca4cec944939302f6015c9be936d015a1ad43ee87090db6315c05982d10292002c118824305110c06032933b25124e4c0bd805726fa4db405686b50fba1c2436d8c57016602ec05b8151060233846628ccd05a24ea40a7800b01c608c466a824300960262666cd2902a63332670c30100ca4cec944939302f6015c9be936d015a1ad43ee87090db63384168814f001608c412193aa99c3))) (q (q (ReplayFast.packedGroup 6 0x15c3a5874d0f9a1ee435b86cd015a09dc6c78d6b24ca0aec69d93890e15349600e84311ba20e641a180b9081a03340398057030e32bc6be8279015a1adc3e6874b19c70e0c66cc53b0b8d32be3248d249947031465743af80ae1d2c1c183951b0d007691985cb003a0ebc24686510c9a1924218842d1b8e36b466c870b08ee12dc5b48ca309fd0ebe91983ae99ab192403d8241004233521d7ccdd075e09e4698848d0312007403980570e16376407280cd082202b435986b50d6e1f6c3ee87cd0ed21b6c384874b0292172c6ec8411019a02e405e80b50862371c1cc8cff19c608c21d7c48d0c8e02941d7807d085a008c1e74d31a46634c266ac6530c9e192403d823d048203040ef8cd49a63017c00e83af04f233742e58073091a3764066818900ae104405686b70f9a1d2c35a87dd0e121b6c35987db0ed2017c02280b9016a10c46e3839919fe08c4671814901be04b267fc057039a003c0e9838326d6359a671c1510ca2193c1218ce30132027c02583fe99c737642088cb9010a12dc223401d8286051c671801d19fe01143248d311b660c24185938b1a76498c6d14d498046030200eccdd003a1234671814702860114324870b1b5a0c24185938b1a8334d4651d2631b3d007624686470c920b446518021003a008c05e82412721338e6718d31255a36ca698c64905a235f403d8d25a46e09046b08d6a99c7017c651848d19b2337621685ca99b336b41568d9e99ab035413a4cd18c9201ec120802f0c8e10b41e74ca385a2328a662c07d0181328e91983af891a011432886470c9e029403e842d07960f3c017834b08121924060824101a635ba052c6491af201ec91b82411ace077c032c21b1a9d011605f8045018a03340328ca31a36479c2e593a280cb011406680c5017e191c32483af0326065405292dd19aa172c0328cc51b6637746f882d125b133160328cd5008a031406680bf014a4b741d781930c8e19246628b7519a219bc6a04cd199aa19243238cc5017e011406685cb075e379c5b384b91bda13cc5b74cc580ca0ebc0c982d11b620ebc0c980bf008a033403282d119a236ba032c0bf00ca172c1d7819503264cec6624cd5808a031406680bf014a4b7466a8ddb014a0ebc05f8045018a033496e8cd519a2376266ac3af032a12346f48045019a06546f180bf19a302cc37d40a5875e06540c98191008a033406280652676191c324937d014a331466a82d116ea2d9c66c859919a20c0266ccdf108ee340266ac6471b6633bc6db8daf196611dc8f38d41185102969be83af032a064c02280cd018a315c6688301091a02946c74cd1989e19bc650ccbd23ce378a627ccbf23ce379a180ccdb1bbd0296032933b008a031406683af032a1a3c0c98c5705a2064462780e526fa02949448343091a37c465e85990602354441981b72591315e6d98daf196612349c04c4f8e1632848f38cfc8d1f35f46568d7b091a479c6bc43af808a032c03283af055634b21d7c0450196031465280cd1a72479c69a8065267634a49be8d3d0b32191c3248d2f075e0b441a08b751a620ecc1fa8b5c875f011406580c5194a033469c91e71a6a019499d8d2926fa34f42cc8d2b014a4a246978c4f05a234ec0cc8ce301ca0c0469281dd04be4a1a180c057006e07443478236808b019405f864706020114689920926ee4e8a022c30100ca4cec944817b017e015c02283af0322064c0ca8cc11b8602b435a87dd0db61c243ad8c5726ee191c62b9209198a0edc92680e5029e0b441698c591b6636b498d939e8cd319a48dd43b79a020edc6db4c5799ee35dc6d583b781ca0b440a743af808a0c04032933b251205ec05f80570c8e1924668819b033233049be8c57075e48241db8cd50db61f7435a80ad1a924c1c1688b752692170469e4cd58296053407282d119dd0ede05f80650602066c660933b251205ec02b8cd5076e02b262bd37d19a206640cd80450602019499d928902f602fc02b86470c92337462b8cd92412352498380e505a22dd40a785c10dba4a7469e4cd99baa34cc95c841302aa4b7262bccdd26fa02fc032830119a2066c6608199008a315c99d928902f602cc02b8647015a1acc35a87db0fba1a7436d87090eb636f466c9209249a03940a782d11a5e36b49938133273e0014036524d99de33e41dc939e99b336ac1688cd899bb4df405f8065060233440cd8cc103324cec66a8cdc99a3019499d8cd126fa02fc1808cc11b4e09ec93f4cd1a6fa019462b83011b86011499d928902f6015c0568cd10556369c927924d0c8e4824032933b251205ec02b80ad0d6a1f743ad804524c24e7c6cf5261817e02ec1c4524f86023672926c06524934cec6b84cd18d6a1f743ad87090db64a240bd864719a205340a5800d198a0b446d58db724124e7c6d64cd182f602cc05b864702a233146de92491b5634bc904815302aa36b46688cb30b32011c1df83d101354926323864905a233645ba92091ba719bc9ba4dbd9a7a36dc92782d10486053c0058230998b35cc6be86bd8cde35fa0cec6bd01590116180806526764a240bd80bf00ae191c0228193032a331466086c71b8602b435a87dd0e124df40559209033a317c66dc66f1bb9317e1688599091a123c11b8c5f0cd636f2385ccff091a33e20cecdf1091a33ca055cdd50cde3742022c30100ca) (ReplayFast.packedGroup 6 0x49da626c18700e64c02335c42f086637522a2c01d008a191c2688ca704f201cc0c38057015a1ad43ee86db0e121d6c93981d90a8a018435b87cd0e960b4400e84251bb20e6467f82310486362c0edc0b5051107661688279030e01cc324848f077216641de823711a208d41e8800b03a2076c0ec82430cd605240a880852376313462980490141151693985af06f2329c13c8073030e015c05686b50fba1c2416885ff0bee15cc2a28c55a5ae4aea2a2c5af0bee0de42ff857305a209e40398649091e166411b8b7b03a6076c0ec854518aa46ea939c01d25164a740308ca704f201cc0c38057015a1adc3e6874b0d6a1f7438486b30fb61da4168801d008a191c32492730d9a370c29d83d1076a0f549d388d1046a134412180b50866027465f528b803a4a2c94ed3031bbd4a2e653827900e6061c02b80ad0d6a1f7438486b30fb61da4168801d24e601143238dc3076a08dc26881d3086635b2939c0450c8e1344926c4250866379a6e1c64707324c8c2234ca7803a329c323804524e1329e00e8045075e49346e18281030e0074039804500ae191c05686b70f9a1d2c653933b1af249cc6a7cd4f247301149544d4fa67610946bd8ccb8b6a1b32653cdc30502061c00e92870282329c6654d3fa472371a665c01d008a191c91c8d88994f0a040c383b39b1601cc02b80ad06860ecc03d86b50fba1a1403980570c92090400c802b039a077c69f80370022038c08a8cca8767015c05686b70f9a1d2c02286470a8e1b3426884251b19050603d807300ae02b400e80450c924cd49a2823d0482090c0e681412582371c35a87dd0d0a1acc3ed86a700e6015c6a68cb7006e0eca0a0c07300ae02b435a87dd0d0a1acc3ed86a7194e00dc10d8d6719560d0c0a04ca78d6a1f7434286b30fb61a9c03980571a9e329c1a18033028305040435287850201cc0c38057015a1adc3e6874b008a191c6bc8d5524c249ce91c8d76a4c3011432385470d9a35ec21284d09b8700741d78dc2a49b4b0495c4dc39b2a35466bf807b246e35b410d92fc9a9335246e3840d2466372a6a4c415081e48cc6ec468b84fa355a1d7c647008a10cc268401d803a0ebc3458d4919421c2c6d94ca1994201cc0c382d11aa1328606280cd194135466c78647241237c46e8841d04f6015c05686b70f9a1d2c37c8d5100c21ad43ee8709008a2db46f18dc319c614ec10c81cd0b7a08da6e1c27b001e16cc11b4d519be209ec6e8805725ee35aa6a4c3af0d1635f403e8cae8d170ebc34580cb1a76363c8eb8da298bf15cc62bc54716f51a2e1d78ddd0d1636cc1d7870b9b1e1a3e02286490e160c22345c01d075e37c420c807300ae061c14080ad0d6a1f74384868b2676317c6be468b803a0ebc6f8841900e6061c02b8281015a1ad43ee87091ad61a2c6be859905a2074c11b468b875e00746f8841900e6061c02b8281015a363c03d86b50fba1a1435987db0d4e0ebc03980570c924d1411e8241197a090c0e68033076736f404383b30283050400843af803a01146a8868b075e35246e180cb018a033462b868f24b1370e345801d1aa20ebc6a48d1d003a4d9403981890d1635441d78d491b6e09ec02b80ad0d6e1f343a586b30fb61da40228b6d24c236bc1558da09b634e741e64d538a8e355a1d7cd51008a354c1d780cb018a033462b8dc30d1f2db49328d38875f1a2c00e8d531b6e09ec3238d5124124d940c4807300ae02b435986b70fb61f343b4924d1b121be43a5807d0c8e1a3c6d884cb08420f3c19e85b5075d493600e936500e606243458d531b6e09ec02b80ad0d6e1f3437c874b0d661f6c3b486471aa248240228b6d249a49863239209008a1924347924f9b560c2418c8d9ca49b36c46e54de9808a19246edcd5f1bb60c225b6c07d0c8e2db26d8c27b00ae4bdc6b44d53803a35443458d49831201cc3378d49018a03346274d4984f24d9402b80ad0d661adc3ed87cd0ed21d2c6ca86472412375403e9365008a1a3c6f38b6d8842036c363cd49079d1a3e02b839900fa191c25d84b70702111c19e83d107991a2e6a8801d26ca062403980450c92354c6db868b26761b1c6b9830924b21a3c15d830b24ca33a469480e508ee4e2c97381430b862db2345c68b003a354c6db8d51008a19243478db1249609fc1848d571bb70c646ae4db18c8e01f43248241005e0f341e881df047a090c2fb92090bfe15cc9b2818900e6015c05686b30fb61a9c6de8db1012e16cc2da92bb028629da6dbcda71b6d1a2e6a986471aa2482400e9365031201cc02b8d7f1aaa35cc13f868f0d161b2c9408ce9055a35c26e1cca323ce36326a9cd51003a1a3c6a986bda6761af2347c07d008a192406180c5019a1a3c1208021018210846c693451975354e00e82f5249635449b2818900e6015c05686b30fb61a9c3378d529b7b00cc0454db1a54e32aa6a9c07d00e6011432386491afe08f41208243005e077c1e68d5307a249cc01b808b197d35060658d409b0f02d41464d618cde377a6a8c48d003a377c02286490cde36b469283089a630aac6cf4d259b3e0c646c5401d99ba48cc00e85ca8d9b103402b83430d99338e02b86cd87320e0a00ec01d1bba378c05c84311ba234946d98caf1afa1b34956928c8d9b0e6400e8ddd0686103402b86cd19c51c2e18c8da28d9b377420680cd00e6)) (q (ReplayFast.packedGroup 6 0x32ae35a87dd0e121b6c0c3807319e635441dc8caa996f35ac3378d6c99571ad43ee875b0db6061c20580b5017200740398cf31aa20eec16883d107a60f540a68dc5197e0544025809a8d8f16cc61e43cf830e102c05c80730c9210b42188dc71aca09f405686b30d6a1f6c3ee86a70db61c243ad837f077600141dc8d77268a08f465b824301150dfe13e80b5017201cc1e883d307aa36e465b9345009635dc974809c8603061c03983b91aee086c99a8d4c814b007432385ff0bee0de405285cb0ae60c046af8cbb1b6d0c0605285cb2496103c039804500ae191c0c380ad06fe035c180807d0d8d0c0635b87cd0e961ad43ee875b06f2103c00e80730602338c1e792d70a8e0eec5aad39f07aa1d466aa934519550f3e00e83990c8e19246a882d116a90c061a1830086ff015c207839906f2172c35b87cd0e961d4435a87dd0eb61b6c35987db0d3a061c2fb85ff0ae6191c670837f00fa0f3c19e85b519c50dfe21b864d0ca213fc1cc840f06f20074039837f19c64b5c2d883c099c310dc326865109fe007432386491be234f46a884d524dd0dfe00e807300ae191c002800d06860dfc036814b1a6a069461d475186f20e041c2833d06860ecc96b8dde814b0de400e86470bfe17dc0528db31abe06243a88ccd9b6e332e2b98cbb8a8e32be2d98c428ea3103c00e807300ae10b46d683430ea2329666c86cc8ea31d243a587dd0f9a1d6c35b83bb015a0f5413b814199664d146b940a58732103c1bc843700e6011402b8187014a492c21a80ad0d661ad43ed87dd0ed21b6c6528caf028202f405c8647025a1d4401684d31b61050605e801d008a0502657c073030e015c05686b50fba1b6c05c801d19c232bc99a847719ca086c6734ca58d6e1f343a586b50fba1b6c35987db0ed21a740c380b501720e64207801d00e6011402b864707020e1419e8005001a0f34036814f02960f441688151088e354426981a50a8e071469340a5830e02f405c840f00e6011402b8649014a3294056827904fa35ac6aa84770482339c015812c8ea302d430185f703920ca416040a5885a061c05c8399081e01cc02b8649197602b413c827d014a35541a19345047a0e0465582430ea20f5498a8dbc9977015c35a86b70fba1f3436d874b014e0e02652c42d081e1ad435b87dd0f9a1b6c3a580a719b2338a5aec0bd028304b40c380b900e6192401580df01de09040a7814b05a23332053c187003a01cc0068343029e0b44052401d808a192400e80a70282030c06580c5019a2d749398cbb24ca0c2403c8d39063210940a34c5f8b9636da62ac0ad252204920a0c01d0c8e01140a084d096bb191c6d791cb1a5d2d6e0be92db057634ba354c647239649946d743b38c8e08d603e83ce828f499c0604141803a10bc0a08d89008a1924053801d085e493c0a0c01d084a05046c680450c92029c00e8425028236bc18483191b41050605381471a3a00742198147014e36dc0a0827b085610bc205807300ae17fc2fb85731b1608d405681450b6a4aea11ac6b70f9a1d2c6a986cc828f029c00e842b0766051c6988dac828f051c053801d086636dc0a0827b016a01cc3248599046a16d45bd42358a761b343a482890fba090c3848234828f0ecc00e842b014e01143248143028e1aa46d6830924ca0aec1858d35271633e2354c40b00e6029c00e84331b6e050413d8057028a02b435b87cd0e96332a1d9c0a7003a050421580450c920ecc3548dad06120c646cf46a9803a10cc2fb842f0bfe15cc0538db7008a19242cc8b7b0a8e376a1d9c0a7003a10cc6db814104f6102c0398057028a02b435b87cd0df24bdc6f44141814e05041d9933b24b235ca1d9c01d086605040538db7085610bc20585ff0bee15cc6b783b3028a354c95d43b38766151613f8d568283029c0a0933b24fe35ca0a0c0a7003a10cc6db842b085e1094205807300ae17fc2fb85730a8a31543548141268a35cc6aa926504fe498497f86928283029c659814124ca05f465246a98ca2193c03f83d5080a19245ae85bd16b51516053801d081601cc0228649028a050c354854502824d146b98309063235c20a0c0a7003a10cc6db842b081632b40a08caa8d53029c00e84331b6e10ac2058d791ace050613f81408a8b00cc1ea80890d521f743b58dc2814f007402286470a8a032c06680a718be472c9608d3298bf12cc9654c4f884a10bc6e540a7803a151406580c5019a32ec03c927324e20b4406180450c8e17fc2fb864906f2029c26692770b96317c627857323ce0f2c69c8d6907d6138c2a38cff16ad49de03080c0814f007421580a69977191c65d91cb1949317e1bc86470bfe17dc32485cb0ae6317c8e58d351a7a349c2cc8c5698bf37646f3859918bd49ce3238d2b23963632938c6471b82472c69493451949370665d93451af534fe6bf9345197d029e2a280cd018a029c00e8057084a49346ec8d8d19760d0c9a28d7b03b21f743a480690b6a0e0a0ecc6db0e121d6c0ec4c5f86f217fc2fb864918be35a267fc3951b811516323801d008a49c42a24ca7873e111a335c07d0c8e0f3c1a580230796193c5b680c101a6072a2a2c01d008a191c2a2840b09a115166538279030e0074039804500ae191c05686b50fba1b6c384875b0a8a19ac0ec8d3e8cd7151400e80450c8e19ac2684c53843e) (q (ReplayFast.packedGroup 6 0x740398057015a166c35a87dd0eb619b46d98db7085636b41a18ce48cdb019499d80a71a2201cc02b80ad0d721ee439886b50fba1c2436d859b016a007433482d1029e002c9af4669a67635f421586b70f9a1d2c99d8d511a9e35e22cdc399014e019400e807300ae02b435b87cd0e960d1c6db93610c8e33bc23b83cf985216f41c2434780e6015c05686b50fba1b6c05a806500c200741a382d1275205340a7866f1b8a054406f80e319be0f2e0278110868f1af403240a780ca4cec00e807300ae191c3248433085a10c407580a71b56316c6bb8dd11b8e0bf6168827916ea02b42cd866d0d6a1f7436d8347029d03ae0c381891b65029e039805701d602b405382fd04f2365a17ec0652676029c6b840eb885a0292053c42d086602d4032933b00e6015c05380a5015a475469782791a51029e21b80652676007403980570ca219340cf84ff014a02b405384d51b6609e46be40a78c8e19245b78c3d045a0bf46b940a599b21adc3e6874b0d6a1f7436d86cd19c6029c6d64065808a0194052840b01d6172c6d39365083a10649658b6d25724b046ee40eb8816103c9548388814b0194324804506120c64933801d0c8e029407583cb1ad2036c5b685cb0182359c6d3807b128a16646aa43cb80ca007405280eb0b96369c324804506120c649338647079636746d0920901b6367c060807b128a16646b843cb81d602940328649008a0c2418c9267003a191c2ff85f706f2172c6d385730a8e36844a080db018103ae0528065008a4aa417a8c5f076e10dc93286510c9a13fc075868e876f011432483090632499469640eb803a191c26a86c6814b0194022864906120c6493280a502fa34b2052c0a500ca369c324804506120c646ae804500ca1924184831906164994039805704fe02b4359821b0fb634b46a286ed199e4cdc0d740a5808a019432483090632109c6d0806524ca10cc07584310c9201141848319014a3672075c18902fa34ea052c0650c92011418483191aba01942168649008a0c2418c8073014a09dc66c8d9f06861b34324804506120c6400e80730e921f743ad83bb07aa35c49a28cb0814b015c05686b70f9a1d2c37c8cd919c6003c10a406580ca02946d780db003a011432380eb0b9636dc1db8dab00c648241dccdad0182191c03d934112890ede6db8d5f0c8e17fc2fb8379199503ae03280a51b5e357c00e86470bfe17dc2118427199a36aa052c0450c8e029420584d101d503b6323840b008a13346e584e11b9d03ae32380eb26ca37c420e8419271a02aa075c40b0b95029605280652472007432385ff0bee10942178433249a313c6658d68814b02942e58cb7030e01cc02b8065014a172c92580ad003a191c32480eb06f2482407683b705a2374c5ba43b780c601141bfc66f1bc635f4118c0db060103b60c3807300ae02b435a87dd0eb61c2436d801d0c8e19246f38d5119e6036c16881d307720eec463814d04620f4404281510486027c65f40eb803a191c2ff85f70ae602ac65d86b50fba1b6c0c3801d00e6191c3248df118c23544168814f16e619b407680eb0a8646ea052c065014a492c1bf80ab0846378c3378de686ff17fc2fb83790ae632dc0c3807300ae02b435b87cd0df202e400e86470c920dfc2a38b7305a219bc6be92af04290dfe0c3807300ae02b435a87dd0db6007432386491be231846f38d51084235841688b75029e166c336834781da03ac8dd40a5830e019400e8073008a015c30185f7085a109c2188dd91bc635a46e5827d015a1ad435b87dd0f9a1b6c3a58cd9255633f45ae91d7058101960528065081648e2032c0651abe0294022864709a20074039842f086610ac6d58db71b5a151c1a186cd19ca1d2419ec7dd0eb50196032840b081e104c20685cb19e5019605280450c8e0194268430180f60302169c07d079501960c380a5003a01cc02b842f086610ac92580ad0d661ad43ed87dd0ed21d6c0328d651ace35b41a18b551b850196039818700ae02b435a87dd0eb61c2436d85f7086617fc2178573085602f400e80651b8e0dfc18083ba80cb01cc0c38057015a1ad43ee86db003a0114323864900ca0b440a78b7301be03942a3812d1a010196039818700ae02b435b87cd0e9635449438547266a1b3403240a5886e007403980570c8e02941698389068e36cc6af8dab031248246d685cb249636dc05686b50fba1b6c3ad833d19c90e263238411081a4a7a1a3c2d3014a172c92580ab0c8e4824039818700ae02b435a87dd0eb600741c4834719b6061c039801d0d6a1f7436d82d1029e037c0318045025a0eda1c4c06307110d1e35a87dd0eb600740398cbd1aa10d1606b81c485a7029400e807300ae191c05c840b079e36cc62c8dab031248242188dad249636dc05686b30d6a1f6c3ee86a70db61d6c6728005001a0d141a3814f19ce35cc169866899cf19249a2823d1966090c1ea808a99cb4e7c1dd8d7307aa4d14659433d8c8e48246d6801d00e61944327833d001a0d040a58da9043e086c0a88db51a8e14bc0288833080a0dc21e7c40b014a007403980570c8e061c1e7924b015a1ad43ee875b015648246558ce5197a336e9cf8cda997b19bc6ee8d7d07764d141ea8cbc99cb029402b801d079e102c0398187249602b40558cb70d6e1f3437c80bd067a003c1c5853b0429) (ReplayFast.packedGroup 6 0x2960528065014e133492c86831b120f3c039804500ae355c1df80ad03124b046c743bf8d6a1f743ad92d30c8e48246c5801d00e616641df843d17b1133603280a701db0074076806500f648dc6ab822725a5029e05280651b1210c49bb8d5718a61712052c065003a191c2ff85f706f2029c05292590d0615cc65d8d56814b019405380a5008a191c26882fd9b064e3c6ca40a78b960296032801d014a4cec053925901db191c324933d0d1e3652053c0a50866029c07582bb2519029e2168433014a4cec1cc8065003a015c3238649014e0aac15d80ed05fa1334614822d16cd0bf61cc807300ae02b435b87cd0e961b2c4a08da305fa4e92266cd8f08ee33aa076c3791afa35e46748343250211dc367934b0701029e216806500e6015c05380a5267601946b740a586f2019400e86470bfe17dc052857301da061c0c48db71aae363c97c85470856310c2cc8d8a81db019405283cf00e6015c05680ed0d6e1f3437c84cd0d064bdc6ab44cd80ca02940768227003a0de42fb85ff0ae6191c3248d57267a36542a38b72879f492c2a28682814b019421980a50312363a052c06501da029413b8d56814b011432480a5061210b469282fd80e6015c33680ac81db019497c40a5885a01946c1806500e6015c34580a4814f4dec052c0a50159019600e80450c8e0194030933b014e102c17e83cf0b964d940768db708320ee406d80c10b822512076d365003a01142cd92c101d90f3e17e840b06f2105420d83b916da172c95c43b98c8e378c6ec866b09990bf62058647081e104c206838919e613349bb866b1b8d029e03280a705fa061c5ad92650d5203aa17ec0a700ca4cec030801d00e6011402b86530ca2191c32482fd07724994184830b0576170c2e58da70cd209ec05686b70f9a1b2c1e780db16da030403c894502ea166442f8d3502aa32e2334c0451af634a467480db02660394060871b00f2055465645c380e6015c2e186b304f602b435b87cd0d960f3c21186c6879f015c69c938919f90ee617e80a700ca4cec030801d008a0f3c2e583b90d7a19a438543b99b5e36dc06d8b6d077119a632386490cd11c2e65a8d7e879f313c1e786b30e1619bc2cd470b9b5e108c6d546b3879e379c2118dd48b8735ec2118d76879f109c2188dca85fb0074022864705fa0f3c2e58da7118e170c268870a879f0bf403282bb24ca029c99d801d00e6015c1e78da7118e170c3858425085635ec6ec827b0d65231e17e8065008a0aec053933b003a01cc02b8cfd19d22db413d8cf90d6702b45aa833d0d69170e039864701ca11dc61485c325cd0f3e03986510c8e19342198427068e13fc6bd8cfd0e12039423b8c29045a4b9a17ec0a700ca4cec00e8073008a015c17e85cb1a2202b435a87dd0eb61acc6308065014e0bf42e58061003a01143238649079e19a616888c70cde030406d8de685fb029c032933b00e6015c17e83471a2202b43348daf084a36ca334c6b50fba1d6c053834700ca4cec00e80730cd2316c212842b249a2d546ec43478866109c6f142fd814e019499d801d00e6011402b82fd1a2202b435a87dd0eb60d1c359cd731b5e36dc5b68b551b590f3e3378d5085fb01cc3238649085a109c6ec8daf18ba0bf46bd40a780ca011432380a7079e061c5ad926509a203aa1e7c3cf00ca0aec155926505ea029c99d86b318bd0f3e0538065008a30f41e785cb0d7a36cc9608daa8d7b4cec00e80450c8e13442cdc6470c9237446be8df124120b4496c8ddc879f01cc02b80a700ca30f466080ad0d6a1f743ad933b003a191c32483cf0b3631646b98db71b56482435e8dac987b029c032933b003a01cc02280570c8e30f42e58d11015a1ad43ee875b18c235cc6db8db316aa13343358dac98c31ad43ee875b00ca4cec022864709a2316e00e80731be235f46508b551bb930f605380652676018400e807300ae191c1e78d11015a1ad43ee875b0b3635cc6db8b551b5a01f4990459b814e019499d8061003a011432386490b36035c06088c70cde4d5a2cdc4b30cde33821e7c5cb014f019499d80a705ea49941558b5b05760f3c2cd86b31b4d1b1e67b93891a651ace03980571ae209ec05686b70f9a1b2c676931f026634b22cdc4311b390f3e0538065008a192415d830906160bd49328b5b05564cec00e807300ae191c3638da7079e1c2c215859b04f602b435986b50fb61f74376875b098e134c5aa8d3519f204cc0da4b5586864e7a4a0c381001a0d0c0948cf88b3701941559248879f0e6400e807300ae12cc2cd827b015a1adc3e6874b2526191c1e746c7814e019415584331b46029c03282bb086610dc932864d0ca213fc17a8b5b2676007403980570c8e166c36380ad0e1208b461e84b918511c26323864916de12e45b346c7885a029c03282bb05ea49945ad80570d6e1f34365866d1a6a33e409980e508ee0492336c6b70f9a1d2c652459b886e193432884ff0c8e34a467484d508ee3092053c59b014e061c075842f1b55029e2cd80652676029c688801d00e6015c3238649015a1ad43ee875b0cda31646b98dab1b6e48242178dad1b661af62cc8ce526c62dd2336c0652676029c688807300ae02b42cd801d0c8e1924655866f0cda0b44347c5b316e919b66be842f1aed166e032859b030e06149b08cee8b37019499d80a71a22))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba63ce86e88f5b1f0c3d947658f861d923aac7c30ea91e9e3e187a68bdf1fbc2f7476f8fde1eb2399c7330edd1d1639987448f231ee43c846f38f721bca342c7dd0d09192e3f5864a8ec31fa4325475b8fce192a346c7e50c9517be3e485ee80231a3400846898d120042342c68500211a0634080108d0f039402c8686829305f40a447518c264c223a5c0d923b50f1e03e83c6814301e4050409d80f20272299c6170a650f2603e83c8879b01f41e6421980c20862120c07b048108ee03d823a847f01ec11f42df8c920b7a31fc6150c7d127e323849e8943191c25044a38c8e128a24ec6470939026e03c809a813301e404c409f80f2027a096c05f025914c630b85308a73185c29c45358c2e14d229bc6170a6d190630a86408c8b185432246438c2a190a172c64905c90b8632482e085bb192416e44a58c8e12921c5c06307150e36031838c83e701ec0f94731803a4bc238dc35123d51c5600e8c988e1700746484709803a323a37cc01d19151b6e00e8c868db3007464146cb803a31da363c01d18e91af600e8c728d73007463746b7803a31a235ac01d18c51ace00e8c968d53169c333414980e6038c0a981488d1f0fd4228468b8e3e05c63e1871482df05c4332816e8d0716ac136466d89e6071a335c163008e0462334c19509c607121c7c063071d171627185c3832a133a2e0d1fd099d0ce606c845086630ce432c83308b371ccc3b0454583b20114324831905fe0c22266c6a7091f1f6c36c412381c204bc091438984e6034c14641f38c9209020ecc01d18fd011607582fd008a019e06b8067051902b60c880c080cf00741948c7e808b0074640801d19120e24033804526764a240c3933b1a2200743238649193231e420c859905a22dd446681d90fba1ad405681f3003a191c8e684e1191d0e269818067803a32041c48045267648cc03343cf88624dda033c01d18f20b4403343bf891e46ea11ec07b0ca6193c324927904790ee635c80ac808b011417ec01d18f5019e326865109fe00743238649239232446458c7309aa2dba022c0670bee180c1648045017e172c0cc8388808b0114075c01d18e101160228067803a3202022c07300ce1924022807b0482008411e8243268a4cd40c382fd075e00740758c88875f036c21180c081d7007464c841918ee016c07542fd830e01cc03392b925621924022807b0482008411e8243268a4cd41d782fd076f036c21280c0875f019c1c4c01d193219bc6484067803a31c42e58431003a320403980672466011403d8649047a090c9a293352562352417e4347802235d435542fd803a3224075c01d18ee322c63a8c6304fa00f41ea80c9014f4af404540458bfe17dc324804500ce4e840c380eb1b5a357c6b98db7258216642b98dab05fa151c0a28b7a80cf019c6879303014d019e98180ea808b180c2fb82c9015601149d0801d0c8e17fc2fb864918ee32046448c9905a216645ba91c9258215cc62b8c86808b011406b86030bee47541604045a466019c1a38d1b1a06033c02285ca868f172c91980ab00ce10cc0228389076e0ebc69d80cf068d0ede6ec80cf1a690ebe168864d0ca213fc2468708871336bc0678d2e83e7007463980cf191502ae00e8c7880cf019c13c82771abd019e1db8d72808b10c4958843308164a2405686b70d721f343dc86f90e6201146c3830b08624ac4055938500ce341a055c4312562357c033c1d319b20852022c6b50fba1b6c6b98d791a1235f42468b5c803b02ac033801d008a19249118308828f015c0568057251d019e03380ab803a342a033c01d1a1e02ac022864709a2019c0a340ab80ce00740f98d2307124cec0554389803a348c0f98d07071202ae982842b01550e2600e8d04828f007469180ab8cde347a033c01d1a1e172c919801d0156019c68d40ab8862051a033c42d01560ebc99d801d0866029c20592330712342413c8066875f10b41d780aa876f09f46aa43af803a10cc053840b24660e24683827d00cd0e2600e80cd1a350dfe3a3869c828f007468940ab803a345a053c18f1a3d019e66c806580ae01dc34986cc803b0114323801d00ca030c06580cd00ce029c6518d2b1b1a01e48f38d410156369c1d78d89084633546b7859906fd02ae2139263028d029e033806501960eda033c0670156029c6db8045003a019406280cd071232cc8f38dad0b32191c1bfc06917b10bf66af8db70c8e17fc2fb85731b56151c62141418f8e1d0439f831280cf019c055c065019a029c06580ab24e60bf2055c065018a033405380cb1a7e49c40a080ab26764dc2055c065018a1d4406580cd24e2029c69f8045003a0ee41df80ab00c60dfa1dfc6470bfe17dc1bc85470ae624fc1bf43b9808a007403280c5019a029c1c485ff0bee108c2b980ab0a8e191c65743898c8e19246c68daf1bce3704168866f16ea378c2cc8dd908560ee2053d233014d03b693e8748814f019406680c51b1a36bc6e0806785a2019400e86470c92019c4d940a587a21142032c0a500ca007402286471b1a03b41c48d95075e3624053842319aa35bc2cc8bd900d628221d7d2591aae365432986470bfe17dc327864906f2151c2b98c4316e6086c6a182270b3208ac6c58ac123ce09c2076c06501da0e2603280a524663632052c0a5081e104c2068389075e33ca053c6472545) (ReplayFast.packedGroup 6 0x478e332833a8c6318343184f3782ae3cda8efc1e50431476e9b9925d25d907ae0f581ed0c1535c66b882f10135473626791c98166114a8ddc05b039e1a02829c329050940ee82b83d720a540ce13e818f256d3f7e069825301393f5631086729be3035c0c980c09bd312b41f486669bcf0ca41434de381ae377e0ca80c09bbb3eec1cf8fb49bb713cc2404dd988620e326e9c42308a1374612881df047d1fb63f687ce8927117424945238a0e148a6e7c0511905372e34b87d686ff0dfc1c04cd599aa372c098903b0b3240226e5cfab0b323f7a3c3c7870925371e01983d50111371624683ba9b871e6c3b044cb89963c126e0c0e101ca3bc26dec34900960ff404e85a906e9315602c8c549b7301440184db78a2a36d6315860a814314dc2d385a9014136ce20e853d070535e62148d789b63167c6d7c2f5044e0b726d6c78d0fee1e2c3d685b30b3a36ae2f186709b5309946d1c0d30139367e90b87389b3b0cd40b386669b2f0c0c1704d958962025c0bc4d8fa35619c268dc2f51a351416282851e9b07116c6c14d8d8972362e98584d91b131e6c3fb4d83a61611bc36a87f2823319ec33341138232005c0894d7f8b6619ca4adc7ad0b41247e03b807512b616843d6891f1afb18443ad4d7b81aa114a6bcc351071d35de375816086ef184c3ad436d86da006c1bb4d758eb61a5c2ed4d738f6e1c5c1244d7181aa02726b7c04b07d635b61a5836e9ad71de43b04d698ee61e8c28e85e908d9126625d84989acf116c3b9846c85af0bec16b4d519aa216826b2c75b0f5a168a6b0c6050a6614c4028834d06dd1ca63949217262116862d985a09abf070419a4d5785ea0b7a6aac4ab093d354e37487609aa31dbc3b14d4f8a2600c26a6c5d10ce1352625b84949a8f01cc03b8d0b08ba1e246a1c6d508dd350630d86328fa71f4c23785e50c6534fe0d684da9a7b144c28880309a7701c403a824a9a730ba433347278e4e0c3a69ac1bf03720302699c437033e13fa698c10702c134be3d6875a85b31f7c14892e105b134b614882d89a5701dc0388d1e9a5301dc03a8d109a4f183c3ad4d25a63a18ca68fc43f07b5347603980710352057a68dc19f0669344628385a29a1f19f43334d0b88ba125a682c7650dcd340e00b82069a0312a42514cff8096026a0e5c2d3046a0d2c0e54cfd809a083267cd2d50e9104a602c84770fb647e40944cf7807601640638cf702464a0c3534cf782b2021a679c617041933be257817899db00e41ca838306ff0dfc0364ceba26233a61ca912a99cf109c2e44ce58b56101a280c0b50b9513ee280865709f5321e0438c870361338e0c592ec99c3032401f83d90115337e023811499b713d43334cd981b60a222b1c425099d157e2af85630c1533567ea81312065333e0c981c285670aa41598ccd86aa0d4c3054ccb80ea09e49364cc189e6113265fc319196932f61a7836e99770cbc19386669973108c1c74b6f84ca2dba65bc0d7063a0a1265ac0db051932ce208875896b701345ad87b299630c8c3334caf80660e7c1ec806d195b4cac0444caba50649a2650c30905d63282056c05f0159329e06d8450994b0c745304ca3863a0a32650c293240532660cd91e2992f0cfc1c04c9180a20dba647c12d191700b48fd4c8983620224643d2d50ddd320e1a78372990310cc2e64c7f885e0e3263dd2f3036131e61a48c77885e47ea63ac02b022931ce0d886f118e34a540914c6f87b20222634c02f0419318e21191fa98c315541c74c5f8a5e2b0262ed25f0429316e09291f7002131662978c578c7a165a629c26904ce199a627c34923f5313631e8484988711dc0944c3d8eb249a2614c4e108a92f66906820696f700841034b7586920e3a5b9c33f07052dbe1fc809c84df10c4060426b84de198c1354b6d809203441338b6782d202625aec30b27152d6e01581168d0f4a0c3434b558d564a549764ac186920dca504c64b0e7e0c3a1a7c34f069a182a4d9c04904d20ff404e49458d3619c24a0c761127f1e6c26b48cd81de04b2463c1330d0d217e31e8594858f011c9a142bf857e17f416347ef8036477a053c071014d1fae06392be80cb105403247e980ea4c623f3c0cd194d1f9603b8b548fc709f462647dd80ba4bda3edc41725551b0607186c08fab01c499747cd809a4812091c17f02450ebe03183ae8f9305fc9b447c3881e338a3dcc01d23911ece02682068f57191c8f4406d80ae01b2290c60f0a41148e3078522811701c4045423380ea08ca0a5c0730295053e039814e870701741c1408780e2021a1dec07707790e0602e8380870f01741c3438580ba0e120a6c0730299085602d821482530164094412580b20492093c059024d0eee03b83ba811301c404442a18c260a8214fc613053d0a8e30982a288e7184423944718c2211c2237c61108dd0a76309829c846f01d411b43c180ee0f02236c61108d9149630785248a3b183c28e451f8c1e147a3d2c7d50f551e063ea87808ea71f543a947038faa1c0a369c7d50da51e763ea87a48e271f8c38946898f9a1a22361c7cd0d851d663ed93828d031f6c34047418fb61d6239fc7410e7d1cbe3a0872e8e471d0439147178e821c5a383c7410e0d1bae3a086ea8daf1d0436b479b8f3a1e6a3c6c79d0f191e0e3ce87828ef31e743bc47678f3a1d9a3abc79d0ead)) (q (ReplayFast.packedGroup 6 0x165c2ca850f0a6d4ee605885970b520a223f5c0730fd54ede17782cca76b44048c093b12767086c86953b18a5e33f29d7c4551fb115c691882a28adb15c42fc856ca75b02ec05881c8a7574e9410d8f9099a7008c009861706e6334a8b6d159073645b29d4d157274f0e548a5533da66e4cf29d2c52f264d411e297825f04152d560198b5501113c8e791904702ae3cd2791c15902a63c8a9cec06300be3fc40988f82a713186c338426384c60a12946c5ab012e10227f4c34307753e963e89231053939060fe87509c574a346614df79bee382c6f98df982aa38226fbcdf71bf2055c7204df782b2054c6fb4d8f817602c40e489168ffb01c403b87fd1bfa0fac75448959b1e3e949ce8e2b0c7a22540588fe9051a4caa7f4c0b107320a3474c4f5ba7363a9a44ac8191f4a22547154e6380c63a9c1cb8eb09c5b018c71183971c3138ae71693891c5604c409980bb273a02c40e4801f002604549aa4e2d9c5602ec9ce80b127120724030805f1c5a3fdc10f8fe89c5b018402f801f002604d408a8f69043e3d6a715c0bb273a02c49c481c9017a018402f801f0026398c71f8e3d1c5a132408a8e07043a21447178e2b09560a1412e92c902f1398e05d939d0162072405e93a5099e398a9d2d39d01624e2400f8013025e04541468e10a747018c02f8e3f072e38d29d0c0631cca0e5c72e539f88b648b29cec8a12713363c9cc88189f87018c9c48399073e3f0a9c4c0631c320e4470b491780be4e22450cfa5255a225631e80bd0176133c450801f0026045448b819f1129245e02f8fed1d5d228600f8013022a245c45081051f7d22569ce88950c224a7a9cec613253d4e6e1cc839f228d33e667c8088a55b18a416592aca7230e641cb8ee8a71b08349b6c5a90ccd3e96914936c9f273e9410d8f92a6db02ec05881c927224db49c6909ea723363c91480bb016207249c8939900c6017c1cc902b0266425a9ccc44310594e5e39b831299db0cfc676539580c6018486f539384363a829c7d2870539363e9c78d8f01624c841469136a72302c41468ea0a27732d489d538f8596363c8b5938d817a02ec2674d8f817a02ec2678d8ea7133fb49c48e1300be4e2e0978e30a713017c72c8fed9fda04cc09a8f5e9fdb3dfc0988feca70738e40978e1ca647007c0098114a0fb04c480c4d8f817602c49918d8f200f0b2c0e44d8f9b1e4c8c31e900726423b7a803c06100be41f49c19006a70f02ec058938583920bbc0e2507d826641f29c1c05f043e40f29b8c911020a226a6c7d3710c7a02f405d80b108aa133c8b247959b1e1e529c0c5cb0ae14dee031915aa6e34dc405d806100be0afc31482c5255a0a4c1845379927e19d29bbc5b50ce14dc631b9370927f24fc3fb5375861a4dce39f87f8a6e34dc41658814a6e3018402f937105ea0bec1648293101d4dc60318061061a1cd48d586750cee18842d7857110614dbe00980210b4e16ac1074d9585e236529b6c8fb103206b446c536b826604d47b25369a66a0dca9b2c66726c712c41b750fd80c601841cd821f21f94d862c38831266a20ba9afc0b10519428610f9074a0fb018483e8e63043e4282410c85110414d5e2558666a6ab01847c48f7b043e382a9a4c105263e4d1692e9310a687018c02f90171d4e04cc8445341906220641be8826a67b018486e5337843642c299ac06300c24cc6287856ea65f018c753821b21814cae031911aa64f004c010820ca6474594990c0bd0162115298fc105245d4c6e351874d07320e04002806ca633090411d931585264c1e17482de899b03240c48157091a31bc2669306a3e747cc1c7530f88620e3a986c0bf016a0722984c3eb06960f1a983c0e302ae052a8e1c2eb23854c16246814ea6030d6430552ff816202bc1a5804f00614bf613b8214a5f7013c1ba52f98daa1ce297bcd3525b94bce3ad87ad0b394bc63d6878a9b2f0b9c6cb52efa5de4bc44bb810514b94bc6080810713e54bbe4d18a3702062c62410c8011042041c4054851a5d620fc0828850a5d7040c0808894a5d3018410c8027018147fe33e91fea5cb141c28e52618bca179c93052dd895e13fa96dc19306014b5e25b92d70bd217942ce92d9a4aa19c296bc4b71b5a4b2a969c7bd0bb535b6299853100a235b2965c4b709214b062d8850b0b394afe17885ab012e09c293cc61324f14af673e90e7072a43a295dd0db21d6166487a52b98f3a1efa958c57d12bd4abe31392ad8cf61902955c103245d4aa60fd8524a54f10f42e952a580fa4a8e25584a0a54309dc3ac529f9b86136294ed1ab0ce54a4e08a8176a52312c4202528f9efe3dbc0aa8efca51b1f44945d23126211f4e07d87d2a51301e403d827104d616a491c52878f4e1c7a936c2ef00f249b2940c0fb02ed49fe7bc81551de935de6bb864aa4f31c743a852738fa248c43a848a783f207ec45352718c1a3492937c5070a3d49b625781c102e91f4e30687610d1a1de43e952698b0a147a933c45d08dd22669338899101a041c41248998206040444c5267900a210c0828854a4c311bc92fc29f24bb1c8c3bd454d8a9a182a92cc75b0d2e174a927c7ad0e5549363e0875aa4971d6c3d3851ca49302bc1465239802a009c10652379a5e167a911c75b0d2e175a902c261051147ae22a8404a3d30a443ba4d439a861a328f3cd6b08d9) (q (ReplayFast.packedGroup 6 0xe949918f9e99af319433343a592ae007449680631eca0e947bb84eb09e2335c7db8d9b0cce3f74009802105e2081c9974cd789d6018c9918fcd19ae00741958fae9f9b018c65a8fae9eef4c841d2c3a5073e255c03193231f99336e0b28cda8b2b18f42ca4f659eca0e941cf895703aa02f40588063275211442d5828922353d961d283a112ae3d940588063043644d490290d09ecb24b41d2839f12ae018c31e93b9225e319605e80b118c93d862799320874b255c0ea892d00c60e948bb83a300c6451c626917a874b02f4058845500c607544ab806121ee087c1d24e1b8a1e14c21d2c1d512ae018c02f9021125a13cc8488133086e451c8bd83a50c7a315e3aa88370fae330a4abc06b01ce24b40ea839507320e6c4ab8c5719a711dc4134c57803a02f4058806100be007c009901519e2408c7b09003204e18f441b8455198612b427887d12462043c4059311101e0bac333821b26de3ff24abc399072a075407380bd0162017c035882708ee114481141d58046004c1b7801f002604540ea454380be060c0c68e2883ab0f440738cd312ae24b42a18c571eca06349d78e1b07363f641fa84f31e1a3e240ea8f769c37063420d80bd00c2015470e8e0f202e388c1ef83f509e6150470d8df31c161f6c06392b3256e09fc2e58e24a75f039c669892d12ae150c62b8f6508ee0d6c2ba863d275e0eac3aa87d7198624da9d7c92d12ae315c7c984ad0c7a4ebc2cb852f00c23e6c9dac21b1f154ebe35b93aba77232c27b2c4ad0d6e3e4c02f8f651f2213c43338fa31eb9315e2a18cd312ae24b462b839b23ca4eaa658d35f06570cac65853ab817a02c49d74c57817a02c49e0454381ce334c20d895707320e5c7118c57202e14bc70684450a85405e03880771be60fac70d454380c2383c0e7854300be381c0c68055256e4bd410a80bd0a7616d42e68e2498af334c1cc8957072e388c62b892c99a7255c496806319a64c8c7e680631c320e8c6268fd29f9f0c649af4f638b6a152a669c92d01ce4c84991806309e6008c0098f8306de018c70c805f1ec606341e883f51e063dcc0eac133019607524abc92d01ce02f4058806300be008c009895706de0f441fa8cd3202e3d5c0c68fcf08a94d0e39182a29f9f018c75380c500be405c2799343211207548314cd3a646255c49680e7017a02c402f8f5f08ee11542798917104d2d562468f6e92af255c9918fba92af255c009801f07320454709495780c64c8c7db492d99a6008c00f8013125a12b4257836f022e2d52496c92d19a602f4058844f07e2255c5aac0631c3e3f3c1ca8fc692af334c49680bd01624eec22741d581ca0752496ccd301ce018c01093ab125a46744ab8549231e0e7c5aa9178925b4f149e3917100c20084496839507324ed29e3c0bb0162059c0e253c5803e004c257810e99a7334c9e28ea1279e0e6489b53c599a6017c8088cd327964f441cd913d01ce4f4466993cb279a4c847d8847709664f149e38ce8a7a3334c9e7c06322614f36669911ea797334c7505263817a008c1d9926300894f1e21b8f931f224f1c17e8666a78f15d431c89370bb6372e6e58cc2a78b19640b284fca76319f4333832509f9334e9918e1f26464eac71680b127620e546698fc7264232d47c891ff05114ec60318fcea757018c70f8fcf07323f5a8eec0631d5a45641cc9162a2e344ec8b85195a2f20e848ca51af872a0e6c8c4492d80be398476e8e3b09aa11dc496519d80c63b328b8c063240e3b9289dc3990736467a191d0cf017a02c48a68cb5064611427cac01f00263e52896d2870a49433e7c98dbe9fc309743d94f91817a02c47c84323864647741444fdd803e004c08b4fd18cfa0e647e484e526be44da7e4d13b23391fb63f68cc282cb007c0098165021d3e9e0118013095a0dba7d1c32319693e5617881169f27008c009861706e53e461f984509d1f103c02a8f911d1e01d413b87590d4e165c05e80b10046004c2d385a90a5a02741e48e711bfe3afc12283d501153e46010823b0b52165a7c7c0b1051138b605e802307661512710c29305bd039e99180e69c2b008c00983730b4e0dba704d171197e44b2632c4510b4e165a5aad3b10436433a4abc06300c243fa2a4d18f07464652073c0e700c638642a48fcd07463f4c7e180611f3e4e9410d8f8e8bdf008c009836e8a93018c0738fd1264213847e740e7817a02c40738399073615247ee8fd918523f822a4c0e70a924c841ca83991f8a17bc9d28f908bdf018410d8fa28a93039c1ca839900c215242f78fa327563f122f7c4e11f8e01849d28f928a9301847d38fc9274a086c7ca41d7817a02c422841d582aa2d52073ce2101ce22542438e1e81cf0184707805f1c0e384c02a93c51c1605fc70f84e11c3a3f0c716840f072e0e44067863d01ce0df423a847903aa150c0eb80731c11150e0308e0f016209f470a93471c21075e0bf86bb0d2208520eace1f1c2618f40308e0f18ca073c0eb80e91c1a1e843e7852f0a4218bc4ab40e983ae07542f740e780c2383c02f8e0718ca01543ff8937279246bc13e92b725ce4acc00680e701d20e1c2a48543278d46be63291aea793151c13f92b725660e1c00692e6a78f18bc2f787cea78b138c70f53c38c5615ca9e0c4551c394efe1c98ec0a77b143c29953bb803e004c25881168b2b) (ReplayFast.packedGroup 6 0x63423b8124814b04449958111014a197c0588ca28cbf017c03082be82cb0bd415f4111814a018c2ca91310cbe044405285951ec22d749d28164990b02ec05880130386071404c809b09da0ff48ff4b5d8b2a018c89a83a321f9197e052811100c6197c8ca8f611259197e0888063014a2d74626865e96bb16540318f6119d524c60e08820925b24b41cf83a1232124b68bb83a322f51ffe12e8b7a8cbf45e41cf918e8b2b0ca49af4267817602c49d681c309da13d4131c1690ccd029608880e700c60184052908920f242041318f8f04be099a131c06300c241e401a8f35018a1ffc13186ab010e090c5bd8267843641ca131c06300be3fc4070806120f203ec9ce92950436338c10f9073211e426c9d28cbf21220e7c84a40a5814a098c031912f02220e7c1d1816500c6449c9d2913484c7099c08880e700c61b6c07d80b100c2165449882631b3643a4496939b095e33bc99789b31a1e4b22131c0e70222098c498839f0746165432f80630db6017c011801319ea4084815902f0c7a4d8c9d5493184c6029408880e700c6017c814865f81c22d749af459584c6044407381351001099e08880e700c61b6c05880130cc6197c332859502a2054c791809904ce418c65881648b2b0444073813510020bbc17880b10b2924b6052811101ce04d4031939922ad16561428b7b02c90296031805f014a05fc0be8fe4814b02f405880a508a905960318c84814b0444073813501f602c40098595014a05944968d71100202c40318013004236541448207190924b603186db00c224b46b1893121fd24b60b2813500c61b6c07d80bd0162086c49689311002114405880631b2a0fd41448cea926313ac498492d80c6004c0108cf31a95029608880e7026a03ec0528cef04c62002052c11101ce032c01a86ef25aa02f405887ff125a02940444c85a72a086c85b4b7b80262dea4abc32b050924b6332865f0cc6018c36d8f571c1e3d3a3ffc0631e451656269811101ce04d406581b104c7039c0b2c1511041044603186db01ce02c46428ea702ca3b343ff8e5d022224b476584eb12ae031c7008e9d12621654195826292af134c031805f1c6a04bc4ab492d89a6018c02f8e3502fe03840978125252a1bc4067892d036131ce0ac8c72991301d40e9868498e7031c04447ff98e64eb403187fe98e7018c76684f300be38d42718ecf031a322463981c1059931ce03180bb0162070c3ffc3291d39059603181651d99075636186dc82cb018c0ea811101ce017c71a8ea7190a1b6c011801302ca04bc0908e5d09da13d46448c730cce335c2d585a906e2165c3ff4cd78162018c8298e9c9913018c76584e31d9e104427a84ed00c23a0464286db017602c402a80230026008431e87ff1c2a0dbc33383d1064a070c0a8816905d60bc4700823f00e200ec06480891d22319695086a682cb05946324c73864a0b320b2c06302ca3a9a632c06303aa3b2c08884d301ce39740678956903b10f440e4c579c2a199a266c0430999255e031805f1c6a05fc02a8c7300c624b60a98e4c874b056464441d58222018c02f8e3501ce075472e812f074a46740318ed11d4e24b441b86370af64d82496c0630b123b421d2c0630222075472e8ecd0aea039c031805f1c6a04bc21b8ea70c7a315c1d441d580c613cc766411180c6039c753806300be38d405d80b11d9a121c44a93211d9604448038e5c822304bc26a882c81cf02f405880e708aa0e940ea806302223a9c75283911d5504460ea83a502221ffe03181ab1d7a3b2c1ce8ed083571f5c76383911dc1044649691e501cf0e940ea892d01ce018c4ab81ab19ae044472e8165a3ae3a72088c7ff18ca017c3dc8e071c2e38cc72d818d08ee13cc66d81650fae3b0433581111d8e37fc0648e8f007a39c429685969c0f381c27993231c15381e1c88e5f23ae3a7a66bc1ab074a075449680631d4e3a9472c839109e63aaa0d5c957074a075449680e700c606ac0ec8c7d1c263a9c7528391067e3aac2758cd71c0e37f4498816d1fb9381e35880bd0162031c01f845107a202240aa8e4899af018c753805f1c6211dc20d80bd26960e1c29d85470b9a3aca0d5c3a500c606ac9918e18926313c43338595817a02c41fc84508357039c259819f125a07541d287ff0356165402f93231c2e381c1c984771c46044449847ff803e004c27584af021e1ffa0d5c0e70f7224b40ea83a50b2a319433384f1120a11dc0d5490580be38cc1c88e388faf0e5c9df41ab83aa0e944968c6501ce1ee44ab85950cce13c433e863b0836060c49b88e10c3618cc2c487d70d2e06ac48247ff9f8638720d5c8e10ffe02c402a8827034606ac42b93c9251a490c14587e31c8d24162c487ff01ce106c0c18055120a10f441385d303564f223dcc4b3017a017c01186470d720ecc23b87b91251319600f8013022a319a498c6550cc2319427f4111803e004c30a863d0cf2388c76386b3122204441b0835d095e24c4354890490f7017c35c8c6d1c660e441c98e391c7e13ac278863d19ad165602f887b0b2a381c71f8fdd0c7a4eda43dc3932646385a2cac0210b2a21ec7118fe11d4521ee332865f0ca6198c00980210c7a081c8ff82cc8b2b11dc33185950cc6388c73b85391f2a21ec44d81ff1261383e1958cb492af0e9403093231c1d0e96031806112ae)))) (q (q (ReplayFast.packedGroup 6 0x4bc242863d035610dc7b084890726396a133c123014a099c196c32d090d099e00881230426029413388370c7a06ac41384e108ee3b141c98ee884cf048c316848480ab116423640118246084c62680110246084c05280e704ce0154098802300260dcc2ca93350c6e12122cac061091216542a08e831ec239522cac91d020a22a2244cee11ec23992196ccd31129099e073812f00ab048c10980a50046004c02a863726d24d0202ac4850245010633891ad0c6500460738267025e20740738267025e110c4168fa7019e05fc052839707323e4c10983d109120cb43598e0507d60ff476d8ea300220cac02092c91ced0046052834307320e5c64980611d0e039c097817f019e110c2448e050d661fec070821300aa3a8c19592c9102a39dc0e7801123ee338c8e3448980760e92196c123189a084a133c0a50732048c109848904ce0cb48f293a0865b02ec058802300264eb40e29387065a0dbc19492631f2612c433383fd1bf5099e24480a5072e0e647c9812304263e9c2ca926309ea17bc3428e05190a0ff40e082668d0b3e4c31e86850a56165a342c63d24c6199c273832504ce37ea2cac399189a4e82244c0a50246039c2448212865b0cb49d644e786560b32244c03b189a3e4c1cc8e15004602f403f84e70766004c1b783e709120f440648071072e103c05d80b100c2015401093a11d0e13d42718de927220c940c681c302a20bc41758089047e1a9c9508e968913122431e863b27424e1c33344e79c2a008c009836f086e02ec05884e723c212c424481c50c7a4e82277c6a7068646ea273c02300260dbc70a840489cb370c26d44df89d613c433343479c5a02f4058863d196a4ee422a8597051213ac30b91fe836b05fc0708347252a1bc40d881b502b20c2c65a8f4c86f7134c0bf80cb003a02c4009868f068e4a5437881b1036a086c0a8830b01320a346c28c5321690d1e0888ce31c110c8e7c98dba82470d1c052812307320e5419191811f4e039c098821319a60dec2818595226d0dee7e880a486470d1c073812302620294669837b09be13941ca801d064602941a380e7024604c42738cd306f60e54867801d0d1e3e448e784ef0d0a32d48414685826203ec0b7880109ef05640a98f2689df0bbc410437b814a0e54867801d0426461c7c88fa727620dea273c347014a048c1ca90cf01ce04c400e821309de139c27b8f912762209c23b837a89ef0d1c27784f7024602941ca801d06470c8c674437b814a0e647e44347817a02c422a80a502460e641ca918100c244048b893a52765048e052834702460dec4134123868e039c3428e61042602943fd817f00c23a1407080b100aa048c36487ed252e033c0638edd1c063a843478ec3067e010c6448e9304a60a223f6c0611d0a09f47508fcf1d711a1610983e9a3ae3a821a3c0a501ce02ec058812f1cc20d1c76183911dba0fa40e484e71dc611dc9b843e992624c821a3c0e7025e39846468709042602ec058802300260d1c0e281c9270e0cb470a9364868f3e9c70a8c8d0e12084c6588ea08427039c109834707d204c475643e9868e017c80d434781ce03ec1098917014a017c1a38e3107323d8483e434781ce03ec1098917014a02ec058813107d20d1c23b8eaf09c60724450848687d3039c07d8213122e029475283911ec23aaa1a3c7ed0426039c0988c7d01f6245c0ec80a5017602c47b08eab081e0d1c6c781c31f4e13d42718eaf031a17bc1e887fd18ae05440308e7d00aa00840b482f105d637f411f80c901123194746434780c2084c07381311cfa03ec48b8f611d562db473681cf0fda008c00983e9068e0dba1f4c21301ce03ec48b81c110ae040444d43478426039c09883d10ffa038407d8917014a02ec0588055038a0544258868507fa0fa46fe8ea9019202241a1834696db084c0738131274a398a342c0610426039c0988c7d01f6245c0ec805f270e1a1433347ed80c2084c073813118fa03ec48b81d9017602c402f803b008601046fe8ea51cda2d745b689b30cce13d40e4868586420afa109c0a501ce004c010821319463aac1c88e631d4a3a64342803b008237f48238e6c8d0b335c1e88cbf0426039c02f8e3101c2328c75580a507223a9474c87ed0d924b546388e6300c239f463e81d90162015470a93a51cda073c34283431d520f9c1f58cbb1bfa03249ae808a99af084c6518eab014a0e442f78ea4997f084c0528ca31d560e4475287fd07a217ba3f6cc71042602946518eab072e4774073805f1c62038467181111d5e138c22188950fda252a638c21319463aac073805f1c62015472c80cf088631c402f8e3102fe1bc40d881531c91328e05e80b108aa017c1098e31014a209c756847709c23aba347c0bd01621a3a109c06904252d76011801307f60dba109c0a507360e64031806104264ea4876916704364e948614213814a0e540ec80bd01620184109914d1b32439c10d90bf22320a2465a826108aa13ac8ff421383b2084c32f93a52679197e7c88f93017a02c465a845108aa0a241f891fe842702941cd80bd0162084c8b083df08a1084e052839b01ce018487991210436431c02f901d01c2018c8b6803500aa01dc20a834304261b247b081232119084e02f901d00c243cc05880550d0a32241099115252e09440bf818b050a423418e91448223) (ReplayFast.packedGroup 6 0xbb408c48d980222362481c011120538c601582409c0b02fc7024e2d805a006c08a4e298c2a19e43334e1b86b208d270ac7f70ce1383e30991e89c131de43d44e07885a38124abc9570bbe17842d192f1092d255e3ef8d650f0a255a0efc1ed03be14ca702c241005e08d2701c6330fa248c43b98cae9c0317b42374dffa4ba11ba6fec0d908a937a67d28cc29aef163c2878d769bbb163c70d4dc3888613926ddc7bd0ba5366e31e8e589b3318849bb4d8b8a0e1d7a6c2c307058535de31385689ae3041c7df4d639bba384a6a5c5b5183d300e90b82a28ae312dc25c8c02890f15c43e843e787ce121a697c45d1a1648742364d2b820e04144b54d239b3e0c4a68bc01b0419344e01082408233185408c41e99a5a07a43a8454b86fa152a2d2c50b0b7a1692687c4b905f606a46c54d09820e48ba683c361242134168fd857299eb46ac66d4cf180a21022675c5a10b661eb43fa867299d30dac102853699c718343088b1e99b716d47ea4cd786d61022669c105020e25d2109c54104252246008889099a3186c9384ccb834a272a65fd25d054523ce00888f29957183c6554967835a259a0f2c1e5048132c67c38fd709aa3f6a657c46f0bda0a7a655c5071ac9328e30881071aed324e30d8d24991b187c6924c898f7232c2643c1871995048e0658122990b18847b14c7d819a4c6a639d0a1210931c602d903298df10948e64129831a04a2032c0cd00c913c621b84f08faf0e6c3eb4c6da35e4652635c5b325ad31960c4930498af03246374be181b6374a24cc45f09312f7e0648cae8fd309e43f447e5882a1f923eec27b0fb91f6e02e87da8d8304d436047d580661f52196c0510659075e20681d696df00ec639457789624a32282c5770a092db606a8d7096cf03545b747ab803a1eaa47fc0730c8e01dc68b92091a2601d4684933b1a0e334469185ff0bee23fa3dcc0bb00c61b6c32380bd0f7213443854b5d87de096c482c905013a280600c823a92af17a424b4953893e1824901494b80e601d46964905816a08ec01783c891ff151c2b9891e8ffb1ff435c488182c2041c49047fd91fe1ff4309807700e22204482875b0eca0f741b18920910323fc3098851110124c66958d051a39247603b8935234e250a482c5a912a523fe03b80750b42184c69748f591fe0d8c47a48a18c262146038807510a11ff6309807700ea1ff42d3890d10f734bc2d04851a36e092a3fec7fd0c26254c416cd2f102b01dc03a85a08ffb20b440a85ab0ffa2432416c07500e207fc1268717103b184c325481591021ff669485070f621e743af47fb85260b023afc1fd24d11ae645785b30d721d7c43647ed8f6e1c5c125475f80ee01c403a824b0e221dbc2d046b98b5222944578d290b0a1a3e3d787bd0ba91a1601580170419197e0688b668bdf181c2b745958c120b122a4c1d325f9150e1b1852289ef13dc79b904889e30e6449644ef8b6a16cc5f044e78c56143c2b443e787ce481a244d20304a2482a243cee507cf44ec2a443a5820e360a1bdc58d0b162f7a1a3d2b90ba90cb6128852f03be082a191c0c90826029a133c5170061084e30d92410ce1075e1a083d3077506d62aa930e8357079411d4123830a04cc65588c681cf012c04c40a5838a47fc0e1401180be039c00880a502461ae41cc9035072a409432f90108247017c71d40e780be004410980a50356039c0918e291ec238e48f293a2824702f405880230026075c1ca8399024602ec058805f096206d40e28ff2836b017c7b083f11fdd048e05e80b108aa0e54133839b0732017c35c832281cf06ac02f80110d72084c05280e7036a00d41ca83990736099c196834702464c84191d0370c7a4eac807412380be048c1f8832282470f44030805f0246401481b8f131fce0f9c9d2807118e6038c81884ef1ffd0d1e196834716ba0fdc0914347817a02c422a839504ce0e6402f86b902460ff4658900e865b02f405880230026075e227836f024506d6008805f18d606ac10980a5264238e41cb93a3088618f4500894a8357004410980a501ce06ac0eb81b484cf017c7c98cf083af0e6c27084f300be075c1338183207a0d1c809426780be099a0ebc39b09e6017c0eb82679fee0d1c7f541d787360e5402f81d704ce0c8e81383472019099e02f868f1e2a0d1c78841d7826a032c01a84d3074a0f440eb41b583561384279805f00221ae410980a501ce31b47148e3d0a8606d426f832304ce37d2191c41b00be02c4009868f1ae238cc1e883e51c4e0cfc71b80e302a612341dd875f0295099e02f80110d7206ac63680a5042606d426f84f309c238f42a18e2909d6134c073803b018e0564133824305e2214464342678022017c63686b9042602c44ab8e2e836b198c7c8887a8357017c00881ab1c72084c35c80a502463e4c7d393a30c7a4eac71741ab814a0044091805f00c20e641cd9037200a4e9410d8ffe8247017c48283950732408a008c2670246084c05281ab072a0e641cd8011036a461431e8323003a121c8949183277213742734267824602940d580e702620cb20dac1231ec2039c0d58131014a048c19680e7035604c4052839b072a004409180e10426018426984f109c213ac13380cb090e43ec1bd81b4890f039c0d5813119a60292133d093068e41fa0d5c0110246039c10980a504ce)) (q (ReplayFast.packedGroup 6 0x4a669098288a4ab4b349374677a4d2495433b4dab9b56167a690c1ff04910efe3ef87850fc21fc4311930b1a420efc17a828f05bd139621f84e4991b12dc30887e1191a1fc46d54e01820a1a343ba86d51c01323625b87e10fbe1fc43b78c8d0ced49062c285d4a4470eb4307864b0e2e093c03f82490eb61e9c291859906b64904911479580fe0d6c1d6924089b3188c2d9879509b1425684a82eb0c2a4a62126c1ff04994a66149862923dd4a3630787e0a4e312dc25c89faa4d3141c2cf50d18b66167a84ad09520793a3e2558e8f094140f625582eb1aaa128c81e90d0a4c74e3c93741418282176a3cfc6d70f3d49862ed925fa4160c32921d2b90bb5490621b8400938b04144e24c75803231d291dc42d1e4e08d2137c06304dd47be3249003240600ac8f75235999a0e3a8f7c02f08d607aa731c60f1cc5150e30891ef0a85473600c802b239948760b98cdf02e9486e2988051040d482e34b873a899310cc264520781b2072405f8452a40b04bc26c51e58baa1ef48f287baa3d706b481051e78b661a528f2c7af235636c28eec6112499473608a91609a4b12e46cc467f8cfe3e54692513b8f361f1284ac4ab05d64252842c43f1ae9349669282eb0cfe12ac89d8293210a3fc28e1c35d1ec9470691d836e9a4b349433f51bd83560aac16e51afa1a2128a8cec35b1ec93d360828f4ca12b1824842c4692006006484a4c8d85ea3232692c2eb052618a4801802f210931263f08b2b8f7a28062d985d492a70d6c7e149058b8e448a3e9c5c7227d19fe33f8b2b12a6338c3e98b11167a10fc48247d394020bac595895319c612ac69284b318921f4c94f5195816a133a624d19d163928064a98ce323291f4e0cf87d302e5254e3098a01235e3122482c7e10f2e12ac17584e509ae067c259817512a6241425051af8cfe2cac69282eb09660a4c16f82f5235e46ee21f8940a35f30042d987e10fe219da624ca010c261f843f88b2b18920bac69284b30b66407433b51ad88560f227c8c35d24212806595867f1a4a12cc25582eb259e0bd417082df051e28043ba80fb22c134962558f910941323617082270b3d2cae6928ce316562cd46468b20965734948d68b1f0cfe2c4459e8ce308ba2d1c59591c0a35b34946718c92a33b16cc3ef91ab271146566468b229fcf04149334d258cfe34947f38bf9187e3114309875b0d2e10fc2d985d6a2db2b4414982df05ea19d42f390529fcf3f9c30987610ef2117423780fb1f860d6c149916c9fcf184c3b0878d1832308c5f583b51fcd14d60f88534a30f143c29a516d85d645b28b8c7650eed124e8de8492a2db44ec90590030a6e0064330916182e605dc068809ca28b0064017836e9b6b185c2878db499af12c42d3809319ad44ee30385132005425608a9094a07b02dc81e512f80f201f405780b923d544a622d8f64a24f004440c5085805611ac84251158042030233fce970cfe40da87fc027200543f609682bea1f710fc2218af2a1ef142c2d8859e965712d459550d18856133a867c4b9096e2c82248c3b509214256175909505be064c0b9429b85be0b8403d829985320a6c01850a18a2607ba84dc1c902e91dd63098774a12b05cc0bb80d10391391e7238406a127101c848c0d508a9423e1a583c8a11b0ed47ff50858c2e192414c85130c15420602c9298a0ff12e4311907d8b6619c26d8c50b0b7a36c47ea46458b1e191283cd3750ce541ce18182931fdd414e0fc829c8d2b1a5466150498ade15ac823c43123f540f60cd921aa06f185c2d38fc8a06b0bd481850338aea17527ffc7df0f0a1d6c3d684b7259617a42f285a325a2089c7ff449188be12ec6d68490a0630a4c17582dea05f169c6ee502b8b6616742f18672a04b16047e642a1820e3c52126c6130d1a1d6c90b81710542409412650298492409e0b8873b0619409603f92809bd337a431850238c2640863f09396a03b0bd4710501785ea471a7c8c4ab1e6a3a3c2d38f90a02712e491a500f86960f3271cc4b71c714036035813aa00b06ac16e45738c0a17ec2b950038476480a2b9c2170ae53ffe17a82e09ffb08e41394de98bce37a27f8c6150c920a4c314860a9fdf04b41644feb8c261f827f3d1a718153f9614982e49fc3117c6054fdd8c221f827e8d1ef25c93f3e082846e9f9b186c3184fc98c92470a7e1c45d1ec930b625d8c2c9f5f04147014fa783fe398a7d2c0d101313e561498d97060618a416581ab05813e4e25c86709a9f14e4299836b1a9d3e4617584a91d0e0f0c79a849f0c0a182490582df0a6e0fac1b5823b02ea3d8401092da9f1f0a4c31582c49eef120431f4f658c22479a7abc6111eae1d827b1cb3d26162caa4b6c10512d93d8604792929eaf1de498f4f4da4be4c7a79bc1a903462682692c61b1a493cd625582eb12a53c9e1ab93009e2b4d0c3254f138eb61eb49604f1185ce0462747ce8f1402241417592929d2f0b9c149830305bd3a3e015823a9d1b041c701d2611c051c763b0871d053e1de42f684709d0f11a424f4e8388420f22692c6131a491e6625c87989b6f19241498db69d0312e494f4e7786a210a41e44e718c464b42731c50723de147a72ec50725e534e63248d389cab108422a46338352068c5064487890e18ca726c62309764b42723c23508421022665cccb148d38e625c8c269c6b) (q (ReplayFast.packedGroup 6 0x23ec05d80b100c2007c009927d021e071408081a51c16121c10d8f7aa13312e447d502d820a2442767c45b08f522a647d889b017a02ec031805f099e12e4454902d1d9e202c9bd813321320ca489948a991f6226c25c895d0c5a22a447d889b0972018405e80bb099e120c88148a9842618ac45442138a8e084a4aec8fb12ba22c444d92a389722252950c8fb24e602f405d84cf1246007c0098837022a120c0828fda92bb23ec3149273017a02ec2678923126e018c03092a12206464c4ae87f10ee64c7c41b495d8c3219c42a3862b12b94a863148482a52f0e548c2492991f612e425b8928a4fb12e44135273897224da938c131025e3992934c06100be43f630385f90589302e287806300c2302a34ac58b0d2923ee00888fa9d0f07ac98c4bb7812e2eda674c5ab19d137562558e869b4f16a487e4d9d8c8e37546d39209008931f602c929688070bbc6ce44018806198420047c9873e00e4036437f826631f41cc91f70f920034001837e9a47348c98842838506030228ac51523f549969078c30a433041c988501b809e0dba0aec15d24324c427decfbd1d5a04c480d5223848209ca813c079204d3d8603c807d080d31b66368ec31ec23b9290dc5fb0bfa03e290ac2fb15a538be09a812f1c5d47be9328044a39b49f434f516d8aca182a896c2ef038233ba88ac45d08e1443e315856ea1ff0c240c98174a1fb144c1018532a13703cc0bb41df83be090284ac4b912813fb611582489cb33fb472c938b1c2542360c98d01039140f603d9202a04f02bc05b909a9ecf01f47b34f51a21e3d4412290baa04b0bec16a501f8ac61282801c0af05093ffe26784a09feb01442984c57807e315a0f0c60703c2486a681c02b1a053d9e1a580309c7738ec7c38e1f02663d9a7f0c0e1024938ee7f08e3b026a3fd27f0c12f026239827e0c59904653e9e1d980449f2b0d5c1e34ce38c26338a7b1c42f071d0c3e17d830e9ec30e4c7664e8f895611a46aa91ad0945311e6238fc09ce317ec8244e4d8c5632343054dbb806a01b20f4c1f903d1360e250846a9ae707e43a84d21858a344607b860a9a0302cc1844c8d852a323243bc06110ed323614b80308083186c020443b8876136a2b8c571191933d622f84bb2459330e04b929085b3184c16c4c99933e12ec4ce4c47988e407a646cc0509763032623c1311d7127f69388a05097627f261bd0dd266e3a62618c04f022930ae2578e28983b03c4079860a8f3304143cc4c0b8b1e189c2b74bff852e0b025fcc19306112ede2588ce4974f49cc6614b1199ea1c62568c63d22952aee17d8cda956710f46ba487780be02ec18482be8fdb0b3487e4717888610fc5db467788ce0f222b9d12d0539152e0088876849b409412645438c3e18c2126c2930499148e2d8854a8a371e8c6dd430583f60d1a126c24d05d6400c0f684af23990936588824d060a183c17592db186e150c62242df8c460efc338424d8c1e0bac1268c371762150c6228ad103da12bc17582df24060bd41138717037205d403f9027049509360f684af05d615cc5d385230cee16cc28d86230499146e28d8aba8a4707b425782eb158630ac31185b3166a07fc291867305ea0b741138d7324d1146e9118f650a364b222b9c1ed095e302c55986230fda304425d81fb0ae51fb60f684af05d6480c1138717098a06e49518175075a01fc3f68d1097e30cf43b54ba785d60b7c183871696232c443148ba6849b12ec33887f1049a480a5d3c48b0c2a0bac8f747878c4612ec22f87870ce12c467ca8b10860b0bac16f83050e2d2c4681882f5060e1c5c3ca8ac9a5b62e9a38bc2eb21fe07b48019215004203041e184c3254519fe6088c2b1eae282a33bc45d1fc116f62258449018107b666881ec84cf145413345738b66148c33845439aae39321dfd31308f9093611387af24d107b614981ed212a19fc6238c1d0c221f843f882eb05be0bd49858c3083db0a4c84a81ed15922cf430782eb0c961c5c2de41eda12a183c175857303da2b4456185071ffe0efc55d41ed85264254307864b0e461f843f8857305d607b45a38c45096e45b20f6c60f212a4b343ef876f0fc21fc42b982eb1b62150c1268bf916222ffc64692031f4e18ac2d781ab0aea15ac0f69002849b42542b9824c8a87183c846854303fe2cd2126c60f05d6480c11387e10fe20b7c17a930b096230ac25b92d10bce09347b145bda406089c6904573a12a183c17585bd05be15cc17a87e10fe24c2c55d45bd8c1240f22b9d0950c1e192c38b82eb2406089c2b98d21168d15ce17592032006006416f82f5212a183c966868d0daa12ac2b98e8f22c212cc07d8d8317e20d8c96885e508e115ce84a82eb21fe4a8416f9203044e400c00c802105ea12ac3078f61060e44541e18d01254612cc64c842f0cee15cc2de8e7118694bc63898736a5b716cc96bc58525914b3684a8b1f05d62acc611860f0fc21f7c7d387f10ede15d41499203200636c411381ab03da3084934862b262d4b2e3a086a6a593183c926525da4ba11c294ec613206a471a937d29d0f751e46035822489830ee43c884c0a00b0a4c80287faa447183c9118e5c868f16141a3926ea57304bc23e52a185d600ac80147958c1e471a291c5070fe21fd43d187130f5e1a5c291824f0b3a1e542eb45058f3a141284acf952129) (ReplayFast.packedGroup 6 0x6a4810408b90d6029c08e808b00f2009403d904f1e7a428c0ab8d0d1f31047603e8079004a42ac7a3905702ae34347d040a780f200947a290552152055c6868f9e8117083c29e80790aea0e6c0458f3f1e3232a41688f430632471c478408b868610542cc822f045608b402b80b700de00940628033027a416c825813f014e022c35586a10d123f6c08e812d1fc504fe03e83d107aa40ec82c83750a52443c673413d827a04fc3c9453d80ae01f403c806f00f643ac7a0905121d2436c0628033027a04fc20a8343045a08bc3c9420f841e009c10c887f0172172429e858d120115062d3912e8a7b14f42a08e888a7f0a4c81e453d8a7e14f486f45418a823b4a43fc20f10fd229e03d829305c521fe0578575051a4ab4958420f841e15d4273d31909cd21f66fc8e0a8bdf3c8c7b645799d1637ec1228e6a874b17f42f74371894e128a107c371016e15d410783a512be232c956830911d60bec00a80270432083473f821d1cdd0e9610783711d2215d42a08579016e009c4ac88c9255a0c2447482fb043239fa107c3711d22005403d802705260b8c10783a50a8215e443e88a70432399a1d2c015004e01ec14982e3041e365c0578951115621fc0ff82851cd50dc61d28ec906e214ec748807d263222ec4938ed908ee16144994927924e16647758e431ca5249e03d8e951c8922ee2c28954874b22ec17a807d0aea389c71b84a1094a4a9432b85fb0c0a15bc15586411272253c493886b074a22d271bce691c4f01f42ba84a7094617ec30293190ad10dc605c80b700fa15d41b88ec9099e129c25185fb0c0a4c0c2b44df582aa06c21b8c371117602e42ba862b05764e021b8c53b1d2201f401480151c4e38f471b848d08360d0c1b883bb0eba4acc1c1839306e638ca1b8c07d1c6e01e46fa8029002a0f441eb83711c6522ee45d8e9c9cd302e405b84ce9c87039409448bb80f63f942ba92ad1cd2390c46485871175390e00a8027041a01ec17d88e9111e07f47214e69815e0a3474d4e439c860b4473442e180f60b9c17040ed8fb603b46324e9581ca04a474a4e9d8b0a2562748ce9d1d22258a764c0b9016e1342748c07b1d2201f476485991da64c6605c85ca9d3b01e4057801500f6009c2ba92ad041a3a74801c28d04d53a768018e9c86eb00a400a83749a9f169c6a753178b4e14c2982c2731a260c02980c2e905354bf67ee9396a5e72cdc0fd8a8898d301446348372958b07f40fc8ac4a5b717ac14e52cf8c2e18542cb52cd83f62a0a816c3e501aa40b267fc3f519fd4b2606687c89583185c5604a63935207fc50a4a3d94c6041451e52a3933a25c408389eca4ab49546bf4de986ae126c11a45818b0237a2950c2c1058a065c690812c95a32b448c0527d84720b8a6f4c1fd1bd149ce2d48532a48710f42ed52358866378a871d2430a49148e2bd8522a08b3a8c871821b21792a46330866302e90efe22d8623261612e41df4a7d952207f453e50439f4e0d2c0224f838c22184c4cd4f1d9f06410c78e502b8b4e14e27c1c1591e393e067c087ad0b3a40ac2ef869a9f031fd43ad85dd0ce53dee211838c9e6713e406c84fc9e433c840ab81531e653c86790815920893db67b68f029eeb3cc477b4f739e123dd40aa8f869ee33dc40aa8f809edb3e0c0aa8f729e633db40aa8f7a9e3b3cc40a98f1ca087055c82151cd806e01b28c9cea1026640428b5c2190562079a899c2ef02e9440e0f5823ea13314bc47d502d88421142803c343082a0e0a7edc03300d93d7605980bf08a138be04289929af7084c7178e109a9b01d40398f1a98bb16a42984c438cf2140a4aec50f0b1e14ca494d37519b5245e6c385cc91f7014410748e1842e081a454c605093e128c1ac91ac912b1b5c3bd43c788560f1a25ec4bd0771215e1f28d7a90631e5c3f88d4d09ad098e0b582628fdb16ac14347cf806a038c0a980cb0c5b052c8e6806c8c370a9c1589234890f10541a183808907038c0be814a862f0c8418b866688eb06346214213826a04cc7ae40418082084c316848284274c8c10988270426226c8168213126e22544948041017a02ec267848711f602ec05884750c7a0b2c47081c9035a4d5223ac0bb0162018402f8917058a07143048d54842723ec10992a31161084e95092a311f504962078c7c808302f405d84cf11f64c8c020805f1f7a49f48b54041a64602f405d84cf11f6018c030805f0fda183430d8d410f9e46ac02084b926163b8c8c9910320723f6c13e8475042603840c5813125da03a462e40418fda35043e88773264602f405d84cf0162017c44d8041125224444138e3b020a0714237815108b220c2020c01100c6018402f9193220640e47718fdb00824b3c109841d070a03840c581310e9a47dc09247eda64602f405d84cf00be1fb449b88271c7602ec05890068fdb23ec02f84b9112a3b8c81c8fdb026220da187d373061d121e3f68895090e4a8445847ed8c52121c93988fa890f121c49487ed090e23ec45484ab10ae3a3425c891090af12e442b48a9890e12cc2fd849e9063355442b47ed890e23ec25c889a890f02ec243862d00c2007c96782f50fd9121e05e80bb099e121c4ae862b0c5a018c030805f003e004c08a8483220640e477191931fb604c4109883085ab0a4416a4487a13224a425988a912ba18642fd8d5510ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24b46da86851de90dfe13d8fc0836b14ec0da8ef7051a0a2417688850b5216441658efc836b14ec2a3895480d3132c783837f1e0601a477b861b082610347878f0506a237cc10f81b51e19186e6f9861b00e63bc230dc0691dee231c1bf8f030c363c3c2aa8efd10be3c2230dc4cb1e0e25441bf8f0300d23bdc02d817b017e186c13f92b70d421f246278f0092a303346f948c7843e3c321bfc0691dee0dfc77781971dfe09f40bd8ef100e6132c78381911de6033c02d8df30732103c95b92b31e1225442a388c71e1d25461c1821b043e0cfc77a8efd1e1a316478048c7817e4dfa3f1c391192d0dfe2658f07081e01a477b817b0fc63bcc067837f08ee3c2c0cd8eff1de2370413e807318fa04cc6f9437f89963c1c3f18ef3019e103c1bf8df28fc7132c783840f00d23bdc0ca81931be63bc47858eff019a11dc3f144cb993e32747848efd1df63d7405f80b308aa3e8c14485ab09bd04ae0f58240824f087c77b40e58aba0862034cdf30c3605ec6f98069248e477c77a88c71df224b4787807504f63bec77784cb196a3c1c4a880cd1b8231f2034c0e51e1a37cc29d85570aba156c7878f03083a01a477781911de6032c6768f01017602dc64f8c9d042e24b415c812b124e3bd2034c0e51e1a155c787855d1e0610746f980691e16066c0ca812689973bf477d83290632049e2658ef280d33c0c23b8f0f0a7605ec09386cf26960e141c380690012003463e88e9850231ca072c0b31dfa3bec1578eef01ca475477948c79dea08849b38f0c8c373c2430d8f0d189a3bf230dcefd043e3bdc47481331de6186c77e438588ee0e1230dc0b323aa3bea265c0e51e1a37cc0658eff017e327c64e8efd26ce3c3c2658f030aba186a265c17b050210747788dc100e631f2072cdf3019605ec05d80b7193e32740728f0f04423bd477e81dd248e328415882a70a761584781860b07363bc46e088c723b61b3c8fb8f0126961a8c493806d08d200143e183831e0e105426540e59be6032c0728ef09943159c923414784a20a22072cca11be6051c781841d01c9051e6508df301ca10647828351017e47ea072c0e500e605ec0a34ca19be609ec1408ef91dfe3bec65082211de932861838dd098e7232477f4ac188563c2a541d247125a3bd250dc0d7015925e620683410779257e0bf895e92c703d4688495f9dde060415d8efe92b31744786495599023c3a4a8c40d081e3c146bc8f02929f0ab477e493984a20a1a499c07504f24ada118c2771df608c477c492d84363bf41578ef6924f0d3c6dc490191d23bf247dc3191df923c653088eb86523bf2474c2af1ddd235e1578efc919710ac6f448c985563bf245dc71b1e09154e8ef8ef885ab1ca416a454d8aa6153245cc2f1011a05e245ac8b51d860e648c048b587220e5476e48ab9e3a4a3a029c40900a612c408948a7914e22ac50f8105143522ae08081031505229e4c28965020e25fa44cc4b107fd223e0708c7c86eb01d41ba488b808e045a442d1df248e09ca43fc04b158121ae1a5837290b700341c0421d843a431c879821b1d61087642d821f043a39b242dd0a7044239f242ac97914be041451c484d98e6395a424c21d043e39e208ed045109204747354849a08a088410e8e7a90870e641c88ec6905335b41b6482586e600bc47d4817803200bc1b9481385f6471a402c1070ee913de27b8f728117162c0454693817202dc03e8ffe89cf0e8c1d08fc486eb09e463e42f9a45e18446b5408b811602e401491fa8453183c72e42138b564712107c5fd0c0e15a209fc575073624b2045c20f015e022c09e8213027e0a34944413f827a02bc142822100ae01f403c806f002a01ec0138207027e42c485c904d216e3ce48578219055e0aac20a83430736031429d8ff921660e0c0c282790d25084e1108629027a02bc00a807b004e15d432c86410452084c1428207027e413485782ab05a242ca109c6290aea1964320821f016e02bc03c8025002a0bc408781c305f209741098375101a210c0d18f7d1e5e055c820437584421d44390877909ce0054012810f06ea068c0808f7c842702dc05781c3002a00940878079111e213440b81011eea3df4157821285f302dc05781c3002a0094087822100f20be4447884d102e040429fd27f1ed50be600a8025021e088403c82f9101a210c0d1853d9e5a40fc0ab8f7885f308843a887210ef20be4273c80510b64c7c42a42f9802a009408782f906eb20a444c922f10490be60d181011ef108a611080b7015e009400a8229114e0bc445c888b1026043c0e18849034604047be825d1ef108a61108057015e01f403c806f002a01ec0138285040e04fc82690b71e7242bc85c82af055610541a180c500663fe47f290b311a20614072887104f208a43c9413f815e00540138285040e047209ec5752559047610f82212149022e045811d05de04f429f88d6827b083c110927911690476478808b12c6083c10f8057015e01f403c806f00f6009c09e8fe511ae0474142888504564364886910b1e92442410c839b082a0d0c06282f905ee14ec95a411d815e0a34178811c827b022c05b807b1941047603c807b04e216a474e408b841e088410f80af002a01ec013808b11ae3a5c7f288a7050a081c85282ab2161022e4b1820f0442087c0138575011608642738e9c814f) (ReplayFast.packedGroup 6 0x19943308037024e102c786888505623c1c2658df30196199433082170ac233b478083f11d2e0db42979222856337cc47884791de500361448df305620a3412a82611df23bd410d8ef71dfa475c18c8ef3001a3bfa158c28d0423327c64e832b1df906d630d8efe824f0a340938ef70a7606d478185470b8e3c3a0dac53b00d206d4217821108623c3a108cf0b11f619bc77f41b580c60304014838e824f14ec01b8f0d248e477c0938f07196a0a2417682730b52164a093c53b006e3c348ef8ef900d2171c78792e9024e3c0c6f98385036a3c2a01bc0370a760ae2093cdf301ca173a01bcdf3006e01840934037811637cc0078069193e327401b821f04423bdc77a8efd24ee077415882ab08160a9c10889271e020b947818ced0ac2475c77942e59dfe3c3c21788c683cf079c10c4037811601a40608037057337cc10f82211dee491c77a403780d2022c0948f071be610b478284311e061b349a586a508663c2c1d1895111d23bdc2b2803711ae01b47778efd23ae153201bcdf3001e327c64e8003007200dc7808ef503ba249c15c82e48c370c7477945539df6051c77a43cf8512090c1bf43af95823c121bac40f07222dca072c37508623c3c4ac83cf01c90dd62a9806925d103e6034842f1df6154c974400d9dfa3bec2b0895f01960abc0068eef1e0e03e46e0837481f3036c034840b075e49dc07c8f0e8ac304cc480455381ae3bcc06d8f0708f33bf4006c2af05560ac41538eef001a3bfa1c0c3811df511d62ab92e88773036421386fa8703109c64f8c9d01b60d3e22882bb1dfa036c65a832b05b716ac14442bb88a212b422a4237801e186a108c0cb1de63bec4a88f0700d208dc77e420f825a3bba0a7c39b1b6504a606d929a824b37cc0928efb00c63c0c20a8f0500c23bdc77e80b10816327c64e821b1dea0a243ff82611912473c1f08452824b03e4034870c81f3003c0138015005201f40458f051e1a1054781855523e5003e0078ef081db08442a4400f9df6003c787814f1dde0614039834f1e0603b406f801f004a01a416d80f90182035c06d8df31de63c1c099812481f3003c787814f1dde0614039834f1e060164076840b085a10cc213819d1e0a3c2c783934b068611dc3e1838081d31b34782400f869e3c0c20e820f1dee151c0a78eef030a01cc02c80ed01be007c012806919360a5c07c845902521aec0ce8c7d25ce1a449a5847708f208547858efb001e073c07483b707061bfc783806b072e0892094c34f1e06053c77780df003e009403480c312a20304783842508423c2c0948f04841f0aec464820f1e1a053c90d8f09052e3134161420f869e3c0c00f802500d2083c205840f057a0302107c14f069e15d410782db0ac23bbc0c280731e06016407680df005a005c00f802500d2327c64e83b923ee11d478584330aa61342107d21b041e15a430280f88b9f108c783454d82663bca1a7cc8b08463c1c78484311e1e3bf42e88c4d1e1908de19492df1e11053e0a7894f1dfd053e77880f501be00ac17a814f069e1b7c2a68433085a08dc785454d829e235c77b80f701ea327c64e85cf0a9a3c34474c21f1be5173e2e7814e846f3c1463282d1046d0d3e0a782db1de2061c46b8ef700b601cc07b80f501da327c64e83b9069e103c2068f031e0a157c6bc434f805a03d407b814f1de2061c03980ed11ae3bdc02d82db0772009400f8069069e3c2c783870d876e3bea1a7cc9f193a106c781855f261d0b6e00f802500d2030c4a880c1084e3c1a0a7c01f004a01a4787814f018625440608f07084a231a11bc2db1df1053e7878ef1030e0bd446b8ef700b601cc07a80ed01be00b401582db1df2074c168834f046e1664782870d07721b7c0a7848b0dfa231e3378f0a8e1b00b4209841d1e0e318c781434f80e603b406f870d258a1b7c99f814f083a10642458f0324123c1216dc241260e08ea15ecf0701b63bea15dc02b043103b616d80ed11d23c3a076c0df01da109c2188433085a3c1c7818f0b1e0a1f0c15d8eef08ee11d48fc848685770b6c64f8c9d01ee0af415d8eff1d0e0d3a3e1c3991be50b960948eee81db0b6c01580ed04823be413c8c7281db009400f82db005a005c0158c9f193a0a640768219059f15848b640ed805a0b3c16d80df00d203dc2348eef046a3bc478285cf0a76159c78180ed09a23c2a0d5d30703560b9216dc02d002e007c0128ef704fa09dc77f8efb1df237cc3e1829905b6122410d8ef490bf313c78147c39dee09dc7188ef8846309fc7878069084e08c2156c18f055a3bfa2a9c4691c990f3e017838a875f104c20e84191e0e3c0c782807d075d0d3e13c8ef8801b062c02c89510266231c1a7869d0d421d1c94192ed000e003442f8f0f079e3c0c20787c3126614ec2a9434f92a2327c64e87c91e020d3c036839907463c0c786855d0715231e0c5805912a200040028003006e4bb477a86cf252a491c9a5853b0f863c0c2b38f0f10bf104c14092b690b73bfc0c38ef08c3701a409644cb91e23bca1c2c385031e060c77f8ef311f629821c2c39912a2107402e827b00ea0ee40ce91f72696132c1c285471dee2a0c777847710b611d21c2c07504f61074265805d12a21aec348819d26960e641c28eef15061f7477b44cb80ba25440ce934b073201a464f853b070a3bbc096829701ee)) (q (ReplayFast.packedGroup 6 0x138c580806b14c23a821d5c62305f631449b98674869f03f40cc834f095e04b401680f501de12fc07b83aa897f191c32986fd02e649d402243ab99a22d1c58e8b290c2a0eac2f186190c4a182c5a1850f16022d042c1836110aa341a1d5cb1d1652116c308811b01fa12cc23e87e10efd0d3e51d80fd163a2ca422d8611023612cc4d38103245e1dc43be834f08f9080607d817281fb03f433c885e81fb080407e8fcd168d080607e820085cb0bc404b8174857b184415e40fd96022ca458e89a701fa0b942c6806b06231ef43b98f91161e1efc3a983ab07520d6c1b0837d168240bc5a142e59602163407e85da8403162c5a340fd81fa2c720fac5ab1a7103f64d38885161e2ca4308845b01fa0af451d40fd88b6188c21b84ad09fe067c45688af03822bc445d8b470c2a2c0421c84450e162a2c46385a716820d842c1824d15be0bec18882e50e6e1cd42dd87a30ee646ac292851d08e219d410081f50a1203f425f8792918f10dc25684ff03822bc430a819f0c223f2456f82fb14111c2e2d591c50c8e1c2c25d8b3291774ce48d44885887a2c0242fccd1168d216e30b936c90ab382428e48498c46116c23d87831c290846108918e8fff163c95647e586da0dcc02591e08fbb16cc2da8c4a8fb702148db824e8f9f183c3088bc08a3716cc28d92e48ba749bc2e947c9809e0dca3e1c1e705891d3e83b9001026639f2387c52b0b251c363088d428dff07f428f46f78bb61a5c38f451f8c261d6c32587a70e46147a366c1ff0f4648c428fd2db0a3d1aee3098e008d5b16cc96c469185f64c2a332c17f0361186e09a87ce8bcb04040828a428ae70a442b945cf809e38b41b94567819200cc67c86cc8acb33348fd456195fa154e579836315e9153642a854d0206041c4d2454d93ea040458d409f81a2027a2a3c4171b89148605f91c8899705d4023817289270134024817688f333341c5432d83fa0cb41514475a0e2395c10d9074883310fc2e9435986b20f321f1c6110d1a350c94f878125710f3e30991c6876f0edc88290d704363bb21dbc8491d12088485643af852636121c2c3630a390e060d181011a450dfe0d18a08869f17946a1433785e205ca196d2870a410cae92f85d485cb0c44161d20b0ba90af60818d4285770aec52c810116290aee081810514650ae603e842b1bbd01960328f52856340647dd81311d550ab62fd8609058508de33e82ef1abd08c67718ee70cde3ae2108c8b5073e3b32107c3b51b5a125201bc061006d06d606d91d8828f041c9a28472828b16a429b412788b60d8c23641258b5607b207cc611092503b62d58cc281d3044c72c40e587d6403a034c2ef066d001620880c907aa12340a586e10dbe166c35683bb000a0222032d111048a42f2006c0cf1965002e1f2809e8007000c6f980691dee09f413b821b1df63bfc77c8ef51dfa0c6449c40038006002c781800d016a019477b80e5082610347878f0506a223a46308f0c80cb003415e800b1e0637cc20884131e163c3c2b380f88017103c20e841b1e0e3c3c0928f0a8007000c77b88c90015000e11b8eef001a030c6f9805711d2086c77d8f0d1dea036c06b8f071de604cc0bf80650eb21a74074800318f9019611b8eef001a035c779817f1be604cc03240e9801a030c05a8df30f9201b4780839910bd002e0058ef700d301a4072c2bd001901a61588efa806f0774493400b846e3bbc77f818b001a030c05a8df300ae00dc10d821f1dea3c3477d80db1e0e01943ac92b718fa1a7497a800300161f2403682151e020e6429d8b751e05019600680db1e0e08dc77780c31be601d40038ef925da0cb48fb8f010d461f2201bc2371dde00346f981331de6035c77d400f89c24762006cdf31df600dc786800d001e3c1c0328ef70aba0392032c00f1e0e3bec006806300d203a4032840d198a3c12032c14500ca3be413b80751be6003c78389511df6049c02b80ec828b3bf477d934710b503a60328ef903a609dc6f98efd001e3c1c4a88efb001a015c205842f085210c47858f051e1e03a4156818d1ddd03a603a86bb0e1e0f3a032cdf30436154a007cefb00d200dc786800d0846019477b800f00c60c0477c81d307023c3c09382870486152437b92c506fe22ea032c55d25d1003e006842307023c3c034806306023be415d8be107a2049c10883e307e63c1478084190b320d041de80e90eb9003664f8c9d001a0d3c0068f03024e01a4783800f1e0a051477c807b060249dc77b814700be3bbc6f981b500ca09f411841b582fe062c0da41459e06049c6f98f07001e3c14366874f0d2205142a48ef6828b0a341138f03024e37cc783800f1e0a1b343a4833d001a00dc786806908ea49dc6cb8f0f04f616643f28ef100ca0514468400f9e0e003c146414780d24d7c180400f801a01a403e92771dee3c0c00785cb1e1d03a697a8548801f103c6f9895100ae086c77a8efd06520c647798eff0302051c77c893325ea1f72006cf03001a0a34144840b024e37cc15c8ef711d63bcc065800f1e0e083c7878433085a03a47858f05256601dc638823191f63bfa107cdf304fe086c77a8efd04a20c6477c885b070a01941d7400f9be623ac77980cb081602f405c8057001e01a41db842104623c2c782818300ee4adc95987db041d03a66f98381085a03a478342b98512) (ReplayFast.packedGroup 6 0x70490e40bb8b52018408e85910c5616ac01180bb0162007c009809b04d641cc689420d80460bb43dc8013004233cc9c640bd804619f43dc80610026008410e826105da083433385a9017a2b02106c261041612bc400820d063909860588061002600841448207186d0876030805f0bea17c416240bda4d202f4031806104c2172c10e93c30b21082e29e820b0a960a142e4882f106e160440545c9841614f4011854b0026007c0a8810f00be4bac2e48f8b1eb2383419481331ef117260098023003e054408787b90162018432f85c9013616ac8ff8c67043633222e4c0130046007c0a8810f000601840108e9704821724135465f80460bb40a880b100c2004c33084ad013609d400185c986521722142c013003e0544087802305da1ee405880610c2e16a48ff8821095a026c13a800306520a122e4cf75043621f22a5c02303e23a5c2a588d311823a34443454ba4f23344458453d8046018402f853d03e20afc181854b106e203c2c58ba71015152e29e820b02a20836010801319e6008c3dc805f003e043c1068e591f7a16a427691fe8a7b054418ec7f300c208742ba802300be007c00982bf063a0c0c0878e59106e203c40588211c550a1643e8f31043614f2105c15110420544058828900c2007c0098021040e043c0e4cf9b276a38420b2c8f3002223dc01180b100c6017c00f8013022a224402088771f7a04140e086691221008e0b281c9265a01049af8ea10046449c0b287b9003e008410581310a963ec46868cfd08720b32105c05f2021008e89380b100be0a148c99083041602c4142802100461ecc750854b80c242ec10d90e08417152c05882850022004c010820b11fa07ec85d4023817602c40e1854b050a004c0108b7b00460bac32f823f1ea1008e5bd81650a9602c414291270f7202f402f8023002600841668c0b1856169c04e83c9047617244818cd50af107260108013039201840588285040e04720e4c06101620a34893816500be226c16681c9109a4c8c6bd41c98f7202ec05881c90872070a44dc06101620a34993811c904f05cc5b6816e8ebf1e8c91892db0ebd1c9e17880970b5609d221cc2f10b5230aa051c0a300d90596393843911b220dc41391a90fb21cfc186806100be0592393c43911b2018c02f801f00261c9c08a8fbd1cb2363c271889b116224dc08289119ebe3edc23b8fbe91373ebc02f8013003e045472c819f00c2226a393c8d900c2017c00f80131246045472c819f0e4e244244dc89b0e4f0afc8d482f50e4d248e21c892290ef017c72c91268873018402f843924d23fc443b4ac1841a30da3f9c061186d13c62788ee1252e4642278c4f10fe63b42545c443087e2d3a541d0b10c7a42ea51ec51303ba14ca29fcac525e514f629e853e8ac3158458c835d161514f629e815902a63c5a496d0cf125a2cb21bdc58506f528ee1b9836f0b4e4ef2504c07100ee3c924d3c0732101265624d842b1f2925e62d98f8092bf0ba416e49598c8e182c4aac46912a90cde257833692ab119c01849518ba244fa4a7c503032a13e213bcd0d079614da119c0490419074e0e9827704650a8630982a0927310b41e44933816602fc22a492d89762c8a493c2872239240606d84548e0b1c1411248fb83fa16142b946ff8b0a1bfa478c60f1fa10516287814491d701e413548e9a5161cda27ec4fd0322232246bc05118bd234615d89ef020e267a42fd35310be2652464cf33038613f2463c0d1038522ee45d8a3d0206040458f48bb93f225f408389a8916b0bec3ef92d125c2179c81248af9f1249c47fb48ad8c22184c57247c38c0e1f0a442c29103fa498a0a3c361028d217e42f8a41020a25a242fc107020226ba42bc24104d509f613e827921b504ae2fe85f50c0618240954855888610f45f940c782fa031a30dc17d0c35210e3118f928fe70e5c42144bf8c0a12fa3f1c4151fd11e061e98978869f17cc1a7477f881e1f8a3a9c19125bd1cd60628fda8e17108442b448382a6120a344c0711a99174e06a8cfe85370bac14d45c1852e34822cac2ed244514263138d04897f119c738447b8ca605d2230cbc909722f52222c71b2652101218fc60d0c262cd2026c04d244d031e0638df4862b0c5418f8666887317ec2ca4211916a08448bc43e39eb6455a1a7c5f90c0e17fc23c4311886e0eb444c422389724de210ac1ed01ff16ac7e440e99652188c0748b3b097203fa0f7c5b524b1073e10c92470a2614ca090c5b50ba5047e0ca85c081ff2c744d3845b01d20f8c59d40fd842e07ba074cb0108f603a457883111476269c0d1806b06261ce438182250446073c39d86970f021b4c07e84b3115a22bc0a085d50872111413f8b29027204ec090811f01fe4adc34492f508c248b410a40e999a22d1c4d3831101fa0b2c91484e3069e03a223dc58d16010c466688b47160216344d38b1d165201ac23d83110bb511ee23d877f1fba2c7223dccd1168e14245a18b01087a2c3c5948623163a116c33c861501fa12cc23d847d06f20e4425f86710cea16bc17a8d771682186457882fb15be1bf67e485ab049918661658236897f33445a389a716522c7422d850916862c042c684bf0fe21fe43d187730e7e11c407d812f1b2a2a2c18992a915e21ffc5a0450981fa12cc6cc87f30f022c74594939f160112fe0e089a701fa))) (q (q (ReplayFast.packedGroup 6 0xd744ed42c392aa0b0a18dc105063503f628b80fc913719f444d49a7a3de0bf2306c6230c1922c633e88b0832719540c9406180f601820c2c185134d088e311822290bf054442f48d182a22342664c93704ca115a662d21917cd330e2da92a6997f01f4250487585de2f2a438c87105f621d246cc53d11b132ce46889729953085c16447c38c0a17fc3e1409d838212bc177809c84ef307413b40fd852a03f2650c6170a6617fc3334bff97fe4d6415f42018402499a191c43d21f62bea13fc27f064508e68ef8238993f129c24f4c9d896634ca10fc21f21c1326e03d8079015e400a0e9d2c703a5323650583b513d5091e97882469247124c8b040498092248a645c5830f4d176689d85d89913148c8f04c738b6248da282c5050d1931c600c809898cf3c847b8800298cb4dac9c148f186c623c2630c12f1c65317e915849e944306b40d18a2098b33aec8b9839f22e930062d98c00915f16cc50c419d915e067471142c393aa0b0c4ed4c2d929e070c2814c0b9caa101a5f0c3a1074645ba5eac5b31a952f2e3239356978302d42e646218cf2190a090c62102412eae8d7849e96f701ac4f242d38ca2191c327804520860b4a5b9c59716e524060ed890096e70dec3594b6d89de2d1e2e383b6810b02141274b43843644025a0c48d1db522be457813502663da259dc02d06e5064e0cd8192963b2c7459d839d073e3b9259dcedd0742467a0ced2711c7d018e031819c96532ca473e4b338a1e36d43278530965b08342cb4b29a1d20e648764b1da31246041d18ec2961f43849c990ba96030db41f148258a5e2092169c40905a515662ac856495fb108c4804599806a00cc00144f19d263b9c2cc8ed6827f04fc2784ac195822bf41d1839d1d492bf6758839f22a12b7e57e8eb3073e454a1f1c3e315be4e9c7554afda2d2457c2cc911292a3254489e4af18b1e4aba087d37d021d2b7e9cd83911d492b168fe8dfc9583459c75583a122951e7e3cf813a8f4f18443ad87a706c214742f48f64953739946cd8e60918f253c46344718bd211c253fc1ed16c1291e0d28a9a946b14bc2bb4a099b2a278e53087268bcb34ac2f289c292cf15dc29e80ec8beb07f40fd8a7e86330c642fa8a2a92c73cdc4b1463392ce18cc6658baa9137129c44d405fa54a017a1e0c8f7078102ee25580ba93a700b4747447b8ca211ea47bc51111ed25b60398a0882cf059c08941f38ca6193c0f982728acf0f542b3400d83060032002c18900090086312802092cf291c4bb81ad14e5258e4b38a3492b3006c04a804f1c8d25561b0835f13c525464a89136926f0704257913286030c0416e492384be368a265ce390995226e0dd889a8faf45c41ee413f827e1f5c75e839d1d95244608980029207099c2b544fb8f7213ea47ec2f110b523de1b49316840f340c91e820708d6078a479c50f26620d24824469b8d36210a22bc4af0cfa115a46cc5f10939234e2d491fe81e703cc61848c181ae0a22458ccbb09fd226e26284fe91232b7417d8aea83c3181c0f08532910f0ed4789487d820e1c3243bc2ad03cd132e6168c38813b132c04e913290d702cc8ca48698a8a0bf2431cd670fe1213618380c0908b0d24823483fa03204cc75545158ada15ac217851484db09b411982709077108c2b248378ea220c66cf8c509043085c887460d89721834410482f85ea089c4af48218fc220c240cc0ed0aee0144435480f88ba4974988480b895a140a230c461096e12ec5e5480785e2200604b84b102e91fce307924a8fd3068c81047b9816a02fc0e146af809636a2347c1f903f62bf232fc22b0b621a3c87b4389950642f211cc38904d9064e05b80bf032608e42e483f9152117d618c896c857b116c15e4011802225622f8c01112a90136008804c8573004415c45c980224bda133c01104cd04a600881288b7b00449804591802239322c0c0111a790a0e00882828a97004491a429b80220a6a29ec0111ecd148e00885bc88eb0044646429980220a621e0c0111a9d0e160088de286030044180434d802237c218ec0111a69030600880c080630044018431b997e4c7a18cc1070206265a162c1a306250b0e1b189d2850b06a4272426188ce3a0a11cc011017e3d7497b421d97822f344ed8f5715f908362d58e34841707fc28f41d185da0cea0b2d18b22fe1234835410f8866133a05dc2eb02ed02c61c28e09024d01a6161831280c7166c1e04061847212c404b8061069a0d5c672406180220bac84d803080bf004479a8d5504722552020c03d048a074404386af0fd1008e06d92768027258c09640118026008c165801102ca2062010c50b0a45007e33e82ef2585004e02080230cfa134c058806100be004c010820b0176018c1448207003e201c405880103f207040348ff91cd611d417a830302464b8c407401f841602ec031801f104203ec01182ef017b07040b9401f8042004c10380b10512007c05e811500c2008c0e0821d08e902f60108013040e007c41d810f107e07e47c540bb804612bc74b8869107e2114410858b1c55018e01180bd0cfa1ee4031806100be083405d91ff0bea17c42f9861726460b2417a831b063211d408e8591043a46c441b421d80be35ea05dc0230416007c00985a90176099410e81152259087643488630b0220fa05dc0230cfa0834176801f0176) (ReplayFast.packedGroup 6 0x21a41d6920907be08d439886f9085a0e5c2b484ef0e2900f6033803d04a20bf201ec64900ce079432986470c0617fc2fb860107a216a4121893f06d203ac36386cb00b6028413a86b50a8a00f41ef8e070f561be438a818904fd028612982fc80cf17fc67486530c8e03b42d4806704e6028434180e50a89019e076806710660bf2033c52f0ca619441e885a904e233942049233075a1c5435a87310db203ac055805d083a00fc13d87eb00ce1af2076c2f11002025c25882f101da00b400d929281db03b404b82f10b52185c094844923a249ec7d34129812e16a494880ed19ae12c42028129085210b42bb861705e202e40de81cb0a5e14a46c392bf047a38c4354843900c213d4166859107ce13bc89141cb8172278a0dec0970b524a440768cd70962101409483c305e2332c0bb4129837e06e417885a90c2e072c5e584e91baa017c6fd930481db02e498680ed03be23dc09440ed81da036418b4129896215040de80b9261a04a411a41df817237f451a89e2837b02e46fd89e2825302e498685c31ba902e605c812903be14bc5db85770842201c0de81b70181077e25880970e4e201c17885a90c2e32ec30085f70bfe180c0f9893f005630c40bb41298172025c25882f10b52369c47b8d6d0252005c2ca8ca105360c8440340b980fa02bc05c926d062d04a617888010962185c2d481b703be4afc65d832f06520a0c09485f70bfe1acc38a91ef0c8210a42b488e083bf025c47b8205096216a412881de862f115407641df8c2e08f40ef83170535179e5a28aa31a5629e46108611159e285c5be87e1100a312c3ee87f1051e179c2f5882f0ce52e9e17a9314959f2b3c5518a7918422d140fc82a095472d1450b8b7d206a2a8c1e78bae942f285c5a24b8585f60f3a5a9c09718a21cdc918928126211c76308871c88e31de42384af78c261a32551cb451d2e2df450bc2911842285c7a68c34949b07e493c424983f209222f5c613246e17ac3ba49d785f640a249fc6170a6e193c3054843897224fc42143d786820f5c2a392cb011123e63078d3291c3162c3ee480f8916131a322c6270c891e66147895e8d2b189c6c4430f835a1e6214fd2310ee60a7a183c30f0d21095e12b8af6853f0a7c2f68fce84af2f4412b8bcf0b62184c2be924c84af095c5e686ff15ed095e12b85750b1e2f4c6e58d9d0b5e40cc12bcaf70c56143c30b8d9d11f21a5455185a924e6369c29881f1040a0d6c47988e1176a23dc69a8d6d177a00445e4880f16a619242c88c1d262a0b8c15583072476095c0308c89149a11842638d70901f203c08289d691c30f445d38bd30ffe2e14470883716a5238631586170c9223825d3c62b0c2e162c5d386b316a623861498cbc8d2b090c57b86131b3a16bc0fc869517a61ffc5c2883716a60a4c4708bb50fb629341758dafa38e36bc8dc48e18c56143c47b931706d641244708a3a9b3b382c6ce8b8517a22bdc2d98e090baa2f4c3de87ff0f46362c5e64e0b9b3a2e142ba858b17a60b2c9574d9d97a22bdc7048bd31c1615d42c28bcd0a1e36745a98837195207c49398aa29b3b2f442d98e0917a6382c2c28bcd1aee0de46ce86270aea143c2b5861506160a4c2b28d87224606ae15581aa9c17189c30a85b315ee0c2c2ea87bd0f8e1e8c39f8d8b18a22f345a98d770b1e192414985651b0e450a704c58b23cd32a60fc868b9fda1a2c6b94975873225d22fdc6090bf632a2700d21515c137ee102820300612a7631482cc92eb1664036497192ea25c4431896e859f45ac15382ce8beb17d457681f9153937e62c792729beb07b492b440580f201f42024cb99d523abc2468e4898db2c7465c8c6c9be7116c8e142df8972116c42182df0fe21fdc3b9879b240a48ba6f8c58d248537a638d8f7b247e0ffa6f1c67d1b5b185c6d64ddf8c263c525f8cdc517e2075a6e8c5551bb1371620683d30fcd36163a081d698b300e403692c9019641ea491cc5312452f8662c8be11d6e0e7475a483b8aca20ec6c24dc19f563a4c09890089b733c9c74144fb98fe0e347bd84fa9677005c59d4db3a61a37f26d6c5a72369368e7c28e5f02623fca310c6290c41367e62791589b3712ac5d54a6394c6264a67fc5fb19fd365e32b91e2883743a420d90f09b1f16d42a64d898b1e19026c2c42f09fd35ee17881749adb369c01882050781144e2d48513040614da6b3c4b7243e499a6afc647095208326aac6290cf21902661cc7f1af20e2c1a9849c92834c4c6cc48999af23dec91f889888bb15ec661443b833e10ea188c45d1f8625048df835b0621353e122910a9a9b15f42da924c9a9712e469c4d438c22184c57a4d3d869e48fc2984d3989ae36246cc46a989621aa269ac36906d611d2699c6110c262c6229ec53d080929ee53d8107184534ae610810714f134860fe81fb1501346e0fe92cc9a2f3d942f487f29a2712e43118e811a364b42543c1fd03f62a1a605cc0b089934462a890fc90ef18a430a8877057d25fe0fd81fd12fd341e9228fd49a0b1954331833a99ff181430492a099fb0d845824cf98c4612ec4a2486390c6210a222c71b088a101a679c5b301d133c600a802906e63d8266ace6301d10ab618482ac91d701ec47540938962024c6784ccb9c5a30c47234129a6fa04a466e80ec93e700bc68b49db820e301a4aac9e713e6)) (q (ReplayFast.packedGroup 6 0x58c7ce816b1ab63574098900121de1d4c65d90dc815302a4002844d21d902a60209077000a0294876404d800a43b40209077001a01340e280a589e643ba026c0a91cf9001673e80a5009a010483b800d000a071427690ee800b0014054c04120ee06440549000814b0034026804120ee03c405281c281e301040789076814b05540268005008241dc0dd8e7d014a4a147d28f9d002e04c40969000814b35746ad800d008241dc002804d02aa06ec33e8c53014a099461b4155808241dc006804d038a03c60c89001000a39f4054c131015101360268005086e010483b816302d63e7473e8b2902624004078815521e205ac0aa8191025a3754230415583224d6407b8bab098d03c6002804120ee43bc0b4816b001a356c6ae84f50cce03c4873804b13660ff46d48c3681e3010483b90511cfa43bc27190f109ea134c07890eb091a2fc2078cd5d008241dc002816b1ab605a43338e7d019a058c7ce905101c6054402690e9081e01741f78b5d1246436c61b8c87194a439205bc42d015b16dc87a404d800a010483b804d015319ac7ce404d9cfa0134873804120ee04c4800819120a20e7c38d8c8f04ae43ac21790f1091a12e45f8404d800a010483b8d5b1aba0d243358f9d026240040548cff208e48fc87a91f50ba243ca002c00521ba010483b8ca5057d001602690e7008241dc6ad8d5d21de00142428191025a00b400b86350b82149c1b940059cfa0014874804120ee4d347ce8f4120a2055c0c8812d004a003487980b721d602b42e890f4816f15f42b34005808241dc9a68f9d1e8241440ab8191025a037c02690e718f21c6c878800521d502b621680ac809b3d041ec835b086e010483b90dd009a329405b8a60809b010483b804d1cfa015c1ec80c900e2356c6ae8ca521ca03c41218ce10d624b5439987e709a62984197832702aa0d140bd8191267e400413e813104aa3e740b3866682ab010483b832f0486338435390e5009a356c6ae81b70506055413e828104aa43d4201854b085a3e7487890eb099a41420aad0e5019201c43ac818720a103c60068288816f439403d807d05c2414486d840105a222fa057d34f2001021e368813a809b104c20890f50a9643c2020ce7d0082067c877874f009a065c1608629090901360cf827e8083067c13890f1026a3e743a780ef019618242fe80f11e8200cc15b8293052a439461890e7029a0104874841b20a243c40c180cb02aa43948788057010e090486d827d015d01060778d5b1aba04b405b905102aa0f5c8758351009a429c120804121b505360778c3121ce00cc95e839f0e3643b463190eb0fde41440a883d6810f0a6c019800d192e1d2496a8087048603d614490dc81e3067c09a8f9d058e1d3a057c4bb05a201cc0a686df09790036274800d21e210c483b832121da1354208841d018602bc223876b25aa03c404480331cf903c62188318815f0c8487683d9076e439a054c0f5269d003620e832121da02bc05490e71cfa0bdc62c869f25aa003462b84e8801b0e147a080af20ee41440a98f9d001a03c418b888a870b02bc18cc31920ed0c5e0a880a921ce0c848768e7d05ee2f7c27440a9815e41dc63c90e9097e02a217bc0af001a181c2fe80b31ab63574009874e815f02d4057838521b9016620690ea801b43bc25f805921d2003405a80a90b8a41da054cf411cfa10740cf80a904e21b7437887350d3a0bdc063905085ef01c419090ed081e01740618d5909a64804245905102aa05f40d7814d0eb20bdc8e34271a0ee0c5c73e405989d235746ad80b5001a01648798c7921ce0c8487683d921ba035c73e82710ba243d42e690e7064243b41ec800d083a030c6ad8d5d0abe232c875840d088e134c4354271a0ee1db43b586a125aa150413840598ab231fa006c32121da43c400684d50a890036878805921d212fc7a0800d0a8b41dc218c0d721b90b369a69000801b39f4006832121da104420e80c301521db422383d107aa0f6487590e7069624e2054c19f083a02cc054429b9862439a006d0f521ba035c02e85bb001902a6350829a801b41dc038832121da1074059800d0d3a0b3202cc4e921e2016473e80a9083a030c86e80d720ee10c47ce813502b231ec39a4431864243b4208841d018602d42a086a50e6610c22a0c41d01661cd4466874e80b30164274cf41097f034c86e4059864243b48788411083a030c05a807109d2400402c818d0eb212fa274c0b5015e13a483b8a1b21b913a6038832121da43c420884e9001a14a602b8e7c89d3107419090ed018602d425fc7690863111c1ec84be883b107405a8431097f313c8734431864243b41cf8e7c883b0c84594440584e64cfa1dbc32121da02d41e883d5211e43aa194c52f18d10c8606d90dc8633055482843178e9e04d49ad8f9c859b39f483b829b8e6a09fe3a78135119a3e72139c17d20a109c65b78f9c847b48f4681846a81d7163c07541df8c2e1aa20e5c63d226106f62b5856f0862172a094c209050e42f2075c5a70c5218543238ddd0a1e0dac69a860b002228f425f40e58c4e18fa055c31913aa292c0808af481430edc48b811c80cf03b4033897b0b524ef42a68da7043216c45a3406781da044c2d493bd1b4e08645b6858d1f2e388c10d8fa880b7142c639403d8bfe16a401e88f70a62191c2ff85f70d66) (q (ReplayFast.packedGroup 6 0x3840bf92ec815b43c401d8f41008e43a400280331f3a39f401a80cb00da1a740cc827300f200fc875841506861d1c1c1805d00ee00343ac80c1086602b201dc0331f3a056401d40a9801a037c21280a908a9037e01f90eb008e43a420a834321ce02a406f80f10706017403b90ed019e101429d85b7190243d2078c03f21d6011c8748343082a1d24959876d01be134c27090ed019e0f4c22340df867a00fc875800d00fa43b4212844f07a2203c1dd407d867a01f2054d0e7007e43ac00284d309c243b404dc0491cf901f640781d680af128c2634047801a059c2178c28807f1c6c0238f4100ae41dc0198f9d02b200ec01f90e70086001405483d11cfa4af4078404781be015c83b809b07ca43b41e880331f3a00fc87380051ab2414403980e302fa054c084814b008e052403e800d0182066c872827d21ba094c638823a829700cc7ce805720ee41440a9817d01c601cc023814901360f9487683ed07a200fc873807d000a00346ac857702e60bac08480c10336439492b827c82130e44207833f00ba033c0218759256e1e4c35f8743256604241b2837503ee1412023c09b07ca43b402b9077019e00cc7ce8005008d052604d83e521da015c83b80cf00663e74002842b008f43c4023818309aa0292064c15320a1026e02b9077007e439c00280a921da033c04d840b085210b487490f51cfa16d4676409b815243b402b907700663e74064809b21d2474c245905101eb186c73e409b9cfa02a4876840f007e439c19f805d0192026c259805720ee033c0198f9d00860eb40028d59259233b434e8747091e1dfc312905100e6038c0be81530d82052c0a48681234a117c148850d0f95026e02b9077015243b40678005001a43c40c184d5008e06c40a8809a808f00fc8738005008d032601f90e70722037a02bd0ef001a03247a0805708420f940a64057a1da015c06fc71b21d102de245823480af001401f90e71cfa4b2434e87470d42033402b90ef06ea037c800819120a201cc05b818921e210ac2e240b7881e01f400692b7016e030206fc0af000a00fc8738e7d25921a74941800d02220ae487840af80663e7406f80e1015d032601f80c90e364af2064c033007e3e7482881571cfa439c021800501e20f440a740c7822211dc367934b192d00fe0198f9d1ade3d040aa803b02ae414201dc0331f3a00ec0719050807743bc0b490ed019200cc7ce803b000a39f401f90eb07aa371c07886ab16520e8c361834918f243cc08490f10072235c1c591fb08fe429c61b858f03fa076c6c384cb1abe0db201fce7d02d243b406480331f3a00ec03f80050e3643a4594897501e21f5434e869f07a2090c941848f24b6042c0b59077087e00fc878811120024d3c07b80c7193e403a01fc033000a032403f871b21d225d43528733081e0d2c03e80f5007d05ae0198f9d02d20d6c7e1848320a105a687690e7000a2f7c73e41678072120207ac48b01ea41420aac3df015103d60198f9d02ae038c34e848f01ea052a0a7c0331f3a41440ab8e7d000a00348738bdf21da43bc210814d89e6114a07ac189030e43c4872842b069a4372063c191006600340969385038a005c8b084ab0099026e04d801b079102a6210800d08a1022e5b78f4080b30ff41b6403980720d2487691fb017e022c02c90f2811700e487683490e3643ac045904721ea48fc8fd842f001a356c6ae90dd0152031c1b68cd10b1e3002063c4ad05b61112054c349009636f41b784ad11620a32045c3d107aa0dbc0258f4080b3022c00685d104de43d201cc4d321da00cc7ce800521ce43bc02c817b1cfa4b2406686a30de600e420890f109c641dc052d05102a606c201cc00521da39f496486a50e66134c02490eb0fce0f4486e803923a5016687384d321da00140068e7d009243ac03e8429018101269648d931b8900fe21583c726120f447a080c9088d00e644d82fe8067044c05c84d3000a05440198f4102c641dc828817d007e439c01c90ed019e06c4023c6f10d424b2473e4039807e439c0198f4102c641dc828817d02da02e40a884d3000a00346ad8d5d1cfa00e406581b10de21a8403692bd21de108c22883f909bd00fe0198f4102da011c05c803f1ab6357486e90ef16ce137a01fc0331e82058c83b905102fa054405c84d3000a43b406781b10de21bd43508733007e39f459491cd00b2429c02490dc80b30f441f58059088d00fe1a480331e82058c0b6901b100202a2019d051014a41dc73e8033018a00fc87380b902a2134c00280c70dde4b5404483d124c902960a880b920a20b3405280ef21da39f406280050d4e1a746e3873521d61c6c59440ef800a1a1a01fc03f018a39f201fc0b921de03bc800803f06b605442698005001a39f45ef90ed09e641dc33286f10dde1a8496a873501124af41e88dd281df43bc05c815109a60014077935921e239f45ef90ed09e641dc0c181b10de21a840a6873481e31cd40628cac8173120487740a9801a03d2026c005098e27f48784041884a114a002d0ef008241dc006800521da13cc0268933038901360209077000a43b4279804d1e8239f401980c5001a35740a88db308aa113420584230842109c1e884b121d243ac87a808906861aac35392b30e82053c1de90f3257637d405c8b2c809b39f400290ed01520fe40209077009a) (ReplayFast.packedGroup 6 0x8a492c83d30fe505f630f8b2282f723c401d415d9146141c2858b3701d62ce2041c5d50f7a3f7401d4081876a050c0ae82d52622060438f87190e421eb43c292e10dd246cc24a8d2d02c217a42318465045a08bc04180810b3a107c3c9416b8c261d820b4c1ff0d15059e7ec839f1f950566426830082af361c65341558e0a1d420a9c1f90e0a414a0a7cadd007626d47ab8b68829b01ac711414b9f7618f47eb41499d3218f475141118b0e01ac085c1fd044a1d7c380410997762d3c5508ca915e503be2f28a2881c716cc421404d932e266c026899901c6268c1b1843d0b0635a496940e381c603bc085804d1332265c21e8f8303dd038e2c68996809b2674311804d1352038c3178f83263901364cb804d1346322c4cd404d8212265c256899d009a26942da837d0222052c66181490c7a171c8cb414b933a267c64c894119e905264cb899d198626941be85b50b8e4572088c99d132e01344d2837d0af616d42d38d3d0b8e4662085c04d134904264ce8f8313421f843f8907f01d101364cb899d009a26647c1899b1ad63e42026c99d101a03ac4cf84bb132e2674311899b009a26647c8877101d246ac83e404d8a1e163c406931706b603ac02640e58b1e039207ac64b1aea1cfc21b8313033e310a078c4ad03e903be4d4858b0a862672071c589132d037e28793bd018a081a067c1070e390336055854d06fa4a8a064cc8d1431031e8e080c59fea14ca05cc54304ad02be11589d6815b097401e885a8153144429b40a593d638bc4be403392fe00ca051c4b909b1026e31184b908b6184474082f9212a1d844a292d10302033c3c184130502223c23e408b9176244203ec39d1c2d01b630b88d2809b3f0c4cf4049820e29ca021c4ad1c5100ee58b8613009a2e448e3803b16c2013417d8b90807f1f041bb403b807e30540268b9100760bd4494403b807e305401d8aad05d20a4c309804305b900fe01d8aad05d20a4c02686ff182616a401f895d03e2012412882e2809b1bfc6098613007e4ab43ff8575182a2efc0268be500b710f40f7404d80762ab401f86ff18261ffc60a85b51d2e2d846af80ed181a296c0a18787180901265c880490b1a2efa024c049162e00fc313861500762ab448c88370dfe2d8460982930b1e080c102850f0022131c2b891408093012460a803f0b6a19ec5c8857d00762ab4494862905ea0bec5b0829312be477c2e387fb0c72450a024c049162e2e4460a8837125240745b04049982a00fc74b82cb16c20ccc17a8b1716221d42021cc170083089c02d403f99a2306201dcc17007e2e4474b803b16c100fe60b803b048629fc52d89f103460c4c39b87e10c262c5a01dcca9162d00e617d85b30c4641e201ac1fb150900ce4c681f91345003e28f8cd4801b0a246824005800a43b4019800f20ee003437d90ee800b00fc875803521ce39f400292c900921a7434f84d30e8201f40eb84b721e100ce01a90e71cfa00cc01f90eb000a108c21790ed21e20e7c964804904ae1a7425a8d84806b02e401a8039006500d69948033a1de00d40079077007600fc87580331f3a0014006934f01ee19a482890f1094a12346594035801e41dc01d8191007e43ac0198f9d000a054473e803521de4d3c05780f720a2010427184f321e243b45948189091a033431640419b36013201dd00121d200fc87580331f3a001473e8035008200ec0218486807701040198f9d1cfa00d401d900101c200fc87590e90686105402e800f20ee01dc0028b2921de0ee487a806d21e206340888c5b0d921b3c0e6833d26960ef41c392bb0b7e315406290dd1e82094c11d406d801e1d2c83b4041813639f401d900121d2003c83b847721e243bc020874b16510106007907709c606540198f9d006a00fc87590e906861054002804121da0334036869d0e8e1d0480387e301160ef2020d0e9001e41dc01f90eb000a472c020848b07ea1f8c7a0875d0d421cd204dc0331f3a39f480080e1007e43ac8748415001e41dc00290e7257a031c878819521de138c04d856321d9026e0079077032a00fc8758415000a4b24066869d19da1d043c081d7011716c424584c921e90106007907709c6003402040438e9a4d2c8fb86a501463f8201dd001007643b41e8800f20ee3304877403ba0a200ec0668e7c807710dc0198f9d000a39f4594803500da03bc34e400f8a52003c02190ed09aa033c01f90eb082e060c03b80331f3a001401d80c9187900ee04590e70136029442290f500764372052c04316521a8402190ed019e00cc7ce80051b7639f204dc043001e43b426a80cf030600cc7ce80050de2029201dc04300763d0404590e7009600346ad8d5d050209ec87290db1fbe094c1fe83fb062a0a2a045c03f21d6003c02190ed09aa001404d4043808600fc875808b21ce0d0400780331f3a414424684830dc2166c2a3835d01e9010e0198f9d0116439c021800f007e43ac002905101c6054c246810b03aa120a045d0511cfa032c0198f9d011600fc875800f030600142468483091e1bb40d7830b196a4372045c0331f3a05440ac85d31e81011e3a286c4801f43bc878804701162ca4878800d001d022e87880331f3a001400680a91cfa00d4065806d0d3e4b54056842509c2113c1e883f5011502b600280331f3a39f401a80cb00da1a7494180ad2002))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc03880751a3e1d8c970826f119e0b5c476426984d223fc178828284d323fc134886d04fe225a134c28305d609c4175826884e309c4436827f8c222142138c07700e201d41388105051621bc12587110ede1684467427180e201d4404881112961cac0b8824a84d301cc03a887903d2230a10ac21504e209a444b8823053a214c080828b053509a630a827f04d21ae442088ff08ad09a613f8269053a200a134c27f020a0a2c134829d85de23fc141c7fd185509fe13f86e5242e1b541418107195d0a0e02692ab113909fe03980711a620584081804c84fb1eb403a80770b422582139cd0b12490856139827d042a20e413e8273042a251c4598925020a351a10ac283042a225c13f878f0e5e252c14dce9711850a662409228842b1ff4039807700ea342c697878b06b61eb410a80e91a5222942d28ddd123d085603b80731a161e3c397878b0eca1e2436a8d470cf618540388fe7020e252c4088803042a347c40f4283850624aa145c72912950a0e415889f122a4d2474b88c484ff01cc03b8d0b234e244a13ec273127624bc22f807300ee125c020878f0e5e252c74b814e84e709c474b867b0c2a09cc461888900e601c465187fd10ea211a139c67b0c2a09ec139804084f701cc03a82d884e71ae444e887500ba2102138c07700ea22cc4b08e9711aa252c4ad872a84df01dc03880751aa2347a134ce97108d09767d6900b02623a6212ac04d26220642128cc651b4508d69a88274846700c414c927c845f01040268963034a28a2116c21b219508ae97781fb114d08a6999833a840f0774119420582264c946818685007a084a0ffc26904c506662968592806b066401a8b24833307f40cc41f787ce48fc58e41d78d0a4c920d3c3f3089906862d99152833307e455b418589da01b20b9c173104e1964281415184122c3a08fc11f12ca26040d4898a823f28845238a1c821f31941d1839d18c2385a031c1050e39017625c81d72376075c1e8843f108616ec2dc84d30c4612e408781f7098e31bc245811f034a069c0d0805d099e066468c818519f50176215842f1bae372403b805d0686018a08fc4d303ee075c1e88c6f087e054408f8d3683ef075c1e8843f09a612e42268de0821f16cc4a281f718de043c6f241f79bde48cc6f041d783ae183c25c8623128a16cc37f80e883af075c0fb8c1b08b621f407441f78972188c2d988f91289075e0eb81f7097207fc22181b701c6135c3cb9231040a169c07492190ea207c44ae8c1e840b48c40749219184507fe0ff82fb03ee12e431182050fe219c483f8b8917c61ffc27742059fd602840d280a3814603a20ffd30b0fee1e6c8098223088602820ebc1ff1a1e075a0ffc1ff15e6080e37f821c83ff12e422184d70f2e48c49468cc51615075e0ff815103ae2e0422180e3171d075e0eb86270b1e134c33d8f7683ff07dc4878beb1fba1e5c809809a83ef18342a141d783ae07dc5dc8d250fe248c45799219176507de0eb84b9088606dc26b879724622c3490c8be883af29540db8a48832326ec7c181911891073637f804c832326bc4d8819106b644a20c8c0a1136216144db89af021615ec6f989b9205e26b2085c9bb1c1226f200ec1cd095a185433c81f50142160c00e82130b06042c0c888fb1c820e7c37b41918b06064200ec01d0215073e16581d8839b25fc0508583039a14941b08984839b1e7457b4191935e25a41b0810703fa0a8c19684710e4102864ef85b30322073405089830aea4ab44df804d0c2607e465491c7237226ac34682f5044e0a4c90b82dd05460bac05540a1839a028402692ad0aea3fac59540a18142075c10e40a1814215d40e6858f13ba16c40c8c5d50f7a3fac02640a1937e06444ee857d0a1616c42ea87bd0f4648c43d7859f044e01346c5832b043a0bd405081f10ea20a743cc89aa814316a40e780a0832326fc0ff85af03ee26fc0268613039a06440f885a90a1e03146d381ff0b5e206c41b89ab1fe2095c2f88cf913b107fe0e686270b6607fc2b581d7043a06440f8804d106e26ac149931505d21224155912283af16cc0eb41ff8b66143c0fbc21d03af0d1c0eac1fd009907364f080b98b1602e20e2d2ef06be0d841618a5102022c120ddc4af11f906de2218d4a836306b418341898bf20622005c0d5001506be28b88208323143c6fc418d8c923c420c4c5f30f85061e65f88d883030144412417d8b1e461a0bdc2eb0c921bf40ef821c82bb041c150871d03e20d6c815413d8c261a3438e921706b614d415140838c261a340fc8c02808303a40208b370b0a16cc3e080411a4e2cda020c04101061ffc0be8b3c8107010459c85b10afa020c59e82cb0b8e36946244083967215f430e86308083010459b80e9010604f2020c041167203a47048b3d0b1e16cc0418b0915f60c8c226858d2272468c6c385ca827b16140bd4083830e03a42d9808315d6479c2ea832b167a1ef43dd82f511221ebc8d582e905260b7411390d11b56057449640418afa2bac041803b0c2204f455d8cdb029e0bd414980e90082257a09ec7f50d2e2804074408382fa2cf40c08aeb027a33cc041418199e62a240748181167215f432f8069029e07b44b141818302061e2c68afa830303a45448cf3060a2cdc0be8b3d0b1e0c2c1438d91249905f62c5817d0c6105ee0bd8b0882ff) (ReplayFast.packedGroup 6 0x274c66f81fd1e7504964f58a0b01921f5c88a410d80e2274405ec2ef095e02f204ac07113a22864026810d024a264c0938a15049a0252093c07113a2023408682ef0cfa185c0ef85a7179617fc505853712a627e2092c097126d0436256808d00e2274433e804d11760494085864905ce378c50a812703ea044c0864127824a042c324807113a20b9c6f1804d12fa298c15089f8824b22ec707804c821b07f4663409582d20642046c095242e023204ac1f1009a01dc0388e9713a1023657b804c80ef1d440c8407180e2073450a4073900a17b443e407180e601c4085929d009901ce038810b00e60ba402680758c26192c39f901d061901ce4be804d0c26264c03989eb03f21f6a039c0730f7a01344be89f902ba15d445785d480e73f744fc4071970a0132030c57d23c9017e3bc8126808f0ff4548400199a20002003c2a7237900060008007042a000402386e50daa223446e8d0911c50006000805f10da017c023800100e601c440481a3020205d40ad405f808e01c403a824b02e21cec18981a311420132023c00100be20f413f8852800f017c10a807300e2212c023888c800302340008095000e00ec49d807300ee01c4685878f0dd634c40204001800e01cc03b8075021a1ed43c681250002255c003807700ea32ac49e4001800e02540308679021a1ed43c681250ece1edc39786eb0f5a23fc10a807300ea057c47282d70002231448482e91b59057e08687b50f1a1dbc0398077092e17843ef410d800e01dc03a810d0b42049603980771286126449a410d8f0a20541238920812b017c03b8075012a1e2c3d685a110cd0256003805f10ba01cc03b849910b1023602f809510ce017c003808d10b90256003807300ee025468e86e30dd61e146a4881d113d0256003821500e601dc038888d11ca35243c786eb008d023603b8c6a80df183c32540479a622372004c4a71c51001e003800900ee01d42d087b70e5e017c039806f05ae011c423406f842a08ca023c07700ea16843db872f0dd601cc03882d7111206440d1812480130854003805f00e601c403a8867119e23b416b872d0dd22204074400780c2017c47f82e900de023404a80071292129c3fe8e28800f0ba4030805f11fe01dc03a85a10b661edc3da87ad0f5e1bac3b387bd03d200044308679094e216c920886480030024003800100e601dc038807507ba35f41ed8377195605840af843d03460d9c023810c83d30ba4030805f11fe01cc038884f1216129c714881f03461ae4092c10102b50256092826f012a213a092c8671262243204ac07700ea347437386eb0f5a0492046c06f05d2085447688db042a018447f807700e201d42d0826f0f6a239c3b38679094e0f6c1ee885b087a23d2037c21500ee01d403788ed0b421eb41bb888c80df0184254805f11fe0ba42d58e2900de181423381e900ee01d42d0876f12f232ac3ef82f50c2216f4674891a80df0ba403785e30bba018425488ff0b5638a403b80751aca0232037c06f0966018425488ff05d216ac714805f00ee01d40f486ad0b4101be03084a900be23fc17485ab1c52127404a806f03d3219c4a481a91a3a05d6374873d0625025625488ff05d201842d58e2900ea17742f1808d0b6648da046c05f10ce25246a98d1c80df0f14254807700ea168467585b30f5e1dbc17a87bd0b7a16ac04a806f08120dac47c87de80df10dc2eb406192c201dc03a887b0c2622ca02fc05f02e201846be892480bf018402f8d3b1105017e030807300e2258402f896d19ba16cc795405f82ea083c0f4806f0122023402f84c3098a0302107c061128e083c13e878a82eb01840ba88d4848f18443ef420f80c201cc03b827283d3018403b807512c207a439b87af0b4107a6030817511aa40c417a821511de2534910883882eb018413d88b280c3085413480608177041401d4061817601840f640bb817601cc03a817505ae0bec392417580c2053c437807100ea064444481ad03f2091c18940bb80c221cc45b807300ea02ea092c5a30bbe192a05dc1e911190186107896d041e1a2403080bb1c0e05d41848125041e01cc0388f291e5619bc78f417580c202ec70241258176131a030c20f017605d4178896d09620494039807100ea3c6c403817712b201847f8930d1c3505d605d817506b20f341ab8ff082eb083c4b640bb841e0bc4255825302ea4c34037896d050601bc05d896d0ffa38b48d68270850712ac1788175024a0f0c2e1827189560bc40ba80bb1baa127c992860904ea0d34983425384a603b447c882d00e601d446782d901d1094e255820f05e201cc038829d051643fc78f8271057108ce45b894b1119083e119809704a624ec10784bb125d094e03b8283121231ac4864233812e12ac14d82b70956024404b807300ee08cc14e8253058241b4833830918be02fc33b42c180e601d421f88bd05ae1cbc3fc8691120d094e04b8253087e0ae617d88bc84a701cc03a905d04a6417a15bc70b0a42407a14ec07300ea22dc16c888c846712ac03789d3115208cc2338ff0853712ac048809705360a7402f88a9132a3fc214ec8e7051701cc03b807505150a6e473806f00e601dc68a84a3094211a423384b3046622d40a7428b9292053c2d0924f05ad083e039890b1292083c49d428380ee01c468f826f0ec61e1448e427180e6)) (q (ReplayFast.packedGroup 6 0x40508009095e28ac15e82568013095c57a80a1001228ac95592f90589002605c800104ae188c185807f15fe189c449805f0c2a01a45698e01075641e425984bb0b5e2be432380091baa0bc4540805712ba163c2878ddd018a078401b890280af1a3c05780e8800302c410e80010dfe0102000c0b1043a015c6a1805f0172080c57a8af9096e00045708e97255a2b4c0bd80f902860c445154001896e08749468797244a0002058c05700fe02c457f8bc317ae02847f3877902d502c605c80b109021912058c0a10172163c02f8ddd0ffe015c31486150902039432688f308c2131c06f82af20723b8c0c381330401015e093817f016202e402b82cb00be12ac34981291bba25742c7850f01d6031a094c0b9043a08246908287150608746908585025105fe05880b900ae0b2c3238d4300be185409382f1179618e40c3821d02fe02e402b86470162049c30a805f05e22f2c31c8203030f02e402f86151bba143c07680c524d635846bb82cf221d049e05880b900be02ac09386ff043a25740f88dde824f02c405c80570596350c020889314562b840938285043a03ac57940b18172015c05082cb00fe2f6c57f8bc3170e06b4086939680af02e4058805f035637744ae858f0a1e1a5402886570d2603ac8a2920f1ac220a402b8186835701fc5ed8aff178606ac08280018002095a0d5c07f048a2bfa058c1ab0162087437f812780822b840d48126816306ac10e8e970dfe01040588ad2835708746a1805f0172185437f8a2b02fe19ec43a417f95c2204c569903105ea1e520bdc36d039611341308ad0824f0c4c946873682130b1408687368163017412b40858c92049c0f6407f9a863532034c6490495017e058805f00fe2b840428655017218542d3817b01d2087451585b30b0a01a40d1804c816301fc57981090b5203a410e87cf0b6616140584109810a0a4c03f86630caa02e407485ad0b6601840bf8afe815f02bc569408580fe017c5708ad301d200e412b407f8dfe087402f807f1712198c32a864f0cc2216c54a80b90b6632a45a4829300c205fc5c3407f8cc2198c05c864f0dfe087432a885b0b4e184c3ad864b0fc21eb439f87f110260c4c186819f05ea02146a6807f177204240bfc1ab0d29021605c86290cc61954327866110b62a9c5468293200a36c40d58aa480ff184c33186610d1a485c3ad817103f2414c1248085049e377c147822700fe03ec16e8179147d02c6283817e80bf09a42d4821d017216ac95685751d2e095c050826f0a0e02c46c588850f522d4402f8b4e81632bcc0588af484df03a45ac9349178909a605c92ad0aea0b2c32a82690d2a13bc2e38da5249909a605c92ad0aea0b2c3318655043a0824690825704d20ccc460833484d30bd433086550c4649540748aa70d9a1ef43f890b10bb619d49858cb7086e12cc27f8bdc84c343ec02040b981722c0c5e382571eae01c2129c2f116a5093629185c925ba10b41319290848f12b4678416982d204fa085c10b1e9507ee2138338837b013451681031609069601d845b19a601d66ff931080c706f403181f1164e06945ce927916d60ba403a406398122c9c0de81fb185e16a4123853906b6018c4ff4247964e184c1238bef0aea2acc12b4247964e07ec61781bd01da29ac0398c0883f71bfc59341d383a615220decab913fe2c9c0fc825700d6163411287070f8e17542d98c32834b069459389ff181204143ba41a5964e0a4474b8b6a829b0a4c0a682e917aa1f843098b1b00c203a20a6c2930c9216a46da8cd11fd62c7c2c78d60814b094c04acae5014a02545c1858d037a09345ca858f0d660532052cb83138601ac2c681bd049a2e5401d80a5034a110c2c780ed089a3b820dec1bd17262a5c2c281fb15ca1b343808247170506f60de825399a22e5a0deca9715ca094c1268b950b1e0a1c0d591210b1a2e0a0d5c50f0b1e18ac0de82930355094e5268b4a829b270c57284391706044c2f2814c849b22b46a6424b85d638a2123c7911385069601d8a43115a06946e142458eea17b438640e381c63a8201ec4ad007a01b2119cd0105a5026e30b82768003000404d421f8002130210ac00118f9083e545814e8403071c84f41e98c1e1fa20e6c62b0b9615a2040c43f0101072e2a9835f19f905d6309858d088635d2042c1f9010905a631e83e282c32acc5fa415f839644d20aececd0c7a3b420adcc3f014e2ea20a4c1491d41049e1758c2a821b041414f410ba20e091485840e3843e44f2064c6ff25dd029657280958dfe2e4a046c6ff181d022e21f80e280e322bc0388a11009a184c34d8a0281033fac3de85d680e300040458a0b012a27ac046897d143201c44e8804d106a22ec0408e970215022e2538647009a286403889d10cfa184c346879d01160bb442d8d8b1429022e04a808d014a032404f808a819328642d984a7012a013403889d10cfa184c5018623128a12cc64f84a104c213fa046c09500e2274425781c1011a274c03889d105de4872046c10d012a27ac0468a1900e227440268a0b019227e4093815b0bce0514050899306ba10f40fc90b519b2432a0adc1c1095e0bbc96087b10daa0802093c09500e227440e084af05de0496907921c821b01c44e881c1095e043403f9132821b043404a8e2d25f628544f589f906c603ec046804d024a) (q (ReplayFast.packedGroup 6 0x440a0bac037042505ae01b826282c300dc641415b806e17020a3c0371839050e01b8db6826700dc7e44129806e47fa093c03703d5048601b8ccc822300dc62940f9806e32ea078c03703c5031601b8666816300dc305409d90be29040828a26812b0a9c1d2408d888a108c84840618952003202dc03708ae0704023403d9be20002010c3e30001003601e80c50042073c177867b001a077c1658061011a000402d8bf3036e2fb202dc0950c2603140468021255a15d402d8000812b00f40628021039e0bbc33d800d03be0234956857505960004583843d0242117417a87c50c320cd43cd843b0081023601e80c50042073c9568575059619ec177800d03be163c5fb8b310c26421461d8061803e24dc21c9252801b00f40628021039e4ab42ba8e97000200345978b710c260a44030819f0382281c61c806b09ca054c5fa8abf09620832030c03d018a00840e782cb0cf60bbc19d80610962083494c4061804203140068b2f0c264ab42ba81610001003601b803d018a00840e792ad0aea0b2c33d82ef0002003402a8061067633240bd87a70119018606280210c1e0b2c000803d0382113442a8eab00c2025404e835f11f502765bd8000812b031401092ad0aea01048428b0680c3008474b800100d6064202ac4b1039e0832006c209150e003401080c5059600f402a801f126e034c04e4055818a00841658001089a2154861400d950e031401082cb1a8a00f417780010962484c08c800d0382131c73690c500d627f2010c06100aa00845d280c50002271c04a8ae90b6a0414035857f17320df40ae8dd9071638b47124061804200044e3806b00aa2e9457480c5012a2e64082837d1c2638b41c58ea680ab00dc0628021012a01545d180010b1a143c2c78ae90c52271c03581050d66388c60e9325186205f202acac90043008405880f901e22cbc08880c500c22cc42c7850f02fa2ccc62e823c80430d6c00080f9016216cc0788b2f00422cc428780c5162a16342ea87bd0f8e1dcc39f8c5115b601547f84021816203e42be85b10baa1efc3d2800100422c82030c57d0b6217543e3873f016200f46288adb05d60182088c0b105262b6c58a8611102503e605880e881e34b5c0588cf2815f161405792d281d715ec00040df8c7a1aca05cc111000102c637f830b018a02c400080b913120a1c07540b9807a031405c80df0872076400080f10c7a163435940f1807a03143148679095e184c31f857501e9037e6138a071eae303a05cc0b101be03c405c8a0500763d5c61240b9800200f407687170c2602e2078cabd13122aac1878ab481bf30e430987df2356310483f8c268163037c058803d03f220dc5b880c785d60a4c06340b18002163430990170162090c185803d050e449417d81ed01f102c612180c50aea163c00080f101620bec07cc175029d03c6930832b088616d461d40df84860c2c06f8287018a000433c803d01e227ec4f781f91be620dc4f29037032103c6062800101d71634035814881bf090c18582870002090c062820903f216341c440c783f2184c6d740c599a219fc59a40b98b1a35d2058c1ed007902ae21e8000807b00f44b989ef11a20be44fd407386c2000201ec00100e600f46688b34807b02ac4688073007a02c45d48c11034602e2058c0ab007a35043e887d90e7e3f7416280a4815701cc5198a710156380c52c4073818e02c4537803d018a01cc53284fb06fa45642bd806b02b902c606380c5016201cc33c80e5022229b2063c11301620404062806b1c3d031603580b10156044c709858d0c7a388a05cc10d0da24032058cb21007a2ba451981a300d62c540588895255502c6468813a80e701cc51989730d762962039ccd1007a01cc0208ae9014e184458a4073807a184c0ad86130162029c039803a816300f40398094814300dc078403d807a0c7c64980a0815f07f43af403d8532000474b82cb015e01340c889ef13f625cc0a38df3149a281c4f2803d131102be089806b0576384a055c101020a2962050cb3501422ddc1488a71100a3042050c0ab0606311459a8a710526257c11385b3014217aa055cac3063e1a3490b8b351ae63a5c5bb40a1820e304203fc03b19a6010202fc39f0001015e1d18000806f4b3c01b86170c2a0dec64a403780be00dc967932900ad00de02f871b0cba196c03f8037088901fe967861706da015a02fd2cf0c2a017c2428dea80bf000430a839b090a373202bc0010c2a12146df83a11bd500de43f83fe8013334445d40018172000402f861500ae00dc00480af0142095c03f80ab26221c843bc80b117864aac52740b180ae02e43ff821d0dfe0022057c0571d2e02c405580a104ae002403f8b57147e2d44955877b015e4d0a058c0010172015c02f8615006d015e0508257018a02c402b8009018e02bc18d40c78002017c05c8a4b00d22d42062c057018a00240578836818b002402b80a1015e1d44390877904ae4c7c5c140b18012015c05780b10546040405040b1a42e2bdc00440af80be02e40f881fd12ba087202bc0b9000201fc02f8b8700ae0bec5ab80a100d2293c0d19023001101a6257806880af01fc5c38bc30012000402f80b90142015c52784af00d22d5c9a4825680af0024309837e80132bd40048ae10172000412b80a100be185415e8a2b006f073c22b400995ea) (ReplayFast.packedGroup 6 0x9bc69c40bb8176010214fc2651c45037e06f86b6823716cc08d429da126113214dc71b02c909fe86a8e7304e2432a139c27104e63b2a13ac27f00ae09d413e8ebc84ff0adc763827f1da10a2e8c8827b1dc1084614586b282cb059414e8211053e09c414d8e4e853f45f424690688423015c13a8210853b0a7402b82751d890a7676f82712305059614e816500be0a7a15bc05f04f245ea0bcc38d004101f615b807c808f05e402386ae821b0ba4175811e810f0414086808685a7051c61842cf9026064215bccb904f60ada099c07100d204cc22642cd815635d2163c61304de35d2150c0090541093e2d9824e80e301c42d98ce3049f09949264031849e00c2161c06b1c3d0b06017825e857709946ba42b9837e22e2098ce6d1ff604c47c64139827232e413c82b7a2b6418c2469154856732444ae836c811b023422642b185623a9413c9146856309fc02f8ea6817b02f47da42a184de010214fd06f234212348cd429b9daa123476f421388ea02c2105d23d015106361758d57079d06160358edc82730a6c8af411b8b6a29da087ceb322a609ec8ae40f98466255205ece1304f63eda004c0bd053e082c08788a7001248a4276811b0232063407c83250541046e05e829f0416043c453800904ca48a4279819f01f6198c0c28de312f616cc2ea87bd0f7e1c4c369821303f201340de806b027202ac0a4811b23ae0ac2109cfed0565061605e82b6821f02f40049229021e0614977897b04ca084c28d80ab037a23ec159ce970139084e03981cb0466084c0808a5084173a5c105409d813a0642105c0bd05660024132867d05960ae419a82ed114e076c066869525de08ac1048e6d00d6082c02640cd9b1e0e342e68eb322ba01ac06642b9817a0bd400482cb04ca0adc578854d1b1e341a15bc26511f231244bd42b3817a002433e82cb03a2229c150ce9900d601345268190853f02f414f40df80124bbc91481d9043a037a14fc1cf001102f607d80bc853b3ba45a08e5085374594246906485171b6c13e86f8843f15e413b821e850b0bac9014001874e0002141c3a9000109fe1c8800084fb0e5c000427b872a000213cc399000109de1cd800080d701ac0004275873a0002139c393000109c61d0800084df110c000426986fa0002132c58d0001098e24584d084bf122c235400d893e003212bc4a10019094e1e1800c84a3126c006424f88ce0032126c4690019092e255800c847b129c00642358962094a0acc29302b105fe0bf81e682b340f40ac42338a320b0a114c50f0c56071210fd0b71a9e3d3a10ec583000105760ae8ea684270d7c00041f7a11218f484b41a583ee00020a7c041029e0694533420396020002038c21300e203a410f824480e301c410180e9253a087210fccd114f508766688bb08427334461142039d2e01c66688c2316fe01c407481051c1d02a62d38369015107ae64f800c838b192414980b0834306ec01d419d87b2000a0c9c9db14d1063e05a8649046505a66368000827f0bac2498bd8825748e464d412983d60032092c6010405016e24e800c802348a4000864f038249b402d82370326148c008411186ba0002036c4af022201b449b8129095e044403685ff0b5214dc07682ef03820492094c25f05f9044649b8129059612bc1778937038219f4095822916e604442cb811c825724dc1328b7303bd04a6257801f03b209940944093846a09d4049868512cd043e2d584ad025101162a8855b016100a60ab92290b2d00460b480450c7a19e400884ff095a194496e819d0052374438d8113021e163c0f18d63025625ec6c78ade821f37440c7407da29e45242469060808b19e400884ff095a194433092dd033a2b0409f811300fa01141aa8531038a043a022c13f0716411c022410f822601f4977813f02420aa408789f3009a161c0fe90cc833b18d431b8ac0805319e400884ff095a198496e80290716411c6ee80450c7a063e0898d6312f607140d040458cf2004427f86611bba12b496e811300fa25ec97781c50b0616cc8c6402986a60d547f84011831e0674560813f18ee38b4087801b005200bc1aa8353085e1c6c63f83790c6e13742598679255a050c0c8801117c2011410982a70a2a16bc17d808510920292008c2a503360044268418fa6b200b40c7419d8c6a18f40b48c7f0e3631dc217855d06a62ffc0cd837109a1043e0ce8251021e0e8c1ce8e5a8423392c2468ebe82cf0844000405186da014459d84ad0b5614f203ec16709ce01f470e416782ce388a0c7cc7702d10076026801d25dd05164638502827b00744c6408595ce021437f8b9a810b08740428b8b014a2b9c3098b9f11be35f43d68697031e018c287858f138a04f2042cae7010a051452240858b4e2e7c10e80ed010a2a646548b4c831f1f843f885b321ee221c960857d03de3f546cc827907621064220818f043d05160528107028908766688ba0828b1bfc5cd871d1c1e0d6c5a683770542020c3ba8fdd0f5a07c454c828f0fe2051417480631b622e7a01bc0370499081601b820483ff00dc0ff4213806e20ea101c03719fd080601b8db883eb00dc6e741e7806e079a0f5c03710e9078e01b847883c300dc8fa41df806e115a009c0370025004601b8010836f00dc0fa40ff806e03fa0d5c0370565061e01b856482ff00dc2c8417b806e)))) (q (q (ReplayFast.packedGroup 6 0x245a15dcc4300e10ade00087ec85430004813429f8002340214ec00126190a6e615807085331424038428d9bba01c2144ce2900e10a1e0008cb48507000417942398c7e01c211bc63900e1089633c80708447189c038421d80022eb2052c001014908360008ae2841700045c641ef80020c220f4c0010519070e00081c2838f00040e341df800227020edc00113950746000896a839f00044e441cb8002273a0e0c00115dd06d60008aec836700044e641a78b1e01c20cdc001050d064e3218070830700044c0417980022a7a0aec63b00e1035e06b8070829b0004530414b8196184c15d413980e219e437c81ba826b000c52e4123800625ba08dd031032104660c2804c810b000404240df8f3e136a064c0710192017206bc26502963f62065c07100ba0134035826501933b8431e8edc815b000c51740a9800208e2053c62900e1017602e9162811b0ff40b5405d8902023402e409b9862173c03886350a4e051a046c0011d5602348458135107e3eec46682ff223902360008a6122390226310807080bb01c404680891f760174310408d8002249a044c071022638b433c8da1037605d497d80de80bb01c400086791b4244741438d8705fe022402e80d702ea070a044c00100e203ec2408679050e361c121805d095a36542d5801d019a02b44ae405d80e219e437c805d03760db406f405d80e2013406686950191016e03882430902365400e858f01990156627871b23f60d4c14d805a801f00040528b1925de348c5b140038006003c3098265249a16cc4fb404784ca0b32007c001000602940d1800d8002184c81080a480070004052804d058a000c39d8b050d2e00f2001c001014a000c0f48b1880070994001800100e2169c05282c50e721c0c035822503e225740548b1b071609a40ae400980e201ac0088e130c7a387a001c003180e01c400080a51626002401d867913da04041c082c501062d7c39b8aa901420532004c0010c26029c0524003962627b40fe81011bbd000603882cb00e248a40008009090100060238113001e0004001845b08de1dec3918e9704a9000e00080470226000c00689f504d2384c7db8049a47e3dec7da805f1f7500360238113001d00060238113001a000400789ec80030034023800113da040452b400d80e20004914848100120912001c07115e2011c74b800300ba022402a800d009209bc861807115e20004309867b04120bb4689404980120004024803a811301c402e8e9700062bc40238089011a1a146348d0d1f6a017c709408d808e044c7c6408980e24abc578804721861f340a5405d80e23a5c578800103fa0174044824500010226000861323d22d8a02ec071000207f474b8af1008e00240068089020e00ec02e8b62811301c4023800103fa2bc4004800d0c2629cc1379094801b064c0004003800601c491484f3008e2b12001c071008e48a4006800909c213ac089808d017a01c40238113001248a470985d30b32000c7bf80cb09c23efc0c184d306163dbc455812303663d7c37792d501120f449078f5d025902367df871b18c63ee41a98b5500b50036038844d001a0fc40e7820d255a18a41fa81a7086e495c48080710aea011c0008613011a14bc293810b013622ac0f78af1144902362ba835b008e2cec40b83cb213222ac0858a231a2e287a006c071089a00344808afd05da16ac0bc81cf02310036038800d15e210dc33d81d10662082417a808d00da14fc1118034811b34146cb808c801b00342118afd1af2365c682829c801b01c4314807102f204e4499844d0cf619042c985a7080e302c21080db1782074410580b7023614dc30285630019046e03880470cf607445ad80bd1e3a046a0bcc44d07c201846cb81b500f9046e08d9122827311341fb83f90e16035414e91d9084604de03e82568253319c2f7827b1bed01b686090bf04f639b202ac6ff0001011e038804703820a62023c0712452011c0368480808f01c402a804706da0bbc33d833b19b2076c9299229004212048fd8e2d19dd011e038867b05de0cec929812900e20bbc33d833b19b20a2457881db16ea01c402a920f228a11ec956816f0e1e4bfc0ef804710d604e2094c07115e201c4177867b0676076c66c817881bf03e48a5405580e20bbc33d833b00aa4a62023c0710cf604a200fc1cb0ac10046035829e800301c416580710002044c914848100120134007c06b1c250006038804d24521204000867b05de01b40e084af001e007c11b81d91c52336496e819b002200849328046802310bc63b8c8f1c5a3962000c0712452000424082cb00e20bbc0ec80110085015602a8070800301c406f80010ffe23e45928b1904ca0be41508d7481bf000406f8b1316322c6c2d38269026e010400484ad009a044c6f4806b1c3104de25c82b681bf037c132804d00d604dc15e8a38826f01c49148481095a0024089804d000209a409b92ab146e169c6f48e18826f01c41348625001219ec3bb87710ef61d543be86d705063b3c64e813a81bf18446a68062801f0b2c0384001809a087403885192452120425680df000201cc00740df80e2044c06f820c801f346c007400180e248a4240800901d24b943d087a923561a643ab877908e62c4c03586230b6604dc00084770ce10b6670982791f6d0b5e0278a3a85ab01ac1328ee0856f) (ReplayFast.packedGroup 6 0x1444293935900fa07aa012c00501f602241808027044a005c01681d9004a0bf41c5802b018a149c024805d1b1e13846ed84eb02de04dc1f28826805700ac053821902b501260168089044a001401282fd07160c0429385c7021d00960ec82970602164c3428b3b004a049461b81e1050e0082012c02716761a141808593002e0764016802501f6029c2a8855d02fe008403680f71bb60a1c88c8e5901ba03e2002c0890092026c095800503ae0224024809b0256001471683010b2601842ae91fb060a30da030c0890092026c09580050b9e00841438060800b0c042c9807f1f1a0c047098fad04360c1417f80050aba008c16c805c8093026c044822505fa07640dd81131c26012416c805d050e3eb204dc09b011103ce6c7810e81370c04013819b1b023eb404d8e2d1d32446402f827b00ba318c88d40f184f2446a072c013057d038e53e82fb058903760ea803306064bba06dd0151f6a3d5467b9086816f0c6417c407d825a01f405f80b681ab059412b40c58b26149c158409385e216ac04b8092817b206410440b5841200cc85840a980e647c2044c481004d01fe4f98329017a384c7da8c6300be0172030ce99223609ec88c402f8b561022013d11f060a0a1c02e80271b3e453402f8eac804f09e47564019a256051c0a44001811204342c980b5005e04341c780e50056009c00c85810002059c06a80610a6e2a44000810d011202d4017838f02ce10dc2ba808f1ae9018608680610112000405a802f071e059c03f85750a5a04cc0478167086e35d2047c6110c2602b203fc019004e00ac2c086550cb2483429b400180fe0434044852f0002477c08a407f815202242978b0e80030224295852f228a02a40308649016a00bc086838f01ca00ac06e808f11160fec15d80db046e03142ba8001009e427403f82c7045d0006079822f000207e4137807f1f15036e02e82d904de01fa054c08900c202d4017810d071e036c0698167102e14bc295819b05d23ff2044c0891b4e066c086802f02d245140158089004e0f040ee80e281130434017881702d101860868061005e05a414f80b3005604b440b802f004e0064053847504720b2432a8a3c80c30064013802b021a164c2c08089005e11d405380b5071e0394059829f1f4e02c4078812704be133c094816706b61c3c8a2808f00c2045c12b83eb01ba13dc0cd80a90cb2064c1578e3b12e2053c6c78cb08253043409391df01e2045606a80db04d6043405a85cd01ca02cc0158019022a04b471d8f51227e16cc4c84127803200bc0138475014e00ac14f80b31fdd03c600c802f004e11d4053802b053e02cc0ee8fee81130064017802708ea029c05a810d053e3e9c04481e7024e03c48508592811300ac160802f016a00640158115011215d4086838f01ca02cc11e82bb027203548a28593025a144c71d804d029607e40b9812912c9052e0cd804d032244ac0aa814784f6057a09cc44b0575023e076808f03360372086c217005e02d4013802b0032099c280829881e715d418d827903ed039601780b523f6036407281a5035e039606c80d1031e03940b388170032009c015858106b600bc0538475016211647b2803b04de052a072c0b501b2059c40b852b0032009c0158581228a03440c780b3005e08940df91e1095a0b3405b802f004e006412880a70425018e0018a5e808b0a9c022404f80c61204027405384e60882027c0d700ba1be418780f300c6013c11c80e50b9e059c2a781470aba075c2ba8185041603e40868e9f056e014a079c0d701e604e413881668273035c02e830f00c6013c07982390df20b4a079c48100c7017418780d70df2089418f8c4d022638b409c838b04e6088493285cf01e636b410280ed206e05b40cd817b2272066c075821f00c62a4c566803902f109ce139828a84433b048c2827722ed04e602e831f189a035c112813902fb38b4932820505ad04e606b8c75022608840be81390f65088602e831f189a035c08981d704fe0b54760822123090b5616a80f90aee00ca18fc0d7063e017437c830f0642059c11281131c5a12bc7b184f88643089411c82d38b9e149c169431f844a03942e78167063e198427c8e2d18ed0c7e11280e503ae088c11c85750df2059c2ae810d1d3e066c08982f105350a86309804680a7075c08a8cdf0416014c07c42719c5a0e2a086cb43021908b609e80a484173b0411690f8827b01cc088820a809f017411b815d0cb2195c32a80d70df2044c71682a11dba467c13b8271231e460402780f30f92406c23a8db51131043602e90d5189a434a000c001021903be00080ee80e304f403841f783ee01c2159c2b300e10c6e54d8070831f00040c7401d803a01c2095c00102550516000814480d301a40384149829201c218cc00123d90c5e0008cce862b00049244311800219b20afc15f00e103960728070845f0004117417d82fa01c20abc00102ad047e000811e81eb03d40384043808601c2187c00115390c2e000908c861300049034307800236ca182c0011b0d0bfe00082fe855b0004156430380022822180cd5500e10bf634a807085f321dc03842f7800221c2179c00113c50bbe0008c2c85db00042f242e7800218ca171c0010f710b860008bf885bb2a0c03842db887201c2166c00111910b2e00084fc858b00042fa42bd8002)) (q (ReplayFast.packedGroup 6 0x25da007c00f1bb6003c2408005001e005438d84ed004e0574018817d189e0d2417180550fc9007600e811c8063003c00a871b09da138c06a4015800a003c0ae80270026015c02881af04760014111800f004e05740098057037205f4108809502c2005427684e300620db402a8036806300141118027001e004c108809503ea0584025815d06da015c028819b006200541ad84e30ada007418e843504a63f0c0528aa9156200e45474057800a088c007815d002605f40138211012a07d402b816100960db40d784ed004a229c0db8241029a09aa02bc0d700b209f402b8e1880b3388c13c8fd280a3205c1b68175012e01440f940558cc601640bb4031843e0192013c00f09020014018850f001e0574111819f095e13cc02a802705d6001c114910f06a64122013c00502ba12bc02a80270c264084052808500ba01ac082813b0da21dcc98f405d8322060c65481ca80ab143c47e85a918ba03b410883490565009e0748027014a2b5c01c8b12804f18443b0864b0ef21cfc02a845b2422009c08885a7041a00e456a405586260212022c077009900c6287800f038e0c4417184e309da01540e6401b800602b405288371481003e00782230472089432c8657038e006c17980ed012e075c0bb401b844608e4112829d029a0c242e58950801f088c11c822503360c1c750913700ae44f2005c00f0016009400bc8a70585002e00b800b034e003c104819b014e182400d8c47059217ec00e823f1ea201ac0718e6a803b001417580068037001400781a70412066c1558b0e802f0014384800f034e08240cd8045161d002e00281a70e1208dc00780310412066c02e800b02d60fe4030400b800a03440d38209033608dc05381c70132007418b81c3095a005c00d82c9032a253c022800b1b050176068808d01cd00c600281a706da1c24007803100ba06fc104819b0aea01b46e9801880db069c1b68061802615745874031834e08240cd80a705c60ce400e836d030e004a007c005046e069c037803105c60ce438480a706da004c030814d033e0b840078c4700da44dc70f805f1f8d01be384819f02ea071c05082e1188e003c161806d813a040c17d80ee801f02b405c800e8063001403684af05e2090c0d3853b014e0db4018807f00f219241498069008a0784009820100de096c0bb406f80d601ba03cc06d034e0db403f803105e2090c053807b00fa01e4303854f0592004c18c833880ff15540fd801280fb00140d38217008a0534327826c80f34f0c73b807880f706e417880a7029a07bc0f282c90c060a6c12c8b0e80f301ac29d806f9b8213c40e98e8480630bc403684af02ee001403682f10c020a6c30481a7046e06e4257812b03fe024412d920301fa01bc126803080df0db403781fb06721d2c18c806b046101be27c8013085e098a036c1a7029a0c1c049805d860e0a740d380a706da1c24009805d00c30a4c0c3405d860e05340cf830b226e311c130820f00d60bec04380a480b700cc16e4053838e044c012811f114e3df2024c0ad0dfe04d201ac003022600d402481a306261cdc39f8773245e01bc0848b2480930bfc182819b009a014c0678e0f03221bfc174828702b2279c06b80d3033900d600180350092013402980f9019d014e11284ad036e06444188254806b044c00182091f1600cc0d183130e6e1dcc9178034804b044c1218025005a066c02940498092000a029c06b1c2101260d192fc805b013401280828057044c0044027a33a0a32012c97b011e093a011c19b004301ac1328148803b0014089829305060a9c15482950c0638ec0e3823f003a010c00282a70b4e054200ec1131c76027c7a888a70391004e0028167189a09d40294005804a001407d80890602004c2c9802b003a344401083050092112402e80f11d3100769a7812d032e0bfc00e80610169007607d8243262a0cdc04e806125de013400e823311f50086009800501f602241808575004602cc17f802d00b6090c01082e1066e3964977809d009a00740ea82330ae50086121802b0026001407d8089004e0afc0368c69040e00846ed84eb08a239646bd801c80db022400982430056001407d80490606097400e405b85fe03ec05a82091cb204c40dc822a805b029c1d740238056022418080130b26001407d8225005a3e3c01180490142097405a4049804e0db401091191bb6396407c4023844a0c540cd80230142080a016c02b004e022418080130b26076400280fb014e0ab4058802d0aae0ad40368049062a066c011814d0042396402d836c80db009c91c820918d2081c12180211bb6148c72c80f901b5012689191172016012403d807911d6042c17b40498026001407d80890182030c02484af063a0ae472c80b480930014070818b050202742dc82fb042a029408180ee805b07bc15f402b81120c04009859303b2029c2ae854f0aaa04940e2802b053227cc61b82ff03de0392015c0a7024a071405f831901c9004e0ec80250112089405382fd005600b41c681e3017e0a4c00980b6805b022411282fd03b2001401681bb1b1e241418280cc805b0224180802d0a5e089417e819b0b8e448c024806180d63a62024c19b009a42c40fc85b324a100b6044822505fa0224013802109d6376c270800501f604dc8168ce702de03ca015c22505fa0c04302834f0312) (q (ReplayFast.packedGroup 6 0x400280130c26011c04180170c2631245fe800d046a2de200bc61318922b2a00ac8e918a100460028613000615d40038c491835003600680fe8003001c0008005026a4bbc0088a5302221c72008c001026a001400986130212011c4f34001802a0004977802b12ed00060028013002a04d40088109020e000400b81a9006a283200bc005026a041c001800b02263e1a00ac011001a0054001800b000a00044058437006207f4001857500e6438a00ac0030aea00140fe80a9007609bc0574013800e076c001800b00d6004c116836d1d85004e005800d00d6029400281050e12002408981d702ea0b1473a400f800615d42da803f000900360078002800f1bfc002c003000a069c0058575009a01ac6798012800b00340038b3f00022c64001800f0016001400a8503101608f400f8fc2802b0014001800b008209bc08c4005809a000c0058709000a00340038b3f0002003c03580211cc2066c01481a302ea28da009c149057a3b9a003c0070006002c29d85930fa6001c001800b0afa004c020853b03360af46f682db23ba02b2009c00701d60014026826f0bb234fa008c5930005003600185750c1e33cc92640078b6203a2002c005000615d40d381c10b6a03a428585d50f7e1e940038c84800b06d40528073036a000c007800b0aea164c00080050f7a00f42ed820d086e09bc4058040800b000c2ba87a30ee614742f4846d0149000e001800500220034009804d0336099400a898508b6005c0f8899110fa00e44b2801d0321005e0268837217a064468193251f66009c257813e802b013401281f9095e20dc85e813f0321004e0268987004a07e441b80c70321004600680030336014c0028f8303da0b3a006c003000a3e0c3f0873710260c345d38190800b0044001800500260ba432485a9009a072c00681cf010a16cc052845b10c6210c43e808b06b610dc0e8857703bd00361448043010a003411e4013814a01340c88013010a099422d86b305b60bb403a40138026077c07682ed1c1d004e0e780810b66072a008c00303063e0c026875b0c9605c439181f90492414c0128045044e0a3c142400d8922077a002c003009a00140ed81d50b0a147a002c003000a3e0c02683cf10260bd408d40058006048c0268005020e3e0c37f81db006a0b9c81040058006005402640038046029c00682250472000c0088105020203ec00b80a100260124002801a802f089426986130dfe09940238be714a21acc0d0401381da365418184f3017900360018011020a029405d81ad00190046001803300820044056822f0206028c5184011802e00cc02082f50022029481880128023005c019804100220bd404282fb20622b62019c2650d6608940018033014a040c03580ef004605d416d836d006d00ce3598225014e08e400b82f500060bec01984f3019602ac025903115aa05d4011404b844a009c04e80a1037900ce00b82fb05ea000c07d8033004e4c5404e4033866e008a00bc003002e010401980a5010a0efc0978d8c806706b46c691c70c222c4a00bc0170045009e01288a6802f000c07d80171626040c51884af057201ac13281e91d45005e07486231afe1fd434b82651401004e56b81b11625004667982de8007000c0118013014a09940358027006608940358011002e00da013c04104de013c06f8d67089a0c1c117824b05c9004e009806b04ca00840a68e648027000c0d68041033e008c0048021004e38b4182801106da055c8fd8012806f02943598ec702ea04f2008c26500221acc017c2db0225000e00182450149000e1228002800b07c403340038046000c00285a901722d8c603803918350016017803b00d6099400284af05e21acc14440058226388a001c02f00760a4c001800500d200ce0898010800b16a405c818d0269000e0cd800305d6001471082f5061a1cdc91882a303e20472001c025000500be30991ea804f09940358ea30022066c40381128033089405040178b9e388a003c269010900160038004801f08dc002400b989a0012000c0050016003c62681a700020db40a6912a801700140078c4d0016017c1f4400b801e069c00080190aea032403580f8800300140078c4d0e120014013800b001e313408980250002005c0264027800a00cc005800f034e313408980250002229c1618070800300140078c4d001600cc256823700320bbc0008145029a009c0d3802f18d2215a019c00b038d000e0018a1e804f001400781a7046e31340e38113004a028410488a7058600ca005c005001e069c0138b3b046e05d40c08c4d04460b4c019934f001500ce0cd805a804f00140078c4d0032059c11b81750962069c38d80bd0802058c002800f189a00640b3819b034e088c0138353035604840a1800b054a495c0198191209a42bc16890c8804f001400c800f046e313463b91fb09f20a7200cc005001e069c0138575189a03646e9802906da0062018c0ad015e04d2013c0370846012c0188026809700140078de7086e069c6268575033e082485d8141058900de002800f060e112401380311bce31342ba8019001e0c1c2248027034e0fcc123831c8063001400781a7046e05d417989a713e60eca013c005001e0c1c25680d90e9610dc0d38237189a0b2c0128113062e002c026812300e24c540c88291100a02bc4bb40158dfe) (ReplayFast.packedGroup 3 0xe000400181a7000a003c00481b3001600344f4801901da06442a68014801b0a84002400b801e00140d98003001615d4309898f005a12bc07a40098002001403580070006069c2ba800f0012018c006819b155e054c0fc82911cd62d940cc8068801b000400181a7001e018c002861301da011c5f440098046001408280070002000c0058709005e0022003c0010006069c0028613001e001c10e803b141e04140848083008e29d456380ed17f5001e0018575058e0012000c001000e00440018005020a15d43098c491425000600380030aea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35024 : (runProg 6 (evenMask 217) (s35024,get4 s35024 0) p35024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h44 h46 h54 h56 h63 h64 h68 h76 h77 h84 h87 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35024 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3974 u76 76),(R Z7217 u28 28),(R u1 Z4 1)⟩,⟨Z883,(R (R (R Z4872 u76 76) u107 107) u117 117),Z883,Z883⟩,⟨Z1972,(R Z5748 u117 117),Z1972,Z1972⟩,⟨(R u121 Z2959 121),(R Z6724 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z262,(R Z4239 u117 117),(R Z7437 u24 24),Z262⟩,⟨(R u7 Z1149 7),(R (R Z5196 u90 90) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107),(R Z5996 u68 68),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107)⟩,⟨Z3317,(R Z6811 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z452,(R Z4496 u100 100),(R Z7623 u44 44),Z452⟩,⟨(R Z1574 u27 27),(R (R (R Z5359 u90 90) u100 100) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2505,Z6232,Z2505,Z2505⟩,⟨Z3509,Z6893,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z713 7),(R Z4771 u76 76),(R Z7808 u44 44),(R u7 Z713 7)⟩,⟨Z1787,(R Z5587 u100 100),Z1787,Z1787⟩,⟨(R u56 Z2677 56),(R (R Z6496 u24 24) u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3719,Z7074,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4010 u76 76) u106 106),Z7265,(R u65 Z26 65)⟩,⟨(R u20 Z986 20),Z4930,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2007 71),(R Z5781 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6745 u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z298,(R Z4286 u90 90),Z7486,Z298⟩,⟨(R Z1312 u28 28),(R Z5247 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2345 u77 77),Z6036,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3353,(R (R (R Z6835 u24 24) u44 44) u68 68),Z3353,Z3353⟩⟩,⟨⟨Z500,(R (R Z4575 u106 106) u117 117),(R (R Z7695 u24 24) u28 28),Z500⟩,⟨Z1642,(R (R Z5382 u90 90) u107 107),Z1642,Z1642⟩,⟨Z2584,(R Z6288 u77 77),Z2584,Z2584⟩,⟨Z3569,(R Z6924 u77 77),Z3569,Z3569⟩⟩,⟨⟨Z762,(R (R Z4792 u76 76) u90 90),Z7846,Z762⟩,⟨Z1834,(R Z5623 u107 107),Z1834,Z1834⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6552 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3775,Z7101,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4059 u90 90),(R (R Z7296 u24 24) u77 77),(R u1 Z43 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z4969 u106 106),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u56 Z2046 56),(R Z5824 u117 117),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3119,(R (R Z6764 u68 68) u77 77),Z3119,Z3119⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4382 u106 106),(R Z7524 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R u91 Z1389 91),Z5287,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2423,Z6104,Z2423,Z2423⟩,⟨Z3413,(R Z6858 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z606,Z4632,(R Z7730 u24 24),Z606⟩,⟨(R u1 Z1666 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6356,Z2623,Z2623⟩,⟨Z3620,(R Z6961 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z800,(R Z4827 u76 76),Z800,Z800⟩,⟨Z1897,(R (R Z5666 u100 100) u106 106),Z1897,Z1897⟩,⟨(R u63 Z2839 63),(R Z6616 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3829,(R Z7141 u44 44),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4095,(R (R Z7354 u28 28) u77 77),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R Z5017 u106 106) u117 117),Z1115,Z1115⟩,⟨(R u57 Z2097 57),Z5950,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3207 126),(R (R Z6789 u44 44) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4434 u107 107),(R (R Z7584 u24 24) u44 44),(R u1 Z389 1)⟩,⟨(R Z1497 u77 77),(R (R Z5340 u90 90) u100 100),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2485,(R Z6172 u77 77),Z2485,Z2485⟩,⟨Z3449,(R Z6876 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4715 u117 117),(R Z7757 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,(R Z5544 u106 106),Z1726,Z1726⟩,⟨Z2652,Z6420,Z2652,Z2652⟩,⟨Z3670,Z7045,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4847 u76 76) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1952,(R (R Z5698 u100 100) u117 117),Z1952,Z1952⟩,⟨(R u57 Z2936 57),Z6677,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3874,Z7170,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3983 u76 76),(R Z7234 u44 44),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4879 u76 76) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1976,(R (R Z5756 u106 106) u107 107),Z1976,Z1976⟩,⟨(R u121 Z2963 121),(R (R Z6732 u68 68) u77 77),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,(R Z4259 u90 90),(R Z7446 u28 28),Z269⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5201 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z6008 u68 68),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3321,(R Z6817 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z461,Z4523,(R Z7634 u24 24),Z461⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5366 u90 90),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2515 57),(R Z6248 u77 77),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3519,(R Z6897 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z4776 u76 76),(R Z7813 u44 44),(R u7 Z720 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5594 u100 100) u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u56 Z2683 56),(R Z6508 u24 24),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3737,Z7080,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4016 u76 76) u107 107),Z7273,(R u65 Z30 65)⟩,⟨Z1030,(R Z4939 u90 90),Z1030,Z1030⟩,⟨(R u71 Z2016 71),(R (R Z5792 u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6749 u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4294 u90 90),Z7494,(R u7 Z314 7)⟩,⟨(R u91 Z1370 91),(R (R Z5268 u106 106) u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 Z2382 126),Z6049,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,(R (R Z6842 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z519 u27 27),(R Z4590 u107 107),(R Z7707 u24 24),(R Z519 u27 27)⟩,⟨Z1649,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1649,Z1649⟩,⟨Z2596,Z6304,Z2596,Z2596⟩,⟨Z3593,(R Z6929 u77 77),Z3593,Z3593⟩⟩,⟨⟨Z774,(R (R Z4797 u76 76) u90 90),Z774,Z774⟩,⟨(R Z1843 u44 44),Z5630,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u126 Z2816 126),Z6572,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3782,Z7105,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4068,(R (R Z7303 u44 44) u77 77),(R u65 Z67 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z4991 u100 100),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2058,(R Z5848 u117 117),Z2058,Z2058⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R (R Z6769 u28 28) u68 68) u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4400,(R Z7535 u44 44),(R u7 Z338 7)⟩,⟨(R u91 Z1393 91),Z5296,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2449 u107 107),Z6118,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3424,(R Z6863 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z620,(R Z4659 u117 117),(R Z7742 u28 28),Z620⟩,⟨(R u65 Z1689 65),(R Z5509 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2633,Z6372,Z2633,Z2633⟩,⟨Z3644,(R Z6971 u24 24),Z3644,Z3644⟩⟩,⟨⟨(R Z809 u76 76),(R Z4831 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1920 u117 117),(R (R Z5672 u100 100) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6633,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3833,Z7149,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4114,(R Z7372 u77 77),(R u20 Z160 20)⟩,⟨Z1121,(R Z5023 u107 107),Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R Z5960 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z3228 63),(R Z6794 u68 68),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u1 Z402 1),Z4448,(R Z7590 u28 28),(R u1 Z402 1)⟩,⟨(R u126 Z1535 126),(R Z5344 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2490,Z6188,Z2490,Z2490⟩,⟨Z3456,(R Z6881 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z692,(R Z4737 u76 76),(R Z7762 u28 28),Z692⟩,⟨Z1744,(R Z5552 u107 107),Z1744,Z1744⟩,⟨Z2660,Z6432,Z2660,Z2660⟩,⟨Z3689,Z7051,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R Z4854 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1956,(R Z5712 u106 106),Z1956,Z1956⟩,⟨(R u57 Z2945 57),(R Z6692 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3878,Z7189,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3995 u76 76),(R (R Z7244 u24 24) u44 44),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4887 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z5766 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6737 u24 24) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z290,(R (R Z4266 u90 90) u100 100),Z7461,Z290⟩,⟨(R u57 Z1242 57),Z5229,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6020 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,(R Z6822 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4554 u106 106) u107 107),(R Z7641 u24 24),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5371 u90 90),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6264 u77 77),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,(R Z6906 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4780 u76 76) u117 117),Z7825,(R u71 Z736 71)⟩,⟨Z1819,(R Z5610 u106 106),Z1819,Z1819⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6525 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3754,Z7090,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4030 u76 76),Z7278,(R u65 Z34 65)⟩,⟨Z1044,(R (R Z4943 u90 90) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R Z5805 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6754 u28 28) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4306 u90 90),(R (R Z7512 u24 24) u28 28),(R u71 Z319 71)⟩,⟨(R u91 Z1376 91),(R (R Z5273 u106 106) u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2394 126),(R Z6064 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,(R (R Z6846 u28 28) u68 68),Z3380,Z3380⟩⟩,⟨⟨Z548,(R Z4598 u107 107),(R (R Z7714 u24 24) u44 44),Z548⟩,⟨Z1653,(R Z5392 u90 90),Z1653,Z1653⟩,⟨Z2607,Z6320,Z2607,Z2607⟩,⟨Z3610,(R Z6936 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z780,(R (R Z4817 u76 76) u107 107),Z780,Z780⟩,⟨Z1874,(R Z5648 u117 117),Z1874,Z1874⟩,⟨(R u56 Z2826 56),(R Z6588 u44 44),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3805,(R (R Z7124 u24 24) u44 44),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4082 u106 106),(R (R Z7322 u28 28) u77 77),(R u65 Z71 65)⟩,⟨Z1103,(R Z5002 u106 106),Z1103,Z1103⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5890 u77 77),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3198 126),(R (R Z6777 u68 68) u77 77),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4408 u117 117),Z7550,(R u71 Z362 71)⟩,⟨Z1461,(R Z5308 u117 117),Z1461,Z1461⟩,⟨(R (R Z2453 u107 107) u127 127),Z6136,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3433,(R Z6867 u68 68),Z3433,Z3433⟩⟩,⟨⟨Z652,Z4676,(R Z7746 u28 28),Z652⟩,⟨(R u65 Z1698 65),(R (R Z5522 u100 100) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z6392,Z2643,Z2643⟩,⟨Z3651,(R (R Z6988 u24 24) u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R Z4836 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1924,Z1924⟩,⟨(R u56 Z2884 56),Z6644,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3859,Z7155,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4200,(R Z7400 u24 24),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,Z5034,Z1126,Z1126⟩,⟨(R Z2161 u46 46),(R (R Z5968 u68 68) u77 77),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6798 u68 68),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4464,(R Z7594 u28 28),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),(R (R Z5348 u90 90) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2497,Z6202,Z2497,Z2497⟩,⟨Z3471,(R Z6885 u77 77),Z3471,Z3471⟩⟩,⟨⟨(R Z700 u77 77),(R (R Z4742 u76 76) u107 107),Z7773,(R Z700 u77 77)⟩,⟨(R Z1761 u100 100),Z5560,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2664,(R Z6456 u28 28),Z2664,Z2664⟩,⟨Z3707,(R Z7060 u77 77),Z3707,Z3707⟩⟩,⟨⟨Z864,(R (R Z4861 u76 76) u106 106),Z864,Z864⟩,⟨Z1961,(R Z5723 u107 107),Z1961,Z1961⟩,⟨(R u121 Z2949 121),Z6708,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3882,Z7195,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4002 u76 76) u100 100),(R Z7252 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4899 u76 76) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1993 7),(R Z5772 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z6741 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z294,(R (R Z4276 u90 90) u106 106),Z7471,Z294⟩,⟨(R u121 Z1279 121),(R Z5238 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2321 u61 61),(R Z6028 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3337,(R (R (R Z6829 u24 24) u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4564 u106 106),(R (R Z7689 u24 24) u28 28),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1637,(R (R Z5376 u90 90) u106 106),Z1637,Z1637⟩,⟨Z2560,(R Z6273 u77 77),Z2560,Z2560⟩,⟨Z3563,(R Z6919 u77 77),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4788 u76 76) u90 90),Z7832,(R u71 Z749 71)⟩,⟨Z1825,(R Z5617 u107 107),Z1825,Z1825⟩,⟨Z2735,(R Z6538 u28 28),Z2735,Z2735⟩,⟨Z3760,Z7095,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4043 u76 76),(R Z7287 u44 44),(R u1 Z39 1)⟩,⟨Z1054,(R Z4947 u90 90),Z1054,Z1054⟩,⟨(R u56 Z2036 56),Z5817,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3115,(R Z6759 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z326 71),Z4372,(R Z7516 u24 24),(R u71 Z326 71)⟩,⟨(R u91 Z1381 91),(R Z5280 u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u63 Z2407 63),Z6080,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3386,(R (R Z6852 u44 44) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4616 u107 107),(R Z7725 u24 24),(R (R Z571 u28 28) u44 44)⟩,⟨Z1657,(R Z5398 u90 90),Z1657,Z1657⟩,⟨Z2612,Z6332,Z2612,Z2612⟩,⟨Z3616,(R Z6948 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z788,(R Z4821 u76 76),Z788,Z788⟩,⟨Z1888,(R Z5658 u100 100),Z1888,Z1888⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6604,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3823,(R Z7131 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4087 u107 107),(R Z7327 u77 77),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R Z5013 u106 106),Z1109,Z1109⟩,⟨Z2083,Z5918,Z2083,Z2083⟩,⟨(R u126 Z3203 126),(R (R Z6783 u28 28) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4422 u100 100),(R Z7567 u24 24),(R u71 Z369 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5331 u90 90) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6144,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3441,(R Z6871 u68 68),Z3441,Z3441⟩⟩,⟨⟨Z663,Z4688,(R (R Z7750 u28 28) u44 44),Z663⟩,⟨(R u65 Z1704 65),(R (R Z5528 u100 100) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z6409 u28 28),Z2647,Z2647⟩,⟨Z3661,Z7039,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4841 u76 76) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1937,(R (R Z5683 u100 100) u117 117),Z1937,Z1937⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z6656,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩,⟨Z3864,Z7165,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4215 u106 106),Z7416,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z5049,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2209,(R Z5984 u68 68),Z2209,Z2209⟩,⟨(R u126 Z3302 126),(R Z6805 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4480 u100 100) u107 107),Z7607,(R Z436 u77 77)⟩,⟨Z1556,(R (R Z5355 u90 90) u100 100),Z1556,Z1556⟩,⟨Z2501,Z6212,Z2501,Z2501⟩,⟨Z3501,Z6889,Z3501,Z3501⟩⟩,⟨⟨Z704,(R Z4746 u76 76),(R Z7799 u44 44),Z704⟩,⟨Z1765,(R Z5573 u117 117),Z1765,Z1765⟩,⟨(R u20 Z2670 20),Z6472,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3713,Z7068,Z3713,Z3713⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4866 u76 76) u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1966,Z5730,Z1966,Z1966⟩,⟨(R u121 Z2955 121),(R Z6716 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3886,(R Z7204 u24 24),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3975 u76 76),Z7219,(R u1 Z5 1)⟩,⟨Z897,(R (R Z4874 u76 76) u107 107),Z897,Z897⟩,⟨Z1973,(R (R Z5753 u106 106) u107 107),Z1973,Z1973⟩,⟨(R u121 Z2960 121),(R (R Z6727 u44 44) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z265,Z4247,(R (R Z7440 u24 24) u44 44),Z265⟩,⟨Z1222,(R (R Z5198 u90 90) u106 106),Z1222,Z1222⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6000 u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3318,(R Z6813 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z453,(R (R Z4498 u100 100) u117 117),(R Z7627 u44 44),Z453⟩,⟨(R u91 Z1580 91),(R (R Z5361 u90 90) u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2506,(R Z6236 u77 77),Z2506,Z2506⟩,⟨Z3510,Z6894,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4772 u76 76) u100 100),Z7809,(R u7 Z714 7)⟩,⟨Z1788,(R (R Z5588 u100 100) u106 106),Z1788,Z1788⟩,⟨(R u56 Z2678 56),(R Z6500 u24 24),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3722,Z7075,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4011 u76 76) u106 106),Z7267,(R u65 Z27 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z4931,(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u71 Z2010 71),(R (R Z5784 u106 106) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6746 u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4288 u90 90),Z7489,(R u7 Z304 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5249 u100 100) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2346 u77 77),(R Z6040 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3355,(R (R Z6837 u24 24) u68 68),Z3355,Z3355⟩⟩,⟨⟨(R Z514 u27 27),(R Z4582 u106 106),(R (R Z7696 u24 24) u28 28),(R Z514 u27 27)⟩,⟨Z1643,(R (R Z5383 u90 90) u107 107),Z1643,Z1643⟩,⟨(R Z2585 u54 54),(R Z6292 u77 77),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3570,(R Z6925 u77 77),Z3570,Z3570⟩⟩,⟨⟨Z770,(R (R Z4793 u76 76) u90 90),Z7848,Z770⟩,⟨Z1837,Z5626,Z1837,Z1837⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6560 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3776,Z7102,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4060 u90 90),(R (R Z7297 u28 28) u77 77),(R u1 Z44 1)⟩,⟨Z1076,(R Z4981 u106 106),Z1076,Z1076⟩,⟨(R u56 Z2047 56),(R Z5828 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3120,(R (R Z6765 u68 68) u77 77),Z3120,Z3120⟩⟩,⟨⟨Z334,(R Z4383 u106 106),(R Z7526 u28 28),Z334⟩,⟨(R u91 Z1390 91),Z5290,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,(R Z6108 u77 77),Z2429,Z2429⟩,⟨Z3415,(R (R Z6859 u44 44) u68 68),Z3415,Z3415⟩⟩,⟨⟨Z609,(R Z4635 u117 117),(R Z7732 u24 24),Z609⟩,⟨(R u1 Z1672 1),(R (R Z5408 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R Z6360 u24 24),Z2629,Z2629⟩,⟨Z3632,Z6962,Z3632,Z3632⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4828 u76 76) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1899,(R (R Z5667 u100 100) u106 106),Z1899,Z1899⟩,⟨(R u63 Z2840 63),Z6620,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3830,Z7145,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4098,(R (R Z7355 u28 28) u77 77),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,(R Z5019 u106 106),Z1116,Z1116⟩,⟨(R u57 Z2100 57),(R Z5956 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),(R Z6790 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4435 u107 107),(R Z7586 u24 24),(R u1 Z392 1)⟩,⟨(R Z1498 u77 77),(R Z5341 u90 90),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2487,Z6176,Z2487,Z2487⟩,⟨Z3451,(R (R Z6878 u44 44) u68 68),Z3451,Z3451⟩⟩,⟨⟨Z689,(R Z4716 u117 117),(R (R Z7759 u28 28) u44 44),Z689⟩,⟨Z1729,(R Z5545 u106 106),Z1729,Z1729⟩,⟨Z2656,Z6422,Z2656,Z2656⟩,⟨Z3671,Z7046,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4849 u76 76) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1953,(R (R Z5703 u100 100) u117 117),Z1953,Z1953⟩,⟨(R u57 Z2939 57),Z6680,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3875,(R Z7175 u77 77),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3986 u76 76) u90 90),(R (R Z7238 u24 24) u28 28),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z4881 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,(R (R Z5759 u106 106) u107 107),Z1977,Z1977⟩,⟨(R u121 Z2964 121),(R Z6733 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z270,(R Z4260 u90 90),(R Z7448 u28 28),Z270⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5204 u90 90) u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2295,(R Z6012 u68 68),Z2295,Z2295⟩,⟨Z3322,(R (R Z6818 u24 24) u68 68),Z3322,Z3322⟩⟩,⟨⟨Z462,Z4527,(R Z7636 u24 24),Z462⟩,⟨Z1606,(R Z5367 u90 90),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R (R Z6252 u24 24) u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,Z6898,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R Z4777 u76 76),Z7815,(R u7 Z722 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5599 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6512 u24 24),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3738,(R Z7084 u24 24),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4019 u76 76),(R Z7274 u44 44),(R u65 Z31 65)⟩,⟨Z1032,(R (R Z4940 u90 90) u100 100),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R Z5794 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6750 u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4296 u90 90),Z7495,(R u7 Z316 7)⟩,⟨(R u91 Z1372 91),(R Z5269 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2384 126),Z6052,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,(R (R Z6843 u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z531 91),(R Z4591 u107 107),(R (R Z7708 u24 24) u44 44),(R u91 Z531 91)⟩,⟨Z1650,(R (R Z5388 u90 90) u107 107),Z1650,Z1650⟩,⟨Z2598,(R Z6308 u24 24),Z2598,Z2598⟩,⟨Z3594,(R Z6931 u77 77),Z3594,Z3594⟩⟩,⟨⟨Z775,(R (R Z4814 u76 76) u100 100),Z775,Z775⟩,⟨(R Z1844 u44 44),Z5632,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u126 Z2818 126),Z6576,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3787,(R Z7114 u44 44),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R Z7307 u77 77),(R u65 Z68 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z4992 u100 100) u106 106),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2071,(R Z5864 u117 117),Z2071,Z2071⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z6771 u68 68) u77 77),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4404,Z7541,(R u7 Z339 7)⟩,⟨(R u91 Z1427 91),(R Z5299 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6120,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3425,(R Z6864 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z621,Z4666,(R Z7743 u28 28),Z621⟩,⟨(R u65 Z1692 65),(R Z5511 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6374,Z2634,Z2634⟩,⟨Z3645,(R (R Z6982 u24 24) u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z810 u76 76),(R Z4832 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1921 u117 117),(R (R Z5673 u100 100) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6636,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3837,Z7150,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4116,(R Z7375 u77 77),(R u20 Z161 20)⟩,⟨Z1123,(R Z5024 u107 107),Z1123,Z1123⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5961 u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 Z3229 63),(R (R Z6795 u24 24) u68 68),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u1 Z404 1),Z4452,(R Z7591 u28 28),(R u1 Z404 1)⟩,⟨(R u126 Z1536 126),(R Z5345 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2491,(R Z6192 u24 24),Z2491,Z2491⟩,⟨Z3458,(R Z6882 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z693,(R Z4738 u76 76),(R (R Z7763 u28 28) u44 44),Z693⟩,⟨Z1757,(R Z5554 u107 107),Z1757,Z1757⟩,⟨Z2661,Z6440,Z2661,Z2661⟩,⟨Z3690,(R Z7054 u77 77),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),(R Z4857 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,(R Z5715 u106 106),Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R Z6694 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3879,(R Z7191 u24 24),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3996 u76 76),(R Z7245 u24 24),(R u65 Z19 65)⟩,⟨(R u20 Z918 20),(R (R Z4890 u76 76) u117 117),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u7 Z1987 7),(R Z5768 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6738 u28 28) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z291,(R (R Z4268 u90 90) u100 100),Z7466,Z291⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5230,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6021 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3328,(R (R Z6825 u44 44) u68 68),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4555 u106 106) u107 107),(R Z7647 u28 28),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6268 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,Z6912,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z739 71),(R Z4782 u76 76),(R Z7827 u44 44),(R u71 Z739 71)⟩,⟨Z1821,(R Z5611 u106 106),Z1821,Z1821⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6528 u24 24),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3756,(R Z7091 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4035 u76 76) u117 117),(R Z7279 u44 44),(R u1 Z36 1)⟩,⟨Z1046,(R Z4944 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R (R Z5807 u107 107) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6756 u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4307 u90 90),(R Z7513 u24 24),(R u71 Z320 71)⟩,⟨(R u91 Z1377 91),(R Z5275 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2401,Z6068,Z2401,Z2401⟩,⟨Z3382,(R (R Z6847 u28 28) u68 68),Z3382,Z3382⟩⟩,⟨⟨Z551,(R Z4600 u107 107),(R Z7715 u24 24),Z551⟩,⟨Z1654,(R (R Z5393 u90 90) u117 117),Z1654,Z1654⟩,⟨Z2608,Z6324,Z2608,Z2608⟩,⟨Z3613,Z6938,Z3613,Z3613⟩⟩,⟨⟨Z782,(R Z4818 u76 76),Z782,Z782⟩,⟨Z1876,(R (R Z5653 u100 100) u106 106),Z1876,Z1876⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6592,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3806,(R Z7126 u24 24),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4083 u106 106),(R Z7324 u77 77),(R Z87 u68 68)⟩,⟨Z1105,Z5006,Z1105,Z1105⟩,⟨(R Z2080 u120 120),Z5898,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3199 126),(R (R Z6778 u68 68) u77 77),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4414,(R Z7557 u44 44),(R u71 Z363 71)⟩,⟨Z1464,(R (R Z5328 u90 90) u100 100),Z1464,Z1464⟩,⟨Z2454,Z6138,Z2454,Z2454⟩,⟨Z3434,(R Z6868 u68 68),Z3434,Z3434⟩⟩,⟨⟨Z653,(R Z4679 u117 117),(R Z7747 u28 28),Z653⟩,⟨(R u65 Z1700 65),(R (R Z5523 u100 100) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,Z6400,Z2644,Z2644⟩,⟨Z3654,(R Z6990 u24 24),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4838 u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R (R Z5678 u100 100) u107 107),Z1925,Z1925⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6648,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,⟨Z3860,Z7156,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,Z7404,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,Z5036,Z1127,Z1127⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5972 u68 68),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6801 u68 68),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4474 u100 100) u106 106),(R Z7595 u28 28),(R u65 Z422 65)⟩,⟨(R Z1547 u90 90),(R (R Z5352 u90 90) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2498,Z6204,Z2498,Z2498⟩,⟨Z3472,Z6886,Z3472,Z3472⟩⟩,⟨⟨(R Z701 u77 77),(R Z4743 u76 76),Z7774,(R Z701 u77 77)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5561,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2665,Z6460,Z2665,Z2665⟩,⟨Z3708,(R Z7061 u77 77),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z4862 u76 76) u106 106),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1962,Z5725,Z1962,Z1962⟩,⟨(R u121 Z2951 121),(R Z6713 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3883,Z7197,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4004 u76 76) u100 100),(R (R Z7253 u28 28) u44 44),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),(R Z4921 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1995 7),(R (R Z5775 u106 106) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6742 u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z295,(R (R Z4278 u90 90) u107 107),Z7472,Z295⟩,⟨(R u121 Z1280 121),Z5240,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,Z6029,Z2332,Z2332⟩,⟨Z3341,(R (R Z6830 u24 24) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4567 u106 106),(R (R Z7690 u24 24) u28 28),Z493⟩,⟨Z1638,(R (R Z5377 u90 90) u106 106),Z1638,Z1638⟩,⟨Z2576,(R Z6276 u77 77),Z2576,Z2576⟩,⟨Z3564,(R Z6920 u77 77),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4789 u76 76) u90 90) u106 106),Z7835,(R u71 Z751 71)⟩,⟨Z1828,(R Z5619 u107 107),Z1828,Z1828⟩,⟨Z2738,(R Z6542 u28 28),Z2738,Z2738⟩,⟨Z3762,(R Z7096 u24 24),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4054,(R Z7289 u44 44),(R u1 Z40 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z4948 u90 90) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2041,Z5818,Z2041,Z2041⟩,⟨Z3116,(R (R Z6760 u44 44) u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z327 71),(R Z4376 u100 100),(R (R Z7518 u24 24) u44 44),(R u71 Z327 71)⟩,⟨(R u91 Z1384 91),(R Z5283 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u63 Z2413 63),Z6084,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3388,(R Z6854 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4623,(R (R Z7727 u24 24) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1658,(R (R Z5399 u90 90) u117 117),Z1658,Z1658⟩,⟨Z2613,Z6340,Z2613,Z2613⟩,⟨Z3617,Z6951,Z3617,Z3617⟩⟩,⟨⟨Z794,(R (R Z4822 u76 76) u117 117),Z794,Z794⟩,⟨Z1893,(R (R Z5659 u100 100) u117 117),Z1893,Z1893⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6610,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3826,(R Z7132 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4088 u107 107),(R Z7331 u77 77),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R Z5014 u106 106),Z1112,Z1112⟩,⟨(R u57 Z2086 57),Z5926,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),(R Z6785 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4427,(R Z7568 u28 28),(R u71 Z370 71)⟩,⟨Z1475,(R Z5332 u90 90),Z1475,Z1475⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6148,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3443,(R Z6872 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R Z673 u30 30),(R Z4695 u117 117),(R Z7751 u28 28),(R Z673 u30 30)⟩,⟨Z1712,Z5537,Z1712,Z1712⟩,⟨Z2648,(R Z6410 u28 28),Z2648,Z2648⟩,⟨Z3663,Z7040,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4843 u76 76) u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5688 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6660 u44 44),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,⟨Z3866,(R Z7167 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4218 u107 107),Z7418,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5052 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2210 u44 44),(R (R Z5988 u24 24) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3303 126),(R (R Z6807 u24 24) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z440,(R Z4486 u100 100),Z7609,Z440⟩,⟨(R u63 Z1557 63),(R (R Z5356 u90 90) u100 100),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2502,Z6213,Z2502,Z2502⟩,⟨Z3503,(R Z6890 u24 24),Z3503,Z3503⟩⟩,⟨⟨Z705,(R (R Z4747 u76 76) u117 117),Z7801,Z705⟩,⟨Z1770,(R Z5577 u117 117),Z1770,Z1770⟩,⟨(R u56 Z2672 56),Z6476,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3715,Z7069,Z3715,Z3715⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4868 u76 76) u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1968,Z5733,Z1968,Z1968⟩,⟨(R u121 Z2956 121),(R (R Z6720 u24 24) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3895 u76 76),(R Z7205 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u76 76),Z7222,(R u1 Z7 1)⟩,⟨Z909,(R Z4876 u76 76),Z909,Z909⟩,⟨Z1974,(R (R Z5754 u106 106) u107 107),Z1974,Z1974⟩,⟨(R u121 Z2961 121),(R Z6729 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,Z4248,(R Z7442 u24 24),Z267⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5199 u90 90) u107 107),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107),(R Z6002 u68 68),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107)⟩,⟨Z3319,(R (R Z6814 u44 44) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z456,(R Z4518 u107 107),Z7632,Z456⟩,⟨Z1582,(R (R Z5363 u90 90) u106 106),Z1582,Z1582⟩,⟨(R u57 Z2509 57),(R Z6240 u77 77),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,Z6895,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4774 u76 76) u106 106),Z7810,(R u7 Z716 7)⟩,⟨Z1790,(R (R Z5589 u100 100) u107 107),Z1790,Z1790⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6502 u24 24),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3733,Z7077,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4012 u76 76) u106 106),(R Z7268 u44 44),(R u65 Z28 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z4932,(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u71 Z2012 71),(R Z5789 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R Z6747 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4291 u90 90),(R Z7490 u24 24),(R u7 Z305 7)⟩,⟨(R u91 Z1368 91),(R Z5253 u100 100),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2347 u77 77),Z6044,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3359,(R (R Z6840 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨Z515,(R Z4583 u106 106),(R Z7703 u24 24),Z515⟩,⟨Z1644,(R (R Z5384 u90 90) u107 107),Z1644,Z1644⟩,⟨(R Z2586 u54 54),Z6296,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3589,(R Z6926 u77 77),Z3589,Z3589⟩⟩,⟨⟨Z771,(R (R Z4794 u76 76) u90 90),Z771,Z771⟩,⟨(R Z1839 u44 44),Z5627,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2745 u61 61),(R Z6565 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3778,(R Z7103 u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4066,(R Z7299 u77 77),(R u1 Z45 1)⟩,⟨Z1082,(R Z4982 u107 107),Z1082,Z1082⟩,⟨(R u56 Z2049 56),(R Z5833 u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3121,(R (R Z6767 u68 68) u77 77),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z335 7),Z4391,(R Z7528 u28 28),(R u7 Z335 7)⟩,⟨(R u91 Z1391 91),Z5292,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2431,Z6112,Z2431,Z2431⟩,⟨Z3420,(R Z6860 u68 68),Z3420,Z3420⟩⟩,⟨⟨Z615,(R Z4636 u117 117),(R Z7739 u28 28),Z615⟩,⟨(R u1 Z1677 1),(R Z5410 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2630,(R Z6364 u28 28),Z2630,Z2630⟩,⟨Z3641,Z6964,Z3641,Z3641⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4829 u76 76) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1902,(R (R (R Z5668 u100 100) u106 106) u117 117),Z1902,Z1902⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6628,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3831,Z7147,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4099,(R (R Z7357 u28 28) u77 77),(R u20 Z157 20)⟩,⟨Z1118,(R Z5021 u107 107),Z1118,Z1118⟩,⟨(R u57 Z2102 57),(R Z5957 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3209 126),(R Z6791 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4439,(R Z7588 u28 28),(R u1 Z398 1)⟩,⟨(R Z1499 u77 77),(R (R Z5342 u90 90) u106 106),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2488,Z6180,Z2488,Z2488⟩,⟨Z3454,(R (R Z6879 u44 44) u68 68),Z3454,Z3454⟩⟩,⟨⟨Z690,(R Z4734 u76 76),(R Z7760 u28 28),Z690⟩,⟨Z1735,(R Z5546 u106 106),Z1735,Z1735⟩,⟨Z2657,Z6424,Z2657,Z2657⟩,⟨Z3675,Z7048,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),(R Z4851 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,(R Z5710 u106 106),Z1954,Z1954⟩,⟨(R u57 Z2940 57),Z6685,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3876,(R Z7181 u77 77),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3988 u76 76) u90 90),(R Z7240 u24 24),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4883 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5761 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6734 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z287,(R Z4263 u90 90),(R Z7451 u28 28),Z287⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5223 u100 100),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2310,(R (R Z6014 u44 44) u68 68),Z2310,Z2310⟩,⟨Z3323,(R (R Z6819 u28 28) u68 68),Z3323,Z3323⟩⟩,⟨⟨Z464,(R Z4539 u117 117),(R Z7637 u24 24),Z464⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5368 u90 90),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R (R Z6256 u28 28) u77 77),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3522,Z6899,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R Z4778 u76 76),Z7817,(R u7 Z723 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5602,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6516 u24 24),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3739,(R Z7085 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4022 u76 76),Z7275,(R u65 Z32 65)⟩,⟨Z1038,(R Z4941 u90 90),Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z5796 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z6751 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4297 u90 90) u117 117),Z7500,(R u7 Z317 7)⟩,⟨(R u91 Z1373 91),(R Z5270 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2388 126),Z6056,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,(R (R (R Z6844 u28 28) u44 44) u68 68),Z3376,Z3376⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4594 u107 107),(R Z7709 u24 24),(R (R Z541 u76 76) u107 107)⟩,⟨Z1651,(R Z5390 u90 90),Z1651,Z1651⟩,⟨Z2599,(R Z6312 u28 28),Z2599,Z2599⟩,⟨Z3595,Z6932,Z3595,Z3595⟩⟩,⟨⟨Z777,(R Z4815 u76 76),Z777,Z777⟩,⟨Z1871,Z5633,Z1871,Z1871⟩,⟨(R (R Z2821 u117 117) u120 120),Z6580,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3801,(R (R Z7118 u24 24) u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R (R Z7309 u24 24) u77 77),(R u65 Z69 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4993 u100 100) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5878,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3195 126),(R (R Z6772 u68 68) u77 77),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4405 u117 117),Z7544,(R u7 Z341 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5303 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2451 u127 127),Z6124,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3427,(R (R Z6865 u44 44) u68 68),Z3427,Z3427⟩⟩,⟨⟨Z623,Z4667,(R (R Z7744 u28 28) u44 44),Z623⟩,⟨(R u65 Z1694 65),(R Z5512 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,Z6376,Z2640,Z2640⟩,⟨Z3647,(R Z6984 u24 24),Z3647,Z3647⟩⟩,⟨⟨Z811,(R Z4833 u76 76),Z811,Z811⟩,⟨(R Z1922 u117 117),(R (R Z5674 u100 100) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6638 u44 44),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3854,Z7153,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z163,(R Z4191 u90 90),(R Z7383 u77 77),Z163⟩,⟨Z1124,Z5030,Z1124,Z1124⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5962 u68 68),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u63 Z3230 63),(R (R Z6796 u28 28) u68 68),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4455 u117 117),(R Z7592 u28 28),(R u1 Z405 1)⟩,⟨(R u126 Z1541 126),(R Z5346 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2493,(R Z6196 u28 28),Z2493,Z2493⟩,⟨Z3469,(R Z6883 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z695,(R (R Z4739 u76 76) u100 100),(R (R Z7764 u28 28) u44 44),Z695⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5555 u107 107) u117 117),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2662,Z6448,Z2662,Z2662⟩,⟨Z3691,(R Z7055 u77 77),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1959,(R Z5717 u107 107),Z1959,Z1959⟩,⟨(R u57 Z2947 57),(R Z6700 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3880,(R Z7192 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3998 u76 76),(R Z7249 u28 28),(R u65 Z20 65)⟩,⟨(R Z943 u27 27),(R Z4892 u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1990 7),(R Z5769 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6739 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z292,(R (R Z4274 u90 90) u106 106),Z7469,Z292⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5235 u100 100),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6022 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3333,(R Z6826 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4559 u106 106),(R Z7650 u28 28),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1634,(R (R Z5374 u90 90) u106 106),Z1634,Z1634⟩,⟨(R u121 Z2547 121),(R Z6269 u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,Z6915,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4785 u76 76) u90 90),(R Z7828 u44 44),(R u71 Z740 71)⟩,⟨Z1822,(R Z5612 u106 106),Z1822,Z1822⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6532 u24 24),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3758,Z7092,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4041 u76 76),(R Z7283 u44 44),(R u1 Z37 1)⟩,⟨Z1047,(R Z4945 u90 90),Z1047,Z1047⟩,⟨Z2024,(R Z5809 u107 107),Z2024,Z2024⟩,⟨Z3105,(R Z6757 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z322 71),(R Z4308 u90 90),(R Z7514 u24 24),(R u71 Z322 71)⟩,⟨(R u91 Z1378 91),(R Z5277 u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2402,Z6072,Z2402,Z2402⟩,⟨Z3384,(R Z6848 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z557,(R (R Z4607 u107 107) u117 117),(R Z7716 u24 24),Z557⟩,⟨Z1655,(R Z5395 u90 90),Z1655,Z1655⟩,⟨Z2610,Z6328,Z2610,Z2610⟩,⟨Z3614,Z6939,Z3614,Z3614⟩⟩,⟨⟨Z783,(R Z4819 u76 76),Z783,Z783⟩,⟨Z1879,(R (R Z5654 u100 100) u107 107),Z1879,Z1879⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6596,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3808,(R Z7129 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z88,(R Z4084 u106 106),(R Z7325 u77 77),Z88⟩,⟨Z1106,Z5007,Z1106,Z1106⟩,⟨(R (R Z2081 u100 100) u120 120),Z5902,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3201 126),(R Z6780 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4415,Z7559,(R u71 Z364 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5329 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,Z6140,Z2463,Z2463⟩,⟨Z3437,(R Z6869 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z654,(R Z4680 u117 117),(R Z7748 u28 28),Z654⟩,⟨(R u65 Z1701 65),(R Z5524 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z6404,Z2645,Z2645⟩,⟨Z3656,(R Z6993 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4839 u76 76) u100 100) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1928,(R Z5680 u100 100),Z1928,Z1928⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),Z6652,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩,⟨Z3861,(R Z7159 u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4204,(R Z7412 u24 24),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,Z5037,Z1128,Z1128⟩,⟨Z2204,(R Z5976 u68 68),Z2204,Z2204⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6802 u44 44) u68 68),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4475 u100 100) u106 106),(R Z7596 u28 28),(R u65 Z427 65)⟩,⟨Z1553,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1553,Z1553⟩,⟨Z2499,Z6206,Z2499,Z2499⟩,⟨Z3475,Z6887,Z3475,Z3475⟩⟩,⟨⟨(R Z702 u77 77),(R Z4744 u76 76),Z7789,(R Z702 u77 77)⟩,⟨(R Z1763 u106 106),(R Z5562 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,Z6464,Z2666,Z2666⟩,⟨Z3710,(R (R Z7064 u44 44) u77 77),Z3710,Z3710⟩⟩,⟨⟨Z871,(R (R Z4863 u76 76) u106 106),Z871,Z871⟩,⟨Z1963,Z5726,Z1963,Z1963⟩,⟨(R u121 Z2953 121),(R Z6714 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3884,(R Z7198 u44 44),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4006 u76 76),(R Z7255 u28 28),(R u65 Z24 65)⟩,⟨(R u20 Z974 20),Z4924,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1996 7),(R Z5777 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z6743 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,(R (R Z4279 u90 90) u107 107),(R Z7479 u44 44),Z296⟩,⟨(R (R Z1310 u28 28) u30 30),Z5241,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2342,Z6030,Z2342,Z2342⟩,⟨Z3351,(R (R Z6832 u24 24) u68 68),Z3351,Z3351⟩⟩,⟨⟨Z494,(R Z4570 u106 106),(R (R Z7692 u24 24) u28 28),Z494⟩,⟨Z1640,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1640,Z1640⟩,⟨(R Z2581 u54 54),(R (R Z6280 u44 44) u77 77),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3566,(R (R Z6922 u28 28) u77 77),Z3566,Z3566⟩⟩,⟨⟨(R Z754 u77 77),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7843 u44 44),(R Z754 u77 77)⟩,⟨Z1830,(R Z5620 u107 107),Z1830,Z1830⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6544 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3763,(R Z7097 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4055,Z7290,(R u1 Z41 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z4950 u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u56 Z2042 56),(R Z5819 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3117,(R Z6761 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z329 71),Z4379,(R Z7520 u24 24),(R u71 Z329 71)⟩,⟨(R u91 Z1387 91),Z5285,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u63 Z2418 63),Z6092,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3390,(R Z6856 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z602,Z4627,(R (R Z7728 u24 24) u44 44),Z602⟩,⟨Z1659,(R Z5401 u90 90),Z1659,Z1659⟩,⟨Z2619,Z6348,Z2619,Z2619⟩,⟨Z3618,Z6959,Z3618,Z3618⟩⟩,⟨⟨Z798,(R Z4824 u76 76),Z798,Z798⟩,⟨Z1894,(R (R (R Z5663 u100 100) u106 106) u107 107),Z1894,Z1894⟩,⟨(R u63 Z2836 63),Z6612,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3827,(R (R Z7133 u28 28) u44 44),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,(R Z7338 u77 77),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,(R Z5015 u106 106),Z1113,Z1113⟩,⟨(R u57 Z2089 57),Z5934,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R Z6786 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4431 u106 106),(R (R Z7578 u24 24) u28 28),(R Z386 u68 68)⟩,⟨Z1495,(R Z5333 u90 90),Z1495,Z1495⟩,⟨Z2481,Z6160,Z2481,Z2481⟩,⟨Z3445,(R (R Z6874 u44 44) u68 68),Z3445,Z3445⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4702,(R Z7753 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,(R Z5538 u117 117),Z1723,Z1723⟩,⟨Z2649,(R Z6412 u28 28),Z2649,Z2649⟩,⟨Z3665,(R Z7042 u24 24),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4844 u76 76) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5689 u100 100) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2933 57),Z6664,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3868,(R Z7168 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4232,Z7420,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5194 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2212 u44 44),(R (R Z5990 u28 28) u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3306 126),(R (R Z6808 u28 28) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z444,(R Z4490 u100 100),Z7613,Z444⟩,⟨(R u63 Z1568 63),(R (R Z5357 u90 90) u100 100),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2503,Z6216,Z2503,Z2503⟩,⟨Z3505,(R Z6891 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),(R Z4749 u76 76),Z7803,(R u7 Z707 7)⟩,⟨Z1773,Z5579,Z1773,Z1773⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6484,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3716,(R Z7071 u24 24),Z3716,Z3716⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4869 u76 76) u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1969,(R Z5739 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2957 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3931,Z7207,Z3931,Z3931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3982 u76 76),Z7224,(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4877 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1975,(R (R Z5755 u106 106) u107 107),Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R Z6731 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R Z4258 u90 90),(R Z7445 u28 28),Z268⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5200 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6004 u68 68),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3320,(R Z6816 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z459,(R Z4519 u107 107),(R (R Z7633 u24 24) u28 28),Z459⟩,⟨(R u91 Z1591 91),(R Z5365 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2512 57),(R Z6244 u77 77),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3515,Z6896,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4775 u76 76) u107 107),(R Z7812 u44 44),(R u7 Z719 7)⟩,⟨Z1791,(R Z5593 u100 100),Z1791,Z1791⟩,⟨(R u20 Z2682 20),(R Z6504 u24 24),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3735,(R Z7078 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4014 u76 76) u107 107),Z7270,(R u65 Z29 65)⟩,⟨Z1023,(R Z4938 u90 90),Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R Z5790 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R (R Z6748 u68 68) u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4292 u90 90),(R Z7491 u28 28),(R u7 Z306 7)⟩,⟨(R u91 Z1369 91),(R (R Z5254 u100 100) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2377 126),Z6048,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,(R (R Z6841 u28 28) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R Z518 u27 27),(R Z4584 u106 106),(R Z7705 u24 24),(R Z518 u27 27)⟩,⟨Z1646,(R (R Z5385 u90 90) u107 107),Z1646,Z1646⟩,⟨Z2589,Z6300,Z2589,Z2589⟩,⟨Z3591,(R (R Z6928 u44 44) u77 77),Z3591,Z3591⟩⟩,⟨⟨Z773,(R (R (R Z4795 u76 76) u90 90) u117 117),Z773,Z773⟩,⟨(R Z1842 u44 44),(R Z5628 u117 117),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u126 Z2815 126),(R Z6568 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3780,Z7104,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4067,(R Z7300 u77 77),(R u65 Z66 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4985,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2052,Z5841,Z2052,Z2052⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6768 u24 24) u68 68) u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4392,(R Z7529 u28 28),(R u7 Z336 7)⟩,⟨(R u91 Z1392 91),Z5293,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6114,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3422,(R Z6861 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z618,Z4643,(R Z7741 u28 28),Z618⟩,⟨(R u1 Z1678 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2632,Z6368,Z2632,Z2632⟩,⟨Z3642,Z6965,Z3642,Z3642⟩⟩,⟨⟨(R Z807 u76 76),(R Z4830 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1919,(R (R Z5670 u100 100) u106 106),Z1919,Z1919⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6632,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3832,(R Z7148 u44 44),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4107 u117 117),(R Z7365 u77 77),(R u20 Z158 20)⟩,⟨Z1119,(R Z5022 u107 107),Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R Z5958 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3210 126),(R Z6793 u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4443,(R Z7589 u28 28),(R u1 Z401 1)⟩,⟨(R u126 Z1530 126),(R (R Z5343 u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2489,Z6184,Z2489,Z2489⟩,⟨Z3455,(R (R Z6880 u44 44) u68 68),Z3455,Z3455⟩⟩,⟨⟨Z691,(R (R Z4735 u76 76) u90 90),(R Z7761 u28 28),Z691⟩,⟨Z1736,(R Z5551 u107 107),Z1736,Z1736⟩,⟨Z2658,Z6428,Z2658,Z2658⟩,⟨Z3677,(R Z7049 u44 44),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),(R Z4853 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1955,(R Z5711 u106 106),Z1955,Z1955⟩,⟨(R u57 Z2941 57),Z6688,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3877,(R Z7183 u77 77),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3994 u76 76),(R Z7243 u24 24),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z4884 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1984 7),(R Z5762 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6735 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z288,(R Z4264 u90 90),Z7454,Z288⟩,⟨Z1235,(R Z5225 u106 106),Z1235,Z1235⟩,⟨Z2313,(R (R Z6016 u44 44) u68 68),Z2313,Z2313⟩,⟨Z3325,(R Z6821 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4547,(R (R Z7639 u24 24) u44 44),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5369 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6260 u77 77),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,Z6900,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R Z4779 u76 76),(R Z7823 u44 44),(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),(R Z5604 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2694,(R Z6524 u24 24),Z2694,Z2694⟩,⟨Z3741,Z7088,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4026 u76 76),Z7276,(R u65 Z33 65)⟩,⟨Z1041,(R (R Z4942 u90 90) u106 106),Z1041,Z1041⟩,⟨(R u71 Z2021 71),(R Z5802 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z6753 u24 24) u68 68),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4299 u90 90) u117 117),(R Z7501 u24 24),(R u71 Z318 71)⟩,⟨(R u91 Z1375 91),(R Z5272 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2390 126),(R Z6060 u24 24),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3378,(R (R Z6845 u28 28) u68 68),Z3378,Z3378⟩⟩,⟨⟨Z547,(R Z4595 u107 107),(R Z7713 u24 24),Z547⟩,⟨Z1652,(R Z5391 u90 90),Z1652,Z1652⟩,⟨Z2602,Z6316,Z2602,Z2602⟩,⟨Z3596,(R Z6935 u24 24),Z3596,Z3596⟩⟩,⟨⟨Z779,(R (R Z4816 u76 76) u106 106),Z779,Z779⟩,⟨Z1873,Z5645,Z1873,Z1873⟩,⟨Z2825,Z6584,Z2825,Z2825⟩,⟨Z3803,(R Z7121 u24 24),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4079,(R Z7320 u77 77),(R u65 Z70 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z4997 u100 100),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R Z2078 u100 100),Z5886,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3197 126),(R (R Z6774 u68 68) u77 77),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4407 u117 117),(R Z7548 u44 44),(R u7 Z343 7)⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6132 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3430,(R Z6866 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z625,Z4668,(R Z7745 u28 28),Z625⟩,⟨(R u65 Z1695 65),(R Z5521 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z6380,Z2642,Z2642⟩,⟨Z3649,(R Z6985 u24 24),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4834 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u117 117),(R (R Z5675 u100 100) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6640 u44 44),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3858,(R Z7154 u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z194,Z4199,(R Z7390 u77 77),Z194⟩,⟨Z1125,Z5031,Z1125,Z1125⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5964 u68 68),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u63 Z3231 63),(R Z6797 u68 68),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4463,(R (R Z7593 u28 28) u44 44),(R u65 Z415 65)⟩,⟨(R u126 Z1542 126),(R Z5347 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2495,Z6200,Z2495,Z2495⟩,⟨Z3470,Z6884,Z3470,Z3470⟩⟩,⟨⟨(R Z699 u77 77),(R (R Z4741 u76 76) u106 106),Z7771,(R Z699 u77 77)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5559,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2663,(R Z6452 u24 24),Z2663,Z2663⟩,⟨Z3696,(R (R Z7058 u28 28) u77 77),Z3696,Z3696⟩⟩,⟨⟨Z859,(R (R Z4860 u76 76) u106 106),Z859,Z859⟩,⟨Z1960,(R Z5720 u107 107),Z1960,Z1960⟩,⟨(R (R u57 Z2948 57) u61 61),Z6705,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3881,Z7194,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4000 u76 76),(R Z7250 u28 28),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R Z4896 u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1992 7),(R (R Z5770 u106 106) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6740 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z293,(R (R Z4275 u90 90) u106 106),(R Z7470 u44 44),Z293⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5237 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6024 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3335,(R Z6827 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4562 u106 106),(R (R Z7688 u24 24) u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨Z1635,(R (R Z5375 u90 90) u106 106),Z1635,Z1635⟩,⟨(R u121 Z2548 121),(R Z6272 u77 77),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,(R Z6918 u77 77),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z7829 u44 44),(R u71 Z748 71)⟩,⟨Z1824,(R Z5615 u106 106),Z1824,Z1824⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6536 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3759,Z7093,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4042 u76 76),Z7285,(R u1 Z38 1)⟩,⟨Z1049,(R Z4946 u90 90),Z1049,Z1049⟩,⟨Z2030,(R (R Z5812 u107 107) u117 117),Z2030,Z2030⟩,⟨Z3107,(R Z6758 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z324 71),Z4371,(R Z7515 u24 24),(R u71 Z324 71)⟩,⟨(R u91 Z1379 91),(R Z5279 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u63 Z2404 63),Z6076,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3385,(R Z6851 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4614 u107 107),(R (R Z7723 u24 24) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1656,(R Z5397 u90 90),Z1656,Z1656⟩,⟨Z2611,Z6329,Z2611,Z2611⟩,⟨Z3615,(R Z6942 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z787,(R Z4820 u76 76),Z787,Z787⟩,⟨Z1885,(R Z5655 u100 100),Z1885,Z1885⟩,⟨(R u56 Z2832 56),Z6600,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3809,(R Z7130 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4086 u107 107),(R Z7326 u77 77),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5012 u106 106) u107 107),Z1108,Z1108⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5910 u24 24),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3202 126),(R (R Z6782 u24 24) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4416,Z7566,(R u71 Z368 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5330 u90 90) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6142,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3439,(R (R Z6870 u44 44) u68 68),Z3439,Z3439⟩⟩,⟨⟨Z657,Z4686,(R Z7749 u28 28),Z657⟩,⟨(R u65 Z1703 65),(R Z5527 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z6408 u24 24),Z2646,Z2646⟩,⟨Z3658,(R Z6994 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1931,(R Z5682 u100 100),Z1931,Z1931⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z6653,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,⟨Z3862,(R Z7163 u44 44),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4206 u100 100),(R Z7413 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5047 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z5980 u68 68),Z2207,Z2207⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6804 u68 68),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4478 u100 100) u107 107),Z7605,(R u65 Z428 65)⟩,⟨Z1555,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1555,Z1555⟩,⟨Z2500,Z6208,Z2500,Z2500⟩,⟨Z3500,Z6888,Z3500,Z3500⟩⟩,⟨⟨(R Z703 u77 77),(R Z4745 u76 76),Z7798,(R Z703 u77 77)⟩,⟨(R (R Z1764 u100 100) u106 106),Z5564,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u56 Z2667 56),Z6468,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3712,(R Z7066 u77 77),Z3712,Z3712⟩⟩,⟨⟨Z873,(R (R (R Z4864 u76 76) u106 106) u117 117),Z873,Z873⟩,⟨Z1965,Z5727,Z1965,Z1965⟩,⟨(R u121 Z2954 121),(R (R Z6715 u68 68) u77 77),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3885,Z7200,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4007 u76 76),(R Z7261 u44 44),(R u65 Z25 65)⟩,⟨(R u20 Z980 20),(R Z4927 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1997 7),(R (R Z5779 u106 106) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R (R Z6744 u44 44) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z297,(R Z4283 u90 90),(R Z7483 u44 44),Z297⟩,⟨(R (R Z1311 u28 28) u30 30),Z5242,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2344 u77 77),Z6032,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3352,(R (R Z6834 u24 24) u68 68),Z3352,Z3352⟩⟩,⟨⟨Z497,(R Z4571 u106 106),(R (R (R Z7693 u24 24) u28 28) u44 44),Z497⟩,⟨Z1641,(R (R Z5380 u90 90) u106 106),Z1641,Z1641⟩,⟨(R Z2582 u54 54),(R Z6284 u77 77),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3568,(R Z6923 u77 77),Z3568,Z3568⟩⟩,⟨⟨Z758,(R (R Z4791 u76 76) u90 90),(R Z7844 u44 44),Z758⟩,⟨Z1831,(R (R Z5621 u107 107) u117 117),Z1831,Z1831⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6548 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3764,Z7100,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4058 u90 90),(R Z7293 u77 77),(R u1 Z42 1)⟩,⟨(R Z1074 u117 117),(R Z4967 u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 Z2044 56),Z5821,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3118,(R Z6762 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z331 71),Z4380,(R Z7523 u28 28),(R u71 Z331 71)⟩,⟨(R u91 Z1388 91),Z5286,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u63 Z2420 63),Z6100,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3412,(R Z6857 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z605,Z4630,(R (R Z7729 u24 24) u44 44),Z605⟩,⟨(R u1 Z1663 1),(R Z5403 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6352,Z2620,Z2620⟩,⟨Z3619,(R Z6960 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z799,(R (R Z4826 u76 76) u100 100),Z799,Z799⟩,⟨Z1895,(R (R Z5665 u100 100) u106 106),Z1895,Z1895⟩,⟨Z2838,(R Z6614 u44 44),Z2838,Z2838⟩,⟨Z3828,(R Z7134 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R (R Z7348 u24 24) u77 77),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5016 u106 106),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z5942,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R Z6788 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,(R Z4433 u107 107),(R Z7581 u24 24),Z387⟩,⟨(R Z1496 u77 77),(R (R Z5336 u90 90) u117 117),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2482,Z6168,Z2482,Z2482⟩,⟨Z3446,(R Z6875 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4704,(R Z7754 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1724,(R (R Z5542 u106 106) u107 107),Z1724,Z1724⟩,⟨Z2651,Z6416,Z2651,Z2651⟩,⟨Z3666,(R Z7043 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,(R Z5696 u100 100),Z1951,Z1951⟩,⟨(R u57 Z2935 57),Z6672,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3873,(R Z7169 u44 44),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z247,Z4236,(R Z7436 u24 24),Z247⟩,⟨(R u7 Z1148 7),(R Z5195 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R Z5992 u28 28) u68 68),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6809 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z451,(R Z4491 u100 100),(R Z7614 u44 44),Z451⟩,⟨(R u63 Z1569 63),(R (R Z5358 u90 90) u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2504,Z6224,Z2504,Z2504⟩,⟨Z3508,Z6892,Z3508,Z3508⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4768 u76 76) u90 90),Z7806,(R u7 Z710 7)⟩,⟨Z1779,(R Z5582 u117 117),Z1779,Z1779⟩,⟨(R u20 Z2676 20),Z6492,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3718,(R Z7072 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z882,(R (R Z4871 u76 76) u107 107),Z882,Z882⟩,⟨Z1971,Z5745,Z1971,Z1971⟩,⟨(R u121 Z2958 121),(R Z6723 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3939 u107 107),Z7210,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35024 ok35024)
