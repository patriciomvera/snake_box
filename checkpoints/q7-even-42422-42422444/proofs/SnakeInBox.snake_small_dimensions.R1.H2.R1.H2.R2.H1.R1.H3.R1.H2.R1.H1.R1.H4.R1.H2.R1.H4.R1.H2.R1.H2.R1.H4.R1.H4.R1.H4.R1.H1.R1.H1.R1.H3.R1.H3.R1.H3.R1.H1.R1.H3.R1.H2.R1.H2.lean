import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s23286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412616101106624823320) (lf 57349) (lf 57349)) (node (lf 12416589989) (lf 136347495530554) (lf 12416589989) (lf 12416589989)) (node (lf 132506252353737) (lf 828750302432985110) (lf 132506252353737) (lf 132506252353737)) (lf 3252619)) (node (node (lf 9961593105863934033926) (lf 9150485866255372320796) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3691405347) (lf 1117002666804412488) (lf 3691405347) (lf 3691405347)) (node (lf 122060489244826) (lf 7674701308757696561188) (lf 122060489244826) (lf 122060489244826)) (lf 3359031)) (node (node (lf 18143619768341) (lf 1035922479140995116) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 1103464381473275916) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808365607) (lf 122058944790596) (lf 61029808365607) (lf 61029808365607)) (lf 3424633)) (node (node (lf 10805813401) (lf 100060658876470) (lf 10805813401) (lf 10805813401)) (node (lf 125907571875973) (lf 6272631650169745866760) (lf 125907571875973) (lf 125907571875973)) (lf 1666396739890462770) (lf 1035945568885194759))) (node (node (node (lf 872488965) (lf 8412724187497681911832) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 1080989262411497530) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 891813891356016662) (lf 14430134467) (lf 14430134467)) (lf 3162383)) (node (node (lf 5570224147) (lf 8855401011470265925660) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740181) (lf 1008926169741606988) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510338135) (lf 114360350015526) (lf 6510338135) (lf 6510338135)) (lf 3547567)) (node (node (lf 10268876937) (lf 8043600170231632674868) (lf 10268876937) (lf 10268876937)) (node (lf 4362592311) (lf 1103473178908606496) (lf 4362592311) (lf 4362592311)) (lf 1108016365720617126) (lf 83568521052171)) (node (node (lf 3422904355) (lf 8855301946572114755638) (lf 3422904355) (lf 3422904355)) (node (lf 127008023044291) (lf 891813890416492552) (lf 127008023044291) (lf 127008023044291)) (lf 991351) (lf 8412417942723020161048))) (node (node (node (lf 13221601413) (lf 8043591149838238384156) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1116998268757835840) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134471) (lf 7453223284083444187168) (lf 14430134471) (lf 14430134471)) (lf 3277083)) (node (node (lf 46731190542357) (lf 8486322023603420708908) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 1080981565829988436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17248821471) (lf 999900284157935664) (lf 17248821471) (lf 17248821471)) (lf 3539285)) (node (node (lf 2214830107) (lf 8486367063997741006900) (lf 2214830107) (lf 2214830107)) (node (lf 106115557171377) (lf 16443113520) (lf 106115557171377) (lf 106115557171377)) (lf 15906676909) (lf 98961147199495)) (node (node (lf 10773132750418740527108) (lf 1080963973643927606) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512069) (lf 828752500785184780) (lf 13490512069) (lf 13490512069)) (lf 1117028512710705334) (lf 810731499703140376))) (node (node (node (lf 13490135177) (lf 981870486714007580) (lf 13490135177) (lf 13490135177)) (node (lf 62125695672337) (lf 9150620994035402981440) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101141145) (lf 114359947362336) (lf 15101141145) (lf 15101141145)) (lf 3195179)) (node (node (lf 810733704834072708) (lf 8412580083304722071596) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107974297) (lf 1117024657037197396) (lf 101717107974297) (lf 101717107974297)) (node (lf 15504007363) (lf 1071961177267748926) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 1319063) (lf 981883680853753908) (lf 1319063) (lf 1319063)) (node (lf 14161584323) (lf 6051207670890045292552) (lf 14161584323) (lf 14161584323)) (lf 141303419363505) (lf 131948912001035)) (node (node (lf 56628540137507) (lf 1008911876090232890) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465223) (lf 108861046964236) (lf 5436465223) (lf 5436465223)) (lf 210014640652382) (lf 8855256894083166552088)))) (node (node (node (node (lf 286727) (lf 1008889885857775640) (lf 286727) (lf 286727)) (node (lf 101166882275492) (lf 126450682986554) (lf 101166882275492) (lf 101166882275492)) (node (lf 16107962577) (lf 7010501420816051503126) (lf 16107962577) (lf 16107962577)) (lf 3482023)) (node (node (lf 5435957261) (lf 1026906483658948636) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 8486484168583169130568) (lf 12148170915) (lf 12148170915)) (node (lf 745557) (lf 108862657576996) (lf 745557) (lf 745557)) (lf 3522871)) (node (node (lf 1261025489527685140) (lf 8412679162496524402732) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1414162721943142426) (lf 16442818572) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400242012121219110) (lf 8191291228506517274698) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539321)) (node (node (lf 15101075617) (lf 1008906378532044854) (lf 15101075617) (lf 15101075617)) (node (lf 1026930679425286276) (lf 7674584199774221926408) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2007219) (lf 1117015860944044039))) (node (node (node (lf 1409392645) (lf 6641602571436743295004) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 900825483691229248) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 981902380672499858) (lf 107762206408726) (lf 981902380672499858) (lf 981902380672499858)) (lf 3293455)) (node (node (lf 10403094675) (lf 7379508371979579588652) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1117012562409111628) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376054863) (lf 7674638261661448142890) (lf 6376054863) (lf 6376054863)) (lf 3293511)) (node (node (lf 12416458905) (lf 9150404814656219037748) (lf 12416458905) (lf 12416458905)) (node (lf 12953575607) (lf 16442982432) (lf 12953575607) (lf 12953575607)) (lf 16040878251) (lf 85767544340491)) (node (node (lf 12013854883) (lf 100061195894838) (lf 12013854883) (lf 12013854883)) (node (lf 126458200129735) (lf 107761266884616) (lf 126458200129735) (lf 126458200129735)) (lf 974951) (lf 6641602569237720039448))) (node (node (node (lf 7231862348606289805445) (lf 9150395794262824747036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 1026926274868314176) (lf 7449485359) (lf 7449485359)) (node (lf 16577650887) (lf 7453250305681208459296) (lf 16577650887) (lf 16577650887)) (lf 3244321)) (node (node (lf 46732801122309) (lf 900814488306401324) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107957911) (lf 1035947767908483156) (lf 101717107957911) (lf 101717107957911)) (node (lf 17248821409) (lf 7674701315354766327856) (lf 17248821409) (lf 17248821409)) (lf 3490135)) (node (node (lf 2214830101) (lf 8043681235024925491252) (lf 2214830101) (lf 2214830101)) (node (lf 7121298999747529801888) (lf 16443277380) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7584210991) (lf 1026919677798285319)) (node (node (lf 12148056227) (lf 8412724203990356328502) (lf 12148056227) (lf 12148056227)) (node (lf 14027399365) (lf 7010528436916257636364) (lf 14027399365) (lf 14027399365)) (lf 25233924214) (lf 7896017195049270280216))) (node (node (node (lf 352267) (lf 7379562406379015110684) (lf 352267) (lf 352267)) (node (lf 11216124835161333678096) (lf 981894675969966152) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123159665246360) (lf 828755800930730020) (lf 123159665246360) (lf 123159665246360)) (lf 3391789)) (node (node (lf 10256632912558071889926) (lf 900814489111822380) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639129) (lf 9150666042126304673878) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 13289062470) (lf 1876069) (lf 1876069)) (lf 3408241)) (node (node (lf 1564827) (lf 1080962874132299828) (lf 1564827) (lf 1564827)) (node (lf 15235342531) (lf 7453160220494521352200) (lf 15235342531) (lf 15235342531)) (lf 1153054011731837136) (lf 5637767179)) (node (node (lf 10847144912193109417990) (lf 1116998268757737530) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989323) (lf 87970862596116) (lf 6375989323) (lf 6375989323)) (lf 17249018097) (lf 83568521330712)))) (node (node (node (node (lf 1204357) (lf 963853888913047576) (lf 1204357) (lf 1204357)) (node (lf 101166882259080) (lf 1035945568885194810) (lf 101166882259080) (lf 101166882259080)) (node (lf 6107603027) (lf 91269531746326) (lf 6107603027) (lf 6107603027)) (lf 3178761)) (node (node (lf 3288604689) (lf 963856087936303132) (lf 3288604689) (lf 3288604689)) (node (lf 819754100241744018) (lf 123151745450060) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794701) (lf 114360215797796) (lf 794701) (lf 794701)) (lf 3522875)) (node (node (lf 101715094462613) (lf 8412724198492798189612) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559197) (lf 134702523645972) (lf 12953559197) (lf 12953559197)) (lf 135805726941383) (lf 3359103)) (node (node (lf 123708011454617) (lf 1116992771199549494) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687899719) (lf 7231889363602151653384) (lf 56630687899719) (lf 56630687899719)) (lf 1859795) (lf 6346382606463792283672))) (node (node (node (lf 4630683653) (lf 774704903452196892) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 8265042170506912530496) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 7453223280784909303834) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211543)) (node (node (lf 14161207443) (lf 8043591158634331406380) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1117015860944044108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321431) (lf 7231979454286396899370) (lf 15101321431) (lf 15101321431)) (lf 3490121)) (node (node (lf 10404224881745549475850) (lf 98961684119604) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 175926223028272) (lf 1103486373450989606) (lf 175926223028272) (lf 175926223028272)) (lf 130857723052202) (lf 94563100622859)) (node (node (lf 8338730055520019054755) (lf 1035927976699068470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 122054918258696) (lf 40136939708425) (lf 40136939708425)) (lf 7986798647) (lf 774702703892070424))) (node (node (node (lf 581639) (lf 819740899189112860) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 8265123235300205346880) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 855785095008075808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309861)) (node (node (lf 99516071190675) (lf 981879282807029804) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 1035951066443415636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778806339) (lf 107763951239216) (lf 6778806339) (lf 6778806339)) (lf 3514795)) (node (node (lf 86322065875085) (lf 98961684267060) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933327044768) (lf 16443490398) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16175194343) (lf 1080963973643681799)) (node (node (lf 11611185285) (lf 8855464076158700388406) (lf 11611185285) (lf 11611185285)) (node (lf 14698504387) (lf 7674638245168773726220) (lf 14698504387) (lf 14698504387)) (lf 2105589) (lf 9150395792063801491480))) (node (node (node (lf 81000833945388945089052676) (lf 8043645193033766928412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174817457) (lf 1080973869248512072) (lf 16174817457) (lf 16174817457)) (node (lf 1794139) (lf 828759099465662500) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 100615582834835) (lf 963864884029259820) (lf 100615582834835) (lf 100615582834835)) (node (lf 136902151184565) (lf 9150621011627589025888) (lf 136902151184565) (lf 136902151184565)) (node (lf 1603336999258325028) (lf 107764890763326) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 1827007) (lf 8412697181293080428596) (lf 1827007) (lf 1827007)) (node (lf 1613893) (lf 7453178234893030866952) (lf 1613893) (lf 1613893)) (lf 1153054011731607728) (lf 136347495530507)) (node (node (lf 15503646887) (lf 1035937872303685690) (lf 15503646887) (lf 15503646887)) (node (lf 1712209) (lf 7674638249566820237332) (lf 1712209) (lf 1712209)) (lf 17248952513) (lf 864774696439644184)))) (node (node (node (node (lf 1597587) (lf 1080947480969510936) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 1080983764853276730) (lf 11611234467) (lf 11611234467)) (node (lf 5839151171) (lf 7453277321781414592534) (lf 5839151171) (lf 5839151171)) (lf 3326217)) (node (node (lf 1812111379) (lf 1035913683047972892) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 136347495596108) (lf 169328347856916) (lf 169328347856916)) (node (lf 630813) (lf 12349390886) (lf 630813) (lf 630813)) (lf 3408193)) (node (node (lf 12416393367) (lf 7084369478396991160372) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 1103473178237517846) (lf 1564735) (lf 1564735)) (lf 1108016365720846534) (lf 3473791)) (node (node (lf 6644080675) (lf 7896071254737473241142) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768226848774) (lf 7231916385199915925512) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2040053) (lf 7379400274593406222360))) (node (node (node (lf 11074084997) (lf 7379508363183486566428) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 1008911876090331200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641372183) (lf 882806692369694746) (lf 52232641372183) (lf 52232641372183)) (lf 3408153)) (node (node (lf 29138736029715) (lf 7379517379178834346028) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638307581975) (lf 1080990361923141708) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338081) (lf 8191264189316566958122) (lf 6510338081) (lf 6510338081)) (lf 3342673)) (node (node (lf 14698111123) (lf 864790089602433076) (lf 14698111123) (lf 14698111123)) (node (lf 106115691389105) (lf 16443031590) (lf 106115691389105) (lf 106115691389105)) (lf 1941733) (lf 1008900880973791243)) (node (node (lf 29140078338053) (lf 981884780365381686) (lf 29140078338053) (lf 29140078338053)) (node (lf 1477220814650114056) (lf 6272568601973985820684) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 16712130743) (lf 8486276976612030644248))) (node (node (node (lf 79791760533807327459983364) (lf 864776894657544220) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62125695688749) (lf 9150593972437638709312) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711868617) (lf 999900283084193824) (lf 16711868617) (lf 16711868617)) (lf 3260711)) (node (node (lf 99516339626117) (lf 7379562415175108132908) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 1080989262411497556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876195) (lf 882809992917844030) (lf 1876195) (lf 1876195)) (lf 3457381)) (node (node (lf 846764701413228684) (lf 1035926877187440692) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5570601027) (lf 6493884492663606050824) (lf 5570601027) (lf 5570601027)) (lf 202317723713616) (lf 5637619723)) (node (node (lf 15369281669) (lf 900825483422728250) (lf 15369281669) (lf 15369281669)) (node (lf 5436448837) (lf 891813890684928012) (lf 5436448837) (lf 5436448837)) (lf 2007229) (lf 819738700165857304))) (node (node (node (lf 10470137988) (lf 900805693018800156) (lf 10470137988) (lf 10470137988)) (node (lf 3959857203) (lf 1008916274136907848) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 855785095276511268) (lf 52232909840411) (lf 52232909840411)) (lf 3424565)) (node (node (lf 118209782145171) (lf 1116987273641558060) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526425) (lf 1103472077786349576) (lf 12953526425) (lf 12953526425)) (node (lf 1099004218327990436) (lf 122058542137406) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539315)) (node (node (lf 35736342700049) (lf 8855464075059188760628) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042054213) (lf 828750301493461000) (lf 55531042054213) (lf 55531042054213)) (lf 974899) (lf 125351037141003)) (node (node (lf 11208532105) (lf 123151745384506) (lf 11208532105) (lf 11208532105)) (node (lf 62127843418129) (lf 7231979442191768993812) (lf 62127843418129) (lf 62127843418129)) (lf 3187075) (lf 8855301930079440338968))))) (node (node (node (node (node (lf 155653) (lf 8486403077401597247512) (lf 155653) (lf 155653)) (node (lf 11879620745) (lf 119852807913530) (lf 11879620745) (lf 11879620745)) (node (lf 131956429430984) (lf 87970996813846) (lf 131956429430984) (lf 131956429430984)) (lf 3260675)) (node (node (lf 1140957193) (lf 85767544733724) (lf 1140957193) (lf 1140957193)) (node (lf 3959840803) (lf 8043744296414825070664) (lf 3959840803) (lf 3959840803)) (node (lf 122060489179290) (lf 104464611000356) (lf 122060489179290) (lf 122060489179290)) (lf 3408183)) (node (node (lf 13745439023113) (lf 1080958476085788716) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629418) (lf 1103473177566429196) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 56631493189671) (lf 130855037943876) (lf 56631493189671) (lf 56631493189671)) (lf 3449251)) (node (node (lf 12953329821) (lf 100061195747382) (lf 12953329821) (lf 12953329821)) (node (lf 125357748953282) (lf 6493992579054663139336) (lf 125357748953282) (lf 125357748953282)) (lf 2023669) (lf 1026940568519524359))) (node (node (node (lf 1409359877) (lf 8486529178191163850776) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1117018059967332410) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 12349259798) (lf 14430134419) (lf 14430134419)) (lf 3211535)) (node (node (lf 3422773267) (lf 8265123215508996046876) (lf 3422773267) (lf 3422773267)) (node (lf 99517816152213) (lf 1026940568519524428) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338127) (lf 122056931524646) (lf 6510338127) (lf 6510338127)) (lf 3178821)) (node (node (lf 12416393365) (lf 8412535051706494795828) (lf 12416393365) (lf 12416393365)) (node (lf 4228341815) (lf 134702523744288) (lf 4228341815) (lf 4228341815)) (lf 16040960227) (lf 1026904284635267079)) (node (node (lf 11208532131) (lf 9150449851752004452406) (lf 11208532131) (lf 11208532131)) (node (lf 117661167575234) (lf 12349145096) (lf 117661167575234) (lf 117661167575234)) (lf 8121147495) (lf 8486204919017992585240))) (node (node (node (lf 11074183301) (lf 8412526031313100505116) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 963875879145603136) (lf 3288719403) (lf 3288719403)) (node (lf 14430134423) (lf 8191093047033168429088) (lf 14430134423) (lf 14430134423)) (lf 3293467)) (node (node (lf 29138736029701) (lf 8855256905078282829868) (lf 29138736029701) (lf 29138736029701)) (node (lf 11437512780695877238806) (lf 1117010363385823316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321377) (lf 12349472816) (lf 15101321377) (lf 15101321377)) (lf 3359063)) (node (node (lf 1946378261) (lf 8855301945472603127860) (lf 1946378261) (lf 1946378261)) (node (lf 106115288670369) (lf 134702926594110) (lf 106115288670369) (lf 106115288670369)) (lf 1957999) (lf 98961147199499)) (node (node (lf 10773348923200854310916) (lf 1116992771199762486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399367) (lf 90169349013516) (lf 14027399367) (lf 14027399367)) (lf 2039929) (lf 7379508360984463310872))) (node (node (node (lf 109961364447364) (lf 1008892084880883740) (lf 109961364447364) (lf 109961364447364)) (node (lf 62126769446929) (lf 9150666030031676768320) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711950489) (lf 130852622024736) (lf 16711950489) (lf 16711950489)) (lf 3244331)) (node (node (lf 810733705035423876) (lf 8486367059599694495788) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12953526455) (lf 8412697199984778100822) (lf 12953526455) (lf 12953526455)) (node (lf 15504007331) (lf 891820490707484740) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 1564833) (lf 1008905279020630068) (lf 1564833) (lf 1564833)) (node (lf 15235326147) (lf 6272568599774962565128) (lf 15235326147) (lf 15235326147)) (lf 132507191877809) (lf 105558753935367)) (node (node (lf 56628540203047) (lf 1026926274868150330) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 828744804740546580) (lf 6376005711) (lf 6376005711)) (lf 210014640652350) (lf 864774695634288664)))) (node (node (node (node (lf 286739) (lf 1026904284635693080) (lf 286739) (lf 286739)) (node (lf 96768164659336) (lf 131948912214074) (lf 96768164659336) (lf 96768164659336)) (node (lf 131956429430984) (lf 7453223278585886048278) (lf 131956429430984) (lf 131956429430984)) (lf 3514795)) (node (node (lf 2214731785) (lf 1035913683047907356) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 9150611991234194735176) (lf 12148170899) (lf 12148170899)) (node (lf 745549) (lf 7674755351953225105444) (lf 745549) (lf 745549)) (lf 3359035)) (node (node (lf 1261021641035644936) (lf 8855401020266358947884) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11584834533905444192282) (lf 1103464382010146836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 13208400238163494748198) (lf 114362765934666) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3187075)) (node (node (lf 106113677893785) (lf 1026920777309962294) (lf 106113677893785) (lf 106113677893785)) (node (lf 125357547602052) (lf 8191093033839028895752) (lf 125357547602052) (lf 125357547602052)) (lf 2023651) (lf 1117015860944044043))) (node (node (node (lf 2483134469) (lf 6715389547731715719196) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 900825484228100160) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933445) (lf 108861718052886) (lf 5704933445) (lf 5704933445)) (lf 3326223)) (node (node (lf 12013707411) (lf 810742496027377708) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1026943867054456908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12913153249393756520526) (lf 96768432144426) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3342663)) (node (node (lf 12416393353) (lf 864790088797077556) (lf 12416393353) (lf 12416393353)) (node (lf 12886466742) (lf 134702523777060) (lf 12886466742) (lf 12886466742)) (lf 16040681643) (lf 819749693805658119)) (node (node (lf 15235080355) (lf 981884780365316150) (lf 15235080355) (lf 15235080355)) (node (lf 126458200121538) (lf 108860778528776) (lf 126458200121538) (lf 126458200121538)) (lf 974935) (lf 6715389545532692463640))) (node (node (node (lf 73735) (lf 819740897981153308) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 1035933474257272896) (lf 3154468903) (lf 3154468903)) (node (lf 14430036119) (lf 828759099197227040) (lf 14430036119) (lf 14430036119)) (lf 3277089)) (node (node (lf 83418980732527781374738436) (lf 94563100737580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091751) (lf 1080983764853276756) (lf 105015777091751) (lf 105015777091751)) (node (lf 1153045214564843680) (lf 104465416306736) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211615)) (node (node (lf 2214830093) (lf 8265042163909842763828) (lf 2214830093) (lf 2214830093)) (node (lf 9445602264933595545776) (lf 16443293766) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449927759) (lf 100061195714571)) (node (node (lf 15369281699) (lf 8855446061760190873654) (lf 15369281699) (lf 15369281699)) (node (lf 13490495625) (lf 93467883945996) (lf 13490495625) (lf 13490495625)) (lf 3080313) (lf 8412526029114077249560))) (node (node (node (lf 614411) (lf 864776895462899740) (lf 614411) (lf 614411)) (node (lf 12953460909) (lf 1008916274136842312) (lf 12953460909) (lf 12953460909)) (node (lf 136354475983000) (lf 7010528450110397169700) (lf 136354475983000) (lf 136354475983000)) (lf 3440941)) (node (node (lf 10256777027746147745798) (lf 8043681230626878980140) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622839) (lf 8412724223781565628506) (lf 16711622839) (lf 16711622839)) (node (lf 55531981545509) (lf 13960151120) (lf 55531981545509) (lf 55531981545509)) (lf 3441009)) (node (node (lf 1826971) (lf 1116991671688134708) (lf 1826971) (lf 1826971)) (node (lf 14161633475) (lf 7674521149379438624776) (lf 14161633475) (lf 14161633475)) (lf 1153054011731837104) (lf 126450682920971)) (node (node (lf 88859811120685952352403462) (lf 109956263641146) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 6493992585651732906004) (lf 6375989319) (lf 6375989319)) (lf 17249018081) (lf 981868287690752024)))) (node (node (node (node (lf 1335429) (lf 981868287690965016) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1080981565829988410) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 6494019608349008805910) (lf 5704933443) (lf 5704933443)) (lf 3211529)) (node (node (lf 5436088337) (lf 981870486714220572) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 125351037141068) (lf 1482805) (lf 1482805)) (node (lf 794653) (lf 122056797306916) (lf 794653) (lf 794653)) (lf 3277119)) (node (node (lf 10268893333) (lf 9150611975841031946284) (lf 10268893333) (lf 10268893333)) (node (lf 12685058221) (lf 1103486372243030036) (lf 12685058221) (lf 12685058221)) (lf 135805726941351) (lf 3383707)) (node (node (lf 1008911880453062808) (lf 7379562420672666271798) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 56630687948871) (lf 7453250292487068925960) (lf 56630687948871) (lf 56630687948871)) (lf 1859763) (lf 6715317487938654404632))) (node (node (node (lf 4630814725) (lf 8043555121041219354652) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 105558754033728) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761367) (lf 7453250302382673575962) (lf 1761367) (lf 1761367)) (lf 3227927)) (node (node (lf 12013756563) (lf 9150395803058917769260) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 1035953265466703948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967070935) (lf 7674701312056231444522) (lf 14967070935) (lf 14967070935)) (lf 3539273)) (node (node (lf 10404368996933625331722) (lf 981883680853540916) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 175926223028256) (lf 1103489671985922086) (lf 175926223028256) (lf 175926223028256)) (lf 129757540335786) (lf 94563637493771)) (node (node (lf 1351717) (lf 1080963973643862070) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 130851011411976) (lf 44535120453641) (lf 44535120453641)) (lf 7986667575) (lf 774702704428941336))) (node (node (node (lf 1122313) (lf 819740899725983772) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 8412697187890150195264) (lf 7449468967) (lf 7449468967)) (node (lf 15101255881) (lf 882806692772347936) (lf 15101255881) (lf 15101255881)) (lf 3162407)) (node (node (lf 99516339626131) (lf 1035922479140782124) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 1080987063388209236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778806307) (lf 7674755358550294872112) (lf 6778806307) (lf 6778806307)) (lf 3375461)) (node (node (lf 88521223348365) (lf 981883680853688372) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602263833815416992) (lf 16443621486) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16108085478) (lf 1080963973643681803)) (node (node (lf 15369347237) (lf 9150611981338590085174) (lf 15369347237) (lf 15369347237)) (node (lf 14631395522) (lf 96766418878476) (lf 14631395522) (lf 14631395522)) (lf 2105581) (lf 819738698957897752))) (node (node (node (lf 81000834017446539126980612) (lf 8265006121918684200988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131954281685164) (lf 1117002666804346952) (lf 131954281685164) (lf 131954281685164)) (node (lf 6376087635) (lf 7010555471708161441828) (lf 6376087635) (lf 6376087635)) (lf 3309873)) (node (node (lf 12282175639) (lf 981879282807177260) (lf 12282175639) (lf 12282175639)) (node (lf 12416622745) (lf 9150666047623862812768) (lf 12416622745) (lf 12416622745)) (node (lf 195719848296484) (lf 108864402407486) (lf 195719848296484) (lf 195719848296484)) (lf 3391859)) (node (node (lf 999903581619568790) (lf 8486484157588052852788) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 55530236715075) (lf 7674539163777948139528) (lf 55530236715075) (lf 55530236715075)) (lf 1153054011597390000) (lf 117653516222471)) (node (node (lf 126456052375714) (lf 1117002666804314170) (lf 126456052375714) (lf 126456052375714)) (node (lf 62128917192783) (lf 96766955749396) (lf 62128917192783) (lf 62128917192783)) (lf 17248821441) (lf 864774696976515096)))) (node (node (node (node (lf 1597603) (lf 1116976278525345816) (lf 1597603) (lf 1597603)) (node (lf 11544125602) (lf 1026943867054456890) (lf 11544125602) (lf 11544125602)) (node (lf 5839151123) (lf 7674638250666331865110) (lf 5839151123) (lf 5839151123)) (lf 3195149)) (node (node (lf 5570207763) (lf 1080949679992766492) (lf 5570207763) (lf 5570207763)) (node (lf 1387137825643986964) (lf 1035945568885194828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 7231979452087373643814) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 88520954912905) (lf 7379517383576880857140) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356244535) (lf 1103496267982045206) (lf 35738356244535) (lf 35738356244535)) (lf 1108016365720846502) (lf 3506559)) (node (node (lf 2886000675) (lf 8265006136212335362102) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497987) (lf 7453277314084833198088) (lf 118210990497987) (lf 118210990497987)) (lf 2007269) (lf 702645109854011416))) (node (node (node (lf 13221568645) (lf 810733699934355484) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 1026926274868248640) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104422856248672326) (lf 107762474844186) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3424537)) (node (node (lf 46730922074131) (lf 819749695282135084) (lf 46730922074131) (lf 46730922074131)) (node (lf 65424633159703) (lf 1117019159478976588) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332689952801) (lf 8191291210914331230250) (lf 53332689952801) (lf 53332689952801)) (lf 3391829)) (node (node (lf 1286173) (lf 864790090139303988) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 134702523826218) (lf 106115691389089) (lf 106115691389089)) (lf 1941677) (lf 1026915279751708679)) (node (node (lf 55528894341157) (lf 1008906378532257846) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477224663142154248) (lf 6493929530858903093260) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16577781975) (lf 8855211858086892765208))) (node (node (node (lf 9740205138888510980100) (lf 900805692213379100) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446959) (lf 8855464081656258527296) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430052505) (lf 12349341728) (lf 14430052505) (lf 14430052505)) (lf 3309863)) (node (node (lf 702645114753925252) (lf 864785691555921964) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 1117018059967332436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 891817192172601406) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 846763051944411276) (lf 1080962874132234292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 828743704423596040) (lf 5033746499) (lf 5033746499)) (lf 202317723713584) (lf 123151745236999)) (node (node (lf 99517413499013) (lf 105558217064506) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 12349177868) (lf 44535388872717) (lf 44535388872717)) (lf 1941693) (lf 819738700702728216))) (node (node (node (lf 11543879812) (lf 8043681221830785957916) (lf 11543879812) (lf 11543879812)) (node (lf 3557187619) (lf 1026930672914825288) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066955) (lf 12349374500) (lf 122610245066955) (lf 122610245066955)) (lf 3473717)) (node (node (lf 14429905047) (lf 963864884029325356) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 134702523547656) (lf 16711688377) (lf 16711688377)) (node (lf 9003074083391570215076) (lf 108864805060676) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3252619)) (node (node (lf 53330676293657) (lf 8855473082258443518004) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 7231844327605877866504) (lf 55531042086981) (lf 55531042086981)) (lf 811091) (lf 126450682986507)) (node (node (lf 12416589991) (lf 125351037075514) (lf 12416589991) (lf 12416589991)) (node (lf 101553310987325458780586000) (lf 7674701299961603538964) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195139) (lf 900803493458673688))))) (node (node (node (node (node (lf 286725) (lf 83568521478168) (lf 286725) (lf 286725)) (node (lf 12416491657) (lf 123151745450042) (lf 12416491657) (lf 12416491657)) (node (lf 15034097864) (lf 6272631657866327261206) (lf 15034097864) (lf 15034097864)) (lf 3318163)) (node (node (lf 2214731789) (lf 981870486714155036) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 8486466154184659615816) (lf 3959840787) (lf 3959840787)) (node (lf 120410617757850) (lf 7453367401470543560740) (lf 120410617757850) (lf 120410617757850)) (lf 3424567)) (node (node (lf 18143619768329) (lf 1116987273641623596) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814629402) (lf 134702523580428) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029808136231) (lf 114362497499206) (lf 61029808136231) (lf 61029808136231)) (lf 3473785)) (node (node (lf 15100813469) (lf 963870381587251254) (lf 15100813469) (lf 15100813469)) (node (lf 109964384813188) (lf 7231862342004387381256) (lf 109964384813188) (lf 109964384813188)) (lf 2007267) (lf 1026943867054456839))) (node (node (node (lf 2483101701) (lf 8855464059666025971736) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1080990361923141690) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 7231979443291280621590) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 5570256915) (lf 8412697168098940895260) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447573) (lf 1035947767908483148) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087639) (lf 828759099868315690) (lf 6376087639) (lf 6376087639)) (lf 3162439)) (node (node (lf 101715631349897) (lf 8486322028001467220020) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228309039) (lf 1103489671583268896) (lf 4228309039) (lf 4228309039)) (lf 16040960203) (lf 85767007469579)) (node (node (lf 11476967587) (lf 900819986133090358) (lf 11476967587) (lf 11476967587)) (node (lf 126457260597442) (lf 7453340364479616499720) (lf 126457260597442) (lf 126457260597442)) (lf 8121147479) (lf 8855139800492854706200))) (node (node (node (lf 13221666949) (lf 8486313007608072929308) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 981890277923520576) (lf 3288719399) (lf 3288719399)) (node (lf 14967038151) (lf 91270202834976) (lf 14967038151) (lf 14967038151)) (lf 3178785)) (node (node (lf 46732801155093) (lf 9150404810258172526636) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503480342) (lf 1008926169741606996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17248821457) (lf 7231979457584931782704) (lf 17248821457) (lf 17248821457)) (lf 3408215)) (node (node (lf 1946378253) (lf 900818886621462580) (lf 1946378253) (lf 1946378253)) (node (lf 141300197695665) (lf 2007224) (lf 141300197695665) (lf 141300197695665)) (lf 7584211047) (lf 98961684070407)) (node (node (lf 88255274414894044026257412) (lf 8412697182392592056374) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 6494019602851450667020) (lf 114912455614601) (lf 114912455614601)) (lf 25233924214) (lf 810731500911099928))) (node (node (node (lf 106507) (lf 1026906483658801180) (lf 106507) (lf 106507)) (node (lf 11215908654132681342992) (lf 109956800544840) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711753881) (lf 91270471270436) (lf 16711753881) (lf 16711753881)) (lf 3260715)) (node (node (lf 30238247673875) (lf 8855301941074556616748) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115288719513) (lf 8855419057754612645974) (lf 106115288719513) (lf 106115288719513)) (node (lf 1859779) (lf 999906881764573252) (lf 1859779) (lf 1859779)) (lf 3309935)) (node (node (lf 1826977) (lf 1026919677798547508) (lf 1826977) (lf 1826977)) (node (lf 13624729795) (lf 6493929528659879837704) (lf 13624729795) (lf 13624729795)) (lf 132507057660081) (lf 105558753935371)) (node (node (lf 10846928735012479320070) (lf 1035933474257109050) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449747535) (lf 82473304375316) (lf 7449747535) (lf 7449747535)) (lf 210014640521278) (lf 900803493190123544)))) (node (node (node (node (lf 548899) (lf 1080947480969445400) (lf 548899) (lf 548899)) (node (lf 101166211170440) (lf 136347495596090) (lf 101166211170440) (lf 101166211170440)) (node (lf 1728595) (lf 8191093041535610290198) (lf 1728595) (lf 1728595)) (lf 3547567)) (node (node (lf 3288473609) (lf 1080949679992700956) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 117653516222540) (lf 12282388643) (lf 12282388643)) (node (lf 745501) (lf 8191264186018032074788) (lf 745501) (lf 745501)) (lf 3391803)) (node (node (lf 1261025489527685128) (lf 8412697176895033917484) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953559221) (lf 1103469879568367636) (lf 12953559221) (lf 12953559221)) (node (lf 131407143526599) (lf 122059750096976) (lf 131407143526599) (lf 131407143526599)) (lf 3219847)) (node (node (lf 123705863938201) (lf 1035927976698921014) (lf 123705863938201) (lf 123705863938201)) (node (lf 125357748953220) (lf 91268592222216) (lf 125357748953220) (lf 125357748953220)) (lf 2023635) (lf 1035953265466703879))) (node (node (node (lf 4630618117) (lf 7379472334386467536924) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 7896107289032050409536) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933397) (lf 114359276273686) (lf 5704933397) (lf 5704933397)) (lf 3195157)) (node (node (lf 14161191059) (lf 810742496564248620) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1035951066443415628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195735) (lf 855785095679164458) (lf 123710025195735) (lf 123710025195735)) (lf 3424585)) (node (node (lf 6789122479188201341064) (lf 900818886352912436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 1103489671851704356) (lf 1581121) (lf 1581121)) (lf 130857723248842) (lf 94561892663303)) (node (node (lf 12013887651) (lf 1008906378532192310) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 111059801817096) (lf 1646665) (lf 1646665)) (lf 974903) (lf 774702702684110872))) (node (node (node (lf 188423) (lf 7084369465202851627036) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 1080969471202066496) (lf 4228243499) (lf 4228243499)) (node (lf 118211661586583) (lf 7453277327278972731424) (lf 118211661586583) (lf 118211661586583)) (lf 3178789)) (node (node (lf 83418980840614172431630340) (lf 94563637608492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 1117012562409111636) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 7453367408067613327408) (lf 1859683) (lf 1859683)) (lf 3277151)) (node (node (lf 1946329101) (lf 8412616116499787612212) (lf 1946329101) (lf 1946329101)) (node (lf 9445602264933595545760) (lf 16443326538) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7449927727) (lf 1008906378532012039)) (node (node (lf 99517413499043) (lf 9150593966940080570422) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399305) (lf 828759097855049740) (lf 14027399305) (lf 14027399305)) (lf 16712130745) (lf 8486313005409049673752))) (node (node (node (lf 1155085) (lf 864776895999770652) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 1026930672914759752) (lf 16174686381) (lf 16174686381)) (node (lf 136353804779672) (lf 7453250307880231714852) (lf 136353804779672) (lf 136353804779672)) (lf 3178801)) (node (node (lf 10256777044238889312262) (lf 8486403088396713525292) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12953526453) (lf 9150621008329054142554) (lf 12953526453) (lf 12953526453)) (node (lf 195719848542276) (lf 14899675230) (lf 195719848542276) (lf 195719848542276)) (lf 3457393)) (node (node (lf 1564823) (lf 8412679166894570913844) (lf 1564823) (lf 1564823)) (node (lf 15235375299) (lf 82472499068936) (lf 15235375299) (lf 15235375299)) (lf 1085498367919390896) (lf 131948912148487)) (node (node (lf 12282290339) (lf 109956800512058) (lf 12282290339) (lf 12282290339)) (node (lf 7449731143) (lf 7305676346494193844244) (lf 7449731143) (lf 7449731143)) (lf 17249018049) (lf 1008889885857628184)))) (node (node (node (node (lf 1597573) (lf 1026904284635758616) (lf 1597573) (lf 1597573)) (node (lf 10994466657705893576714) (lf 1008926169741606970) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704933395) (lf 7453250300183650320406) (lf 5704933395) (lf 5704933395)) (lf 3227913)) (node (node (lf 5436219409) (lf 1008892084881096732) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 126450682986572) (lf 29140480991253) (lf 29140480991253)) (node (lf 696397) (lf 130852890460196) (lf 696397) (lf 696397)) (lf 3350935)) (node (node (lf 10805780631) (lf 9150666019036560490540) (lf 10805780631) (lf 10805780631)) (node (lf 12685058205) (lf 1103496267847827476) (lf 12685058205) (lf 12685058205)) (lf 131407143297191) (lf 3408255)) (node (node (lf 2617548835) (lf 864791189114060854) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 93467615510536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691) (lf 702645108646051864))) (node (node (node (lf 9463472261) (lf 6715425576528734748700) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 963875879145537600) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 7453277323980437848090) (lf 52232641470535) (lf 52232641470535)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 819749694074175532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1080989262411497548) (lf 1499191) (lf 1499191)) (node (lf 123160269373654) (lf 104465013653546) (lf 123160269373654) (lf 123160269373654)) (lf 3178833)) (node (node (lf 14698127515) (lf 1026919677798334516) (lf 14698127515) (lf 14698127515)) (node (lf 175926222913568) (lf 1103496269055787046) (lf 175926222913568) (lf 175926222913568)) (lf 130857051963562) (lf 981879282806915079)) (node (node (lf 55528357404707) (lf 1116992771199696950) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120437257) (lf 81373255860236) (lf 44535120437257) (lf 44535120437257)) (lf 16712130791) (lf 7895981166252251250712))) (node (node (node (lf 40133852274697) (lf 8412535038512355262492) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450033) (lf 8855419045659984740416) (lf 1450033) (lf 1450033)) (node (lf 16711950551) (lf 891813892027105312) (lf 16711950551) (lf 16711950551)) (lf 3211559)) (node (node (lf 99516339658901) (lf 1080958476085575724) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 1117015860944044116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913024067) (lf 8191264192615101841456) (lf 6913024067) (lf 6913024067)) (lf 3391845)) (node (node (lf 720662262378037388) (lf 1008905279020564532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 6051162634893771505672) (lf 4765294659) (lf 4765294659)) (lf 1974385) (lf 109955995090951)) (node (node (lf 12148056197) (lf 8855473083357955145782) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921925) (lf 855785093665898508) (lf 44535388921925) (lf 44535388921925)) (lf 2105533) (lf 7084369463003828371480))) (node (node (node (lf 95118293049477) (lf 9150449837458353291292) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 963880277192114248) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 7674638258362913259556) (lf 6376087579) (lf 6376087579)) (lf 3375413)) (node (node (lf 14429659287) (lf 1008900880974053420) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 8855473108646722584676) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260036) (lf 111063425695806) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424627)) (node (node (lf 1318945) (lf 8855419039062914973748) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 84671522357256) (lf 46734412161093) (lf 46734412161093)) (lf 974947) (lf 117653516222475)) (node (node (lf 11879637157) (lf 5637767226) (lf 11879637157) (lf 11879637157)) (node (lf 62127843418185) (lf 855785094202769428) (lf 62127843418185) (lf 62127843418185)) (lf 1157561459784024256) (lf 8265006119719660945432)))) (node (node (node (node (lf 106663500726404) (lf 8412679151501408124952) (lf 106663500726404) (lf 106663500726404)) (node (lf 1417261) (lf 1117015860944044090) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 855785094336987158) (lf 6107586627) (lf 6107586627)) (lf 3244301)) (node (node (lf 1812127763) (lf 1116978477548601372) (lf 1812127763) (lf 1812127763)) (node (lf 169328347742228) (lf 1080981565829988428) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690034775) (lf 104464745218086) (lf 53332690034775) (lf 53332690034775)) (lf 3473729)) (node (node (lf 10805780629) (lf 819754093328646196) (lf 10805780629) (lf 10805780629)) (node (lf 35738356244527) (lf 16442900502) (lf 35738356244527) (lf 35738356244527)) (lf 1071983720075411622) (lf 3539327)) (node (node (lf 3422871587) (lf 8412580088802280210486) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 7674638242969750470664) (lf 127007083520195) (lf 127007083520195)) (lf 2007221) (lf 702645110390882328))) (node (node (node (lf 10000375941) (lf 810733700471226396) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 1035933474257207360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104422856248672278) (lf 108861986488346) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490073)) (node (node (lf 46732801122323) (lf 819749695819005996) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437260579116744491030) (lf 1117024657037197388) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510223393) (lf 855785096081817648) (lf 6510223393) (lf 6510223393)) (lf 3473749)) (node (node (lf 18143888236565) (lf 8043645206227906461748) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 16443064362) (lf 106115691323553) (lf 106115691323553)) (lf 16175177957) (lf 1080958476085460999)) (node (node (lf 55528357404677) (lf 1026920777310175286) (lf 55528357404677) (lf 55528357404677)) (node (lf 1477224663142137864) (lf 7674521151578461880332) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 16577781943) (lf 9150359763266782461976))) (node (node (node (lf 9740205143287027277830) (lf 85767007715356) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 35737416605713) (lf 9150611986836148224064) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711868569) (lf 104464342564896) (lf 16711868569) (lf 16711868569)) (lf 3326247)) (node (node (lf 810733705035423890) (lf 864785692092792876) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 106115288719541) (lf 1080990361923141716) (lf 106115288719541) (lf 106115288719541)) (node (lf 15369789603) (lf 999903583229689918) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 846764701413179532) (lf 1116991671688069172) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13356277955) (lf 7010429355525432049672) (lf 13356277955) (lf 13356277955)) (lf 202317723467824) (lf 123151745237003)) (node (node (lf 8412526040113556504708) (lf 105558753935418) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436448781) (lf 7231979437793722482700) (lf 5436448781) (lf 5436448781)) (lf 140753864851644) (lf 8412535036313332006936))) (node (node (node (lf 11544002701) (lf 8265042150715703230492) (lf 11544002701) (lf 11544002701)) (node (lf 3557187603) (lf 1035937872303784008) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 7231979450987862016036) (lf 122610245001371) (lf 122610245001371)) (lf 3506485)) (node (node (lf 963870386017198226) (lf 981879282807242796) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16711622809) (lf 1103489669972656136) (lf 16711622809) (lf 16711622809)) (node (lf 1099008066820014244) (lf 111063828348996) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375481)) (node (node (lf 10625612834976674545680) (lf 9150666023434607001652) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 97926090784102505085681668) (lf 7674566185375712411656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 811059) (lf 131948912214023)) (node (node (lf 11879637129) (lf 126450682921018) (lf 11879637129) (lf 11879637129)) (node (lf 101553901283135817486237712) (lf 104463537258516) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3219847) (lf 900803493995544600))))) (node (node (node (node (node (lf 548869) (lf 981868287690899480) (lf 548869) (lf 548869)) (node (lf 12416589961) (lf 125351037141050) (lf 12416589961) (lf 12416589961)) (node (lf 16107839688) (lf 6493992586751244533782) (lf 16107839688) (lf 16107839688)) (lf 3449251)) (node (node (lf 3288473613) (lf 1008892084881031196) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 8265123239698251857992) (lf 12282405043) (lf 12282405043)) (node (lf 794715) (lf 7674728330355460833316) (lf 794715) (lf 794715)) (lf 3473719)) (node (node (lf 18143619751945) (lf 8043744281021662281772) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814563866) (lf 1103486371706159116) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13208400242012121219142) (lf 122059079008326) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506553)) (node (node (lf 12953329817) (lf 981884780365168694) (lf 12953329817) (lf 12953329817)) (node (lf 1026930679425286276) (lf 7453223270889304653832) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2007251) (lf 1026943867054456843))) (node (node (node (lf 4630585349) (lf 9150666008041444212760) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458404) (lf 1117019159478976570) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 104463671476246) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 10134659219) (lf 6715425585324827770924) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1080983764853276748) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087631) (lf 7231916403891613597738) (lf 6376087631) (lf 6376087631)) (lf 3211591)) (node (node (lf 10805780617) (lf 8855256909476329340980) (lf 10805780617) (lf 10805780617)) (node (lf 11732417495893935570990) (lf 1103496268653133856) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 16040878283) (lf 85767544340487)) (node (node (lf 11476983971) (lf 900819986669961270) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575462789314) (lf 104462731952136) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8121147447) (lf 9150287705672744402968))) (node (node (node (lf 13221798021) (lf 8855247889082935050268) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 1008911876090396736) (lf 4228259887) (lf 4228259887)) (node (lf 14967038103) (lf 828755800662294560) (lf 14967038103) (lf 14967038103)) (lf 3211553)) (node (node (lf 46732801187861) (lf 864785690750566444) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1026940568519524436) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206689) (lf 7453340386469849055280) (lf 15101206689) (lf 15101206689)) (lf 3424599)) (node (node (lf 18143888187405) (lf 900818887158333492) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197630113) (lf 16443228222) (lf 141300197630113) (lf 141300197630113)) (lf 7584211023) (lf 98961684070411)) (node (node (lf 11611185315) (lf 8855419040162426601526) (lf 11611185315) (lf 11611185315)) (node (lf 13490512009) (lf 828755799320117260) (lf 13490512009) (lf 13490512009)) (lf 25233924214) (lf 810731501447970840))) (node (node (node (lf 221195) (lf 1035913683047759900) (lf 221195) (lf 221195)) (node (lf 11216124826914795126800) (lf 963880277192048712) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354475983048) (lf 6494019616045590200356) (lf 136354475983048) (lf 136354475983048)) (lf 3309867)) (node (node (lf 47832447000599) (lf 900814488574951468) (lf 47832447000599) (lf 47832447000599)) (node (lf 136902151184567) (lf 8855464093750886432854) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859747) (lf 13154844740) (lf 1859747) (lf 1859747)) (lf 3375473)) (node (node (lf 1269911) (lf 1035926877187506228) (lf 1269911) (lf 1269911)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (lf 141303419117745) (lf 5637767175)) (node (node (lf 10847144907794593103878) (lf 1080969471201902650) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 828750302298767380) (lf 5302214727) (lf 5302214727)) (lf 210014103650366) (lf 83567984459800)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976278525280280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166882275464) (lf 1026938369496236090) (lf 101166882275464) (lf 101166882275464)) (node (lf 5839167571) (lf 90170020102166) (lf 5839167571) (lf 5839167571)) (lf 3383707)) (node (node (lf 5435957257) (lf 1116978477548535836) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 119852807913548) (lf 12282388627) (lf 12282388627)) (node (lf 794709) (lf 8191291207615796346916) (lf 794709) (lf 794709)) (lf 3440955)) (node (node (lf 84122774184073) (lf 8486484153190006341676) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 1103473178103300116) (lf 12953559213) (lf 12953559213)) (node (lf 127008828350631) (lf 130856782774366) (lf 127008828350631) (lf 127008828350631)) (lf 3416479)) (node (node (lf 123708011454621) (lf 1080963973643714614) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 6494019600652427411464) (lf 1630279) (lf 1630279)) (lf 2023603) (lf 1080989262411497479))) (node (node (node (lf 2483200005) (lf 774704902915325980) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 8043681241621995257920) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704818709) (lf 6272613645666841002010) (lf 5704818709) (lf 5704818709)) (lf 3162391)) (node (node (lf 12013723795) (lf 7896017206044386557996) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1080987063388209228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101321435) (lf 12349423658) (lf 15101321435) (lf 15101321435)) (lf 3457353)) (node (node (lf 1269787) (lf 98961147248692) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 16443015204) (lf 35738356162593) (lf 35738356162593)) (lf 130857723248810) (lf 900814488306286599)) (node (node (lf 15235113123) (lf 1026920777310109750) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 114358336749576) (lf 44535120453701) (lf 44535120453701)) (lf 7986798679) (lf 7379472332187444281368))) (node (node (node (lf 319495) (lf 7379517370382741323804) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 1116998268757901376) (lf 7449468971) (lf 7449468971)) (node (lf 135804116066455) (lf 7674638256163890004000) (lf 135804116066455) (lf 135804116066455)) (lf 3227941)) (node (node (lf 86321931657363) (lf 963864884029112364) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669463) (lf 1026943867054456916) (lf 135802102669463) (lf 135802102669463)) (node (lf 6913040483) (lf 7674728336952530599984) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 88521223397525) (lf 8486403092794760036404) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595480224) (lf 16443375696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13503521126143398363182) (lf 1035927976698888199)) (node (node (lf 12148121765) (lf 8486529194683838267446) (lf 12148121765) (lf 12148121765)) (node (lf 936859236700815496) (lf 7010555458514021908492) (lf 936859236700815496) (lf 936859236700815496)) (lf 1153058410315284664) (lf 8855247886883911794712))) (node (node (node (lf 80999653353768227677749252) (lf 7896071240443822080028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 1035937872303718472) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354475868312) (lf 93469494558756) (lf 136354475868312) (lf 136354475868312)) (lf 3211569)) (node (node (lf 10256777044238822162438) (lf 94563637755948) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288703129) (lf 8486529217773582450784) (lf 106115288703129) (lf 106115288703129)) (node (lf 195719848542244) (lf 15973417070) (lf 195719848542244) (lf 195719848542244)) (lf 3482023)) (node (node (lf 1826967) (lf 8855401024664405458996) (lf 1826967) (lf 1826967)) (node (lf 8338874188302428700867) (lf 6493947543058389352456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9445818464107209818288) (lf 136347495530503)) (node (node (lf 15503515811) (lf 1008916274136809530) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 7674611227969055965204) (lf 7449862223) (lf 7449862223)) (lf 17248952545) (lf 1080947480969297944)))) (node (node (node (node (lf 1335443) (lf 1035911484024717336) (lf 1335443) (lf 1335443)) (node (lf 10994520702000933650442) (lf 1026940568519524410) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107619411) (lf 7674611229068567592982) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 1543675923) (lf 1026906483659014172) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 131948912214092) (lf 169328347856932) (lf 169328347856932)) (node (lf 696349) (lf 93469628776486) (lf 696349) (lf 696349)) (lf 3375425)) (node (node (lf 10268893321) (lf 819754092120686644) (lf 10268893321) (lf 10268893321)) (node (lf 12684992669) (lf 16442884116) (lf 12684992669) (lf 12684992669)) (lf 135805189808295) (lf 3441023)) (node (node (lf 2885984291) (lf 864791189650931766) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 7010555456314998652936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1108019663920054450) (lf 7084252369413516525592))) (node (node (node (lf 10000343173) (lf 810733698726395932) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 981890277923455040) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641470487) (lf 7674638252865355120666) (lf 52232641470487) (lf 52232641470487)) (lf 3293463)) (node (node (lf 1220629) (lf 7084369473998944649260) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1117018059967332428) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 7453367404769078444074) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 120407060603027) (lf 7379562419573154644020) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421873) (lf 1103503965637296166) (lf 106115691421873) (lf 106115691421873)) (lf 1974509) (lf 1008900880973791239)) (node (node (lf 55528894275619) (lf 963870381587464246) (lf 55528894275619) (lf 55528894275619)) (node (lf 1477224663142154308) (lf 6051207673089068548108) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 16712130775) (lf 8412490000317058220056))) (node (node (node (lf 9739988966106397196292) (lf 8855256896282189807644) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416622125) (lf 8412724209487914467392) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255833) (lf 936849888300892192) (lf 15101255833) (lf 15101255833)) (lf 3227943)) (node (node (lf 99516071190661) (lf 1116987273641410604) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 1035953265466703956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 8191291214212866113584) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 846764701413228692) (lf 1026919677798481972) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5033730115) (lf 6272523563778688778248) (lf 5033730115) (lf 5033730115)) (lf 62129856716849) (lf 5100748811)) (node (node (lf 15369412773) (lf 9150666024534118629430) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921869) (lf 882806691430170636) (lf 44535388921869) (lf 44535388921869)) (lf 2007277) (lf 7379517368183718068248))) (node (node (node (lf 94568470126724) (lf 900805692481929244) (lf 94568470126724) (lf 94568470126724)) (node (lf 3691421747) (lf 981894675970031688) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905947) (lf 96768029491236) (lf 52232909905947) (lf 52232909905947)) (lf 3391797)) (node (node (lf 118209782161559) (lf 1035922479140929580) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614280857) (lf 9150666049822886068324) (lf 136901614280857) (lf 136901614280857)) (node (lf 1099008066820260004) (lf 114361960628286) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473779)) (node (node (lf 35736342732825) (lf 8486529193584326639668) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505183301) (lf 6493974564656153624584) (lf 55530505183301) (lf 55530505183301)) (lf 974931) (lf 125351037140999)) (node (node (lf 12416508069) (lf 119852807847994) (lf 12416508069) (lf 12416508069)) (node (lf 62128917192781) (lf 12349243412) (lf 62128917192781) (lf 62128917192781)) (lf 3162371) (lf 8412580072309605793816)))) (node (node (node (node (lf 1089541) (lf 8855401009271242670104) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 1035953265466703930) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 882806692101259286) (lf 14698602707) (lf 14698602707)) (lf 3293453)) (node (node (lf 3422740499) (lf 8412679153700431380508) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 1117010363385823308) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510338139) (lf 108862791794726) (lf 6510338139) (lf 6510338139)) (lf 3522881)) (node (node (lf 101715094446217) (lf 819754093865517108) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592315) (lf 1103472079396962336) (lf 4362592315) (lf 4362592315)) (lf 1108012517094375590) (lf 83567984181259)) (node (node (lf 6644097059) (lf 8486367065097252634678) (lf 6644097059) (lf 6644097059)) (node (lf 127008023060679) (lf 855785093397463048) (lf 127008023060679) (lf 127008023060679)) (lf 2023543) (lf 7895909108658213191704))) (node (node (node (lf 11074117765) (lf 7896017197248293535772) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1080969471202000960) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104419007622332438) (lf 114359544709146) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195163)) (node (node (lf 29139004497941) (lf 8043600165833586163756) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578662) (lf 1035945568885194836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321425) (lf 936849889374634032) (lf 15101321425) (lf 15101321425)) (lf 3490133)) (node (node (lf 18143888236557) (lf 8265006135112823734324) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744817) (lf 1103496269726875696) (lf 141300197744817) (lf 141300197744817)) (lf 16175177901) (lf 900818886352863239)) (node (node (lf 55528894275589) (lf 1035927976699134006) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455614661) (lf 828750301761896460) (lf 114912455614661) (lf 114912455614661)) (lf 16577650871) (lf 6715425574329711493144))) (node (node (node (lf 13490004101) (lf 85767544586268) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446957) (lf 8855473088855513284672) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950537) (lf 108862389141536) (lf 16711950537) (lf 16711950537)) (lf 3162411)) (node (node (lf 810731505810817156) (lf 8043645201829859950636) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639157) (lf 1117019159478976596) (lf 12416639157) (lf 12416639157)) (node (lf 1892579) (lf 12752191550) (lf 1892579) (lf 1892579)) (lf 3424615)) (node (node (lf 1319067) (lf 963869282075836468) (lf 1319067) (lf 1319067)) (node (lf 13624713411) (lf 81372987424776) (lf 13624713411) (lf 13624713411)) (lf 141303419363537) (lf 131948912001031)) (node (node (lf 1368103) (lf 963875879145439290) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 104463000387596) (lf 5436465227) (lf 5436465227)) (lf 7449862207) (lf 8486322012608304431128))) (node (node (node (lf 139271) (lf 8486403079600620503068) (lf 139271) (lf 139271)) (node (lf 3959873587) (lf 1080973869248577608) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244874) (lf 7453340379872779288612) (lf 122060489244874) (lf 122060489244874)) (lf 3522869)) (node (node (lf 1253401) (lf 1008900880974118956) (lf 1253401) (lf 1253401)) (node (lf 9150449853405433594008) (lf 16442785800) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1892455) (lf 114362363281476) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 10625756950164750401552) (lf 900819985864540214) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907571876035) (lf 87970057289736) (lf 125907571876035) (lf 125907571876035)) (lf 679987) (lf 136347495596043)) (node (node (lf 12416508041) (lf 131948912148538) (lf 12416508041) (lf 12416508041)) (node (lf 101553901350691461298454544) (lf 107762072190996) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3227907) (lf 8043681219631762702360))))))
set_option maxRecDepth 524288 in
private def p23286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8e1288db08dc301946e946df8496367a02dc04b00b5015e025805680b3012c02c41e5809e0792039c06500e5085603482148267019c099439780a20e5a037c06500dd0e560288394873301441cc41e9809e07a2077c04d01dd03ae02680ea81db0134076407180ca01c210bc069042d18f6381863c8daf1c0c36f46c78e061b1a356c7030d591a1638186848c771c0c31d46d18e061b5a334c70f0cd117fe37d85fe8c9f1bec32746a18e1636a22fbc70b0bed1a7e350869e8d231a84348467f8d4219fa364c6d10d911afe36886be8d631b4435846dd8dde1b82357c6ef0d5d1b6637786d88c071c4c30146b98e261b7234ac6950d711b3e36786e48ca31b3c32846cd8dc61b32325c6e30c9517ee38685fa8b031be42c046f18dee1602301c6f10b01003e301800e8bff17fc00745fb8bf6003a2fbc5f7001d3756045804b1ba935d60278d749c1f0274074c04d01d101e6020807889ef166c27b42af8b3a0aba158c59d056113d62cd84f489fb166c27e44f98b3613e227dc59b09f50ab62ce82ac8567167415942ab8b3a0aaa2e7c5990b9d38361b283a29bab375402b4e0b89ca0072320c30f047509961238091065e0992098c069060219040984e09806a01e26e5c4c70325190610b83519b9619021a4c3510baa0d22703c065010e0894015806e9c0b025c08080e89c0700641c5466181e202d2313c661042d079e02781e68103189c0404e0188ae114c0314dff888a0ea26fec44b074537ee20085729bf30f0c2b94df78d4a18426cbcd97010135d61258d749b3302046cc80ea9beb0ed41fd4db180ce36c231bc2b90c6d36c604e82b91b6137ce30a86629be30f7c025835b07660e5a6f7c6b507f917f62fe80809bdb131c202462b8c560202310c0810c421c2c308805a9bd701ec0ac4d278976349a6f4c6150d6d35de6bb81e68de71c3c3798580930b0c844c24de786ba0e126ebc04b1bad379630a86709bc70f041d14de186ba0e8a6efc1051bbb022c02ec04b00b9376e09181569bb300f403c4dd7804a015a6cec1050116091431b4d6f809635ba6c4c32f04d1196e25d83fe8c6f012c31b86cf0cb6079400580051b1118de02586170c6e36726cbcd9703d11a4e37186928c8b003c04086450bf5199e36786668d571a5435546238c4602026bec301010235f40984d2781020ffc69386209bab36cc0be4dd38096020c03780590c2a18726e8c15f02b9373e18f83309b9b1c54346c70f0d19372e37186649b9308d46d24dc78e021a6a6e2c39f08a11c0638187008c5318a40404dc38d921b4438d46bb8e1e1aea6e0c101053136fe13c82989aa70cc4345cd530d15356e6ad82969b7b16ac25085e49b7709e414b4db98b4236aa6dbc27f06460c12388c7130e223582307c279060a183c345465982da0b5a0f5c04f0c4e1964040854b03d536d610a866181021914330465f8e16197a32bc6fb0cad36ce32486158df618526d8c04d010236640774daf8e261a2a6d6c2e9065536ae6ad85c68cdf19843378266823700dc08d461b8e1a186a6b8cd7104cd36a631080809b4f34643694d818b0236043694da5807e01da6cfc069009e066c6cf82150caa368e38686609b2f365c32b46a9831e0d4a329c04f1b3d181601a80768bf300d401b815a800f194c32d85f90c0a184435480068c4b18940404007800e016a6d0c65b0d9e1aa26cfc19b03cd367602b800301d1366e03782650c3619be386866e8c671bec3194d998c66365e37d86248ce718143394007800e0e5a6cac03f00f5364e0a986ec8c5f1c2c317449d809a12726c8c04d004a022c0828d6f80ae02046b786109b1f1b8c3204d859b0a194a6c6c70b0ca518fe386863e8d4b1c2c3524d8b826602046bec63f0c8b1c3431146018c8a05fa2fecd7d0c51127604e80810c42188c31285f90bfa1804322863f0c6605fc099849d01d518d631a86e30cb1362607480571b0f18bc6c2c70b0c21360e323862d8e1a18b26c0c7130de135fe01a807a9afb07946bdc6050cb535e60c784ca9aef196c04086050c5135d60cd81e49ae709946b8c0810cda35be38586209adb056468dc157007a01ea376c03d00ed182630486ec8d13168468d460d8c1a1a226a4cd490d1535ae0d481ab0b2d35a66a88d678c1e1c426b2c0f705ad358e2d185c49ac316842f24d459a8a1a2a6afc2791abb172414c8d5b8dfe19de38786769ab316746ac46078e02181c34d83308d871b0c307c60f0dfa17226acc2870559355e2cc85e90b9d35562d085c89aa7183c34b4d518b5a17926a7c17b0665353634b86818e261a0233cc6790666181c34d4d4b8e22352638986749a8f09dc14c46f581ce0b0231ec6f50b01182e305863c9a8b1c4c37e4d438c0e1a141604d418e261b0a69fc7030cf134f6073843c8d47098c0bc833486fb0df400786a30e1617da69dc5e10ab21c4438986e69a7316b419082be9a6f004400c8384845f0694117821a9a6b0d941e94d338b3a0bb418682aa9a630c3c2ee411b8236018a697c6e30c6934b6094846e885302b42144d2b8796018a694c0a701b5349e38586b49a4b0d7c1e943bf877e348e1ae83a49a430c442ee41a7834e086a68fc5c709de347637f86d58e1e1b5268dc5c70bc61bf468cc7130e21345e2d385c89a2b097c2ae4d1384fe0c6c1814d11834e07ca113c25f044d) (q (ReplayFast.packedGroup 6 0x3cbe2ae8e970b953cb62ca82d6801b087c1324007801a001a442c489092e12544424cfb876633ea795c19504a20792271c4e30039359e2d08d669e2b0c5c2f78f148347068c0f94f298a8a178c38b86850dae0afc2be85089d07133c74285451d0534c62d184cf1a62171a779c5051de53c9e2c3858308a1359e6b385e09e4b02446cc4def8116008c6f74dc79b8e172a791c475026533ee67d83b51a093c8610084f68d871694361843a9e3f022c6f744c5898a177270fc2b91b3937be0828def00ad01ce1128072868b0d1470f4f1d832a079278dc5450a0d1ac62a283211d410ede35883b69e33066c37c4f1783760a7464fcebb09e5194e12586528c6f18dc64f47118e22355278ac53f0bb9375e2d38dab9b56351a0cfcdef1bad06760cf819d0c053c4e2e286030df91c1e26b84f68d631ac4383463784a218da290c67705391476290858b0a393c4660f810518a53c3e1d88ce89e1b16842f04ef7832a3bda785c31f1ac13c2633b82969e0f133c2764ec19d82172a782c1bb09e538fe33c8dbe801b00340028e3e9e0714f427a4de58d4e01c2173c5b905ce3b2a6d8c2771b6134ee7368e84980337941334be78b52151469d4b6782022d9a5f1cbe7020a041c5f14be797ce040c6004d0f9946341c2828d0e9e030c846a88eff86623bf634f871c9df719dc14c4ef989ae147a77bc2450df1001e00381e69deb0654779c25303cd367e1fd86b79b3e1ada01ac03500c53bc604e80ee9ddf10841b6c36d0b2d15c6022838a8adb15b42e985709ddb1dec2e54eeb954e122c2448a96954f2b2c24a8aa69dd304bc18247cb8f963ba43d080c5112d3ba605f80c710291f2e3e5884301822592698c6ff0daa13b2360c5bf0b2d1af62f98d30871b0de41c684310af615fc2788ebb05310e3635e86c10db219fc1c64ee785c23a2a772c37709d93b8e17d8eca9adb176c6b64ee1845e383a76fc4d709e939be27b84f5008e39ba1c0c37f07020072701c0111c053b7619083329db70d2c76cc2550ab51b4636886ea9daf16d47654e6d9cda1b6a76ac1cf05653b4e6578bdb0442330a768c30d05552f1e1128bc69d9f0fd42ac4ecd8b6a173a765c5ed0b9d3b260c883529d8f34642f14ec58a86178a761c5510ad53b0637f8ebf8cee36fa75ec4ef1d771b6433d4eb984ee02fc14c4eb786461a2275acbdf0446320a759c6ff0cee36ea758c5b30de93abe33f86c09d5b18242ac4eab8b4e3aaa6a1cd430e2d3aae16085c90c1a1c22754c41f090939fe31e8716835f0c3c73f41ad835a06bc2cb45f7809e06542fb43998a0a0e62753c06b07d21a82752c2510c493a8e06b82b2889b11341b383aa98eb02340478c749d4316a42f14e9f84563a760d2821a807300e403147118e221bf268ec4f31a3a171a554c49515513a6e68b8e998ab63a5e30487049d2b1dec68b4e3d87a614d2162c3e1076638f41cc42bd857a15e41624e938086037a748c51503e536660268d989d1f049c0314e8d8486065c10f82149d170a1c18a82ac9d1334fc34d4d69864635a2743c4cb08c2101a17bc2f705593a1626784ee9d071424740c6b90da51bc6378855a9cff09ac1a94e7d85ee39ee06a82ac9cf3073c1554e778bda1772071c41f09010376071801101b939d629b85dc9ce70d941d24e718bd217721c6c29b0afa13c21c1c383002a0e32737c35f070939b633f82969cd70c7c1834e6985de0aca733c5bf08a139962df82d49cc717c4138856a9cc317bc2ee4e5f84ee0c841604e5d850e0aba72dc30d055939663478d3f1b7d395e2df80f705a9395624d84809ca713642964e51831e0d32727c5db0baa15a2726c5f104e20d4a725c6ff0b91392626e84db0039391e2bc85c89c8b0614265477b9b8e0cca3b5c76b092a1dea721c4d909ed0c2613c83089c8309ac1a54de386ba378a353c61b0d4d2f460478083011a2f4271fc3971c7b37dc02d4e3b89be14b271cc41f095a11fa016c089005a0f6c0394e0f8a72383a337c21f032e19ba71bc61100b538d6020807a8bfb019c02782510bf938ce012805a9c17139c7054e31803202ac05683ab0a1b14342888596859f112c1e180fd07460b241678e2f86d20d9c2cb462787c6189a6bec069049a35f2716c3150555189e034824d0602189a715c0410e1e0e12714c3cd0815389e1e183a8846f08dc03d4e258b16173a711c287055538861f186a09c3f0d042ee4e1d9a9a0cc270dc4d909e9159e2b184068acb159c2b285dc9c33133c2784e17807e08d611a807a8cc7065c10a86630385385606d80e301560aaa709c55309be14ca708c35507291bc630486f08c8f05fc038861b0c8d04fe010813f1ba9383e26c85329beb137c28f4df38a6e14ca6f7cdb302fd374e13c83029b630a5c33b86990661180635086009b531a846f74da1802e07726cfc61500b5366e2ce859905fd365e3018674847b14ec11d4239847a176c11c466f848619bc10a4d89802e02bc15681dc9b0f0d741c44d779be6016a389c69f06651c3e1b183610b2d1c3602b8d871c1d1c2e15f87038d0219d2331c64f0cc50b6602182d880cb021c015822500c90b6615380de85a30b442c782d88df736841cb406580ca366a37cc04f1aed1bde0278d968c1f169c30741eb84a607aa003c051000d04c612681308ddf023c6fa465b87c6196a372c2471b11) (ReplayFast.packedGroup 6 0x417c8365077863e25fa83ac53d20e141ce2df8f56a0e3086c299506f81a60072530c28905160072513c28d051e00722f3c5e10bce16a4513831f14c141b64f483231345196632c82d2a0d705a40ab5069826a06040ab4af18b7e108c147859695db179c7508aed093e2bc26b2c5bf1ac9419e06a82b2a0cb16541694985863e2612831c31f060541864ee8323132d417e190831f1321399e07d8e66a0bb1a1438b40ab815602b42cb505b82ca055a82ccdbb063e352279fc4d90a763cfa759ceb31aa9415e6648301186d415618f8f42a0a7109c2405051896203ec228492b92320c8c495504f8a761af27e8c1bb1fa141361908688a09716ec28d5049993e0a5a475c8e7091623aa4a4c94909162512823c16702ad41161ae83a6a087083c01c82089a7b129469e504185da39324d5c489092a26aa81fd02f055540d619083309ddf1084777836e9a7b105c69e4fbb86f640d27dbcfb71f7540f624a8abca07716ac6e185e0a073097c77f50379dfa178a7dfc321159b1c4c7b34aa9955212247df4aa995522b327c4c49b1f1140d61bc8a72937726ec24a89aca067123c24889a889c716ec2cb84e109c5370e6e1843c9f4717c47d150319ec236f2817c1c903aa0072816c5bd03e213841ce851ea05709dc2d6863ca04b0be47264ff78b7e3fda567d025159d2a4e2478a92a05302542ab82491ae13c4e2d38f12a04f0dec1bc8a70a04b12545554ec79d8e1b9a811c0810d9a12aa1c6c0c50719408613b80c5053140560dd9014a03f04bc0ab4da18086368276bc2fb1dad407679c8d4b1f1d3fa62478fe8a01b40341984d4f9a9e406e7448298a03309cc10550178026005c06f4a9389222a4a80ac2771a75404e2b98203079d404671783aaa01f055c0ac803d01bd4036304869c816302c407e500b85de39ea804c4210b2d401e2e785b708d1401617d8e4ca00701040ad500185fa173a542c5a915093ffe12f855a9bb704a46ed4ffd84ba095c0404aaf892a2aba7fdc5450ab52b56062829c901303144044963891e12444a8495592c612544aa4ab19562123c2488a9895632b5424a8ab09ff33f8c74b8d629fdf16ec7f74ff785d235927fac39f1ef53fce2a1849b1e193fc629e84fc9fdf0e7c28f4fbd80f6056a1c2c01300360e12550caa11f793fb6532849114f13fae0ec84fc9fd3121c53b4f298b5a3ca2543c2770b4e0afa27dca7909122a1a26ec4dd039613ea7f3c25f0661360e0ec84f88197032c6c1817e9fcb16f40f884d70a353bfe77f85e29d5b1c141fa8eac9d333a646aa4fe38a8a15627f0c3a30a3d3f7e7b383211dfd3f760dd8d1f8b42347a7edc25f037636c2784cdb90539347e6aa8d1f0dfe15f47844e6d8376347478285791cd93f662a1856a9faf12442438aa29fab0c846de4f5b817e05dc7ad4a519faa28e42458a509fab121c2488a36870f01141c34fd389ba072c27b4fd19d7a0a7277bc0911ded3f3e1908d171ede1bf425c8d191aa121ce7e68a39093221ca7e6c491092621aa421c9570932210a7e5c48b11052b164d4848b137122565628487091a2252562cac50926224a303c6070b8d3f262458a329f8f150c12a856e9f8b2b242458a949f872b1c2458a929f830c846d84fbf89162a627decfbd0916121c5484fbd951e12445624fbb92c2122c4a848a3892e228a7dcc489092a2a8a451c489091e228a7dbc4891f6d3c4e13b8f129f6f12544a94aa1891212542478aa09f6b160c2c285189f6712644774fb192a2126441e488f892a223a7d7c497105d20ee24a849710753eb624a891c9f5712544ab46b98d721bf27d4c1bb1f4f133c2d18d1e9f4b09dc2d886029f4709c41a54fa19d760a727cfc5bd05ad1e6606287989f3b06ec6adcd5b1a2d3e6e2f48f998b720bac2e74f9789322a4a7cac49511113e4e1388dfa9f2306ec7c7c277052d0db61b5836c9f1b173c0fd856a9f1710042b44f8982ea3d3a443c8871f0e220c24888949f0f124c24c8a90910f12542478497110d3e1644e849915313e0e519849910d93e061f78d709eff095411d4f7d83e2147a7adc3211eb53dee2dd85188e271c4c38e4d5b84ee356a7bccdbf053209dc4c54f49861e3d227accf590b913dde7a3868e9eeb0b8c1684f73861e39da7b8c31b1d293dbe1908e949edb006400a80de853709dc14d4f6b8b3217ac2ee4f6984da09027b3c5ad0642178a6a4cd491ba53d9618f8d551a8a374a7b1ccbf1ec33d1c38b4d979b2e351a7afcd4b0bc53d762a286889eb719e46a34f3d8dfe172a660c26b1e7932fe2d485450bc1312e2da8518897732fc62584bb19813d6629086fe9eaf108c2cb4f55884603e47334f53818e03143cb4f51812a36a2738c5991ce13d3e2f784ca9e9b160c2ee4e778b3239da7a5c3091a9236ea7a4c26b04813d1e3808d549e8b06442364f438a8a3a827a0c1d309f93cfe0e984f69e7b074c1204f3b878614726e6c3231b6e37342f14d9f811e367a6b4c5ad1ad10b3e08c82ce9b13029c6c44f1b8b523c6a752c04f1d490b1604782c499f70fc467d4073805601ca1ccc3ed073137ee2f78dfa8cb7024c32d46e581221b92370c0210dc139ee18a8e7a9cfb0c5473e4f3986423542702c04d1c09394e29c8e529dcf035477340078a0a001a79bc06700d20c2279ac743092a1d1a799c5930a3d3cc626c853909ed))) (q (ReplayFast.packedGroup 6 0x33dc6168c3f020a32841008c91004a1c32650c573057207ec6504cff8bd214dc2b485511bfe18dc8a58ba919fe0ec45d74ba987660ebc5d4514b8bd214dc2b985690aa237fc31b820719d60ebc67346379a0a452c5d5808f0a6e17a42b9816f02e205946158cf318be041467481fb0c6d452e29b85e90ae6081c67444b58406452a22ec46308ba12d28a5cf310705452675490018a4e39be73783829d531214754858d200211a28a3c49709322a528a2c25f1aa5450e68b8d451a2533062a08cc09d2f3a5c79c4d7d813a35f25f5c22304422faa8a0c26d0ad5406e2c785930a313cce0818bf49ce309e480d4b59898a15ca50aca1516ab39c45aa821f16b139c61108223170539060ff851e971f163c7994b57861e390250acb57170208945c74863839e3e1a430c53f1ce1121e2438a1509262182243c48d090e218a89cc313039e08ea81bc31f206e41fa89bc5ab01ce0c841988efd0d35432e865907e92fb2bfc89c8b4e913b44dc4b548118b3216744be881115c11efe1d983b511391e4e3df87db018e1e4a89fc46d0322119a89ec95f018220fa7bec5850b060e7c7be513b8ba2175c2b9489d913a2d2a89cc3b3169544de1bd895c967f023c0468b3ea26b15f414b4d819b0213b2899c383169144c624c8804a25f0d7c1c5489d9692011c44e41e7848a079a896c3e107f544ae30d8070a187023c861502583224092894c68d1b6d361e01d8d86913b166c6c34849913a0314424482789222a52408c0c5104d1f263e4879f018e2042893c5bd05b5449629d912389be14ba7bfc31b1a260cc41098f7ea2431114706511f81560072839d0730039447620f836aa2372f44010862096fb0234048809516f9313e047808b189d0196197824700c944662ed81589b8716ac6e185e48197025c0655117864609fc181504189be4102039c49900e5445605480ad0901388e16f8e22a0cb154471d49e58b1a41924cfc9e50646267a003c3ed000d444e041805a9aa7344c18d8d529dfb1a1436382c10afe10fa74bcefd1db9194674b855c8c3f194430f4833891620ca075c09d01d544461888158a21f008478f41ad835a086a1adc35b07ce0e5a182c27f060934ae01d8d2aa21b0c5c29d8f6aa21705840ab5109806e037a883c0fd0022018a882c3650755440e29e8e62a19f14e48674641809a013c16146338a7e19022ffc6330bfe106484241118222440605380fca1ff031477d4c01811a300402d50fd83160c4481250fb87be0ff287cc04703b943de06288eea1eb123c47750f385ea075c87982ab0bb6175471284f6a1e7163c2c985cf0ba613da878ca61003a034415650ef861a3d0417681631f4543b614390eb8b7a43a60f88658a1cf075c26b82ab0bb613da73fce7f0bc9439625581330c7e1b2a871c5451d6d3b6e2a28e851b4e1b5418c86e91db543861fa83770da3156436884ec86971a2474c83190695437e0f890dd8b7a436e26f851aa1b30ca41a442d38632077c16943b7876e171216ec30d05b9435e1e8847ea1ab0c948694da79e86369c74242dd85ba388a869c09507c635ca868c047210d2dce046809516e51c0e2d687029a871414674462d891e29221abc5ad1a863542007c3570066003a310c04b0c410336318862d0199101625f8404a19f136429750cba1961a62866c08d00b50c7618e83309dd309fc77446fb87da065437d50cb8d1a36ca816c277205936ce13c830482fb103c21d4059811605f46d98058a1930ec467f4e979d2e171a863c10106654316081810116fd38de01285f71c6d426e13f831b057d419e29f85f104de15aa1a5c255069533061878cc09d0716a474150418a6e426a7c3c31520cd3d0618690409af317cc6bc48a3892e3e1a44ac8a311293bce2a08f4080e7021c039449d80ce12720cfc08b033d1bee28286fb1de5430e1da802700b139f65308e7ca183011469b80daa17f00dc0314e79862639e285ec4f51fa60e0285dc3130bb91dee3bd85c6a05b02fc6ae501ba03641fa6c1c28f051a135c81683811b06289a7f4c31f1dfd13ee7f484fa85ab0b540fb82daa0e7289c83950b981e20b5a715c53d0b36069418b81d304da13f427b82410b26162c71550b789ae16f40f88fe0a16b0c440c78e4c96cf2d9c522ca37092a2912859c31f125942c62c9858b05a942be0f681b0a15b0c440c7815ca15703cc09650a9863e1f4a6e8cdd102b5429e55090a588fe05ac2424fed9fda123c24a8a6a95ab19dc56a50a382ba05640548e92a013011406f4fc98b7e4022067c0cf0cc13d7e18f8f5f1b752f8e25680e296cf12247e44b5b97c62de45b38b5aa1431254465509f92621254497509d843e0cc284dc5510a5d3d5e2dd8f56a0a7069c8294ca58baa0572634c53d09ed2f1e6528bc718d142662078a82a12f17542b5509586420c7c45a5093863e0c12848ca270d81423e24784911465414e28e904b1c19394e09b90528d83107c3604e439cde394a0d2c1a51c85423618c8688997b32f45ea822518f1422e02384f4834b14f426c8e6f034942260b4834ca10f0d7c00e4e438a7a390a842c09701d5420e137824086d70dac1e946798cf20a5a840c68d0de611dc1824e5f8b5a397a83fc31f0665069626c853d0a660694838507d850e1b0283dc3d11ca51c0e7c787031cbd41e609a8480a0db16f45138596a0bf) (q (ReplayFast.packedGroup 6 0xe001817102d2038c550406b8a7e09b489c40038a2a000c739910508b201ac2e885d50be217bc2b0855f01de03ec226844f1ad63a42077c5150a4e441407781a90b7e0b1c88e859687fb292418f8a068353145429391051d2206a412643e987d2267419189e287d30c8418f898a85ab267c190870c849b112422085968357425445b8323118d03be28a910501de05940af80e31a6903be28a8e73075a44141b281ab07d203bc16a8445042200fc5bc8c4718a2315c62c8bbf00d209341f1911a87d314541e381a28357145473983c703550b5602f80ee835714548828e7306ca150c0d18e6501de0a1c108844508b600fc02190a316b606ac16a88a30d121e9a16ac31f065e12ec3f641ab9f9a1fd20d1c1a3042101ae28a8003220a01ac0d5801303e60b7c07d82871cc906ae28a800306ca39cc882852700d629840d58e910346005c16a8e2d055e116c06d434593360c0619189e085ab1454001853716f639ca0d5c59d223a41f2098c1310446087c5dd4131976e0884603406b8a2a000c882806b096634d2035c00300d634d2077ca271cc901ae00185150a6e39cc035826d1bf101ae28a8003220a107c83c85371ce601f40358df881c303840778831018a20a2077c0bf018222b2070c7b30f22031c3d4406b8a2a000c882841f20f20d9473983ad0ac607d40fd827103fa01ac7488013002e263407087ff0892114c2258d6b03262cec5828b2b16462c4457d8b5b0446051c370406b883e41e407d8e6508b6289c1e080dd0091000e28a80030756003e1b48df2800714dc28a855516fe17542f885ef0ac2157c29985930b160da40d583a503e60ad407d8e6505aa0ba40ff823b001e000c0358b9b01de0f0464240ef875a009402d86110cbe03bc74683c1196d03be1e08ccc80d72e4c5b48131170d000e1d683690b261644219800300d603bc09883c1172104c6219819702622a1477886311b463a345cb824d0602085a098c15f07822a0a077c62716c501ae035802501de023c1ef805b0c42186434a83fd07ae04c41218247179238d46584131826238d4653824d198904c65e2824d179d03be077808d17a2333c6278d930082057c1a240ef804a016c098866f01de093466441318c2e19cc308862f0faa32a46598c1702ca05ac3728ef1185d03be012805b0c22197c0cb8b650cde085c0b5905680070eb4219813118ea03bc00183c1190d000e03583df000503be0778c67048e31aa077c243049a31ca001c04b01021884697801f0006008403d80ef176d04c60358b8317022d845c48b85048601341ef80951ae238d45aa400f875a10cc222813100d6003c35b8b8317162e045b08b8904860fa402683d51ea11ade03580270d6e31d464787d519020fa41268620801f00cc54486b70faa065c5b2808d189e306c0af800f186d2d96025805b0cde184466b8cc9049a3a9a3eac06b195232ec659808d07d2091c31046b7811e1adc3ea4a89972a01ac0cb8627009a003c542815f16fa2e5c5bb8b9d049a024c1ea83df1b512a165b78b730cdd189e5b28b9916d504c66048a8502be064c09d8a890066189c5c98b69174a2dc40cb809d0261189e0258b9b00b6189c3088c15186618bc7784b9b811a023c6694627832e19bc6698c350c4e331a544cb871862322c6368c0b18fe31d402583e31af92a16542803318322df46268a8917352df65be866e983331245448b929813335465c8c8d1a122e6604a866e96ff1454299859306d206ac1d281f301f639945bdc1fb1bf12a166208b87004e2a12544c08b00b6184432f862f01da30647468c14950b022c02d86110c2e18bc33980ed180e1b9460440ed820a03b2541cb9914ce2dea007c06b009a02747788d2f001d299e048866e931b006c0d58c69071521165a98b4b0a0a2ce2401c04707151ffe1e7845b20820eaa3f2c0410b3644ba3eac3d521f51e8e2da86378aa2436a27dc7a311320314422445da1521f52202c31f0642262219ac4050669105e1909076866b18dc29b85e90ad215442a183351c36105c22a846308ba16bc7cc84fa8dc723a424b882c89f7126c2f0871509f6200c3fe88010fae103c26786f304fe1f922d7ca75092a299a27dc49b0bc21c5c36384fb134e34f42578a7689f7103c81d80e7096b12544d2445d8b562a1220bc6371fd90d1605a801c866b05ac25a85370bd215a42b9816506e218dc2a885430936117427d8455095e05bc3ff85370bd2095420b83350b9e2d6c2cf80b70bc21c5435d8489213210c219ac255082e16641a2898d0bc21c5438e86bb0d3e12245418a2f081e0cd481d81010861105e53e8a7514ee16bc20b85e120761c74073869f134e0b9c5158dcf13d913ee31b86e309f526362d48a7d09122a223ffc7fd09121ffa371c5370bd245242b4445d8a6e17a42b4845d2002118c75444b58a6e17a425a85728c6f17a429b857319fe12d437186368e1b0c7c4c6463782de17a429b85690aa237fc31b870d07662db2371c5370bd215a42a88dff0c6e1c341d986e302e22e9a371c5e90a6e15a42a88dff0c6e1c341d985730dc60ae45c681fb17451b8e29b85e90ad215446ff86370e1a0ecc5d185370bd215a42b985511bfe18dc0b2870d07662dfc04983e103f62e340b58b7504a2019c37183910ded1c3629b85e90ae605945d78c61011633ac0b8816f02d6) (ReplayFast.packedGroup 6 0x39362ce83151ce938fe0bb80bf1c7d39265ce86e894e329c453f4e45880e391271ac42b174938be24a8a729c3729ec536c49514d938467cd88b89bff3e6c4bf4df98d063ac26d8c2130a5d0c6e18d8db0972b14fc5ca4d8193d612544f64cfd899e3602534c499091a29a253bca7714d212245324a77891629da61dcd0119fa11e461d4df3892a21da538c49514e12a2e5408fbb1515379666790d7003936d60e4902f09ca334a451c213114536a617c83489b3f14ec2ee402d887200b26c9c0d920dd36262f78f8a9b0b3ab42e246fb86aa1bea6bec2ef061a35ae2f9819106991aa62f983110d5135960628d5e98c704146314d4d8a7614ba662c3e3198932060978c809a97363430890cc9a8709dc2d683211ece1c5438b8fbf0cee1a146e082c09a7b075c7984d37863642746894d2f862e08ea2a0c3170a823daa693c5ef1a0b14fc4634baf808a400a5d4cba9175e43246824cfb835a14ca5d4ccfb17522eaa684c49113d52eee0b38bba97032e044b2837512ad2f0608b910688f7087c5e0436b88f60daa67fc53f1bf533be1bd8d1c99af3f248394cd5873a406a669c597199f109c6674afb831a2bea667c4250039333624c8a9687ff0f942ab83fe98c7318c62f85051889332629d84e7043214ba353cf33173d11661898ed4805b1164353802c998f019c3504cc5804a367a65dc037223d32e624a882e911f33bc6a18c988f9f223c7c247a5908e1e9406387ce911f125c4474cb7884e036a5f5cbeb176932ce03482430c4932ae16f8e8a99530bb485a47138e263d0a653c1b31b7532862678ee49923086427390ae836308640d84bb7976e0cca1fbc3f70ab9323e2bc8efa81d703ac1604c8d8426449263bcebf0d312126424848d093228da48bc9171096031c4c14875838e074400e47c190ea31dc3e04875817e03044984841875a016a41ec841091220f2436cfcb11252126438848910d91f46527849710e91e9e3d38849018202fc4b547a790361e9c06387d099170c84643c31f122d321664e86df1969320618d830498ff34647504c03892e205a5f4cbe9218a300a63bcc7710be03143ca4c77818e02fc3f44c7583fe0b6a639cbf518a2040460e4c6f832a01cc128413d827a41fa329c31f0e2118d65f184ad02be132a223c44702ce038a181c31f1b6503ae182830301d618d43294c6d88ea1c425bcc3231aa1143e0bd8c3084a3094428748638b0a2de222cc3e108b114662dd85188c670bcc431426f84de18ca635c021222530de29f8c3698cf0f345b54c618a72386a62cc53720c9179e78685e698af107c8524c4f8a6e41c2626c3e5205131262d58d3c988f00446c44c418b3a41f261bc30f210530d62df90508347068c107433f862e086a19bc337067e1772619c58d1e592de62c5859316f130c66e3907e985f150c7f24c198636302260ac685057d304e0988302981716d438381f71df1218618b8860981309fc7584c07816e407a602c1f11ee92f4e8518240977315142d48bb897a3426c36f8d12979f06ec69d40738caa186c0398e06896712cc83c4bcb88d610042364bc9861e3e8c0b18e4c978b154c2964bb99d8e1562368c5450da104c60348db480db01b40988bb88587039c1614bc3808a34dc06f4bbf91d212544734bbb9afe04b25dbcd4d057d2e9613f86f2973b06ec36a8677226a13ba2bac4cd0aea3b142974b9b9c1637ca5ccd02714fe0ddc54b4b97817e03144364b958bd245025c9c27920912e4618a8f6a871301147b6838880db01b40988c05044a304a5c4c089004237946f84b8780da08845e34b859c5e0e8a5c1c013002e036a5c0c94d16ff25141bd894689f713ec5bf80c1018e1f325bfc817017e259a5bec159007a055a5bdc53b1ee52de671783a696ef17bc73a4b738b3a29842cb4999930a26625b8c5370a7609ca5b7c4af20f12dae09090be96d30bcc7c34b658a7e07447b44b6386362d860bb8e94870342f47e98e4907023faa5aacf8f1a963d9a59dc31314c20ac2595c37b09d90b861868e68855f0a1c17080d7055d2c8e14382e11cad2c160bb8eec95f70c5c0ab451989c20e8428c4aed850e0b846b24aa5a01a156a551c313039e388a544c49514d129de24a8a76950b12545524847950a03040628846950b226c05f89688d6f1adc5e98bc3043e2f2a541c2e708d5267e2f983111ca1263629f84068da3133c36842c784960b1a463c59d2175228e2a190ce8fab1f542c68aa1114628146aa86ff0d1a1fb2451c7d51aaa1bf468c88a31aa20c8c46348a389362a842c68481025e1f5445188c7892a27e2451cd5522521bfa414c0911ae10d4688b8db7042a0d4409947ff864609fc0738eaa8fdb36dc191812f1caa1c423f1c53b224a08ec2a18ed88fab16f44dd47a9a08e04b23c8c54103a61c1a386c0ff01ba2d6a22ec45d06420c8c3f14065828e0192370c311069d1ade35b8cab044631da35bc225044231ba337c56304e518c60498e208c4f08740d3456185d20d222afc53b0481145e866800503c9143e15c81e48977143c28b859688b700540314459875e3842227c2b91e55113626f852b0a351126225846c888b0f8c69341e99b0a07a2220c08f00b50b1e0348f18801f087c36f40038a2a000c1d59105001d000e163845300050b1e28a8e73001e0e920d4c48d154503be2f185a115d9)))) (q (q (ReplayFast.packedGroup 6 0xbcc18681871f453ef6195886b213a402a0c0cfbd02ce0604096509d8642337a84cc37906ee27d244ac4531129425e0ea80450565425606a87a8a107097c6e7503f917a125c4154e419c820f3a50dc2f314c240fa410c82114ae306450d47a986220be40c587a89013123c24a8808a07f43c400b903e97773fb44e049cb9776272a83ec3ef204541de09b8be2a0e7039c72f4235807e08d254ec431092a103c54e5071879235e2452c7ff1539035e0ea80d705c106a64528499035121b6442886d0932226e2468a8e90db2214436488d911a226a837c30f04d628b2832c7090d3e0cc4435505784ee263a828c7dd06421fda7e1c24518012d9618b807516c93ee67dc8fc2a093281c76ac49513f5222e4458ed49e8306247a0496384e2068a4aac96312a9411e24a8994a06740cc4dd501fa05207540e4901ea0773b1c5505029862a38b415980d914c1409e6c982b0a03f0c546c98a6105593e0e1ce8d9290d73e0c24b849510d53cce24b87f28e73062479947378e721cdc6b84e69851239a2805d00b201b26a424c8852a017125c24a885095732ae424a8adc945f28bc4a349b1892a26c2801c9b30932215a5b4c1d716d135162e48d45222d2eee24889b2939305745dd81568a1f26744e487dd0a1e262a666c5a10bc5226e666889aa00308dc0b491189fdb12544d9488d892e12544464feb8cea1a0469c4fcd935e26f27e5cd170e121a7c82683ef1ede20a481a4ab586ea2ad27e4cd471cbe04047b74fc7959e29224d7c495135d061e19581871e813eee4de8855892e2152072c5c301c91b860c186e09f6303147bc4f97807e3e5603d815c927f24fc24889389f1735fc0ae4f8587a6383a7b9c0ab01b500fe01f804302b90d7626b8ef906ba3f82165c2110596082a7b8ca9d09322282690c49513f92a6e24a8a9a95a317cc6904aaf84d61aa2406c819092a2032413c82715a125a64b4848f155d3dae0ec81cb00393da60b884ca9ea30c547304f33895e132a796c9451e57126441c4f1982c61c3277dcd9319552bc62cd84d915e129961728a6494df21fc24c8a6e9de336a4774cf97112d3b6624a8a3c9117125c24a888a9dab451c44c4a7d94fa1254537495992b212544b34827891e209a568caad092a2b42764c49b1acd3b1e0c18311026a3afe5be807b222112ce20f84b29d13006c10d4e5783060d32728c5db212d393612a856a9c5f3554384869f066612e4388483b90763ec267fc26d19fd37ce898879c8c5b18b452b4ad38ce2099a4b4cad309222a5a4adc969092a256a452c8a5091622226d4c4971f2935a614790b89a1336ec7448dce9953125455a4c8d892a202a567c49514752a4e194899e95032a4c5674a7b863e1a2253cc2870cb129961948a3181e60b42157c1d5055d138e7b38fc72069108621084e2945b0be44a540cb8202032a4a6c1b316a91f5e0728a728f5f1544731460f832236a224ec68d02820c12072ca6b1fda127430787d71b0243f44a6832304fe12dc09d8d691aaa1a24755849b0dfe0fbc6bc868d179610cc65487af0ffa29944a380e5145a36ca3d7cd550dfe1a3419185a7145e35947598f9d1ba606cc3d7821304dd28be24a8944929b29ec87e85a710023594654894c8faf1274307897f21fa16843eb8ca9123528b624590e4893b12d42d384171b022a0424e8a311ad21724818849b093e1bfc5168a2f0d1a3ba4071449d827612746468a78893b04ec13f8d171ad24134755849d0dfe0fbc28787ff01ca1a3424490e521253236287849c95033604307832b082e12d470d8a81168739445154a81951204ec5408c8d128e0bfc5a18f151f3a23a2540c13b1502323607f849d84fe345c6b4904d18623aac37f870907de1a3434f91172126373c121849c951317bc72647fb892a1fea540c27f1a2e35a461886ff093605d43468f4f21262f2c0978be315111f5e4d38d650fad12d625a89a694ff039c2528356893b024424e4a778be6063c370460f8c1e29ca536c2130ae9183e3078a6a929717cc764460f9b02252c09d8a6d14f6269c53f8947064635543078d1f1fba3b0475b87110dfe11d40db80990a921a341a84a6d9b02252c53684b514ee0c8c2d08d55092a1c4437f86fd09361a343408db7222e04bc240840d174a133c4a28f9d14eb1b7c543494b929629ce7178a809297252c535cdf31cad0b1e191827f0b42413468b8f710dfe1bf43848d690d1a1a0434f83ef222e0afc6e78091058d252e6c08a771296355437f86fd0d1a346453589a7064636dc6a8812f0936038c2408a750b2a1ffc80587fc94d7355437e8d190dfe1a3424a89a5064636dc6a8812f0936038c2408595201611b24a5cd81082e29c46aa86891eba1bfc37e87090a861a34340869f14d612544d3894b14fa323488b4a6b8b4228a44d29117206a426c12f86de929729fc51588e904be40d220bc4171296264a534c0251e3d252e20b832313b1124e249894a90ef29a443b487b8932269243bc87b091621da43ec87d0932124c535487d90fa124443b49eb90b612644f5488194e612644404059820a009c02c49ef9a1227ba756ca29092228c2754c94b09222512753c03b00c53a2e0b3910a929f3e9c4a747998f861e62734cb830561395e43c849914c91f0e06380c10f8539561bd87fa951312245444e51892a28a26f9c4971be5) (q (ReplayFast.packedGroup 6 0x407c4ccc3d1154126162d685e3182a1c5a35bc999064626144ef402d86561adc0d58c2719ee33cc6788cf9005a2f7a5f8c66f041d2f5e2db8eee977b2ef45eb8ada97df17d44634bed8a6e0c342a88d8897d7418418f832113052fa60ea8ea297c3162c6274bd786ea0de455b4bbd86ee0de454c44c98992231a5d6c0d71f792e4662380fc844332d4665822117bd2e1655e8a9f136a23e4520825f226d2db6435832120152b1613981a2873711a423785b71aad0c3682084df18b2154482940d781ae0c34230806c861b035c0368061212a221a176c21b2235035e176839b061a035c15981d50b3a0ab45628a610b2a21b41e890a487372e140e782ed01ae16741cd8b8503aa035c06d80ad01520c341768b6d0be6130c0b8834c970b2e140b4817105da167406b8d33158a16545b64b8585da0c3406b859d1a66165456285f3069a057c2618b6d890221b2562c6a904d60e6e4cf818f07362b42204c409079d035e06b81cf2076221a40dc4e50a690e6e0b48d6c868f0d1c8884183a07a2b820a7cba318b60414611410389be38f206bd0ef03060bb418682b31da2163c16e806d1d96040c104881b0a763d2411d81531a220d240b6817101ad040e1768ed10b1e3b2c235806d05da3b442c7881b0b3a0c3415985930512040c65d805f0736163c2ca814e8ff71adc246418380da206c1768ed10206167418682b30b1e164c1448cbb0ff609ac02f82890436164c186818290370bb418682b3020601b402f8e148ff70e743fd410385da040c1084485901e125440d410385da0b74186806d05663b44443902901b212140814183a236174c03d818321124442242c26b0b1e3b2c2ca839d08d6053e0c1814f08a205ac6f5414f82ce37aa06bc46b0b1e16546e2406d829e01b406b830d05da115c19ec03900c600dc159414f85da221c036830d029e062c06a86331f15053e80f801500c601b2096c14f090a2a82036c33d01ae04b4176899f0d5217cc186859d00da0bba096c33d05da035c562818b01aa03d40964ac585da035c23785b71d951a9e3538c1c956b2ad456c4a6586ee0de44774a1598ae2a8219ec8871e82221c2f982ed061a0cf40c48352867b221c50a80d7067a17cc50dc4070962132a50ac2ed061a221c2f98189069915962728a1b08dd0b168608ba882073b44106828903e503361c1911280db15942588d788043285403680cd00420b140818beb17d9220623c8bac8c3f2fa4210c107020a2f92090c12116d908d626f823485ef16ec26f824d0a3d0bc629b8572846b3d5c210801c819b03340818bb517e208845f740cd977a305c1108c1a812f025c066908481af0c3411a82ed01ae0bdc88340d785da08d406b84670d52080c7c3846c85df05c4722423581ae187c17882ef11021aa40c7830d056608d4856488181ae036430f82ef05e2267c354818f20022e42177c0d70c3e17b417784688c3f035c23385f305de11b20e2c02b044a381c30f81c485df062c06a82ee85c343145b64121985a0ed461440d7861a167417680d705c23b44159858f0b2600dc0908f728ff707f45c742e181ae0b84885846c85c3035c186820305da252c17b8466827f1fec3fe40d7827e0bb410881c9027e035c176888108d904fe17680d7061a04fc16e8e691fc23b5c236413f81ae11b417680d70bda401c0c480d705da0c34765858f055a075406d80a91dae00641d381d70706372472d832d14d604fc5d18f0f1e2104fe5d1813f17ad061e173846c81af035c16e818701ae0b847d9811d08ce17cc6be84071ed1035e186859d01ae17c473a40d783920bb418680d71296119c440c2e71dae34a206bc1d7158a07d406b859d08ce44fc2f982ef070603441518a6511022e1420383a9175104fe1d88c5f187a04fc5f04b859c162e142c68407175238342868e9f0a6929960fa8a64958b118c43e846308060bb476b8c39208a2b12440c0e51101446e2a9852ea233382c297511397521f5a7d9c2f11d96163c76842ef85de0c347d9834ca2170bb418691079d96163c01c82aa85ef0bbc1868ecb0242163c17b50fb8032005406d4fe183e6083272dc30d1cb60a1c1c34b85970a147a7d9c16d025900860118021176934a60f9820e98a707dc7f04c3999d62e8c1da8ce697af2f5c7888c53027e30e2039c19500e6079a562cba319d60ecc67448f38b260dba1c3c2ab055a010c6944045808a0e1c00c80da913716d417a85ce8d731ae42e348339136220a418cfb3106120be0c28b7c891b123424c8832891b20bc24688f2827b0c0c09e8dbe935726ac56250f18366347a86dc3231e8523d624a88f49133224444c839110f140b624889f4907b40b441e50af9f562592847c495115940b624c90ae8927124c41c4a47a11e291c24a8a389be742f46f94f53892e1eca5cbcf53172e1fca40cd02d10991e963d288471031435e6e08e5e8f873f7445e47998f861e6441c50c9892a1f6285ec495092e1e6a85dc49510b91f1624a87c4a173293424a8a3e9ea316747a850b59486125451a502d893226521ffc09507fd1efe1d687be8bff02842ff4efd8b663bf25c4c5a720592e1e12a8b8687af0f5c5c44517848a145a003c253000d13468808e8a86e70dcc26884eca15f12344a94e5ba20203f41458e5aa15333cc5d383b119e142760c281569f470de41bb8804830f) (ReplayFast.packedGroup 6 0x43ec2b8802d05e643ec17a80d7054a0a84153803b075a16741e7839f08d612dc022853b00de1774260911501b600f41958b6d19ee320c5d382ab198a33e2037c4291a6a143471d4045807600b417983cf073e0bd4376838f01ae0cac022905f05560482022c59d007600b415382a105e643ec5c183cf073e01bc06b84ff010e12ec10582550089021e1958cb7007a01145b6888d10d6402c12f82ab058e232a037c4df085234d42868096808b2db483285ca807701bc09d802d05ea011417980d70526021c01a8207040a07fc11987d70656018c01d8361190633c46658c9d17be08940ca8a650389021e1c180d7005a0bd402287d706560d8420382ac80df00b417980d7052606b41598035040e08140ff838306562db46418bfd17be332c64e8cf10062089404381950382193c30e814d00dd0ace1c1802d05ea1f5c02286df01ae0cac1598b6d21510ace1958e73075238e45b682b319e10ab65d38cf1076a33da0d6c02d05e642fc01682f5008a0bcc0d6424d8a7644e20d6c7d7035a101c16241ada1f60e92022c6df005a0bcc0228035035a0c5485f818502b906b60168045040a035c17a82f3040e07fc01a81ad04670c4c2af41ad8b3a187c2ca858f171e06b46c3803509fe1f5c1958b6d055a0cf464d4121970a203a022c383008a1b7c01682f305ea04840e782330fae14ec2038315175211b426483a102ba01d459d42338242011436f802d05420c5417982f50b3a137c29d87d7098a206a0d8c4df03de06c2090c045005a0bd43eb840709be0bcc17a80d70b3a206c5d48289053e11b480c83a109be069c74884b31c79025e10d8534808b0e0c02280d7005a0bd43eb86df05e616745b6846d049a1654144829f080e035c195802d05e62db4854844b074210cc149812104e62dc42648b3b003e025a090d0a908960e842dd843309be0bcc149820b1d222dcc00f80490c6a069c11984c9012f0d940908421217a025a31ac52f1c7a174c31a424d865642a426f824c906720cc105451389be07bc0d38513210e14d2419c66f0a3901162ce802d05ea0bcc3eb84df05420114203881b97520934236461f8b3a0bdc23642e18c3e0b845af4421974e108462e46df805a0bd4179846e8a3319bc28c83ce8c6739cc1d2801b185917068098519a20a0eac00d8369189d11663fe8e5510010d865f583e906f20d821b1ceb519690d8616a905f1a620fa2016c02d062a2eb2110c22119090ab615683e906f22faa19ec4590dbe32c2159cef106ee0de441942ad977a3bc47d1837721320de41568a3316c6220a156c851136a1f64582899483af075c191832113b5075e4c0831f132904b66678480805b04b4016859d16ed03563d884950f6500b606b8bad01aa04b40eb845f005a39e473d833d1589075e5d680d5055a00b40eb80d30b8238b406b81d50b3a36d41b042a386c62aa20ebc12d08a62eb406a8e2d01ae075c0d9832b0fae305c66f40d5825a2eb480f8015054618cc06a818d1f290a8e5d6901f002a0a8c15944e18bd6173a22cccb118fa088c5ee42b3975a00b480f828905663f8422c83d11a560f1c61e445981ae0d821b1c1810d110a8e15181cf019b01ec6e8402d975a407c5d6802d019a39ec096851906c613845d6802d1c5a035c096845903f2147c2c68b6f06c306041b04459975a04b40c2812d019a2eb40168e7b21ce39e47168b9101ae0cac25b813b029e11746ca8b9f18a230748878bd4805b04b45d6802d0c6603540c689c8805b2eb480f802d08b204b45d6801507af06147ca402d819a04b428c802d06c70e74236402d825a406c5c780d7019a0a2c151851908da0f5c0fe80fd0b3a0f2c1e683630a5614942ee9139098235fc01643d78546084406b80cd05162eb40968519030a11b407e832b09fe04ec2ce82730a76231c26284c1079e05cc1af8151029e11745d38cf519e633dc1eb8bde8a3317ac44d40cd975a16740668e2d0392075411a40cd975a407c0968d3d002a114c1d0851908aa16741c183630a4a131470080cc8b272e6455a4511949a293c7ae8a4a825b2eb4096901e8a0f133c2838e8109dd119656b854515b10d965fd8b5d076a2fe21b1c59511e50d861958cde85670cf47f0412d825a13944cc852d0a763a2440d42ab97be33dc1ed8cf083032fac24a8489146e0c7c4fb412d975a407c5d6812d0302006c1b48e910556313c0e7826d04110aae0968bad05660aac2a9836706d206042ce83a10a22226c2e984690c6633ea159c12d055604b42a983a108cd0aae1ce855283030d9480f412d93be06040968d570b1a429a096c18121e6277c5d6812d17d239ec2ca859308ca0e0c1b78e7c825b060487989df175a2f5c84b838b06c604b42a981cf113616d428f85d3034e384a096c181142a43cc5d689df01ae2f5c84b838b06c60d8415982ab0b1e173c1e585d3042209cc299822d025a056409a8aa097af30f471682ad03aa034c7058c390b1a173c2e98e7916d32da428f8bc496d3069c2994a15830243cc4ef8bad070616742348c3d1c5a0ab40ea80d31c162f5c80f4181942a2da40308bad01aa18cc5f4818096d32eb450a8b691cf6277c1c18c3d8b26165461cc36f203d30b62728c4e9837103c67e4a1593be28542354c1787d2417c5f583790b42347260ac15102e50c065f59033091e0c8418049df975a))) (q (ReplayFast.packedGroup 6 0x840248d270042012406b85371ea2206406b802d0042012417985371ea201ac0668f770ffe0c14097810310de2f8c63688708207035c0168021009214dc0358f511eee0c142ce8143028a2ddc152807d17690336799879680d73d4442c849713b9012606b8301004201240358213043a00b417a80d70aaa03340818a1d139a1e2452c878b0b5a344c6a9868f0d221a34342871d0d32426c6a88f670666094c1f788288207035c010804900d6084c0668103043a155438886891aaa0fbc37f87090d1a1a7c199833101220924133866d0242450c183874d198d04864c4875b0eba3f2a081c9e1133616846a240cd805a0bd45588049004201ac10c80d71c5e1c4424d887314a22d94051ce531bc9012606b83010091021e2028344809300b417a8ab1110e00b406b82f30146033401682f301ae04ec2d085c90dfe021c71787090d3e0ccc198809100421a342aa87110d120fbc1248737009212544138a051f4e34dc819404993f226b40248aac810f1a340438a3913c21fd44cd848b0e221a243ff827f060a0fbc755809d813a4392043c68d010e2944248841f132a1fb44ed40cd8b421724384869f0dfa1a04287862d06660cc40488fcf104224443c287871556095c3888689091641f2051c887062a00b406b8021208231642a884df061a069c2268ff50a3a167c3ea85c90e121a7c0438333066205d412a856d078a082c1538f96810f40c42488a34809334dc7d340458b3a2ddc443403b85ea1f3a010cd3d0042035c01682f50092073c01d806f20be14ec18981830b523d0c38a871d0d1a1a7c04380451efe270c24a89b4810f1b5452e84cf019a3c1a022c6d5144628342678b2b140100ee01085a10092035c0168087008a151401d8688808b035c01682f5004201240e783130a761684043876b05aa171c38886890dfe1c242a385490d1a1a7c0228eed0662024412a824d0426040c7bf8e6b20c61d3c23a81410146362a081cd211411021e06b8087217204842e386ff0e121a3434f810282430c7c190898e820714ec18981cf043a0bcc344854b0a9a040c7bf8dcf20fe1d443a987e102f235c2081c6890a9a1c4410e898f0ec21d7c7e54087944a27541638a5e809300b417a802101ae012482f806f030616a47a185450e2a1c6430486d50ab6021c2678f07019a097c46b89051c6a2312066ca4f134638d44f4408792263ffc52e406f95be125455d4049805a0bd401080d7007616842e386fd1a321bfc34480491e8601bc7d384cf1a62021c24a842b13fe2e944d940878e121a7c37f868d141629344e08d37120501be654846480932ae42e387090d3e0114198825f11820b1c46940459db21442020cccf16dd00f656d8495156d008606b8021007701245f54021805a00ec022803d062a00840e782b10082150c2ca853b05ea0bcc037846b118e130483c812080df00b401d802101ae14ec17a845317dd012624a81d680830a2c144858f039e137c28d8cd503f6007403a82328043167401081c9005a0a7c01e8045062a075411a82f505e60f5c2354021808a0c5401e82b1007600b401081ff078e2e3a010c03d008a0c54066803d008a0c54158828b0276035c01682f505e6008407e846b096e061402082e108b9010619580868043011418a803d05620a2401682f505e600ec024821b0a86163c26f80d709fe10cc1cf84530a3e07ec20483c900823a2c03781ab00421172037c6891561012600a858f09be3fd428d846b034e427409a8102808b00b417a80450a86035c5b686890f9d0116022853b0076073c01e83130562163c13a859501ae137c01682f505e644947fa851b1c763354109846b03be0f4c2578481025e2db43e785a10b921bfc37e868d0d020c2c15f8983092e212a022c4ff005a035c1958b6d008a08040fb8da50091011606b802d05ea0bcc5b684ff008a077c0ff81a700fa01ba022c02d0076011406b832b09be13fc0d682070c0a0f2c1e683c71c821634110852b214a21b2022c0d7065600b427f8045040207dc6d28b6d00933a7411040458076137c01e80450a5e176c158901b19aa29841e083c700fa0122022c03b01ae069c28e83c7203100f601682f305ea035c2ce82a7054200f406c80450a7606c411a832b220211ac26488c7098205440fd8c150465054601e802d05ea0bcc2ce82a101b20a9c02281b10a7608d423580d3118e13046f284c9054a131401d8d93073a440406b832b016e137c28e851f0a86167c0b98151046608fc12a820704260f3c1b88aa90b921bfc38286bb0c12156c54e8a4d1382450c5054045805a0bd401e82a109be00ec06b82f30b3a01140ff83cb079a0f1c17b8e410a3a11ac2c6854316de0a8a022c03d01a6036401682a1054e00ec17982f501ae16740e081ef1f06011406980d902760f3c0e2910108d612dc25f84c71bca0cac0c08086838b167411a41c1805a0a9c0d6c0d7203104863448aa8812f2a7c24a8ac2810f2e9c62e8c8314d2309a022c38b0a261c3a01ec02d007a07fc10382a705e6035c70482331c122e0c27f832b04362db4110403d805a0bcc02282f5007a035c15282a7007613fc2ce8dd9078611ac262853b1066077c0d3806f8f9e16845b685c90dfa1a04195886b20160b1c77682bd174e0d8c08287ac808b00b415084df007616742dd8597083e225201ec02d05e6) (q (ReplayFast.packedGroup 6 0x171437f86d51e623bc4072838318f601f462d8ce717b6052c27580ee83eb0be40018f310b42171437f8ef10daa07d4742888a83eb07d40dd883a835325946a389bc828b05140d4855120cd051613881ed204a183c7288319028908ce02685fe8127024c22242218ba60bba0eac13b0f8106a60d4826f1a2209c461b8e09041506a64438f3103aa000c0d441d58be20754200873883ab17c42d080031e6207b417c80e50e720fc40ea805312c507b67988ef1000607b42d081f581c240fc6d5883a83db000c0e741a9891a06a47ee883c83ab171437f87050d5e0ef47788a6506f20ddc5ce8950839f3f7441d40ef89da0ddc07788828393423c45541c5914a27fa0e0cd550dfa35042298495101a27045658c49158106062a28ece813b0fbc04e41739d763c120a2c5430d1104760c58352808309c40204115831e0c4475f40f985ca252a07bc1910ac1036e1c284dc81b3280c06287ea81af445c4fa40d3800620ea066c6b7082e0e4416a40458be61772020c53d1bf5008624890f48007033400190ed004100b6362843e8007011418a80cd0b3a000c01682871956388c06c80d303920472001c045019a000c2ce8041005a2a8c1438cab01b2034c705901f01ae3e6c55840d7956216e47cc836d2022174c5b44041808a0c540668003005a32ac71180d9039202d40208aa8816b16e4270404581ae0334022802d110e118c22f80b481af011422a888681a32ef454540b58b72173c2f58468815b07b417640619f0a0d7c7074049802607ca022c7cf0007000c5518020800734f40668049000600b400ec5bd03e218da001c0cd00420074001804503aa0724143859d0b7e335c16b84e501f240ba022c049003a07240ea8173008a170c236853708d62f2c2f785c080070074010804503aa07240248287019a16740308cd70b22000c3198c350735000e024801d03ea000c18a85371bf6221a001c59d003a075401082870392018466b81f50092170c00186331c1616741438cd70a6e3d542b284c116b1000e2ce801d03aa008414381c900c2335c2728591034e07d40228049019a407c2df8287070e39940b884510786000c2b64061809200740fa80450b8611b429b8dfb08d501160108045050e2c8c07b814501a2108c0b480b4808b007403082a900423b9c022804880c3008400e81d50392012406680d7015a150c06d817300c2045408b908d05a104562a18bf10b86119c6b3868909360c647a7811505a101860308519041d05ce701838b21a230b206dc0cd003a01240108d590baa07d40fc82f101b637b485540db803a008402481c9015a086c2a18ee701ae0754143846101b6333c0c081390cc102b601080cd1ab2175400e81d5009214dc0568173223214bc2c58d6882e700740e4821a81df0dd41bc8888815b07d42b5401d804202b42df801d050e03347168e5d00922e0c87d821b14f203bc0b981c10b222e0c10d81c501f639920e2c1710006399a0e0c53707a614c20b9cc41223a313a077c41f035a111c73240db8b42170c2e286fd1a32121c424831f01dd02b600e80211c460a1c0668e2d1cba012429b80d7170643ec10d8571015a00dc10680db039e14bc29883d30b2206b4858816702de120206dc5d50b860eac0e040ad819a008472e82871c5a007471180490b86167406d80ad1796029c87d8b83038a05cc16b41c5a1f615c42ea85c31c9e38c40e0c1c108d902b601080cd1cba0a1c716801d01b602b488a849b014e2e0c10d80490a6e06b4858852f0a86359a0e0c3cf03fa0bc20a2c2af050e167457681ed023b382c66b401d819a167406b804900420a1c72e8e2d055e034400e8537028a006c0f684e7023a0f4c0e2852c823b070408e4145819a167406b804900420a1c72e8e2d055e03440a241cf8cde08420a2c5370436446400e8144838b19bc104411d823a221a0e0c171146105162a186ed028a19bc3fd4145910e3b2408ec11d1e9d007670581450b1a42941e8801d03da28c40d6c16902e212020c0c01d07a22e6a0b9c3d317c105466d382d31d05051666981ed0cb101260108287019a43ac0108287019a012471681b3028a00840248287019a38b40a8804900420a1c0668e2d039232ac06c80d301ae379424d8f612092170c2f38f0b159e11920a8c1c9036632ac06c80d3050e16740a8859f1b69054665580d901a60a1c06b859d0b8a1bfc37e86d51a8213bc2798e85099a15ec1b886c11df6379466783d109360dbc1c7843b216a194c5084145828a3e9c7dc41459f8a1224542404980420a1c06690eb0091048626785088093035c2e586fd1a321c14304886b111a222c2a290551ffe012446640cd85be0082035c04910be12644fa4049892e42ea01dc4951409008669e80d70076008402485371ea22db201dc02100922a24016803b004201242f78d050042012429b8f51201600b417a82f30042012403585371ea22fb406685a1096e09fc0908f770ffe0c145b08145058e358c26786ff1d6e1c445d2908107de02948724145825e227c5f181a8824304843cd84950f3904866018d630dfe127474a410384aa3f62066c0cd0fa62c1442540cd8a6e17bc06681031d2a05dc4338d630dfe1bf438486d51a321a7c271840110ba32843eb410396c22192066c79509321f9a035c049004214dc7a8806b01ae00b417a87d080d7) (ReplayFast.packedGroup 6 0x25a48198955104e16b413b84cf17ce32fc38a871d0daa1bcc34f8f0708560f645488a33097a3b72090c003110e16e41758f3f051a04840d981d1014606b4540896912aa209c0a882751a7506b617581f102de06b2090c88705d604840f881ad05ee05bc18a4121910e25a479f8a81051a0bac41385450b520b7c09081df05da09542ad86e71a323d0c65f831909360c564f2907885db0bac10442df8a8a14ec18b86dd0dae1c643758cbf0ab6126c12a8e531bca01d412042d38042218444342d184be3f020d2c5b50b7611b20c5c7990ffa21e405f894680c3018463041398b3604e2096c53f1a5d03de0018a2e81e3062c17c831104d605c40b5834d1a360d1a02cc9d700b2274206dcf3f0a721364171800301b60c547988381008204b40e5828f01e20b7c17640db81ee14e406d40f785c60694168853909b20bb2079c3290be60b8c5ab82d3078a35ac07b85db04e203cc1d043c580060102169c18905c617cc5ab82d3069a176c07d83a185c63dd48588c0501590e7e74e8c68873b35246df439b8b5a0afc82e8d50871709dc1908d4e870f0d946ad437f863e30c47b28fdd0d121c443038091049e15147c0436f85f62f221b6d005024e258a1b2c1b31e610d8e48d81bb117104f634f867f0d2204f21b0d0b3126d0d2e1a5853d0bde15a42938f0309ee3494023836108fa057c7a74361895e12040e58cce86a7072c669434b86960f24630434b8a7a318426c8e6e8693091478e4313a1fe37e2054c15d02b202a4884430d80062552185c48f20590a7e6808cf10bbe340a117c57d053e15d20e7c17520fd061e74e8e0e80f306ec03c407d8376386203cc003125101de1ef83d50ddd017e0738c2480830b8c0e7807d030e0eb454185f300820c4c03c830b061a017c79882030d52037403b8bf70f4a092c0708ed3045e0d2a186c2e319320ad4107820d17463a7c6578d751b1a1844186407985c62abc03c430d98d6385c5ed412d85c604b2185c2e705c60c3454141cf85c62a0c2f9830b06520b8c54185f305ce267c5ab8bf70f4e1f2c0e780e080fb2a0c2f982e300fa0c2e18580dc80fb0ca4171899f03e20d242d085c50e0a182403e825504e22fdc3d2824b0ab501f62f982e316ae267c0d3807d17ee3b4c070434985c6267c17387a717ed0d1600b801103b9092e3d2854509f5066e0cd824b02610cf618b8bd280f3330403c8ef2861f17ac7cc41398a722b42096c53d070200447e9910304e20c3c194834902ca3184030813902590c566308f3115e20dfc7b543138b7a360c874430f8a5214ac83a42d18b7a07c4168835d18c10b96431904509e90b4619480fb05a10b4e13882d2851b0a34172430d8be61f3c185c3110652395a0d6c1ad05a10c061bc895085ef05b40d6cc3303590bd60dd850685e71afc21842f192aa06ec01042ef8bb614ba172c1c719210b7e0f88f9e8087010c0ee42dd8432028a169c18921b10b1618b9068838b0de41bb8a32838319dc34680d6810b0214323411d80060162075c31105f2047206bcdbf180e36ca02cc1c5038209ac1628059042a035c17c818b06920c6410a82c501ae062c07f8d550dfa1a0468c86ff0d1a168418882d31b7a25a48198491091e3d0c13b8a8701d627d2169cd550dfe19dc10a89bb1a8e02dc83540d79aaa1bf434086ff0d1a087416989692066124424780d713ea0c8c8718a7485a7355437e86810dfe1a3433b89bb12d2351c4048a050646438c53a9116838b01644aa41c180b225547ee8021804223d447f4059838208541358a7702e207040e283ad042a063c1358a7702da0cb409d8d7920e20f348278b2916922bfc02c8b1c838b08540e0826b038a29da159c5bb08a216447bd41c5858a0c6410a82d309361c420e0c1c5058a08540c785f303820aca0e2c2150be60b1416b81148383095408a8ec702d635e474383f11e5e114c5dd81c1038a2032159c2b304290b5e0b58e4485a717cc72242c79fba2332162c537042a398c2a1908d04e217c437042b394ee0ac60b48114855f33cc2828c9c842b000c10a42ad9d0a31fc36942ab84f2415a152c5371f25090e878806a842b01ac0f6c1b31a3e20ea0a2c6ff0e1219dc346869f027903be10982a880d707b4001814500d620ec4358fdd01de14ec6aa87090d3e1bfc3468677042a125c09e89f4842b355437e8d190b42217444182791d82090c2168602828b000c41d82a51a3e06dc0a2821d0932125410a42a98a864492121cf65063e29b210ac85f0e4e1ca42d08f65063e30c43038243042a1c4434480911b460fbc31142a580d621aa151c93b05433f7446e429f8426418a145c4970e490a2604880ca84df14dc761424d8a6e1eba035c06b110d08d6405881506ea20020facfa308b107b67988ef0828b051441d406b9e623bc403581f5028a07b20fac2e30be60ca45ab41ed80d60b7441d414b914e039c457406b9e6201ac83780d31de205167ee80ef906212547d7406b9e623bc40a280d31fba000c077900b0b4e171c6d586ff0e0a03843468609061e1f8c109911700d505160a2888c81df03bc8378003028a16842e286ff0cee07b40a58f311de2223469890bd1ff20f6440241ed9e623bc40a280030b42171437f8677111a20ec445900b1ff234c48108b8907b2220a0a5c4fb0f9a351c3ef40ef83da06440fa84610b42))))) (q (q (q (ReplayFast.packedGroup 6 0x89c86785430ab609640d985f70e2e0ad42d085c70dfe19dc6dd829704f6085c3328693064e33322fbcd3f0e02391c14b437f864624b2033c06706fd0df6033837c8be3019c7e545e780ce18022e4c0671ded170603386308b7f019c71045bb80ce35ba2cfc0672045024e03380928467019c119458f80ce19122bfc0670c4115ee03390d28adb019c71b456980ce31322b2c0671ff915860338f248abf019c2fb455180ce3a9229ec0671b3114d603385fa8a67019c315408180ce0202298c0670c4514a603386a08a4f019c312452180ce18a228ec0670df1146603386f683d7019c0f5451380ce35c224ec0671b2104b60338d72803b127400e8d550dfe19dc34680f7037601ac5df826d062e04b41098d811b7e0c2405b8511825e427224ec003145e355475986ff0a4203144f6418b818a3c2200ec01d036603fc2748003031612746aa86ff0a2222a456a88e88a233f744a7449d843a3c5413683830aaa2d245a08b45007207dc57f849d1671062e07f8003031606cc0018d550dfe1484796450fa24601ba286cb7f06030ddc1804507897e008227ec1bb1d7a3e3a221c463004102c622180b089ef2f1c5c3822318e113ae2e885d9069e366a272d00f01b90b3e08c83c30896139400c82cf09cf166423642a785b20a9c6d044e5878637f2057cd9b015d138e2bf8dc289b72e345d5850517650aae15584da88b7116c1d244e18b5a37321ebc06707ad02ce059903680cf019c79e80030d1a13843ac8f370e8d138634684950e863cdc3ab438b86ca3e3a145c68b1b9d019e2718067004101a6062838a80cf019c001845508c617ac79a84e10eca1c843ba87591e6e1a3c3428c191f321d2a033c02109c6019c034910d0e661254398406980d21254145406789ca019c034c72909321da2033c45f00da13943a3806702721de2033c06700d206ec7a5875889cb117c0368f3508c6138627084950e3d138606284e1092a1d5a271c77f092a1dc2270ce591e6d1376001893a898b000c4a8435d8a86126c0ba8255199200fe18b82dd007e028a152c0dd049b0d74262420981fe0084024c0f3054a093413889630072018c024820889b70a5c4ad44c988a60082262cb110bb902be05880af0b2d05ce0b98f9089833aec78344bb9b7e351c45a42d38f260b4c42980c5106912ce001895a893b009c7e1448d8006259a243c2770e16351a23ec3171b3d0bfe00182fe88d31f9c24a87e8884312dc01040d581aa0dbc7cd84e9070604fc7d1845d065633c2164cfa100f90a3e2a88420819f0a3c06740af815e0b22232c3210e21116618f822e824312d40908e1a88a300946a58348889b125451541218242111e1878020824300845398d550dfe19dc0908f3103663acc14e885b018e27b2090cf3f027211145388d550dfe1c1433b860902422764464825f1ffe0f4c2a18fe513e1111671581ad10f910a61888e76833702440cd44238b62151420542e58a720b9467444218b6a17a43d185371f190a3629c828c88170c8481c44098b8e1bfc38286690c12089e11388a31ffd1016263840a87af3c1c36a86e90da634642a28f430da232fc35890d50ab50f4e2a28e9887432d2c1d88b4887031ef445980c512090d763d382150f9501e603c88c4869b3324051434b88aa00821a3c1ad00410ca648b829c85930b2407e431b831613ec1c887c8862b19240bf430d892a204a185c4fd09ea136c7b542f7a11613da178c1f706b906b62f78f310b3639d41a58ee08227044c0d6407980f2274a176c4df1b610b7e001892685a7030405f891e858b10e43da41599a1e177c157407b82b22df403d429f806a02a2148c45f00410a3626b84f51bc6302a11fc7c50f8d07762d186b90a11074600d801503b9056e0468e8d004a35da023c5b51dbe1c1c2e78c0b008e379a03dc98d00f5043e2f48ecc80ef430c6f48076806f029c01b810f02b5071e13b8feb1a8d06b6053900882b7000c06f404180960f8c65986151bb900ee58b85dc804300ec0108041148e056c4b4825f000625540d69033038e0c6a0adc1ad2066000c4aa8041148e14dc0ad8ab10bd2071c7e0810316a9071e010821d03660bc47988a8082b7000c0ad8954836316c419085451dfd06b60108041148e000c4aa815b15623e6c4b4825f05d608741398cc282b700842e1815b00763f7437f8a810cee04866538f3081570b8c5a240419542221c010821d1d8d0086055802116f6000c558812102b61bfc33b803b12aa36fc05b8aa1110e12cc16280408243047409040ab815600840ad86ff148e2ac4443831700760c7c618817503820c320adc5cb1561048679f8a80815702ac01040b38e2a05d40e040ab95420b4c055403b861600ec4fc40ab8242000c44383170b3214ec79f81ad0b6a137c0ad849b016614bc29989692066150c1b585ad0bc2165c38c80ab0c12071c3f140b380060c5c10c80ab0362334a055c291016602ac82d41b1862e01d40b2816b02b1056e0d6853b0006221c18b8e5303a241e42068595026a2a04819895509060cac0d88de500ea2ebc11f815b0a5602dc146829f09d6325464185df19250a3613b85ad1b2d06b60018887035a0a3416e81d183a2071c05142dd8a760c5c120823d00ea0b72146c003110e095483c840d150225a48198955104e16b413b8545099e1bc20d6c49b1502) (q (ReplayFast.packedGroup 6 0x150c27f832b0c66337c0fd8158855b08a470d84cf09fa000c19085a91ece3bfc1568715043e1a3488b892c845316a41a38a710a8a102c1a38a7105ce183438e90db04522762173c01d01ee08a4121813f05ce0bbe1a585ae85cf09dc15a84171d61090e221801c8453007407285ed1dc63d341888a6a81ef007400180e5126e17b4771837f125a0d2c7a685af06223024077849281cb03dc07285391c3503be231813e81cb03940778a29045214dc538422981de14ec11488e681670c7c0599054845306ec16880ef0ba600747cc89a481df14ec072801d01de29c47cd8495088604fc07cc01d11d2008419389a70376115438180e70b5d03be07785d3003a12547cc853b11d2097c0dd8fc1134d03be22680e58a7603bc00e8ed714fa14e470d85db01ca03e4538801d05f601b42e9822906c63b6a114c5391c3609dc5e78bbe83cb3b5c00e40f9803a3b5c17d82a306da04fa077c06d145d0396173801d804229cc11480e501e629cc00e85cb0e121a7c538800301de03e449b83610d121c447f38eed0662150c24d88a902ea0954664803f129103e653982291c36172c37f8fdd01de1a3433b824303ca236407c8f6514f604f426f82130a860bba121cb43062e172c37f868d0cee360409ecc3102ea035a077ca7304520074072800314e2386c09e8243107221a442d81d11eca29ec077887e8487000c24c89450486386a09eca730452172c3848e1b0006079426b84990a1222a409e88d88a133f744a244d7905a3f7441c447b806a42fc0ae401d84521f5c00e8a6a888b03cc01040f98006386c539872f115223b40f288d90b42019a00eca730452008422285cb0dfa346437f80030a6e386c00e813f031a2efc18b826d01f2386c6c0868d0cee1b5423d80d7168512d624a812c88f7143449b8361045e13b206bc31f01ad11162e586ff0006386c5ce8a2e845329cc2748003088a0ad425a822914e238ac090822914e206b424942298b961c1430486ff0cd208a479881b3044e11ea25ac445056a13a409080031e7e22a223dc0db126d11162228a7314e211ec25a85a709ae3cc427bc1b308111376358835289af29cc00184b51e6206cc0e98d5b115111ee00184b508f61bfc33b84d71e6206cc7c78ea889af12d479881b31f1e24dc4a281391e5511ee5398d17096907660ec8f3087f30bfc5a243dd9e8a132a1e0c50519310e7e5e384f708f62f32078c11d1f7103ae07880ea85570aac4ad4061873e01821a9cf671e720fbc19082770d3e19fc306833106663e3c2e48d3886931e0479c83211dba3d9c1f78331012209242cf42a385f60822137ca9b157d04b64358021000624ec057831704de29341938a4f0b961c1430486ff0d1a19dc0968a4b13ba3acc6df81b3016e1f8c1098511061102be05784470546292446e8a4f1fba1372151c3270546293a193c447015d04b6057812d088e293a17bc09507c61482096c12d14920a8e1b285cb0dfe19dc001893b1b762772096c0af04de29340e88a4f025a0a4451541dd8b52151426786d90dba3a141a4850883a3151426782b50b9607741e98fa70d121c141a486dd0c12195c78d8fe307c202542a8412d899e09bc526854503a102be51980af149604b4515826f149a0fd45f58bb8854304b451580af1496265c2d885c70dfe1b545198ca105462922057c12d145602bc52782f71492071415088dd1cda1372150c26f149a0bdc524812d145602bc52789970b4e28cc1fa865104aa071468e81b3042a171c37e8d190542126c16e8b6685ef13740578a4f070e265a057c0af004107468708a32815f1154521899708c61fcc07385b50bd6173c001893b025a0bdc26f80af03a2443406e8b9717c90746001893b149223740dd8c0f03a2314a17bc0210bd60b1e22a828d1d9904b60968291149d04b6096899705473cc40d980031ab624ea096c0030522293c4cb85a70b8e1bf468c893b025a0a865f58d60825b29241488a4f04de29347ee88dd0a760a8452589970b4e171c38286090dfe1a3409685590a86177c89182131ba62772096c291149e29241378a4d1fba265c13b82a11496137c2d385c70dfa1a0451980210ec60f8c1fc84610fe604b43448eb10a863fd4521412d864a177c0968e9a854309bc52689970b4e171c37e8d190e0a18243b18fe3197e3d0c1e983e3012a0c94001812d1f5224ea137c021054233fc51582a3149e06b4524826f1496071469842a38b320a840d68a49000633fc78a893b14560e0c0e2846301ba2e5c5ff42a1835a292446e8003127606ec13d8a4f04de292c7cd89971f2219ec36c8e8484f7000c1518a4884df000c1478a4f004206b4524893b054200842f7826d04dd098669b8f8e830f09ec0c385cb0dfe19dc79881b31b7627d413084d70b3616f4244829713ee09d42cb8425216d09ee0c385cb0dfe19dc79881b31b7609840108495052e06b44f68a0b0af230bc6c242618b7a31840f883c11df109662d08408830f000c3c88f3109ae166c2de8fb70a72061c1e882f7144e0d4a114c14d1e61086e10b8a0683cb07944644217858e24c20f2c00313e6386c7ee892c829b08740a681cb043505360d985f70cd61bac15a90cf0a86156c2ac825904c216842e386ff0cee0a5c14e827b042e08a41ee814d005201c430e865703ca32bc0fb8c96842f06cc2fb866b0dd6) (ReplayFast.packedGroup 6 0x2bfc0388082814b081c2ce802b0bb217442eb814116522bfc052813b01ba03960a4803a814b029425b819e811301e4072808901eb061401040e580f207ec2cc834305fe160c2c4816102c60b6a052c59908d501f62ec85d10bae167457f8b29020e041401d8113163901e6230802080e304141038afe805701f4038802b05f22d12015c02b0b0a16647f7846f005601c403c85851fde17440c48a1a811f081c5a240898b3617642e885990bae1674152407984e201c60388b4501ca366a038c0fb005616142c485d10b3207c47be8ff7224e058c0b8904b08de159c265402b80e200ac2cd85d90ba216642eb859d168a0ce41a18b47165209ac171814103f6081c17c807916722bfc24282b90107041c58e803b014e059c27240718042115c229859907f202942c285d70b0e30d47398bc4805702940388ab9014a01c42e587050c121bfc34685850bae446c0478083161201f459c82550ab615741f280f5011205040158ef5092e195424a912a81eb01f459c82130b3a259c7ee8901045a08ac5848b2f141202240ca83091ba6445c2fe408f814a01c412a859b15ea172c3828609011e2bbc1fb8ab2811f01c42cd85a115ae16744bb84571046359450f407180e2161405285d7223603d42958b5300fa2ce42828b4b1ce60f0c5a783ad0a562d4c129859b0b462d142e386fd027e05640a085010b3616742a2897915b23e941038413082a2bfc047856c82b315144e8413f969e0eb415a8b450282081c78e8aff1b1a0094308844081eb02942c285d7178901c605280710157154c5a94083845a02aa038c4cf0b0a02942eb911b0a8614b40418d630dfe1b5407a85451ac61bfc5a2859d12b62e74038890281eb3b940ac4083892a2d142eb85850a8614b488d80ab00e308b41158b09165e00ac10381fb15fe2ce40418505169639cc1d6805b0c26186c038813b042902ae13980ab0239029609f859b0bb217442cc85d70b3a081c0cb80f5006e02941264197804212c47938e01078e00541d241598042114c00e413f827e05065978201168904fe13880e500fa16640d9820d1b362ce40278aff056a10cc09f856316a6094c78e865d0cae1aac0a0846f097e131c5a88b2907de022c2934141875a0f0c1cc8b4a827f1324081cb4f15fe00744be8d23076a2d22072c457004102962ec8e8a80fb07ec5a2401d8006007401080e50b320294568807d14de079405240ef8b560c8c37a40a581de276400e8021048604fc05280ef13da28bc06280ef003a00842f584b70eaa05447cc897e81df03bc0ac801d145e00842f58197063e11542d78463027e3e640a08e1b020629c40e989a71fb606d20e9c5ab145e09e407280c5081e43fc6df839d0e2a19d410985750c0506d6010801d10f24434474410380420074231813f08aa16bc2d5831f145e17ac25b80e5020606ec0da826d117223a439780c502a106d6010801d08c604fc22a85af0b5628bc13c85eb01ca15cc2b584c70a86178c38a8a6b21fe070418b88e8832f00740108463003a00842f58f99027e28bc13c84171326008400e84550b5e0c4c51540ef81de125c09640ef803a00842f58f99003a28bc010887b1eb603ba0acc07d14f905461908277053219dc34c8333092e03e20a0c01d0b6a00842f585cf08aa039438382f11dbd040e68481031ebd04865c58c43020a303207cc3210d061a6438a8d391d620cc479c8f6704a6024425485e681ef10dc2b040a588aa16ba03ec07d01f2000c0ac407d81f201f4001892c80fb03e403e80e5014a0d1c538854521b6138438a87170e3a000c34686850d3e22a407b907f03a63dfc0a0831710710296191827f01f201f42d4801d1c36029409085af0006110c454813f172a039c2a182c120ba3a82052c4cf064601f42d48a710a8a436c6d38f291772138438a804f03c22e941eb842b06b2029401982ac82430d2c00e40f980fa007407c815102420d1c70d8443027e0bbc267832304ee16a46048a7f0d06183433b868d174a1c747c78eb91ba6106c75081b7049e0d42090c0f902a20c8c13b807d0b5229c42a290db09c21c5438b86770d1a1a147c78dbf1ba60afc0a18099032e078c010812108e20d42090c877024223aa0a8c07d177e27ac4f78121a21a007207cc01d01f229c46ff807d01f229c4090801d0b523e6c221836f172a04fc4c984170a8640dc7508e3f02ea1c54427831703810486708801c81f301f40a880f911b21b8c0728429003903e603e815111920c7c07c812082a300742cc815108fa29aa0a8c01d0bd621f400e85ed0bd617544f78ead016715142d480b281f3133c2a28ea10e262a945dc87150e2e1c6404881dd097a1b5436b865d1e0e3c6c34a83d9225901f60da807d14e203e400e8121179e06ec13a827912fe16e41758150837b097c7f441b5800603e40acc91b003a0c3c754407d81f200740018f9b123601f413c897e80fb00747cd8003088604fc151821d068e386c1b1891b099e16a403e829681f305641148e1b099e000c2d4801d01f229c42a290150e7e0dfc496834b1d42369c5dc827f09c216bc38a81bd036a1bcc052840f08321b5478382ad87b20df207cc4cf00060ad410e85a9003a110c09f82a3126e3e4413b807d8cf619d430186d900fa10ac07c4159803a108c53885e906420cb415a821d01ca0ab42a1856b066a))) (q (ReplayFast.packedGroup 6 0x2d045978b39079a091c0278b4f05ee35ec22781611639015e2a18b450d1200140068205024a00d40ff816100562c245a08b2f167231bc58e400d8a863b24006404b8ba2175c2ec803a80832d14002802b0b0616240b88c7509d5007e002859d023e0372006c021168a00142ec85d109960f34095820508f601aa003c0050b36361a002c01f0b360e0c0038b45003e039457f800516922ca42cd8599003a2ef41d880270aaa00ac2e885d7011600342b58b4b0a860b3c58e810500ae185c33986e50d1100ce04585ba803f001c00284010041001e002802b2275001603e801d00f20014015800715fe2cfc03e800d0066007c020802300b618440258599169e155c5948b39020e091424285c11acd010600f80bb0056001c57f8b3f00fa003401985990b3a01dc0208b35164e2c5474980a71636367415b82bb020a12146ae823e8083166c2ec85d10bae1674594803b1672037474982a72146029c1188b1d167a387c0828041168e05c45a8401f800e2d3c006802b000e2bfc59f807d006617642e885d70b3a2ce400f861118d6016c5848023011a00ea00fc245009605942df8b50800b00ac019820f00ba16642ce895b0056001c57f8b3f00fa0034019859b0bb2174400f824500ca0cb417182f9069e09a402c83190ce209dc30a86571c66016c0028023004e079c14d85b10cea1a041608ddf163e2c345928f6d100501960068007006601f457f805d003e16642ce895b00ca366c15a8451169e2ca40388a63025a062c3fc4071856a0914025801d0126367419787110b322b84242817b15e6114c574840f1b85007e0158b3f166a2c84038809f0046007c0918b0e813f016c30886170c5e19cc3728b311b5a16642ce895b1b360ad41668b19020a3814076848501d2169404f8d5c80e32c8401585d90ba20be41a7801f00b6186434a865b02e22cda00fc59b0b3a007c0118027161e2ccc70180de80bb00ac0038aff167e01f400680330b3616642ce80bb00ba0cb417182f9067601640558b31048e09a4338861518d6016c01180708157091413486710c2a195c635805b000a008c0558b130572058458540ab8b3a03740b081531602094458340718b3a2c0c0468b0e80bb00ac019820b00662ce405d802b000e2bfc59f807d001a091403882670ce2185432b805d0a2e03fc0554071801a02ec57f807d0b36167410e834512b606cc2ec85d10bae01c46ad8fdd15b2274417482d9104a031401d40718b3216744ad859b15ee03ec08190cd00e2184427e8d8d09a6079a081c023004e3c5a07dc59b0b322bdc2ce895b099e3a1427e86db13ae19fc1748811053902ee0158033041d02ae15a8d9a811f0654027859d011e254411f80bb0b1d023e047842f1009023e06280b906f90196032807d95fe001c03e8b4e811b054c06e407d8f7e01de019807c80cb01e400e4033800e2d3c0478033043a069c0158b41165e087c59e4033811e00ac57f803300ca3444165802b000e2cfc0258b41165e2d1c01282470ad22d4c2958103169a0eb41ef857e80cb001c0198065075a040a032c02b011e2bfc5978007167e38cc308865f00562d045978e8d167900ce57f802b000e01dc00684ff0bb2175c5a7808d16a614545a5897d00ca2d140fb803280ef00340038aff00ee14545a78b53011b0234597808f83ee2d12046c59b011a0eb41da9132811b00942ce855712b609242cd8c01219a06ec30c8ad90d2a123c1ff4077800e2bfc0f7800d09fe166c2ce8b4b1f6a25f403290f9165e009486686110d4a0d6c5a6852b02b62cf2032c97d079e0072019c241165e1f9401290cd169a37dc6f8400d80562d02003c065075a2bfc00383c9006600ac5a090cd0c221a94006817107862d2c1e48b4906aa0eb45a883eb072a10e40b68b1c80cb2bfc00e800d000e00ac03282cb041607cc00d8385074a0e82032c08d00ca2bfc202800700562d045978b2904223ed45a9807704920fbc24e8b1c811b003457f800700560b2c00e802b0b36082c08985151d22006c1d240658a0e2d42006caff00ca13fc01585850b06023c05583ad07860f2428f8b4b16922d041aa808d1c66184430b86a50ce60e5c1f58b5102ca003459440e58b320392055c08f00ca001c01585990422082c0f880ab01cb131c69640ab80562d045a380250bb217442eb8b2909d60cbc07f812301ca3752052c59908de11b425f8f26811f001c59740778b3204642244065800e17440108aff165e00945a3802b16821764263834f16520cbc0478b4b00ca01da047c12d0b360efc1e18b49003a0dd40e28a3a80fb00ac105400d80562d045a3800d04ca189c59e407780562d04123808d16960e8402d857f0c2e0fb41f3867316a62d34006852b167900ce07d8afd00662be2032caff004a00ac5a082470b3617642e885d7165201dc1f38b4d0fca0d7c584857100ca00ea03bcaff00562d04046807d0b75001e20383c3080e0eb45a28aff03ee00ac5a0808d169616142c1851f1672001c0554071848a07a4866402b811e2bfc2cd8071070600ac09f8e0d0b32029407f8467096e05042038076828301c4015813f1c1a31641d44077969a2d3c03b8b48827f01c400e859b02270e0c1d040fb804e009459640a580e200ac2734089803a166c5a78083875e44ca038c07901122d1410380a50bb217442eb859d1652) (q (ReplayFast.packedGroup 6 0x8425b8077137a09dc02e8a0680ef0474033cd550dfe19dc7d840658f9606a46a388548097170c025802121fa17cc22b80eb080e0f72025c03100d606cc6ad811d1f750106002904e806f12240054031804201b4018811d1246169c00e89790b8a1bf434087050c1217cc01b8311031e255c1fa81811b0a15744bb854304aa28b41a7823f063205b4388849b008225b41598965071e0dd41db4041981224d201bc06d023a210a018c00500da0474010853715a2210a005c00b006e2912005c0210062002c17d8aaf0bda0454188818f200a0b5c148800a806f000c7db80370886002a01bc42100ca01f4025800b004200dc2aa834700821e0c56380c502a201da01bc04b13560224005802100ca01f40338321011a031481081c70cee013c34c845502a20cc412f8036811b002c2f582c7158d0226010804b00ce02245658ac9084626e2044c04b1356002c03280c500fa40840e386750cee013c68c869908aa05447b383490a8a00da03ec02100fa002c2f580670376019422f801d071a2b2c1688f99137101f6005828f0016019c0dd806500fa117c00e838d1d0a2b2203ec6db0cfe36ec06c829c80f309dc190867880cf008403c807d117e1cd425b806500ce002a03ec30f001501e6002800b0bd611f4018407788aa2b8a033c8fd018a054422a890680cb0c34403405b8122167a025c44700170194554800b0096087402d80891aa9018612a801e8097002c0308a171e7e012a030c0770097002c032805b1219002e00280651552018429b85a10062008478a8f510016237c39a88d11162019c5f6890e8017001403c803100ca2aa4030800b0a6e00847a8807d124209fc49e8f150aaa2fb44b98d6300963e9a03ecfdd155101e6554800b00ca00c401085371ea2261c7ce893280172aa42e587090d3e1bf468c87050dba1bfc34682b50b4201942aa8061006204ec03c808d11be1cd44688c311b9e29ec785824901220fbc03e8531026218fc00581a10266424a046caa90b9601e4018806500b6022429b80211fba3d447db40898dfe19dc032855500c2294c0018a1700e225c203cc0050062019478a802080ef01e4001807680fb0c7c83183070afa0a1414181330c86363c36781eb0102153c028850a80f300c418b8aa90b961bfc346867700c204f45b340779e7e019429f8aa90b961bf468c86ff0d1a1b540308971127a258418f822f1656254a032c00300ca25d40308a551552172c37f8a190cee01c613c804b052d01960308a45155201c403b8fdd00f206dc032873511a23554384869f0dfa34647b28c311e16373c53d824f01220fbc0984065955201dc6aa86ff0d1a19dc0188317027a019203bcaa91aaa1c2434f86ff0d1a01dc0018061006224f403e83170a7602244908f7f12650226038800300c224f455481d1126625cc53d808383e2150c86e407d80c2000c49e8aa91aaa1c2434f88b104be373c499407180e2000c4b8806114a62aa450b800d863e00347b24079955201c468f85cb0dfe19dc6dd8a1680ef06cc03880031552168403b897112c233bc4a940779a3e3ee2038c06116ce2a9c79881b3155201c403b807904be0534684898680f32aa479f8eb311a101de79f80031162172c37f87050cd218241b2822680e32aa479f80030b4e3cc40d980710812356c458407195520e1c4ba406180c201c403b8aeb00e2018403c80f3138901e6018818f00c201c450b800312e22aa42d0831106460704725407780c201c47eb403b9aaa1bfc3468eb70076445a038caa9006204741718a93004101964fb8495140501860188139004101762d6832316f203bc6db85e3013a0b0202dc4d900c101662a185450a1d015e1bc801c80971c2434f86ff0d1a41fc6e78a6720c501064e28347138d00ee2a182ec806f2b8c1a38ae4806322145478499112500ae001821500d606cc6ad8842803f14dc6fd400d8b421a247608eb30c0e1524017821f0cc5001e0488512800b003401585d10bae15ac0038005168a081400283c707960eb40068b53000a2d2c5a48b2f03fe1bec59c4007800e003400285d90ba216642eb859d022e00d4236844b1f6a2d4c5a5808918ce101401d815d0495001e003800d000a00ac2e885d7003e15ac0188037075a008425b800d00562d4c58e8b41169e2d2c026824907fe02541f086950a6500de2cd801d169e020c5a54031897e38a200fc007000a0f1c89085d7001a16142964007801a00142c28599000e2d1400f83cd014a11b40ff904b08b5007e02b8b44800f00c401b801f1e4e001c00e800d005617442eb856f0b362d4c5a08b4f1692155c2c94037800a0f1c5a54031968a0e3c0068fb51e4e00140ff884504de2c7421c8b50803f00142e8859908da119c09384ca801b00145a28205000a00ac5a2812b006e00342cc859d16822cbc00f8381044a35fc584401f803e001401585d7079a00dc5a2812b07960f1c5a081ff167209145a58b4906aa00c45a783e1012a2cbc1d685d9047614ac04783d5169900de010800d168a015c002801f079a012c2ce8599006e442402084c3222a2aa2020c5d10082132a02bc12b0009007e5a280050256015c0068b45000a17642cc859d053e1e9c00f804a80af00345a280050bb216642ce81250236018c02587a702be17e2006cb45001a150c6b3868900ae0014102802b03fe) (ReplayFast.packedGroup 6 0x45e08b8113152e074454a802b13ea172c37f868d224a084c08d8dd30989046e015811713ea0c7c08f812c823300ac08b8113152e27d43b385cb0dfa34643828609043a29ec3448f0d0ab23a64123857a822f00ac10a81130b961c2434f86fd1a321bfc34680030236122c0058021008204b40918d1f0366045c08c80838b961c1430482550106156a092c5cb0dfe19dc346821500560084020812d02460c5c09e4123805608542e58021008204b4245800b00061c2434f86fd1a3224c46e78a7b1e160d7483f411b8056046c08fc0410041046e0158215062e172c37f868d0cee04b408d8a09027a123208dc2150006172c37f81130e121a7c37e8d190d1a1b5474281d1022d046625782dc822f256c04c8a0a8227000c01580210bde00140f6802b00d6035e18b853f01ae0082082c47f001500ae0158071888a0472015c02b1fba01c4082402b822601c4015810481f7096c18e402b80e200ac68f85cb0e121a7c37e8d190dfe1a3410a809911aa074446980fb01063a6207dc071042a00ac2e586ff0d1a1bf468c87090d3e347c04c88d503a2234c2d080fb0106178207dc071042a00ac2e586ff0d1a1bf468c87090d3e347c04c88d503a2234c07d80830d1103ee0388021096e085401585cb0dfe19dc34686fd1a321c2434f8d1f0132235412d826303a2234c0f8872d036e06fc38286090daa0ad42ef85590b7e0f8c35a85190a623264174846901f60a642be827d09da14d41ec837307f503ee06288cc813304ec18f8ec11eca36cc7858dcf01323c8c32186671d1900ae2d08071020a06ac68f81b70b8e1dec30386ff0dfa1c2404886770d1a346425d82950e221a241f78249005622d43958c128057137401588d480e3085401085371ea2172c79e80fb173a044c03890a1042d01c633b855500e1044e46d84e9092a09ea07dc113127224bc07d850d1a622fb44ac40fb863e100407d4113896a371c84785550b961bfc37e84950daa346410b8745063e3c2c6e78a7b01f60fbc12e82570802148400e86cf1942153a082c5cb0e121a7c001895b020a12540968217210622b2082c8ab1272420c497400f88c2003a081c2490a2503ee7768f890e2100ae7a383210d1e1c5c01583051ac203c623a800a80570c84347869b0e2e0c1488b83331ac23334097821302ea126c2a18481219e16440158d4d1ada14ba03dc375003900c60c68461133e05c40b4803100f635e2077c1990b1d03b670e8eb081d70a2c18140e985e619f2072cba90039038e3e582d309f6405407040df83760b2206cc18704dd0016002847c81af00147304045800a011205dc0051e2902ae0028cd2814f001419b40a5800a41b204fc0052121027600286bc812b00142ee4093800a165a047c1d510be031441b408d8b660b0a032c0c5191e3d62018c00515a1003e0018065003a00c42e1800f070602341bc8495011d023600e80651aaa1bf468c86ff0d1a1b54049808d013a26a429d8ee508b2260a046c5c3003a01940078d550dfa1a0437f8677070600c417f8093004212dc10a813b06420224180832b19b1022619085a11f1e351c0df8e5f0c0e0a243bd400f81260074032803101fe003c05b809f004212dc10a813b1aaa1bf43848d190d3e022404e90351bae11941908f67049222b43a2833307de0232044c021096e085409d8495012a413423283ef0111027e0188065003a024c007821d016e16846aa86ff0dfa1b5433b868d0d02027c6a383011a622f4484f409f813e247c4d482990afa3b92007c005004208540c6800f08fa329403a80a5000a08540108f150b4e171c37e8d190e1211947b380a70936150c1a640a79f6e137477540a5842a0c5c04f891f1aaa1bfc33b868d01ae260a04fc215062e172c24a86ff123a19dc346813d1301003e007809d012b125404a8f3c813b1f0c48f400f8b4e171c37f86fd0e121b5434686810d3e02741bb8d311dca13cc2be849517d6086c19882bf001e344a04ec5a70b8e1c2434f86fd1a321bfc34686d5013a0de469884f306a622ac69b892e813b25445ce88ee81130c842d385c70e121a7c37e86811a32022445587411dba0cc404882570bcd025648e8b9d1175024e00e8065006204b41bc85a1042a170c1c185c5092a1bfc4ca86d50d1a023c7838a3d0656276c0eb8db70076336409785db1bb5023e17f832b03ae3362046c25d0bcd01960188065000602340158fba811b3f1c09d80ff011a1d2449183211a2e3a5438886890dfe1bf4384849b07de1a3468c869f206a024412485e71faa127c4b6800b01c6320449a408d81fe355437e87091a321a047e680899bae356c01782770b4e190434f8f6f209a0c843888eab06a640d469c83ef049214040f080910a4e08cc789407d86660cc404885a7150e19041228fcf209a1c44036c3ef0bcd0196018804b00bb000c857404b9aaa1bf434086ff0cee012c10e805d00ce26f47e4812c80bb3554384869f0dfa1a0468c87dd0e4641443fb8f3909ba2a1c81a82450be1012e1498d550dfe19dc032813b0e121a7c37e8d1900961f743919051102a1edc3fb8f3906621a2474a825d04ae0fbc24785e680973554384869f0dfa1a0437f867700ce02bc4de8e5f1dba04046a3403180da00c4025811d00ba01de646881480bb03c408e8d550dfe19dc032813b0dfa1a0468c868d08e2)))) (q (q (ReplayFast.packedGroup 6 0x54c23182fb02d21e7444c8c55020205bc610416989f616a4062831b0f3e05f420786c50d921bcc38d84cf197e1f2c0d687a482b7054c06741598006054c22f8461015d055e27183568207015c286811b020602fc441408f811e11a20a9c0b7031e0c440ab8169016e01048568d7f0f52063c188815702ce267c17d82e101b105365d8888116e9051677e87168283000c4a0412b825633aa09fc46d0bd604f623681a50b9d00761dc801c826f0eec00e4135877a0072099c3af003904c61d8801c82570ecc00e4127876a007202ac055003904961c8801c80170f440054123895a002a08ec41f001504560208114823713a40fa411980d6045e24a80828227122403540f986421a6407c8332813f01f424a809e82070ddc00e403784f209dc01b40f3810603c60dd8088807b06b46fd8382801b003401e4059801a016206dc00d03050366006848480df003403740d3801a2272068c00d01a1025e0068096819f00343e740af801a1e9a056c00d20bd02ae0068ac2813f0034527409d801a2a6204cc00d1369022600688f8810700344ae407d801a2902038c00d157901b6006876e80d700344b54067801a270a032c00d120901760068914807f00345004037801a2642015c00d1419006e0068ae0801f1204005400d801a3cfc007400d801a00ac03b805d0b42006c6b2802b2091006e00d800f00ba00ac0968037062e281c1fe85cb0dfe1c240e0869f039d00de00d800300d6172a00dc0210082003a006c00f1e7e008401b801b001a0ba42e586ff0cee118400e800f062e0104346805d00560e0c6738375147604f44fd401b801a017400d802b1ab626ba00dc00f006e0c5c010818d003604ec07f805d0056355437f86fd0e1219dc340869f07d23de40e08295131601f44f1403b812209240364037801a00ac6d4400d801e3cfc015877700362924006855507fa1684007821d0d121c443bd803b0c0d006e007906f004100360158ad9149200ac02e800d140d003e010800f0036036c09c900b001e3cc40d98d5b00b9006e007805d1aaa1bfc33b838b007e00dc0328d550dfe19dc00781d900ba000c033849b0132006c0388f310366020a00dc01b00323792038c00f035a026426c81d900ba00ac04f90b51e623dc40a6800d119d019e0328d550dfe19dc00784d903b200fc0d6805d0e22359c2a1907b1e623dac0d98eb3053a0314063806700e2215c04f88a080e3359c2a18f31036641ec2d08f6300e220ac204884c80e313640ec809f01b1019e2139077026e1adc067846880cb003c01f805d086601940338071030e1224005809909363d8c798814d0056238c00688d280e3019401f8d550dfe19dc2d0800f00ba3cc40d980711e6206cc204904680cf019401f84970b42003c0338f31105613dc426406780ba00fc24b800f1e62053465c4065801e06b4446800f00ce003c1b2800f0866061c01f840f1aaa1bfc29c84d9035a017475980650912002c04c849b1ace1b0c3f78a25015a0ba41e040679aaa1bfc33b81ad00063cc40d982aa80770fbc01d403f80ba003c01f812d0272000c0798f31036636e4041404b890203c201fc00f035a003c79881b300ba168475988cd0812282a007c00f00563ba42e587090d3e1bf468c86ff0d1a19dc007802b0096292402e8003007e086a025c02101e60084015800f140e168402e89bd0646357c6aa86ff0d1a36dc0a188970622063c0e0400f813a017401580670096008404e800e80cf0274044802101460be4015805d00ce3232051c2b1133d027601080f3013a028c0158ed48147017404485cb0dfe19dc384869f0dfa3464346803e813b00ac567408980563bc202ec0d30042000c02e895b01123cfc04e88ad0a7204e4057825f07a6123438381b304b1027601b809d0a86022479890cf1e7e3a7204ec0891d9202660ec80a303963cc2044c003005642ba02ec02b004206b402e40839f1e36ec19440719f1e36ec45a406b805604b44b28897028a281a01fc0991b7500ee0488102805701c403582150056008405d811d043a00ec2d089b30eda28fc2e383210dfe1bf438486890e221a34340869f07de27fc84d907f1a26066c6e7403b80e201ac08e803f132a00ac29d89db21c600ec51e403f9aaa1c2434f86fd0d02346437f868d00e201ac10a802b023a075c66687110a86126c6648083130241fc6e7817504aa00fc4d5408380d6047403881d71eba1684015821d09ba2f440414071892a04940358215004204ec25b811d092a0a844c185a70b8e1bfc37e86770d020224001893080d7045c24a811300e201ac08b849710ba02742ca848900422dbc005409d892e217401b89ff03a227f426f85bd012600ac18b853b0b961bf468c85c3084e025421285f5026a02741b580ab0a8633244178cce815700ac74c825510ea0b7204ece3b1fe6120a041c003125d01ae015853b00d60274010406b822e1254089802b0a76045c2e586fd1a321c1430486ff0d1a19dc0108489001601ac4358a3f062e074451e85bd09be02ac3f180830426086478685431c760f440c28119127236fc603830882330a1c81340ab836636ec49c8287039a076c0554083893600ac04182dc80d700ac29d85cb0e121a7c37e8d190dfe1a3436a8f0b20fe373c53d8459093605d412a854309de33240d9803f00d5045e08b85430231) (q (ReplayFast.packedGroup 6 0x3c409e80308287338c7538ba0828300fc01041158206015c08a4037806e0502066c0370199002e147800a827300dc6e5412d851a002a087c10f0015035606a800a808f011c005412b806e414205ac0b50015049e01b8272810f00dc0434123806e1ada090cd570015047e01b81d6823b00dc49f411b8a82002a08ccb950015045e19a800a822b00dc1f44113806e0b52086c03708b9041601b866e820700dc5f540fba21a002a07ccc4b001503ce231800a81e317ac00540eb8b9a002a071c5b70015037e2da800a81b717a400540d9806e2652069c0372169034601b812c819f00dc51d40cb806e296a059c03714ad02c601b8192815f00dc3f840ad806e1fda052c0371285028e01b88b6813f00dc48c409d806e267204cc0371341025e2e7800a812b00dc4704093806e2392044c0371335020e01b89e680eb0c5c0ae809500ea08da03ec291001501be01b800b0bd604b44e0806f117a392468a406f800a4032022c13b008901b600582eb08aa26da035c037191624aa033c037025a0c8448f404180160bac17e816702de0102032c03706550186221800a80bb002c18584f90ba63892022c00b08c6011402cc45f00150116024804500b237cc01b8049025a3d6c8054059806e000c2d5812d123e08fc19080e702ee055c76e84a90d361a5c31d86851dfa346408682c1057a04947b380550502094c28e401f9bc238341d1801506ce3a3c00f81048093111c005404589320084546803f88aa002a01ec50d170100de010800b08c60122018d045003500ae00b83451fc1007e706815f029a30ec09380a2803703cc674400b819e002c1888021016200c401e400d881e16ac301400b819e000c0068037008a04e400f80050bea046418b8037013e00ac00d831f091602cc037803f00161c5422b805880170c7c08c803f0d321c54005403f862e06140e0400b89be0c7c29d8dcf20fe09540ba8059067a048c08e8075020a002c0524037813e003400f802b00360274041803f01120c7c18b853b000a17d4244803702ea070434c87151b9e415412a806f0b7a137c02c84570246047419e8105012601d40058a2680b3025c86f85ab1d8900de18f90cb1ce204bc05b80c515f60362006c09f0056097c06f81391a1206cc0dd8f31001900ae00f80da8037037c09d801f006e04e4056805d003604b40338021096e00ac18b806100ca0954131806b04260162035d06320b21a3c346802f0d0a1a6472f80cb20fd016629d823d00b22532032cd5303623f7c10982a900dd00ae03282d104be3f6c015405d803e034c00f80df027201ac071807d052616b424a808900ba45140de800d042614e402c406b80fa02b400f813901be00dc06980e3062e04ec010848f092a01b403080b7018a02f406c818d15f6070409786830d3203e407584e11cbe03ec13185470a7901862d6821d1b7e19d468c86811b5e41545e8402b801a06cc0d885390131007e0108061003e019406b80ce803f0184001806b035a003400f81bb172600aa030c003022e027c00f80610cf619d436c8d191b5e047c0d6800d092a033c05d8089037613c429b845880c3047c06781ad001a36ec0dd80bb0205007e04f8003019e007c03580d700ca018471580d080c300ac1a3800d037634240308020803f02bc06780d701e20d1c006802106f6015c00f82551a1200fa078c37103663fc4006837b01e103ce0958ba281bf000c08c407d892a01f2058c2f9007902ae13b85ad176d028e61f8d0d08f2342a04cc70700dd01c606280de80bb01c403e808301e60b4404c4045892a0192020c0b1001d00f60a1803d14ee0104158403d807a09ac02480a3019d00f6024826b04e2017400180d90be60b8c0fd82010686081c1a0803d008a054c29185251e62003408a84cb080e0f0c28f858d0236041406784d1022606ec2448121094a02aa0a9c05d03f60d0c13880490be6054c08ac16b022a033a0a9c4cb1e76101a022c341008900f610081fb00ba09c40018049007a17cc25884df1e623fbc1c18e4501a203745ff41438092033a09cc02b023f125401f411b80ca040e24a808881c7125404c40d3892a01c202ec05d000600f409c853909b203747908bf6815f000c08b405d809209ac1388255000601bc006803d00ba034c00680af00ca0dec04440af899e3f4202ec00d1e0e1b5437480af1e2e3fec02e40af9ff6256a053c11b04690126024845f05f602bc354899f0442029a057c2fb000600f4025404985f60122025c0dd17ed00f60a9800302b200f40c880af05f605a4169804b035a082408f87cb047e038408181728097054c001803d032202bc0b482d30096023e191808e8097054c001803d032202bc76b84fb02b21e9412585a902d20b4c17d85e30e3218242ad82551e52077c821403d8006054c0ad8ed708aa118c27d816905a6023c01e8323047e0a8c42390db0e2e1a14604913c807b054c001815b08c605a42f982fb035e3b5c22a81590286038c02581ad041209c429b8633007a1e8418d879d00ae338a025c00305a63b5c17d824b1dc613842c68ced025e012a071c15302b6118c2f982fb035e3b5c05f816908aa0564001831b05ca038a0b4c46308aa0f120a1c27902a6000c0ad846308aa3b5c0ac816902860f14169414380060cd4125814309c105a60ad845502b23b5c1d4849b0006) (ReplayFast.packedGroup 6 0x311424e8c10805f121c64e80b702da058c170401d8282034a007c0cb0a6e362421080b2801300042a283470a86433c109838b0cea36bc88b8082800300241c582770cea34fc3408d390b5215342a58001009e14040f0800f1cbe0c8434d871706660cc479c825d04ee12e400e8d470cea180c21b84730b3d007608081490bcd003e19082770d06183434286770de61c7434d8f8f1a8e026c79c8333066206e412e85650b1e1b3420c841d097212aa004c321000209dc2a28543001e34e434280090d36288419880db0a6e3932007c32104ee152c2a685a90a02003c347868d1a7e1a1434c8e5f0666370400e400f8b5215342a58001009e14040178061009a11a488b800f043e3c02026c5a90a9a152c000804f0a0200bc0ef82b500ca0c8410e82770a8a150c0258f39001e288402680db0a6e3934076400f89360c8413b8db71a6e04bc34c86f321021034007404d89fe288450784c90c660aba017c277052e01e4381901d1f8219d412e8daf0c06028421b853d02f6167c23b84111b6e281a00ec32104ee1a3c348868d1a7e18f438e86991a8e026c79c833301ee0cc2004c6830d0a19dc346869b04c100062a28543000200240658119012900261a38f3f0125000613b85450a9a16a4190801d009a0004004807f0c821c0c34281c30d36193c5698330803b150c2a2805d00a60c8413b854b0a9a16a40368d391cbe14040f0850500c61a6434d86770de61ab414c8f8f013600bc0e1864d099218bc294855f210a01541ac801c80bb09dc2a585450a9a150c02e8072800f3a5c0038f0080bb0d1c190806102321edc39d805c80e70c8403080731e7e1eec39e805c80e70184190878f104a01760368eb080a7014c4858f3f15cd014e1a381191211008e0698321202a09dc2a2854300460cc434c86770532017402980c5023223ea02ec061103e0314560402381a616a42a685450a960c8480a805d009e07842678277000e0ccc74b86990cee1a3437982990136008c0308a13103e420471f83508047152c06985a9064240542a6854500ba013c0368e5f000e3a5c13b83330d3219dc14c84cf0de601e42a1802302321244478406d8d0a1a6c031c333000e0cc202ec4cf04ee0c842d480ab057e1a1c34286dd0d36142c1988051000d014e1a380db01a601840018119047e20743da8537037615ac12a8fc0809709dc38a87170e3a19dc342869f0532431c72f401180da0042020c041002101160888010808707fc008403b81d6004201cc207002100ce0fd8010806308040084029840a004200fc011005204a407a80b100b20e0c00880df025203d40588059027200fc261801f01ca07fc6fa402b993a2f7c6418073199500a60088021007e04b2011c3ef086e026c36a81bf036e11cc78384ab06b214d4365401b83c609244c24017899e005c0db81bf0122006c0dd82770b5a008c02780510c821a1c36e850a8047024400b82770a260204358864b09721c5438b817f0cee1a1486b401b84ee16b41f784a31ece1c5438b86770de61a146a38e5f020208cc18a4017899e0c8413b85ad203a3ce41cd83571cfe3a5c0db81bb037e1c5402781e3012219dc6a38dc104661924338852702fe099c1f98be6802b01e480e870316aa3f04026803a8023004405a80208023005402c801102de05b400b8cdf19da12840434017802a1324008816d0246337a00ac061002a043c1a38011000604840718bc101fa00ac13681a2802b005c264803f0806004400b844b0992005400d401780c2005c00cc0f10041005e00880fd0032005c0b0816d2202005404b80df03e6154c1d58c99111e044c6708b9f17ea336c62883ed04a6008c0838032802b0504008807d1781004e4df80c5124900460108013007e01641d480f3000600440188015007e016425b80290072010c11f831b1742336c011816318aa3c7c06380448087000c079801101ba1c340b186a6807300a40188015002200fc07980590006308460e8f19063500a60798003002200c41698015007e01640218c99005200e46114029802203cc02c84b700523082021c035000634440fc81fd073e08e40704029806a014c66d8bd90052058c0a18c550202051c3ce807b010900e627d831b024a14140808acd01a500c600180f30022012a00ac003002203cc06e8bf7011e0b4a008c065002a03cc008803900862fdc01884c7027612dc0868b9f183a37bc628404381e6000c02c8bc28073004400a8031098e053a00ac013002203cc0788003030a025c2c580fb007200545ad901700863f8201cc4f909ea36542ed90a2802b016407980a719cd004602c80f31d4e0042009c03f01e6016409f401181e6016401f80f100ca00e41018063027a004400a83a700ba004c6758133019a0454671401381e601640318015007e03c409e83a700262dac10181fd00ca00d400184c7015201d419f8105111e044c63c8bd518e632b411187b8807301940798059006a014c01f8003029a12fc2638c670152018c01c8317002a0e8c0a9812318c204540798059183e339421c814282a700fc0798c1d197a31cc66e82c519b505360798059217e0532099ccd90266336a0a6c0f300b2054c01c814c82a70194079810d19bd053607d8ceb00ca03cc02c80350006053466c8bd517ea32f41ed90f7115505360818495023d00c601f80f300b2))) (q (q (ReplayFast.packedGroup 6 0xccc21d80c9017a0244254858e802f005c009801104ee00340248061015a04ac0048b551fbe3d9c4c281b304aa1c5438e81df0cee1a7c1058d47066600d405b87cb02ea055409784e108d1005e0088013002e007600a80d0802f004c0088017002a007200bc5b104ee103c073812521fe00b2008c049001a3f3400080490026005c80685a9001201f401080bb002222f409282f4802f01240308013003e06ec00b837b01b216a40048f5f1301007e000801f0092008424a8cff1175007e000804900c2004c02b8017092a402c06b88ba802f01c48644007a0423abc02b8007086100560048d42802700041a3807d007a0e0c024806b00ca33c2006c347000301840098021096e005c0008003047e007c024800d036600543d5825f1a1211a200ac2d11ea60052006cf310019007e00680210002046c6f940178002005a006c013001a0004001823f0092005c0108077003e1f641908fdb01f61ec200fc4950fb60c847ed80fb0f65005e0688495015d004e000880c801b37cc000c0030092003400080c501a2008c00989c1002e41cc0a08ac0802f000400680c501a2012c7b38d5107de09dc3be86830d0a19dc346869b052e0ccc19881790492144c69b8a0a8027008c0068001018a034405c80c3017e01f4010803f002604040838179002e09dc0258f670b5a397c6a8870309ba15241f786850d661a6c198825f0aae04dc09a802b00a210d41aa80ef0b01005e4c1900d01e2034407d88bd04be34240dd80168027000400680c501a2008c010803f01e20ccc389869b0d3a1a5c34286091a32004c00f80290936132c1f88d15005d005e00b89bc805f031406880bf005600bc839806e805f03fc06280d1017e00ac0179073117900be3c880fb0f9500ae44880fb11f500a62f28d510b5626da009c0c501a2004c839826e8047003400080c50205003600680230092321c04f4023801a0ad4035400d80420164011800d01ce0ad40ab84a500820194613400d804200fc0068023056a000405b896f12be030441f802f00521224020402981fe0b8401c8029008600d4032802a805f034c15a80ff084622bc18b829f09a20b82006c023004200fc00f803101fe0004006824b001200dc07d802e801b007c0ba800d1f7e00da006c16102ea003438980d2801b039c006403192f625bc004812501ce051475040238046012448f402380923eb2000c0210006000401180fb1075008e00084b300fa049c0018049000203fc01180d1123e22b403385ad0846097c77f89670042150c5f984df007e3db41d180f88047008c00180011f5600040018049004603fc019838917e612240108041007e00c45f2403380ae00045ff8cd10282000c0248045185200c6018825f029500c60018049013e039c069402380fa008a017c02f04be0722017c1b112b1008e01080f1002f14e426c80470aa6390a006c4ff024a0ea461540018092003400080d1092a0362006c021009200bc011800d000200c400b8495117500c624a8980805f03ec00080492015008e006800100923fb2006c14100020124006401798ee420a006c9c1136e16ac0818983073a36fc10986750cee346434c85e31e86420c2a189bf224a22f2000c00101a2003433a9020801b16b400080d104ee1a046a08021007e034c00680e71d62023420790ff087a0c940ce843f0c7212a428181090216022c28e40018002351c33a8681004200fc8398021096e351c33b86990cea34645608773038e16b479c8f6706421a8c7a1800f094e11cc129819d0a3900066a3867d0d7e19d434082770912123c00084310aee103c320800f9a8e19dc34c86751a32071c79c8f6706420fbc129833100b60cca000c021007e351c33a8d190cfe09dc215803b00b2003c0e385ad1ece077c2c085430002133428d826e801f19f430586751a82039c2d9843f0262042a004c5430012003c29b8d890041003e02480010a8a2eea004c017001e0004024854500120b7c2a190cf1e62084c0d99059131d005e00080490a8a00244e880171186400c07d89ca802f000426780490a8a002416f80610fc23f4406289c08013012427f854301b614dc004400f800215142a1800f0092000c04f80990a6e036c1a381190ad602740518031006606ec63285051911003e00780010a8a150c02480990a6e362406c84910111003e000854509fe150c02480990a6e0132000c003001e00042a28543014a14dc00b8d890239005e00780010a8a029429b80db056a13fc2a18009822e15ac02680331a1e177c004400f828200040018061047e01f4190854509fe003c4b7802101ce049407881571dfa126c252869b066605d426580411c4e30aa007c07d06420ad427f854301b614dc2b583a90066002603282ae800f10b421584c105310006000800f002e013c0048001099e09dc2a585450a9a16a4190806d1cbe001c03186990de610dc0a08022802f000413b854d005e0c8469c81c701561a0c34286770d363e3c1988149002d00be000800f84ee16a403e80d1003a015c60d4009a02a00062a284ff0a86000400480cb01b614dc2b58061007200cc056802f0a0a003c08b804d09b6341c2ef82af02da058c6318c2a809b39cc1d283690a5900be00480010a8615140658061015a036c29b856b006600e4018854b0a9a16a46328b8d005e177c651816502de) (ReplayFast.packedGroup 3 0x12008c001000e002c445400f82a2003a004c07d004200241c180d100ae00fc069804900ca01840688489092a010405780d9023e017a004c0d1092a033a003c00900fa133c008800100c2004c00384fd003a0352003c00900fa00440098007001201f4009801100ae05cc000806101a9001e0628277000d0026008800d0092018400980170992002400a801b0039005600a80d2803703142d88277081e039c87f86390d061b1408581091d62023421f808b0726154430a8841004a009c074829a801316c413b8815015a1c8c095881d00123f7c7b389850036103c38a87170e3a078481586770d8e1a7c26a85031a8e)) (q (ReplayFast.packedGroup 2 0x1c56b8009002601244df8d430a86001408c890103761c0c01080e7007e09ba002c009000e26fc1908ad700262b747ed80051201003e02480610026002400380150f1a208c00789ce802b001c4d880570026005464f8f8e802b004c00381bb002a125447b4015800a0042007c0c500d2122400740058032) (ReplayFast.packedGroup 0 0x3e8003001a00140058000800b001c007800500c2205a002c00f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23286 : (runProg 6 (evenMask 217) (s23286,get4 s23286 0) p23286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h79 h84 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1007 84),(R (R Z5540 u93 93) u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2073,(R Z7192 u28 28),Z2073,Z2073⟩,Z3322⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5000,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1250 57),(R Z5670 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7534,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3572⟩,⟨⟨Z547,(R Z5272 u106 106),Z547,Z547⟩,⟨Z1461,Z6034,Z1461,Z1461⟩,⟨Z2626,(R (R Z7815 u52 52) u116 116),Z2626,Z2626⟩,Z3860⟩,⟨⟨(R u79 Z785 79),(R (R Z5420 u93 93) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1754,Z6794,Z1754,Z1754⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4601⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z5574 u93 93),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R Z7250 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382⟩,⟨⟨(R u1 Z402 1),Z5026,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1317,(R Z5725 u102 102),Z1317,Z1317⟩,⟨(R u63 Z2407 63),(R (R Z7625 u52 52) u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3620⟩,⟨⟨(R u108 Z587 108),Z5319,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u63 Z1560 63),Z6298,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R Z2664 u116 116),(R Z4011 u106 106)⟩,⟨⟨(R u1 Z828 1),Z5440,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1805,(R Z6841 u28 28),Z1805,Z1805⟩,(R u63 (R u57 Z3019 57) 63),Z4745⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4944,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,(R Z5606 u102 102),Z1128,Z1128⟩,⟨(R u108 Z2217 108),Z7405,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3446⟩,⟨⟨Z453,Z5217,Z453,Z453⟩,⟨(R Z1364 u28 28),(R Z5758 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2486 108),(R Z7694 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3715⟩,⟨⟨(R u46 Z656 46),Z5347,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1643,(R (R Z6526 u52 52) u116 116),Z1643,Z1643⟩,(R u126 Z2816 126),(R Z4269 u102 102)⟩,⟨⟨(R Z885 u20 20),(R Z5470 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1846 108),(R Z6949 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R Z3069 u127 127),(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4971 u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1198,Z5645,Z1198,Z1198⟩,⟨(R u108 Z2286 108),(R (R Z7481 u52 52) u116 116),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3519⟩,⟨⟨(R Z491 u106 106),Z5241,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1423,(R Z5786 u106 106),Z1423,Z1423⟩,⟨(R u121 Z2547 121),(R Z7740 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5374 u106 106),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1694 65),Z6750,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2913,(R Z4411 u93 93)⟩,⟨⟨Z932,(R Z5514 u93 93),Z932,Z932⟩,⟨(R u7 Z1984 7),(R (R Z7020 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4852 u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5546 u93 93) u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z7206,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,Z3335⟩,⟨⟨(R u7 Z338 7),(R Z5006 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),Z5682,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z7550 u52 52) u116 116),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3579⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5279,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6094 u52 52) u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),Z7834,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3864⟩,⟨⟨(R u79 Z794 79),(R Z5424 u93 93),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1762 u106 106),Z6801,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z2953 121),Z4665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4921,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5587 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2131 u106 106),(R (R Z7270 u52 52) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3388⟩,⟨⟨(R u65 Z418 65),Z5196,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R Z5730 u102 102),Z1331,Z1331⟩,⟨(R u63 Z2418 63),Z7638,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3649⟩,⟨⟨(R u108 Z591 108),Z5325,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u79 Z1585 79),(R (R Z6342 u52 52) u116 116),(R u79 Z1585 79),(R u79 Z1585 79)⟩,(R u117 Z2758 117),(R Z4083 u106 106)⟩,⟨⟨(R u65 Z851 65),(R (R Z5454 u102 102) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z6861 u52 52) u116 116),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u63 (R u57 Z3029 57) 63),Z4768⟩⟩,⟨⟨⟨Z87,Z4950,Z87,Z87⟩,⟨(R u7 Z1139 7),(R Z5611 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2223 108),Z7428,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3471⟩,⟨⟨Z460,(R Z5223 u93 93),Z460,Z460⟩,⟨Z1370,(R Z5763 u106 106),Z1370,Z1370⟩,⟨(R u108 Z2499 108),Z7700,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3722⟩,⟨⟨(R u46 Z665 46),Z5355,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1653,(R (R Z6622 u52 52) u116 116),Z1653,Z1653⟩,(R u63 Z2834 63),Z4289⟩,⟨⟨(R u84 Z892 84),Z5488,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1855 108),Z6973,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4790⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4979,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u20 20),(R Z5655 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R Z7502 u28 28),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,Z3528⟩,⟨⟨(R Z514 u15 15),(R Z5248 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u84 Z1428 84),Z5814,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2560,(R (R (R Z7752 u28 28) u52 52) u116 116),Z2560,Z2560⟩,Z3827⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5379 u106 106),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1701 65),Z6758,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2925 u116 116),(R (R Z4515 u102 102) u106 106)⟩,⟨⟨(R Z942 u20 20),(R Z5519 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z7080 u52 52) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3301 126),(R (R Z4816 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4859 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5554 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u57 Z2089 57),(R (R Z7225 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351⟩,⟨⟨(R u7 Z342 7),(R Z5012 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u93 93),(R (R Z5710 u102 102) u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z7559 u52 52) u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3596⟩,⟨⟨Z575,Z5292,Z575,Z575⟩,⟨(R u126 Z1542 126),(R Z6130 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2656,Z3880⟩,⟨⟨Z803,(R Z5429 u93 93),Z803,Z803⟩,⟨Z1773,Z6821,Z1773,Z1773⟩,(R u121 Z2961 121),Z4734⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4927 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z5591,Z1108,Z1108⟩,⟨(R (R Z2160 u44 44) u58 58),Z7314,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3424⟩,⟨⟨(R u65 Z428 65),Z5200,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R Z5736 u102 102),Z1339,Z1339⟩,⟨(R u79 Z2434 79),Z7652,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3658⟩,⟨⟨(R Z620 u15 15),(R (R Z5330 u93 93) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6414,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R u117 Z2769 117) u125 125),(R Z4211 u102 102)⟩,⟨⟨Z859,(R Z5459 u102 102),Z859,Z859⟩,⟨Z1822,(R (R Z6881 u52 52) u116 116),Z1822,Z1822⟩,(R u57 Z3033 57),(R Z4773 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4955 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5625,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,(R Z7444 u28 28),Z2241,Z2241⟩,Z3495⟩,⟨⟨Z469,(R Z5227 u93 93),Z469,Z469⟩,⟨Z1388,(R Z5769 u106 106),Z1388,Z1388⟩,⟨(R u57 Z2515 57),(R (R Z7710 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3763⟩,⟨⟨Z683,(R (R Z5363 u102 102) u106 106),Z683,Z683⟩,⟨Z1657,(R (R Z6702 u52 52) u116 116),Z1657,Z1657⟩,(R u117 Z2852 117),Z4357⟩,⟨⟨(R u84 Z902 84),Z5496,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1914 117),Z6987,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z3200 126),Z4797⟩⟩,⟨⟨⟨Z269,Z4983,Z269,Z269⟩,⟨(R u84 Z1226 84),(R Z5660 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2295,(R Z7512 u28 28),Z2295,Z2295⟩,Z3547⟩,⟨⟨Z522,(R Z5259 u102 102),Z522,Z522⟩,⟨Z1433,Z5845,Z1433,Z1433⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7774 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5391,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1712,Z6773,Z1712,Z1712⟩,(R Z2929 u116 116),(R Z4547 u102 102)⟩,⟨⟨(R u84 Z952 84),(R Z5527 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2030,Z7123,Z2030,Z2030⟩,(R u126 Z3305 126),(R Z4827 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4865 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z5563 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2097 57),Z7242,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3359⟩,⟨⟨(R u1 Z392 1),(R Z5016 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5715 u102 102) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3615⟩,⟨⟨(R u108 Z582 108),Z5314,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1553,Z6182,Z1553,Z1553⟩,(R Z2660 u116 116),Z3884⟩,⟨⟨(R u1 Z821 1),Z5434,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1790,Z6831,Z1790,Z1790⟩,(R u126 (R u121 Z2992 121) 126),Z4739⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4940,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1123,(R Z5601 u102 102),Z1123,Z1123⟩,⟨Z2207,(R Z7354 u28 28),Z2207,Z2207⟩,Z3433⟩,⟨⟨Z443,Z5210,Z443,Z443⟩,⟨Z1358,(R Z5744 u102 102),Z1358,Z1358⟩,⟨(R u46 Z2458 46),Z7675,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3696⟩,⟨⟨(R u79 Z638 79),(R Z5341 u102 102),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1637,(R (R Z6442 u52 52) u116 116),Z1637,Z1637⟩,(R u126 (R u117 Z2803 117) 126),Z4227⟩,⟨⟨Z881,(R Z5465 u106 106),Z881,Z881⟩,⟨(R (R Z1842 u44 44) u52 52),Z6905,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u121 Z3048 121),Z4779⟩⟩,⟨⟨⟨Z163,(R Z4966 u93 93),Z163,Z163⟩,⟨Z1186,Z5636,Z1186,Z1186⟩,⟨(R u108 Z2276 108),(R Z7450 u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3503⟩,⟨⟨Z483,Z5235,Z483,Z483⟩,⟨Z1392,(R Z5776 u106 106),Z1392,Z1392⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7733 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3780⟩,⟨⟨(R Z702 u110 110),(R Z5368 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1668 1),Z6720,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4383 u93 93) u106 106)⟩,⟨⟨(R u84 Z906 84),(R Z5509 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u46 Z1935 46),(R Z6994 u28 28),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u126 Z3206 126),(R Z4802 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4992 u106 106),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u57 Z1242 57),(R Z5665 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z7522 u28 28),Z2310,Z2310⟩,Z3566⟩,⟨⟨Z535,(R Z5266 u102 102),Z535,Z535⟩,⟨(R u84 Z1437 84),Z5974,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2610 u116 116),(R (R Z7794 u52 52) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3841⟩,⟨⟨Z775,Z5405,Z775,Z775⟩,⟨Z1726,(R Z6783 u28 28),Z1726,Z1726⟩,(R u57 Z2941 57),(R Z4567 u106 106)⟩,⟨⟨(R u84 Z999 84),(R (R Z5535 u93 93) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2046,Z7137,Z2046,Z2046⟩,Z3318,Z4835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4844,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1008 84),(R (R Z5543 u93 93) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R Z7200 u52 52) u116 116),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,Z3323⟩,⟨⟨(R u7 Z335 7),(R (R Z5002 u102 102) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1253 57),Z5672,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7537 u52 52) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3574⟩,⟨⟨Z548,(R Z5274 u106 106),Z548,Z548⟩,⟨(R (R Z1469 u30 30) u61 61),Z6050,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2629,(R (R Z7817 u52 52) u116 116),Z2629,Z2629⟩,Z3861⟩,⟨⟨(R u79 Z787 79),(R (R Z5421 u93 93) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6795,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u121 Z2949 121),Z4625⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4889,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5575 u93 93),Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384⟩,⟨⟨(R u1 Z404 1),Z5029,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1322,(R Z5726 u102 102),Z1322,Z1322⟩,⟨(R u63 Z2409 63),(R (R Z7630 u52 52) u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3632⟩,⟨⟨(R u108 Z588 108),Z5321,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u63 Z1566 63),(R Z6310 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u117 Z2746 117),Z4025⟩,⟨⟨(R u65 Z840 65),Z5441,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u57 Z3020 57),Z4746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4946,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5608 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2219 108),Z7408,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3447⟩,⟨⟨Z454,Z5219,Z454,Z454⟩,⟨(R Z1365 u28 28),(R Z5759 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2487 108),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3716⟩,⟨⟨(R u46 Z659 46),Z5349,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1649,(R Z6534 u28 28),Z1649,Z1649⟩,Z2825,(R Z4271 u102 102)⟩,⟨⟨(R Z887 u20 20),(R Z5471 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1849 108),(R (R Z6957 u52 52) u116 116),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3071,Z4787⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4972 u93 93),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1202,Z5650,Z1202,Z1202⟩,⟨(R u108 Z2287 108),(R (R Z7488 u52 52) u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3521⟩,⟨⟨(R Z492 u106 106),Z5242,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u84 Z1425 84),Z5790,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2548 121),(R Z7741 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5375 u106 106),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1695 65),Z6752,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2914,(R Z4429 u106 106)⟩,⟨⟨Z935,(R Z5515 u93 93),Z935,Z935⟩,⟨(R u7 Z1986 7),(R Z7043 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4813 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4853 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5548 u93 93) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z2081 u72 72) u103 103),Z7209,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3337⟩,⟨⟨(R u7 Z339 7),(R Z5007 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z5696,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7552,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3589⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5282,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1473 u61 61),Z6102,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2637 u52 52),(R (R Z7835 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3866⟩,⟨⟨Z796,(R Z5425 u93 93),Z796,Z796⟩,⟨(R (R Z1763 u102 102) u106 106),Z6803,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u121 Z2955 121),Z4667⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4922,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5588 u106 106),Z1103,Z1103⟩,⟨(R u46 Z2141 46),(R (R Z7276 u52 52) u116 116),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3390⟩,⟨⟨(R u65 Z421 65),(R Z5197 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R Z5732 u102 102),Z1336,Z1336⟩,⟨(R Z2423 u15 15),(R (R Z7641 u52 52) u116 116),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3651⟩,⟨⟨(R u108 Z592 108),(R Z5327 u93 93),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z6362 u28 28),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R u117 Z2761 117),Z4193⟩,⟨⟨(R u65 Z853 65),(R Z5456 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z6867 u52 52) u116 116),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u63 (R u57 Z3030 57) 63),Z4769⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4952 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5612 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2224 108),(R Z7434 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3472⟩,⟨⟨Z462,(R (R Z5224 u93 93) u102 102),Z462,Z462⟩,⟨Z1372,(R Z5765 u106 106),Z1372,Z1372⟩,⟨(R Z2504 u110 110),(R (R Z7703 u52 52) u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3752⟩,⟨⟨(R u46 Z667 46),Z5356,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1654,(R (R Z6646 u52 52) u116 116),Z1654,Z1654⟩,(R u63 Z2842 63),(R Z4331 u106 106)⟩,⟨⟨(R u84 Z894 84),Z5491,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 Z1859 108),(R (R Z6980 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4793⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4980 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1219 84),(R Z5656 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z7503,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3530⟩,⟨⟨(R Z515 u15 15),Z5250,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u84 Z1429 84),Z5817,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2570,(R (R (R Z7761 u28 28) u52 52) u116 116),Z2570,Z2570⟩,Z3828⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5380 u106 106),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1703 65),Z6759,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2926 u116 116),(R Z4535 u102 102)⟩,⟨⟨Z943,(R (R Z5521 u93 93) u102 102),Z943,Z943⟩,⟨(R u7 Z1995 7),Z7084,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3302 126),(R Z4818 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4860 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5556 u93 93),Z1023,Z1023⟩,⟨(R u57 Z2091 57),Z7227,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3352⟩,⟨⟨(R u7 Z343 7),(R Z5013 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1288,(R (R Z5711 u102 102) u106 106),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z7564 u52 52) u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3610⟩,⟨⟨(R u108 Z576 108),Z5301,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u126 Z1544 126),Z6134,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2657,Z3881⟩,⟨⟨(R Z810 u72 72),Z5431,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1782,Z6823,Z1782,Z1782⟩,(R u121 Z2962 121),Z4736⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4929,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R (R Z5598 u102 102) u106 106),Z1112,Z1112⟩,⟨Z2189,Z7337,Z2189,Z2189⟩,Z3425⟩,⟨⟨(R u65 Z430 65),Z5206,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R Z5738 u102 102),Z1340,Z1340⟩,⟨(R u79 Z2440 79),Z7655,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3660⟩,⟨⟨(R Z621 u15 15),(R Z5332 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6418,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R u117 Z2770 117) u125 125),(R Z4215 u106 106)⟩,⟨⟨Z864,(R Z5461 u102 102),Z864,Z864⟩,⟨Z1825,(R (R Z6883 u52 52) u116 116),Z1825,Z1825⟩,(R u57 Z3034 57),(R Z4774 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4956 u106 106),Z141,Z141⟩,⟨(R u7 Z1148 7),Z5626,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2273 108),(R Z7445 u28 28),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3498⟩,⟨⟨Z472,(R Z5230 u93 93),Z472,Z472⟩,⟨Z1389,(R Z5771 u106 106),Z1389,Z1389⟩,⟨(R u57 Z2516 57),Z7718,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3775⟩,⟨⟨Z689,(R Z5365 u102 102),Z689,Z689⟩,⟨Z1658,(R (R Z6710 u52 52) u116 116),Z1658,Z1658⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z4359⟩,⟨⟨(R u84 Z903 84),Z5497,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R Z6990 u52 52) u116 116),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,(R u126 Z3201 126),(R Z4799 u93 93)⟩⟩,⟨⟨⟨Z270,Z4984,Z270,Z270⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5661 u102 102),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u46 Z2296 46),Z7513,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3550⟩,⟨⟨(R u79 Z525 79),(R Z5260 u102 102),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u84 Z1434 84),Z5850,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7780 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3835⟩,⟨⟨(R u79 Z754 79),Z5392,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1715,Z6774,Z1715,Z1715⟩,(R Z2930 u116 116),(R Z4553 u106 106)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5530 u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2038,(R (R Z7126 u52 52) u116 116),Z2038,Z2038⟩,(R u126 Z3306 126),(R Z4828 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4866 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5566 u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u57 Z2099 57),Z7243,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3373⟩,⟨⟨(R u1 Z396 1),(R Z5018 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5720 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,Z7597,Z2401,Z2401⟩,Z3616⟩,⟨⟨Z583,Z5315,Z583,Z583⟩,⟨Z1554,Z6214,Z1554,Z1554⟩,(R Z2661 u116 116),Z3885⟩,⟨⟨(R u1 Z823 1),Z5436,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1793,Z6833,Z1793,Z1793⟩,(R u126 (R u121 Z2996 121) 126),(R Z4740 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4941 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,(R Z5602 u102 102),Z1124,Z1124⟩,⟨(R Z2210 u44 44),(R (R Z7375 u52 52) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3434⟩,⟨⟨Z444,(R Z5211 u102 102),Z444,Z444⟩,⟨Z1361,(R Z5745 u102 102),Z1361,Z1361⟩,⟨Z2463,Z7679,Z2463,Z2463⟩,Z3708⟩,⟨⟨Z652,(R Z5342 u106 106),Z652,Z652⟩,⟨Z1638,(R Z6454 u28 28),Z1638,Z1638⟩,(R u126 (R u117 Z2807 117) 126),Z4229⟩,⟨⟨Z882,(R Z5466 u106 106),Z882,Z882⟩,⟨(R (R Z1843 u44 44) u52 52),Z6906,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u121 Z3058 121),Z4781⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4967 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1191,Z5640,Z1191,Z1191⟩,⟨(R u108 Z2277 108),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3505⟩,⟨⟨(R Z488 u106 106),(R Z5236 u102 102),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1393,(R Z5777 u106 106),Z1393,Z1393⟩,⟨(R u121 Z2541 121),(R Z7734 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨(R Z703 u110 110),(R Z5370 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1672 1),(R Z6738 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4393 u93 93)⟩,⟨⟨Z907,(R (R Z5510 u93 93) u102 102),Z907,Z907⟩,⟨Z1937,(R (R (R Z6999 u28 28) u52 52) u116 116),Z1937,Z1937⟩,(R u126 Z3208 126),(R Z4803 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4994,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u57 Z1244 57),(R Z5666 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2332,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2332,Z2332⟩,Z3568⟩,⟨⟨(R u79 Z538 79),(R Z5268 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u84 Z1438 84),(R Z5990 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2611,(R (R Z7801 u52 52) u116 116),Z2611,Z2611⟩,Z3854⟩,⟨⟨Z777,Z5409,Z777,Z777⟩,⟨Z1729,Z6785,Z1729,Z1729⟩,(R u57 Z2945 57),(R Z4571 u106 106)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5536 u93 93) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2052,Z7140,Z2052,Z2052⟩,Z3319,(R Z4838 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4849 u102 102) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1010 84),(R (R Z5544 u93 93) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z7203,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,Z3326⟩,⟨⟨(R u7 Z336 7),(R Z5004 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),Z5675,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7540,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3575⟩,⟨⟨Z551,(R Z5275 u106 106),Z551,Z551⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6062 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2632,(R (R Z7825 u52 52) u116 116),Z2632,Z2632⟩,Z3862⟩,⟨⟨(R u79 Z788 79),(R Z5422 u93 93),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6798,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u121 Z2951 121),Z4649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4891,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5578 u93 93),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z7257,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨(R u1 Z405 1),Z5030,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1326,(R Z5727 u102 102),Z1326,Z1326⟩,⟨(R u63 Z2413 63),(R Z7633 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3642⟩,⟨⟨Z589,Z5322,Z589,Z589⟩,⟨(R u63 Z1571 63),Z6318,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u117 Z2748 117),(R Z4079 u102 102)⟩,⟨⟨(R u65 Z843 65),(R Z5443 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6850,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z3021 57),Z4748⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4947,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5609 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2220 108),(R (R Z7421 u52 52) u116 116),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3469⟩,⟨⟨Z456,Z5220,Z456,Z456⟩,⟨(R Z1366 u28 28),(R Z5761 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2497 108),Z7697,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3718⟩,⟨⟨(R u46 Z661 46),(R Z5352 u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1650,(R (R (R Z6562 u28 28) u52 52) u116 116),Z1650,Z1650⟩,(R u63 Z2830 63),(R Z4273 u106 106)⟩,⟨⟨Z889,Z5482,Z889,Z889⟩,⟨Z1851,Z6971,Z1851,Z1851⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4788 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4973 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u20 20),(R (R Z5653 u102 102) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2288 108),(R (R Z7499 u52 52) u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3522⟩,⟨⟨Z496,Z5244,Z496,Z496⟩,⟨Z1426,Z5793,Z1426,Z1426⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7745 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3824⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5376 u106 106),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1698 65),Z6753,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2920,(R Z4431 u106 106)⟩,⟨⟨(R Z938 u20 20),(R Z5516 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1987 7),(R (R Z7051 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4814 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4856 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5549 u93 93) u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2083,Z7212,Z2083,Z2083⟩,Z3339⟩,⟨⟨(R u7 Z340 7),(R Z5009 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R Z5708 u102 102) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7554,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3591⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5286,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u126 Z1539 126),Z6110,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2651,(R (R Z7846 u52 52) u116 116),Z2651,Z2651⟩,Z3868⟩,⟨⟨Z797,(R Z5426 u93 93),Z797,Z797⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z6816 u52 52) u116 116),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u121 Z2956 121),Z4673⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4925,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z5589,Z1105,Z1105⟩,⟨(R u46 Z2143 46),(R (R Z7285 u52 52) u116 116),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3413⟩,⟨⟨(R u65 Z422 65),(R Z5198 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R Z5733 u102 102),Z1337,Z1337⟩,⟨Z2428,(R Z7643 u28 28),Z2428,Z2428⟩,Z3654⟩,⟨⟨Z593,(R Z5328 u93 93),Z593,Z593⟩,⟨Z1606,Z6370,Z1606,Z1606⟩,(R (R u117 Z2766 117) u125 125),(R Z4197 u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5457 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R Z6872 u52 52) u116 116),Z1818,Z1818⟩,(R u63 (R u57 Z3031 57) 63),(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5614 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2230,Z7438,Z2230,Z2230⟩,Z3488⟩,⟨⟨Z464,(R (R Z5225 u93 93) u106 106),Z464,Z464⟩,⟨Z1373,(R Z5766 u106 106),Z1373,Z1373⟩,⟨Z2507,Z7706,Z2507,Z2507⟩,Z3754⟩,⟨⟨(R u46 Z670 46),Z5357,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1655,(R (R Z6666 u52 52) u116 116),Z1655,Z1655⟩,(R u63 Z2843 63),Z4341⟩,⟨⟨Z895,Z5492,Z895,Z895⟩,⟨(R u108 Z1862 108),(R Z6982 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u108 Z3107 108),Z4794⟩⟩,⟨⟨⟨Z247,(R Z4981 u106 106),Z247,Z247⟩,⟨(R u84 Z1221 84),(R Z5657 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R Z2292 u106 106) 108),Z7506,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,Z3545⟩,⟨⟨(R Z518 u15 15),Z5253,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u84 Z1431 84),Z5830,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z7766 u28 28) u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3829⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5384,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1704 65),(R (R Z6762 u52 52) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2927 u116 116),(R Z4541 u102 102)⟩,⟨⟨(R u84 Z945 84),(R (R Z5522 u93 93) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1996 7),Z7111,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3303 126),(R Z4819 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4862 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u53 53),(R Z5559 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2093 57),Z7232,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3353⟩,⟨⟨(R u7 Z344 7),(R Z5014 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1296,(R (R Z5712 u102 102) u106 106),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z7566 u52 52) u116 116),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3613⟩,⟨⟨(R u108 Z579 108),Z5310,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u126 Z1545 126),Z6150,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2658,Z3882⟩,⟨⟨(R u1 Z814 1),(R Z5432 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R (R Z6827 u52 52) u116 116),Z1787,Z1787⟩,(R u121 Z2963 121),(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4937,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z5599 u102 102),Z1114,Z1114⟩,⟨Z2200,Z7347,Z2200,Z2200⟩,Z3427⟩,⟨⟨Z436,(R Z5208 u93 93),Z436,Z436⟩,⟨Z1341,(R Z5740 u102 102),Z1341,Z1341⟩,⟨(R (R Z2448 u103 103) u127 127),(R (R Z7658 u52 52) u116 116),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3689⟩,⟨⟨(R u79 Z629 79),(R Z5334 u93 93),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6430,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R u117 Z2771 117) u125 125),Z4221⟩,⟨⟨Z871,(R Z5462 u102 102),Z871,Z871⟩,⟨Z1831,(R (R Z6899 u52 52) u116 116),Z1831,Z1831⟩,(R u121 Z3046 121),Z4775⟩⟩,⟨⟨⟨Z159,Z4960,Z159,Z159⟩,⟨Z1182,Z5629,Z1182,Z1182⟩,⟨(R u108 Z2274 108),(R Z7446 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3500⟩,⟨⟨Z478,(R Z5232 u93 93),Z478,Z478⟩,⟨Z1390,(R Z5772 u106 106),Z1390,Z1390⟩,⟨(R u57 Z2521 57),Z7720,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3776⟩,⟨⟨(R Z700 u110 110),(R Z5366 u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),Z6717,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2878,(R Z4373 u93 93)⟩,⟨⟨(R u84 Z904 84),Z5500,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1925,(R Z6992 u28 28),Z1925,Z1925⟩,(R u126 Z3203 126),Z4800⟩⟩,⟨⟨⟨Z290,Z4989,Z290,Z290⟩,⟨Z1235,(R Z5663 u106 106),Z1235,Z1235⟩,⟨(R u46 Z2299 46),Z7517,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3563⟩,⟨⟨(R u79 Z526 79),(R Z5261 u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u84 Z1435 84),Z5854,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2607 u116 116),(R (R Z7785 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3837⟩,⟨⟨Z758,Z5394,Z758,Z758⟩,⟨Z1723,(R (R Z6777 u52 52) u116 116),Z1723,Z1723⟩,(R u57 Z2939 57),(R Z4555 u106 106)⟩,⟨⟨(R u84 Z997 84),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2042,(R Z7128 u28 28),Z2042,Z2042⟩,(R Z3315 u127 127),Z4831⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4870,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1076,(R Z5570 u93 93),Z1076,Z1076⟩,⟨(R u57 Z2100 57),(R Z7248 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3375⟩,⟨⟨(R u1 Z398 1),(R Z5019 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5722 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2402,(R (R Z7603 u52 52) u116 116),Z2402,Z2402⟩,Z3617⟩,⟨⟨(R u108 Z585 108),(R Z5316 u102 102),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1555,(R (R Z6226 u52 52) u116 116),Z1555,Z1555⟩,(R Z2662 u116 116),Z3886⟩,⟨⟨(R u1 Z825 1),Z5437,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,Z6834,Z1794,Z1794⟩,(R u126 (R u121 Z2998 121) 126),(R Z4741 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4942 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,(R Z5603 u102 102),Z1125,Z1125⟩,⟨(R Z2212 u44 44),(R (R Z7381 u52 52) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3437⟩,⟨⟨Z450,(R Z5212 u106 106),Z450,Z450⟩,⟨(R Z1362 u28 28),(R Z5750 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u46 Z2469 46),(R Z7688 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3712⟩,⟨⟨Z653,Z5344,Z653,Z653⟩,⟨Z1640,(R (R Z6486 u52 52) u116 116),Z1640,Z1640⟩,(R u126 Z2809 126),Z4241⟩,⟨⟨Z883,(R Z5467 u106 106),Z883,Z883⟩,⟨(R (R Z1844 u44 44) u52 52),Z6912,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u121 Z3059 121),Z4782⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4968 u93 93) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1196,Z5641,Z1196,Z1196⟩,⟨(R u108 Z2278 108),(R (R Z7459 u52 52) u116 116),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3506⟩,⟨⟨(R Z489 u106 106),(R Z5237 u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1421,(R Z5780 u106 106),Z1421,Z1421⟩,⟨(R u121 Z2542 121),(R Z7738 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨(R Z704 u110 110),(R Z5371 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1689 65),Z6739,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4395 u93 93)⟩,⟨⟨Z915,(R (R Z5511 u93 93) u106 106),Z915,Z915⟩,⟨(R u46 Z1939 46),Z7001,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126),Z4807⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4995,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u57 Z1245 57),(R Z5667 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,Z7531,Z2336,Z2336⟩,Z3569⟩,⟨⟨(R Z543 u67 67),(R Z5269 u106 106),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1440 84),Z5998,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2612 u116 116),(R (R Z7806 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3858⟩,⟨⟨(R Z779 u15 15),Z5415,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1734,Z6788,Z1734,Z1734⟩,(R u57 Z2946 57),(R Z4577 u106 106)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5537 u93 93) u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2053,(R (R Z7143 u52 52) u116 116),Z2053,Z2053⟩,Z3320,(R Z4839 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4851 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1013 84),(R (R Z5545 u93 93) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z7204,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,Z3333⟩,⟨⟨(R u7 Z337 7),(R Z5005 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),Z5680,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7541,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3577⟩,⟨⟨Z557,Z5277,Z557,Z557⟩,⟨(R (R Z1471 u30 30) u61 61),Z6066,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),(R (R Z7830 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3863⟩,⟨⟨(R u79 Z790 79),(R Z5423 u93 93),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1761 u102 102),Z6800,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2952 121),Z4651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4901,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5579 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R (R Z7263 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨(R u65 Z415 65),Z5193,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R Z5729 u102 102),Z1328,Z1328⟩,⟨(R u63 Z2415 63),Z7635,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3644⟩,⟨⟨(R u108 Z590 108),Z5324,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1574 u15 15),Z6330,(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R u117 Z2757 117),(R Z4081 u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z5444 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u67 67),(R (R Z6854 u52 52) u116 116),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u57 Z3022 57),Z4749⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4949,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5610 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2222 108),(R Z7424 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3470⟩,⟨⟨Z459,(R Z5222 u93 93),Z459,Z459⟩,⟨Z1369,(R Z5762 u106 106),Z1369,Z1369⟩,⟨(R u108 Z2498 108),Z7699,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3719⟩,⟨⟨Z663,(R Z5353 u106 106),Z663,Z663⟩,⟨Z1652,(R (R Z6594 u52 52) u116 116),Z1652,Z1652⟩,(R u63 Z2833 63),(R Z4275 u106 106)⟩,⟨⟨(R u84 Z891 84),Z5485,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1853 108),(R Z6972 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4789 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4974 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5654 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R Z2289 u106 106) 108),Z7501,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,Z3524⟩,⟨⟨Z503,(R Z5247 u102 102),Z503,Z503⟩,⟨Z1427,Z5804,Z1427,Z1427⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3826⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5377 u106 106),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2924,(R (R Z4513 u102 102) u106 106)⟩,⟨⟨(R Z940 u20 20),(R Z5518 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1990 7),(R Z7072 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4815 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4857 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5553 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u57 Z2086 57),(R (R Z7213 u52 52) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3341⟩,⟨⟨(R u7 Z341 7),(R Z5010 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5709 u102 102) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7558,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3593⟩,⟨⟨Z574,Z5287,Z574,Z574⟩,⟨(R u126 Z1541 126),Z6118,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2655,(R (R Z7852 u52 52) u116 116),Z2655,Z2655⟩,Z3875⟩,⟨⟨Z800,(R Z5428 u93 93),Z800,Z800⟩,⟨Z1765,Z6818,Z1765,Z1765⟩,(R u121 Z2957 121),Z4681⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4926 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,Z5590,Z1107,Z1107⟩,⟨(R u46 Z2154 46),Z7295,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3422⟩,⟨⟨(R u65 Z427 65),Z5199,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z5735 u102 102),Z1338,Z1338⟩,⟨(R u79 Z2431 79),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3656⟩,⟨⟨Z599,(R (R Z5329 u93 93) u102 102),Z599,Z599⟩,⟨Z1614,(R (R Z6394 u52 52) u116 116),Z1614,Z1614⟩,(R (R u117 Z2767 117) u125 125),Z4205⟩,⟨⟨(R u65 Z856 65),(R Z5458 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R Z6876 u52 52) u116 116),Z1819,Z1819⟩,(R u57 Z3032 57),Z4772⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4954,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5615 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2235,Z7439,Z2235,Z2235⟩,Z3491⟩,⟨⟨Z467,(R Z5226 u93 93),Z467,Z467⟩,⟨Z1377,(R Z5768 u106 106),Z1377,Z1377⟩,⟨(R u57 Z2509 57),Z7707,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨Z679,Z5358,Z679,Z679⟩,⟨Z1656,(R (R Z6682 u52 52) u116 116),Z1656,Z1656⟩,(R Z2848 u53 53),Z4349⟩,⟨⟨(R u84 Z901 84),Z5494,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1867 u116 116),Z6983,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z3119 u116 116),Z4796⟩⟩,⟨⟨⟨Z268,Z4982,Z268,Z268⟩,⟨Z1223,(R Z5658 u102 102),Z1223,Z1223⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z7510 u52 52) u116 116),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,Z3546⟩,⟨⟨(R Z519 u15 15),(R (R Z5258 u102 102) u106 106),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1432,Z5838,Z1432,Z1432⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z7768 u28 28) u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5387,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1706,Z6768,Z1706,Z1706⟩,Z2928,(R Z4545 u102 102)⟩,⟨⟨(R u84 Z947 84),(R Z5525 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1997 7),Z7113,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3304 126),(R Z4823 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4863 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1049 u53 53),(R Z5560 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2095 57),Z7233,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨(R u1 Z389 1),(R Z5015 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5714 u102 102) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z7576 u52 52) u116 116),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3614⟩,⟨⟨(R u108 Z581 108),(R Z5313 u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u126 Z1546 126),(R (R Z6162 u52 52) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2659,Z3883⟩,⟨⟨(R u1 Z817 1),(R Z5433 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z6830,Z1788,Z1788⟩,(R (R u121 Z2964 121) u125 125),Z4738⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4938 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,(R Z5600 u102 102),Z1118,Z1118⟩,⟨Z2202,Z7348,Z2202,Z2202⟩,Z3428⟩,⟨⟨Z440,Z5209,Z440,Z440⟩,⟨Z1355,(R Z5741 u102 102),Z1355,Z1355⟩,⟨Z2454,Z7661,Z2454,Z2454⟩,Z3691⟩,⟨⟨Z632,Z5340,Z632,Z632⟩,⟨Z1634,Z6438,Z1634,Z1634⟩,(R u126 (R u117 Z2800 117) 126),Z4225⟩,⟨⟨Z873,(R Z5464 u106 106),Z873,Z873⟩,⟨(R (R Z1839 u44 44) u52 52),Z6903,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u121 Z3047 121),Z4778⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4963,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1184,Z5632,Z1184,Z1184⟩,⟨(R u108 Z2275 108),(R Z7448 u28 28),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3501⟩,⟨⟨Z480,(R Z5233 u93 93),Z480,Z480⟩,⟨Z1391,(R Z5774 u106 106),Z1391,Z1391⟩,⟨(R u121 Z2535 121),Z7724,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨(R Z701 u110 110),(R Z5367 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1666 1),Z6719,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2888,(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R u84 Z905 84),Z5506,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1928,(R Z6993 u28 28),Z1928,Z1928⟩,(R u126 Z3204 126),Z4801⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4991 u102 102),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1239 57),(R Z5664 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2308,(R (R Z7520 u52 52) u116 116),Z2308,Z2308⟩,Z3564⟩,⟨⟨Z529,(R Z5263 u102 102),Z529,Z529⟩,⟨Z1436,Z5860,Z1436,Z1436⟩,⟨(R Z2608 u116 116),(R (R Z7789 u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3839⟩,⟨⟨Z770,Z5403,Z770,Z770⟩,⟨Z1724,Z6782,Z1724,Z1724⟩,(R u57 Z2940 57),(R Z4565 u106 106)⟩,⟨⟨(R u84 Z998 84),(R (R Z5534 u93 93) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2044,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2044,Z2044⟩,Z3317,Z4832⟩⟩⟩,⟨⟨⟨⟨Z35,Z4873,Z35,Z35⟩,⟨Z1077,(R Z5572 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2121 121),(R Z7249 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3378⟩,⟨⟨(R u1 Z401 1),Z5023,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1316,(R Z5723 u102 102),Z1316,Z1316⟩,⟨(R u63 Z2404 63),(R (R Z7616 u52 52) u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3619⟩,⟨⟨Z586,(R Z5317 u106 106),Z586,Z586⟩,⟨(R u63 Z1557 63),Z6294,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R Z2663 u116 116),(R Z4007 u102 102)⟩,⟨⟨(R u1 Z827 1),Z5438,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1799,(R Z6839 u28 28),Z1799,Z1799⟩,Z3018,Z4742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4943,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,(R Z5605 u102 102),Z1127,Z1127⟩,⟨(R Z2213 u44 44),(R (R Z7390 u52 52) u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3443⟩,⟨⟨Z452,Z5214,Z452,Z452⟩,⟨(R Z1363 u28 28),(R Z5756 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2485 108),(R Z7692 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3713⟩,⟨⟨Z654,Z5345,Z654,Z654⟩,⟨Z1641,Z6514,Z1641,Z1641⟩,(R u126 Z2813 126),Z4265⟩,⟨⟨Z884,(R Z5468 u106 106),Z884,Z884⟩,⟨Z1845,(R Z6936 u28 28),Z1845,Z1845⟩,(R u121 Z3060 121),Z4784⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4969 u93 93) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1197,Z5644,Z1197,Z1197⟩,⟨(R u108 Z2285 108),(R (R Z7472 u52 52) u116 116),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3517⟩,⟨⟨(R Z490 u106 106),Z5239,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1422 84),(R Z5781 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3787⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5373 u106 106),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1692 65),(R (R Z6746 u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2912,(R Z4409 u93 93)⟩,⟨⟨Z917,(R Z5512 u93 93),Z917,Z917⟩,⟨(R u7 Z1981 7),(R (R Z7007 u52 52) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 Z3231 63),Z4808⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4997,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1248 57),(R Z5669 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7533,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3570⟩,⟨⟨Z546,(R Z5270 u106 106),Z546,Z546⟩,⟨Z1443,(R (R Z6022 u52 52) u116 116),Z1443,Z1443⟩,⟨Z2613,(R (R Z7810 u52 52) u116 116),Z2613,Z2613⟩,Z3859⟩,⟨⟨(R Z780 u15 15),(R Z5419 u93 93),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1741,(R (R Z6791 u52 52) u116 116),Z1741,Z1741⟩,(R u57 Z2947 57),(R Z4583 u106 106)⟩,⟨⟨(R u84 Z1004 84),(R (R Z5539 u93 93) u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2055,(R (R Z7150 u52 52) u116 116),Z2055,Z2055⟩,Z3321,Z4841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23286 ok23286)
