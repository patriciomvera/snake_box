import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s25618 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1035944469373550603) (lf 548869) (lf 548869)) (node (lf 103915460059301) (lf 7379562420672666271798) (lf 103915460059301) (lf 103915460059301)) (node (lf 1098995421161226388) (lf 828753601236353050) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1693419988264583256)) (node (node (lf 253963) (lf 126450682773528) (lf 253963) (lf 253963)) (node (lf 101717107957927) (lf 1035947767908483130) (lf 101717107957927) (lf 101717107957927)) (lf 15101321435) (lf 3309863)) (node (node (lf 18143619768341) (lf 864785690750566444) (lf 18143619768341) (lf 18143619768341)) (node (lf 5570601027) (lf 8486511190180933402696) (lf 5570601027) (lf 5570601027)) (lf 128108608643239) (lf 3490133)) (node (node (lf 11208532131) (lf 1116992771199516724) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1103492968776024076) (lf 1663051) (lf 1663051)) (lf 1958123) (lf 9328558104))) (node (node (node (lf 1597603) (lf 1117018059967332363) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 8634031089679745056822) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 891813892295540772) (lf 66526963769431) (lf 66526963769431)) (lf 16577847519)) (node (node (lf 2214731789) (lf 1117002666804314136) (lf 2214731789) (lf 2214731789)) (node (lf 12886417590) (lf 8486403099391829803072) (lf 12886417590) (lf 12886417590)) (lf 123709958062240) (lf 3424565)) (node (node (lf 10805747853) (lf 8486367059599694495788) (lf 10805747853) (lf 10805747853)) (node (lf 46734143692805) (lf 8486484175180238897236) (lf 46734143692805) (lf 46734143692805)) (lf 9076870067985174806694) (lf 3440993)) (node (node (lf 29140078338053) (lf 1026926274868150324) (lf 29140078338053) (lf 29140078338053)) (node (lf 13557596300) (lf 972868787232243750) (lf 13557596300) (lf 13557596300)) (lf 1949872) (lf 1116987273641295883))) (node (node (node (lf 11074183301) (lf 1026915279751708696) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605713) (lf 9150611981338590085174) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930389) (lf 972878685722574886) (lf 136904298930389) (lf 136904298930389)) (lf 3293443)) (node (node (lf 1812127763) (lf 1053962166686400536) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244527) (lf 8412697187890150195264) (lf 35738356244527) (lf 35738356244527)) (lf 15772442787) (lf 3350935)) (node (node (lf 6375596059) (lf 8634031084182186917932) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 1053962166686400598) (lf 56630687899719) (lf 56630687899719)) (lf 16712016103) (lf 3359083)) (node (node (lf 126455515504802) (lf 1035944469373550644) (lf 126455515504802) (lf 126455515504802)) (node (lf 14966972615) (lf 6493920523659648335884) (lf 14966972615) (lf 14966972615)) (lf 2007251) (lf 136347495333899))) (node (node (node (lf 614411) (lf 100059450884120) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 1026930672914726970) (lf 12282388627) (lf 12282388627)) (lf 104576584825607806998102042) (lf 3227925)) (node (node (lf 10182981044251920580612) (lf 1008900880973856812) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 175926222913568) (lf 8265096218100487585864) (lf 175926222913568) (lf 175926222913568)) (lf 1099004218327990436) (lf 3342663)) (node (node (lf 53330676293657) (lf 8486529189186280128556) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874311) (lf 9150612001129799385178) (lf 57729796874311) (lf 57729796874311)) (lf 131407411765419) (lf 3424633)) (node (node (lf 783720904639398026) (lf 1053965465221333044) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 7305649320498383061004) (lf 14698569923) (lf 14698569923)) (lf 2023543) (lf 123151745237003)))) (node (node (node (node (lf 548875) (lf 125351037157387) (lf 548875) (lf 548875)) (node (lf 846773498580123812) (lf 8412580088802280210486) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48934106488855) (lf 7969885237237047148570) (lf 48934106488855) (lf 48934106488855)) (lf 1121531563521933496)) (node (node (lf 1187979) (lf 954868679756480536) (lf 1187979) (lf 1187979)) (node (lf 135802102669479) (lf 1035951066443415610) (lf 135802102669479) (lf 135802102669479)) (lf 14967070879) (lf 3522857)) (node (node (lf 1269787) (lf 981879282807029804) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 8634103157169387765832) (lf 13624713411) (lf 13624713411)) (lf 135805324288199) (lf 3424599)) (node (node (lf 11476983971) (lf 5771837492) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1103509462121775126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040911055) (lf 128649974185995))) (node (node (node (lf 2483134469) (lf 1117019160754192486) (lf 2483134469) (lf 2483134469)) (node (lf 11879702695) (lf 1026920777310191670) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882073) (lf 7453376408669798318116) (lf 66526426882073) (lf 66526426882073)) (lf 16510730462)) (node (node (lf 5436088337) (lf 1026937269984591896) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261814) (lf 8043735284817523802176) (lf 136352328261814) (lf 136352328261814)) (lf 7181475939) (lf 3359031)) (node (node (lf 87971266199692) (lf 900814489246040108) (lf 87971266199692) (lf 87971266199692)) (node (lf 14295802051) (lf 8486511196778003169364) (lf 14295802051) (lf 14295802051)) (lf 7047274597) (lf 3309923)) (node (node (lf 125905692565637) (lf 954873077803057204) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 16443179088) (lf 5436465223) (lf 5436465223)) (lf 974947) (lf 3892740107))) (node (node (node (lf 319495) (lf 100059182432280) (lf 319495) (lf 319495)) (node (lf 12953460911) (lf 900825483422728250) (lf 12953460911) (lf 12953460911)) (node (lf 123159866671304) (lf 8560181054193896308774) (lf 123159866671304) (lf 123159866671304)) (lf 3547567)) (node (node (lf 14161191059) (lf 1117015860944044056) (lf 14161191059) (lf 14161191059)) (node (lf 11732417495893667069982) (lf 8412724209487914467392) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 57731139018789) (lf 3506497)) (node (node (lf 10805829783) (lf 1026915279752052780) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 1053965465221333078) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15638241481) (lf 3285391)) (node (node (lf 3288653861) (lf 123151745466420) (lf 3288653861) (lf 3288653861)) (node (lf 1513254010252492816) (lf 7305577262904345001996) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2023603) (lf 1008906378532012043))) (node (node (node (lf 1663115) (lf 981884780365135896) (lf 1663115) (lf 1663115)) (node (lf 1387172460461703188) (lf 116554004594746) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 120410684874907) (lf 3277079)) (node (node (lf 1237015) (lf 1116987273641361452) (lf 1237015) (lf 1237015)) (node (lf 106115691323553) (lf 981894675970048072) (lf 106115691323553) (lf 106115691323553)) (lf 61029942616103) (lf 3244363)) (node (node (lf 12953329823) (lf 9150620983040286703660) (lf 12953329823) (lf 12953329823)) (node (lf 12101532535098123534404) (lf 8634103170363527299168) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 130857655943338) (lf 3539321)) (node (node (lf 1053937981793255562) (lf 1117018059967332404) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133264076869) (lf 891789697402585100) (lf 51133264076869) (lf 51133264076869)) (lf 7986798679) (lf 128649974464523)))) (node (node (node (node (lf 1138821) (lf 1035947767908483083) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 8412616117599299239990) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 828753601907441700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007707)) (node (node (lf 1302667) (lf 1116998268757737496) (lf 1302667) (lf 1302667)) (node (lf 135801968320663) (lf 1053967664244621370) (lf 135801968320663) (lf 135801968320663)) (lf 53332689952801) (lf 3375405)) (node (node (lf 14698143899) (lf 1053936877918699564) (lf 14698143899) (lf 14698143899)) (node (lf 14161600707) (lf 9150639012831959007304) (lf 14161600707) (lf 14161600707)) (lf 135805726941383) (lf 3391835)) (node (node (lf 15235113123) (lf 126450682773556) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 1103475378200330276) (lf 15772246211) (lf 15772246211)) (lf 131407411994831) (lf 94561490010123))) (node (node (node (lf 4630814725) (lf 819749693805658136) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 8412697182392592056374) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 8781695104366632828964) (lf 66526426865737) (lf 66526426865737)) (lf 135255903944894)) (node (node (lf 11879456909) (lf 123151745466392) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909018) (lf 8634031095177303195712) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15504023779) (lf 3391803)) (node (node (lf 103364831641740) (lf 8486403088396713525292) (lf 103364831641740) (lf 103364831641740)) (node (lf 15369576645) (lf 8634103163766457532500) (lf 15369576645) (lf 15369576645)) (lf 66527500738633) (lf 3457381)) (node (node (lf 1026915284114751620) (lf 1026930672914726964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1103509464806129726) (lf 6375989323) (lf 6375989323)) (lf 1007699) (lf 116553870114827))) (node (node (node (lf 13422952580) (lf 116553870114840) (lf 13422952580) (lf 13422952580)) (node (lf 12953460881) (lf 1008911876090232890) (lf 12953460881) (lf 12953460881)) (node (lf 1794139) (lf 891813893100847152) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 12013756563) (lf 1117021358502264856) (lf 12013756563) (lf 12013756563)) (node (lf 12953575583) (lf 8486529200181396406336) (lf 12953575583) (lf 12953575583)) (lf 107598678058756990325784612) (lf 3195205)) (node (node (lf 12819095707) (lf 8412697176895033917484) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278210) (lf 1117019159478976598) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1925227) (lf 3359091)) (node (node (lf 1333122667527847972) (lf 136347495612468) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1728595) (lf 8191020978444014092300) (lf 1728595) (lf 1728595)) (lf 1108019663920054450) (lf 1053942377691824182))) (node (node (node (lf 1206988890464952330) (lf 1116992771199516696) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 34638307680295) (lf 1035944469373550650) (lf 34638307680295) (lf 34638307680295)) (lf 120410617757850) (lf 3277083)) (node (node (lf 84023517546408279848181766) (lf 7822239236948668891180) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 869299194305118384) (lf 1053952271081717832) (lf 869299194305118384) (lf 869299194305118384)) (lf 56631493189671) (lf 3211601)) (node (node (lf 15100813457) (lf 900819985864507444) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 9150639026026098540640) (lf 13490512069) (lf 13490512069)) (lf 7315693613) (lf 3391869)) (node (node (lf 26941055082509) (lf 864791188308705334) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 8560027923010472411158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130791) (lf 1035933474257109003)))) (node (node (node (node (lf 1204363) (lf 1035951066443415563) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 954863182332723254) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603593) (lf 828759099465662500) (lf 48934106603593) (lf 48934106603593)) (lf 893021)) (node (node (lf 1695903) (lf 1008916274136809496) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 7822320312737077985344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123710025179297) (lf 3522861)) (node (node (lf 12684894363) (lf 864785692227010604) (lf 12684894363) (lf 12684894363)) (node (lf 8338874188302428700867) (lf 1035944469373567060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870068535266394278) (lf 3539291)) (node (node (lf 55528894275619) (lf 954868679756480564) (lf 55528894275619) (lf 55528894275619)) (node (lf 1654980) (lf 134701180911652) (lf 1654980) (lf 1654980)) (lf 16040911023) (lf 94563771711499))) (node (node (node (lf 1613957) (lf 954857684640038936) (lf 1613957) (lf 1613957)) (node (lf 16040583343) (lf 8634085132875273601078) (lf 16040583343) (lf 16040583343)) (node (lf 53332287234073) (lf 882806693175001126) (lf 53332287234073) (lf 53332287234073)) (lf 3219847)) (node (node (lf 1204243) (lf 136347495612440) (lf 1204243) (lf 1204243)) (node (lf 1581245) (lf 1026926274868330560) (lf 1581245) (lf 1581245)) (lf 15772475619) (lf 3522875)) (node (node (lf 4228128799) (lf 8043735273822407524396) (lf 4228128799) (lf 4228128799)) (node (lf 14295801989) (lf 9150639019429028773972) (lf 14295801989) (lf 14295801989)) (lf 13282196222757368004680) (lf 3408231)) (node (node (lf 6912663591) (lf 116554004594740) (lf 6912663591) (lf 6912663591)) (node (lf 7449862223) (lf 5903624713299868942348) (lf 7449862223) (lf 7449862223)) (lf 679987) (lf 123154631229492))) (node (node (node (lf 1138699) (lf 125351036878872) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 954873077803057210) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 1044943977549987910) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244303)) (node (node (lf 46732801122323) (lf 900814488306352172) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581121) (lf 9150620994035402981440) (lf 1581121) (lf 1581121)) (lf 128108474179749) (lf 3211591)) (node (node (lf 14966841503) (lf 8412724198492798189612) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 8634085152666482901082) (lf 1646665) (lf 1646665)) (lf 109412288167125515646877738) (lf 3539315)) (node (node (lf 58827831877675) (lf 1053962166686400564) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 6272586616372495335436) (lf 5839151123) (lf 5839151123)) (lf 958517) (lf 116553870163979))) (node (node (node (lf 11610988677) (lf 5771837464) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578662) (lf 125351037157434) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1826911) (lf 3277089)) (node (node (lf 10604437650) (lf 8412535047308448284716) (lf 10604437650) (lf 10604437650)) (node (lf 869298094524989600) (lf 8486484168583169130568) (lf 869298094524989600) (lf 869298094524989600)) (lf 108203214755541699262988326) (lf 3375445)) (node (node (lf 2617548835) (lf 1008906378532012084) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 666609718516678668) (lf 14564270277) (lf 14564270277)) (lf 1648378493627121710) (lf 3506557)) (node (node (lf 11068532857727317475340) (lf 1008906378532044854) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400518164) (lf 1044936278686892054) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577781943) (lf 109960491614280))))) (node (node (node (node (node (lf 548871) (lf 1117009263874179083) (lf 548871) (lf 548871)) (node (lf 103915460059277) (lf 7822284278442500816950) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098997070629994644) (lf 7453250302382673575962) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1693419988130267224)) (node (node (lf 385035) (lf 128649974464536) (lf 385035) (lf 385035)) (node (lf 105015777091751) (lf 1053962166686400570) (lf 105015777091751) (lf 105015777091751)) (lf 15101321423) (lf 3375401)) (node (node (lf 48929945346069) (lf 900814488306401324) (lf 48929945346069) (lf 48929945346069)) (node (lf 6644342851) (lf 8634085142770878251080) (lf 6644342851) (lf 6644342851)) (lf 135805726957799) (lf 3539285)) (node (node (lf 11476967587) (lf 105557411708980) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 134702523645972) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16040943823) (lf 3892510731))) (node (node (node (lf 873787397950750852) (lf 1117018061242564708) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449468967) (lf 9150539923744552026166) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348761) (lf 972878685588357156) (lf 53332287348761) (lf 53332287348761)) (lf 16577847487)) (node (node (lf 3288473613) (lf 116554004594712) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261814) (lf 8633977051981774651456) (lf 136352328261814) (lf 136352328261814)) (lf 15101264032) (lf 3473717)) (node (node (lf 12684894357) (lf 8633941012189639344172) (lf 12684894357) (lf 12684894357)) (node (lf 11953868501719538221060) (lf 8634058127770183745620) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1908841) (lf 3490145)) (node (node (lf 55528894341157) (lf 1035933474257109044) (lf 55528894341157) (lf 55528894341157)) (node (lf 1605772) (lf 1103509463463952426) (lf 1605772) (lf 1605772)) (lf 15973810352) (lf 1116987274916986924))) (node (node (node (lf 13221666949) (lf 1035922479140667416) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681342992) (lf 8634112154473037873206) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136903762026697) (lf 999900283486847014) (lf 136903762026697) (lf 136903762026697)) (lf 3318163)) (node (node (lf 10134659219) (lf 1117012562409111576) (lf 10134659219) (lf 10134659219)) (node (lf 35738356211759) (lf 8486484164185122619456) (lf 35738356211759) (lf 35738356211759)) (lf 1876069) (lf 3375425)) (node (node (lf 4228112407) (lf 9150539918246993887276) (lf 4228112407) (lf 4228112407)) (node (lf 56630687948871) (lf 1117012562409111638) (lf 56630687948871) (lf 56630687948871)) (lf 15638257865) (lf 3391851)) (node (node (lf 126456052375714) (lf 1053958868151468084) (lf 126456052375714) (lf 126456052375714)) (node (lf 16040714439) (lf 828743704692031500) (lf 16040714439) (lf 16040714439)) (lf 2007219) (lf 136348770959412))) (node (node (node (lf 1155211) (lf 900819985864507416) (lf 1155211) (lf 1155211)) (node (lf 100067571941522) (lf 1035937872303685690) (lf 100067571941522) (lf 100067571941522)) (lf 122610245066955) (lf 3277077)) (node (node (lf 14295408787) (lf 1026915279751774252) (lf 14295408787) (lf 14295408787)) (node (lf 106115691421881) (lf 8412670170690432434248) (lf 106115691421881) (lf 106115691421881)) (lf 1099005867796758692) (lf 3457353)) (node (node (lf 10625612834976808763408) (lf 8634103141776224976940) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933703852101) (lf 8634112174264247173210) (lf 48933703852101) (lf 48933703852101)) (lf 129207851638955) (lf 3449251)) (node (node (lf 8633859947400709554314) (lf 1117015860944044084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 828753600296828940) (lf 14698569875) (lf 14698569875)) (lf 8121147495) (lf 123154631229498)))) (node (node (node (node (lf 286739) (lf 126450683002891) (lf 286739) (lf 286739)) (node (lf 846773498580123788) (lf 8633941017687197483062) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 47834326425623) (lf 828752502127362080) (lf 47834326425623) (lf 47834326425623)) (lf 1121531563521802424)) (node (node (lf 1302673) (lf 105558888153112) (lf 1302673) (lf 1302673)) (node (lf 105015642841255) (lf 1053965465221333050) (lf 105015642841255) (lf 105015642841255)) (lf 1008928926708908190) (lf 3195179)) (node (node (lf 10404224882845061103626) (lf 1008900880973905964) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161584323) (lf 9150611991234194735176) (lf 14161584323) (lf 14161584323)) (lf 128108608413863) (lf 3473751)) (node (node (lf 12013854883) (lf 119852807700532) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 1103509462390210586) (lf 14698537163) (lf 14698537163)) (lf 1958095) (lf 136347495104519))) (node (node (node (lf 4630618117) (lf 1117021358502264843) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 1053942375477067830) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332425) (lf 7969885242734605287460) (lf 53332287332425) (lf 53332287332425)) (lf 16510730430)) (node (node (lf 5436219409) (lf 1053958868151468056) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 8265096213702441074752) (lf 16644571321) (lf 16644571321)) (lf 7181492323) (lf 3408183)) (node (node (lf 103364831690900) (lf 8043681230626878980140) (lf 103364831690900) (lf 103364831690900)) (node (lf 15369543875) (lf 8634085149367948017748) (lf 15369543875) (lf 15369543875)) (lf 66527500755017) (lf 3375461)) (node (node (lf 94569074278532) (lf 109956934729780) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 134704671424600) (lf 6376005711) (lf 6376005711)) (lf 974931) (lf 105557411659787))) (node (node (node (lf 581639) (lf 3892740120) (lf 581639) (lf 581639)) (node (lf 106114751766673) (lf 954868679756480570) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 828759099868315690) (lf 136354476007636) (lf 136354476007636)) (lf 3383707)) (node (node (lf 10403111059) (lf 1035953265466703896) (lf 10403111059) (lf 10403111059)) (node (lf 11732412989545260630046) (lf 8486511185782886891584) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 59930162274341) (lf 3522881)) (node (node (lf 12819112095) (lf 1035922479141011500) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 1117015860944044118) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 136904835899593) (lf 3309935)) (node (node (lf 7046750245) (lf 125351037157428) (lf 7046750245) (lf 7046750245)) (node (lf 1513262256791076880) (lf 7453151215494289850380) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1859795) (lf 1026920777309929479))) (node (node (node (lf 1155085) (lf 1008906378532012056) (lf 1155085) (lf 1155085)) (node (lf 11363716796102272647188) (lf 981901273039798330) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 122060489244874) (lf 3326231)) (node (node (lf 47832447000599) (lf 819749694074175532) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115557171377) (lf 1008916274136924232) (lf 106115557171377) (lf 106115557171377)) (lf 57731273252903) (lf 3260747)) (node (node (lf 15100813471) (lf 9150638997438796218412) (lf 15100813471) (lf 15100813471)) (node (lf 12101532535098593321030) (lf 9150612004428334268512) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 129207784521898) (lf 3187075)) (node (node (lf 1417261) (lf 1053968763756265524) (lf 1417261) (lf 1417261)) (node (lf 51133264076821) (lf 7969885229540465754124) (lf 51133264076821) (lf 51133264076821)) (lf 7986798647) (lf 136347495383051)))) (node (node (node (node (lf 1204357) (lf 1053962168901124186) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 8486403093894271664182) (lf 3288719403) (lf 3288719403)) (node (lf 103367511405016791359471638) (lf 8560036937906308562980) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1007675)) (node (node (lf 1433739) (lf 954873077803057176) (lf 1433739) (lf 1433739)) (node (lf 7010591510958326464662) (lf 1117018059967332410) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332287299617) (lf 3391789)) (node (node (lf 14698111123) (lf 1116987273641410604) (lf 14698111123) (lf 14698111123)) (node (lf 15235342531) (lf 981901273039814740) (lf 15235342531) (lf 15235342531)) (lf 135805726941351) (lf 3440987)) (node (node (lf 8338730055520019054755) (lf 128649974464564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772377291) (lf 134702523777060) (lf 15772377291) (lf 15772377291)) (lf 16040943823) (lf 94561892663307))) (node (node (node (lf 1155205) (lf 94561892663320) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 8634058111277509328950) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 828755801064947750) (lf 48933972287513) (lf 48933972287513)) (lf 3162371)) (node (node (lf 1319057) (lf 125351037157400) (lf 1319057) (lf 1319057)) (node (lf 11585104751532957843482) (lf 9150539929242110165056) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15772459235) (lf 3440955)) (node (node (lf 1302559) (lf 8633977040986658373676) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 9150611997831264501844) (lf 125908377215173) (lf 125908377215173)) (lf 8121032805) (lf 3506533)) (node (node (lf 125355869642884) (lf 1035937872303685684) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 1103509466550960216) (lf 7449731147) (lf 7449731147)) (lf 1007667) (lf 5771788299))) (node (node (node (lf 1638532) (lf 5771788312) (lf 1638532) (lf 1638532)) (node (lf 864788446912544912) (lf 1026926274868150330) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133398212635) (lf 972878686393663536) (lf 51133398212635) (lf 51133398212635)) (lf 3326221)) (node (node (lf 14161240211) (lf 819749693805723692) (lf 14161240211) (lf 14161240211)) (node (lf 12819292335) (lf 8634103152771341254720) (lf 12819292335) (lf 12819292335)) (lf 107598678076771388835266596) (lf 3227973)) (node (node (lf 14966579355) (lf 8486484153190006341676) (lf 14966579355) (lf 14966579355)) (node (lf 126457260597442) (lf 1117021358502264918) (lf 126457260597442) (lf 126457260597442)) (lf 61030076604459) (lf 3391859)) (node (node (lf 162734700544036) (lf 1008926169741606964) (lf 162734700544036) (lf 162734700544036)) (node (lf 5839167571) (lf 8559955859918876213260) (lf 5839167571) (lf 5839167571)) (lf 991349) (lf 105557411708939))) (node (node (node (lf 11611021453) (lf 105557411708952) (lf 11611021453) (lf 11611021453)) (node (lf 34638307680279) (lf 1053958868151468090) (lf 34638307680279) (lf 34638307680279)) (lf 6510321755) (lf 3293467)) (node (node (lf 84023517546408279781031942) (lf 819749695953223724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 869299194305118368) (lf 1117002666804428872) (lf 869299194305118368) (lf 869299194305118368)) (lf 61029808136231) (lf 3244369)) (node (node (lf 15101075617) (lf 954863182198259764) (lf 15101075617) (lf 15101075617)) (node (lf 14564270279) (lf 9150621013826612281444) (lf 14564270279) (lf 14564270279)) (lf 1957999) (lf 3416479)) (node (node (lf 59926672416805) (lf 900819985864540214) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632852) (lf 828753600967917590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130743) (lf 1035933476740448320)))) (node (node (node (node (lf 1335435) (lf 1117015860944044043) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 8043735279319965663286) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 7305703376888051138596) (lf 66526426882133) (lf 66526426882133)) (lf 1711434936395595868)) (node (node (lf 1695919) (lf 1026930672914726936) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 900825484362317888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101313240) (lf 3326257)) (node (node (lf 10403094669) (lf 8043645201829859950636) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 1053958868151484500) (lf 1613893) (lf 1613893)) (lf 8781695141208057757862) (lf 3318163)) (node (node (lf 3557138469) (lf 105558888153140) (lf 3557138469) (lf 3557138469)) (node (lf 13557596300) (lf 1103509463061299236) (lf 13557596300) (lf 13557596300)) (lf 16040927409) (lf 981879282806915083))) (node (node (node (lf 10000375941) (lf 94563771711512) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 9150593966940080570422) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 891813892429758502) (lf 66526963769369) (lf 66526963769369)) (lf 3227907)) (node (node (lf 1543675923) (lf 1008926169741606936) (lf 1543675923) (lf 1543675923)) (node (lf 1548461) (lf 1035933474257289280) (lf 1548461) (lf 1548461)) (lf 15504007363) (lf 3277119)) (node (node (lf 6375612447) (lf 8265096202707324796972) (lf 6375612447) (lf 6375612447)) (node (lf 15369543813) (lf 1008926169741606998) (lf 15369543813) (lf 15369543813)) (lf 15638257893) (lf 3424615)) (node (node (lf 88859811120685952352403462) (lf 981901273039798324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 6051198665889813790732) (lf 13893198023) (lf 13893198023)) (lf 111830139851395718072385586) (lf 125351036878859))) (node (node (node (lf 106507) (lf 126450682724376) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 109956934729786) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 1071965575314260038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260687)) (node (node (lf 46732801155093) (lf 954857684640104492) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356162593) (lf 9150639008433912496192) (lf 35738356162593) (lf 35738356162593)) (lf 1099005867797004484) (lf 3227975)) (node (node (lf 1318945) (lf 8486511174787770613804) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 9150593986731289870426) (lf 44535120453701) (lf 44535120453701)) (lf 109412288176132714901618730) (lf 3252619)) (node (node (lf 90067113590792198824411146) (lf 1117012562409111604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698586323) (lf 7453178237092054122508) (lf 14698586323) (lf 14698586323)) (lf 2040053) (lf 5771837451))) (node (node (node (lf 1155205) (lf 119852807700504) (lf 1155205) (lf 1155205)) (node (lf 11437512784544503578646) (lf 136347495612474) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 53332690034775) (lf 3326241)) (node (node (lf 12215050386) (lf 8486322023603420708908) (lf 12215050386) (lf 12215050386)) (node (lf 1597507) (lf 8634058121173113978952) (lf 1597507) (lf 1597507)) (lf 108203214782563297027211302) (lf 3391829)) (node (node (lf 2885984291) (lf 1026920777309929524) (lf 2885984291) (lf 2885984291)) (node (lf 15638012101) (lf 1103463281961631756) (lf 15638012101) (lf 15638012101)) (lf 1648378493358686254) (lf 3539325)) (node (node (lf 11068532859376786243596) (lf 1026920777309962294) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307415701) (lf 7969885235038023893014) (lf 119311307415701) (lf 119311307415701)) (lf 2039929) (lf 1026930675532202056))))) (node (node (node (node (node (lf 155659) (lf 119856096297046) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 8043645207327418089526) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 765696604417376282) (lf 52232775721031) (lf 52232775721031)) (lf 136904835801273)) (node (node (lf 647179) (lf 136347495383064) (lf 647179) (lf 647179)) (node (lf 105015777091735) (lf 1117012562409111610) (lf 105015777091735) (lf 105015777091735)) (lf 15101321375) (lf 3408169)) (node (node (lf 48930482233367) (lf 954857684640153644) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033746499) (lf 9150593976835685220424) (lf 5033746499) (lf 5033746499)) (lf 131407277777095) (lf 3359063)) (node (node (lf 12013838499) (lf 109955995090996) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094792527882) (lf 1103469879702585366) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16040943791) (lf 9328607256))) (node (node (node (lf 1089541) (lf 1053968763756265483) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 981884780365398070) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882121) (lf 1044936279626416164) (lf 66526426882121) (lf 66526426882121)) (lf 16577716415)) (node (node (lf 5435957261) (lf 981901273039798296) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 9150485886046581620800) (lf 136352328261814) (lf 136352328261814)) (lf 1859683) (lf 3506485)) (node (node (lf 12684894349) (lf 9150449846254446313516) (lf 12684894349) (lf 12684894349)) (node (lf 11953940559313576148996) (lf 9150566961834990714964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 66527500755045) (lf 3514795)) (node (node (lf 55528357404677) (lf 1053947873035026484) (lf 55528357404677) (lf 55528357404677)) (node (lf 1695823) (lf 134703329247300) (lf 1695823) (lf 1695823)) (lf 1900720) (lf 100059182432263))) (node (node (node (lf 13221798021) (lf 1053936877918584856) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 9150620988537844842550) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930377) (lf 1044936279760633894) (lf 136904298930377) (lf 136904298930377)) (lf 3449251)) (node (node (lf 10403094675) (lf 1026943867054456856) (lf 10403094675) (lf 10403094675)) (node (lf 96111964126363120197550110) (lf 8634058116775067467840) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 59930162520101) (lf 3408193)) (node (node (lf 6375596055) (lf 981879282807259180) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 1026943867054456918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 136904835915977) (lf 3441003)) (node (node (lf 126456052433063) (lf 1117009263874179124) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040845519) (lf 7010429357724455305228) (lf 16040845519) (lf 16040845519)) (lf 2023651) (lf 100059450884107))) (node (node (node (lf 1269899) (lf 954863182198259736) (lf 1269899) (lf 1269899)) (node (lf 29140480991253) (lf 1053952271081603130) (lf 29140480991253) (lf 29140480991253)) (lf 122610245066907) (lf 3211543)) (node (node (lf 14295408773) (lf 1035922479140732972) (lf 14295408773) (lf 14295408773)) (node (lf 106115691421873) (lf 8486457146985404858440) (lf 106115691421873) (lf 106115691421873)) (lf 1892455) (lf 3490121)) (node (node (lf 10625756950164884619280) (lf 9150611975841031946284) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729796874309) (lf 9150639022727563657306) (lf 57729796874309) (lf 57729796874309)) (lf 130857656139978) (lf 3473785)) (node (node (lf 1053937981860438154) (lf 1035953265466703924) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1744981) (lf 828755799320117260) (lf 1744981) (lf 1744981)) (lf 8121147479) (lf 125351036928011)))) (node (node (node (node (lf 548883) (lf 136348770959446) (lf 548883) (lf 548883)) (node (lf 846771849111306380) (lf 900819986804178998) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641372183) (lf 828753601639006240) (lf 52232641372183) (lf 52232641372183)) (lf 1121530463204868280)) (node (node (lf 1433745) (lf 981890277923356696) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 1117015860944044090) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3260715)) (node (node (lf 10404368998033136959498) (lf 1026915279751823404) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235326147) (lf 8634112164368642523208) (lf 15235326147) (lf 15235326147)) (lf 131407143526599) (lf 3490135)) (node (node (lf 15235080355) (lf 123151745237044) (lf 15235080355) (lf 15235080355)) (node (lf 15772278987) (lf 1103472079396962336) (lf 15772278987) (lf 15772278987)) (lf 1958063) (lf 136347495104523))) (node (node (node (lf 2483200005) (lf 1117021359777448042) (lf 2483200005) (lf 2483200005)) (node (lf 16040468655) (lf 1116992771199778870) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 8560181053094384680996) (lf 66526963769429) (lf 66526963769429)) (lf 16510599358)) (node (node (lf 1187981) (lf 1117009263874179096) (lf 1187981) (lf 1187981)) (node (lf 34638576050203) (lf 8412670166292385923136) (lf 34638576050203) (lf 34638576050203)) (lf 6913024067) (lf 3522871)) (node (node (lf 103364831690892) (lf 8265042159511796252716) (lf 103364831690892) (lf 103364831690892)) (node (lf 125908377182403) (lf 9150593983432754987092) (lf 125908377182403) (lf 125908377182403)) (lf 8121032807) (lf 3391845)) (node (node (lf 125355869642914) (lf 981894675969933364) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 134705074077790) (lf 7449747535) (lf 7449747535)) (lf 974899) (lf 105562444922932))) (node (node (node (lf 1179780) (lf 105557411659800) (lf 1179780) (lf 1179780)) (node (lf 12953460909) (lf 105558888153146) (lf 12953460909) (lf 12953460909)) (node (lf 136354006204616) (lf 1044936280029069354) (lf 136354006204616) (lf 136354006204616)) (lf 3178765)) (node (node (lf 12013723795) (lf 1117018059967332376) (lf 12013723795) (lf 12013723795)) (node (lf 12953575607) (lf 8634085138372831739968) (lf 12953575607) (lf 12953575607)) (lf 107598678076773038304280644) (lf 3547567)) (node (node (lf 14966595743) (lf 1116987273641639980) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 1035953265466703958) (lf 127007486189767) (lf 127007486189767)) (lf 16712016073) (lf 3342703)) (node (node (lf 7046832167) (lf 126450683002932) (lf 7046832167) (lf 7046832167)) (node (lf 12396644407632502259728) (lf 666609716033650700) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1859763) (lf 1026920777309929483))) (node (node (node (lf 9887652990688889487364) (lf 1026920777309929496) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1387172460461588500) (lf 1008922871206674490) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 122060489244826) (lf 3195163)) (node (node (lf 84022336846697872777953286) (lf 7084369473998944649260) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115557105825) (lf 1026930672914841672) (lf 106115557105825) (lf 106115557105825)) (lf 61029808365639) (lf 3342667)) (node (node (lf 123708011454623) (lf 100059450884148) (lf 123708011454623) (lf 123708011454623)) (node (lf 119310502125765) (lf 8634112177562782056544) (lf 119310502125765) (lf 119310502125765)) (lf 7315742821) (lf 3219847)) (node (node (lf 26941055131685) (lf 1117019159478976564) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 828753600833699860) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575) (lf 136348770959418)))) (node (node (node (node (lf 1335429) (lf 1117012562409111563) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 8633977046484216512566) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 828755800930730020) (lf 1777753) (lf 1777753)) (lf 1007725)) (node (node (lf 1695883) (lf 109956934729752) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 1117019159478976570) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12986944728738600517712) (lf 3440941)) (node (node (lf 120407194820755) (lf 7379562415175108132908) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 1008922871206690900) (lf 14161633475) (lf 14161633475)) (lf 131407143297191) (lf 3473755)) (node (node (lf 1351717) (lf 136347495383092) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1103489671851704356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040943791) (lf 864785690750451723))) (node (node (node (lf 1220741) (lf 864785690750451736) (lf 1220741) (lf 1220741)) (node (lf 12819226791) (lf 9150566945342316298294) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 828759099599880230) (lf 66526426865689) (lf 66526426865689)) (lf 3187075)) (node (node (lf 1450129) (lf 126450683002904) (lf 1450129) (lf 1450129)) (node (lf 11585104749883086422042) (lf 981890277923536960) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15369789635) (lf 3473723)) (node (node (lf 2214846491) (lf 9150485875051465343020) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 8634112170965712289876) (lf 125907571875973) (lf 125907571875973)) (lf 7047258185) (lf 3539301)) (node (node (lf 1368103) (lf 1053952271081603124) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 5534689831825006821388) (lf 6375989319) (lf 6375989319)) (lf 811091) (lf 119852807651339))) (node (node (node (lf 1638544) (lf 119852807651352) (lf 1638544) (lf 1638544)) (node (lf 1466419) (lf 1035933474257109050) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1044936280431722544) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 94561892728876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292319) (lf 9150611986836148224064) (lf 12819292319) (lf 12819292319)) (lf 107598678076773038304034852) (lf 3342661)) (node (node (lf 12819095703) (lf 8634058105779951190060) (lf 12819095703) (lf 12819095703)) (node (lf 126457663258823) (lf 8412724223781565628506) (lf 126457663258823) (lf 126457663258823)) (lf 109412288176133265261609034) (lf 3424627)) (node (node (lf 162734700625956) (lf 1026940568519524404) (lf 162734700625956) (lf 162734700625956)) (node (lf 6107603027) (lf 8781316788803793485836) (lf 6107603027) (lf 6107603027)) (lf 958565) (lf 109955995090955))) (node (node (node (lf 1187981) (lf 109955995090968) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 1117009263874179130) (lf 34638307581975) (lf 34638307581975)) (lf 6241869909) (lf 3178785)) (node (node (lf 100615985488019) (lf 8043600165833586163756) (lf 100615985488019) (lf 100615985488019)) (node (lf 869299194305052832) (lf 8265123239698251857992) (lf 869299194305052832) (lf 869299194305052832)) (lf 108203214782563847118798918) (lf 3260753)) (node (node (lf 123708011454609) (lf 100061329932340) (lf 123708011454609) (lf 123708011454609)) (node (lf 15638012103) (lf 9150639028225121796196) (lf 15638012103) (lf 15638012103)) (lf 61030076833871) (lf 3441021)) (node (node (lf 11068532859376786292772) (lf 954863182198292534) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974708232082422267924) (lf 8560036930209727168534) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023655) (lf 1116998268757737483)))) (node (node (node (node (lf 1335443) (lf 1117015862219309152) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 8265096208204882935862) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603545) (lf 7969786163542802956324) (lf 48934106603545) (lf 48934106603545)) (lf 2007229)) (node (node (lf 927837191354318986) (lf 1035937872303685656) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076653868811560468630) (lf 8043681241621995257920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123709958062240) (lf 3375413)) (node (node (lf 12684845205) (lf 8265006130714777223212) (lf 12684845205) (lf 12684845205)) (node (lf 46734143692867) (lf 1117009263874195540) (lf 46734143692867) (lf 46734143692867)) (lf 9076843046387410583718) (lf 3342687)) (node (node (lf 6778363941) (lf 981890277923356724) (lf 6778363941) (lf 6778363941)) (node (lf 13557596300) (lf 134702523793446) (lf 13557596300) (lf 13557596300)) (lf 1949928) (lf 1026915282369413164))) (node (node (node (lf 11074117765) (lf 981879282806915096) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 8486529194683838267446) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426767385) (lf 909828290939273254) (lf 66526426767385) (lf 66526426767385)) (lf 3260675)) (node (node (lf 1812111379) (lf 1026940568519524376) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 1116998268757917760) (lf 1564735) (lf 1564735)) (lf 15504007331) (lf 3309887)) (node (node (lf 2080595991) (lf 8412670155297269645356) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 1026940568519524438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136904835916005) (lf 3457383)) (node (node (lf 127005875298467) (lf 1008922871206674484) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 6124985642184786214924) (lf 14966972619) (lf 14966972619)) (lf 2023669) (lf 126450682724363))) (node (node (node (lf 221195) (lf 128649974415384) (lf 221195) (lf 221195)) (node (lf 3959840787) (lf 981894675969933370) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825608357357895706) (lf 1044953873154637912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293455)) (node (node (lf 46732801122309) (lf 94563771777068) (lf 46732801122309) (lf 46732801122309)) (node (lf 175926223028272) (lf 954873077937373256) (lf 175926223028272) (lf 175926223028272)) (lf 1099005867797004452) (lf 3260743)) (node (node (lf 35736342749209) (lf 8634085127377715462188) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933166964805) (lf 8486529214475047567450) (lf 48933166964805) (lf 48933166964805)) (lf 131407411962059) (lf 3375481)) (node (node (lf 90068884532267569981440010) (lf 1026943867054456884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 6272613637970259607564) (lf 14295916739) (lf 14295916739)) (lf 2007269) (lf 119852807700491))) (node (node (node (lf 1417357) (lf 123151745237016) (lf 1417357) (lf 1417357)) (node (lf 11437512780695877238806) (lf 1008926169741606970) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 53332690034767) (lf 3227943)) (node (node (lf 12215107735) (lf 8633895976193365557292) (lf 12215107735) (lf 12215107735)) (node (lf 4765294659) (lf 9150566955237920948296) (lf 4765294659) (lf 4765294659)) (lf 131407277777123) (lf 3424597)) (node (node (lf 6644080675) (lf 1035927976698888244) (lf 6644080675) (lf 6644080675)) (node (lf 15638143177) (lf 1103472078054785036) (lf 15638143177) (lf 15638143177)) (lf 13503516619794991923246) (lf 3383707)) (node (node (lf 97318390292645) (lf 1053942375476838454) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098997070630109380) (lf 8560181045397803286550) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 13872496543863466164312) (lf 1117002668079775816))))) (node (node (node (node (node (lf 286731) (lf 123151745466379) (lf 286731) (lf 286731)) (node (lf 103915728511117) (lf 8265006136212335362102) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775720983) (lf 8191120065332397817882) (lf 52232775720983) (lf 52232775720983)) (lf 1121531563521933528)) (node (node (lf 81605370723245044590002182) (lf 900825483422728216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 1026943867054456890) (lf 101717107859607) (lf 101717107859607)) (lf 14967070927) (lf 3457321)) (node (node (lf 48930482233365) (lf 94563771826220) (lf 48930482233365) (lf 48930482233365)) (node (lf 13356277955) (lf 8486529204579442917448) (lf 13356277955) (lf 13356277955)) (lf 131407277777063) (lf 3408215)) (node (node (lf 15235063971) (lf 116553870164020) (lf 15235063971) (lf 15235063971)) (node (lf 12175328519692063694858) (lf 134702523662358) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1958119) (lf 125351036649483))) (node (node (node (lf 1409392645) (lf 1117019159478976523) (lf 1409392645) (lf 1409392645)) (node (lf 11879702699) (lf 1008906378532274230) (lf 11879702699) (lf 11879702699)) (node (lf 48934106505241) (lf 1071957877390688292) (lf 48934106505241) (lf 48934106505241)) (lf 16040845503)) (node (node (lf 3288604689) (lf 1008922871206674456) (lf 3288604689) (lf 3288604689)) (node (lf 16644513974) (lf 954868679890862144) (lf 16644513974) (lf 16644513974)) (lf 6913040483) (lf 3522869)) (node (node (lf 12684796045) (lf 7822320301741961707564) (lf 12684796045) (lf 12684796045)) (node (lf 11953940565910847266820) (lf 8412724220483030745172) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 57731273498697) (lf 3539297)) (node (node (lf 125905692565667) (lf 1116998268757737524) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 134703463465030) (lf 5436465227) (lf 5436465227)) (lf 1007735) (lf 100059182432267))) (node (node (node (lf 188423) (lf 1116987273641295896) (lf 188423) (lf 188423)) (node (lf 11879702701) (lf 9150639002936354357302) (lf 11879702701) (lf 11879702701)) (node (lf 1117015867454554312) (lf 1071957877524906022) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3514795)) (node (node (lf 12013707411) (lf 1053965465221333016) (lf 12013707411) (lf 12013707411)) (node (lf 11732417495893935505438) (lf 9150566950839874437184) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 59930430971941) (lf 3440961)) (node (node (lf 10805829787) (lf 1008900880974135340) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1035951066443415638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712016101) (lf 3457387)) (node (node (lf 1035927981531652258) (lf 119852807929908) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12396644407632502259728) (lf 7231790286609372577804) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023635) (lf 100061329932299))) (node (node (node (lf 1400971) (lf 100061329932312) (lf 1400971) (lf 1400971)) (node (lf 1387172460461703204) (lf 1117002666804314170) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 122610245001371) (lf 3227927)) (node (node (lf 116558232961156) (lf 1053936877918650412) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389105) (lf 9150539933640156676168) (lf 106115691389105) (lf 106115691389105)) (lf 61029942616135) (lf 3195211)) (node (node (lf 87046201075363972919787536) (lf 8634112148975479734316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333810761) (lf 8486529217773582450784) (lf 57730333810761) (lf 57730333810761)) (lf 130857656139946) (lf 3506553)) (node (node (lf 1053936882281627786) (lf 1053967664244621364) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 48933972369429) (lf 7453250294686092181516) (lf 48933972369429) (lf 48933972369429)) (lf 8121147447) (lf 126450682773515)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940571136852058) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580074636) (lf 8043681236124437119030) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 103367511432038939215151174) (lf 6272640672762163413028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1007723)) (node (node (lf 1695889) (lf 1026926274868150296) (lf 1695889) (lf 1695889)) (node (lf 135802505322663) (lf 1035953265466703930) (lf 135802505322663) (lf 135802505322663)) (lf 53332690018337) (lf 3309867)) (node (node (lf 85232590957989897410068490) (lf 1035922479140782124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 9150620998433449492552) (lf 13624729795) (lf 13624729795)) (lf 131407143526567) (lf 3359067)) (node (node (lf 12013887651) (lf 125351036928052) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 134702523744288) (lf 14698504387) (lf 14698504387)) (lf 16040943847) (lf 136348770959384))) (node (node (node (lf 4630683653) (lf 94561490010136) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 8265123229802647207990) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 8781541981979301953572) (lf 53332287332377) (lf 53332287332377)) (lf 15973728446)) (node (node (lf 10805715085) (lf 119852807929880) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909034) (lf 8486457142587358347328) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 106993846205060452603936802) (lf 3359035)) (node (node (lf 103364428988556) (lf 8412616112101741101100) (lf 103364428988556) (lf 103364428988556)) (node (lf 14295834821) (lf 8486529211176512684116) (lf 14295834821) (lf 14295834821)) (lf 7047274569) (lf 3424613)) (node (node (lf 125355399856260) (lf 1008916274136809524) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 134705745166440) (lf 5302214727) (lf 5302214727)) (lf 1007715) (lf 109955995041803))) (node (node (node (lf 13422952580) (lf 109955995041816) (lf 13422952580) (lf 13422952580)) (node (lf 11879686289) (lf 981890277923356730) (lf 11879686289) (lf 11879686289)) (node (lf 136354476007624) (lf 8560181056392919564330) (lf 136354476007624) (lf 136354476007624)) (lf 3195149)) (node (node (lf 14161207443) (lf 1117019159478976536) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 9150593972437638709312) (lf 12953575599) (lf 12953575599)) (lf 107598678076773038304280612) (lf 3178821)) (node (node (lf 10671579287) (lf 8265123224305089069100) (lf 10671579287) (lf 10671579287)) (node (lf 113263121064130) (lf 1117018059967332438) (lf 113263121064130) (lf 113263121064130)) (lf 1117020816129425608) (lf 3482023)) (node (node (lf 7046832165) (lf 128649974693940) (lf 7046832165) (lf 7046832165)) (node (lf 1513262256791027728) (lf 7969660049559096819724) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1728691) (lf 1035927976698888203))) (node (node (node (lf 1206973497100812292) (lf 1053942375476805656) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499191) (lf 1026937269984591930) (lf 1499191) (lf 1499191)) (lf 122060489179290) (lf 3244315)) (node (node (lf 84023517438318590189256710) (lf 7379517379178834346028) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288670369) (lf 1035937872303800392) (lf 106115288670369) (lf 106115288670369)) (lf 61029808365607) (lf 3178833)) (node (node (lf 12953329809) (lf 864791188308672564) (lf 12953329809) (lf 12953329809)) (node (lf 128106595147973) (lf 9150621011627589025888) (lf 128106595147973) (lf 128106595147973)) (lf 7315742765) (lf 3375485)) (node (node (lf 26941055131661) (lf 1117021358502264884) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995510293) (lf 972878684514615316) (lf 51132995510293) (lf 51132995510293)) (lf 2040055) (lf 1026926274868150283)))) (node (node (node (node (lf 1597573) (lf 1117012563684425818) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 9150485880549023481910) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348821) (lf 7305676355290286866468) (lf 53332287348821) (lf 53332287348821)) (lf 1007709)) (node (node (lf 1433759) (lf 981894675969933336) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 1117021358502264890) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738600517664) (lf 3457325)) (node (node (lf 981871590588432522) (lf 7822284272944942678060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 1026937269984608340) (lf 15235375299) (lf 15235375299)) (lf 9076870068535266394310) (lf 3490139)) (node (node (lf 29140078338083) (lf 900825483422728244) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713357) (lf 1103490771363348516) (lf 13624713357) (lf 13624713357)) (lf 16040911055) (lf 954857684640038923))) (node (node (node (lf 1351813) (lf 900814488306286616) (lf 1351813) (lf 1351813)) (node (lf 16040452263) (lf 8412724203990356328502) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 855785095410728998) (lf 66526963769417) (lf 66526963769417)) (lf 3195139)) (node (node (lf 11879587985) (lf 128649974693912) (lf 11879587985) (lf 11879587985)) (node (lf 12953559213) (lf 1008911876090413120) (lf 12953559213) (lf 12953559213)) (lf 15369789603) (lf 3506491)) (node (node (lf 2214846487) (lf 954857684774584364) (lf 2214846487) (lf 2214846487)) (node (lf 15369674949) (lf 9150621005030519259220) (lf 15369674949) (lf 15369674949)) (lf 8121032777) (lf 3359079)) (node (node (lf 6912532515) (lf 1117002666804314164) (lf 6912532515) (lf 6912532515)) (node (lf 7449731143) (lf 5682263784414951669772) (lf 7449731143) (lf 7449731143)) (lf 811059) (lf 119856096297012))) (node (node (node (lf 13422952580) (lf 123151745187864) (lf 13422952580) (lf 13422952580)) (node (lf 3691421747) (lf 1116998268757737530) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 972886383511928902) (lf 50033349713947) (lf 50033349713947)) (lf 3211535)) (node (node (lf 1220629) (lf 864785690750517292) (lf 1220629) (lf 1220629)) (node (lf 864796144030826654) (lf 8634112159970596012096) (lf 864796144030826654) (lf 864796144030826654)) (lf 128108474425541) (lf 3162439)) (node (node (lf 14966579351) (lf 9150566939844758159404) (lf 14966579351) (lf 14966579351)) (node (lf 126457663250626) (lf 8486511200076538052698) (lf 126457663250626) (lf 126457663250626)) (lf 109412288176133265261609002) (lf 3506547)) (node (node (lf 1400875) (lf 1035947767908483124) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 6272568601973985820684) (lf 6107619411) (lf 6107619411)) (lf 958549) (lf 109960491499578))) (node (node (node (lf 11611021453) (lf 116553870163992) (lf 11611021453) (lf 11611021453)) (node (lf 65425170161703) (lf 123151745466426) (lf 65425170161703) (lf 65425170161703)) (lf 6510321749) (lf 3244321)) (node (node (lf 100066162565266) (lf 8264961094718503436332) (lf 100066162565266) (lf 100066162565266)) (node (lf 869299194036617376) (lf 8412697192288196706376) (lf 869299194036617376) (lf 869299194036617376)) (lf 108203214782563847118798886) (lf 3342673)) (node (node (lf 1008911880453079184) (lf 981884780365135924) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107668906181) (lf 9150639029324633423974) (lf 128107668906181) (lf 128107668906181)) (lf 13503516619794991923246) (lf 3473789)) (node (node (lf 11068532859376786292748) (lf 981884780365168694) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726246480931749908) (lf 972878684648833046) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023607) (lf 1116998270033264704)))) (node (node (node (node (lf 1597587) (lf 1035953265466703883) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 8412670160794827784246) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348809) (lf 8560081973902582349860) (lf 53332287348809) (lf 53332287348809)) (lf 1999036)) (node (node (lf 1187857) (lf 1053952271081603096) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 8412616123096857378880) (lf 136902151184567) (lf 136902151184567)) (lf 15101313184) (lf 3391797)) (node (node (lf 12684845197) (lf 8412580083304722071596) (lf 12684845197) (lf 12684845197)) (node (lf 55531042054213) (lf 8412697198885266473044) (lf 55531042054213) (lf 55531042054213)) (lf 9076870068535266164902) (lf 3408225)) (node (node (lf 6778429477) (lf 1008911876090232884) (lf 6778429477) (lf 6778429477)) (node (lf 1654924) (lf 101166210834470) (lf 1654924) (lf 1654924)) (lf 15973810352) (lf 1035922479140667403))) (node (node (node (lf 13221601413) (lf 1008900880973791256) (lf 13221601413) (lf 13221601413)) (node (lf 4362477613) (lf 8634103147273783115830) (lf 4362477613) (lf 4362477613)) (node (lf 123709622493385) (lf 101166210482214) (lf 123709622493385) (lf 123709622493385)) (lf 3285391)) (node (node (lf 5570207763) (lf 1035947767908483096) (lf 5570207763) (lf 5570207763)) (node (lf 35738356244535) (lf 8265123235300205346880) (lf 35738356244535) (lf 35738356244535)) (lf 15772442819) (lf 3326271)) (node (node (lf 4228112411) (lf 8486457131592242069548) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 1035947767908483158) (lf 1630279) (lf 1630279)) (lf 128108608659657) (lf 3309929)) (node (node (lf 100067236438178) (lf 1026937269984591924) (lf 100067236438178) (lf 100067236438178)) (node (lf 16040714443) (lf 6272559594774731063308) (lf 16040714443) (lf 16040714443)) (lf 2007267) (lf 128652189450292))) (node (node (node (lf 352267) (lf 136347495333912) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 1008916274136809530) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 8191327255104513048646) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326223)) (node (node (lf 10182836929063844724740) (lf 981879282806980652) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 175926223028256) (lf 8043735289215570313288) (lf 175926223028256) (lf 175926223028256)) (lf 9003056068993060733092) (lf 3293511)) (node (node (lf 35736342700049) (lf 9150593961442522431532) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933703852103) (lf 8634103167064992415834) (lf 48933703852103) (lf 48933703852103)) (lf 131407411962027) (lf 3408249)) (node (node (lf 129204227498147) (lf 1035951066443415604) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916691) (lf 828752500785184780) (lf 14295916691) (lf 14295916691)) (lf 2007253) (lf 123151745236999))) (node (node (node (lf 139275) (lf 125351036928024) (lf 139275) (lf 139275)) (node (lf 105015777091763) (lf 1026940568519524410) (lf 105015777091763) (lf 105015777091763)) (lf 12913153249393756454942) (lf 3260711)) (node (node (lf 100066162565266) (lf 9150404810258172526636) (lf 100066162565266) (lf 100066162565266)) (node (lf 5033730115) (lf 8412724213885960978504) (lf 5033730115) (lf 5033730115)) (lf 128108608643271) (lf 3473749)) (node (node (lf 2886000675) (lf 1053942375476805684) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874296258756) (lf 134702523580428) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040943847) (lf 94560952975371)) (node (node (lf 103915728511147) (lf 1116992771199549494) (lf 103915728511147) (lf 103915728511147)) (node (lf 1098997070630109332) (lf 6272613645666841002010) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1693419988264583272) (lf 1008922874092453972))))))
set_option maxRecDepth 524288 in
private def p25618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18da368c76d0da1186e3bd861a8ee31de430d47598ee2186a3abc7770c351d463ba861a8b771d642dd47298eae16ea320c7510b7512be39484ae801f1904007463d8c7a003a31dc63b001d18de31b800e8c6718cc00742c5855a04fc10e82c48daf030402386d69aef04d46bb4d218bb2348222dc61108b515162f88544997b019c65e4cb380ce32ca65ac06719690806033820089bb177426e41e980ce07a20f0c06703c1078e03381e283cb019c0f24c7380ce31ca0f3c06703cd181e2ed860687ff177c1ff44e38bba138a26fc5dd09bd13862ee84e08807177c20143fd8bbe0ff2200c5df080118262ed86088c17176c3054cc98be2332264dc30f1935323601b8c8c992300e46484d7780ba35da6c0c4bf004535fe35186978e9e1a5a6bec2b7041103de0a480f69af71bbc1e546ed8b0218ba35ec71b0d7901b636086ec8053016c05181f1005201b263ac493078d1a2e34581dc8cb7019c63a4457806e0142229c45708a631da043c65b010d19fe019867e9af300dc6494d77817a042a6bac037195535ce1e98c769ae3005402640f781ee004c64940578072015a6b7c4910795198e3a486629adb017c68b4d63994e148232bc087060a358c32b4d6b80c601a41cf4d69860a3552373c76d0dcd359e033822701393596127809c9ac71db437383829a0b021c68280ee9ac302c46af439580d20e526afc2290139357609f805d018209d468b4d5b845616826acc0b107451976043865d0e361d2c2bd4d578452168232ac073041d18d604386350ca9197e32f80869aab154c1c44c878922321a6a9c655010d1d4e3b987530b75354612682f49a9f12441e646bb8e921aea6a6c6670cdd18e600780870c7218da347c71b0d1d352e0ab80f89a8b04fc02e8d448da71d6c3694d49835a06bc0c1820a9a8f052407c46e18d821b826a2c2c502161af438d86729a17342c0434d43830606aa6a0c657010d18fe15680870c7e042a69fc2ef0555321e04383cd190e195269ec22d0b3934ee69882e082c719dc0b14d39849a082a375c1810dd5076e15681da88b711cc1eb847b08b534de03e820c9a6b08fc17046b18ee61ac224ec415093934ce37b86c10ca50816058820504a534c63b086c69a5f17fc696c61b0ebe1dcc3b84d2b8d461a1e3a786869a53030c07d46478c8e1c02693c721092d1c463b987109a4b179c2ff8279039a0b723b0c7630ec1348e32e80868df71dcc37d46af8bb20964134464b85ba192c3574d2184b2099a68fc52518e134762e9825905621abc3be875d0bfd33f60aa8cfc9a3708ec2d0468b810e18e43454ca9806e32a268cc17f09e606ea33ec75b0cf9345e02380871a0a03ca68ac77d0d5d344e18483a29a2317641338ce70bfd193e3b6864e98ef16ec30d8c770ea133fe2dd8cff0e55343e3b6868a9a1b021c0378d0b8caa1dac32646598cb2021a36dc75b0db51a06340871b0dbd342601a804c9a0f34140434d039a06021a333c75b0ccd3416333875b0cb1340e32d850901d91bae11a8283037d19c63a486708daf04f4076466d8ed61b5a31fc66d0c731db432b4003821a19b433886390c7e195c375808700060e0a680c08b04a519fe056804c8cd319a43a4867e99ff1df43a841b380ce06ca64cc0691931190e32186808e871dcc3a14cfd850a03da0d9c23103c906b60d68015036533ee1bc8052822f0194065811699f30c1c1a94cf7802e00840d5476f8ede186a67ac065022d33ce1e0849a99e3148c2ce4cef8b0e18aa356c5df065e0ff2324c6490d59336666c86ae8317062c0c685d099770ae465d45458bb6110c2a286068c8f191c3b34ced857233ae2ef861e99d301d41d14ccb99961aba673c75f0d3f1dcc34f46458ec2191436382dc99cb08ec16e46358c6a1bbc1e44ce38bd20d042074cc98bb63322361c1870045192e32586c299c3058416f4cdf8d861aa63be86a899bb15342ce4cdb82c22102350c6a105be19143634cd98efa1a7266bc269193b186c64e86a08c03174c3004cd58bb6187a669c0eb04f5334612b81b904f11d563aa85ba8dfb1d8c37e4ccf8bde18aa666c6f90e1f1df43874ccb8efa1d72664c5410c0d331e05b8252998b176c2a686069987103c37c87058efa1c12660c7630d4132fe12882498492027265ec1910466078a65dc16f00ea04b265cc5ed084603ac2084cb78b7e31ea65ac23103c132ce11781e299630cdc1cc4caf87260e62390c7610ec61c8226dc5dd09b532b62eb841907a60fc2100c18304020782655c0b5009932a61be8052994f01a41dd830f07293296045808f0915328e15b861e809f02cc0274ca18dba14263a4866889ff0d4427f85090ba1327e30d872f193b1d8c3ba4187830a061c2e84c9b87760d3a64cc3bd0729325e2ce85a5045a0f1404e4c95829a122a649c0b3009932460598379009d1836222860c991f176c2f7860a991b02d40284c8b86f60142644c3c70dae321e3b586ee990b186c16e87710ee61b12641c5e708761802640c5c118ff0aec30f4c7d8b8231ee15c861e98f3116430d870f18ef1df43b74c7584660792639c18903c131c62e985ff099e31be3af872d8ee61cb2636c5d30bca10a43004c6b8ba614dc21b860298d3174c2f3860098cf0f741ef802298cb184c12d82bf055d318e239861108f60f5c22c4c61837207422fec5d30bf9) (q (ReplayFast.packedGroup 6 0x8ac1294e298e461dc26a7c02f1a9d389e03382310139389605d80c1176d388e0688cf49a0b011c6824d4d827a042c6a680ee9c4301140114e1f876e139c1a34e1d829e032c07f4e0987763822683c1371a0e03c270dccc10d8d386603e81309c2f129c2674e1587a6105c1f94e138e3a1caa708c32f0805383e1ed86ac9c1b0f6c1fe4e0b888237e2704c30f06a1381e39787449c0b09ac2db84d29c07176c63f4e018c0e171426e4dff84ae1a9c1334dfd8e021dc26fdc473092d37e61ed83fe9b9b15b46e64df787b610026fac54909b537ce19984029be302dc24d814d192d1a4639b86909bdf0e4c2384ded866e13826f5c6b319821aba6f4c4b30ac937961c9846a9bbf0c6c1fe4ddd8666136a6edc4b7004537163b386009acb017403087e707aa1c4c412c6fd07e5207e19883a290331b44378480b8ebe18023cfc0e508011c6625b84b500451c56216849d87e20c6c1d14201904a080440c87191016120c242849d0e2a1a5c02c805b00be16742d0823b103e209c0fb879e904f091c6b2481f80b2127438987611b8a209c2a38ccf103e08ac2b8809d049e1e7a6e2c5230bca17fa38cc719104b16046e288248e33127438c86b90c5e0af46ed4dc5893a1c543a087190d720174030805f0ae6156c2db8ddc90233724314449d840220644088059093a372431747e788ea371224ec2bd04022064408805900ba017c3f38dc90c5216f424e82b29b9316342c58d318f7a127a3f8c58d01391f3e69882de8f7b05c40b5809c893b17bc41387bd0d621b1424e88250c1e17dc3e7805d057a188c3ad85230c3e167c15c823b05ba1fc224ec5ef104e17dc2f085c50402206440885810dda187c2b382bd057208c46ed82d70d6605ac3b0849d0c01204602e806108f21204408880b08c30f5c2304b818836372a400c7410ead117615e82de84031f9c6ef86191b920174030805b00be080440f856d0ae220943cf8581057601f4314862b0c3e2e0423c82bd07260acc40886b70e2e1172100c2011002377c30c805d00c2017c2ee861f05761ef43cf82590ade0ad441286b70966160438b85651b8a0e4c40842019bbe37242ef861f05761e7c2b8856f103e209419b84b30b0213843158567046208026efc05d00b6017c6ef84771002177c30f82bb0f7a1e7c3f38259056a379435a4ddf9bbe1f9a6f3c61b0b4e18026f2c697033607e26f1c4b309b9377e6ef861300ba017c3de876f04b2345415a4de19a5a17f26efc5d90f79377615a87e69bb7017402f82b30fcd376612685a09baf0af46eac5810c55374e12c82b49ba3110c6624dcf8306078a6e6c06100be371a6e5cd2d0c01372640585ef104e10842fb85e10f9e1f9c02e805f04b60ad435987610c01371e25485589b8b0f5422f4dc380c602bc04e4dc1802606aa6dfc30706da0d3a165c2ad0595344e68983949b7b12e42b24dbb89ce15da6dcc0b5191700e46454db7828609d40764db582aa03e26c0c4c11b011446228848a8a1b143428885d09b6719fc0944db18bee18a2189c31306221742345c05f043a0ab43454daf85da187a6d6cc930292004c07c4dab8b1618a26d4c3d508b1369e115814b05ad3696175861e9b4709bc07e4da18b2618a26cfc0130099367625984da9b37055411582e7050a0b5a6ccc5810ad1365e23987509b2b08b41294d9382b20b5a6c8c2fd0689363e2c1809c9b1b0aec1064d8b87820d5a6c4c3c106a9361e1e0834e9b0b09641574d838dee0f3a6b4cd2119b20aba6aec2670d3e1b1416e4d55860e0d3a6a9c40d01e5353e1f680e09a3b03bc6a6810c8ef31de416b46638cc618f268cc77d1a4106c60c381b08efb190434e477b806e01323bcc2390c511dde275877585fa0d1a186c15501f90c2e186830b0ba11dce0a086cc8edb1aa434e41238246187a3b5c0c301f11d8e093861e8537049430f42938526172414d46818d020d1a001c06100051d6e2f38d1c83b7017c0ed47598756353a3aac0611aa91d3e0308d688e9b08846ae474b80963462306c5db0c19156e307855a8ab3183c2ac45578c1e155a2aac60f0aa91186308846088bb184422e44598c221162268c5d509a1134e2ea84d282170174085410d80ba0432087c05d021d0d1e0258346870b01841c2434580960d121a5c04b06950d260258348837701240dd40f3808e03ca077c04701dd03c602380f081db011c076438380c20e0a1c3c061070d01be02d806e80e3016c038426b8bb209aa134c5d904d109b62ec826c87eb175c1fa43f98bae0fe21fbc5d707ed0fce2eb83f284cf176413341dd80be07721c4c061071117fe2e985fe855f184c157445f8c22117a15ac61305690ace30982b28563184c15846038ba6180a1f8c5d707e113562ea84d4899b175426644cf8baa133a3a3c7630ea91cee3b1873a8e131d8c384472f8ec61cba392c7730eb11a4e3b986928c771d6c31d46618eb61982366c76b1aa518ce3b586328d971b3436546b98d9a1ae2353c6cd0d4d1a6636686988d131b3434447238e4a1c8a38bc7250e2d1c36392870c8e031c9438046e58e4a1b923a0c74f0e8d1cf63a7873c8dc71d3c37147318e9e1cc2320c77d0c811cde3be87408e3b1df439b46c18d821d3238dc6c10e391bde36086f68dab1b0436a44af8e3612ba3a4c71b0e951cfe38d873e8cf31d2433c46378eda) (ReplayFast.packedGroup 6 0x17c428b4fa9998209b27d3c69d04cd3e9628f875e9f4712446bd4ccd87aa1f9c66683f09f4316f430f4f9f877e168266ccdd319b234827cec34109e93e6e2a384dc9f330c7c6564f978a9a16927cac44509353e4e02283a29f231a9c1344f139e2631a27c7c7cf18d13e362e985d713893e2e0a3809c9f130cec1d14d07808e341a7c3c42b085a2c2a1fcc3f91f0b399c1364f83831208bc0f44f818bde18b27bfc42b085a105c5794f7d8842228a7bdc3f31ef316e41344d2d9a5a180a7bbc6130c1e264a7bac2a317553dce215842d136d3dc62108dca9edf10b4217885e9d8b10ec762468b827e1a2a3adc6130eb53ae62928eb89edb02cc02a4ea58a5a3a92165c21d059536ee1db8dba9e9f17947a74ed788ee3b5a769c2291da539c623a8e709d9b05047664eb18ada3ac27b5c0a500dd390e1158e429a9b03046a641db843a076a3acc0a90eb11d561d987548e9f0ebc3a7474b843e1d2a7a4c3a71e9138d62b68e349d8f032c7634e1588ee38526b2c4751ac9320e2e98c8288cb054c2324cbd8abe32f2639c22f18e53da602e805f1ba53d9e1e08dbe9ecb068c0fc4f63887e126a7b0c173093d3d7e0c081be9cdb036c7364f5d8bca17f27adc2cd1d9d3d6615e8ece9eaf14a40ce85711c2d3d5611481c49ea714a40ce857103a6385c39686849dff02c477f4d57838a08dc6ab4f518302070a764c17f1d913d3e20d83d30825119606984649e9b0f6c2364f4b897a008a7a4c2ff07053b462828ed099670624659446981a611a467a4f4781663b527a2c03106ca13241924db19b620b5a67ec0cb19f912fe25f83910ac93bc605b8ef09e8708a40e0481986c600ac05283a905fa20641ae86d90db61b443798323085e0f1a40cc3630056029420e8423064620641e34f41883a108c2148b2c9e7f02d476a4f3d802e0d3a75cc5e3094e3ae42ff4f3b894e14942ff875f0e5a1d4c30a84cc9e7311d41ea83f09e6f11b41ca4cb19962113279ac6450c053cce09b80a71a093cc60d584e08d931c8c3644f2f8232187a796c40d01dd3cae0a280ec9e0f0a6c1d14e458c3e0aec7224dc59e0e33d2386c5e5081e1c346e240a1804e02840374f2981c219be330866e9e4f172c2004f25866e3c92372c5fd0dca0da2792c4b109b53c8e3b286029e430aec73d4f1f83b2319278ec6a704d93c6e2f286009e3317fc67382689e2f39fc26a4f15820a04dc0b34d7b8d9a35ea737c4751cdd3a0e74186ae9e271d7c34f8e7c9e2319043ae4f0f8c8e17f2786c6dd0db6142432c800501dd3c2e254856d099d3c2625884dc8dcb1b943b3451f8d3e09b228dc51f0b8a146a783c467073d3c16233839702513c0e2dc85ad081d3c061c985649dff081c1294efd80fa0e8a77dc30507053be63af8ef78d3e099a77ac19f1a413bce74386029de331fc1294e9d8ae23a72777c3d319c53bb62f9829f0c113bae2f786089dd317bc3034c8f8542323a773c3d307e1357612b8d5c9dcb1df41334ee39cfe099a334c5db18f503ce0dd866901e53b8615d807d041d386615d8e189dbf1a7c1344edd857a333a76dce670d5d3b66258851c9daf036c70a4ed586fa0152769c04d002a06fa66fccdf05bd3b1e0a780f886bb0bf41ae8344806700cc7634cfb807233ea374c38306461b4c3744ed187860d42767c5f70c5511962328cf49d9b11540874ecb862e1742764c21b0375347609e80c102023472763c0ad00a13b160b08ec38f9e180a760c2bb025a3afe09880c519e93af6689839e9d771cdc34e4eb98ebe1cb42664eb78b0e3ad62fa86289d67178c2fe4e05806a014a381c4430d590fd618f870307ea16d42dc84d31cfe09a2381c6ff0e061cc43538e049d630c7c757c4a9099939ae2d585ad1cd53ab62fb82cd0c593aae1c983a08a7f12c429f4ea9857601f41054c9d8bb23272753c7350d120742752c1b918893a8e3a88cc104cd14fe29f84da9d430af4677c5f519dd3a7e0f88be49d3b067426a446f80d201942374e9380c6006400880651cca3a4a74dc54d0c1138a671484969d2f33b474b47298e523a6638083f09d2f0ae474ac063003200440328e9381ce04ba748c1a31a413a3e24586ec9d1b122c3174e8b8afe167a744c573057a18aa743c75f0d3e1aba742c2691d071a9c3b48600835f15cc315401b80c60044033801b035e0832740c4cf1cff1cc43514e7d84ae09a2739c2b900c601947394c9d993a348273dc5dd0c3d39e63af869f1a4139de25484ce9ceb01a4032848108dd39ce0b9812c9ce310bc737c3d507e5399603480651cc9334e2f68cd29cdb0f4c20e83f29cd70fcc734c2691ccf1a9c3814e6587b611c227ec4fd0ba134e615b8d389cc71d0435a4e61841a004400d81ae900320042ab4e5f84f6397632485fe9a73018c0338d389cb7184c3924e5980d2019c6cc4e4b8c26392a72ac5e71ca9395e35886aa9ca31a9c7284e5584f61804324c6490ed11db63b6827a904b20943a84dfd9bfa0fc2729c5810b4139463b485fe9c9f08bc0c481c09c9b08a47234e4b8ade07643b78d15055d39260c781910ba1391e0c081c09c8b02dc17782529c8702dc720c14b013938fe05b814d013938f61e183549c77089c0fe8e398306078271bcc6f0bfd38d625484d29c67174c6968c688c170a843054e3188aa0e0a717c04101cd38b611582d69c57))) (q (ReplayFast.packedGroup 6 0x68c2f3825704ce1a8c35387310ed2134c6ef86009dc73b8c71a50e38e5e3304136826701ae16dc8718400a1df068c12b90eea2170c6c2014c6f8ada31ba884c421087622ba818c5332061441e1c08398a20b08ec0fa51038d261b12880c5710ada25aa87fcd33078d3ebe21684770baa372c392903309923eba87ec0ab079143ee0d18dcaa1f3161c2ce4f238e623c8a82bc53318dd202e2f3880a87df15b44aa43eb87de0fa41f59056a1ef161c7fc4e778ae215b44a04c6f8bfa31bc73b50f5886a106c45850f38702371a878c58d197e41f404e507184d241c42084ee584ae3b92877c5ed0efa3fd2876c3c10a3543ae2248ee8a1d3042409550e7834608fc0fa50e58886181a78ec47701b63c72871c31b09a5438623b9046a1bf12a42ab4fa983463ea40fc50d7833e435a64fc60f193d437634c8734a1b711dc2398b1ea1b311dc2398ade937711dc23989baa1af3fd473f8e76a1ab068c869cee31ced434623990b4a19f06e427b4fd788e63f5a866c3bd0915432e1df8ecb07293a8e0d18ea2a193149c70b50c79cfe134a22ec47908ba3e02862c1a307e9430e42080eb129140a62ea9028a18335d42d24fe18baa3f82734c0db1cd142fe12b8e70a17b136c02281aaa17710e457350b9813608cc74650b78bea18aa76ec5731db942d60b0900f0c3542ce1c0831b073142c60b08e2899730f5c23d8cb89ce3036c7348e70a00f036c80350af8b161672816c435205918ce31986cf0649137e25884de970317945c050ad88f218b2855c16105c142a623c8eb69bcf16ac6fe4dcb9bce1a9c13385b30b5a372a853c52d214d4296852900aa14f14dc5724f8980f63e22852c42f08662c12851c2570bce09e284fc47708ea2d6a84ec23f05b93dce7b989b713c610ac4e24f73a13a3dcc21b89a8a13b26bc21889bc957f11dc23a8abea0172324450842b1159333623a8ccc9eff402c7bf9085115a3d0458e500ba13e402c84e50a188e62c9284fcb15165a1094570509d960a10645a54bef81b62fba84dc421135542661de83bf1ffd425e308860f13b142562f385e512e9424e22783fca123424442784231355424621c841f10a5423e846885708522722846c43b0842214a845c14b025534b62e98d2ca113211c211894ca10f230c2118b42a10b10ec21084371129226644c8429087a2baa44cc899084a22c2841c06500c604ba66bc5d919ad4206308860f16c9379e3b48de6a0ff026c245507d82de0bd27e3c3d10b723f1a83dc19b04cd41e628e851907860d3a7e3cfc70801061e0c381aaa0ef042422f4fa99f521a5283ac19b1fe93f962f38fe4a067184481950739d72259a838c69f0e0d1c2620787090e253bde638875f0b6e3bda837c5ad1dc52d265a48429118d41b62988de0a0d739fc70b4dff8ae237fa834c3d708b1419e0d189529bff068c6ff50658bf212f42e8506396c211cc5b5506180f60ce41d1505f8ba6372a6f0c5d31bc1349e6938600a0ab3304397826b20aa134a82ecc6f0bf9416e258853b09b54166255901ca0af404471a50278ada409a82ac31b01ae1002829c0d71bf141461ed804500821002827c421163537fe2ec8dfea09b08fc642504b964e3d5c49d5049943611cc50e5047927211cc49d46458c8a17fa822c5731a35410e0cf8b929c6f15b471b8eaea00b08ec802504187ae2c72758c5710e493a6618f8eb11d321cca81fc3d31685327e64f8eaea07b036c1f9503b8a5a27aa81cc42b063e0fc281bc72f0d8d40d62f18fe4a0670f546fe480b84ae1d4c4055031833a31c2817c47508ee274a816c0db1cd540ae2168a36a053068c7f050278ade247a812cee31c2d3b4e05a8ed2a04707245de50218be60a7c14a501f889a126a80ec3410a56109430087650e7a13d268fc4a70bc6347a80dc2570bd6190280cc56d0ade238a80bce430b4140564f4852713d9376e27184dd0676376a809c2bd19c93fee2b98ffaa02339fc1364d3d9a7a1692807c6cb1a6940362a385f30892181a805c41b08622baa6fec5d71bf940260d18ef99df231a21f7c6010ebe1cb434f8e3507de09b2803ce691cd940160ad82e0a00714c47585001886a21627ffc5ef0c513ff62228cc49fcf178c7f34ffb8476168a7fcc5430b393fde0d18ff584ae099a765c3151d953c7678e861a9fe7151c2ce43178042005c18b4dff9bfe186a798c23b0b490c5e18b83091e613fc62ee8ca29ef714947594e6b9cd63dea7f7c41b13913fb615e82dc9fd712c429d84dc9fd3067c70b4fe78a4a17fa7bcc5f70c590fde7bc83f69f5715047d54fe58bb2372a7e2cfc516d53f8e1ea83d316793f8630784a90ada3f7e64f84ce9df3095c77c4fdd884a226a7edc1ff0b413e967d286009fb3038c0114fd788f638a27eacfd315fe10f44624fd3886e10ec44d4721892e1c842fe479f86721e7a7e8c2b719a9377e20a8dde9f9f174c2ea89e89f9b0afc7c74f718bca3dc27e5c5e918ed1b2636482e09ba704246e94715885a1c543014fc9803a33d27e3c0d704d134ee69d86009b8f15b46e34fc5882e2d3a7e1c31707291c563af86fb0e293f0641385a09f7f183c25585e30ea63ec27dec5f50a413eee31685f712fd3ee62b98f589f6f106c5a44fb5866214fa7bdc6010ebe1a7c37d8f7a9f673be43014fb18ebe17fa7d7c75f0c053eb629e84b11f57) (q (ReplayFast.packedGroup 6 0xdc0c351e3857204b20f0ce4903c106260c48507038147867248cb4a0bf417c2f385e51419477e2f2905e8563096c15851dd82ae03f25ecc05f00ba2f625f4c3ad076e2fa236ac6d50ca505de059814902ed476e0c4822f037d476601a80e6a3af03f407d808b002601428eac3bb061e0d5a63ac35f18e90ee61dc83ad092915f61dc857ca3a7011c024827c88db12042364f4b846e071276fc0db1dbd3bde77b85a91e953bde77b85fe9bf711ec6fd480b8bb2202a8e8c3a707911ab641c86aca39f12e428c45839f3e160c2b251cd8d4e34826a8c2b71aa1472e222860688bb3ba420a87251c521b1422e51c983fe187a8e3c3a908120d728e2c0b30945470e1d783050689043605e8135021906460f281e1032215926a9c1451aa513ee2598566881713ec205827ca38316042cf51b9a3721b128dfc5810acd46f616682a6a15b0af485651bb8bca3a0a205c40b0c810f6605d83d9082146e635891b2a36f07642ac51b5854e0bca8d9c259056113b612d827884e713b41398640a36316f463d51af866637d2693c477085a349a8d6c61304b219028d5c69f0c2609647e38640a353096c15f8278a34f15b439687431c2e437c0ca81d70411469612685a49bd316046f44fed9fda3b3a5fac0eb17e93c9e79384e0a3470ccc29f51a18466467e72481e8859704fc165515f8202457a8c8c07d0741448e2b69122a1bf15b486f4eaf8ada3aba7e7c5d91f9d114e30884529a4b174c6924f3b8baa3cea681c0471a053c360238f0ca2bf04dc8af4eb1806e1b0a519c5d51d610916125824501391f465198a210fa2128c21f849f232600cc88e4a338fa2464c5198a2b13fa21bc23a897f1cd339b412c8e68a02f01d488e500f8bde18a411c8f808b3317d42cc862a94873ce48598458942b121424f47d1942a1f4480b8483201e290c315500fa01e405e50a87d10c5218b46d582390f79403e24187d10c4e405a50ac5ef148e05cc50585e102b628548c88d3b047616843e8858b148716343de4a1582e6282c2e385bd0bc217d452185ef148e31fc47e8a2b02b628548078768942b18047f38415084a28fc1fe833314291f3e3e785fe8fe3162c3f8519d8b1602728cdc38b08d546662418daa9c7f08b471f519785a20b3c04e519582ea0bd28c9c481093d4646510841b1455463e2b38c730a41463603180690741462e032806908e13bee22a8efaa313171c2e480d4a30f12d419684daa06711d481947f9885210f43fc5185886a10c444a51838a2617428c0c2b902e604c28bfc3db07be33d20a3c14719e938be098812d018a38ba130c26119e945f6106820f048e07a28bdd11d093545e62c282270b4145de0ec81f4a2eb14b45775089a112257a75dc1d9229a3aec2ab5159833645628b9c1ed05b945c619b905aa2df15fc2b3516d9a4207b46c24e9f857a4272625cc4b1d3e30527e4cfc903c1247648b8477123945ae044809304a5458e04d9162844f089c1168566a2d312cc7f5857f1c76159a8b3c22703c145960ec82aea28f00e40294045896613748a3804509b53a2e29d8e8a9a03025c6805163811e094a8a7c31707293dae0158f6aa17b060c0f341858b9a061485e4dc182a233d235fc01d1b8115e62bc8a5f086229b22bcc42d229d0b1e16385790d821afa8b0c0ef000a1b328afc0bb01dd4576126820ea29713642d24db5a29623a214ac2991b6a0a52350c6a104cd3e362ec8f8ca2b708d40e05159a13a386c6905149896637a42b58183229141061c78398a07f410481f8b24a2af044423651558bf242ec2e8515383363362842c2591c9522668428898a2a3066c0e8514f886e29628a6c19b1a41452e4ca81d913dd45262b5858503c1451e259856b1a8613728a2c11f0c3d42ee12f90ba885724d44af842b12853efe2e98fbea25f44bc80550bb84c2008a852c2370381402e852900b21762cb2899c11308e122264449132a287319c01180e307fd450603e839e8193010c07340c7818e03242e8513f84c20a5289ec25904ae27e289dc17f0d1544e6039812c9d831ef404e80731d81357615f8d5ca26f34ac1335135928a24ac213883ca26744cc55948899112106c444843511152c4e589841b086a22ba455c8ab083610d445b4889954e10a44444b13914a10a4589512b87020e7a78bd12b1e2e10cc20e8af2a2672af420e8890a23b44741cf5131886210f4451483ba26224a421e883aa2631094214883689a7179c26948399072106c21a883a907324dc214883891572c6c21488aaa25f44bc218841b125144be49b8425124d44b618f8c9e8243383c090512b963a22b42138ae69e2f228420c88b88d5b250c4a6841d108d0e6e78b826682430cbc356840307ba128c24d812119320e6a894c1d707021562893c969034627b2877c4a721dd449624d84a309061ef2891c4a90aa92fde0758bf6a24317e428c511f8542182286ed0dd03f544761de8d12a1df1754877511b890618ba820c3d5208144665a284291189445e2558556a22b108421d88b29ee3174c7b84a2f88ea28ba889ccbf05f13a8e2ea8ea2a0df0af472a4f4ba0de133a25dc4bb1e95444619783989dcb179c772510f86521002886c43b084220ea87dc5d50ae243ea874c5d521f5415e874845aa06315b40ce90569dcb12a42b690309bbf3c8c26744d3834615c42ea8ee507a2) (ReplayFast.packedGroup 6 0x2dec5de822309e605e40dd8bc304ea0bbc5e2822b1de12eb60598c8b178e1cfc1db8f4700aa2f3c1ac835d175a2f3207bcbcd17aa02cc0a48b7b1a7e2f04649801101ee026c77882ef178503de6af8d67177a03dc5df4d3f97aa0edc39f80b319162f1c17e8f75175a0d1239fc73f08122f3c79f8bc121fa2f3239fcdad176914e60e78bc1178614e41168b7b1c8914e691d8bcf19222f1c17e8f7517aa090c2738e1f17821b7c6ba873f242a14e42fd8d3f178548ee29180b3067e105491d837f00a948ee01c8c92a3e302ac1e650fd84863d1c5e94f7586be0d6c5e78c91178d0a1e1438bc29e2b0ef49024e6185062f0a70dc30505fe2f245e3869b86e2015a31ac1c917762f3427983b70156090c5e98ca91af22f3c5dc923906be1bcc36d834706920c1431a840517961a6c5e84dbb8aa215da699c1cd17a52fa664d8bca8d3704cc09b8135176e2ed423381168c6b002410c80ab0752012c31a4243843202ac1d4804b06c207340e78bc3177a2eec6bc86eb17722f1409c82431c3e002431a42438d362fa40e78bbb178635e45dc81cd177a1bac5e281390156086412181eb0752012c36f86db0e9219646dd805f0aa232cc5df4be9839a073c5e18bbd177635e43758bb905b62f125d6c6db174f1bcc87e469b86c20ea434d86f721f92e561d48bcc8e9704cc07e40f781ee2f4c340c1cb1aea2eea07bd22906b236e45e3837517922fa427982fd0d0236e45e380b500be088c02484f30e960edc17e826f01ee2ee45e18d9b178a01541ac834723e22f32281cdeb236513f628184fc970f0aec03981308deb427470d907a8daf1fc42d043678c1e0d9a33cc43508762c9a1b3c6110c262a0a161c0a9008e04142498367079a1bcc37786f50cce1b3433c86d705863c525c2c54f0b392e0e5c285db049a2e541518b8f170648ec7ba4b83849a176c5ca82a3170a2e3c07b8b871a662e0c1328409080e2e9c5d6814d1cc12e562ed824d05562e145c78b95175648ee648867f07452e566998b83170a2e3c5ca82651a8e2e145c785bd0b862e1c14b8409080e052c5d38bad1cc30f047304d33972a48ea5c2d23d02b62e5412685df23b2176c1558d751a662eac2518b85172548f633f8cfb074503c609b840901e148ee2ef91d8a4730ea463a4e618bba187412788271ace018c730523780fa04b27bac5db1ee934ce2ed82ab17052e165c28264972b004c127804c970b176c2ef8b85172a105c21089c4972b2e142ed8d3317292e162ee85db170a2e5420d819f16d52e162ee85db0bbe105c2108b84a46b0f0c1ab4d338836278a1e4cd33079148ce2f891cf8afe473a918cd051e1a00341a2522f9eaa476c8b750c581b615c4862522d9ab2094a364c1610d92125a915c0b500ad48a605a8054a44f0f4c20d83f2999731a46658c64a44b039c0944df3866e46326c6c43f1be5019e03180671b19488e034806306620e7290fc5c90b9a145a3b6c5ed01d61db2695cd2b1a41024604980911d2e0b5a90acbbb09922f1a8ffc06900ce15aa8fbc6db068d47c637091f09fb716047ed91bea1af151c841d1f70b49098e010801f04c5410e15c8e7a9e4f0cdc793500b8ada435a7c8ceaf1c6e1cd42d68f90841b08346b3820e9e7741747574ba58c322e6e29991fe834f12dc0d38dec97330e342b24b9788ce32525c6c3a907912e160cf8b3296ff179c7288ff496fb27740ce88e09147067c0cd895887cf16dc1334265a42a105430e85db04ca040c08383e7086a10ec4518b8f170a0aac153828505ea35d45c684a31729228e132921507ce10d421d810701ae2df45ca80b300aa19fc2ed817311460aac5d78b7f06ea2ea440c8ba6972b17742ef8b27033e26f25bec0b300aa2df45ca43e7820e040c06b85dd0bb6177c1f3921f20162714599819f174a2e640b78b97172b01346bc803917292e6630e867f02612e5e2ef85db138a1774599819f16fb19fc6bc8b7d17360dd45cc8819172d2e962ed82ab170e05dc5c743e781ae17742ed85df07ce228c15583ed171e27145998d792085228e2ed83e705562ebc5d28b8f02e2322a1f3c67f230109962ed88b910a6177c4518f3b2106485420a83ed07ce10b445891852446099445a52238a8637c279dc5dd11653bde2b88ef684cb129c2f185ff1e761d7c132872d09a133fe67f84cc9c4f05647134c9f8ada327a910c5e70f9d487e2ed842f01b6278a90ec85f03462332841c0d70c3a420a90dce3f0b3937c62d28df10945485690d85db0bbe485458e521b8bba176c90d89d101b622e290dc533243310d44595217919e036c4f652158bba177c2998b16a427189c2d0521184b2076415a50cf8bd6433a907c5810b3948367a58f550b3d482e6959150a413177c63f5207833a3c2a902c31508c60e52901c2bd055d3bde0d18ef6a403150487c51ff833e3bda8fec33707f947ee2c391f98a76167271fc3c51c7d26461e283bd1b7913b60dc84ec91cb23944c881d913d547de1988d7509c5400e801843120b9330e77383d3198547d62eb85d910a145be25c916ea3e715fc6de51f1827202a432f51ef846607a262ac5eb037246a2325cc65057e192a612d1ef184a31540e48c44a3df47bc0e781cb186947be60c81cd182147b68cb862ca3d7110430351e9833606744f451e7a3ce25ec0cd88f8a3cf067c0ce88d2a3cb)))) (q (q (ReplayFast.packedGroup 6 0x2f148d081fc88af165c1e7c21b0422006400e800b013a07a45df821d178a070464986ea861f0704111c50f2305086e5de82151782002c00c82111c3e2ef41118bd504362efc108801d0b2607a2110c13b190d07f610e8bbe8397002c07c403197920d640e584e509ce13cc5e98bbd06fa39345e78bbb00621d620e5cbc905fa0ea41ac8155868e1b6c379875880d32f1c5e482fd0752012c034835903c6002c1de815517aa03dc5dc80b51c3e357c6b3822b177a2efc5e284f3027247dc6d64155877a002c099c22d1c3d03fe1ac849303c60f3a078c3c3001608b46b58e1e81df01845f440e98472002c05a8d6b2339026678683448107361c028c30f060e0e72005c00b06b203c45e4809901160142005cbcd00160e9c5e580f11792020c5e783731935020e0748bbd179a002c1d58bd102b22f140ab8bb5029a2ee40a98e2503c6124c0828db71b0619aa005cbcd026603fc5dc800b178a05540a88159176a38945e8808303962f3c20380ef03fa19aa0e5c0f109422f22041c0f1179203a45de808b020a2f3c1b9845724522eec0e48bc080172f340f181cb010603fc5dc80e9177a0124099822100162ed40ab8c8717a1002e0748bbd00922f340f180830266088432c867d01e22f2413a81bb001612846818509820a2f3a041cbcd03c603c45e480e9177a0264030805d01062f2c5db830f029e05440a98bb5178a2f440038407069e0e161b98bce83fb1bdc3ac41e38152142a0e5c4e501e22f245e680f7177214241ba837106e62f4c5e38bcf0926072c0788bc923aa2f340748bbd009204cc04b8bcb05fe0f1c37986f10dde1b4c37386cd1e8a0e1410d8215177615445df8bc1030607f40f1450981e22f2404c83548397018431d40f181e21b720a4c35b1b2103c65e680f1176a053c5db805d026603a45de804902922ee40548155178a08840ab8bd106b2321a078cbcd075203a45de8049026603c45e780ff177202a40e5840d17a205640a98bc5176e088402e86590db61b741a4c35906fa0de45e98777178d072e5e680ff177202a41d480e9177a0124099808b0a122f140a88bb700ba072c36c86590db60d2439fc35900a91b660e58bcd01fe2ee42848bc502b22f4424883a9015203a45de8215178248a41ac8c890691072e0788bcf01d22ef404581ca8a132f3407f8bb9075202a40788bcf01d22ef40458221000e072e2758ed517a503fe07481ca81e303a407881cb177103c65e680a901fe04140748bbd01e2142436c46df839a2ef236ec08b00a91b6613a8bc48da32f2c340c56103d118ee8ea8bca8a73029c285c0f717711426099815502a205645da8e251e5a2f4226fce611789128604c808b06e6014679e805081d303a45da808b012e013400a8287037d03a60748097037e0054202c08b009903a625084e501ee2ee404580e90a0e142c5ea8bc9080a041402a837d179d10160458c8b178e09bc07b8bb9179a0edc17e80a906b610141a38bc50dba05440ac85091c4a354c5e840e9837a03a45e980251782073c3bd8bba8943022c04b8d71038110160998225076e10142068bd102a62edc712805d1a0510167868d0700be0d760048bbf0696139472742c3875a2f32144c26f037d087e206862717a1009605a82290382009402640ffa4721bdc3354025976a03dc5dc923f17a6009401b8039242a137c5e18283178a2f1c5e98bcd06ca03dc05a822900aa03fc1b98bc907520bf46ba817b8db21b4419240ff979a2ee45e98d6b179e0dfc24981050a2a0d34462878717aa027425083ad02a60b0c5db403180620bf405483a900961bcc37b86db238e0d741a38bb5080a13945e88e4f02ae2efc02f817b043e18ec32f80b9247e03fa07bc289179203dc5e98d79177614e45e64289839603dc5e980b3178635e402a8bbb06e6073c5e08ed305de0a2466282aa83972ef407b8bd30e7e1a045e040f79c422f2436f8bbd01ee072c5ea4e2186ea3db20e5d2430392072c7108bc0a48735e45dd524189ca19765e6822f177e017c1148bc1046e2f54023821101560eb432e40f3855a043a003c143008e09d400286591a2e19f400581ba800b001400380f2a47f04dc09c8bb5051a2f12649c50701132f4c047808b011a022470f8c92a4772f2c8ea8bc8990f0eac64346eb97861bac5dd5161816a0dd42d250fd8aa207a27bac6f30dde199c8b04e218b362f4a70fc0b50139085e09c82170d9936b602f821d0cb10c2e1858e209aeb0d1c70f84e509d62f545de8d71214931d6055835b1ae9144669f8c750a222f026bac6f323a131d66ba8bd11b722f1c05a80a9074e3cfc0268bcf002631d437986db238e352c5da4d7581520e9c24883c70de61b6c8e184051e7e2f3a288c3a70152012c03081890a222f4409d8c868a23144409b8135176a3b1c5db45118312012c03083a70152350437386cd0dde14440549239179d14461be8ca9177636b45e48d75091a33ec02a8bc70116023c2888f489b5b362428590229aeb0e9c3778cfb178e0d6c1e341898422084c10a8219177e2ef40c48bd49a7f0d6c5e3803906b2014a649c1cf17812eb61a7808f00a11cfe6bc81c917751b7e07b8bd5046e141c0e08015192503de2b980f7176a1b7c5d68bc08dbf36e45e383b70e7e3d1c5e7835d0dbe190c0598d7500aa01345dd80151a7e08a42a181c09a7f) (q (ReplayFast.packedGroup 6 0x33e00e80ce81ab03b431a8bc8819f017c0308bbf179608cc34040cb8196076c5ea8019001608b41438e1f03b62f540248bb5027a01740768bc9008e07f41d283bf078a197c5e58bd1179a1b84182840d1a7e0d12065cbc100922ed40678bbd01aa2f0c13a8bc504de032c0058b7b05ae0b8c30f40d581da2f245ca8bc101aa2f1429c81db17aa01245da813d00ba03b45e481fd0172087c68b40d5819614e40ed8bd5019e2ef40248bb5027a01740768bc9008e07f400e800b01fe3504691874d01aa1b9c35e840d08122efc5e88bcf01e607a42a8856117960c141c484510916126416482db1771032e29c81db17aa033c5de8049176a04f40768bc90172007c04d823904662f145df82ad0196035408783af08a22f2c2ca839483b70a1c0ed41dd8c6a2f020edc049176a033c5de80ed17920edc09e81fd00ba011c691874909e615ea067c01d019e076c29c8f431781076e07f81db045e08d45df80d51789076e06783ce81ff03b414640cf803a033c11a8e61037d033e1438049176a13945e280cf17a6141c5ea804701da2f241db813d03fa0174691874901aa2efc6dd8f8281ab01245da805d027a02e40fe80470c7d033e5e280ed17922e5402480ed0212148c06a8237050e13945da813d00ba2f2402381fd1a46197c35e86e1019e2f341b08347060a2f2c1658bbf0ac23e0a06ad189243e145c2e580d481db03fc27280ed04de01245da801d01ee2ee409b81db178a09d45de865d037d076e0ed80ff0032002c1a6837522c22f4c04e822b046a1b7c5e041db803e004c5d6417f811e0d3a07fc01f06ae01245da81fd0172007c1d283c107762f445e58bcd028a01840f180ff1a0a0d4c0bf8bb481ff01245da83c117a2007c203838506a503b60248bb5008e07f400f80ed074a0f041dd8bd117962f340a2806103c6197c37b80ff06a60d648e840ff81da0f045e88049176a0e940a28bcd03c607f41dd8bcb00c2011c691874907862f54272857a81db007c1a780ed0cd61bdc07b837317722f3407f8bce81db01245da80ed037704dc28540ed80922ed405c80ed02ff03dc1b985091771033e00e8288819b345c13781c2819719cc35e868f02fe09d40ed823f058901260248087802602340264049803206ec10d8bbd019e033400f8b7b04e22f4c0248bc906ea13fa024c087178a086c5de804904222f52024c01f0196033406781bb0032002c04e8b7b04362ef41388bd309fa0a4404f8087178a01245db805d03fa188c2e8862717a2050432f806d1df62f2c2ae8f368377021c5e2821b177a01240658bb700ba07f41d2828703762f240ee82118c6a08420ddc21b177a0a1c0dd8bbf074a023c02480cb176e01740fe83c107760f0c5e88bcb17aa050422a865f00da386c3aa42119786366c5e041dd97aa0f141df8bd11796050422a86568377021c5e281bb17860a143a541bb874a086c5de804901962edc02e81fd1a46197c3a4806d01e62f540dd83bb179213cc6dd801d03d106ee0658bb700ba07f41d2821b177a012432f806d01e600740f48bcb17aa0e9402e81fd0092197c0368d230e9215440dd845517a20f045e484f30aed06ee1d2838681e70e9400e83c3078a0efc5e48bd1179611541828210810f086c5de804901962edc02e81fd0172007409f81bb050e021c33880f3074a0f0c1e283bf0cbe2f245e88bcb00da11547668305055a07741c440f38376086c5de80cf019a00645bd80f309fa2f4c138c00b039a387c5e040f3810e19c40dd828701962edc09f821b177a02e400f801d05220b0c1388bcb08ae07a464c8bbf08a203ca138c01f03760b0c14380cb176e01740fe813f04362ef402480cd019e0a44691868f010e1aec33880b9003a2de45bd836f03d22efc310817f055a0b2c0ed85d10d16043c13b8271094a15bc229436f80922dec2a886210ba2157c1b742c383760a1c0658bb700ba07f409f821b177a012400f80cf0522197c03680870ce202e400e8bd109422f2c22a8ecd055a2efc0f4855107120c1416144a1976e3cdc22bc0490aa215841b7d13b177d0b0e91a8bc8852348d4146cb951791021e0dd828701962edc09f821b177a012402e80cf019a07f45bd8087179a0ea41d38bc9179614348ea41bb83760a1e0f18bcc83bb15440f48bbe83772f540ee80cb176e01740fe813f04362ef402482870cbe01b469187490c86007c0dd8bd1051a13cc2748bc917a647541a98bcb06de2f3422a8f49178d0a3610d8bbd03fa0074005857d0aa207a45df8da31d9106ee143801f1b162f248ee821b177a13cc02480cb176e01740fe813f1a46190c13781799d9206ec5df81790c6a2eec71d8bc0850f0edc1d9923a83bb002c0ee85f901f907765ea80cb176e04fc15e821b177a012402e80cf019a07f405c801f003a2dec2e884b903d22efc0bf82ad050e07742a98bcb0586021c338810f08a23264318428780ba07f405c868d1a1e19c46a0810f076e0ecc2288bc9194e2f2a10dc2870519084687e838883fb0a445ea81fd0b1e086c10883cf803a0702148c21b042200740df8225178a398410d428d803a06fa0fec21b042200740df821b03fa2f5411284de83fb086c10880b9003a0f3c1e183c5077e2f345e48bd11796115c0e3826f1a7e07f45da840d1aa632848e141fd803a086c1088457038e2dec0678291051a) (ReplayFast.packedGroup 6 0x18b20e3c7790c59070652f8161149106fe1d88e308377155c73182ae83170c4c1a94089811214c482e41898bea17bc2a741798bbe187c1d1839919d2049c1de84010b8e172c9028dd51c4e46fa0b3c3931b3105562168de080a700dc0294143a1ba133a09ec15919dd04ce2ec8c84821f275446f8f5713ad03fe2c28d8e81ef16bc63840f38afe3fe2077c5e5138e03bc2f285e7144a178431582cd156a0b4c15e8629090a120c40285ad0dea3b044a240f186120e52077c5e50bc6161c59f40ed9e8203b421a843b162903b67a08b4b1e8210bc58e40d381a623244568417117103a60a990cc81ab054c67a40d381a643d445340d3885a3df2068c24d05e1033e2e58df4819b198407040cb86363bf204cc2571dbe1d7c63640898a621352043c3930ad5020e0118c67221d01b684f90a1165901a603d83390741014611c8e40809331ec129403998f60812012c2b905e900561c68dbc801706041854009884210b4553400783160702002c00b1ad600245ea8015000a001c5e0822d0b120272003cbcd000a00542728025179200245ea800717a635ac00583a906c200e411b809d077e01245e586f3060a47da002c01509ca00945e4800917aa001c5e98d6b000a2dec04680b517822f341d4836100a22ef428981cf17762f0c01b8f5f03020a04011822306160bec18a8bc7068e2f2c36d8c7480a3001c5e9808f011a35ac1384015800e2f4c6b58015177a0144046808f04e101460128bc9000e2f4c00a8bbd09d600245ea8d6b01ee2ee40058039178208b40658bcd013a2f2c1d48361078a0c140aa8bd080732ef40038d32806300e4026401580122f5411b90a51c8e00545dd804d000e0222012c03100122f5401283c322c20d52018c00717a600245ea80f11782145436f402580122f540788bc10786001c5e98d6b0016027411b86de801315cc2ce8007804a2f540038bc906ea01447684007804a2f540188bc103122f340f180f71772001c5da8137008e0ea40048bcf06fa32a45dd80690cb21b6c036902280d3017c5df81c9177a141c7274009875204dc082835f0812020c0049230804b00c45e08189179a078c07b8bb9000e2ed409b8047075a01a45e48025179e041491c84091ee900965e48bcd010e0092041c10506be0262034c37501de0dd40418bcd03c60eb40038bb5008e00c45e0818901ee2ee409b8fa2806335ac034803117a901a65e680f71772002c07880cb179214445e54031a45236e45e38bcd01ee2ee41ba8bc9006214445e880691795020e0418bd081970efc0994099826e102404c40b987520d6c3ba408786fa0ea479f8cfb00da2f045e386db06b62e9a036c3a900aa33ec029808d178e00541ad82fd038213941a3404981ee2ee41d483c517a234fc24891f0803312cc2704007839600160768bc9172a142c003806d17aa03a4143800500322ef40768bc900922ed402381fd0172004c09b80fe80db004c0368cab178101b60768bc90032009631a8bbc800f001400c8bbd01da2f240248bb503fa0a1c0128bd509e6001c5e2822b03b900960028019177a01245da81fd017208e41198bc5177e050c13a8d6c800b0a1c0248bb5037600645de80ed1792021c5e28005045608e45e0863517a9001600280e9004a2f52002c049176a00645de806d010e2f140028bd1008e07f432f86c10372189c2bd8bd480db03b45e48049176a10245e7804703fa01b2043c0ed179201245da8409179e00645de804703fa09d4036c08700da2f5407486590db600645de80ed1792004c079406d80322ef40768bc900922ed402381fd09e6009432c867d02f100960768bc900322ef42798573000a2f440658bb7003e017c0308201177e2f2c1de8467072a158c7de4019803200940248bb5046a2f140a19240804b00145e88019045e2efc11b8bd500be07f41148bc10a7201245da8047046a2f140a1865f00da033c36686751a461af404d80b9003a002c0128bb905b603340a1848b091a059c07582c8819f032c5db80ed17921144233874f1795009600c822f177e017c0fe8229178214e40248bb5008e08d45e281430cbe01b411b8bd5013600145e880cb176e03b45e4802508122f3c24c80cf192a2f2c228874e804b00641148bc10a7201245da8235178a050c1178bbf00be07f405c801d019900665e6802500322f52012c0cb176e034c068801d16f60c3a00cc0cb176e034c0768bc90092007c0098019003a2dec0df81c122aa14045e9802504862f02067c3bd172d001600e8005177a033c11a8289000a2ef4067823500922ed40a280ed179210340658bb701a603440fe80b9003a2dec6a9866b0dc20a1c68b805f00c200245df8bcb069613947c181c70ac60a3c2e840cf978a03b45e480b900922ed40678d530cd61b843338005177a0514206804703fa0a1c68b8dad06b9033e0028bbd04de01245da8145003a070c92081be800b01245da800504ea033c5e2400581da2f2406a8bd509e601245da8145081a07f405c8287000a345a067c0cf1782035423c826f17860b9c7ff82a881ab033c5e0822d01aa03a600e805f00c21b445df40d5819e2f041438049176a05140768bc9081a07f405c8d1704ea03a45e240cf80922ed40a280ed1792103402381fd0172004c29c80f7177203545ea80cf01ff341432f81050dc22f3c079c34900a5))) (q (q (ReplayFast.packedGroup 6 0x195e0f185208c8747f42e58dec8c7f14a428542b182120ac231dc5810c5118d634f83be8c6316047ff46238baa327a2bec0db0af9170e7438c6a8b77179c78c45b58a5a14dc4d94589a1f226ca23ec5e30a5a17fa1dfc71f0d8a058467090ad092d0ac68dc82de81e30efc078413b857e096c6348f8f1caa1d7c3b48101027602ec8af86b10d96199c63282b105ba19dc02f82131a3a029c799847d02c9071e0a581c68b0b075c8b7457d9db639ba2bdc2bf056115de12c819f0a150a66155829884d7399c13545638b92170c2e7919e851717342e48519051618aa2afc0a9247114e623b90388a2f0ae483e45158ade45da090c43f0241133604b84cc831716fc0c5414987520522289c5412465018e0318d608a2309346be414f80b62f6208bc14f022d143e2eb8b808a1b175c394450b8ada434a284c5d91b9514063088fae89ff179480e44fd8ade435226fc5711ec913562b88fa8899b0b3c85c44bba212421a250c2b722b90bee17d8f16892b1234870445784be4192229c5d30bb2276a074c46701d10ede02086c2875f096478843898882126a0c5c5c50b9a062a11ac0e501c612ea0eec331073105ae11a81c481bf3adc0ee8cee8113022429183b713de43e481d408982d627841db89ef139e108422985e50bfa1d9c3918dfb13b21d7c39680df08ee0ebc4e182bb07b60224473811d08020c6c19b838881bf0edc4f789cf0bca05ac4f0842108a6037c4d2872108f2264c76180df134a0af415f8fba88a7037c4d2816b08ae2782208d10708b10ede1db89c30822279c90488e702d6278406f89a510ba058490083a513d50f0e15f83a0876f10444f385db078610444f38453136a0c7c0b589e108ee3ddc2ea83b70eae37f439885b50a6a1332229c54d01be26940b589e108aa270c229845782c2217222ac7030b8e3742229c16b13c211dc2ed8f770822279c2ea816b13c2037c4d2845d078731fc1e14411a1ae1efc2a3840f02d643aa207c337080f461c26d85cb096e10043cf8fd887cf0af466943d98bd613b21e7c5490b490ede1db89ce878715c447340df8572037c23c89cf076e3adc75689eb12fe39ec4f384a70baa17ac66a8ceb13de270c7bb899307a6096c7888f7a81bf037c4e743b18b0e3d6a06fc2b905b205ac4f0866913de3ddc1d883c32412037c4e143b182d627841d88f708787239c2b88e7b13cd0f060c191ee8777121c6d541798be23eb476c8f09046e3d7a0b1c69703f5037e1e985e5085a11dc3008d270ebe1d743b386fb0e0a1c8c9138ee708220f6424a802f026e040406f80a90cc2058a044cf4d01120f6c0b589e1139e10842f285fb241205e47bb88e7136a424c19b89e70ae241b2044cf4d07b618641d782bb11ce05e404489b482f30cbc0bc408982d627844e784210bca17ec1ac909306360cdc04489e6876f05ac4f0842310b90ec615c83af82d6278423b8ceb13850e967ab90371a69064e0de81928743096c669439b88820ffa1c4ce9d13cd0e162148bf684e71aa437c416b870a09cc24f87bf02e205ac3f888110c5e16842fb8e2c870f3c3c79c438584e63d821a6c3771df90d261698ece84e709cc1c389ce84e7120c2428389069a27bc1c2859d0a460d243b486cb0eba168411d87bf197e269416e82bd0e0a0d344f785d308f21204677862b1d9e425c4ec89cf13d617844bf83d7081e09cc2084389869a27bc1c2859d0a460d243b486cb0b421efc2428483197e209c4d288e7213a0af46778ecf13d625fc1518f550372311a1c2c389082a0d344f784790902161c4ec89cf070a27ac4e1852d08ea0d243af86fb0e223b9c859906887131efc251814d02e21fc21c3c34d13de10a442e4385870a10fc0bc838700660e7a1c3c48103f90e1625184810bbe0a6c88e434da402273c1a6844113860f4c22289b5082a11e44f585e90682338c383870b0e5a1bec39e83851fe616744f38523094e0c7c7cc861909990e164f58445136a1efc2b9835d13ce151c2d28481090a1fc41b7c0b122390d76253852709e90d364e787bf199227ac2f48481090a17bc7748ffd0a46151c4da89e70682129c1a685730fe213d439c872d1eae239c1abc07722390d3624184850f7e333c2d0822b1c3d0d2e29781b9189102260ce808886933d744e742f7890a120c65f86270fe205d417b43478a920c2c10d8331096e06ac01e83a2836341440d840d1856e0342191ceb906363f9c3af91ab0eb90b6e2678e7f05b50c562b6857112450c4e2438da0852b17dc14a430f8baa175c571430b866237d217dc2fb084a44c217dc2fb085210d456e42fb9126106c44a42f5a4361692171c1b901d609f216dc25904d50b2e2f9854119de161c77582830a310b2609383a2807700ec1d14299852e0a6411a8006858b175c4124205840a18b2161c4790d910a462f3828f8ba634ba146c19f05010a26309825b0ea50a1e01583230daa01ba140c5d90eae186c39886a705010a162b881a30e5a1a7c140c3e7099d021e04385cb1bdd09de2ec8f1c84eb108478d4271997e0092121cd810ad508e625385e90b7508be12c839a845315b489642238a0e3d2a10fc5f50906165c314421b8662138a108c5250bc63442102c2f305e238fc31541fd877a03c20f8c06b03de312a0f1c313069d077611a8d9283b707c40f78c0e839f16047ad41cb8bea) (ReplayFast.packedGroup 6 0x68c135889d0afb3bd4266ce7f1ead09ae23a83d501b609ac81e449d8afa20da208c47507aa48042ed8c7f132e23644d98571094e067411f8f570a52050c399806b0e02127213bca611206261453181a310ea3d5c06d901082ff05fc42e827714b22b8c493850915c243642b881390d0226a213bc2fb02fe217409c850908222bd457b892b135a15c40d18277112d10460bf885d061e1dcc2088b0b126a26dc262c1a30ae211d43bc441187aa04e426684110ae2219446c81cf11de202c2628ef8882311d41ea81390ee21d4481987170ec20c6c7bd88e71fca104423c8eb71d5a284a284cd6b0a11133615c861f0b7a32dc3fd892f13621424402856f161216048df8dd50c52159426682d1077a02747e48cba900b11d41ea8139104a036c44d477394c2299c481857117362612284c2b90c3e16f48cc81731ec2121465f921304e1125e3b98ca282ff05fc52c83eb95c62b9c42e8927135209640d18ef70422148c87c8ae482ff21741f5817f15ee2bf44d6892b15ea15c40d190d9085a14220bfc80510ba0fac187813908ea125c7b9817f0a0215c434045019f0e2bfa24bc8a7092e15c449a892d114624a224bc4750272125c4db86811269125e23a83d5027240cc3b7875106361c3c3b08f7b11ce140424b48e7936642a420848a796162bfc57688a388ea0f5478d847b0ebe1bec3888a42912b04e481a8d2d0cea2c1a42ecc7f0b7a2e0c7708ea9030621740f4c1e923de08c4315485d98fe1dce5c18e528a1f0aec03e9191025e0e0483b43eb900a0c3c09c885d097e143c432877315fa26b449580ef15f6068c1f58c9c8ee70bec432813908ea0f546fe831b07320e043b98479203d143e09c8af7161624bc58484750ade143c57648658ae215b449944bf8b0212fc2ce85a110ca120c1a7854f0312224e25c918e90cb160424f86ed0c5217dc6d3485d98fe01f48a08b831f3e394c689480594ce297423a8985205a21d23dfc1a321b232723bdcaf71362226c23a8e6915d91de609c8c9c8eef0afc8ac437186e23c2a393cf57033a08fc1b8c3710e691c868cc8fc08a23065428846758a4643e231cc0ab0c7119ae2c08f008c2f12e42c78f008b5f213c0d1889a892f43a449643b9896646fa163c44104f3120424d41c5890218a20e0c6750cd504e6309861114ba04e452f849702b6464a09cc613038229243078a650c2229743eb81c514ce1c842fa8a630a5a184c3eb861114ba183c53281c1149207145338a5b08421c842fa8a63039e27cc24b86170b66169c2d785fd0eca1d743b3873d0d521c8c0dc90cf04f208941dc8139058d1c862c0831386261c820e2c613038229243078a65039e27cc52d8581241e4804667872714c60b3c0dc81c5174218145cf4727884621d224bc6110c2629740e08a490c1e299424b8a670bde0c4c3eb85810e43375431ad1970c6309442d044978c26183c532861114ba160424b85c51e01125e309860f14ca0704524861114ba296c2c087d71baa0eec31482d1197e125c29191c0892f18443098a5d0c2e169c23c848114be108439041c18c26261430987770382296452f877914ce17bc30b85b310ea036c217863504d1070630988750382184c52f877914ce17bc30b83bf0846296a0e0c6110c2629742d9869f10ea09a406b8df9082a184c52f877914ce0b643078a650382125c23c8630892f184c3bc8a670bde183c5328617092e1c9c3658dd719c11de6308861314ba16cc2d385fb0ef2296443a877714be10ec74280d7089e37e23bcc6130c1e29943088a5d0c2e16c42d3861507ca1de42bc85090c0206543af86fb07e20c6c00c8a6121d2240c03e8eaa8ef3184c3078a650c22297424087790b8e18ea3bcc6130c1e29943088de514b91dde309877714ce184452e84810c1e299430b8875205a29641ed8de48eef18443098a5d0902185c2d9849b088221d452d900714b11dd615d8902839717d40e58629057a15cc15785b70aad051e0a381308ee7184463c475986520ff2032c07d1dc2091c1278e19025e01948a0838d071645f400e81468eab06f489042c587a60b123a7c0db1d051d36075825720e11d2e166829c8e93095c8034729857e45cc63242098576082238fc195043516ee12b85ba8e0f0fec06446f9984213cc61346eb82de44e2370d197040908ce1198b730a6a2c3a119c52f0a522c2a0f0c5650ad608cc0f045638462158a36fc38118c51b7612d825912f11b6660c860518390c368ee830d1f011b562a590e486d314d41b443f98c320fe2368c52918c119262e28ddc830312dc0c084dc89db0afc276864908f910c670391228857228c5be406580ca3e2a1b8c6990a2905fe218842a82f70c1c1b8817e817300ac1ad82fd02f602e21f1c05b00c22f6a076cc670801034e07680d2804717441f183e100451b0e7a190a50b450f361d683cc8d83128c0a6849a86d31b8c1b441df8982077c2b346bd80ba1dca35dc54d241d1a3e73c85fc8d1b14942f18f3a8d17352c14e4431886210b449646818346327233ec67d0d0221c420d88668d03107421a8a2c8cfb219450c8429144519de3158e3f0c5919d644c8b0508462282339c571047e06740a1466b913222e45798439169514662e485cd0a31199e88089650ade2dd2330c19f1dea14a4835465f8b3613ea32ec991091519662fb84810c59)) (q (ReplayFast.packedGroup 6 0x27840b38ecf162215cc2c4c1d921bd134e90481c1089e134c2c486810d8a1d7c6368f7b0ef62bbc67782bd19c22a6a340c69f0e863a4490487d707b6059c6fc8ceb011204740ec8dc7070211c22c4c98514be296c0d184730bca3e948298a5c89a723644968929120611cc8dd90531255131e0aa84bf05862bfc4d8847315ee29844f58b0b089e2bb46fc80d7237512fe161858904de131c0aa85df18fe12fc49a89b713c22bcc7fb82570ed912fe2c484c702aa177c63f8139097e10a44bf8a1712522bc425484d2897f162413784c702aa177c63f8c69104a1d7c3ae86b10d5212fc34089152012265a340c3c318ca24a40ec8af08b13131c0aa85df18fe162425f8d6b0d01131e54f8b0b1362249c57684c704ae03ac72a82bf14c11a062fb91990eea1214240911d00ea0d263f88349013916264b888ef13e627bc0d18e78898f05542ef8c7f0c321fec585892f15da284463685f70eea12fc3af9199090a120475e8a6116121a4c035807503b207dc3f88d1a85871a040aa92090586131c2c489eb0ae224d421d892c8b131de42b88915126a24b42c489028ef32a7c5858aff14c216260b08fcc898f0b0c0e0815524123f3c09c84c70c361c94353875f18d224d47fb89b6898f04e47198b0a85870554904858903820b0c2b88865122a23bc49a88d9125a240c2c085f7077e3b3c34f82bd1a42131c76242c3953e2c2c5088aff136224bc53085f702c20efc2b7869f161234843bc81f3058516260e081551f9e1fe490481390e4a1d7c56e8ae10bee162455289b7114e2c122c4cc6d0b111fe609c8a9f14222bfc2fb88a28d031fe40aa85df18fe290c57187fd0d012b8e2ef8c7f12fe2b8c2148aa5126a3fdc34e86a90786299a571c1391bfe24a250bc5df18fe12fa340cc7f04de2b74340813920be2bca3fcc1550bbe31fc52187f90ffb12fc43247f98ff2285c506842915c11fe652181550bbe31fc2fb87fd0c5616343fc47fd85a61fe65718415224a1fe43fe4ae395ba1a042c48af28d0304e457186810272477c4db4ae38272477c49a4a4382aa177c63f8927125e290c2b784bf16112b8609c905f142d2b7609c8a6723be296a521c1391616477c5764a198e561cdc86f49ef942e218c6368a0c93d72c2c7e98afe93cf056483f82d693c3299c55282bf142d18be317814b1b6127660cd819d1361273e12c84fc93870ba433b49b59136213c431900b113d02461668091232d26a6242862c828f051c09749a5a37a0be24c9ccf523c526460ca880492ff26dc42784291355249e585889b08522bb2473cff51cfa065406b8804914f175409c8c9d1146068c41b48a38e4a0efa44bc5d50272284c11c8a0c912b1104647474d8bda1d321d0c2bf02c2337c1d0482593e6240c8048984900b38648028ee08faf26bc23989ac8f7f2c042398af88afb15f44db468d857634da32bc19f132d191e2e585cf0cad15f60d189348a0305448454411890a0fac8ca87f087d7094465f87f122350ebe76b864704e90c3e245808f22c61b5a13bc739219d09ae7c28e6c838f133c8e6873482ff14a4805415582aa09ac20881550cd205540bf8e0304d60c3c0e383af07d6140443284770afa04e423b868104ed15f64328139126624a446c920109520f4c12c8fcb126114060bf81551c06059a1f5d20115d626bc1e98772875f380c09c8a9f15fe24bc23b83af161215bc30d8699047e1a3428a43af8bde176c30f8dd513620aec15e82590dea24ba0e3c4811cea1dd40e3415584d60fac0bf826b061e04e442e827902ce14044328155160a24d42be89b682ab04e47bf815508ee2bac58189af0ef60f4c2f284a9075d055643281390ea21dbc3b08f7b0ef61efc25481550b1324a487489aa82ab04e41e985e50c82055412c85230b111efe09c8f7115e11dee78d8aea8a032c2c57f8501125e26c458484770ade22520b3c5810726059c78081910b8a08c46ea452199361482189c2b90b02396430f85bd06251de62c086ed0c520af42fb8f8f14211dd62fb88108d1b066c4d8457d88ee1a020ddc1d90375131616e81d704763aa2135c26b14c24804531852914c209ac187817f2402298c2538cd514b2131452f8477130a15f42b887748afb04e43ab8731033e133a262c5ef07761f5c240900f1a6109ae530817f14ce2964262826b14be15e423b898510ba43ec481426b8bee0eec240826b038a127c316831b0b1a0b546e183a2898b299c52c813913e609e452f857908ee31a43af8a3310ba240a13cc481203d09ae24081c504f23adc2c0841514c61a34532417f82fe19a4135449d833e129c12b901b1f4d09ae0bf826b14b21046571920115ca176c63f89a90afa249a1abcd6b090a209c2d0858106ae1fc20e3c5ef1f02071c24f426b82fe176c187813918fe09ac208849d098a24ac57a89ad0ae21efa3b9c25902722c043b98aea898b11d413b84c504b20f5409c9201126224a43b9cef50d4e08e213bc13911b248042b88277136512762f7813915ee2a7c49789b108ea066c8ac8c9d057a15bc6ea8b08882304e45308a5d1206480423a857114c609de3a8872f1ead09ae2ed8c7f0272480413b877b05361054135892b15d226b457c81a307a617a412c84a71a310a6e2f791991ad6176c30584a309360a6c3de911d05a63752135d2010bb631fc2088259093a) (ReplayFast.packedGroup 6 0xf7c1ff48d98d4e41d2465c42d1fdd231619984e291530cbc1d143af90ba0eba453c5e70bc628f240fcd211fea27ea2daca7f08f629e22d1c42d209d1376044899b1312237478f8974875f0ebc26e85230b460cbc2d28d3d2459168e67683af89ba0ebc2d183cf0162207a2d1c523075e17742d28d3d00910ebe2d183ae830b061450f45a38b46148c2da45a39ad6148c15c8f61082212142418cbf0b4519e6564847715591046313841085d719e417548a3947211dc510486590ca23e42b688fc90cb15bc2b88a3e862b0c548138ad28ff729dc214887c8ff339dc49e856f16611d2e307856f0ea10dfe19791111c1e0dfa2dac59d0b1a16946638253093e464c1b744dd89ba35ac291840f0e95137626e8f210e95137633a88650cea14dc3fc81390b6a429c25f85231df2065426e84a510160f4c0cd89288ff3002c2968a128e9714dc06f43b78a463c920d5c18103550a6e2d883f0852b148c8d2418588ea28c201cc69f20e9002e01c92090e960a6c01c85fb0a461afc0c285f70bba35ac82182ab076e002c14a474b80720a6c19b88a28d87184c307891084c33b1c130829c8d1717942f189cc892b12548238475129d12de91a8d8b0c51030e19584da808301dc1cf403d807a01040984039853600e419884b7018500e614d8039018512de2918299991a169201cc2d30bba00e2061c29b0a46086c06140f582ae0a72061c29b23f616d46b5852305a6146c2fb80c30ef6466404e85a5016e02c48c98ebc818717ec223829b01ea47ec2918865214e13743fc829901861fec1558bee853317ec14d91fb0a4612dc36185cd0b96177414c40f58a4635ac8fd84dd096e1b0c2e685f7074a0b34756829d0d1603d465f85a4853317dc3a582988073148c2d2803907450b4e169858d1d9d228e29184e286ff329c1bf489b89660c2a44bcdaf093d0ede29191870bba35ac26d85cb0b8a0eda432d0a70a6e106c8ba48258e32136a004c009156e106c55547fd80a6451c27147fb8a5a14dc44e47f99ad6148c3ebc4e30656376a3dfcb1708ea2cf23bdc5f705aa26a2187c30f24322c5a3b9c47308ee2c822b4c5731d9d146e291920e85ef10b458c42eb918a10b4454429b8cea12fc17585330ef214b4547851b087e2d3459785e505362792175c67505ee14cc3bc856905d619d42968ad102c2148c2d2823b1a7617943b942f78a661de421d856885d70bac3bd8cf10c4e3d82175c77b1ad6148c6788ead05ee104417585a48ef733b41d742e18c260b823bcc52d11950ebe33a85330a5a0eba3b9c52d16990ebe5a68b6713ca232c1d78b2e8ad314b45b344bf8a6614dc25f4191832215a23b6c2b902611d3e2ef83db0ba11b462ef8c6722a91a062bf859c8cbb0b4c04e4657885210f452d46418b9608d41ff463f88ea11dc53e4521a03202221b7c36f0b49146e6b585231be1146666384a2876f0edc20044ef89de214421489b889df106c21a8852898f1ef425143c5870244420d8c3db03610e9675683c51eb50e263098a32861f10a420d88a88363177c0d842e18c1e2a42163c23b057a0a2a161c2bb246d0a6e21a874e851705cc01241e78a4236f206fc4c701bd055672481e681bf055416185ef01be0b1c1ed877b0bbe0eec14d82e102ce0a2c18784ee851717bc2c3854119de0a2c77582830a350c3e43283a50a320c3c29489b312622c340d190e3047e1a5428a430f8712067411f8371161a0c3c44f43a594be240c43a8a63061f05841d242c78586037c14d82e10ef617bc1638641061e13be52489971542195c55182590c7d0c3e43285d509de0c3a320c5871d6e1504677813d1dd60a0c876848a89df219428c85d50272190430d84ef0d4e3bd4848464188e61efc294868089df175409c88a711b242d4427430f8272297c4818a5d21a221d2163c5ef0b0239646ea8fff05aa0c3a06fc2e10ef60b0c16381670542037c775899714022a8c291900a81bf055417085df058617bc16383bb01be1dec14d81670ef20a847758523136a14641c48161033a08fc1d2837116190b1e3bd82e105360b1c2ea81390fae1db42778a9b153a265c32e8aa089df1dec17082c3053613bc43287d7058e175409c82a11dd6148c34083890ee643444da4519925a2c043938b0281bf17bc2c3854101be146428dc1e30a3513be2f785811baa279c7ff42c78baa04e45248a5f13e6240c52e8571033a08fc239861b190a1a2415e86d119de298a14dc15505860b1c220829a871323642bb893285c31dec54f8a61125e08fc1c48aff1136058417086c50d3e45344d84389953e1dec497823f14c20b0c2f781550272110416391eb071233245768af70a462c1c6c483d70bd206b44d889d90bb209648a686a30d3a1a1c34b864122a2145427784f11612160461741bb857e06ea3ebceb713ce33ba3bdd20902a91de64c289f314c605fc53247738baa2bac4d783d70ee51db64b88a0f141a096477a83d70d4e225a340c9ad0aee2bea32ec3d7093916be3ae85fc8afb095c10842c38586131e67681548587131c16188a089a73adc09e865c8647129c2f185d306450d5e2418356898f0b0c0aa84c7241220da263c84f113615c42d78ef71a3e148c87c889c897f14b458342c3897e0b0c0aa84c72412134c55289350afa26dc5828a671a4209640b084730d461a8457e8741057a))))) (q (q (q (ReplayFast.packedGroup 6 0x19c413865501390f7e49690db08ea2d521b7c5c923de158c315434389561baa180c8db08ee2382152c3d713c109ee46589b9084226f20ccc98708ee26320aec73d09f1040e1b78c96817f057405f810310de10a45154103817e040c0ae88b711562624210889f0242231a081c15d086a10f421480bf0bce10541d785fb16362bc41ef85ff0ebe1a7c20a82a5011239f406b810308060dec5fc40bf82ba17ec05f867d033202fc0ae8867084221ac212812110c506660ae80bf0bf619f40ae80bf085210f421d8a2702422832082c60f051d02fe05f815d075e06642fd86ad09de00e62f385ff00721d7a05fc15d020a02fc1d780cf082a0c045bf81950c8502fe1a18105033205741d7827b024202fc7ee88b2817f179c1d785ff0ebe1ac405f89b4868704140cc88351dca223a082c15d06860ebc082865702ba1374067c4150666033c1fe434389ba057421d843d08520ebc55b85e71536363406b85ff0ebe1a7c73e899a817f179c2ff875f0d3e39f45bf875d0d52095c8e980be8603213c21288528333057490484ef075e1b941a140bf805a17fc3af87430c1e174c2548dcd1c6e06643a980bf0602198c6a746e58bce239c2ff427ba11e179c2ff875f0d3e1cb420a8e7d01ae100c44c89a906662372082c5e70bfe1d74354825b057e09ec082922089bb057421e83af09ba048406f44dd887610a42f385ff0ebe1a7c3968415211e2d1473e80d713510d0e2fd815d241222220aec3af02ba137450586e511fa0d0c04446e582ba02240ae84dd13fa0ebc301875f0d3e3bd47908a3e89bb1b9426e83af0bce17f43ae86a90ebe1a7c0ae8089075e231483a89b08dcb057404484dd075e27aa26ec3af0bce17f43af869f02ba1374491907501110cae195904089bb057426e8f2115a513760ae83af0bce17f43af869f0112057e0cf8ff482bb13740ae83af02be20c4301875f0d3e21248a6886082bf13740ae83af0576057c73d886c82bf2354424415d91ca13741d7890311da180c3af869f02ba15bc46988eb02be103c19b82590a763f1c7df88fa8687180c160c7650d0e0b020aec8ed0c1e0ebc69686030ed21b2c0ae815f11a625cc69a847708ea056c4bc919312ed057e30187650d0e057c160c23f033607520afc8f1140223aa0aec3af120623b430187690d961d9439e86e30ebe1a4c37287a50f4e234c4b6823f1a6a427428a815f02ba0584160819523f61d544ba909512fa25c41a183411af60daa372c6030eca1a1c3af869f0dca348448388ea8dcb180c3ae875f032a066c3aa8feb11f623ac47785e309562794479831b06821b92476c96f11da0ebc301875f0d3e45344f849039206180c3af87650e5a1a1c8f38f0b11f2241e11f81d4920725bc46a8a0891cb3c8426e83af241223944bd8a1f140227ea472c6030ebe1d0c396856d0952377c4f78eae91ab12a42b6819f1bbd23162f38ff50c8a072485146eb868213e22bac44f0c85086e2a4821a89bb15d42f383af0bfa1d7c34f86b11e421bac0ca8ff511aa23944da8903075e179c2fe875f0d6217ec154844d118a1372481c549218123962ba91fb123123562fd82a911ca014a375c5750bf60ebc1548f210bce17f43ae86a90eca1cf47f586eb1422241c22689031846235411f8c411eaa314a483c5751e423fac48c49039206210c48783c31295240e25581b918aa13e44818341120d24661d785e70bfa1d74354875f0d621a7c48c884d130613744d1825b05c5246612b9075123220d4171892082ef113c0bb48e5a17a0ebc2a491a3189a3d4475288e481c703940718718942315d44f9cf271bda03940718df30e3123560e4922918a51bae2a48c5d19f6138a2bac8d50aea0ebc2f385fd0eba1aa44f986eb139527ce46a8575075e179c2fe875d0d521d7c34f825713d641ec4a488412186334c13e82bd037233bc4b049eb8bce17f4473c75f0d3e1da436588e691ab15d41d785e70bfa1d74354875f0d6228444f589f311a927ae2b689ea82ef17ec15483851c3a34a40bb8db29423179c2fe875f0e5a067c78548d5936a0f0c81888d48aeb0ebc2f385fd0ebe1cb434f85751422247c83a89a094233c2c507c19f033a235a2bac5e7141e223c9048574941f0ebc4f9c5fd0ebe1d0c4f945758aea2ae2500c0db1de527ce2b68c6f09523cec4f7c195063626ca4f5c7430d620ebc63784a91e76065418d89b309b923168eb83848aeb2ab404c89a0868712ac2ba834309e91bae42c83c3131d12fe2ec91ac80cb0aec032435789020d5a1e6c2b70dd508ce25f8232815702ac1e644ed8bc613b207bc5a701ed1d562a488c48c9312f43aa44b58a961922061c4b501850f8e02e83e293cf0f7488749e58bb246aa38ac4770e292006307880084730ae487841438ae2050a0bcc53d02f1085e2ea823881ef185407b41f1847607c2053c0a7042d27862ec901a93b3184c64e49cd8ae2439a207cdf3081d27061978efc936b20bc78f884a93671a34894919093630afc48849a9a2163aba2d5d0030b563a62445c43d1115265e4cb841b086a21e24cbc877085229a24c4c43d084a22da4c2c0d318b9222e212888a92ff287c23b8a369267256423b893c926329ac2398a6c925f412423b8a2e925b436c593491582e6460406291e28a1f0c6c28748dda22a44621ffc9df08ee27021efc0fb1a52) (q (ReplayFast.packedGroup 6 0x9647714a6183460964254810922fe484482a86b29493211c0ec8884948714a425384f8947f0ebc2ff4505811a022c16b44058a0a38f207ec35b171903ee07d80fd002610120fac23f03e90cf6009833c947b471402a4a3982d63d2c6674a2f923e336c4ac4a2b8bee0b341498eac944f39441364a21a43a211a1dacc3b076a310a50cc3810861285e2ec9084880f0ccc2034a13a2b64294667446b8e2211621a9d0cb0c5101161c98044862336248ea8353062211aa508d1d519f20e62505c5490bba086c18580c30d7e172c2e28eb08ad712cc00c83930ad528067dc855688c7118c24549fd8a76115a0c3c3db030d27c62f285e3168d061e2ef9051030d27be2598f008317062c67c84da8baf175c2ec89be93d7481c0ec872b11de34542b98f591b09278659c847716e1115e2fc916f18e6473a072c3db08ae03924e7c19f1fc1270e5578477159526ee0cf8088936b06740cf83009363067c0ce88de935306740cf882e852f007412f82968dab1224756435d83460a4219cc31f06b90a46293829081cb1b548a1833901ca100a4cdc9e308ee27124c9cab308ee2b3a37fc47507a6106474c420b9b86082a1aec3410bd23b9c66186ff08f21cf41ae8628930f278c7b789c4930b0e340c84971957e25c21aec57306b9051e5588477159901e603c814692fb3f8404442e985d2130c4ba807d05763b8403d8d4892eb2e0c63f42e98bf6024405f8975098635ac7298581241e22dc680916305d2153c71683771baa33a42e28d670acd25d604880bf1ca634048b181671c5a3a3a03dc07b1f2525c6554847315551b862ef83db07261e7c6f78de502263604780862103c1168e81789bb1379088e2d1822281230244179c51b075d01de676807705e5165e1ed851880ef05a40b782b9196e3e8403b86e085e73a5c1794519890e466a179c2b905e632dc28c409199da0242284c9cf211d024642e809085f30ae465b8c8100fa38648f180c512e2370478086271bc9045675481151dc1024615c809102d205bc74a8fa113861b5a048c2b90bf6024415382f884a3121c2cb8eb48123130c0d682030a120ae42fd82e70c3e2ebc5c78b930856094415c8fa10c3e0b9c0488dab077a2ea41cc8493088e2eaa28cc2d10a3201d403b80908a330ae428c813092e33e8431681531b8925be03a839e8a33478c06280c91d5633d2121c2a72225080e15c85fb236904560c181e8810f0c8c4b3407781fe2e62020c57f22de16845c191c8807f35ac1c98041195e0e7c01f8077040e080c2d080870486045407f43eb8b022e12174d1630946146472185c50c5509262b9865480830e4c30f85c10b7e11ac2388f0102a6010407f416d8492394c0b682e907d5092624f85811ca628542418631049123c615e82a701a11c862fb877b0b0239643904759897245522c2d16f23b623c225ec58501110dbe04b82310acd09ae06d826a831f063c1b74193897a064a36ac3dd0eb112d625a86d492db175467f4221815208824a5c58b047112762ec849c835306a4696492d833e2dfa2c7c58f216d22de4788c7322dd10ee5a48421087622da2d4c573222d03de07b85a9051d236646c873485e30ae415382f08afb067c2be426384c63b2a2d3c23b1e690a6e2e9829b0ebe17f42d38de685371bec14d465b87a612fa323c5811d9d038e2e580e30801051e00980e5028d064e12f819282ab17e465981e50cb6055404d8646852744fc6a58292924f05cc48a8992924715247bf4205859a17dc102491986ee128a487c25b0569240e1bb849a91fb41d4673847c8efb12ac3be41758b42128c360817501fd23ee47d8437213523ee4e48425135d14661138518888f0ddc223429b85361c9247bc5231bc60eba32fd1670cbd23ce4ae856d12b1008e38c8022907f20fc844465d85aa1972478c5810bea43dc0f3c4b903cd07d60fa9103213923be50c8f0a8c4b1894313872091db32ec04e48eb951a29d420b8a7a8b330b3c2cc48db8bce096c72f47fb91b61fea13bc5290952469c13b48e79f8a2cca472c1b917e9236e21d842110f1088e7db8b2a83872d4c5b88417167106060e18223030120fe886883f0852251a46ac417144506360e191db031a46fa469c5231b3a0eba19dc33b09c10a461a082908b2b2c7459b834115cd15ae2b585650b2a38e214bc5f7052e352c31648cb8c26183c54b48c78cb606cc315414b829618b2462c885057e21c2449c48922ad22263bd87f090df112c4c2456781fe159a435c5fb0cae249a433c5e50bc62d322d4c5a90ea5010e2bd804318c9218e0eb808690c3096c15f8e54906b11dc543483194a211dc52547738ee62d5c23a8b288087075c08480868077010c01d47a59c7a16721aaccf306a90a4625384f51c26133a0d4c29103511d4e2ea8fde8dd318443098a8489d718443098a7e867b007c19e44e98afe224a111d1db044613ea0e0c1c111321ba2273c4e709d213ac62d44e79876139c62346eb80860cf2218c4311e151ba63748439083e22e2374c8c9084e2d2a372cd891c7a3ffa356c19d06e108a62ea82288cfb1a140ea466386ae127a32bc43d084a22ca32ac72d0e863abc859912285ff371c86f82ff07661ba22e4c5e30bca2aea2b1c5e520b1143e478847711ed137669089f6835340ac50f41a79e4e0cdc0d381a901d910d606b850e80cf) (ReplayFast.packedGroup 6 0x27840d981d905f10c0608882b918fa462c7d0823885f306b45c84239877618ac449823885df07646b442b196da11dc59a424594e211dc544420d94e611dc545420593ea11dc4fc411580163bda088c2b90222335403641118562410c1ef40438656010c03683011e420ac41ef4043822a0c0402182451eb608141e0807d0572092c17792371c5e04448a0838b0419091602180ff060104561808043048a045407fc2f9194634e40b781690b7e03fc780424580860c04790832b00da02441ef41158602010c6518d390b8216f428c8893048a045224ac83514dd101e4ee8477137d0c0619584c500860c045d290431265081615c8e9504090cae3348042825f04bc0eb8dd2856318645cd85a280872174021428b966611dc5b5404594ea11dc5464043808a1254262850f1266010c47b83af07264522021c0450a1e24cc2628301092a0a2c12c8043066214fc674856b231a0ac420380bf1f7e0f4444985190691010e02284c5123a1254145912f0c061d7c35880430bee011424a84c50a1e24cc180828b04b244bc7d981951fd60ac42ee816707760b4c2038fbf07a2462c449809d06563e2467490bb0ba2135c155886e8a1f13145d283008087143c02180be898b250c23b895e8943280c23b8a0687833b841e08ea8808b176c022861e853b18fc49840458c320aec180829d008a15042a382b10cc224ca022c2bb008a24cc14e83010c32198490082b192b611dc49f404585620aec48e8045032a086c2248e00808b0aec24a8045080e15cc14e83010c323484351874109423e6c2e584a5231615543eb83812265128614e82bb06021afc6b58f890b4a209411d83311aba4034287440792ba11dc4a042b185760ac47f9893285630aec14e849502ce48042ce830104b2186429189b50cc2142c4b3429d85760a2e48284771215098611f868903a908264cc8477133d07ee20d9184831f10647774183817e2b6c52382bf152d058e03e84a0807700ec54a4133857e039a096c5d90c26186c35c89d9032a04cc6c2823b03ae0822073c0e701ae1abc34e869f1a2a1b142628d8481cf01f415d8e19025e056c158403b90ba27b40738b73224e348435186970e6225a42b8803b15b219244e68b7703ae46fc252851b099d039e4b489ed04b200ec56c864920f62ddc34e8581077234540eb8d8518ca0af47678a4480772a54821803a80c71524203403b8076125c4f68b7316ee039c1c0819f0076018c522825b1dc60c6c8c840e796e62ddc01d80e70e8a448c2b98dd881cf33044f6806302be291201dc9ed025a0ae44b4882920862dcc0c186a30d3a1a5c68a80e70076460465b806b00ea137c0b181d70a02159a073c12d12d22ddc0738a948307410c5b980631fee2912096c12d10520ae47d080771baa0b9c729412d825a25a45bb89ed0bb2018c522856f0c1e1d4466090431fee2dca096cb6f08ee060a031c9ed059a0e942fb818f16de19643bd828b025a249c0318260831f063c54a86af0d4a1c046768b37119e3b5c5a841e988f611cc3b88e290e2e056c82b418fa42e060e6768b3682573e0c169818f074a3ab40f488c7053a055c0c18d511b861282073c25903b248441578109057a04aa01dc2b919d600ec073867f1229058e4f6828b047605cc15c81311c3201ac4b48ceb1cf62cdc5b98571224e07ec34a8cc1242e09b2096c9ed02570a2c0b982b90256035c096806b047609344b4819b1cf609b45b986a30ae2058a1fcc5d91cb50fd606d83f907e910d61ea84751e361d7c37d8711244e10d4773441d86b228448eb8bfd0c0a2fea20bc41d082e215a2ebc5d50bad23f64d1885b02c2277a3b1c27102de0272320c19f0c811b4632091e9033e23a2320d1e912c914f667b8237896214f42f890791ebe026c11b834f1f5913ee83a823f241509a623b80db085e0efc34f86fb04d1115e4d584fb1536190457686d1141a115c57781cf15e212ac7ad857314b61d647f889288eb315bc75d46d18eb22bcc368892908ae23f457747598c822bb42a387fc89f713ec49486d18c823c84576426984d216e481e44fb89f62bc452d8649847e0e420ddc56f037513ee2c0864115da13ec0eb845715de3fcc5798a5b04b211f4276875f141a1ac49018ece8c83130c06f44578b0e115a2e7c4b923e6326c7d54457a3f2037a1c8c19b06f714546bf914c824710fc2ef84a30246384211ac0bb1e55079e15085f30555077e30285a4818b04c409680c523b106f650789a10336247a0c9c37b228d039649e819b137d01e6532807902aa17e40724155812202fa072c0790bbe05541ed8ced1cca1e7c05f80e522aa0ca482040e582aa39942ef807919da02fc07283db094a064a0aac1550b9612946b58641032708d4200831b00f210547918eaf137613420aacd6b02aa1e7c17485df22aa0ca44f387630745055603c85df0986173c8308d6b05d2319c0de8193222205520c9d0cb1ac505568308d6b18ce177c8a08155035a064a03cc2e9097247fc2bf91f322de3c041c8845700f231cc0ef854303cd077e2ef879f0eb101e625c81df00f1115e8f98391097215fc78091ff08ae192403cc2bb00f21b420f3c5c703cd299600582e880f701ec6a1469183b2145434890de936715b42ea86231fc21d5c18d81950e8226ca2b5c393232215aa124c5a50b42148c1244a638346))) (q (q (ReplayFast.packedGroup 6 0x1145f6802700d6004c61d8373193630f41d3806f0ca61bdc1e5803719223d9c6068491188500de1b98c9b0739004e61f804517da009c1d4803718720d6c009403780020de402b403584f6261a008cc3f0022010c6068125173a187a008c01118720004018402b8752004e05283c900dd0046000873f17c601340088013006e00d46088bed009e31142648047184a00ac038808b18761b4c1b9832707da3102045c6511ed501c60158043181a0cfc17e80b9064a139c3678e3f0cda310c0a4840d1a8e2fca027c00100aa0df41ba8c41103230ea021c00100862fcc0808d0917d90136000804c808700040228bed020e31046cf8cfb1872352c621804706b20dcc61f83b501521244021804b8cfe2f8a023c00100a901160008d08808743fc7b540298cf60592000c0ad17c630fc0008c39005231040598c0d0926011404f8f6b1b06194a000c00102f630ea000cc3f075202cc60680ad17c600a462080450116157c37986f10db6193c0508bed008600041a2840901c9010e05680c917c500a661f809f008630ec0568be3005230e401580fd0de2193c0644029816a30d40568be3187e010c61d83a9008a027c0238c11079200a2023c379016a01148a580de8087013c0218f6700d60e8a021cc3f1886010c24880468087310c07c8c3b015a2f8c023805b009630fc0228221008630fc1d58045016a30d41098c33014e1bcc37886db0dce193c0388c3d060a470c0df8383081a3004228811717e501c604f808d0ac200a46088dcf03d601c2021cc470226016c0258c3f0756011404f821901561bbc36686bd028a010a07ccc43187e0eac05386f10c9e03e2089c0b5186903e661f80ad17c63dac0bd8c38814f011461f809f078d013e0568be2808f02cc6064045987e023c1ac804518820d8c1af8c391aaa30ea022cc3f011e01140238c4506ca013a023c04506b210140238c46809f36fc61c4047987e0eb40228359013e023c0458c9b187a0d3c030801f002e013c05a80ad01f2303461a8be317e6044c10c8047026e342a022cc3f013e30ec05a80ad0166012c1d48361186a2f8c6068c4500b6044c32780a7188e08640228d40814f02d461a804b187e0ea40598c0d015a2f8c02d81130c9a029c61b81350c4e310a09ac0b5186a02b45f18c3f0166303408986530dee0ea404f8d6e822700a46548c1081cb1dac5f940c9813e01ba022c135026e010e6008ec717e5000e00180450192010c07281d9047e192a064c0c902250396064820501110326022800300861ddc0728003008a096c06482050086051c33c81d903463fdc27e86a30a461a5c3a085151ff6437a072c0e5008a000c13780c9040a02fc02185470366264a072c045040a010c072814721f20e440e3823b0956167c2b9875881cb01140218777000501160218205000609bc06480bf10620a740228199041212542a380c30bde0eec86b834f02f209140dc80e509f508260018043040a066412b820d09fa148c021800303323fdc351873121f23d5c1224205808607ac0b380030192010c4b8829d057e45642d140038412000c02181eb125e08140b388a30c920c02104c003019212820e3c0c91385051e064814681cb09142978a5f08ee2962036c1a3038d002681b8f568007000c67885730086146c29190f900160024072806d0a5209141ff82b109521d62036c209080d002606480431326266c0d9804480070024001806d01ca266a036c00300da039686b900c80db0324021899300da0114072803b0c2e06ce32489e081cb010c0cd80451a421a7468a86a30e8201b4022804303d618640b389e1095607640e54003800606cc06480430c3203941048e170e6a1a9c690826110610826064804303d619e41ef849502ce08220d9c003080e066408985a3008607ac39381b2800708e41ff8407008607ac2d189b50c2e0224785872b0e6a1cdc00142398086186411c81a3047a1dcc01d85db048a0964690822f0d460c6c34b824109fa0ac2120c61f1d5601ac08f886309bd08f602182850d8a08f4064804310623a8484e423d8c32010c0d18d210d461cc426784a50d2e096427e80c9047a185c8b7897103ae273211ec2cb13c108e606480430cf20f7c1958617092a082632482f8839728046c241b382ce0222001c6b90d96010c2d1819903b21144089861903660af416e82df055e0acc11e81350b6e09742ab85590766090400141b3808606640ec86190395002602181eb0c3200242d18199022608fc0d9875f0ed21d0c36582dd057a059c04481d9039733bc76785a907fd06ce13d86028227032410440098192010c0cd81131062348435387690012180a089c19b047e0b042ff85ad20f61a8c088c68703a9039602181eb136a10ac23b80e4819308e408880430366186482183130b3209441d780c91d2e024424a897f05f2179c12d81d91f6209442cc86b10e86072c15a8489021223b2064c2b90daa3ab474a809d02de32ec03a811308ce1db4064839c86572d9c23b8b2e8473410c08881b305723e8463e918b06560e2c1668238871704448c581b30086024424a897f114e096c2ff831304721d7c17c82bd0d624592195c313075d06ce0d9866913350c064bc847712e50a2e7538f568367410c0d9866905150be65b48477166106ce02181a302220ae466a861f008607ac02283010626) (ReplayFast.packedGroup 6 0x21048a6887e820f15248608754820b0ba41978105082a180c3af80791dfa02841428845108620cc2b68322820b33b41978ce91dfa0b4c1298e52820712cc8d740fd8666234a07cc57f0b9d03962a3840e81c7079c30640cd9d560f6c6fb811b1bdd02de2c4808880ab230c592843315f9012602a8049093e128c3319193016e151c2a480cd196103860588e2a819b0c5c64c40b780aa464c50a849f1ad60124081405580aa02dc26c83a3024a39ea064c4ab0eb102de69e85a51e4205cc663405580aa151c70085a5016e12642ee88971fe6380c6ca4055819a032405b859d0a920152066c0c9019a08b42ee8ef0819b03241768e7a819305cc2d083cf009216342c580c9017e1dec6e183a31d7a0cdc13c40c98b16163402487bd1e421fb43e187a3105a19243fb40499ca6177430f84b31fb601242ee8daf096645e466340499ca612cc8bc85dd0c3e032410380b10091032625183a3066e12cc18585811fe6113205ed1691d1502e67258e890b1102ae04483af1c6d02961ac90928143028472980890b4215cc2c3885b01563e5c427852f0b4a151c42c8853095617a41a080a509e902ae05085a10b0e216c2b9885f0bc6169405580a11ca60224255885f001617fc3af885309fe213c2a4865510b102ae05080ab10be0ba442c91fb10b6212415381b900023d2c2d040ab81421694424920110b617ac05085230a8e21640dc84a70b4215cc2c084f70112029632a8738814302842cd80a5109202ac9008ccf10b628e40dc800105ce0a82055c0a51092217c174885923f63d54153885b015306e400040a58142166c291823b017202947ad8ecf10be213415e908f1e69028605480a50142217a054c84921f2216c90681b9000202a415340a1a1f2216c2f1800b241e022425585ff0ebe1da43a186cb014209347ad882f0ae615bc0558556814321349078089017208ec16e82bd1d9e15cc32a88591e42103c417856f014102962ed80a51dda02f463f8d00817b02e40528eed109a483c04487810b3a162c2b98ee91dd6480442d85db05a61fc47228827016220bc2b780bd0d8a427415e8f7919d20e7c0508ebd07f63c1205ec56f09561d0c8958554814b02e442b823b0bee166c2a38f5b199e029442c884d057a212c16e86130d8a28cc4ba882e817308ec16985f70f021dec8cc809d197e209c05880b7109a0e7c1d184a3093e464c689831b082a11e442988550b02483c6ea851b07ae246415e88b71e6a213c42d885f19c60d047f9870b06d22162054c5a50bb609bc2f78eeb1b4a447a050c84d0142212a052c48d000648242398855091a000c1ed87810dc202a4044885f0e0633b442680a5109e212c41789a9047e14d41b840a988e6215424680030f021b8405c88590152179442940b988e621543c0848d00060cdc07181871bd902a61d785ff0ebe1d0c04484a90ada20bc05485590157076442540a981120ebc8598e36814b3fcc42c40a18152213c42b800323ea184c42887250ebe02842a680a508b902a6001885110ae184c8fa87250ebe02843a886fd06b22144001844910a63e6442c80a78a8e3ba2052c0a7014a2152053c00310a2215c30991f50e4a1d7c05087510dfa02a416c815b199223f4055885310ae184c392875f0142186c34c87510dfa1dbc38284171c2a3b9c0c780d70636029c42740ab90ae1e0416c8479091e214c77385ef1f023ffc18d860b05aa33a43f840a5a3ea214400188530c22215c20b80a481433dbc05040a982c247d4428841502b6000c30987710e02112442980a5058a3b9c42a80d70636184c20a87250ebe028430d8699014f386441783a3195e01ac04481d903ee08ec7cb40a58ee21c5c819831b220e318a050c85f014231a40058848814334b442f400f805e0c0c31b800f0c6612bc3328341046a104a04fc2bb00fa04bc346408b8446070a038d20d182501be061823680af15042d2404f853e17cc74d404d875e0412021c04310ba24ea023c24d056e0b341d28ead0bee0b4c0e78d51029a04ac10540378be23fac01b853c808707ac3ff80430b0229b402391fb1fe62ca459685e30a5a26f40cd868f14163dfa023c0471556010c0e78a1d03d62c9c0488b2d24022ca44de88d92095010e5958043165a0ebc4de819b14da09641c8850b04762c9c8fd8b290bc612ac34787590ae6248c2cf4043965626f40cd80430a46151c593900b143a27ac5364043808643aa023c057008e287453682bf0006184c0278b270baa01348264057809a011c50e8a6d057e184c0018b2d0ba64132027c547008e2874536825b241e47ec7f98b2b165215cc25581ba809b15bc5958571164e011c11f8a1d14da192c0eb83b8808f29b40238b2b03d601344de825920f61a8c398920f2402151c8258b28809b011c5958b2d137a002c0f58ef7164e27f459485e30bfe012e3af869f2299011e53686491379010e02190f7165101161e18e571e3d010e35d804321ae2c9a021c9bd165615b43308a6c806f33142a58feb20b612c419a836d03561472015d2011471009e140897c80272b3c5b8895f151a19244f1401181c219bc08640018002012a006c0bd1e5235da000cc3f014a01145f680270022004c620800118720d8c1f68f6b050e194400680cc800300ac000869a8057004c6208c3f008a2fb40138c3b06be00aa009cc3f014a)) (q (ReplayFast.packedGroup 6 0x17b401b89dd09521d1c35987450225019603d808913ba019401c40c38bd214bc7ce407b809a278c2a38ff30b1617bc04484e511c2030c86b8351135e14bc01c88c703b204d4627406591c2076426184ab009a278c21585291eae1c9c477872b133e15cc354871d00ca3d6c4bc404d8292277c2f188e1009a15c42b789dd011216041dc89ef096601ec4e98ded09c223dc0a2804306360e1a026c14913be04fc026800301ee12cc6f6814d80f60ee207bc14913be178c4708089075e12ac2ff80390ebe1da40ec87430d96155c2b99043133e02fc74f8ece809b05244ef85e301ee05340268088829b12cc1dc807b11ee051400c8ded06360a6c02140f78292277c4ee8525085603da09fc13f13b905268fd89dd029216140aa4149801647ec4ee88e1085615c41d88cef133e0af411f81f500720dc425e4145882a17ec10d86431ee5011e01c800b09863d6c2b9804711c2073c04481d9085623ba09fc42b1a3d04d61a089c8825f02a401d40a39aae0002017c1a3095215bc12c81d91a42336477186a30d3a00bc34b87411a2a137c28a85570ab236140518225076604fc686411b970e0f3406b81090a05044e2c48e8922c904460199147074501968678edd07b100e601c8111151a01948fd8a8680cb01944fc898d0a6624b2088c0390222019409a8149150d00e65448065131a00e4089887c822301944c681110a9a150c01c8a8880cb01945288047022204bc2a4811b150d04be08887e3025e2a1c5058065234a2942097c06514a24694088811b80ca29440278a8d0016263477b890a80cb26340a68065151a29dc097887d0236067c5434065931a002c0b28a871dee061c485875f0e5a1a7c032819504ce16dc0a24165a3f6002c0a68003131a044454485e302f6242c77b8a870a920594147860f241e2a2a0bdc00b1512178c2ff875f0d3e1cb44c68065032a099c2db81451e422a1a032c98d029a000c02186fb0d3e019477e80d706360fda0a6c98d022205e4546817b03022a1c0a6818782223f9c87b8a88830304440bc8a8d001626348d18755151206542f18a2682f704443f1817b00c62a1a0bdc11102f22a344c6800b1dee242c06b817b082a180c3af87690e5a1b2c03c8a89094e26440a2417b9c2204420bcc5f31ba10596088856f11362a2a0a2c0cb09a104460bc8a8d022215e452f817b151214ac2f185fd0eba1c143b286e30d0e1d7c37d81650006010c3ef87e114ee489c1a0818f195a3d3c18e8321017605140e9836b03aa08540db83ab0c7105ee8fd80f882cb26340b28f2101f105960cd890a822303e40bc8111032a15d2088d20902f22a3452f816502f62a2407c890b022208fc8218a50822314dc2f185fd02221d920bdd17101f105e609780f882cb03e40b2812f1519059652f842514ed05363af819f0a3d03e652f8a87131a03e454685311dee217448540f98cd226345438a5f14a2053429a819f028e242c2a080f90d0a07540e9823b036a167c28983c081f32a1c4c68a5f0a6a067c0a6872d1e1603e4545414d94be2a1c4c68a511512149c0a38e031215051e0cf823f050a19f201cc039151a14b44fc81b909ca0a8c05f8b7f0002067c0c08a8680732a3429689f9028e00e44854147951a27e40dc85e70a5a397447890a2822727e40dc85eb09ca44f453b80eb04fa1aac76f804310fa2a240a68a87022614a422a8a77151227e452f8341028d044e2a68112829b2a244fc8547096a297c0c58a77068248341a54149931a0ba4546913d029a297c29a8148829b115453b80430006401c43e414993f2402c54582e9151a052454486bb022505262a0857f0a2648bc2cf41359992416c0bc836d060e04d20a3c42701d610745088c58826b08dc784412f931a151c43e8a770ffa12d438f811b8086000c13541178d3e057a089ca5f0a5e27e40dc898d227a067c89b81d281db464c07681c50b8e16f4797846c81db39d42408dc88173110c083843f0bbe1ba40978135028e02e45a5881d07ae018c5b5832f1152444430f811b20c2049c51d80ed080217dc08b825f1e2a0d4a05cc443087e041c0978135028e1ba4904847302c21dbc3a8870f0e6e33040a4880d14f625340898abd00c609642fb81cf169e02e45a94149825e0f14631414793c6058467689a6826b04bc221843f0dd2105409a89e31fae274209ac12f088610fc3749209026a2d2c40e8a8d12be0f5c0318b6b034633b412c8acf1a421a8435382bd042e04de677803a826b110c083841508e61c943a88e29198211e423d894d022617dc75683bf157904be9048443087e041c5ad88171686276c4ab8ced150a018c563825916c205841d081a3146a1a8413385f7057a1a8c7678dd50e8215cc2c48b648227110c516811313a1046e221843f169635ac2ef861f21ee2dbc15d806312be43bc5b5411789a62dbc3308a8c8227110c4068ff700c62d3a086c19f1199041e22180fd0f1e018c46681070ae227044234107a41203f4221878f00c6028421f88c91442041c461847313b22212083c44301fa1e3c03188cd07b6224c083832f195e2342083c0a1110a096425483db0986211c5248a2114c24154238874521e504162ec80a081fb04141d780fd00161054083916f00f2075c436887f199633b44474107820a03f43bc8a65020b041c20a81050c061d7c34f92090142) (ReplayFast.packedGroup 6 0x6fc18d8efd01423bdc41d41bf806e06d400f8121037610f421286191d7201e445a41bb827210a422b401f836a105401b8121003e21aa0dac1b50bf60c3c0dbc18f05f506d64558037075e06d41f4847501de38da0dac3af036a06dc2f285ff0ebe1cb49038838836f26e477b8936836b0ebc63f8efd063638dc2f289b904ca3e420d9c04910d500de2fd81c1000606cc20a83af036a10a41978e111dfa035c01b894700723bdc12c88dd1e323ed44f841b580060ebc45885e50bfe1d7c708869f01ae02843578038836710542fd8473086e108422b8e0f097505961ed8df7072e11c2057c0af02ca127c310859d02ca0df42514165815e16f40b281b312063c1a0d9cd6b0b7a187c2e280ed0c42121424184990b4232fc7788227036304948bd4165815e16f4076861f215e16949078d3d05da3af41038cc6824f02348cc80ed098e06ac80b40afa33235ac093814b01da04140d58165093e02bc75e41aba41e394c1bb8d5882cb052c6b5810501da405a0a5c48502962852093c4a309361b042418d6b02e204163f8809d1ab618aa053c52911c9020e7738f39115d01be18f83f480cb348401c402381120ebc78540218ae20d7200fc33708060e8c0938e7a8013002401c80fd0bde3ff400f8877088228f200fc009007203f42f78ffd0272012443f80ed10f601bc23a822911060194440816510f1002607e85ef003e220c0108881241e37542a382bd10fe19a47018873001220ca010c01f1106019407e401f820a008400f88808043480407e401f803e21ec23981ab036221fa00fc8790956139430780fd0bde1e142f481b3014e008400f83e1010621fc7908719004620cc12a856f036a12d41968311062e0c620dac48d10ee000c6b9408387c2007c010848d01fa1e140d8838f000611c4041811d19a906ce24681ab10fe06c400183db0f3d06c607e8e03106601bc81480a0835712340d540a7891a03f405380fd0362380c41941b190fe15b407e85ef09ca12dc2f48551091a01bc0f588c7036602840d1902900060f6c0d8870302720a441a08c290aa6305a0d9c38110fe123407e806f0142068c8148f0b0862000c395857307b61c0c3828ccf1ffe04e415e84790cd2107c1a088731e061bd20d5c0a701f901be07e806f035621fc25a8139036614bc44041b3835621fc1db806f835621fc07e806f21ae04e2037c1ab10fe012407e83590a5e40340378880835714a433a8880834f16b40c5c00b0bfd03f60c5887f009222143fd818b10fe03f42259043031621fc43c91fb1102063c09c8a1106820aac62b418f8a92420a07ec879031621fc0508199110a190c0ca803901fa09d20c5c8850142063c0c54199820e113a0c7c2e90142002c77b92091065062e43c8877132e0f4c174800b1dee20cc03e84350e2a21ec076803882bf129c0af819f0a523a020c3c3f913ca000a0c0c529047e06741454009801242720bdc605184104e609c889f01be014c8a3801882d7067c050413981be05ac2b98ff3027105ae06f817b027204140b5804901ca000a0b5c56f23f62274255880103b221d209cc0a102d6037c2a888a1075e04e48fd889d0bc60a3c2b7817b9e4220da0b5c0df009239ec0019209057220dc43a8649110d059620c8338814f059405340fd8ebe1a7c13680d7066e100c07e844e82cb435c07284488127024c1b7415588ea36a20a4cdf3034d00562c88014828b121431240238bba008a033c2bb00cd04fe21185d908e611ec1df90b10d921a7c0f98d2081a31b1c6724047806e013409a89e3008e25e404882a713ba469429d89df03720342023c13513c6013409f804713b904fe7908036826b00dc7e8804c81a303440b5800081f7000c3a8404d809a277c07d84b90afe3c0426940fb826a278c1d780fb011201344ef89af006e3c8447d89dd00f2000c2d58042826b013490089de80df15040378fea81f7013487b89de809b013407d800b13c614bc29489af21ae277207dc04d0a5a278c291852f0a5226bc4ee911f01ef171418540c3a08a0b72026c0371c06278c2f185ff0ebe1cb401b87b91e420aec63f807d13ba2e0c10784a705d20654026407b9baa404c729404d8bee1344785831b01123754729839905aa0e34413403780f6277c01b804d13c6238407b85470a9a27744d784a71eae1cac38e813f01f615942b980c3139103ee02689e301ee151c4ee807b13be23847ab87350d1206b4215854d0a4600dc2e684c1028a03ec0e981b5037225e414f9021196a00cc09a4145809a278c07b854713ba01ec4ef88e11eae1cd4344842b0a46051209fc04d13c603dc2a389dd00f6277c4708f570e6a1a242158523027e0516483899e827f01ec02689e301ee151c4ee89df11c23d4c07d807b009a278c07b854d1c1223842a381ad0856277c01b81b912f20a7c37c867f0ac204d60f88bde81f701344f180f70a8e277403d89df11c23d5c39a86890856148c0ea40f7a41e00da03dc037009a278c032c5410d0100de044804d13c601944ef803901ee01ec2ea803713b903de07b91fb13b903de470804d13c615042f88609053e267c11f819d0d5a1a4429a857319ba26ba03dc06513be01344f1854112f201ec0218545139200dc4d780a113ba10ac0d6853501d603ec5f8407b80721b744bc808900ca277c470804d13c617c430789c907a6)))) (q (q (ReplayFast.packedGroup 6 0x1d7c028818b0bca017402f87db101204d43d94059800a00fc3af811c80a300fc3af86c50d56001402880590f8a1ea412b847d1a4a3a841004059807e1d7c355800500a2017c02c85e72352192c0e685fe80b300fc3af800500b205242ff40598f4e017c02e8cd9032a001447b807e807f020401f86b10d26016402d805f1ed201843c984df015a12cc08d8dec80c300fc358805900c2065404280ad066e0062042c03f033e01863588f69000a0f94388869f0e5a016402e806104da099c7fa80d70b6e16e42d687c50126002c05684d118e20c6c30c80cd08be1f7203fc00505d21f3201fc07f010a00fc02c40818d620164028805d00be1ea42bd82b30f4e0af4323407f80b2059c0424059818600141d7807f00b2373203fc0810ebe01fa040c6b1010101663a2876100b1030e028807f0ebe1da435887430d9603a4100811f057a020406180fe823f03a4100807f0ebe1d0c358800500a20b6405f80810ad203fe030805f01fd03a603f875f0d6247ec056405182a2053c0028051023e02443e685e701d228fa0a8c14f000a014408f80910f9a179c074851b0bfd047e00280e90016047c028414f81d2047400241498bca1f1a09ac19f19b1047e0e783b1003e3acc100411da3f611f410040e980a21d7c07486b1015a001404886b10e8637340e78080815b1eec7b487e4810b1c44358805d00c2021408e8f690159047638886b10fb23da4042411b8f261c4434f869300ba018402d805f032a07e413386190ade16e43f4845f22920e4c3ee40e98ebe1ac4074874300c2017c7ad81cf076215cc040820101ff12ac2ad40e98d621a7c02e805f1fe203a47b4890f0f4d03a63c987a920ea1f12056c7e70fb9021602e80610109024e0a487d8810b1ec43f387b4810302247b487e880a3014404087ef033e1eaa040c7ab1e42066c3ca407f800a0ebc02cc01f0c0501463d5805d00be33643e9402988f6318c1eb85e90682107c3844005800a1fac04980050fea1f0401487a100ba017c7b481e719b21ac406b81950d8a2012014c00500ba017c3e091530fd5001604980ff1c06176c03f80850102016402e805f0bde046c84c800501d23e047ff900f023a301c056850504c601445ff85811e6e0e54602845107b6124423f8003008604d43e488070e361d2401440ad85aa02b208ec561118d02b602c809d015a053a074c0050236380c074867f029d046603a810481d342642f785db118e1584667815908c64782002c11b0bde380c2ed8005118e15847ff8ccf08ca4782002c11b023e380c07485ef0bb6016c02f8f811ffe403c0a8857305ae11a45f28cfd04fe2f5c2e884a50aba187c08e8119000a2f74080877f00121e243ac80a08237380c2ed811b228a05c470185ef00ba018402f8c03118e08c40c8806100ba017c6018e030bde160446341719c0617bc02e806100be05c46018dd5118d05c6701811b023f176c8a2411b8bde176c030805b00be2f9c1f188c702363e046678465197a078208dc5ef00b6018402f8be7118e0f8c2ed91e10462054423285811b6103fe701809301fe111402c84a31f2a1b040b8854d192d03fe0e280ff0f561ebc3c8805b00921eec6648201094e149c33940ff838a33540ce811b01b6079c3ea843301fd046e0ce811b03d6071c08f87db084e1f520f5c05d00c21e643c98f6903ce1adc06b87171c161e6c23084790935047e0e38cc90faa1f6c02e805b04020d541a08beb023e30220e3c05d00be454a0e2c415088203fc08d87b081ff017403080ff0f5e01243dd831f199a03b43da40ff833a036c0f38793009203fa0cec05b00be1dfc3c18f690d6a1a5c26f80490f0d046e02e805f0f2e454c3ec40ff80b6017c06d84d503ce1f92049c669033a03fc0e2882b194616fc3e081c7057a05cc15c8059049a160c3f581e70236035c0498501013907160e287c0833b1e848218821033a017402f87c119b21faa0e3c7c10fd63da43598cc1038e45343d041c781fe05cc6a840ff8cd21e340e380ff0cd220543e081eb19da200a0f5c0db085e35920f3cdeb1ed1071e334881a81ff19a43e080ff105607163f58f690d6a1d046e69043104103fe82188210f82016c02f87eb1ed21ad434b84df01fe1e820d2c42901d62182052c0a514ca3bda052ca65038e180c3af87690e5a1d0c36581e7014a0ba42fb807b05d202240118eaf06360e641c08dc7224607b42b98fec814b04542398477000607140f585fb0f5a26741ed86e11306022401181d91d5e069417f831b0149079e0e386030ebe0e242b88d2d0c22262c2b881c71a5a183c04481eb02cd071e8468114838b02440058ef7039e022430781c30c061d7c5198ced0005070e0e7801e822b0ba408a8046838309b44ec888501b629d20dbc1b70ec506fe05086af001106ee2168b20836f05a401241b58bda095c17141b38c220a92090d1471c0a100a067ce430ced00de02481ac803f007c0da803711ba033c44c4037803e00dc0d9401f803e26240dd843b006f04840da401f836a482400f85fb075e20fc28487fa803f15b430781b5006e007c20a83af0c460a3c18d85e107fa0f748cc8395073106d601b801f075e2c4c4558611036a0c3c2b6828d09dd06d62fd81b6806f10542fd80371c1e03b40e040378bf603b4069401f806e03b400f81b5006e0ebc09081bb087a) (q (ReplayFast.packedGroup 6 0x14e70189b100c6005c03784c3035a015c33483590dca014c293807d084e051c55a407d911a22bc11f83411835014e00b835900ae380c02989b100c601bc37284c3035a19a436c807f00fa30aa03fce030986014c0d689b10db2005c1ac805700c601bc37286690c0a308403ec341047e2ad2037c0531c0601f403f883d0c0a380c334891b1362130c0d6801700de24e47a38441181605844a7407f9c0601f44d8801706b220f40378121127101f600b83592269014e907801700c6149c02b86691c0626c402987350d4e34845278e031362005c031852700ae130c0d68c1f06b21b946168341047e2512031c05713ae018c3348e031586051c4a940638a6a005a010c5e90041016e09e8eb680a73c2c5b18f5712a901463028a3c809f19a4305404b80a648a461081c918a100ae14f82cd00f9005e01180170096037c35d8b610d7643dc4ed819f00562b1c02785f7150a348434f86c500f5013e0c6809280571aec4ed819f21ee00ec24b81cf12ae133404240178046012c06f80170a9a150c4ed8b6516c200ec2b6819f00b61cd43538d211509005e011804b01be005c2298b6516c215b401580b906fd00ae40b90af005634f43de8d31202e285464b402ba1ee00ec5b2856d2102276c22980030eae1cc402d40178bde37448e58003002e013c186836721ee00ac028806313aa271c0508977014e275a031c07f00c62c7c590817f1435018e1e98063117e22f424e886880ff289459e817f167d018e7348e6d04e60202028c08916822c8c4608e691505005e2f791cb1ba2018c00b856d158227545aa88bd04d22c7a00bc5ef1ba2472c0318cc5082a42bc2d2801700a1018e055808880a3000c3078051133a2ad44468aa91cd2293a00bc395002e32aa028c5d7000601440268043117601fc01c405188ba05843a888a50dfa0e6418d808280970124025805115fa2a742a3840f15ea26b42f78adf04d204e2028c0f72446435c563805100922d6c4ed826900c62c92055cb59158a2c8c13488c0812700ec15180a91469012e0258ff1068d012e57e89ad23f63fcc57c85730b023c8457d892b01922972011c023208600fc179804b101e39643db8813174a273a025c2b90bf6012c1d282cd1eb6002c1698ced036e112c589859b1766187a025c0911462275445e8b5504ae320c59e875f01321a7c58f907b2412254201fc5fb057205cc7398f61082228542418f5b0485008e02580df05e600fc3db899d13aa262c87b80ad13ae17dc2f18fe70ebe1da439686cb00f602240558023063619541cc85731d9e18a44d88159028a433201fc2f30126444487b812301862b0453f8b3d10ce2d5412c827501963c643b4823b01ae1b2c855803e81870ba4169812319d6444445482f301863bfc065ce531f3e007c1ca8ef301ae279a061c0a50185024e179809314fe3bdc061c85d1211024e12c8093158243dc561819f042102b605f82e9146203cc05640938c26217487b809305d228c4056c4ed16b9024e87b82f30bee027c0018093015a030c2168d2d019625442b78b5e819702941f740c39272029458f40ad9baa394c15e823b0c8a3cd42f181ba813f0b4c2fb8d6b0ef61dd48cc81270139024e5aa8115129d012e025854906160774857920f1f85012e7908049135a24ac54e8a5d15ea47ec57c85e301262b7c216804b0c01024e49589ad13e605343248afa810b3fd426e408193ee06d4540407f8bde09a47348b3a80fb17bc316829714260a4a030c6210ac9017e2438489197d017601d8a41130219844ff405981da2daa01bc051112233b4017c0a100b200bc01b88d1108e15bc02888910006183c2ec861b0d4e410c51081c0806f00dc1c09140806f01740eb803700b223440508f21119a371c0cf87450e5e032c71a405d80a2224401b8511006e3c8402c88d1119a15b401780030142276407e4037908e02840cd80a10012016446888470ade00bc00189d8805f001401b80511122016446880a10f16058c423805f119a00bc02e405f80a2410c448405d814201444488059006e058c42388d1144209b40048a490d461a7412c86971a2a145416382ae806f0144448803700ba035c03e918080bb03f401b805911a2012446684a90ada0654028889101420a5416d402f805e002202cc0a100b2043402c81950032064c6f1405981fa017442380511122028469086a30e6201641c991f300763d5c82188cc80b301640288891039e134c0c68871054e04ba02ec051092e224202cc051112202843c78049119a01640048d210d461cc434b805d108e093402091a502ea0d342a7405d8ae23d5c01d916f0afe075c88285a080b301240b588cc80a30164468805f119a0144461861100c22324239805d095226cc2918efd228203c42ce406180ba0aec02c80511f4201f48a091991a25017e790805d80b2234442380a10c92002202dc5291fd1016600480a10b02016442e9159108d016615e8ecf1189014607e8051119a0284790884700b2192446840599e42059a028c0ed01420144004878f0332383418d9209108e1b8453188d080a303b405088ad0006014446886171172034c01d83d3094e17a407e85d90c26096425f850d18ee1a742658d2080a303b400184c301421764307856d0c361a9c35c8009038206fc0ca8a2101ae027a01fc1071c21001602c8005007e) (ReplayFast.packedGroup 6 0xba418785f7004a0ba44df8a1f009617843008ef90ebe1da435886cb14de0afc39480e7127900362fb85f50bc2007c03b8025017e0ba40118043009618043af875d0ece1a7c38886a90e0a1c8c049808b143e2cbc58b8e7d1fea00b403e8b1f08f632e46fd845b03660f5c386800d09e246a2049c077004a008c2fb82e9017e00fc4df404d8b0246fc2b281d70702332c22f84590282042a011c5f700ee0ba401280bf003e000c2fa85e10b8a008c1ea808b0c021d7c3ae86fb0e221aa41f985810aca0e0422f845908f21bb415e8093009a2d9c6688a368127318c4e58a29157204ec85f82571a9a3952045c0770bee009401f80be804717dc01280bf007e17dc01280bf00fa008c2fa85c51fc62d545ae8b3d158228c41a091bf0e1a075c66585b480c3129c2558b7480530d042e2847b00520e040308c5e80fb17142e38f010c42379203bc0030bde3e3401a807700fa3c844f4407d8bde17dc2fa803b019a26046ab800105460adc24b824d1bb202242b9827680ef17bc47485f70bea00ec06689d10bc2171403b872f0e763d5c4f48019010a0c2c0448523068626da03bc5ef11d2011c38980770e96022203bc5ef13a217142c08f010aca1b7c4ed4035806a01dc01f85ef0bea00ec2fb8a23037217847908b391286021425590750a461524351859502b901de01a85ef0bea00ec7c685f70bc200fc79080850a46152403b81b900fa29ec4a6819b018501f612b88cb07a601f44898a970efa41d203ec3d3037201f449a896b068212ac144873909f101f61e981b90336453427d86a30d3a1a1c35484bf03a23344255823b057a0bc456d4077945a27fc5238f21095623fc069869d229900d601a85ef152617dc52085bd10ba187c4b282b90eee2b5201ac0350bde17d401d805d207e16c4294819f094e3e342e2807707a6402c0498b390ae63c0203bc5ef0bea00ec29485c5201619ac5a9405d893a18540af40358bde17d42fb85bd18fe23fc2b8805c803f17bc7bf85f7006a007c174889b05d500d62f785f700ee025c2fa803b006a17142e3807d011646fc0eb803f11ce23ac0cf861319b212740848def207d01f62f78f7f031e183c2f785f5007600d400188e7033e14a42b6828080ef17bc7bf8077031e2daa03bc0430bde2d2c1e985ef0bee28ec2fa803b006a1274309803880bf3bb42838f5a807f3c8400c4025804a00fc1688169040500fe15c8fa1057233ac02f803f00ee039474b82b90bf601f430f87f10b3a1b5c04e862b0c52007c17383bd1756111c1cc40e5857205bc65d80751d7d01de01285fb1d2e0a9c03b40c182a60b0a012cced1d5a3d6c16683a50bee002c13782b905b23a5407280250b0204ac138861f0b36055c0a98ba317622e245c5821d01820ab46a240e582d2252a032c42b00c9038e31a862a8123348477c89fa80bf0ae42fd805f012205bc4d285168123017c15c8e930122122424385fb232e027416982f080bf0ae4749805f0123024431d80910b8e3792048c091194611bc2e085bd0a3218b4314919704960f02048cead208631f428c82b91d2e0ebc048852110ca3e842dd91ed01ae05bc03a813081233ab4048904305c20ebc0768ced000606a206ec0dd1e25029e79080a681a717a432d40d1883e338a032c065008d01fe2fb807e819b06e44c040cba4120072061cd2b03a502e63088d968097012c55680ad90ba00ca028c5730ac5012e02880b9155e14a40618a0305d22acc0258ab101722abc35d8999015a2a62025cf0b0e5e15b430785d5009603ea061c0b9155e032c48b8f570e6a1a9c06189988197032c7018ab28197003c3af869f149634844cc404b80922ab40258051833e2662025c04b15660144501800f0ebe1cb40248aad01722abc29280cb1e161c84558405180962acc0248aad01722abc2be8998809703342a68a9900922ab405c8aaf154e17a41a08999033e034450880510095034629481d314861c7434140cd80922ab44cc819f019a038c7fe40cd954e012455680b9155e14a454c87a506820a6461640cb80922ab448b899901722abc7ab87350d4e030e8a68a4a817326648fd8aad0172292c9008ab3001e1d7c34f8ef4817347ec55682e924022aca056c4a70a5e17ac08b86ab0e72334476e90ce8157095c73e874d0d3a11e435483e70c59029e2a38084812f23545164093837217a412b8ff50d461a7439e86a90815021604984db0b8a0212049c5a5068e48aa042c5dd09c6136c2e591e4810733a4040403381060d1c01983a281070d1c8a3408185a6027436b83a522c501fe16a80f51ef100760728337073237cc5058337003a0064024909307b63c546d5914e803b01242e385c50bde46bc19b9092803316044f78de90966053400c8de3067637b482183971ca645e4663865f1a02007467a922480fb025c04d82cf0b1a3a32007c00f001601f4301400f801e002c0e18602801f062c2f185e50016180c2fd800f1efe43dc17b89f0801f002c3018899031617840058603003e375415e810321ee219c2e4868b1ca6067c00780d080fb17dc8cc8415003e160472c8dd50b42390c251400f99821d840d38266800b0014007406f800a18f2031c0490a9d015e83389d680a7014c3348e0322d634048b185ef016a0412029c6691c06005c261805700c6149c029899d11be26c408782610e69))) (q (q (ReplayFast.packedGroup 6 0x19c15e82bf0c5a18ac5208dd5202e2222033c85d13d2208c4b28a1716ea008e8cc8dd50c76007c16a80230209018646682590c26176466b80d7169e11ec21190b103d20ae456a405782ca04a2018c5ef00ce00c40468d6b09061214082403180c211042228d6b00ce1264241848501da17bc04e807519d20e7c88e830900ae04a40188e2308ca12cc02940578dd61c1c259805680cf3ffc6b58dc880c33ba4251854d1ed900c609480d508ca0e6c19e40078062001a02fc031112d017601881e280af00c4063405380621742023c0310c3d00e633f88a8802f0044239804712b2251c01c84a90bca061a004c02500122ae401280091412005c44785fb02ed005e01280091412268412b80bf006a03b40088ab9111e222c075801715a241bc2c7401787ae179c295805d0b5d00260188035001231fc514897b084a3c6c3af869f23ce207a004c0250036005c00480531faa3f349048a2e80a7002400d802fa4122432004c0170bce3f54300875f0ed21ac4365802f01423be43948008805f179c01285fb002e3f5430087690d961d7c35882a9089e475c1c289cb1df21ca453c4017802e272c05081a5131d005e01885e7004a00d405f8c7f0cae18043ae86a901da004412b8017108225241eb8cd300ba0af42c78960802f00d432b819b1df100460088669002e0044029808a802f00bc00b8067002100be0298010802f0044029802f00de015c00b805f0022014c01782d9167a01845aa83a114fd018644a8010802f0044029805f0bde005c58f80db08662cf47f180aa80bf00440298072805f00bc00880571c06254202bc0a7002100be00885f3005e375402f82bd22b100be00880a716be192402f4011805e004400d80cb00ee28c400787690d961d7c3a186b10bee0184560920912a2275402b807b14fe2d7c0ec856f0956072a03bc017005e015c29580110036482403080771236267450282850ebe003a03bc02f0022006c90480cb00fa01dc4bb87b701271dec3ba848300460d2203ec057002e00bc2f1852b0bfe1da43658011003648240658ef711ea01f42fb807a80af00bc00d9209002e015c298807912a63bdc4eb4057802200bc00d9209019601844ea8ac1146225445ae800f19de1d7c3b482bd0d3e1ac436582dd22da29fa008c02f0036032c0498057002219d45ae4057812600bc00d9209002e14c403c805716fe275a049c02f04de005c29582e9002300bc00d80610bce48241f280cb13aa2b044a88a7f04b22dfc15f88db1e3206843ad87cf020202ec008407d92aa00bc03080bf001e1d7c39683af12a23abc18d84a90d3e1d7400d8fc7121212fc2f280ef00f90186012802e80ab00c463d402f805e276c00b8a8504b2032c904809316c2255c676861903462b1c69086a30d3a1a7c39887411a2a1b14864803b0bea01840898b64805f00c44ed801706b22c940178055012e31fc4ab8049218a2d8204bc0030127276c42e86e9150a255c12c803316c202462b88ea28117029c560407d967a02944a2407791be02944ea405f814e29fa015c29f1456017c0154073814e22f2037c0a71461019e05389d480c317d403d403180c202cc33f8031074501862ef861d0cfe031201ac0350066037a01acf2101bd006e012801b005a00142c08dd50c5205647168e528037217400d8035000a375416a85810c520b4c2c08191077a059c245404d8b26261201ac85d0ba6009400d8003001e1d7c01a869f006600f439283150ff20134479842d00c215b4488806393763482030c00b121a258c0308cef0b0e0af42d385a080c3003c3ae89610956034c4a4404d801e1d7c34f801b014a010e2b7914d152100f636180a505c100d67bb87250066148200dc005008600d4169877b000a466402482bb00ce31fc00d8b830f7a027401e80731a91010e8cc85fb005a396400f40359ad60b4c3bd8005233217ec408809d004703b404f9017241e22dc031401f8b0216742d0814b020a033c25185850356018a002c005008600342f785f70bea17142de8d6b0c3e007c01d804913d216048df816d0b4207fc47489a7019a060200fc5bd001a187c00f85e100461d7c02680350c010136011875f0086001400f85f70bc216042ce852305d240042fe4023804a010c00285f70b8a1ac401191bf05d2075c4d0897b18ca263a002c00d0092001201ac41503f6128c1988125074500162de8c7f001a00d400f80ed0bee0ba400287bf205a22ca002c5f7001a03b401a82e909d600d400f841b0bee003402185e101da0ba478d875d0e0a1d7c38886fb0d3e3f8c2a8804d0f96061447c8a31205a39ac1f880d9063602444fd8399032e12fc1c0800502a9013601a801f083617142fb800d008617842fa80ed05d2018478d87690d961d74354875f0e221ac47f1825723a63be440580dd1e2605f406c804d0e520afc6688960809b106c5478a7f095a11d40378671009901860128a090132223a02ec7050d52095c0d980eb04fa13c42094043a36216f463f85ef0bea17dc006801f01da00b481f8023008600ec03090810bc2199c02e80df00ee0c7c293896d04ae1f4451686ff146901de5208b4f16c2095c23a9007006d0176057800c808700b401d82a3019a028a016c025017d008e024800c803f0034024800d01da17bc2fb85f5003e00ec81f89c514460174599401f8bee) (ReplayFast.packedGroup 6 0x11cc2948026801b00042fb86070c1205e401b4005800217dc2d28d6b0776001424482d31c3d001600085f7077616946b582d31ef20b5470f4001800217bc91e804e8003007c6ab885d003e00ec00b8001003216040d68069000a1714006856500723824119854f185a304c2798c30800b39642c0863b1baa0564729822b1c5a01340714001803e00ec00480610956006c02b80750082010c00a80630bd6096c2b78001054600740028f8d007e01242b985570e8a1d1c1e98052803b005400f803b00ea00e400e823300b606b42a780708037007c01d80090956006c01c801d0466001c039805d1d02011a00dc005003e00ec012801b0152015415140498c5218ac318815905ce1b5a012c01f007612ac0cd856f00920094064904506f5012600f803b0bd641d40af86a30d3a001c39e86a9010a334429182bd035e433a023d00b1a420092018cc1717c207bc60d401f90ba33bc00f822b008e0b94014c0b504a5008e0348752803f161c2d0401781da007c42e8d6b002e087c2c38cef0bea3af42d080e301c1005e057803501da00c400b801f009201bc01180291d7a447404d858b093e017c3174029809200c400b80af006a01bc011823b003e001c004885d002a12a403580690285008e018801700a600a42d240178062012400380170a4643e4294803a802f21740188023002e35ac0248007003e002425480ed00b216942ce90f90ae6162c01d86551d7a17a439c80b109ea1fc41a08485029600d47b1800480b321740188023002e007c0048049000e00a411d805906363abc39a868900d2075202cc0af1ad601241d180b1031246640a58104805303b400f802910ba00c40248007001212a412485a10e7215cc2c3803b0bd213d41a0803506ee0e640348a18804700c402480070346007c004802304b20dec27e85231e61008e6b5801f01da008c00291990296046475e40238046007c01880090092001c01c803500b2095c27e85230a4e43e401d405980620092011c03110ba016200fc581003e01542d0866306ae091c317401f8046160402480390b3a01dc0c48e590062466400f407780620162011ce59006200140114029808e06c42514007800e00a2033c00700cd01d600380cc8027001c0094073800e1902037c007202900ee003803a80d3001c3684063800e36d2030c00711950176003866680b7001c8f44057800e1f0a029c00713a101460038a56808b001c4d34043800e2652020c007130100fe00389c4807b001c4a1402f800e2492016c0071225009600389fe8037001c47f4017800e253200ac00711d10026003808911962a5c12c8009015a00a4048885d12d50026003805515b6022454b8259001200540c186f512d50056003805515b62a5c04480090266291a004c0090092032c0014009800e2a5c00a800900060af40038039006a00a404492091d9e2d4c4b58573004204da00ac007105a03b40088475167248240494009800e2dc404485f7105a09640048619000611cc008803901ce0f6c4b590930f3e0c6c19b8329005242ec0d1874f04ce1294863400981120024073800f800e00cc3334009800e022409689d912d600cc0d18028800f002400385fb003600fc030400b8072153a004c015001e002c00380f30011005600a825f000e01048b7857f22ce168200ac00701e6001c00a85f900ba13a40208006801f02f4003c01b005a003c3af869f000e005c90480650036482401685fb00b1001e00d9209005a003c3af869f001600f402285210086009401e8045062a148400d8039006a00b4007875d0e0a002c4b1879d005e170c06b89e7000e014c028808f00ea0e5402b83a280a3002c3ce801b007200d401282d30102094c02d89490b4201444b040538f3a00e401a85f700d225bc85d80810e9e014c02d894900220f444b0847b01a1001e01682d30bee172c2e6806312de020402d800700fd018e00d85cb080200b42fb80571f8607f46d54057803600e400787690d961d7c35885fb00ae0af46778f790a9e0bd47824057a3660b7c084815b00ad011600d8039006a00b41698025001e1d7c3a187610bee002c2e980b9002235ac1ed88930b2e01f43cf809d065242ec03a839f0e9e0e04252804512c6238c01785550b8615cc06b85a11d9e36c40678f04808b00b4007875f0e8600941d7800b008a263c8db8088808b1d7c34f800b05824534529403d803a006a00bc0cb0035002e42e8d6b05d2006c037800f0ec2002c022872d098617ec2e980390126029400b80f9122215b475780b9063601f4008401780de130c2fd82e9012600f4022869f002e15b40318520802f17ec04980a5003601e4007875d00161cb426185d30e4a01cc18d8077002e01f602382c91bed01de043808880e73abc839406f898617ec00d8581007201e45c240599ad6024a022c75f001e0ba201bd22903bd00a6549885d00522d3c4b2803700aa2b54411805916ea01140498a4080b300a402c88b700c300e41f5402993d2096403780110c2200dc02a8ad516d639c4599807312ca00e401a843900c2199c2698b4f089e00ec5088029027d01865b589e900de0044831806080e700dc4f4825900de00445b58e7124122cca037c85d1526015456a89e912ca059c3248b7480cf011c15d81670ccd016602c805515a90166599848d00b2004423a80051046)) (q (ReplayFast.packedGroup 4 0xf2009c85d006601a40028523003e00ec42e8033001a005c00384a70ea6002c001400d800e184c2d98043005a016c812400990ba0014004805500a2011400f803b0a4600bc0198007094e15c4036400990ba005c00f8005014e153400082d30056003400980150bde18ec16a81670011005615e81bd035a148c0f28315002a385c39587350e6e1a6435380650032260c46b808903b216241b88c1503f208ec141806b03b61b9427980308033148c0de83151c2e1cd435387330e0206b401a8d2104ce16e429c86e5009629341a0817b0241005652989a1123e2b4c12c82ee80270004015800d0bde029c7678dd50ae6004c52989a1123e03245694013800200ac05385ef1baa0c547678573001a00140de85231c2e1cac39b8013130602dc46b4013800a00040538523005606f400685ef1baa0c5470b87350d4e3b3c2b9854d006a348448080211499003600080050bde029c291801f037a268c3f98ad1124229540068571045e375418d82d5010500364d18ad114aa15dc56b4009802e122c6528095010100162d280ad00020b4c00680051dda00a2002c00d002e0014001920f003e00ec004800700d214a47f0400d800217dc12790af1ad6209c32e80cf01823de2002d20f241233b4006800f000e007c01d80050022184400b80690026) (ReplayFast.packedGroup 2 0x14000854d022100060028523003e005c01d885d0066001c253800b07ca000c000800d0045000600b800b07ca000c004800110ba00cc16985f7001e019c2c0807b0c7600440c886c508f20f541c0846a8017001442e8033000e007c00985710016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25618 : (runProg 6 (evenMask 217) (s25618,get4 s25618 0) p25618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h68 h76 h78 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25618 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4571,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1107,Z5431,Z1107,Z1107⟩,⟨(R Z2187 u110 110),(R Z7322 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z308 7),(R (R Z4821 u76 76) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1369,(R Z5561 u93 93),Z1369,Z1369⟩,(R u127 Z2430 127),Z3505⟩,⟨⟨Z547,(R Z5222 u93 93),Z547,Z547⟩,⟨(R u1 Z1668 1),Z5688,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2643,Z3713⟩,⟨⟨(R u65 Z840 65),(R Z5325 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,(R u127 (R u120 Z2853 120) 127),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4687,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),Z5469,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,(R Z7524 u28 28),Z2248,Z2248⟩,(R u127 Z3254 127)⟩,⟨⟨(R u7 Z336 7),(R Z4847 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5593,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R Z2505 u104 104) u128 128),Z3566⟩,⟨⟨(R u78 Z689 78),Z5242,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1727,Z5763,Z1727,Z1727⟩,Z2665,Z3760⟩,⟨⟨Z881,(R Z5346 u90 90),Z881,Z881⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6435,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z4247⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4778 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,Z5497,Z1196,Z1196⟩,⟨Z2280,(R Z7593 u28 28),Z2280,Z2280⟩,Z3325⟩,⟨⟨(R u1 Z398 1),(R Z4879 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1555,Z5626,Z1555,Z1555⟩,(R u121 Z2551 121),Z3613⟩,⟨⟨(R u7 Z720 7),Z5273,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R Z5792 u107 107),Z1773,Z1773⟩,(R u120 Z2697 120),Z3801⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5377 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2021 71),Z6890,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2952 121),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4799 u76 76) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5526 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2321,Z3415⟩,⟨⟨(R Z462 u14 14),(R Z5201 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5665,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2611 u118 118),Z3651⟩,⟨⟨Z777,Z5298,Z777,Z777⟩,⟨Z1824,Z5826,Z1824,Z1824⟩,Z2761,Z3860⟩,⟨⟨(R Z1070 u93 93),(R Z5399 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2126 121),Z6952,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3018,(R Z4395 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4599 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1124 u118 118),Z5437,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2198,Z7379,Z2198,Z2198⟩,(R Z3119 u128 128)⟩,⟨⟨(R u71 Z318 71),(R Z4828 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1376,(R Z5567 u93 93),Z1376,Z1376⟩,(R u127 Z2443 127),Z3515⟩,⟨⟨Z599,(R Z5227 u93 93),Z599,Z599⟩,⟨(R u65 Z1692 65),Z5694,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2647,Z3719⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6226,Z1897,Z1897⟩,(R u120 Z2857 120),(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4704,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),(R Z5475 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2252,Z7546,Z2252,Z2252⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z343 7),(R Z4862 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5609,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u57 Z2512 57),Z3572⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5249 u107 107),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u102 Z1743 102),Z5769,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u20 Z2670 20),Z3773⟩,⟨⟨Z909,(R Z5353 u90 90),Z909,Z909⟩,⟨(R u7 Z1984 7),(R (R Z6550 u28 28) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2939 57),(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4784 u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5509 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7616,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3339⟩,⟨⟨(R u65 Z422 65),(R Z4887 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1578 u63 63),Z5632,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2576,Z3618⟩,⟨⟨(R u71 Z736 71),(R Z5279 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,(R Z5798 u107 107),Z1790,Z1790⟩,(R u120 Z2704 120),Z3823⟩,⟨⟨(R u20 Z971 20),(R (R Z5383 u90 90) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6894,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u121 Z2957 121),Z4343⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4805 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5542 u93 93) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2339,Z3427⟩,⟨⟨Z493,(R Z5206 u90 90),Z493,Z493⟩,⟨Z1640,(R Z5672 u107 107),Z1640,Z1640⟩,Z2620,Z3665⟩,⟨⟨(R u78 Z787 78),Z5305,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1842 u4 4),Z5839,(R Z1842 u4 4),(R Z1842 u4 4)⟩,(R (R Z2769 u118 118) u125 125),Z3864⟩,⟨⟨(R Z1075 u93 93),(R Z5406 u90 90),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2147,(R Z7017 u104 104),Z2147,Z2147⟩,(R u57 Z3032 57),(R Z4407 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4631,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z5448,Z1129,Z1129⟩,⟨Z2212,(R Z7491 u28 28),Z2212,Z2212⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z324 71),(R Z4836 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1387,(R Z5573 u93 93),Z1387,Z1387⟩,Z2463,Z3527⟩,⟨⟨(R u78 Z629 78),(R Z5231 u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1700 65),Z5703,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2656,Z3735⟩,⟨⟨(R u65 Z856 65),(R (R Z5335 u90 90) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1903 102),Z6354,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2863,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4769 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),Z5482,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,Z7566,Z2256,Z2256⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z4869 u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1470 u30 30),Z5613,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 Z2535 121),Z3591⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5253,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u102 Z1750 102),Z5775,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2680,Z3780⟩,⟨⟨(R Z915 u90 90),(R Z5357 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),Z6594,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2943 57),(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4789 u76 76) u90 90),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u120 Z1228 120),(R Z5514 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2295,(R Z7690 u28 28),Z2295,Z2295⟩,Z3375⟩,⟨⟨(R u65 Z430 65),(R Z4899 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u127 Z1589 127),Z5638,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2584,Z3633⟩,⟨⟨(R u71 Z745 71),Z5286,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1814 u67 67),(R Z5809 u107 107),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2719,Z3833⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5388 u90 90) u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2083,Z6898,Z2083,Z2083⟩,(R (R u121 Z2964 121) u125 125),Z4356⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u38 38),(R Z4811 u76 76),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1352,(R Z5546 u93 93),Z1352,Z1352⟩,(R (R Z2346 u110 110) u125 125),Z3446⟩,⟨⟨Z518,Z5212,Z518,Z518⟩,⟨(R Z1654 u128 128),(R Z5676 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2629,Z3690⟩,⟨⟨(R u78 Z799 78),(R Z5315 u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1848 68),Z5848,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u62 Z2790 62),Z3874⟩,⟨⟨Z1088,(R Z5418 u93 93),Z1088,Z1088⟩,⟨Z2157,Z7213,Z2157,Z2157⟩,(R u121 Z3046 121),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4655,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R Z5464 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2244,(R Z7512 u28 28),Z2244,Z2244⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z331 71),(R Z4842 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,Z5588,Z1391,Z1391⟩,Z2487,Z3534⟩,⟨⟨(R u78 Z681 78),(R Z5238 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1706,(R Z5756 u107 107),Z1706,Z1706⟩,Z2661,Z3741⟩,⟨⟨Z873,(R Z5342 u90 90),Z873,Z873⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z6382 u104 104),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R u127 Z2869 127),(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4774 u76 76),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1175 71),Z5490,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2260,(R Z7589 u28 28),Z2260,Z2260⟩,Z3320⟩,⟨⟨Z387,(R (R Z4874 u76 76) u107 107),Z387,Z387⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5619 u107 107),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u121 Z2544 121),Z3596⟩,⟨⟨(R u7 Z713 7),Z5269,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1756 102),Z5784,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R Z2687 u56 56),Z3786⟩,⟨⟨(R u20 Z926 20),(R (R Z5373 u90 90) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1997 7),Z6886,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2947 57),(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z4793 u76 76) u90 90),Z194,Z194⟩,⟨(R u57 Z1242 57),(R Z5522 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,(R Z7752 u28 28),Z2316,Z2316⟩,Z3385⟩,⟨⟨Z450,(R Z5196 u90 90),Z450,Z450⟩,⟨Z1606,Z5645,Z1606,Z1606⟩,Z2602,Z3644⟩,⟨⟨(R u71 Z751 71),Z5292,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z5819,Z1818,Z1818⟩,Z2744,Z3841⟩,⟨⟨Z1032,(R Z5393 u90 90),Z1032,Z1032⟩,⟨(R u57 Z2099 57),Z6920,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R (R Z4817 u76 76) u93 93) u107 107),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1363 u28 28),(R (R Z5553 u93 93) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2401,Z3472⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5216,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R Z1658 u128 128),Z5682,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2637,Z3707⟩,⟨⟨(R u1 Z814 1),(R Z5320 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z6029,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R Z2849 u56 56) u63 63),Z3878⟩,⟨⟨(R Z1101 u30 30),(R Z5424 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2162,(R Z7255 u28 28),Z2162,Z2162⟩,(R u121 Z3059 121),(R Z4480 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4583,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1110,Z5433,Z1110,Z1110⟩,⟨(R Z2188 u110 110),Z7337,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u7 Z309 7),(R (R Z4822 u76 76) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1372,(R Z5562 u93 93),Z1372,Z1372⟩,(R u127 Z2435 127),Z3508⟩,⟨⟨Z550,(R Z5223 u93 93),Z550,Z550⟩,⟨(R u1 Z1669 1),Z5689,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2644,Z3715⟩,⟨⟨(R u65 Z843 65),(R (R Z5327 u90 90) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u38 38),(R Z6130 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u120 Z2854 120),(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4688,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1148 7),Z5471,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2249,(R Z7527 u28 28),Z2249,Z2249⟩,(R u127 Z3255 127)⟩,⟨⟨(R u7 Z337 7),(R (R Z4859 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5594,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z3568⟩,⟨⟨(R u78 Z690 78),Z5243,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1734 u38 38),Z5764,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2666,Z3762⟩,⟨⟨Z882,(R Z5347 u90 90),Z882,Z882⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6486,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),Z4248⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4779 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1206 u56 56),Z5499,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2282,(R Z7594 u28 28),Z2282,Z2282⟩,Z3326⟩,⟨⟨(R u65 Z415 65),(R Z4881 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1558,Z5627,Z1558,Z1558⟩,Z2560,Z3614⟩,⟨⟨(R u7 Z722 7),Z5275,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1782,(R Z5794 u107 107),Z1782,Z1782⟩,(R u120 Z2698 120),Z3803⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5378 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2022 71),(R Z6891 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2953 121),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4801 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5527 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2332,Z3417⟩,⟨⟨(R u78 Z473 78),(R Z5202 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1633,Z5666,Z1633,Z1633⟩,(R Z2612 u118 118),Z3656⟩,⟨⟨(R Z779 u14 14),Z5299,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1829,Z5828,Z1829,Z1829⟩,Z2764,Z3861⟩,⟨⟨Z1072,(R Z5401 u90 90),Z1072,Z1072⟩,⟨(R u121 Z2128 121),(R Z6961 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3020 57),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4603 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1126 u118 118),Z5439,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2204,(R Z7401 u28 28),Z2204,Z2204⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z320 71),(R (R Z4829 u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1378,(R Z5568 u93 93),Z1378,Z1378⟩,(R Z2449 u107 107),Z3519⟩,⟨⟨(R Z620 u14 14),(R Z5228 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1694 65),Z5696,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2649,Z3721⟩,⟨⟨(R u65 Z851 65),(R (R Z5332 u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1899 102),Z6286,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 (R u120 Z2859 120) 127),(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),(R Z5477 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2253,Z7548,Z2253,Z2253⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z344 7),(R Z4864 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5610,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u57 Z2518 57),Z3574⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5250,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u102 Z1744 102),Z5770,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2674,Z3775⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5354 u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z6554 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2940 57),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1222,(R Z5511 u93 93),Z1222,Z1222⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7633 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3341⟩,⟨⟨(R u65 Z424 65),(R Z4889 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1579 u63 63),Z5633,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2579,Z3619⟩,⟨⟨(R u71 Z739 71),(R Z5280 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,(R Z5800 u107 107),Z1791,Z1791⟩,Z2706,Z3824⟩,⟨⟨(R u20 Z974 20),(R (R Z5384 u90 90) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6895,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u121 Z2961 121),Z4345⟩⟩,⟨⟨⟨Z247,(R Z4806 u76 76),Z247,Z247⟩,⟨(R Z1312 u28 28),(R Z5543 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R (R Z2342 u110 110) u125 125),Z3430⟩,⟨⟨Z503,(R Z5208 u93 93),Z503,Z503⟩,⟨Z1643,(R Z5673 u107 107),Z1643,Z1643⟩,Z2623,Z3666⟩,⟨⟨(R u78 Z788 78),Z5308,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1843 u4 4),Z5841,(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R (R Z2770 u118 118) u125 125),Z3866⟩,⟨⟨Z1076,(R Z5408 u90 90),Z1076,Z1076⟩,⟨Z2149,Z7018,Z2149,Z2149⟩,(R u57 Z3033 57),(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4636,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),Z5449,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2213,Z7499,Z2213,Z2213⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z325 71),(R Z4839 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1388,(R Z5575 u93 93),Z1388,Z1388⟩,Z2472,Z3528⟩,⟨⟨(R u78 Z632 78),(R Z5233 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1701 65),(R Z5753 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2657,Z3737⟩,⟨⟨Z859,(R (R Z5336 u90 90) u93 93),Z859,Z859⟩,⟨(R u102 Z1905 102),(R Z6362 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z2865 127),(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4770 u76 76) u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1171 71),Z5484,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2257,(R Z7568 u28 28),Z2257,Z2257⟩,Z3317⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4870 u76 76) u107 107),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1471 u30 30),Z5615,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u121 Z2538 121),Z3593⟩,⟨⟨Z705,Z5254,Z705,Z705⟩,⟨Z1752,Z5777,Z1752,Z1752⟩,(R u20 Z2681 20),Z3782⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5358 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6694,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2944 57),(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1229 u84 84),(R Z5515 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2304,(R Z7693 u28 28),Z2304,Z2304⟩,Z3380⟩,⟨⟨(R u65 Z431 65),(R Z5193 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1597 127),Z5639,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2585,Z3635⟩,⟨⟨(R u71 Z746 71),Z5287,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5812 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,Z2735,Z3835⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z5390 u90 90),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R u57 Z2086 57),Z6899,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z4813 u76 76) u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1353,(R Z5547 u93 93),Z1353,Z1353⟩,(R u62 Z2351 62),Z3447⟩,⟨⟨Z519,(R Z5213 u107 107),Z519,Z519⟩,⟨(R Z1655 u128 128),(R Z5678 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2632,Z3691⟩,⟨⟨(R u78 Z800 78),(R Z5317 u90 90),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u68 Z1853 68),Z5855,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2825,Z3875⟩,⟨⟨Z1089,(R Z5419 u93 93),Z1089,Z1089⟩,⟨Z2159,(R Z7217 u28 28),Z2159,Z2159⟩,(R u121 Z3048 121),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4667,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),Z5465,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z7515,Z2245,Z2245⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4843 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,(R Z5589 u107 107),Z1392,Z1392⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3551⟩,⟨⟨(R u78 Z683 78),Z5239,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1712,(R Z5757 u107 107),Z1712,Z1712⟩,Z2662,Z3756⟩,⟨⟨(R u20 Z875 20),(R (R Z5343 u90 90) u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6394,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R u120 Z2911 120),Z4223⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4775 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,Z5492,Z1182,Z1182⟩,⟨Z2261,(R Z7590 u28 28),Z2261,Z2261⟩,Z3321⟩,⟨⟨(R u1 Z389 1),(R Z4876 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5620 u107 107),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u121 Z2547 121),Z3610⟩,⟨⟨(R u7 Z714 7),Z5270,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1757 102),(R Z5789 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u120 Z2693 120),Z3787⟩,⟨⟨Z943,(R Z5374 u90 90),Z943,Z943⟩,⟨(R u71 Z2016 71),Z6887,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2948 57),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4794 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5523 u93 93) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,(R Z7753 u28 28),Z2318,Z2318⟩,Z3386⟩,⟨⟨Z456,(R Z5198 u90 90),Z456,Z456⟩,⟨Z1614,Z5648,Z1614,Z1614⟩,(R Z2607 u118 118),Z3645⟩,⟨⟨Z758,Z5293,Z758,Z758⟩,⟨Z1819,Z5821,Z1819,Z1819⟩,Z2745,Z3854⟩,⟨⟨Z1044,(R Z5395 u90 90),Z1044,Z1044⟩,⟨(R u121 Z2115 121),Z6926,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z4818 u76 76) u93 93),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1364 u28 28),(R (R Z5557 u93 93) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2402,Z3475⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5217,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1659,Z5683,Z1659,Z1659⟩,Z2639,Z3708⟩,⟨⟨(R u1 Z817 1),(R Z5321 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1860 68),Z6030,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z2850 u56 56) u63 63),Z3879⟩,⟨⟨(R Z1102 u30 30),(R Z5425 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2177,Z7274,Z2177,Z2177⟩,Z3071,Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4592 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,Z5435,Z1114,Z1114⟩,⟨Z2194,(R Z7338 u104 104),Z2194,Z2194⟩,Z3117⟩,⟨⟨(R u7 Z310 7),(R (R Z4824 u76 76) u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1373,(R Z5564 u93 93),Z1373,Z1373⟩,(R u127 Z2437 127),Z3509⟩,⟨⟨Z553,(R Z5225 u93 93),Z553,Z553⟩,⟨(R u1 Z1672 1),Z5691,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2645,Z3716⟩,⟨⟨(R u65 Z845 65),(R (R Z5328 u90 90) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u38 38),Z6174,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u120 Z2855 120),(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨Z35,Z4695,Z35,Z35⟩,⟨(R u7 Z1149 7),(R Z5473 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2250,(R Z7529 u28 28),Z2250,Z2250⟩,(R u127 Z3256 127)⟩,⟨⟨(R u7 Z338 7),(R Z4860 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5596,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2507,Z3569⟩,⟨⟨(R u78 Z692 78),Z5245,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1735 u38 38),Z5766,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2668,Z3763⟩,⟨⟨Z883,(R Z5348 u90 90),Z883,Z883⟩,⟨Z1977,(R Z6538 u28 28),Z1977,Z1977⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z4253 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4780 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z5501,Z1210,Z1210⟩,⟨Z2285,(R Z7595 u28 28),Z2285,Z2285⟩,Z3333⟩,⟨⟨(R u65 Z418 65),(R Z4883 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1574,Z5628,Z1574,Z1574⟩,Z2567,Z3615⟩,⟨⟨(R u7 Z723 7),(R Z5277 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,(R Z5796 u107 107),Z1787,Z1787⟩,Z2700,Z3805⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5380 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2023 71),Z6892,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2955 121),(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4803 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1296,(R Z5528 u93 93),Z1296,Z1296⟩,Z2334,Z3424⟩,⟨⟨(R u78 Z484 78),(R Z5203 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1634,Z5667,Z1634,Z1634⟩,Z2613,Z3658⟩,⟨⟨(R Z780 u14 14),Z5301,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1830,Z5833,Z1830,Z1830⟩,(R (R Z2766 u118 118) u125 125),Z3862⟩,⟨⟨(R Z1073 u93 93),(R Z5403 u90 90),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2136,(R Z6972 u28 28),Z2136,Z2136⟩,(R u57 Z3021 57),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4616 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1127 u118 118),(R Z5445 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2207,(R Z7413 u28 28),Z2207,Z2207⟩,(R Z3123 u128 128)⟩,⟨⟨(R u71 Z321 71),(R Z4830 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,(R Z5570 u93 93),Z1384,Z1384⟩,Z2454,Z3522⟩,⟨⟨(R Z621 u14 14),(R Z5229 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1695 65),Z5698,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2651,Z3722⟩,⟨⟨(R u65 Z853 65),(R (R Z5333 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1900 102),Z6294,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 (R u120 Z2860 120) 127),(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1165 71),(R Z5479 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z7550,Z2254,Z2254⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4866 u76 76),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1461,Z5611,Z1461,Z1461⟩,(R u57 Z2521 57),Z3579⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5251,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1746,Z5772,Z1746,Z1746⟩,(R u20 Z2675 20),Z3776⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5355 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z6558 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2941 57),(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z4786 u76 76) u90 90),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u120 Z1223 120),(R (R Z5512 u93 93) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7650 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3372⟩,⟨⟨(R u65 Z427 65),(R Z4892 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u127 Z1586 127),Z5634,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2581,Z3620⟩,⟨⟨(R u71 Z740 71),(R Z5283 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,(R Z5802 u107 107),Z1797,Z1797⟩,(R u120 Z2709 120),Z3825⟩,⟨⟨(R u20 Z977 20),(R (R Z5385 u90 90) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2055 u56 56),(R Z6896 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2962 121),Z4347⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4807 u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5544 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2344 u110 110) u125 125),Z3443⟩,⟨⟨Z514,Z5209,Z514,Z514⟩,⟨Z1646,(R Z5674 u107 107),Z1646,Z1646⟩,Z2625,Z3670⟩,⟨⟨Z794,(R (R Z5313 u90 90) u93 93),Z794,Z794⟩,⟨Z1846,Z5843,Z1846,Z1846⟩,(R u62 Z2777 62),Z3868⟩,⟨⟨Z1077,(R Z5410 u90 90),Z1077,Z1077⟩,⟨Z2151,(R Z7097 u28 28),Z2151,Z2151⟩,(R u57 Z3034 57),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4643,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),Z5450,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R Z7502 u28 28),Z2242,Z2242⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z326 71),(R (R Z4840 u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,(R Z5579 u93 93),Z1389,Z1389⟩,(R Z2475 u64 64),Z3530⟩,⟨⟨Z638,Z5235,Z638,Z638⟩,⟨(R u65 Z1703 65),(R Z5754 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2658,Z3738⟩,⟨⟨Z864,(R (R Z5338 u90 90) u93 93),Z864,Z864⟩,⟨Z1923,Z6370,Z1923,Z1923⟩,(R u127 Z2866 127),Z4203⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4771 u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1172 71),Z5486,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,(R Z7578 u28 28),Z2258,Z2258⟩,Z3318⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4871 u76 76) u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1472 u30 30),(R Z5617 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u121 Z2541 121),Z3594⟩,⟨⟨(R u7 Z707 7),Z5256,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,Z5779,Z1754,Z1754⟩,(R u20 Z2682 20),Z3783⟩,⟨⟨Z917,(R Z5359 u90 90),Z917,Z917⟩,⟨(R u7 Z1995 7),Z6884,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2945 57),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z4791 u76 76) u90 90),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1235,(R Z5516 u93 93),Z1235,Z1235⟩,⟨Z2310,(R Z7695 u28 28),Z2310,Z2310⟩,Z3382⟩,⟨⟨Z436,(R (R Z5194 u90 90) u93 93),Z436,Z436⟩,⟨(R u127 Z1598 127),Z5641,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2586,Z3641⟩,⟨⟨(R u71 Z748 71),Z5288,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5817,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,Z2740,Z3837⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5391 u90 90),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u57 Z2089 57),Z6900,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z4814 u76 76) u93 93),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1358,(R Z5549 u93 93),Z1358,Z1358⟩,(R u62 Z2354 62),Z3469⟩,⟨⟨Z531,Z5214,Z531,Z531⟩,⟨(R Z1656 u128 128),Z5680,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2634,Z3692⟩,⟨⟨Z804,(R (R Z5318 u90 90) u107 107),Z804,Z804⟩,⟨(R u68 Z1854 68),Z5858,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2837,Z3876⟩,⟨⟨(R Z1098 u30 30),(R Z5421 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2160,Z7225,Z2160,Z2160⟩,(R u127 (R u121 Z3055 121) 127),Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),Z5466,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2246,Z7518,Z2246,Z2246⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4844 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1393,Z5590,Z1393,Z1393⟩,(R (R Z2503 u110 110) u128 128),Z3563⟩,⟨⟨(R u78 Z684 78),Z5240,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1714,(R Z5759 u107 107),Z1714,Z1714⟩,Z2663,Z3757⟩,⟨⟨(R u20 Z877 20),(R Z5344 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6410 u28 28),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z4232⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4776 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,Z5494,Z1184,Z1184⟩,⟨Z2262,(R Z7591 u28 28),Z2262,Z2262⟩,Z3323⟩,⟨⟨(R u1 Z392 1),(R Z4877 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z5623 u107 107),Z1553,Z1553⟩,(R u121 Z2548 121),Z3611⟩,⟨⟨(R u7 Z716 7),Z5271,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,(R Z5790 u107 107),Z1762,Z1762⟩,Z2694,Z3789⟩,⟨⟨Z958,(R Z5375 u90 90),Z958,Z958⟩,⟨(R u71 Z2018 71),Z6888,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2949 121),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4795 u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1254 57),(R Z5524 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2319,(R Z7764 u28 28),Z2319,Z2319⟩,Z3388⟩,⟨⟨Z460,(R (R Z5199 u90 90) u107 107),Z460,Z460⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5663 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2608 u118 118),Z3647⟩,⟨⟨Z764,Z5294,Z764,Z764⟩,⟨Z1820,Z5823,Z1820,Z1820⟩,Z2757,Z3858⟩,⟨⟨Z1049,(R Z5397 u90 90),Z1049,Z1049⟩,⟨(R u121 Z2117 121),Z6934,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z4819 u76 76) u93 93),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R Z1365 u28 28),(R Z5559 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2403,Z3501⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5218,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1663 1),Z5685,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2640,Z3710⟩,⟨⟨(R u1 Z821 1),(R Z5322 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u68 Z1864 68),Z6046,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2851 u63 63),Z3881⟩,⟨⟨Z1103,(R Z5427 u93 93),Z1103,Z1103⟩,⟨(R Z2183 u110 110),Z7276,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z3092 u64 64),Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4595 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1116,Z5436,Z1116,Z1116⟩,⟨Z2196,Z7340,Z2196,Z2196⟩,(R Z3118 u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z4826 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1375,(R Z5566 u93 93),Z1375,Z1375⟩,(R u127 Z2441 127),Z3512⟩,⟨⟨Z559,(R (R Z5226 u93 93) u107 107),Z559,Z559⟩,⟨(R u65 Z1689 65),Z5693,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2646,Z3718⟩,⟨⟨(R u65 Z847 65),(R (R Z5330 u90 90) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1895 u38 38),(R Z6194 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u127 (R u120 Z2856 120) 127),(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4703,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),(R Z5474 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2251,(R Z7530 u28 28),Z2251,Z2251⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z342 7),(R Z4861 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5608 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u57 Z2509 57),Z3570⟩,⟨⟨(R u78 Z695 78),Z5248,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1738 u38 38),Z5768,(R Z1738 u38 38),(R Z1738 u38 38)⟩,Z2669,Z3764⟩,⟨⟨Z897,(R Z5350 u90 90),Z897,Z897⟩,⟨(R u7 Z1981 7),(R Z6542 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2938 57),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1212 120),Z5504,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2289 u107 107),(R Z7596 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3337⟩,⟨⟨(R u65 Z421 65),(R Z4885 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1577 u63 63),Z5630,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2573,Z3616⟩,⟨⟨(R u71 Z733 71),(R Z5278 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z5797 u107 107),Z1788,Z1788⟩,(R u120 Z2703 120),Z3806⟩,⟨⟨(R Z969 u67 67),(R (R Z5382 u90 90) u107 107),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2052 u38 38),Z6893,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z2956 121),(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4804 u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5530 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2336,Z3425⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5204 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1637,Z5670,Z1637,Z1637⟩,Z2619,Z3663⟩,⟨⟨Z783,Z5303,Z783,Z783⟩,⟨Z1835,Z5838,Z1835,Z1835⟩,(R (R Z2767 u118 118) u125 125),Z3863⟩,⟨⟨(R Z1074 u93 93),(R Z5404 u90 90),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2140,Z6976,Z2140,Z2140⟩,(R u57 Z3022 57),(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4628,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1128 u118 118),Z5446,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2210,Z7489,Z2210,Z2210⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z322 71),(R Z4832 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1385,(R Z5572 u93 93),Z1385,Z1385⟩,Z2461,Z3524⟩,⟨⟨Z625,(R Z5230 u93 93),Z625,Z625⟩,⟨(R u65 Z1698 65),Z5700,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2652,Z3733⟩,⟨⟨(R u65 Z854 65),(R (R Z5334 u90 90) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1902 102),(R Z6310 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u127 Z2862 127),(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4768 u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),Z5481,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,Z7551,Z2255,Z2255⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z362 71),(R (R Z4868 u76 76) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1469 u30 30),Z5612,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2530,Z3589⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5252,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u102 Z1749 102),Z5774,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u20 Z2676 20),Z3778⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5356 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z6562 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2942 57),(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z4787 u76 76) u90 90),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u120 Z1224 120),(R Z5513 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7671,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3373⟩,⟨⟨(R u65 Z428 65),(R Z4896 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u127 Z1588 127),Z5636,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2582,Z3632⟩,⟨⟨(R u71 Z742 71),Z5285,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5805 u107 107),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R Z2716 u84 84),Z3830⟩,⟨⟨(R u20 Z983 20),(R (R Z5386 u90 90) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6897,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u121 Z2963 121),Z4351⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4809 u76 76),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1341,(R Z5545 u93 93),Z1341,Z1341⟩,(R (R Z2345 u110 110) u125 125),Z3445⟩,⟨⟨Z515,Z5210,Z515,Z515⟩,⟨Z1649,(R Z5675 u107 107),Z1649,Z1649⟩,Z2626,Z3689⟩,⟨⟨(R u78 Z798 78),(R Z5314 u90 90),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1847,Z5845,Z1847,Z1847⟩,(R u62 Z2781 62),Z3873⟩,⟨⟨Z1079,(R Z5413 u90 90),Z1079,Z1079⟩,⟨Z2154,(R Z7133 u28 28),Z2154,Z2154⟩,(R u127 (R u121 Z3045 121) 127),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),Z5452,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2243,Z7505,Z2243,Z2243⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z330 71),(R Z4841 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,(R Z5582 u93 93),Z1390,Z1390⟩,(R Z2477 u64 64),Z3531⟩,⟨⟨(R Z651 u93 93),Z5237,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5755 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2660,Z3739⟩,⟨⟨Z869,(R Z5340 u90 90),Z869,Z869⟩,⟨(R u102 Z1957 102),Z6374,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z2868 127),Z4215⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4772 u76 76),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1174 71),Z5488,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R Z7588 u28 28),Z2259,Z2259⟩,Z3319⟩,⟨⟨(R u71 Z368 71),(R (R Z4872 u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1541 126),(R Z5618 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2542 121),Z3595⟩,⟨⟨(R u7 Z710 7),(R Z5268 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1755 102),Z5781,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u20 Z2686 20),Z3784⟩,⟨⟨(R u20 Z921 20),(R Z5361 u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1996 7),Z6885,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2946 57),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R Z4792 u76 76) u90 90),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u57 Z1239 57),(R Z5519 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,(R Z7750 u28 28),Z2313,Z2313⟩,Z3384⟩,⟨⟨Z440,(R Z5195 u90 90),Z440,Z440⟩,⟨(R Z1600 u93 93),Z5643,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2589,Z3642⟩,⟨⟨(R u71 Z749 71),Z5290,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5818,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2741,Z3840⟩,⟨⟨Z1023,(R Z5392 u90 90),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z6905,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z4816 u76 76) u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1359,(R (R Z5552 u93 93) u107 107),Z1359,Z1359⟩,(R u62 Z2360 62),Z3471⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5215,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1657 u128 128),Z5681,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2635,Z3696⟩,⟨⟨(R Z809 u76 76),(R Z5319 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1858,Z5864,Z1858,Z1858⟩,(R Z2848 u56 56),Z3877⟩,⟨⟨(R Z1100 u30 30),(R Z5423 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2161,(R Z7253 u28 28),Z2161,Z2161⟩,(R u127 (R u121 Z3057 121) 127),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),Z5467,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2247,Z7520,Z2247,Z2247⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z334,(R Z4845 u76 76),Z334,Z334⟩,⟨Z1427,Z5592,Z1427,Z1427⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z3564⟩,⟨⟨(R u78 Z686 78),Z5241,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1726,Z5762,Z1726,Z1726⟩,Z2664,Z3759⟩,⟨⟨(R u20 Z879 20),(R Z5345 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z6411 u28 28),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),Z4235⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4777 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1193 20),Z5495,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2279,(R (R Z7592 u28 28) u104 104),Z2279,Z2279⟩,Z3324⟩,⟨⟨(R u1 Z396 1),(R Z4878 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1554,Z5625,Z1554,Z1554⟩,(R u121 Z2550 121),Z3612⟩,⟨⟨(R u7 Z719 7),Z5272,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R Z5791 u107 107),Z1765,Z1765⟩,Z2695,Z3799⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5376 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2019 71),Z6889,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2951 121),(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4797 u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5525 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,Z7827,Z2320,Z2320⟩,Z3390⟩,⟨⟨(R Z461 u14 14),(R Z5200 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5664,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2610,Z3649⟩,⟨⟨Z775,Z5296,Z775,Z775⟩,⟨Z1823,Z5824,Z1823,Z1823⟩,Z2758,Z3859⟩,⟨⟨Z1056,(R Z5398 u90 90),Z1056,Z1056⟩,⟨(R u121 Z2119 121),(R Z6949 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4820 u76 76) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1368,(R Z5560 u93 93),Z1368,Z1368⟩,(R Z2425 u63 63),Z3503⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5220,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u1 Z1666 1),Z5687,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2642,Z3712⟩,⟨⟨(R u1 Z823 1),(R Z5323 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1865 u104 104),(R Z6062 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u120 Z2852 120),(R Z3983 u76 76)⟩,⟨⟨Z1104,(R Z5429 u93 93),Z1104,Z1104⟩,⟨(R Z2185 u110 110),Z7295,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R Z3093 u28 28) u64 64),Z4564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25618 ok25618)
