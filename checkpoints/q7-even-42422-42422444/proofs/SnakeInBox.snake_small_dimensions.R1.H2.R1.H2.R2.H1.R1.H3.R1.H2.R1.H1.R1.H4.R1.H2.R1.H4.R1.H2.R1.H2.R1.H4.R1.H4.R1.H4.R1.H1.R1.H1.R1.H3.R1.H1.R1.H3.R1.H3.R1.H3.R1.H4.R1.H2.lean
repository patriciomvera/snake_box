import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s40746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 57349) (lf 57349)) (node (lf 6375612447) (lf 1144050656337707052) (lf 6375612447) (lf 6375612447)) (node (lf 102816351084699) (lf 7674566185375712411656) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564253847) (lf 7305793446681575456800) (lf 14564253847) (lf 14564253847))) (node (node (lf 1187977) (lf 3211591) (lf 1187977) (lf 1187977)) (node (lf 125906229502117) (lf 8486529194683838267446) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342723) (lf 7969660049559096819724) (lf 112713432342723) (lf 112713432342723)) (node (lf 6376071249) (lf 882806693846089776) (lf 6376071249) (lf 6376071249))) (node (node (lf 5436088337) (lf 954873081494143048) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 1117009269242888264) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 7674566191972782178324) (lf 50033081294923) (lf 50033081294923)) (lf 16175128777)) (node (node (lf 10134659209) (lf 9371846795140289593372) (lf 10134659209) (lf 10134659209)) (node (lf 3557187603) (lf 9372026973210245202010) (lf 3557187603) (lf 3557187603)) (node (lf 14966972615) (lf 882806692101259286) (lf 14966972615) (lf 14966972615)) (lf 9372026984762365821102))) (node (node (node (lf 1597573) (lf 3195157) (lf 1597573) (lf 1597573)) (node (lf 4362346527) (lf 9371846808334429126708) (lf 4362346527) (lf 4362346527)) (node (lf 17114259631) (lf 828755799051681800) (lf 17114259631) (lf 17114259631)) (node (lf 189121973354568) (lf 828753601907441700) (lf 189121973354568) (lf 189121973354568))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 8634031091878768312378) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 7453178237092054122508) (lf 1630279) (lf 1630279)) (node (lf 7181459523) (lf 8781587024572645507120) (lf 7181459523) (lf 7181459523))) (node (node (lf 5570207763) (lf 1035947767908483083) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 8855491107652069310536) (lf 1433647) (lf 1433647)) (node (lf 129207314784459) (lf 7453277320681902964756) (lf 129207314784459) (lf 129207314784459)) (lf 61030076801099)) (node (node (lf 14564139169) (lf 8634103132980131954716) (lf 14564139169) (lf 14564139169)) (node (lf 3557179412) (lf 1144050660901109872) (lf 3557179412) (lf 3557179412)) (node (lf 101553901283135817486237712) (lf 6272613645666841002010) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 974899))) (node (node (node (lf 1409392645) (lf 3326235) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 1117012566435643444) (lf 2886000675) (lf 2886000675)) (node (lf 106115221553312) (lf 7305793433487435923464) (lf 106115221553312) (lf 106115221553312)) (node (lf 14967070931) (lf 7969903257133114802212) (lf 14967070931) (lf 14967070931))) (node (node (lf 647185) (lf 16644104203) (lf 647185) (lf 647185)) (node (lf 1351817) (lf 1144050657277231162) (lf 1351817) (lf 1351817)) (node (lf 1646665) (lf 7453232280287582666764) (lf 1646665) (lf 1646665)) (node (lf 6778552356) (lf 999913478834339920) (lf 6778552356) (lf 6778552356))) (node (node (lf 46732801122323) (lf 136355549077616) (lf 46732801122323) (lf 46732801122323)) (node (lf 1958063) (lf 1144050658485190732) (lf 1958063) (lf 1958063)) (node (lf 43985633099788) (lf 7969885233938512265236) (lf 43985633099788) (lf 43985633099788)) (lf 62129856929895)) (node (node (lf 102815008792731) (lf 8633886968994110799916) (lf 102815008792731) (lf 102815008792731)) (node (lf 16577405111) (lf 6493920521460625080328) (lf 16577405111) (lf 16577405111)) (node (lf 5704933395) (lf 7305793443383040573466) (lf 5704933395) (lf 5704933395)) (lf 17114800375))) (node (node (node (lf 73735) (lf 3260715) (lf 73735) (lf 73735)) (node (lf 55528894275589) (lf 1144050656874577972) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613893) (lf 8191291192222633558024) (lf 1613893) (lf 1613893)) (node (lf 119860996178076) (lf 7969876236634862157862) (lf 119860996178076) (lf 119860996178076))) (node (node (lf 1302663) (lf 136351521865739) (lf 1302663) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 8855491103254022799424) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027399367) (lf 8781587004781436207116) (lf 14027399367) (lf 14027399367)) (lf 16040911047)) (node (node (lf 14295670933) (lf 8486313007608072929308) (lf 14295670933) (lf 14295670933)) (node (lf 132504104607919) (lf 9371999948313946046548) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465223) (lf 7305649325995941199894) (lf 5436465223) (lf 5436465223)) (lf 132507192090855)) (node (node (lf 17594132414476) (lf 1117004869317263404) (lf 17594132414476) (lf 17594132414476)) (node (lf 1515701) (lf 7969669054559328321544) (lf 1515701) (lf 1515701)) (node (lf 48384216547396) (lf 7305658338692754096160) (lf 48384216547396) (lf 48384216547396)) (lf 17114783983)))) (node (node (node (node (lf 548869) (lf 3195149) (lf 548869) (lf 548869)) (node (lf 10805829787) (lf 8633913994989921583156) (lf 10805829787) (lf 10805829787)) (node (lf 12953542815) (lf 828752500516749320) (lf 12953542815) (lf 12953542815)) (node (lf 14161600663) (lf 7453376406470775062560) (lf 14161600663) (lf 14161600663))) (node (node (lf 221195) (lf 3342663) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 1117021362663014454) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 6124994649384040972300) (lf 112713432342661) (lf 112713432342661)) (node (lf 6308954192) (lf 972878686393663536) (lf 6308954192) (lf 6308954192))) (node (node (lf 11879456909) (lf 136352864206855) (lf 11879456909) (lf 11879456909)) (node (lf 26391299309580) (lf 8634058121173113978952) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829174300739) (lf 828753600833699860) (lf 58829174300739) (lf 58829174300739)) (lf 1892553)) (node (node (lf 12416458903) (lf 1117004868243521564) (lf 12416458903) (lf 12416458903)) (node (lf 12282405043) (lf 9371981942711529554020) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 972878684648833046) (lf 1712209) (lf 1712209)) (lf 62129856716849))) (node (node (node (lf 1204363) (lf 3326229) (lf 1204363) (lf 1204363)) (node (lf 10625612834976808796176) (lf 1117004869854134324) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1144019870952112286) (lf 828759097586614280) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 16711885001) (lf 7305703376888051138596) (lf 16711885001) (lf 16711885001))) (node (node (lf 95118293082253) (lf 3342687) (lf 95118293082253) (lf 95118293082253)) (node (lf 11208532105) (lf 8855419042361449857082) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 6272613637970259607564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 972885284000301124) (lf 15369789603) (lf 15369789603))) (node (node (lf 10403094675) (lf 136354072715354) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 9372026963314640552008) (lf 3154468903) (lf 3154468903)) (node (lf 129207314768067) (lf 891813891221798932) (lf 129207314768067) (lf 129207314768067)) (lf 60480320782378)) (node (node (lf 972878685320429716) (lf 8634112140179386712092) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 101167217918116) (lf 5903588682303826657288) (lf 101167217918116) (lf 101167217918116)) (node (lf 114912724066449) (lf 7674566195271317061658) (lf 114912724066449) (lf 114912724066449)) (lf 64877763379250))) (node (node (node (lf 4630683653) (lf 3195173) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 8855464075059188760628) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 8191237149027105013768) (lf 5033746499) (lf 5033746499)) (node (lf 14698504347) (lf 828755801064947750) (lf 14698504347) (lf 14698504347))) (node (node (lf 385055) (lf 136349911056391) (lf 385055) (lf 385055)) (node (lf 1515657) (lf 1117002671636152384) (lf 1515657) (lf 1515657)) (node (lf 48933703852103) (lf 7453277316283856453644) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 7969885260326791331908) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182981046450943836164) (lf 139654620831870) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737416605713) (lf 9371927890719907987540) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432139) (lf 8191264177221939052564) (lf 14027432139) (lf 14027432139)) (lf 62129856897103)) (node (node (lf 120409073868947) (lf 1116992774689177644) (lf 120409073868947) (lf 120409073868947)) (node (lf 16577388695) (lf 7453151213295266594824) (lf 16577388695) (lf 16577388695)) (node (lf 14295916739) (lf 7969903251635556663322) (lf 14295916739) (lf 14295916739)) (lf 2089207))) (node (node (node (lf 1122439) (lf 3211569) (lf 1122439) (lf 1122439)) (node (lf 11611185315) (lf 8043681236124437119030) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150531) (lf 5534689831825006821388) (lf 55530505150531) (lf 55530505150531)) (node (lf 6376087583) (lf 7674755353052736733222) (lf 6376087583) (lf 6376087583))) (node (node (lf 1695903) (lf 900822189384204346) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 7822338331533634011208) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490512009) (lf 7674521155976508391444) (lf 13490512009) (lf 13490512009)) (lf 131407143526599)) (node (node (lf 1237015) (lf 9371756723147742019612) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 8486529214475047567450) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 828753600967917590) (lf 6375989323) (lf 6375989323)) (lf 140203907735783)) (node (node (lf 88521223397517) (lf 9371900847131911159852) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 7305604282303086018568) (lf 16711688377) (lf 16711688377)) (node (lf 14564368581) (lf 7453250305681208459296) (lf 14564368581) (lf 14564368581)) (lf 3162371)))) (node (node (node (node (lf 286739) (lf 3326221) (lf 286739) (lf 286739)) (node (lf 10671579287) (lf 8633941016587685855284) (lf 10671579287) (lf 10671579287)) (node (lf 17114341559) (lf 7969732104954111623176) (lf 17114341559) (lf 17114341559)) (node (lf 1108007568621060294) (lf 7674755349754201849888) (lf 1108007568621060294) (lf 1108007568621060294))) (node (node (lf 1269899) (lf 3293515) (lf 1269899) (lf 1269899)) (node (lf 10847144907794593103878) (lf 7527172404258653405242) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311429) (lf 7674521151578461880332) (lf 125907840311429) (lf 125907840311429)) (node (lf 5906235424) (lf 7453376415266868084784) (lf 5906235424) (lf 5906235424))) (node (node (lf 14026940553) (lf 136353132675079) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 8634103157169387765832) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291179273090748661770) (lf 7674593213570546450452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2040037)) (node (node (lf 14564139159) (lf 8634031075386093895708) (lf 14564139159) (lf 14564139159)) (node (lf 12550856883) (lf 1117024664284954724) (lf 12550856883) (lf 12550856883)) (node (lf 7583965263) (lf 7969876227838769135638) (lf 7583965263) (lf 7583965263)) (lf 7583957040))) (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 12953329821) (lf 8486457135990288580660) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 7674638242969750470664) (lf 1581121) (lf 1581121)) (node (lf 16711885013) (lf 936849888569327652) (lf 16711885013) (lf 16711885013))) (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450151) (lf 1117018064396517434) (lf 1450151) (lf 1450151)) (node (lf 113812943986883) (lf 7305631306099873546252) (lf 113812943986883) (lf 113812943986883)) (node (lf 15772442819) (lf 972886383511928902) (lf 15772442819) (lf 15772442819))) (node (node (lf 12013723795) (lf 136354877988966) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 1117012568046256204) (lf 11879702695) (lf 11879702695)) (node (lf 8634058123378647646346) (lf 1071957876316946452) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 131407411962027)) (node (node (lf 1269787) (lf 8855491083462813499420) (lf 1269787) (lf 1269787)) (node (lf 101167217803412) (lf 7231754255613330292744) (lf 101167217803412) (lf 101167217803412)) (node (lf 941365585509941392) (lf 7453232287984164061210) (lf 941365585509941392) (lf 941365585509941392)) (lf 1859795))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 8855473082258443518004) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 7969885227341442498568) (lf 14161584323) (lf 14161584323)) (node (lf 120410684874907) (lf 882806693175001126) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1187979) (lf 837764098019508268) (lf 1187979) (lf 1187979)) (node (lf 32438747504683) (lf 8634031095177303195712) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120437257) (lf 936849886958714892) (lf 44535120437257) (lf 44535120437257)) (node (lf 65428391780423) (lf 7969930297422576746566) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 14295408787) (lf 7527046286976412385308) (lf 14295408787) (lf 14295408787)) (node (lf 11216124835161333678124) (lf 1117018066141347924) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 13758980237) (lf 7231817313704694988822) (lf 13758980237) (lf 13758980237)) (lf 61030076833839)) (node (node (lf 8043618171440365453450) (lf 7527172396562072010796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416639157) (lf 5682272789415183171592) (lf 12416639157) (lf 12416639157)) (node (lf 1728659) (lf 6272631663363885400096) (lf 1728659) (lf 1728659)) (lf 2023607))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 9371846809433940754486) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336097181701) (lf 6124985642184786214924) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070927) (lf 7453277332776530870314) (lf 14967070927) (lf 14967070927))) (node (node (lf 1140957193) (lf 136351924568071) (lf 1140957193) (lf 1140957193)) (node (lf 129205167022243) (lf 8633995070778330677320) (lf 129205167022243) (lf 129205167022243)) (node (lf 14564270277) (lf 828747003763834900) (lf 14564270277) (lf 14564270277)) (lf 131407143297191)) (node (node (lf 1252030385236402182) (lf 8633913981795782049820) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 16174817457) (lf 9371972930014716657754) (lf 16174817457) (lf 16174817457)) (node (lf 7449862223) (lf 7674593214670058078230) (lf 7449862223) (lf 7449862223)) (lf 131407411994831)) (node (node (lf 88521223348365) (lf 9371927868729675431980) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 6051252706886319079432) (lf 32439015923739) (lf 32439015923739)) (node (lf 972894631594852500) (lf 7453277327278972731424) (lf 972894631594852500) (lf 972894631594852500)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 1106053) (lf 1106053)) (node (lf 14966579351) (lf 8412616116499787612212) (lf 14966579351) (lf 14966579351)) (node (lf 12550856863) (lf 7453232278088559411208) (lf 12550856863) (lf 12550856863)) (node (lf 1108007568620961942) (lf 7969930276531855818784) (lf 1108007568620961942) (lf 1108007568620961942))) (node (node (lf 42334217707533) (lf 3244369) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282290339) (lf 8633977048683239768122) (lf 12282290339) (lf 12282290339)) (node (lf 8412634141899923931268) (lf 6051225687487578062860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778806339) (lf 7969903263730184568880) (lf 6778806339) (lf 6778806339))) (node (node (lf 7674638256168252833928) (lf 136353669611527) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634470564) (lf 8634112164368642523208) (lf 96768634470564) (lf 96768634470564)) (node (lf 120410416455883) (lf 7453250299084138692628) (lf 120410416455883) (lf 120410416455883)) (lf 1974473)) (node (node (lf 14563844233) (lf 8855419025868775440412) (lf 14563844233) (lf 14563844233)) (node (lf 12550824083) (lf 1117024664419172454) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418129) (lf 7674755344256643710998) (lf 62127843418129) (lf 62127843418129)) (lf 16174948529))) (node (node (node (lf 872488965) (lf 3195163) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 8412697181293080428596) (lf 1335331) (lf 1335331)) (node (lf 4362469408) (lf 909828288926007304) (lf 4362469408) (lf 4362469408)) (node (lf 51683154083914) (lf 7674728330355460833316) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 7527046286980976582794) (lf 85771235328007) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879620745) (lf 1117021362931449914) (lf 11879620745) (lf 11879620745)) (node (lf 13893165251) (lf 828752500785184780) (lf 13893165251) (lf 13893165251)) (node (lf 55531981545509) (lf 972888582535184458) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7748434236364146507923) (lf 136355146186759) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433771) (lf 8634112166567665778764) (lf 1433771) (lf 1433771)) (node (lf 44535388921869) (lf 8191237155624174780436) (lf 44535388921869) (lf 44535388921869)) (lf 130857655943338)) (node (node (lf 50031738707987) (lf 9372026939125384740892) (lf 50031738707987) (lf 50031738707987)) (node (lf 64874877435926) (lf 7969624018563054534664) (lf 64874877435926) (lf 64874877435926)) (node (lf 1080978823225868432) (lf 7453277323980437848090) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2023543))) (node (node (node (lf 11074183301) (lf 3326247) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404707) (lf 1117021362528796724) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235342531) (lf 7969903241739952013320) (lf 15235342531) (lf 15235342531)) (node (lf 1794205) (lf 972878685722574886) (lf 1794205) (lf 1794205))) (node (node (lf 1695889) (lf 136350985707564) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 8855464081656258527296) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455614661) (lf 7453367388276404027404) (lf 114912455614661) (lf 114912455614661)) (node (lf 495452590436827174) (lf 8781623070961850581072) (lf 495452590436827174) (lf 495452590436827174))) (node (node (lf 12147990677) (lf 1116987276057215004) (lf 12147990677) (lf 12147990677)) (node (lf 106114751783085) (lf 1117019165652992084) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758931085) (lf 7231844335302459260950) (lf 13758931085) (lf 13758931085)) (lf 69826438291503)) (node (node (lf 18143888236557) (lf 8633977040986658373676) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 7231799291609604079624) (lf 16711622839) (lf 16711622839)) (node (lf 48933972369477) (lf 7453223284083444187168) (lf 48933972369477) (lf 48933972369477)) (lf 8523792494))) (node (node (node (lf 1188989884648439812) (lf 3260741) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15369347237) (lf 8486457137089800208438) (lf 15369347237) (lf 15369347237)) (node (lf 55530505150469) (lf 7231790286609372577804) (lf 55530505150469) (lf 55530505150469)) (node (lf 140202699612319) (lf 936849888971980842) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 2214731785) (lf 136352327270411) (lf 2214731785) (lf 2214731785)) (node (lf 8633913990596238000266) (lf 8412670170690432434248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013001) (lf 7674539170375017906196) (lf 119311039013001) (lf 119311039013001)) (lf 16711999717)) (node (node (lf 1499287) (lf 8412616103305648078876) (lf 1499287) (lf 1499287)) (node (lf 1466419) (lf 8855491117547673960538) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 7231916392896497319958) (lf 16040730831) (lf 16040730831)) (lf 140203773452495)) (node (node (lf 720662262378037388) (lf 1117019162968637484) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32438948806682) (lf 828750301493461000) (lf 32438948806682) (lf 32438948806682)) (node (lf 14967054535) (lf 909828290536620064) (lf 14967054535) (lf 14967054535)) (lf 3326211))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 90117) (lf 90117)) (node (lf 2080595991) (lf 1116992775226048564) (lf 2080595991) (lf 2080595991)) (node (lf 102816283967642) (lf 7969714090555602108424) (lf 102816283967642) (lf 102816283967642)) (node (lf 16577667223) (lf 7674728328156437577760) (lf 16577667223) (lf 16577667223))) (node (node (lf 13490069641) (lf 3227975) (lf 13490069641) (lf 13490069641)) (node (lf 125905692565637) (lf 8634103147273783115830) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853827) (lf 8191020978444014092300) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376071201) (lf 891813893100847152) (lf 6376071201) (lf 6376071201))) (node (node (lf 5436219409) (lf 1026930672914726919) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 9371900862525073948744) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829174317131) (lf 7305649324896429572116) (lf 58829174317131) (lf 58829174317131)) (lf 1974503)) (node (node (lf 12416376981) (lf 8412634117704157593628) (lf 12416376981) (lf 12416376981)) (node (lf 3959873587) (lf 1144050659424714842) (lf 3959873587) (lf 3959873587)) (node (lf 16040714439) (lf 891813891356016662) (lf 16040714439) (lf 16040714439)) (lf 9372026984762097385646))) (node (node (node (lf 1204359) (lf 3227925) (lf 1204359) (lf 1204359)) (node (lf 35736342732817) (lf 8412634130898297126964) (lf 35736342732817) (lf 35736342732817)) (node (lf 17114259615) (lf 7305676339897124077576) (lf 17114259615) (lf 17114259615)) (node (lf 14564368585) (lf 7453232293481722200100) (lf 14564368585) (lf 14564368585))) (node (node (lf 81000834017453136398098442) (lf 3211615) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8486322024707295297670) (lf 1117009268303364154) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56629748359235) (lf 7674539165976971395084) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504023779) (lf 891820490707484740) (lf 15504023779) (lf 15504023779))) (node (node (lf 1812127763) (lf 136354072313863) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 1117021363870974024) (lf 3288719403) (lf 3288719403)) (node (lf 120410416439491) (lf 7674638249566820237332) (lf 120410416439491) (lf 120410416439491)) (lf 61030076604459)) (node (node (lf 14564139145) (lf 8855464061865049227292) (lf 14564139145) (lf 14564139145)) (node (lf 29140413874196) (lf 5460866824533992112136) (lf 29140413874196) (lf 29140413874196)) (node (lf 114912858317001) (lf 828750302701420570) (lf 114912858317001) (lf 114912858317001)) (lf 811091))) (node (node (node (lf 2483134469) (lf 3178785) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 9371927873127721943092) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 7453367386077380771848) (lf 1597507) (lf 1597507)) (node (lf 14967070923) (lf 8191264186018032074788) (lf 14967070923) (lf 14967070923))) (node (node (lf 253963) (lf 954848891969896476) (lf 253963) (lf 253963)) (node (lf 12416589961) (lf 7822320312737077985344) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453701) (lf 7453250294686092181516) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789637) (lf 1071971072872398928) (lf 15369789637) (lf 15369789637))) (node (node (lf 46732801187861) (lf 136355548889099) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 8634058127770183745620) (lf 1450033) (lf 1450033)) (node (lf 42336164282380) (lf 8781541973183208931348) (lf 42336164282380) (lf 42336164282380)) (lf 69826572574827)) (node (node (lf 102814874558611) (lf 1116991675177533484) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107859607) (lf 828743704423596040) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586627) (lf 7453367395972985421850) (lf 6107586627) (lf 6107586627)) (lf 2040055))) (node (node (node (lf 188423) (lf 3309867) (lf 188423) (lf 188423)) (node (lf 10773132750418740527108) (lf 1116994974383554614) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336097181763) (lf 8781587002582412951560) (lf 42336097181763) (lf 42336097181763)) (node (lf 1826911) (lf 7453376409769309945894) (lf 1826911) (lf 1826911))) (node (node (lf 1433735) (lf 136351522578484) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 1117021363334103104) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614601) (lf 7231799298206673846292) (lf 114912455614601) (lf 114912455614601)) (lf 16040911015)) (node (node (lf 99516339626117) (lf 8633886960198017777692) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460909) (lf 1117024663211212884) (lf 12953460909) (lf 12953460909)) (node (lf 6376005711) (lf 7453223278585886048278) (lf 6376005711) (lf 6376005711)) (lf 140203907735787)) (node (node (lf 15944663597068) (lf 8486457131592242069548) (lf 15944663597068) (lf 15944663597068)) (node (lf 16711622837) (lf 5903651732698609958920) (lf 16711622837) (lf 16711622837)) (node (lf 48384216547348) (lf 7453232291282698944544) (lf 48384216547348) (lf 48384216547348)) (lf 17114783967)))) (node (node (node (node (lf 155659) (lf 3244301) (lf 155659) (lf 155659)) (node (lf 10805829783) (lf 1116994974249336884) (lf 10805829783) (lf 10805829783)) (node (lf 17114341563) (lf 7305649318299359805448) (lf 17114341563) (lf 17114341563)) (node (lf 14966907031) (lf 7674737335355692335136) (lf 14966907031) (lf 14966907031))) (node (node (lf 352267) (lf 3162443) (lf 352267) (lf 352267)) (node (lf 30239724199971) (lf 1117024661197946934) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377215173) (lf 7231799293808627335180) (lf 125908377215173) (lf 125908377215173)) (node (lf 6308954144) (lf 7305793455477668479024) (lf 6308954144) (lf 6308954144))) (node (node (lf 14026940557) (lf 136352864723016) (lf 14026940557) (lf 14026940557)) (node (lf 24741830492172) (lf 1117012567777820744) (lf 24741830492172) (lf 24741830492172)) (node (lf 58829979639883) (lf 7231871355800711905300) (lf 58829979639883) (lf 58829979639883)) (lf 16712081637)) (node (node (lf 14563942551) (lf 9371864809538799108124) (lf 14563942551) (lf 14563942551)) (node (lf 12550840499) (lf 8855491123045232099428) (lf 12550840499) (lf 12550840499)) (node (lf 5436465229) (lf 7305793441184017317910) (lf 5436465229) (lf 5436465229)) (lf 7584202832))) (node (node (node (lf 1335435) (lf 3162391) (lf 1335435) (lf 1335435)) (node (lf 10805829789) (lf 9371864822732938641460) (lf 10805829789) (lf 10805829789)) (node (lf 1144019870952046750) (lf 7231916385199915925512) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 1777865) (lf 7453277329477995986980) (lf 1777865) (lf 1777865))) (node (node (lf 112711552868493) (lf 3162479) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368229) (lf 1117012566838296634) (lf 1368229) (lf 1368229)) (node (lf 12027736542807803314182) (lf 6493974566855176880140) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15772475619) (lf 1071964475802632260) (lf 15772475619) (lf 15772475619))) (node (node (lf 12013707411) (lf 136354743771236) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 1144050658216755272) (lf 7449468971) (lf 7449468971)) (node (lf 8043708269824413548682) (lf 909828289731313684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 58830449360938)) (node (node (lf 972878684649324680) (lf 8855473069064303984668) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101167217918100) (lf 6124949611188743929864) (lf 101167217918100) (lf 101167217918100)) (node (lf 132505178579089) (lf 7305649328194964455450) (lf 132505178579089) (lf 132505178579089)) (lf 2023651))) (node (node (node (lf 4630814725) (lf 3227941) (lf 4630814725) (lf 4630814725)) (node (lf 12013854883) (lf 1117018063993864244) (lf 12013854883) (lf 12013854883)) (node (lf 5570650179) (lf 8781532959386884407304) (lf 5570650179) (lf 5570650179)) (node (lf 122610245066955) (lf 7453250308979743342630) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 647199) (lf 136349911932956) (lf 647199) (lf 647199)) (node (lf 828759099600830600) (lf 9371846814931498893376) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 882806691430170636) (lf 44535120453641) (lf 44535120453641)) (node (lf 125909249589412) (lf 7969930296323065118788) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 10182981059645083369476) (lf 139654620758027) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 62126769446957) (lf 8486529211176512684116) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082829) (lf 7969930269934786052116) (lf 114912724082829) (lf 114912724082829)) (lf 62129856897071)) (node (node (lf 6862900449933387776138) (lf 1116994973712465964) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076626847213796245654) (lf 7674512142180183867400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916691) (lf 8191264180520473935898) (lf 14295916691) (lf 14295916691)) (lf 17114783927))) (node (node (node (lf 1237127) (lf 3244337) (lf 1237127) (lf 1237127)) (node (lf 12148056227) (lf 8412616117599299239990) (lf 12148056227) (lf 12148056227)) (node (lf 55531042021443) (lf 5682263784414951669772) (lf 55531042021443) (lf 55531042021443)) (node (lf 8523604047) (lf 7969903258232626429990) (lf 8523604047) (lf 8523604047))) (node (node (lf 1695919) (lf 1035930175722176523) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 8043699260418551283784) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311039013061) (lf 7969669061156398088212) (lf 119311039013061) (lf 119311039013061)) (lf 131407143526567)) (node (node (lf 10256632915856606773254) (lf 7527091322972686172188) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607917) (lf 8634103167064992415834) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731147) (lf 7231871356900223533078) (lf 7449731147) (lf 7449731147)) (lf 140203907735759)) (node (node (lf 10805813403) (lf 8486484153190006341676) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 7453178234893030866952) (lf 16711688377) (lf 16711688377)) (node (lf 14564368533) (lf 7674611234566125731872) (lf 14564368533) (lf 14564368533)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 3162383) (lf 548883) (lf 548883)) (node (lf 1302683) (lf 1116998272784269364) (lf 1302683) (lf 1302683)) (node (lf 17114341551) (lf 828753600028393480) (lf 17114341551) (lf 17114341551)) (node (lf 999917878626533526) (lf 7969903254934091546656) (lf 999917878626533526) (lf 999917878626533526))) (node (node (lf 1400971) (lf 3342667) (lf 1400971) (lf 1400971)) (node (lf 10847144912192639614982) (lf 7822320309438543102010) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377182341) (lf 7969669056758351577100) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 7674737344151785357360) (lf 1859683) (lf 1859683))) (node (node (lf 11879587985) (lf 136353133158476) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 8855464086054305038408) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385855918090) (lf 8781397857995132813332) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1876169)) (node (node (lf 10805747849) (lf 1117009266290098204) (lf 10805747849) (lf 10805747849)) (node (lf 12282388643) (lf 9372026978707803340900) (lf 12282388643) (lf 12282388643)) (node (lf 5436448841) (lf 7674737329858134196246) (lf 5436448841) (lf 5436448841)) (lf 16175194321))) (node (node (node (lf 1597603) (lf 3293463) (lf 1597603) (lf 1597603)) (node (lf 106113677893777) (lf 8634031088580233429044) (lf 106113677893777) (lf 106113677893777)) (node (lf 532528) (lf 7969786148149640167432) (lf 532528) (lf 532528)) (node (lf 1794139) (lf 972878685588357156) (lf 1794139) (lf 1794139))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515687) (lf 9371972912422530613306) (lf 1515687) (lf 1515687)) (node (lf 13490512067) (lf 7453205258689818394636) (lf 13490512067) (lf 13490512067)) (node (lf 15772442787) (lf 999907981276201030) (lf 15772442787) (lf 15772442787))) (node (node (lf 14161207443) (lf 136354877718539) (lf 14161207443) (lf 14161207443)) (node (lf 1450159) (lf 9371927886321861476428) (lf 1450159) (lf 1450159)) (node (lf 8634058124478159274122) (lf 7305793440084505690132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131407411765419)) (node (node (lf 50029859676187) (lf 1117021360918183964) (lf 50029859676187) (lf 50029859676187)) (node (lf 1499191) (lf 7305541231908302716936) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 7453250302382673575962) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1859763))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1117019163505508404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 8191246156226359771144) (lf 15235326147) (lf 15235326147)) (node (lf 999919527894007962) (lf 891813892429758502) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1187975) (lf 136350984929287) (lf 1187975) (lf 1187975)) (node (lf 58826892337187) (lf 1117009268706017344) (lf 58826892337187) (lf 58826892337187)) (node (lf 48933166948361) (lf 972878683977744396) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 8191327255104513048646) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 99516339626131) (lf 7822194192156302082076) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914795126800) (lf 9371972926716181774420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027432133) (lf 7305604289999667413014) (lf 14027432133) (lf 14027432133)) (lf 69826438324303)) (node (node (lf 8043618172539877081226) (lf 7822320301741961707564) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526455) (lf 5903633718300100444168) (lf 12953526455) (lf 12953526455)) (node (lf 14698569923) (lf 6493992592248802672672) (lf 14698569923) (lf 14698569923)) (lf 136905708208312))) (node (node (node (lf 1188959098322862084) (lf 3178821) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125906229436579) (lf 8412634131997808754742) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 6272559594774731063308) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587355) (lf 882806693443436586) (lf 17114587355) (lf 17114587355))) (node (node (lf 2214731789) (lf 136351925231674) (lf 2214731789) (lf 2214731789)) (node (lf 6862972516324592599178) (lf 1117004871196311624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502109321) (lf 7231817312605183361044) (lf 119310502109321) (lf 119310502109321)) (lf 135805189808295)) (node (node (lf 12282159251) (lf 1116994972638724124) (lf 12282159251) (lf 12282159251)) (node (lf 16174686353) (lf 8855473103149164445786) (lf 16174686353) (lf 16174686353)) (node (lf 14027448523) (lf 7969741119849947774998) (lf 14027448523) (lf 14027448523)) (lf 131407411994799)) (node (node (lf 10805813397) (lf 8486529189186280128556) (lf 10805813397) (lf 10805813397)) (node (lf 3959832618) (lf 6125039683181291503624) (lf 3959832618) (lf 3959832618)) (node (lf 14967054547) (lf 7674638256163890004000) (lf 14967054547) (lf 14967054547)) (lf 3260675)))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 1138821) (lf 1138821)) (node (lf 1826975) (lf 8486403092794760036404) (lf 1826975) (lf 1826975)) (node (lf 17114292407) (lf 7674593206973476683784) (lf 17114292407) (lf 17114292407)) (node (lf 1108007568218308758) (lf 8191291205416773091360) (lf 1108007568218308758) (lf 1108007568218308758))) (node (node (lf 42334217805837) (lf 3293521) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282355879) (lf 1117002671233499194) (lf 12282355879) (lf 12282355879)) (node (lf 8412670170696942895236) (lf 6272586616372495335436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181492323) (lf 8191264192615101841456) (lf 7181492323) (lf 7181492323))) (node (node (lf 1204243) (lf 136353670029396) (lf 1204243) (lf 1204243)) (node (lf 96768634470540) (lf 8855473093253559795784) (lf 96768634470540) (lf 96768634470540)) (node (lf 129206509478091) (lf 7674611227969055965204) (lf 129206509478091) (lf 129206509478091)) (lf 2040009)) (node (node (lf 14564139157) (lf 1117012564825030684) (lf 14564139157) (lf 14564139157)) (node (lf 6863008549520194945170) (lf 1144050660230021222) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7583965257) (lf 7969930271034297679894) (lf 7583965257) (lf 7583965257)) (lf 132507124760752))) (node (node (node (lf 1409359877) (lf 3244315) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 8486484157588052852788) (lf 2617548835) (lf 2617548835)) (node (lf 12953526449) (lf 936849886690279432) (lf 12953526449) (lf 12953526449)) (node (lf 51683154083866) (lf 7674737337554715590692) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 7527046286980775231620) (lf 105562176487435) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450149) (lf 9371999934020294885434) (lf 1450149) (lf 1450149)) (node (lf 15503777987) (lf 7453223273088327909388) (lf 15503777987) (lf 15503777987)) (node (lf 6778798148) (lf 999910180299456586) (lf 6778798148) (lf 6778798148))) (node (node (lf 1220629) (lf 136355146424426) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 1117019165116121164) (lf 16040452267) (lf 16040452267)) (node (lf 42336231399437) (lf 8781532965983954173972) (lf 42336231399437) (lf 42336231399437)) (lf 129207784521898)) (node (node (lf 85231410240267290920763402) (lf 1144050655263965212) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639155) (lf 5534689829625983565832) (lf 12416639155) (lf 12416639155)) (node (lf 1728595) (lf 891813891624452122) (lf 1728595) (lf 1728595)) (lf 8523800679))) (node (node (node (lf 13221666949) (lf 3162411) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 9371999930721760002100) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 8191264170624869285896) (lf 14161633475) (lf 14161633475)) (node (lf 1745101) (lf 999900283486847014) (lf 1745101) (lf 1745101))) (node (node (lf 1302667) (lf 1035926877187244043) (lf 1302667) (lf 1302667)) (node (lf 90067113590792198824411146) (lf 1117018064799170624) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512069) (lf 7453376395475658784780) (lf 13490512069) (lf 13490512069)) (node (lf 16040911075) (lf 8781650092559614853200) (lf 16040911075) (lf 16040911075))) (node (node (lf 14295474325) (lf 7527082315773431414812) (lf 14295474325) (lf 14295474325)) (node (lf 132503030849709) (lf 9371981933915436531796) (lf 132503030849709) (lf 132503030849709)) (node (lf 936861435992506508) (lf 7305631311597431685142) (lf 936861435992506508) (lf 936861435992506508)) (lf 110620845065368920025317422)) (node (node (lf 15944730714125) (lf 1117002670293975084) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 7305586267904576503816) (lf 16711622839) (lf 16711622839)) (node (lf 48933972369429) (lf 7674584212968361459744) (lf 48933972369429) (lf 48933972369429)) (lf 8523792478))) (node (node (node (lf 1188989885118226438) (lf 3293509) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12148056197) (lf 8634031089679745056822) (lf 12148056197) (lf 12148056197)) (node (lf 97926090784102505085681668) (lf 7305577262904345001996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587343) (lf 7969885246033140170794) (lf 17114587343) (lf 17114587343))) (node (node (lf 3288473609) (lf 136352327884864) (lf 3288473609) (lf 3288473609)) (node (lf 8633913991695749628042) (lf 8486457146985404858440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027399305) (lf 6272613642368306118676) (lf 14027399305) (lf 14027399305)) (lf 15504023753)) (node (node (lf 12282159251) (lf 8486403079600620503068) (lf 12282159251) (lf 12282159251)) (node (lf 3691421747) (lf 1117021365078933594) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 7453277321781414592534) (lf 13893198023) (lf 13893198023)) (lf 9372026984762366017742)) (node (node (lf 1302559) (lf 1117021361991925804) (lf 1302559) (lf 1302559)) (node (lf 12550824107) (lf 7231844327605877866504) (lf 12550824107) (lf 12550824107)) (node (lf 16577716441) (lf 936849888300892192) (lf 16577716441) (lf 16577716441)) (lf 3178761))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 155653) (lf 155653)) (node (lf 6375596059) (lf 7822257255745224917044) (lf 6375596059) (lf 6375596059)) (node (lf 12953542839) (lf 8191075019440519381000) (lf 12953542839) (lf 12953542839)) (node (lf 14967005383) (lf 7969876233336327274528) (lf 14967005383) (lf 14967005383))) (node (node (lf 1646729) (lf 3260743) (lf 1646729) (lf 1646729)) (node (lf 125906229436549) (lf 1117018064128081974) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 8781316788803793485836) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376005665) (lf 909828291610361904) (lf 6376005665) (lf 6376005665))) (node (node (lf 9731940489) (lf 1026930672914726923) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 8412697192288196706376) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 7453223277486374420500) (lf 50032947060803) (lf 50032947060803)) (lf 16711999689)) (node (node (lf 14563860629) (lf 8486421093999130017820) (lf 14563860629) (lf 14563860629)) (node (lf 3691405347) (lf 8855473108646722584676) (lf 3691405347) (lf 3691405347)) (node (lf 16040845519) (lf 909828289865531414) (lf 16040845519) (lf 16040845519)) (lf 9372022478413690945710))) (node (node (node (lf 1335431) (lf 3277077) (lf 1335431) (lf 1335431)) (node (lf 4362346525) (lf 8486421107193269551156) (lf 4362346525) (lf 4362346525)) (node (lf 864793395251757214) (lf 7453250292487068925960) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 16711885013) (lf 7305676355290286866468) (lf 16711885013) (lf 16711885013))) (node (node (lf 81000834017453136196747268) (lf 3244383) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879637157) (lf 9371900854828492554298) (lf 11879637157) (lf 11879637157)) (node (lf 56630151028807) (lf 6051252709085342334988) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772459235) (lf 909834889216999492) (lf 15772459235) (lf 15772459235))) (node (node (lf 5570224147) (lf 136354072682586) (lf 5570224147) (lf 5570224147)) (node (lf 3288719399) (lf 9371999941716876279880) (lf 3288719399) (lf 3288719399)) (node (lf 129206509461699) (lf 8781442893991406600212) (lf 129206509461699) (lf 129206509461699)) (lf 60480320979018)) (node (node (lf 828750302433935496) (lf 1117018062383251484) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 3557064724) (lf 5534653800828964536328) (lf 3557064724) (lf 3557064724)) (node (lf 132505178595533) (lf 7305631313796454940698) (lf 132505178595533) (lf 132505178595533)) (lf 811059))) (node (node (node (lf 4630618117) (lf 3244321) (lf 4630618117) (lf 4630618117)) (node (lf 12013838499) (lf 8486529193584326639668) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 7674728314962298044424) (lf 4765294659) (lf 4765294659)) (node (lf 14967070875) (lf 7969930278730879074340) (lf 14967070875) (lf 14967070875))) (node (node (lf 385035) (lf 1026906486007955484) (lf 385035) (lf 385035)) (node (lf 1515697) (lf 8412616123096857378880) (lf 1515697) (lf 1515697)) (node (lf 48933166964805) (lf 828759097855049740) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789605) (lf 1071975470918910040) (lf 15369789605) (lf 15369789605))) (node (node (lf 46732801122309) (lf 136355549110384) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416622125) (lf 8855419056655101018196) (lf 35737416622125) (lf 35737416622125)) (node (lf 43985633050636) (lf 7674755343157132083220) (lf 43985633050636) (lf 43985633050636)) (lf 62129856929871)) (node (node (lf 120409073885339) (lf 8412535047308448284716) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282388647) (lf 7231790284410349322248) (lf 12282388647) (lf 12282388647)) (node (lf 6107586579) (lf 7969885237237047148570) (lf 6107586579) (lf 6107586579)) (lf 16712130743))) (node (node (node (lf 319495) (lf 3326251) (lf 319495) (lf 319495)) (node (lf 10773348923200854310916) (lf 1116998272918487094) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734143692867) (lf 8191327221019652587528) (lf 46734143692867) (lf 46734143692867)) (node (lf 6376087631) (lf 7674737338654227218470) (lf 6376087631) (lf 6376087631))) (node (node (lf 1695879) (lf 136351656763446) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 1117024661869035584) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564270279) (lf 7305586274501646270484) (lf 14564270279) (lf 14564270279)) (lf 16577781959)) (node (node (lf 117110136283269) (lf 8855247889082935050268) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686289) (lf 9372026969911710318676) (lf 11879686289) (lf 11879686289)) (node (lf 7449747535) (lf 7674584207470803320854) (lf 7449747535) (lf 7449747535)) (lf 132507192090831)) (node (node (lf 17594132365324) (lf 8634031084182186917932) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711622837) (lf 828747002958528520) (lf 16711622837) (lf 16711622837)) (node (lf 46734747664404) (lf 7674593220167616217120) (lf 46734747664404) (lf 46734747664404)) (lf 17114718431)))) (node (node (node (node (lf 286731) (lf 3260685) (lf 286731) (lf 286731)) (node (lf 1319071) (lf 7379562419573154644020) (lf 1319071) (lf 1319071)) (node (lf 12953510063) (lf 7453223270889304653832) (lf 12953510063) (lf 12953510063)) (node (lf 16577716375) (lf 7969885240535582031904) (lf 16577716375) (lf 16577716375))) (node (node (lf 614411) (lf 3195211) (lf 614411) (lf 614411)) (node (lf 56628540203047) (lf 1144050657008795702) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111478853765) (lf 7305586270103599759372) (lf 117111478853765) (lf 117111478853765)) (node (lf 6308888608) (lf 7453367408067613327408) (lf 6308888608) (lf 6308888608))) (node (node (lf 10805715081) (lf 136352864206859) (lf 10805715081) (lf 10805715081)) (node (lf 26391299260428) (lf 9371927884122838220872) (lf 26391299260428) (lf 26391299260428)) (node (lf 58829979607107) (lf 7305658332095684329492) (lf 58829979607107) (lf 58829979607107)) (lf 16175112393)) (node (node (lf 12416376969) (lf 8412670146501176623132) (lf 12416376969) (lf 12416376969)) (node (lf 12148170915) (lf 1117021365750022244) (lf 12148170915) (lf 12148170915)) (node (lf 5436465225) (lf 7453367393773962166294) (lf 5436465225) (lf 5436465225)) (lf 7584202800))) (node (node (node (lf 1597579) (lf 3211543) (lf 1597579) (lf 1597579)) (node (lf 12953329823) (lf 8043735278220454035508) (lf 12953329823) (lf 12953329823)) (node (lf 1144019870683611294) (lf 7305703361494888349704) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 2040025) (lf 891813892295540772) (lf 2040025) (lf 2040025))) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589991) (lf 8486529196882861523002) (lf 12416589991) (lf 12416589991)) (node (lf 12027736546106405347334) (lf 828750301761896460) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007363) (lf 909835988728627270) (lf 15504007363) (lf 15504007363))) (node (node (lf 14161191059) (lf 136354743484427) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 8634031101774372962380) (lf 7449468967) (lf 7449468967)) (node (lf 8634004080183119200394) (lf 936849887495585812) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 495454789460115498)) (node (node (lf 972878685320429704) (lf 1117019161894895644) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 828761849185206420) (lf 6493884492663606050824) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132505178546321) (lf 7453223280784909303834) (lf 132505178546321) (lf 132505178546321)) (lf 2023635))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 15235080355) (lf 9371972909123995729972) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 7453376393276635529224) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066907) (lf 828759099599880230) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 647215) (lf 136349911056395) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 1117004870659440704) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 891813890684928012) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 8191291225207982391364) (lf 1892455) (lf 1892455))) (node (node (lf 10537312403) (lf 139654620864638) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446929) (lf 8634103163766457532500) (lf 62126769446929) (lf 62126769446929)) (node (lf 13758980293) (lf 8781650059574266019860) (lf 13758980293) (lf 13758980293)) (lf 69826438324327)) (node (node (lf 8043492070650799079562) (lf 7379562415175108132908) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288719541) (lf 7969660047360073564168) (lf 106115288719541) (lf 106115288719541)) (node (lf 1794259) (lf 8781559990880253329434) (lf 1794259) (lf 1794259)) (lf 2023655))) (node (node (node (lf 1368199) (lf 3309873) (lf 1368199) (lf 1368199)) (node (lf 15369281699) (lf 8486403093894271664182) (lf 15369281699) (lf 15369281699)) (node (lf 46734412161093) (lf 5903624713299868942348) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 7969930279830390702118) (lf 8523603999) (lf 8523603999))) (node (node (lf 7600842271574581133446) (lf 1053944576715079738) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102816082649251) (lf 8412634141893413404744) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027399365) (lf 8191029990041315360788) (lf 14027399365) (lf 14027399365)) (lf 127008828350631)) (node (node (lf 1252017190627065862) (lf 8633895967397272535068) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 132503030833297) (lf 8855464095949909688410) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375989319) (lf 7305658333195195957270) (lf 6375989319) (lf 6375989319)) (lf 140203907735727)) (node (node (lf 86322065875085) (lf 8634058105779951190060) (lf 86322065875085) (lf 86322065875085)) (node (lf 2039993) (lf 7674539163777948139528) (lf 2039993) (lf 2039993)) (node (lf 119311307415701) (lf 828759099197227040) (lf 119311307415701) (lf 119311307415701)) (lf 3195139)))) (node (node (node (node (lf 548899) (lf 3211535) (lf 548899) (lf 548899)) (node (lf 14966579355) (lf 7527172400960118521908) (lf 14966579355) (lf 14966579355)) (node (lf 17114341535) (lf 7231871349203642138632) (lf 17114341535) (lf 17114341535)) (node (lf 1108007568621060246) (lf 8191264183819008819232) (lf 1108007568621060246) (lf 1108007568621060246))) (node (node (lf 1663115) (lf 3178833) (lf 1663115) (lf 1663115)) (node (lf 10847144912193109417990) (lf 8412616119798322495546) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670172896167502018) (lf 8781325796003048243212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040483) (lf 7969885249331675054128) (lf 6913040483) (lf 6913040483))) (node (node (lf 14027071633) (lf 136353133191244) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 1117018065336041544) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 7231889370199221420052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712081609)) (node (node (lf 12416458901) (lf 9371900838335818137628) (lf 12416458901) (lf 12416458901)) (node (lf 12282388627) (lf 1144050660095803492) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 7969885235038023893014) (lf 62127843418185) (lf 62127843418185)) (lf 16175194289))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 1117009267900710964) (lf 12953329809) (lf 12953329809)) (node (lf 532512) (lf 882806691161735176) (lf 532512) (lf 532512)) (node (lf 52232909840411) (lf 1071957877390688292) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1368201) (lf 8855473085556978401338) (lf 1368201) (lf 1368201)) (node (lf 13893181639) (lf 7674566187574735667212) (lf 13893181639) (lf 13893181639)) (node (lf 8634112179769926238370) (lf 1071965575314260038) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 12013756563) (lf 136354878021734) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 8634103159368411021388) (lf 16040468655) (lf 16040468655)) (node (lf 1679437) (lf 7453367392674450538516) (lf 1679437) (lf 1679437)) (lf 130857656139978)) (node (node (lf 50031738724379) (lf 9371999917527620468764) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 7453115184498247565320) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080978823360118928) (lf 7969759136447480545306) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1728691))) (node (node (node (lf 11074117765) (lf 3260711) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 9371981916323250487348) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8781541966586139164680) (lf 13624729795) (lf 13624729795)) (node (lf 1794261) (lf 909828290939273254) (lf 1794261) (lf 1794261))) (node (node (lf 1302673) (lf 136350985674796) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 8634058116775067467840) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 1071957875780075532) (lf 48933703852041) (lf 48933703852041)) (node (lf 531485236082262086) (lf 8781623065464292442182) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 117110136283283) (lf 8412490002516081475612) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124835161333678096) (lf 8634112170965712289876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 114912724033677) (lf 7453178242589612261398) (lf 114912724033677) (lf 114912724033677)) (lf 69826438324271)) (node (node (lf 1286173) (lf 8412616112101741101100) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 6124994647185017716744) (lf 12953526455) (lf 12953526455)) (node (lf 14698569875) (lf 7231862355198526914592) (lf 14698569875) (lf 14698569875)) (lf 2089087))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 8633995060882726027318) (lf 12148121765) (lf 12148121765)) (node (lf 55531042086981) (lf 6493920523659648335884) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070879) (lf 891813892698193962) (lf 14967070879) (lf 14967070879))) (node (node (lf 3288473613) (lf 1035933474257109003) (lf 3288473613) (lf 3288473613)) (node (lf 8633859947400709554314) (lf 9371864833728054919240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490495625) (lf 7305604288900155785236) (lf 13490495625) (lf 13490495625)) (lf 9076870067985174806694)) (node (node (lf 1237139) (lf 1116998271173656604) (lf 1237139) (lf 1237139)) (node (lf 132504104607889) (lf 1117019166055645274) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027448519) (lf 828755799991205910) (lf 14027448519) (lf 14027448519)) (lf 140203773485263)) (node (node (lf 10805813389) (lf 8634103141776224976940) (lf 10805813389) (lf 10805813389)) (node (lf 3959832602) (lf 6272613635771236352008) (lf 3959832602) (lf 3959832602)) (node (lf 14564352199) (lf 882806692772347936) (lf 14564352199) (lf 14564352199)) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 8633977045384704884788) (lf 1318945) (lf 1318945)) (node (lf 17114292399) (lf 7969741112153366380552) (lf 17114292399) (lf 17114292399)) (node (lf 1777753) (lf 8781587015776552484896) (lf 1777753) (lf 1777753))) (node (node (lf 80999653353768227677749252) (lf 3342673) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 9371846811632964010042) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 828747003226963980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024067) (lf 8781560002974881234992) (lf 6913024067) (lf 6913024067))) (node (node (lf 1543675923) (lf 136353669611531) (lf 1543675923) (lf 1543675923)) (node (lf 95119165653132) (lf 1117019164847685704) (lf 95119165653132) (lf 95119165653132)) (node (lf 120410282221763) (lf 7231916391796985692180) (lf 120410282221763) (lf 120410282221763)) (lf 1117024664420122824)) (node (node (lf 12416458889) (lf 9371927859933582409756) (lf 12416458889) (lf 12416458889)) (node (lf 1482805) (lf 1117024664687607914) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 8781623039076013375510) (lf 5436416017) (lf 5436416017)) (lf 974947))) (node (node (node (lf 2483101701) (lf 3277083) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 8634058110177997701172) (lf 2885984291) (lf 2885984291)) (node (lf 12953526433) (lf 972878683709308936) (lf 12953526433) (lf 12953526433)) (node (lf 51683154018330) (lf 7969885242734605287460) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 253969) (lf 109960223064075) (lf 253969) (lf 253969)) (node (lf 12416491657) (lf 1117024661466382394) (lf 12416491657) (lf 12416491657)) (node (lf 15503843527) (lf 8191093036038052151308) (lf 15503843527) (lf 15503843527)) (node (lf 6778798116) (lf 1071967774337515594) (lf 6778798116) (lf 6778798116))) (node (node (lf 29139004465171) (lf 136355146457194) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433767) (lf 1117021364139409484) (lf 1433767) (lf 1433767)) (node (lf 44535388872717) (lf 7453376399873705295892) (lf 44535388872717) (lf 44535388872717)) (lf 1071985919098699946)) (node (node (lf 85232590831888008332066826) (lf 7379508371979579588652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639143) (lf 5903624711100845686792) (lf 12416639143) (lf 12416639143)) (node (lf 6107603027) (lf 909828290133966874) (lf 6107603027) (lf 6107603027)) (lf 8523800631))) (node (node (node (lf 13221798021) (lf 3195179) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 1117024661063729204) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 8781559980984648679432) (lf 15235375299) (lf 15235375299)) (node (lf 1745053) (lf 1071957877524906022) (lf 1745053) (lf 1745053))) (node (node (lf 1433739) (lf 136351521865735) (lf 1433739) (lf 1433739)) (node (lf 90068884478223274941366282) (lf 9371972915721065496640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 7674737324360576057356) (lf 110514274869385) (lf 110514274869385)) (lf 15504007367)) (node (node (lf 12147925125) (lf 7822230220953321111580) (lf 12147925125) (lf 12147925125)) (node (lf 12953460911) (lf 8855491114249139077204) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 7453205264187376533526) (lf 1695823) (lf 1695823)) (lf 110621361578709332567638062)) (node (node (lf 18143888187405) (lf 9371846803936382615596) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 7453160220494521352200) (lf 12953526453) (lf 12953526453)) (node (lf 46734814781461) (lf 6494001599448057430048) (lf 46734814781461) (lf 46734814781461)) (lf 8523726942))) (node (node (node (lf 1122437) (lf 3342661) (lf 1122437) (lf 1122437)) (node (lf 15369412773) (lf 1117009268034928694) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 7453151215494289850380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587295) (lf 8781541985277836836906) (lf 17114587295) (lf 17114587295))) (node (node (lf 5435957257) (lf 954873077803057159) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 8634031099575349706824) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 828750302298767380) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1892581)) (node (node (lf 12282224791) (lf 8633977032190565351452) (lf 12282224791) (lf 12282224791)) (node (lf 3959857203) (lf 9371999951612480929882) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 7674638250666331865110) (lf 14966972619) (lf 14966972619)) (lf 9372026984762366017710)) (node (node (lf 2214846491) (lf 9371999926323713490988) (lf 2214846491) (lf 2214846491)) (node (lf 12550824091) (lf 7305631303900850290696) (lf 12550824091) (lf 12550824091)) (node (lf 14967054487) (lf 972878685319921696) (lf 14967054487) (lf 14967054487)) (lf 3211529))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 286725) (lf 286725)) (node (lf 6375596055) (lf 8412553066105004310580) (lf 6375596055) (lf 6375596055)) (node (lf 12953542831) (lf 8781370829800298774536) (lf 12953542831) (lf 12953542831)) (node (lf 14967005335) (lf 8191237162221244547104) (lf 14967005335) (lf 14967005335))) (node (node (lf 106507) (lf 3293511) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 1117019163639726134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 5903633720499123699724) (lf 125908377182403) (lf 125908377182403)) (node (lf 5973352481) (lf 936849889374634032) (lf 5973352481) (lf 5973352481))) (node (node (lf 10805715085) (lf 1035937874786959432) (lf 10805715085) (lf 10805715085)) (node (lf 26391299309604) (lf 8486484168583169130568) (lf 26391299309604) (lf 26391299309604)) (node (lf 58829979623499) (lf 7674584206371291693076) (lf 58829979623499) (lf 58829979623499)) (lf 2040039)) (node (node (lf 10805764233) (lf 8633995046589074866204) (lf 10805764233) (lf 10805764233)) (node (lf 3691405331) (lf 1117019166726733924) (lf 3691405331) (lf 3691405331)) (node (lf 8781650092566125297862) (lf 936849887629803542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1974385))) (node (node (node (lf 1597575) (lf 3293461) (lf 1597575) (lf 1597575)) (node (lf 4362346513) (lf 8633995059783214399540) (lf 4362346513) (lf 4362346513)) (node (lf 1144019870952112302) (lf 7674611221371986198536) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 1777877) (lf 7453250307880231714852) (lf 1777877) (lf 1777877))) (node (node (lf 95117487743109) (lf 3318163) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416508069) (lf 8634058113476532584506) (lf 12416508069) (lf 12416508069)) (node (lf 12027628456416746422278) (lf 6125039685380314759180) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789635) (lf 936856486981271620) (lf 15369789635) (lf 15369789635))) (node (node (lf 10134659219) (lf 136354072313867) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 1117024662405906504) (lf 7449485359) (lf 7449485359)) (node (lf 129207314800843) (lf 882806691967041556) (lf 129207314800843) (lf 129207314800843)) (lf 60480320978986)) (node (node (lf 972865490509791368) (lf 9371972895929856196636) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 99517816152213) (lf 5682227753418909384712) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595529) (lf 7453205266386399789082) (lf 132505178595529) (lf 132505178595529)) (lf 679987))) (node (node (node (lf 2483200005) (lf 3277089) (lf 2483200005) (lf 2483200005)) (node (lf 15235063971) (lf 8634103146174271488052) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 7969876220142187741192) (lf 5033730115) (lf 5033730115)) (node (lf 14698569931) (lf 8191291207615796346916) (lf 14698569931) (lf 14698569931))) (node (node (lf 385031) (lf 1035913683047514123) (lf 385031) (lf 385031)) (node (lf 1450121) (lf 8486403099391829803072) (lf 1450121) (lf 1450121)) (node (lf 40136939708425) (lf 7305703363693911605260) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 7674737355146901635140) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10182836931262867980292) (lf 139654620758023) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446959) (lf 1117012568583127124) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082885) (lf 7969903248337021779988) (lf 114912724082885) (lf 114912724082885)) (lf 69826572574823)) (node (node (lf 120409073901723) (lf 8633895976193365557292) (lf 120409073901723) (lf 120409073901723)) (node (lf 12282388631) (lf 7305577260705321746440) (lf 12282388631) (lf 12282388631)) (node (lf 1745107) (lf 7674755346455666966554) (lf 1745107) (lf 1745107)) (lf 17114783975))) (node (node (node (lf 581639) (lf 3178801) (lf 581639) (lf 581639)) (node (lf 10773348927598900822020) (lf 7527172402059630149686) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412128323) (lf 8781623031379431981064) (lf 46734412128323) (lf 46734412128323)) (node (lf 8523604059) (lf 7969885243834116915238) (lf 8523604059) (lf 8523604059))) (node (node (lf 1433759) (lf 136351656796214) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 1144050657679884352) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502125705) (lf 7453160227091591118868) (lf 119310502125705) (lf 119310502125705)) (lf 15503777959)) (node (node (lf 7822230220957683957892) (lf 1116991674103791644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686381) (lf 1144050659022061652) (lf 16174686381) (lf 16174686381)) (node (lf 5302214727) (lf 7969732112650693017622) (lf 5302214727) (lf 5302214727)) (lf 132507192090799)) (node (node (lf 88521223397525) (lf 1117009267363840044) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581241) (lf 7231817306008113594376) (lf 1581241) (lf 1581241)) (node (lf 48384216432660) (lf 7305676353091263610912) (lf 48384216432660) (lf 48384216432660)) (lf 140204243271902)))) (node (node (node (node (lf 548875) (lf 3293453) (lf 548875) (lf 548875)) (node (lf 14966595743) (lf 7822284277342989189172) (lf 14966595743) (lf 14966595743)) (node (lf 12953510047) (lf 7674584199774221926408) (lf 12953510047) (lf 12953510047)) (node (lf 16577519767) (lf 8191246169420499304480) (lf 16577519767) (lf 16577519767))) (node (node (lf 1155211) (lf 3244363) (lf 1155211) (lf 1155211)) (node (lf 10846928735012479320070) (lf 1116998273186922554) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 7453160222693544607756) (lf 125908377247941) (lf 125908377247941)) (node (lf 51682952740896) (lf 7674728336952530599984) (lf 51682952740896) (lf 51682952740896))) (node (node (lf 11879456905) (lf 136352864755784) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 8486529204579442917448) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 7453232284685629177876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1974501)) (node (node (lf 14563860617) (lf 8486457122796149047324) (lf 14563860617) (lf 14563860617)) (node (lf 12148170899) (lf 9371999957110039068772) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434569) (lf 7674728322658879438870) (lf 62127843434569) (lf 62127843434569)) (lf 62129789599792))) (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 8412670159695316156468) (lf 10805813393) (lf 10805813393)) (node (lf 1144016572148727966) (lf 7453277314084833198088) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 14564368585) (lf 909828290805055524) (lf 14564368585) (lf 14564368585))) (node (node (lf 112711552835717) (lf 3309935) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879637129) (lf 8855464078357723643962) (lf 11879637129) (lf 11879637129)) (node (lf 12027736546106338197510) (lf 7231844329804901122060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007331) (lf 936857586492899398) (lf 15504007331) (lf 15504007331))) (node (node (lf 10403111059) (lf 136354743804004) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 1117009269511323724) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478226456714) (lf 972878684514615316) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 131407411962059)) (node (node (lf 972878685320413320) (lf 9371981903129110954012) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 99517749035156) (lf 828739306377019400) (lf 99517749035156) (lf 99517749035156)) (node (lf 1080978823360118984) (lf 828753601236353050) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2023603))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 8634112153373526245428) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 7674737322161552801800) (lf 13624713411) (lf 13624713411)) (node (lf 122610245001371) (lf 7453277330577507614758) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81605370723245044590002182) (lf 136349911965724) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 25841543503907) (lf 8486457142587358347328) (lf 25841543503907) (lf 25841543503907)) (node (lf 48933703852101) (lf 909828289194442764) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808365607) (lf 8781623064364780814404) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 12147925139) (lf 6641602571436743295004) (lf 12147925139) (lf 12147925139)) (node (lf 11215908654132681342992) (lf 8855464092651374805076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 112713566560397) (lf 828747003898052630) (lf 112713566560397) (lf 112713566560397)) (lf 61030076833871)) (node (node (lf 8043618172539944263818) (lf 1116998272247398444) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416639157) (lf 8781316786604770230280) (lf 12416639157) (lf 12416639157)) (node (lf 1728707) (lf 6125057710773940551712) (lf 1728707) (lf 1728707)) (lf 16577781943))) (node (node (node (lf 1630343) (lf 3326257) (lf 1630343) (lf 1630343)) (node (lf 99517413499043) (lf 1117002670965063734) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505183301) (lf 6051198665889813790732) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913288357382577569822) (lf 7305703380186586021930) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 1187857) (lf 1080966174479351866) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 8486421118188385828936) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455598217) (lf 6272586620770541846548) (lf 114912455598217) (lf 114912455598217)) (lf 135805726941383)) (node (node (lf 1252030384766599174) (lf 1116992773615435804) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12953460881) (lf 1117018066544001114) (lf 12953460881) (lf 12953460881)) (node (lf 7449731143) (lf 7453232285785140805654) (lf 7449731143) (lf 7449731143)) (lf 140203773485287)) (node (node (lf 10537361557) (lf 1117012565898772524) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 7969687068957837836296) (lf 1531963) (lf 1531963)) (node (lf 14295802005) (lf 7305703374689027883040) (lf 14295802005) (lf 14295802005)) (lf 3227907)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302679) (lf 7822320306140008218676) (lf 1302679) (lf 1302679)) (node (lf 12550856879) (lf 7305658325498614562824) (lf 12550856879) (lf 12550856879)) (node (lf 1108004269683425430) (lf 8781559994178788212768) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 8486403096093294919738) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 5903651734897633214476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181475939) (lf 7674755358550294872112) (lf 7181475939) (lf 7181475939))) (node (node (lf 14027202705) (lf 1035944469373550603) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 9371972920119112007752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 113813212455107) (lf 7305676346494193844244) (lf 113813212455107) (lf 113813212455107)) (lf 2040049)) (node (node (lf 14563942549) (lf 8634058096983858167836) (lf 14563942549) (lf 14563942549)) (node (lf 12550824099) (lf 1117021365884239974) (lf 12550824099) (lf 12550824099)) (node (lf 7583965261) (lf 8191246163922941165590) (lf 7583965261) (lf 7583965261)) (lf 132507191877809))) (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 864779649745649808) (lf 9371900851529957670964) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362469408) (lf 891813890416492552) (lf 4362469408) (lf 4362469408)) (node (lf 50033349713947) (lf 7453367401470543560740) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416589989) (lf 1117019163908161594) (lf 12416589989) (lf 12416589989)) (node (lf 15503794375) (lf 8781370831999322030092) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 936859785516154954) (lf 1876069) (lf 1876069))) (node (node (lf 14161240211) (lf 1144040757645852683) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 1117018065604477004) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921925) (lf 7674728321559367811092) (lf 44535388921925) (lf 44535388921925)) (lf 130857656139946)) (node (node (lf 50031738740763) (lf 1117024659453116444) (lf 50031738740763) (lf 50031738740763)) (node (lf 64874877435942) (lf 7674476113383164837896) (lf 64874877435942) (lf 64874877435942)) (node (lf 1080978823360086160) (lf 7305703371390492999706) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 135255098540210))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 8855491096656953032756) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 7674755336560062316552) (lf 14161600707) (lf 14161600707)) (node (lf 1794253) (lf 936849888703545382) (lf 1794253) (lf 1794253))) (node (node (lf 1433745) (lf 136350984929291) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 1117012567240949824) (lf 58827831894059) (lf 58827831894059)) (node (lf 396360752573218824) (lf 7305793435686459179020) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 531485236082262054) (lf 8191327257303536304202) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 10537312389) (lf 8633850931400998748188) (lf 10537312389) (lf 10537312389)) (node (lf 11879702701) (lf 8855473099850629562452) (lf 11879702701) (lf 11879702701)) (node (lf 14027432077) (lf 7674539171474529533974) (lf 14027432077) (lf 14027432077)) (lf 69826438291535)) (node (node (lf 18143888236565) (lf 8486403088396713525292) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515703) (lf 828744803935240200) (lf 1515703) (lf 1515703)) (node (lf 1744981) (lf 7305649331493499338784) (lf 1744981) (lf 1744981)) (lf 69826908110942))) (node (node (node (lf 9740205138888510980100) (lf 3227973) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 1117004869988352054) (lf 11611185285) (lf 11611185285)) (node (lf 46734412128261) (lf 828743704692031500) (lf 46734412128261) (lf 46734412128261)) (node (lf 140202699612367) (lf 909828291207708714) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5435957261) (lf 136352327852096) (lf 5435957261) (lf 5435957261)) (node (lf 8633913991695816810634) (lf 8043735289215570313288) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14564335817) (lf 7453178241490100633620) (lf 14564335817) (lf 14564335817)) (lf 16175128805)) (node (node (lf 1302679) (lf 7822320292945868685340) (lf 1302679) (lf 1302679)) (node (lf 8855301943827497320592) (lf 9371981937213971415130) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14966989007) (lf 7453250300183650320406) (lf 14966989007) (lf 14966989007)) (lf 140203773485231)) (node (node (lf 10537312397) (lf 1117018063456993324) (lf 10537312397) (lf 10537312397)) (node (lf 3959767066) (lf 6493974564656153624584) (lf 3959767066) (lf 3959767066)) (node (lf 14564352151) (lf 891813892027105312) (lf 14564352151) (lf 14564352151)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (node (lf 35736342749213) (lf 1117002670830846004) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114292383) (lf 6494019600652427411464) (lf 17114292383) (lf 17114292383)) (node (lf 5973385289) (lf 8781650066171335786528) (lf 5973385289) (lf 5973385289))) (node (node (lf 81000833945388945089052676) (lf 3178841) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503646887) (lf 1117004870256787514) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167501956) (lf 7305604284502109274124) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913024035) (lf 7969930285327948841008) (lf 6913024035) (lf 6913024035))) (node (node (lf 1812111379) (lf 136353670062164) (lf 1812111379) (lf 1812111379)) (node (lf 96768634421388) (lf 9371981927318366765128) (lf 96768634421388) (lf 96768634421388)) (node (lf 129206375243971) (lf 7305703368091958116372) (lf 129206375243971) (lf 129206375243971)) (lf 1925227)) (node (node (lf 14563942537) (lf 8486529180390187106332) (lf 14563942537) (lf 14563942537)) (node (lf 3557179428) (lf 1144050660498456682) (lf 3557179428) (lf 3557179428)) (node (lf 7583965201) (lf 6051252716781923729434) (lf 7583965201) (lf 7583965201)) (lf 974931))) (node (node (node (lf 4630585349) (lf 3293467) (lf 4630585349) (lf 4630585349)) (node (lf 3422855203) (lf 8855419039062914973748) (lf 3422855203) (lf 3422855203)) (node (lf 12953460897) (lf 1071957875511640072) (lf 12953460897) (lf 12953460897)) (node (lf 50033282596890) (lf 7674755351953225105444) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 385041) (lf 112159246352395) (lf 385041) (lf 385041)) (node (lf 1515685) (lf 9372026955618059157562) (lf 1515685) (lf 1515685)) (node (lf 8486430125394151096454) (lf 828753600296828940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 55531914428452) (lf 972891881070067792) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 46731190509587) (lf 136355548889095) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452263) (lf 1117024662674341964) (lf 16040452263) (lf 16040452263)) (node (lf 43985633099844) (lf 7674737328758622568468) (lf 43985633099844) (lf 43985633099844)) (lf 1957999)) (node (node (lf 85232590957989897410068490) (lf 8412526040109193527340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639127) (lf 6124985639985762959368) (lf 12416639127) (lf 12416639127)) (node (lf 5704933443) (lf 936849887898239002) (lf 5704933443) (lf 5704933443)) (lf 7986798647))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 55528357404677) (lf 9372026952319524274228) (lf 55528357404677) (lf 55528357404677)) (node (lf 8338874188302428700867) (lf 7969930263337716285448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1679517) (lf 7453367402570055188518) (lf 1679517) (lf 1679517))) (node (node (lf 1695883) (lf 136351522545716) (lf 1695883) (lf 1695883)) (node (lf 90068884532267570048622602) (lf 1117019164310814784) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311039013063) (lf 7969885229540465754124) (lf 119311039013063) (lf 119311039013063)) (lf 16577847527)) (node (node (lf 14295408773) (lf 8412526031313100505116) (lf 14295408773) (lf 14295408773)) (node (lf 16174686383) (lf 1117021364676280404) (lf 16174686383) (lf 16174686383)) (node (lf 5436465227) (lf 7674566193072293806102) (lf 5436465227) (lf 5436465227)) (lf 110621361578709332299202606)) (node (node (lf 17594132414484) (lf 8633995055385167888428) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953526453) (lf 7674521149379438624776) (lf 12953526453) (lf 12953526453)) (node (lf 48933972254741) (lf 828753601639006240) (lf 48933972254741) (lf 48933972254741)) (lf 140204310388959))) (node (node (node (lf 13490004101) (lf 3162439) (lf 13490004101) (lf 13490004101)) (node (lf 15369281669) (lf 1117012566569861174) (lf 15369281669) (lf 15369281669)) (node (lf 97926681115943859833552900) (lf 7674512144379207122956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1144036915530023070) (lf 7969903260431649685546) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 3288604689) (lf 954873077803057163) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 8855392028460266979400) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 7305631310497920057364) (lf 1663051) (lf 1663051)) (lf 16712081639)) (node (node (lf 10805764245) (lf 1117002669220233244) (lf 10805764245) (lf 10805764245)) (node (lf 3557187619) (lf 1117024663613866074) (lf 3557187619) (lf 3557187619)) (node (lf 16040714443) (lf 7969786155846221561878) (lf 16040714443) (lf 16040714443)) (lf 8855513644349823500462)) (node (node (lf 2214846487) (lf 1117024660526858284) (lf 2214846487) (lf 2214846487)) (node (lf 12550758555) (lf 7453205256490795139080) (lf 12550758555) (lf 12550758555)) (node (lf 16577667271) (lf 1071957877122252832) (lf 16577667271) (lf 16577667271)) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p40746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2da296c0950a5914c604a8530854701b415142fb81260bea179c09305e50bd604982f485ef024c17b4ee581263baa17cc09305f112fe03784be816b023c05a40b3811e02ca05cc08f01713b7e0488ee4839b02440e641cb8122072a0e8c09103a1216e0368ede909f0d047df483790b60b721f8c0ff03fa0904044832500ca047c0eb803b1f621fec45a87e9106e213c00b902f037a3e747af869d0b860fc47dbc7bf0f5101ce7db80728fff217c45987ff205140c65e481db176940be044811f03ae06ea816c6b1006940ae2aa85b2a05303ec7d85027857e36b2812c6651d75408e09187f180c61fc2810c2c91ca920ae09182030ff622d44158fe6a03f048c7f1c20301f601947f18fb0a03b0184039501b8f2616da80cc1951a1d3f562e68652907b3f5441e489390e2224a80bc8b5106d405604380f5060a010c04e5013823a05aa808c091042a401a105c20b01d9403e019849ca01b05cc09c500b896e185a7acc33b0f09033e06787891eb118de31b87a88523019414848199032033a804c1170aea03b2803c117200b15dc0764fa59f4a0282801c35d01d940061af80ec904b22b44124fff89963ff63c485a09ff721fc3fd4ff99072220214ac295019d3fde1948f5e9feb045c40b488d9102220e45b888c902f024c19780ec8a5f0254297481386da03b203bc0cf1026205c45a88b30ff6220c03b84a68a6702542994ff380da0cc40764077801201da7f8c03901413fbe7da885e9fd7157c03084491fd53fb60308feb899612a244ac8950b41207640e80ce9fd3033c40988b50ff601da7f3c06102d93f3e40980ce9eb33d641aa4f639ec60a4242bcfcf10ad3f860308fe08fe31fc442f4fe59f6a21aa7f1c7fb116a20ac0b6407b80c201ea7f0c03d00e53e6607c83251ee13e3e0308f569ee301847c788a710ae0a3c00880071ee13e3e030880310663e6214acf8f05293f7e03081709fbb20bc41d4f7b802e033c7bd87ec90c7229c4314f7d81263df243bc8b310ed222643888889f4b3e940674815902a033a7dbcfb704513f6e03080f1013a01d47eccfb510150b6e04582da9faf20bc4224fd5915a21827e9c89d10e220427e8c8631f9f229c4074faf811e042418a8fae9f9b186c0c586109037206c0674fcb86fa0e827e4c7030f093c6e15f831e90b7216c78d834e9f8f084c2174fc59f1211027e1c38307e93e260838f889043208445b87fc9f8316f43d44fbf8af203b27dec5850cfd1fde08287f69eab035406d8f549f770df41cf485d85ba033c7bd885c9f7322d442d48539166214a7dbc8451f6b22cc3ff4fb180ca3ec27c6c0631f193ece074842e9f2b21747ca83529f6300ec0394809916e20227adcf5b06a53ebe02a80b29f5b022c03282411f3a0b744288fab916e21727c7cf8f10a53ea60328f9c9f4f07f40ec80cf013e3e9640988b5100d3e2e07a830506a51fde047804d01651fae42788570fd61fdc3fd88871f153e8e40b80ce9f173e2c03b4fa19166220a7cfc857114e221a7cec24105213e6e22484ae9f3301cc002816a9f2f02741a788091f2b22dc4344f93812a3e462b980ec9f1b3e34067482f916620ba7c7c8b3102d3e3640c8f1302d521b63fb886c9f1700242544f89811e07c47aa4f87916a20aa7bac0631ee93e16031803d01f23d5e03980cf1eae1fea7c1c8ad10793db67b6884e9f03080c0b54f7f916a213a41cc8b710713df612182fa90ff22d443f4f7b916e20527bcc43f0855073e04881ce9eef10bc19984409eeb048c7b9c0cf102e1fc63f8882f02d920c641888ad10a93dc60b580731edf20ac7b6c8b50ff53dae45b88209ec3024c7b04f09812a3c227b4c7f710ad3d9e34b87249ecb04041144f6390ae033c3fb881a9ec30ce417b41d38122074a7afc241051d074e09781d29ebb0d3c7adc0cf1eb3219c7abc8b510253d5602980b29ea7035406b842e9ea31eec3ec44298122074a213c42901ce109a126c6250fa5092e125824d0f6d3d3e2cd86889e9b02040d64f4b82f20f2a7a4c1b503bd3d1e1a184329e8b045411b4f4387120eaa7a0c24700693cfe2de863a9e7b1ef43ed43e587ca0eaa79dc22508693ce61c5816107553cde1f487d29e6b16ac3cd4f33822a1102798cf2f0f6d0d861ba836101d93cbe01780310d693cb6128833b05e93cae19c82f28b730cdc17a45af8b5e03642dc4f298f7a0eda793c01d0062125a792c2450486100a791c4030126090c19c82f48c33115430c4f21812a15ec22a85329e3f0f741d44f1d909e3c6e45a88669e33035406c867f0f92185a786cf0d0c2d3c5e03787cd097d000600480050002158426484a702da3c564428f13915a20c2788c4bf0dba1b943db4f0f87160ea2786c20f0f9219fa785c0df01ca00d2123c245048e1eda784c57d0a653c1e2c280ec9e0b1eac3d886149e07034c07082369e031f043e94eff8aee16da77ec0e7046d09be0a7826f00693bee19a87828c3302542bd852a8c2718643d686129df315dc2db80d50cfd3bc604a844f1de13bde2ba806f09b2113425f4ef5841e15dc33f4ef380d215d427184be9de3151c2b9852a9ddf173c2e887b5075209ce142827300693bb628386389dd709241794ee98a0e1ca2773c5070c7d3b9609b81cc8b9717242e580349dc70d2c3c84ee187060fca76fc249066e0a8a76ec34b060d) (ReplayFast.packedGroup 6 0xb245e481d7023e1a7415f8c0c9fa33f4404e4e2385fa02da41bc58f0482022c41b80fb1c463fbc81d5081a03a00e4667507d84823dfc7dc904b851e0b841d9901f87de10927f7ce23106e03ec2c7824106463fbc0ca8ccf060200e48254fef9c4620dc2c78fef03120684839830118fa407c647507384820c8c45782dd0d9a217c7da90729fdf09041918ccf1a560c048148fef05b9388e711883720fa37e283fd03300f541f683682bf1bb120f60dd883d05c141ee1f781ba9c4720dc711858ea0f3091c14350779f6a01d283ac58320df113425f4e23841a03ec8378f8903e20bf4711843120e3041c11b506fa0de41c402a906d020e41d281bc0fb09aa40da83ac241064634ac08f902900761fec3fe8fb91ed60b7417082fd01660754834506fa0e2015408380fb04820c8c0ca8189034241d44288f691f56200c16e902900f641bc17e8d4709aa02dc2aa8d44a0eb41b4083824106463ea436690730ff61ff47dc8f6b05ba0b8417e80b303aa41d408f803b20d141d67c3904919cd41ce07d902900f641bc6a384d5099a351477b8d3ca0e341b4717906d032a0624682901f1ac541be07d9029203a00fc69a506d81f60c8c17f904c8fff090419187ff05fe341408f902900761fec3fe8fb91ed641ae17090699f76051a3ffc0fb04820c8c82682dd0ffe3412831c427084a1f2481fc3410fcd20de41b80f5207e32cc8318bb4a0cf1114254506381ea0674667503f906e419c077858f207e41a402a906b05fa418a835c58f207e02f4120832305ba217c4178c39032a2f2408f906aa0d309048369069179141b61918c0d05fe0b7442f882f017a047c61c906b831205b45ee503f832640fc17e81f50fed40fe81f858ea0b31f243f3503f84820c8c16e885f105e02f40c3819d1a56361408f816c906f163c120808b20b220dc81dccb3060240ea41bc241064620dc5da830105ba217c431882f101e40fc0bf8bdd2093080c091816ca07f2ed4818906b179120de41b82bd199e0c048244837848210d4045903f106e0c0465d506b8082027282cd05920ce064c834c1951871416682c9067a0ce2ffa7cac3231f2a0b7234ec24106460bfc457869d05b9419e1648df8a0bf0134082808b086220dc17e87f70cbe02da82cc58f20b2417c61c5065889a136c24d505f9792041c82f82fd05fe303402a906383ea02ca830cf1302d9417e08f824106460b7442f882f03122f7482ec20302d9416e3f2834108591a76120885f1096208c431806501161a7282cd05b20b1415e17f9056a0b70bfc164905690633ec44188f80a0b341242c75057858238ba34ec0470fea09940a4869d08d61aea824c241011640ea810c6c90935406609181fd1016201c406882f202e211c0b581bb04520ecc6f1c3ef086210922c7d0191bc603fc8108c190b1e330418081d9007239a604e8e639ade202a2c7c58f1ca916462c883549cbf3ed403d4e238646022c1a7883710d6001c6b7cfb52039343e0fe81d7007601ca2c7d0491a1e060c6b7805301fe163c17e82ff1c4620ac80e807b007e397c7318e691cd7042c2aa80b69cc7130426a84cb1cd6398c2f686c920ab113424d458f80c203fc0fe832301164154003803f05ba397c42f8fab1f6a21a440a807b06a61574260858f0f0e39a4085902aa0ab03fc829c12320a34074827c7fb1f0e22da826c23d007a412e16e8fef2039412603080ff03fa0c8c04581d7023e00ec80e87fb0ffa405c4558f6b037a05242de90478cca18e2822c043047a410e04e8fd105b91fc63f882dca08320bc0b6503f81160bfc11e8836a07b3dbc80e503b886a20da81cc45308a21eda80cd0191ca940de3c485650b4140668108c1901f640640c48d6f0076047c1019035a03a40ce3fd90139f0e05b27cbc0f500860c147cb5009822a16c27ffc5950a7d3fc62de846d0bc13fb642a8f1302d5389e15f8e269f3f3e7c2544fe7840a3dd241bc323106d3e5e0438f969f4b021c7d24f6380ca3d8a14ac06505293e9e0798fa69e2301bc7884fdb82063ffa3f5c0670fd53e160ff8f8484df05741374f9b8ad23e6a7e7c0871fb53eb60ff90129f3301bc80448b783fe3f9a45ac1ff1f3122ce2b08fec9163021c7f848af86523eb203cc06100f101d60308074837702240dd428f80ca0a3a050c0870141029604380a485bb022c16e41bd811206f20dfc089037d12ae03384aa8953019c254409d810e0272288c08d0a21129e03384a6895f019c25744ad80ce12b2149c06505250a5e032829682db018c0b6416f80c605ba0b8c06302e105ae031816a8a1f02342874513811a144a04fc087013d028e04380a2915b165c29f42e181160b8228ac08d0a290b7e04582de8fdf22cc3f7484b9166212a411c8b3104522ae45a8fce8fd322d43f448a9916a22aa445c8b5111521c643888b0914f21c4454489d90e2227243ec87110f9228645388ae909b229c4264875915a2282423c8ad108d1fb645b87ec909322dc43a47f9916e212200bc7f9002d1fd63fa80168fe71fcc00b47ef8fde005a3f6c7ed002d1fa63f4801680e703e40308072a05f01840fe80fb0076075c0394ff786721d8c20582fa9f6301947fb4f818246018c7c04f9d83fa40ba7afc7c304993cb60498f2c8b73024c2dc4f2b81263caa775c1151dfd14ae04a852a8177023c05d40b7811e)) (q (ReplayFast.packedGroup 6 0x35de16280369a9310ac6a3c42d1a430e442014d19881203b2687c3330436401a664c21b0b1531663c18781185f1aac39d4c25888a129a051c76501d900de01b80a31d09213e10b806b109d028e01b80a31ced20de81c849a901f00e40ec80728b231614617458b86823c1a1f8c6a50e750ed6411880a814700dc6de83b504820c941f8830105ba218c40780f50116019401b883703fa076471f881b1a8e028c022855d0a6a162c7528c391d6e044427785b087e300dc6de8037199e20dc1da8037184a30e41f885911b0a014c62c87ff1d6d31663428ebb10571a1c2fe8eb88b230fc4029906d03fa03fc717882b01ae03540858eb70d0e3ae42c8901d00f600fc2658ea51d5a1b242f690648b2303fc045832500ca1642415c16907e2014c0fe80ff18b23ae46648dc905fa02dc2aa882b1a923a92664c0ff1d6e20ac342807b1d76132c2fc8eac98b3048c1f8805303fa03fc84782fd016e20ac80e807b007e135475285551d6d0fc61f88d2a985f1f9482b4c25806e31646178c59076a20dc61282fd03ee1fda62cc03718b130be0c08d84984b07f4192824120460b7201bc037184a393c6dc8e71199235dc6f881fd01e6389c61780391a3234840c18d0f1af538ae80b81bc9c4f332472783291b7237c40ec80f31b660af47154db3860641126bbce711b7233241648c2f1a3206546904d47807203c48214d1983b6047c01c80f104820ca480e87fb0ffa3ee47b582dd05c20c0c8344c25806e0ed41928d4701fe30946d98ca104820c0416e885f1f6a0b247134d0581fe07740208e36984b30947208cc3007207640fe80ff203a1fec3fe90171ed6341468c81831aee048c45a8ee10375341608f8d049c830c941208e41007238fa720d06d057e32ea612ce4105923092725c53d013d39067258e4105922ed45ee804103062f22725c241064a0194164812303fa022407f8bb50602076416e883d07de1a72720c241064a38fc1648bb49c7f03fc0ec8e378602410a6a3c3b5064a00dc6a38db31942369c120830101ea0b7442f8fb5033a389e5f58db1807240726a3c037106e330c1648c25007203d480e87fd1012351c6bb81831a32076c04e83051c4d351e01c901d19cf1fec2c7cf8720910ed66d8858f1c9500de16483b51c9e36e47388c2f1a8e37c46738e9701f207f40448329048200dc80e87fb1efe3ee47d88fa905c20e0c3df83b91a1f048c81a403782160ca41208065006e00fc7468555016e0bf416e88af10be3eac3668fb5102a3bdc03d84a51d21339e07c81fd011e38dc6bd82170306348401d80f903fa02241948d0f203a10c43fd8ce701ae41f271bc123206a00f415f8e2a9a8f36e47388189032a35ec690803b1a8d370e0b68f130fe5351e04482031a8e048c6e1903300f1370e0fa8e370342015c6e14e37820e02d40d085551b873a642698e8c9aab15d42d84d47887a041c106808f1d2e339e07e832900ca40743fd907d1156038c74d43b585920ed47258db3184a03ec6738d19030635dc10181231c4e40cc7f04ce79b66047c01d8ce71bd2075c81487fb0ffa405c7b58d059f3a051c67bc37d07e5339e6d9811f03123f8c6bb47ff821607dc2ab80b48d3b217c843882f07663e021dacce702163a741208323059241ac07f869d17d6417c67b80530306355445a81ff076a372417e80b70aaa370c01f901d0ff63ee41fa82e08d3b339c085906b1d3a1a743ff818300a607f4085906d1b920bf405b85551a0a41b407f8d47057e38da6e4c0ff02160904032832301160b747ca885f1f561e1c7da882f102a407403d855d000a00fc26085b30aaa22dc6c64d49807e4072673c2c919ce409c5f54ce79b92041c84880ef01aa035c74e80650646022c164869d03fa41b4673819b1a9238fc2c8c7fb100622ac83e886d0862164271fc07b09aa0afc7204d49a0da0afc71f4d47807e414a673d02f20e6339c0b486871a8d339e08380ef0646022c0d38ce7024635242b18fe6a05f035406b8323205e40a4218904fa0fa1fea6a4cd49209e03bc03d84cb0bf234f284ac44d092d424e0198498a12320dc6d34dc99d3a0b24835909117d6371c82f8cf703361a1c6e45091a0d63a7434e87ff0306066c15f906d01fe358c71f8e411056423626a807a9a8f351c0c88ce6a0e70fc46a2506b9d3a090419182c9106e2fac6d3906d032a06240d08dad19ee35548398055007640a408e82fd0ff61ff40598fb91ed607548355027a0da409a82fc241064640a43fd8f7f1f720a3c7e182e09a0b0afc6b147ff857e41b43ff81d71a093f5e7eb816c9d3b163c6d84e9b8ac63a7410d8e9a9d3b15742b280ed06823a7244ac8ab1129415e1a08782a04b054c135803498b320dc07f858f0482417c82b8c589d7b177c0a44c5981fe07f412080650646022c45782dd1f2a217c4308fab10a63e0c40a8d2b051e3e743a481d7023e0ecc1f78ebd037a109c3f290248d3b20dc2c7869d211a04140858c5703361a1c62c508d8b1e20dc34e81fd0592060c5ee812300a64234847c24106461fc2846c2fd03ee02ca845c665211305b47ee81bca10f07f442f88611f5620bc7c18847102a06f411486650862316c21387e518ba15bc0b68c4d0c162f72842c8a10eb9404e809881ea107158c62e87e518b540fe1d983bf10622f7281dd03f08493fbe41287f28d3b) (q (ReplayFast.packedGroup 6 0x20840a450b5826a10a2859c7ed0ff942c601d901c9ee7018c7b950af8602090416d50ad80ba00d2855c23d06060b6a854c6ad0f9e1eda853c0d901ae1f943c050a586d202ac18d509d864608f417f82dc99db1e241aa4ceb8af64272672cceb19da17e467250a384260ffc19c84249fcf0ffc7954fc7866610ba49bc6950d7924ce1b18440922f05641d548f584ea0ea246dc16107be0eaa463c12903950fde3a187d887cb0f94316893287cb02241fb8937011a0f948198fc7122d0f967f388c71266022404381e30276050c47a88db0f5e0f92850c3390859427e349873491eb24cc75d8f3711e9427622a84bea1371f0c3e9449f8c3e179a24ac4950042127a84cc59b0f21425e02b854f089e125a848c37b073d423e3d986caa1170fb43e950878cce1a2a841c38b080542061ef83b0a0e705e4838c7d10c3541b6245906b8b8e17c282fc27d0761414e04281aea09f0dec1dc504d87120eb2825c48f0d95411e1758402a08b1d0c39450438d4a1cd281fc7d102f2189c30a503586f20e82819c6670c7940c61b88440a05f0ce4215502d8d521a9c01a481386b6204a813c76d01d90c261a58308a047050c0f1492184fa0ea2475c2eb0e6d0fde044808d07ee248446343f787ee3aec47a43f787ee102c4754fe781120234490c65d0cb2245c74c89209fc70dac3cd43f78112022c1fb4fc78caa24827c0c37d07f13db612182f49e0f165c2a04ebb8112021c74ec22503c13a6e34b872a9d3316f431f4e9786720ffc7e34e9180ca221c7d08f691f4600341484e8d811a15ac4554e77811e041c0764e7180ae02d2721c809110139066de84a89c5f083c08a90049bb3018c7cd8f1502d5372e7c388069b93077404e4dc78d561cd26decffb00e936e602680b49b67084409781ca9b5b193476f4d7b81b2035c82b86ab0f0135de2fe81ae9ac703dc022853d014134ae17f823d1f29336e01c81d9013d3366359902c99431ad43db4c5d8f961f9a22bc45908ae1eda2e1c84d0fe900de01b85c3058a39da41ec55703ea02d22e1c03718ba170c65080f1006e20f41628cce907b170c65080f9006e20f466c843f041a07c4838483d8b8632846bd803701f220f466cc2c51bf120f607e82c51a563adc199820d011e3e6405f843f20fa1fec01d80790982047c40f8241017a336c0ea8e41107a05246c283ef1d5a175c21284c707920f1c66c8ea499b7083421f80ef046d336602b85552072125a65dc575097d328601b82c7058a30e2647c2c7187121863b587e6906316f431c45c38b8635dc73b479784763f847b6828e8d3b0e241d445c39af600dc34e85c30f2e328401c8329048240743fd8fb919b11e5e2e18dbd02120ccc194843b056e36b47f087970ff607ec83e479786660ca40458065209a3f8417e87fb06ee22ac83e87970436372a2e1c5c3040a07f40fd83330652090443088311ce232cc70a8039203a1fec7bf8fb91f623ea417083b307de10bc3f28e170da6182c704483190c20b142e181fb06660ca421f883090c30b142e1886119b60424047820503fa032c0fd8333065239c470a806b1b9a162c68785811c2e384470486d309961fac7d4486183fa07ec19983291fc21fec83e843f1bf11fde26d84be8b87170c43087f6901f158c45547f78fee0d0c6678df90866203a430c5c30fee0ccc194843f041a20c683e87fb21011fde12083290fee0b841f7833308763a3441882b704820ca43fb82dd191e022c0328cbb0ff622ac83e821b10c2358c6e38e42991f00f41818c8f20a632ca65dcfe1203a00e465d48319d1a10ec1998329041a41f421282b70ff60ecc7f088311ac5170e6d983291b721fec1208fb905ba0bf417083ef1002211c7bf8fb107660b146fc8dc90b8634aa6e4c3330212014c05981d5045210c46e484249b9b01ac10b80ec9b9307dc7aa4dc78246422a6dccfe1058a0aec7174db386660ca421f820d209e3f841628cdb9b7238ba66cc2dd060636b415b8dbc98bb0b146de4c5b8072134429e8c0d80ea2fae7ec809e90c332ec0ec8dd88fef0ca4045806510be3eac7da8853102a407403d8fa90aba00fc01c84c1094a1b3466c906f19b5170e19482410116019408f803b03ae40743fd90170fd206f42e18dc88d3b35ec01b869d17d51fc63ba87e68f2f15c42b18dcd0f2e371a34ec32904821a7406a810f0212044c08b8bb517fe315c0ec81fd0fe22f7461c81831d1a2f241f7811f10791fc60fe8333065209040458065024620f41f787f1084a10ac1d98f811e2620642b290828fe310ec61c469d86520904163869d17ba30e40c18e8d17920fbc17088611f063e740c48bfe8d3b30e4194869d176a1fc45ff81d91b660adc60647f19c820654818469d8876048c10183330652090404580651d222ffc3f8883d07de1a7416e82fd06ee40fc212821b18b63f9c2b8856318ba1e5c62b47f188763a440918203065209043fb82fd0fe13a4672081d5041a08da746c217066610ec1df84249d0b1d8c39c4e7183fa080c6ae4e4f8652090404580651f46206c429886320953906106843f06660ca41208203024620f41f78425076620c25f5cbeb058636f2105c06b04151fde0ea87f701662ffc02981d7179138fe29a809e9c6f1a5435f4db181e236c2713c0eb0b6137c610d84249b93018482388aa9b7307d47d74d7b9caa) (ReplayFast.packedGroup 6 0x2284422875f0c6642245f3864f1886312e224850e8ebf01a40358bd903fe01b460a80e501c2008c33f87d51eea2f9c0e6842903aa106c114843120b6312c19686d30ebd3dd60448f75065a1f94625521384063dd2908c0e10046197c0e6520d804e0064260920d241f1c3c24d520d899217a46329209a412482e3e491f4a413039407092078caa19fa902c8d511be09744954ba7974e2ea40ed8be2974f07740eb8ba6a407097436043b5813e0ed40a4520180d2021c04688bf175e153c61c51ff865a0c9461f8795185139068fd8c36909300540038e4088fb11f442487fca3fb0dac2204bc580de2f1426584d11a652f160378069178e130c5e251fb899613447514ed38ff621fc2534e439c86027a632c06f00d231942658ed2851b3f843fd828d115547e6037806d00d2132426a8c16a3ef3f941a94ed981c201bc76886d320b63b628fac06f00d6171c30b51f3909211ea8f8c7bb23df1d1c3eb4fed9fda0a5a8f6c0e501a6195c2d851eb823a3dca8f4c65f092d479e14091e5a11e0ea280dc0e501a6406a8f1c801110a132c8f0c4a7001201d28efc7d108ad47767b78170a3b70c9474851d9864a3d8a3f5c7eb0521475e22284c5094d475611d9077865a0a4244cd077113121de2af85370a1e11ec43b888ea3a73c2c25f51d18b0612fa8e7c6ab0e79473606c80d723971f943c251c98a9e471e227852aa38b044c21f8236a387047c0ed81bca3830c9c07a8fa28c9b193421451bf881619cc21448918a221d6c4508890a37b18d40df51bb8116022461383ff17d946e60318207103546de08381e9016546d62e7845d0f6d46ce3278618a113080c09181d7211146c624980590d9546be3db91ad8afe1cbc22e852ca357026c0f251a98ed2469e3e387e6a34b171c8d1c7d10f6d46863e283d987b21f4a8cfc473233b1a5c35d519b87a23d0a8ccc46f0d75465e10690bea32b46243d18724a3271e8c2ee86bea3231a5435d518f813615128c6c7d10c21462e1c78155075d46263338638a30f1d048c2c69b0e49460e02b80baa30302540498c2ea2ff0d0c3c6517b9d5630fc2638eb4a2f3304c72884c71ca545ae7248e550e463972474c8e911a123be047809305020c72474c08f01260d8c13a831691cf09d41d848d191ce23cc47383e70e2e234447780df01a21c6c47485b70b36023c0498cd11cf20c041818e87057638c2473d16d07ce239c32d8655125223648b5865d119d45ae48a808f0122026c0da8c9c91cf45b446c88e70706247c8b5917922f6445c49e517d8f7e1a6c3d4517b812a024c39d86930d561ea43df8934a2f316f432b8928a2d745b41f380df01a245ac8bc87190b6945e61f3916d11b245ac8bc8719128945e648a891f012a00b400d80930b2e45e449e83f1125e127423a8ea6a2f30b5473c516b922a247c06f80d1005a006c8b5890ea2ef11d436051758b2a1e2a8b9c6950f5145c62cd878aa2df165c34448e791ce45b61f3911ea2d716c424b859308da3a9a8b4c4750d75459e34a86d4a2cb1cfc3ec51638c56185267ec6630ca533c667e8cf103b231da8b0c37b0741457e3e6900a99f709747dd45058a0214147bd4cef812633bc8af81d903b633ea8afccef011e024c63981d7195145762838724a2b7050c1d0515984aa3eea8abc08f01260c6a895c08f01260c72890d15707ce037406d9121225610bc8a0911f119e239c8998928a2af036c06e8424a2ab1b6c3db51538cc63cf28a8c62d229f0fb484d514d85aa0fe28a5c3eb213536862cb878e99df023c0498091193636840ee8ceea2930c7415d831aa28f1a8c3db513b8126023c89d5145811e024c1b5831aa2870e0c88b5141812a024489fc5cd0ce6194a89ec09501263a1289dc363063544e634b86bca26f09d418e51358b7a199c7765133870644c60da83f4a25f199c31d512d807201d47ec88b0a25744ac890912d043a08c40c4909b086a23ea896d12b011e02440fc813b02b2060c84d8fcb11c544ae0478091030a062c0fc5121a242447c4794ca383ba075c651512986861e3a893c5bd0bc544962de85e0a2471d8c3cd512187da23ca88fc7c30c5a1f4a88ec0db01a208da88dc057016d44663a68f50a22f0b541f95115849e09443db51138f6e0944201511181160c8c40d510f8b0a1f943c1510d8ace1124257888d0a29442e08b85b4a213019411d87e88fef11343fb51078ad6112436984aea20b1b4c25651038a5a195c2995101811a15a445550ff81ea03fc5d44ed787be38560ae83b09c27385476b86851c25385634086871c2943f60848311016d43ee10990f987fe072a87bc71f05e943d608990f3841a03b2878c11321df083c07650ed9d52134475f50eb865e0c3c874c24305e5439e3a38b26a1cb11cc36050db80d6436a871c6970d7d438685f80ed0122100a86fc34b086543766de84a6a1b701bc30950d98b061f9a86bc115020e31fa689c325064e344a374c5f908b21f9c37484bea1ab0bfc16d4d2b8e4634aa869c03921a314e404f50cf8c6a143a866c6f10545432e3918510a1933e0c406809ea18f080c09181baa18b0ccc21250c38b7a3bb271fc0f100723d142d881d51c7d430615f8c0e9d7b012475e50bf81260ce407650bd8e6e3c8285dc8250291208626985df104201d285cc13507fa10a43398426a16f04740918c6a9043)))) (q (q (ReplayFast.packedGroup 6 0x3940698267189216dc3cc8c670336095403680690595319e07280d30982099c62485b72036454468b8c671a4f187c48d4c6780da01a46338c1d1a371b4c38189309a2f1304679c0e501a6196c2d848f79196089447b4c498b1a45440348c4918be187c262891b0bde3112624c0690b1a066c61d474f858a30c2133c2671892066c3a7493b81123e9a3a7c74f099a099c2c684c101ca034c036893b21b616dc73682bf1c8a00f411d82c51d3e03ec192901d07ce0f5c3fd8ed91efe0a4249dc74f099a131c2c684c122a2009c00c8703126224ec679870f0936482c8fa89490f721f5a679cecb20363b3a49dc4cd098e130407280d300da1b4c7368ce51cc11d3e62491510e9e187c48d816123ea237c3e888c1a2c223923a7c267189233cc2c684c122a20394069806f1da216dc80d87991daa3a5449882bf0e1e38f43a781951c191d3e01e806f00da399c46080fb065a01ac6ca80e301c222d47c2901d07661d3c1f383e10ff624ec83e9205084a0bac73d4cf38b1a13048a880e501a601bc6798ed10e0616da679c61f12361f348fa4c498b1a13048a880e501a601bc6798d3f0b621a2430f8c489a2b152c63d4cf384ce163426084c7099a224469b8d4b0bd233ca683c2bf1a0d342e1628d2299e7133426084c71122352c69b806d1a2201ac6748027003200940d0849b1a06340435b8d0701f200f47f0823b0ff61ff47c387f9058a22dc1328d2302460bf417f8cf91fce346a448c0e501a616c42db87992036154c69d8d1d01f622442a48d34912301b468586d3065a15bc0358ce301ca034c2d885350b6e1e1c07180e100be008c012808d0892224438f87231a2a0bd417e8f5b23da080c32f81cd19e5099e2c684c101ca034c03782671a5a34a42d884c70aa6349a133c267032e163426080e501a601bc68b8eb11d7e131c2d885531d51345e037858d0982039406984cd09a63abc7518ce58aa616c2133c06b00d2099c0d64c658a6a01bc036806b00be131c01f8e531b0637dc741832d01f207fc80e87fb0ffa200c746880910da3ab41aa854b044a027c6664c439d5e16762638ea684cf1634260806d00d6009c0118019004a189c2ce84c718863b0472b8d871bf63a9c2fd85f301f207fc24d8d030d6e1b0c71887b7007a3f8411d87fb0ffa3e1c3fc88b702e2099c09183b3073a31946df4c43898e130407280d30b62310c6724d03804e00648104ce58982039406985b7098e009c00c920f01ca034c2db806d00d6017c7288d811bea406c3cc80f903fe3aac740901d0ade0cb43698fb51f46327e8ed800f095d310e01c803d1886155c6654c43804e006424d85550d9232e22cec0e501a601bc0358eaf1b0637dc2d880f90b3a36ec09188b71e26200480e8039007e33342aa8ea28b3b039406985b123da48422c6c4c100de01b40358069004e008c00c80250b3a1d7c6218c371ca6360c75984d523f63ac42c68d290bda065c24d85fb0be637dc35b86c30d9207fc3db8e2d007a3f8411d87fb0ffa3e1c3fc88b702e2099c09183b3073a36ec632c3fd07351636621806f0ebe01a461b91fb00d6360c2c685930b3a166c070813b023a31943fd87fd10063e1c404886d193e333467281a5238a07a482e8dba99cb01ac0378d8300d204ec0368e5301a6017c00c8e83064a0d4c17e80b70166153c756808d1156080c0d281e91b75327e034806f186e00ec0708025013e22c40ea81dd03b60bf46fb8dbb1fce471473a83011d053196034806f216230da1dac1dd0769315662a8da503b632c262ac1dd03ae327a629c70f0931310e62184d109aa1d7c2c685930b3a1304037806b004e00646298c6518aa126c6724c6581ca01bc03580690c4e171c63281a70caa3c3262acc5509a21354037806b19cb3b245e28d8b034200ec08e90511c01315626a86b700de01b403586c918aa06846728d6d1bc2343401d811d20a133d632b921099cb068436486c30d6e01bc0358023004a33d46728d5b1b2e358401d85fb0be608ec7f087b70ff61ff480b87f904ce0e741dd839b07de0ff47ce8d5299eb1adc0378d4119ea0bf468b806f0ff61ff47c387f902da0014008811d04ca340a67ac06f19ea1fec68bcfe12162340a67ac06f00be00947c3816d0016047409188ab19ea0ca47f38d169a830684070806f00460094064820303fe375c6d28e0f0bf617cc3cb87b707660ff485c83df07353156037806d00d601a400c8d951cce35040d38e3d0076047411d8fe10ff61ff47c388090ff205b4132820305fa371421e91b71e06337c0ea809e98a7310c26884d50ebe16342ce84c100de009c00c819b032a3b247068c5518a6126a62ac06b00de36540368e67004a1adc3648e3d007a3f8411d87fb0ffa3e1c3fc88b704ca002c09182fd1f0a37141948fe71cf5314e07180e1241647d43e883e70859310e2c991511886187c4898c498cb6246a621c5930ebe01a40378c53188616342ce8c51033606845e38bfd00d201bc0358bdb03fe04740368c1701ca038c0708f73065a0ca41928c55184630b43f2843b0cfe10ac31983ff21122fa2621c06900de023404488bf189a2fa432792108ebf166c3af915112812f9e11d91d88ebf130c265858d0b2616742cd8069241a30d46248069098601ac2658bd90992311c0d0819b17f62f140ff811d02da20b4419882f1106) (q (ReplayFast.packedGroup 6 0x35b419280e501a6009c00c85b309321e1c3648353060a3582685c0d3003220f2683c1a1117d33fe182809c98ab2ecc03788bf18ca068462a4cd7869610e2632c43d0982039406988c30b61315662a84d509a63b1a62acec909a23b42461c0e101a6197c11b48bf80de230c6fb88bf058a37ba45fc19b00de230c0368de11bee2ecc070802320520c943fd8fb9117e07546328cb118aa43ec0e58de707de42ba632c19b1766230c0378df7117e07540368de12052200c436832501f6034c00c80b305fa10d41a748bf80de01ac6ad811d00da378481487fb0ffa3dac40480fb007613040a485d718ca382c66b8e0108da119404f8cb1057e375c884808d117e152c7044cd780de009c00c84970a6a155404f8cb098cb01bc07d84c1004e00642c484d11a26125c29a809f0ab232c2626c5d70291230e5f488c31766066c035806f1b26308e08e80f90076414260bc21f069d231687d8e6e91872ecc0cd80f90076130407280e101a601bc01185b10b6e14d4605865b0cbe195c2a981cd18aa230c60b84730e1e231260bc0e301c201bc0358cd71b16370480c8bc29817039406984c117fb155c2d84bbd865a0ca473e4bb380d201bc0358bdb033630dc5de8bfd03fe04740b6883310da20b42608bb3189e2fa6342858c976701a40378bfd01ca034c2d885b70f0e197c5f4804100922ecc2aa8c4097d314d4404806900de01ac5ed811d00da305c02f8bc317661554620854b17d23134611844717892fa6069801901660bf4036806f00d2305c1888c2d064a03fc1a94bc383ba2f0a5e3c0d300320c4c0594bc5811609043f64bc381e6027a5dec06f00d22ef40d08c50977b187c034806f177a2f0c5d980d300322f1405a806f00d2155c2ac8c4f099e31025e2c06900de01ac5e18bb30c3a04ec0fa81a6978701a4037806b17b604745e18be90406404c5dd4bc3808201a4037806b17b604740708023039a10a40ea8149103e208c7c3880b02da02f41ff809d1816308a5dec65522a2246a5ddc04103b60522448c8231075099e02080f30769066e71e8891178a099c26080690342066c5e38bbc84cf039406984c1178a16dc4488bbb04ce01bc036806b00d2017c00c8bc3186e304c5eb8c350ada081c222901b0f3245ec61486d3095e222463287ff175d2f164488bbb00de01a45e28c37186a130c61d4bc5977622447678bc499d301bc0348bfb1802130c5fe4bb78986306a5d8cbb709862ec2671cc2b098630c2632c087064a03d440e4c0b86020c0c61682b71815307e1928c1e979701ac0348bd909862f7a5e2c069178a2f2a60fc329183d2f3e3c987829123224471e8bcf18ca01bc0d0819b19fd31964488e3d00de34a40cb8df6979f039467180d3098216dc3c385b1179e00fc4488e3d04ce01bc10e8ce920361e646328eb499d3080407c80e501a616c4037805f0336343480d8d430ae240743fd9101115634f40438d1499c72f3c26888911c7a01bc757819b1a7d327e18280a0979f22445dd8e3d00de3a8c0cd8d3297930c947d348918996131c133856d177638f426080e501a601bc036806900be2f241038891188639442db901b0f3245ec74086d301f6327c7074891898238f45dd84c70996066c4484bc980d636040cd8ce29123224469b4bc181ca034c2d84bbb803213040138bbb1c7a2efe2f484969777399c71e819b1eea099c76a856d1cce1304230806d00d62eec4488ce91a22081c5df8c7f0a9e35141628d23011a017c7074bbf8982118444885351a1603c401c806d1a22017c69a8d06977701a42b6806b17962eec76c85470aaa081c5e48ba301ca034c2db806900da2efc02f901b0f322f3c5e091071f4247027bac2671daa399c71e806909961a140d08bbc9db3021c0468ba30a9e2f2276ace671c7a099c0378e6d1daa34fc34281a119fd3436036806f1a1a0c941628d1e9dab399c767c19b1c793aae3a386d49d3f1eac30d4e7b8e8e3d42736c4c119cb03940698ce49ccf130471e826700de009c00c85e9092e154c7368e671a523abc0cb86851bed39b60348027003217a424b855318762f0c0cb868517f1399e2608027003238f42f484970cbe154c133866300de01ac01184cb1a5a059c68183a91ccb1ed43d7861a9cc3398461b84d31d45398626684c51869391611286909c7b099c71dc66321b5383e07d83251c1b22ac7b987fb000a40726a0c06f1a82383426684cb1d7d38367588df589aa3aba6d2c2411ec5365e12e83a49aa70ca47d44c5398a616ca6a5c3051cc622c26a0c06f00d230dc61e84c9187534ee2d980270032314a69ac32504760c147d280a1094a202c42982909a3737ec2658df69a2738042658e0298931e841d04bcd80de01b473391f91cc923de71e84d51c75099e034858d04ce312447b8bc3179a06845de8069179613045e3c06b00d22eec0ff80e501a616dc0368bbf00de2f1c02f879920362f045e78d1301fe15bc3698d17095e003c0098f729a2f22147d08f131f46002c0b648f79892099c037806911ee30dc0cd8c509893454407280e100de01ac30e861f1236184c608d20b240d23de2c6915100d601a4608861d0c3e1a3448d821d02b606b41f388f6982345442c6826709820394069806d00d2304461d8c130b6e406c68d8c3e9823066c624826700d20afc6084c678f621eac30b4c498982) (ReplayFast.packedGroup 6 0x46ec6138c5717da0bec21484250856193c3b183c10fcd30560348c45009211140ff884d023a017c5fe87ed047643025fec82d02d92fbe251868f0ebe06845f48ce88db716342518069176e338c347875f034233a40cd8bef17d2213419281a119d203fc0348c45009211140d08ce9109a0f9c0ff811d00d2017c45d8fd704522ff436d8c27178a20525f7c4a30b1a1a3c3af843117de158436d4bef80d2128c5db858d19c61a3c3af81a119d2066c5f48bee98230b6c431911098130ecc8514bef834233a4426832501fe07fc5f791ea97fb01a401181d503ae43ec5f64bef8862038c070806923760f5c21246db80d2038c070856f0ada318c630910f20b61b7c36d83bb0be61eda5dbc2c50ebd21360368069176e3052251c4c1109a128c07280d317f9128e5f7884d033600ec347875f0342130403684a3194e0afc5e080f11b9e14d41628d4b1bb9128e3af82c517de2134347875f034216340cd8c09094603c407d8caa894713045e085470a6a068407280d3094630443c385b6894700ec08e8cab09460afc6e94c118076047481483250ff6200c4368353182232cc15f808d089244246524c11823a40a43fe88090076008c251809f060207540ed82bf1ba243ec6cf4c0997de1634263819b00761a3c3af81a1023a32bc25182bf1ba92fbe611819a9153021c0468cc0909b16340cd868f0ebe068461184c1098e132c01d811d00de01b46898de5109a32d415f84a31bb5213642682bf1bb521360368de50076017c11d884d0a9e0b147088df3011a11248599028894708ec04380f11fc21fec7c38f7f221205b425180c905211a3e71d858d115213340cd84cb027601ac03481a7043a1a3a5f2c06b00de482430948a98b1a01a445484c9098a2f946228bb989820394070806f00d6009c00c86131772304424b4be59152130407280d30b622ee632d91511a4d22a60cd813b00d601a445481a6975f03fc7b948a98ebe16344548bb9033604740348c5f0ac210f407080d3046e2ebc5f28f7301c201a43af843d01a608dc10181eb17dd2ee60368069183a0c945dc4be580d2040c5dcc2c518652ebe0438089177207a45f748a998ca1d7e2c6819b098201ac03488a917ae04745f28d411876130c2b08c350ebe081c6628c29184231345d78069115213040cd806b17ae04745f28d41187616342618c3518a620b40368c1300be189c6818c0904761fb4224854d1871313603488a909822f946a08c3b0b1a130c61a802700322efa5d7cc53105a3dac45480690b1a2f9461d84c3186a066c0358bd7023a1304043800324022ebc29a8c4c998b01a40358bd700da304c0138019064a040c7b986272402315629a84968ebf22a4034858d17ca1d7c61d4c53915201a42c68be51876066c0358bd7023a22fc3af4c21808e0aec6044be58982039406985b100d222a42ab8baf0a92163403488a91872159c0468535033639b461a8049088a01ac5eb811d00da304c26080e501a6017c61085b723fe1e6467a8c2917ca03d410188149843021c03680691826038c02f8025110620243f68bc50a2208ec610871f18120bd417e830f014203d46144c4383fe2f0c820880a979b039406985551a7522a645480f901f603c42c684cb179a3a1c6628d0b1bd92f3626080e501a62f343cc85b6979b22a4078858d099613040378d4118862ecc668484d81a6009c00c8499016e313435b82fd104e21341324bb3804e00642ac8bbe9153066c01d901d11522ecc5e68d410982009c00c854d177d2f360cd858d099601ac6c3811d00da395c6a087fb0076130475b808d089244245e68e30976739b445448f780d606aa462c1ff118704740b648bf840e05b2454c58d098e01b472884cb1d4e200c43687fb11523dfc26080e501c6034c0378069004a16dc80d87870f3245ec740856f0da60c9c1a98fa90eb60bf487b8e728b1b066c26080e501a601bc0368bb3117e2314729858d23f63abc2d885b720361e1c3cc8eb51d060c9c07d9029100621b41aa8431118516365d988c500de13040cd803b117e01ac6c188f71d5e03f40368e5300d2017c012858d1d66081c2b18c531d060c9481487fb1156022c04380891cea33346dd82cb06263f9a629c8c5033601ac0378d83023a22fc2c68eb3040e0384069843f046e07540b68bb3118a01bc260819b007622fc0358d8311ee3abc07e811d105a3c4c7b5880102923f842eb8d031c591636462806f09822ecc0cd803b117e23dc75786630b192f363138d0291ef01bc07280e101a6342c2db901b199a1e1c3cc8eb501e2407474183270ffa200c404886d06aa10c471f48c5917e2ecc0cd84c101ca034c037802700320b1462a8d0711ee3a5426a8e9318a601bc6858cc701e200ec29a88c50ffa4072462c0f100de00ec0118809013e028415f81d503b638a46db8303118923de68384c118aa22fc0cd8bb30076343408e88f71a162f3481487fd1ed61564626c0d3004e006405a849703aa3132672c5471de2337632a849691ef03ec01d84c100de33945e690290ffa20243fc82bf11ee344466e84d519bd344611d802700323444182853504ca1adc24c4d1180de009404f80a103b6327c17e83011b563f9c7124d0d81f600ec03784c100d6365426a8d93203a1ff4401880910da342c6468d0d0a6a028418282bf1ac13436035806f00da))) (q (ReplayFast.packedGroup 6 0x3a6c3948aaf0e822ab26b0c4b7179135661b4831e9aaf0b3427f873f0e511cb634d874d0e592e2674d8b9317121d043944d5184861b2a524ce9b14921ca26a5c363063d2ee65dc8b2092e333dc4b84d439d362e548228b909a83050c2f14d3f82864582524ca4d0e86292269ec4911a770a0c3654d3782861cac69ac7a5074134ce4db814316c534a610480ec9a4f017418f4d158f4a456a689c1430749344613c86ca94ab41148c38a549a1b3a6c5a99045169d342e30f897e9a0f187c58a4add8c3e2c8a56cce9b15ba411456c4d0584f20c7a681c59b0d2133fe11281de99eb02140d34ced84920cdc17d4ce9844a2b92671c7191799331e1048236998b09dc18f4cc186ca0c7a659ca2f1d3628ca657c5e319571e9c1d04ca586761e021fcc72b0f4a1a5c1fc8a06993f298452e904514b11ba62ff86e8992709ec812484b81fe212a648c7bb1d55322e07e91e290ef111c43b4c65810e4702631c46f232131860818cec98bb081c6ec4c5b8646341262bc5651fb5162e047858a9777047c5dd4c538086327a626c7432329310e10291bc987315bc8824c3381ee392a614c33321e9309e0208dc8984703dc62d4c2180ce3e6a60fc0391f9d2eae2af8baa8ef708543bd4bc3842a22ea1f5c041178509361f5824c983b0cfc8664c1b8436416a60cc3dd20bd20f6083883c916303c4458464d842a193260ac1592335303e10a8dac8fff014c3ff4c0b8e623cb2603c3371dc92fce5f98bff016d30163818719097d2ffe00f802117fb0bd4075852c97ef1b4c3f54bf58f4618fa5f9c0d701b20bd4019852c97e316145f7c33b01d92fb634d872a97d31cfc8944be384ba0c2a5f0c21d068611025efc62b0c252f7603b8003001e43725ecc01d0062126c424c65b09310a4e424829297ab1ed41e54bd39ede01d25e8c44509552f362bf833b0e661dfa3f5c8490fd52f2e2c2821b0fca19fa5e4c7c90b9a19cc3084bc780b2059a5e2c47521c52ce649b86bd0d2e2ce25dfcbb9163e1d045924bb98e8e1d0c58c4bb788060c3c791497994322be40a18978976b2d6423a8b3a974b00e45d2464d826e19322c5c069020a162a5d9c1051b712ec64a8895508ea254a5d7c215118d2eb635780349757111c29b850e9753100c2174ba78dc247422dcc2490b712e960788e6890af084c1ff8339077e04bc2128e97032210a42e691bf0f9218423bec42b18ba10923bdc57d0c9e19fa3afc6b10a3e1cd23a7c217085916363bd80eb0ef90ed6175831885173f740df419b86f61ea202fc6d320ed009607280d300da01ac260819b0b1a1d7c145802500be133401d84c7099635cc6c88d9b179a0b146498d7f01e216c480d85351b3a1b4c15f8d67193e215c8ea405f80d601a45f084c517722f62012c06b00d20a2c3af858d004a017c0d08bd280bf130407280d3004e00645d284c7099601ac02f81a11abd017e03581a10aa63562012c28b0ebe16340cd80250076131c2658ba7175214d4035806d00be195c90883b50aa615246b58c8b1aa2363416280870ace2f246bc43b58cb614d4260806d00d61d3c6b88c911aae153468180871786047c6cc83b51ac92ea65d384c11766155c3a74ba7898203e4265803b00d60394069806d004e00642d8874f1ae2126435b86c9058a35946be823b1fc21ff440487f9109609947118c90804b0a2c2c684c101ca034c0138019004a2e962d88bbf0e9d00960cd828b00d601a45d38ba503ba0104043806d17aa1d7c2c680e300be009429a8bc3100e405c4458be917be154c32b854917b248445ee844517a2159c288811f03fa3e9c0dd871f058a307c1f782fa974f01a4145806b18162fa45ef484b83ba33fa3f4c80b109609923a7c06b1796131c2658d8e8db707a405a468f83d20732251c851051d0ed6403844922110a2e2c6819b0ebe1a3c25186db17620a2c0d0806d00d20ed45f48bf2876b16340cd875f0d1e128c36d8bb1051606843138be90982009c00c84970a6a158408e80e501c601a402f8bff011a112468182c517e22fdc023823b02060c9400b8f731112224c1039107095e14446028c070d9a1c7c8e5428b83420474260806d00d2017c01380190e9e021c02083b518ae306c6008567089207fc0ee80f3175214d424b85d7029247ac40f8f870fd20a2c7d643b58e9e130423081a1178214d416280410c3a04740368069174e2fcc60c80f31786159c22483b5100e222c892850e974f010404b811d098201a45d48bf717fe43fc2248ba704062f8c5d58881220e406c6034bab80d2017c0118809178a027c5fa81d521f52e9e02f8ba90082025c08e806900462ff44048bc5013e2fd40ea90fb174d2ea6020811d18851d3e0d0811d098201b4034874f179a2ed45d48bab011a159c1628baf17591d3e0d0806918021d3c0348c570ace02340368c1b023a2eba5d8c6db0d1e13040138019177e153436d4baf864a213245dc64f039921360ff8bae8db71d7c34784a30db606840cd84c101ca034c0348c0b0b62197c32b9211174e18b446546db8b1a128c4268069176e338c347875f034233a407f81ff0336047402f86db17de31142228049182a22ec7eb8bfd04522f143f681d503ba309c11d8bb1178e303a45dc069004a022c04488bb184e2fb41ea879b1fee3a5a60ac0e301c201a4011802508623054045808d0112) (q (ReplayFast.packedGroup 6 0x327c74d8b2d16be18a457e846f16f1327e5a68b8997da2dde5a586ff16a11d3e2e68b7705c60b3432b8b730cb213fc64f874f171132ae65585e497132e2474d8b3d08ea179c681c1431365327e2e68b7705c60b3432b8b730cb213fc64f874f8c3a184c8c6874e993f2e245facb37171a2fb439587a30bc2178c236814312f21c044cf4b778cae2dcc5bb864717131f0c316861096f3164c29f4b7789fe0b345b64b7388aa15ec2964b6d94963a6c52c4b6584f20c6255fc44f1a210c4e1898551157d2d760e68d4696af1cfc7b34b4f8f762e1a5a2c4031687084c0e64abf86ce0c6a55dc0971d392ad67e48fe2956702240439022954f03545534aaf82fe184a556c7c90f6d2aa6074842c954f073406c80310a652a9612a86c0954335fc50e4a5f804a242a528c1770c250c4e32f831294930ce451fc213085528b61bd83a287f316a40764027804e0fe2502c5cf006926e63818b86935f05e45ef49ab9d362e524d1ce9b16dd26660d88e98932f18746bc497186ce0c7a4a0c7bd0fb11cb611580ec8e0b363c53043f981ca14ca189c65706261c146768f21059a13fc1fc8a0512e225044cc899713461cb482287290e8226bc37c89ba8e5b26e43968a2d1355268e4d1904512ca1cac0da87a522b62a924d1ca09134528ee3e686109347268c516c6a30f9a1bd24d1cabf0e5a2ad24cbce9b132e2de48228965036a2aca4ccc9410e0a33b479082cd09fe28fc74d899712ca1ca439587410d26295455681b5133d265e5a789a314922aba4a0c2cd09fe25044cb8a3b145a266251dd045170528b65548a071689265e4cb86f9145a41145bb4a2d96e62e024cbce9b16da41145b849418e0a33b479082cd09fe25044cb8aab168e266c1be81430e561a4c3d18d02932f3a6c5b687290e561d043498a5516d125c632b831307f20b344cb8971145a0b3427f8a091576363c5504a2d945a28ea51fc54d0fce0ce43d58d5105f528ee1668970945b25041668a091571265e32b8313132e0fe2504c1b51f01265e55389971686281e0a18fca940b1c1419c82fb006614cc07485a51fc61df21fcc3130cae0b3427f83f9140a28b44ae8a33036a25965fa872a87f3195c18983f90e1e0b3427f89651b261bf4503496587f229443878ced1e420b3427f8a09147628fc4b287290e56355c3a0869314aa258251fca49141528ee16684ff147e1ca43958d570e821a4c51d8a558f8e1bd2528c2cd09fe2504504870b0df2281e52a8a510e5a297a1fcc2cd09fe32cc5048e9b07f2281c51c81b512bd28265048a3d12c629260da8e9892831f043f38705867215fc17d80330a650c4e18986570e0a29245c482cd09fe25045ab8b5f208a2d9a5abc2cd09fe2d745b2872d0dfa2d5a4a0cc9f0626195c3828a49171225026bcc1790c25250617382cd09fe250457090450e5626ec34987a30f4a050c6814d438f621eac30849419e4213fc5ce8ba116fe26dc2de81430e5a2e642f1861d128202543518d3d0c2605d43e68d430069327e27f82cd06261c1432b8a491712327a6b9c2111ae304bc0e64d4d84aa1b2a6a1c45b0c22343630e85e29a070e8c2f28255172711843654b8b822a16da5c4c7c90fce15fc5e685330d46116c6b94b61883645845444a498e0a0c4c32b84ff14920b345b04b799d3641144d34b619a862d7c570cb9f1b1e2dea56cc57f15a346d42994a49a0b215fc3f0853308b611746b949b5828625f611281e48e0b29242bf857301d2036432b8d7106263c8427f854d22da1c44166897d1a1a26d43828e9b15b235345c989a715c22c5a4dacd4d171125f611b82e3059a36644da897d16ba2d0c4c88ad10cce089470d8e1f16431e2421b4ad58b7a17924d8c04f063d25f617182cd1b3226d411b871b136225f46c78ad516122b86112861f1a0526c64d88ae117162c846bc8b78936b2df44da8b610b7a050c2f1861d1b0536666598d919b22296a5b9c72d16e52dde5f68b769b2b0d8c6824d9394b628cc6c8cd8f147935368228e9b1b1e2db269cc5bd1a471a5468fc37b1f6d25f64cb89a112fa199c2cd84731d9918a63e186290c21292632b83130aa215245244d1d857a0b0c18f4a498a66116c0138f2114920d9440b87c3170b085c30d4a4989fe0b346b88ca50a6600c401081670e221c1c38d8a49063e095416082bf1a3929265248b891d3634348228b6d170a268c333874d0286353268ec533006200840b3844f1ae232947908d911b26347c68e8d2302862684872897c9a3f2e2c5908b5d16f2347c69c4d9396c22c948728b8e9a631f0c3db4d258c5a360a68ecd1d1a621e246964d2395fa2d543a3917a9a3f26c40a18b5c96371d0c3a68b1a9a3b34746928d231a3e130c5dc4d9194ae296c5278a3d143a1d1c333859b1db535c63e087e70afe14cc22d845d1ae10c4e18985a50afe0d9c3cd4d8f8b7a46226c6c0350732362e2e887b69b071f0c3e98613077e10b26c0c7c110c135fe74d8a189af3199c11284731c0d0c4e1b383129ae31f046b943138cae14cc22e845b004e35c418991970b561e6c3818f590f9235ce1fd87b686270c4c299802705c602546b98d7901d935f63338b7a9af315243cd8703083e3d626b9c5ab058204626b8c551063d35b6112868a9ad718743084895820622526b3d0ed187934e633384731a7135962bf879a955b) (ReplayFast.packedGroup 6 0x7545ae49918c5214c4227845d006214bc2bf857301d203ac0ea8f2109fe3f8c5ae82cd0e520d0c18786cb1a4a3a6c2198ada92a318a427f8995132225444df919f133e1bfc3808a1e933f294c38a8a1a932b13fc38b86f714c226fc52949919472363c526495b92b62d422a1cd991ecd098623a8f671d361d545e285430a7e098485580f71fa118a632b8628931f46144cf498da2c22a124b5cf6712d5262e32887b6930f1f448a3498384ba344a4bcc7d102f218524b4c3710f35257e5128701233e276a4aec7d102f2458a4aac3732001254e3e684b70c21254638b8a608e9f1f043f346298c521d3c38789510836254c4aa89e514f625845a64955883613fc4aa895b9ece1cfc3f387c112af29f44b089e692ab46a427f8b4b12ba2d424a9c74f0e1e254427f8a33145e254c51a49518c521d3c32c91a912aa256c4a8898712ae26a44d0847504ba38da4a8c4ff083619648d4895f1b3625a44a8495f933e25744d2495b8cb2256c4b18d9b12bd25563a7841b0c5225544bc814309fe260c6ab91611b06271a4bcc6290e9e255420d84ff028625e46cd8f670e7e1f9c3e08985a2c229da4bcc1431a8e25e404d854308da4584542871514d525e68b089c492ab13fc6cf84ff235225546cd896b948a292c4aec69b0f821f9c39f872492ab28a451189538f822d5c3f3474f8cb218a43a78955132a25744c8895309fe26fc4c7896b0dee26324b5c94f132125563a7895512d61c2c5af496b8c521d3c4aa89e5165a026c27f8b4d0a8611bc57e871516bd2556387874f0c5213fc4b5895509fe26fc4bc894f16ed25e64f386ff13c525ae51b8a2f146a3d9c3a686ff146125564f48b53129f097489c474f8cb218a43a7894f12aa261c4ab89790e1e26824aac70f0c5219643a7895509fe25ac4b689a7134a26fc53a496b89fe26244c589bf0dfe26124aac955176246724b4c96b12c30974848494f89fe25a44a7896313821bdc4df8960938313fc4b1895b12be25b623a8e9b0a860c0c5e2474f8e1e18a43a7896d13822dcc27f814313be27d404d9023036245842a184751a422a0a4facd971669277e0a189df13ea11d48b089c70bce179430e85bb2319270627f8a271382026c6cf854308da1c3450e4a25940226fc4fc496d92da1d3c0a18649206a100a4b6c70f12d927ce3e69146937f1a6c3a6872492db18a427f896d0d2e45a45158a290dfe28924b6c4ff1496288c4df809b0a8611b438a8a188e9f1c3c3a7896d13e619644c849f3859a13fc74d8659131925b63a786290e1e0b3453989f3059a13fc4b64a7389fe0b34387874f196527ce4f28b2d1b562d324b6ce9b17111d3e314870f059a13fc4f9874f0cb229cc4b1895713420974202909112d929ce32c8a731d362fb453ac6ff133d29ce74d89a492f309748bb474f93e618a45fe870f17fe2fcc16681d502ce1d3c69b814316e613fc5398b6d0c8e101453a847512f2179a53ac9df1b5a29d269bc2cd09fe34da6d6c25d14591d3e27f8d9f09fe3a6c3a786ff14952db64fa8b350136320c0f286850a8127ce38782cd09fe1c5c4f98b6d0cb226ca5b6ce9b0cb226924f9c7170e1e0b3427f89f315c63a6c56d49f38c521c5c38782cd09fe2db44f98a7393f62cf46d58b8c93e713fc1668e9b028608943238dad14e62fb437f81e5013627ca539ce9b22c229cc39583910f8a1a4c3db4dad93ee46ac59b4b6d96da367c74d86ff0e9d36ae12e830b81360c2a5fec02f00622ff26cfc9c1148e289c6c1c475141f026c2a1499780aa02d2314c717132e19643148a0f081628d46c18992956b0dec5504a0f8cb2265c4c986570cb2265c3148ab5141e360e569843706f20e7c12a83190686340e1128438941f3cec5074b6186ce0c624cbc659132e360c52c8d0316c136761a183189b331cfc82c4d838cae18a432c8d831b3226944c48d9b8d2e45a26c1c9970c52195c20584ff1b32360a4cbc6570cb218a455a8d99132d2ad61b5872906320c6c02a80b501ae042c55a4d9986ce2d9221bc225080606c421b8e9c9b2711d46bcc1431955265e32b8b730cb213fc6bc8b8d173e296459e89b3028611d429f85e7132e1a0479e8a889af318a432b865909fe360c4d28d791311360e6c18adb1af22b326c1c2251b06050c0f28437812e10dc18d4d83949628a46bcc4750a8635e48714d7f821602d221bc343086d35e612a8d65812e0c725bccbc506ce095418c4a25944628943a68f668c531c3c3144aa184aa0e7a394c5731ac918a638b86290e522d7c16684ff1d3518a6394862915420dac16686570cb213fc74d8b79130e050c2028d57a2c229d2394c629154219643948b4d1342050c2028983a2c22a0a4bcc7c31ad51ca616684ff171218a455082cd0cae19644c1836b09fe1cac39487a50e7e3f8c2c4853f0a8211b404b831f04aa0e8c38c89789307260c0a184051a8f45845394aa18c520b3432b84ff15412fd604b831e95430dac6598aa11d36289c5bcc4750a86025c552831e9543288c523874f0e521cfc7f185890e0214fc2368aa08c530b3432b8b730cb213fc314841b16f22db45fa8e9b16be3a6c4d98c9f9a7e2a225fad1a916da327c5a685cd0f9235ac5fa4c9f993e2fb45a54c9f97da267c69f8a8096f31f043f383fb0c8e46ba3a7ca4717da2912314c2cd0cae2dcc27f85cd0e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x197c4f04dd58cf61f9a608c3231821374e8a889e716be2e244a78a349ba30b346c14dcfa1be2d8a4b6c50712d937263ed8dc18f3e18ea6dcc5970d2136de12a83a89b5b1d0c6c14c4998921f6a6d5d11313d5367e1f48f5e9b3309746c8c39f0f4a1af26c1c6970e4d3606258845e8b4719ec25a861287f3168c1fc4d57896a1dfa6a8c5071ecd351e12e839e9a73141c29f4d378d0214fa692c61f08e64492686c475224932f609d8d0c9967185430b85810cfd2ffe07485b081332e2404c4bfd84fa0f847874bf381d216d25d8c5cf15592e3e2e784b308bd2e261c583e1122d2de61ef891696ef15f42974b6d8b9e1eda5a5c5730a5d266627f899892cb1c1459e49199ed62202486c34b0f1d24263a18940914b0de45504755a142100a390c74113290d261a48345103102663888659013117063a187bd0fad16e62be852c8a871cfc3f3447187221f4420185b908c70f5c7a540998e260262176c6630fcd06ee1f381ae8133197c04c865d166a28a450f8a351fe2290204cc2ed0cbe026423187d503762c2c53f8b7b1246249c4f78b310c3e11b42c985e10bce1a44344853f0b7e17040a282010a0619bc2a188a4837707542de847103762d3456e861f06f63bb44ed917d0cc61a0c58e840b23522b2466b8b26837716f41f785e3224a05040a2846d08ce29bc486890913b62c8c7768ee70cd206ec41d85438fde095c84844718b7a278459e8af314ee0dec8be8b3b0dee2cfc2cd840b1dc62b32231c65d14fa2d1c5808b5f1232279c48e8b2f06f6164c283853f0a8211c423183a1073e095c1818965023e3fbc5dd40998cba150c3908b0b14fe2dec491892713de2cc45c1861f08da164c1bd85e10bce1514344853f0f4616fc2e08145013215a4336839f04ae0c0c3f787270eaa3e8a390cb770e421c14595913516451c8659e8b4114ee28bc3de866706f618dc39087d68a872d1c5af8b2f14ea2d9a176c65f083619745b6839116960ffc4f5801f00660bb424b854296970e4420181b116ee2cc45858b4b08da187c4c385bb0bc12dde5ab8e991682141c5cf4b6d968e2d7c5978507145e106c5b34b6b8b7a3b9a5b4c01f0066125a5aec50712c92d5e2de912e96a712143654b4d8c3e29ba5a5cb8316f644645ba4b35943e187c51a4b2d8d5209b43654af1812e1512570c69b0e821c9a553c5c715592a0e1cb839900692a0619782f494f7113c2964a758a0e28ba539c3970d521eda526c507189929162cb878a947316347614a378e8e1e2a518c2ff0f1928be33391890f3e1f6a515caa10d9528963d2839e93fb1d0c392879d0fb127b62cb809b0a8127963a3878c938b0d2c4e0c5970f21268639f878c933f1d1c4cac34b0f190c4e18283a4804f009c18989c10e1e296437f899e862726844e0852f132a26844e08531004200cc013870f050e14bc1898d81083627ec5c6896115110c4e297853101b2008405b85730e2e2dec4fd8b8d167a2e7c12e92030cce0c4c72349a98cce1f6a013c7171342270429789a9004d268e4f7896114fd009e27f802714c226fc3818a52804f009c32e89a293571a6c5c349a393422704297857f0ae627f47f18531006203a407584ff16ba0b344f68e9b134626ac59b89e50cce27124f6c9a1138214bc2bf857313fa3f8c0748531006203ac5ae844f08ba27b24fec70f09fe1c0c4fe894f1449288e3338f3c93fb2e544df8b8693eb014c08480b293db1b2c187879a93d7100c19c82f493cb2d744efc2cd0e5527163d18eec9383196c01349a18caa009a4b5c05b0931256e09d91608c53026c74e42618f9a1eda013c717004e2d7c38b82608a87268417a43138a7a32f2130c70f04c2150c013862913820c4c20d84ff12b5150e387896b004e2d9c27f8f670e9a150a4c7c73f06861e6a4b5c02716a1150e3818b5884c328d4013c70f0e2e18a413091a90836009c52c8b8d172e2a2469c8b7a804f1c3c130841b235213fc4e280270f82197c3f3873f0a863d9c4c781430e4a458434d8a808a871f043f3873f235213fc4b540278a8618a413089c5062626a420d91a909fe009c39f865f1ece263c4e3c1431319009e2998033004e02543f3841d083e1ebc17a80ed0cbe2a9c201454384c213fc2a18a4a938b098431489c18a5e26a63e48860933f1c544cf42618e2e09824d3c47508e62bc24cfca47144e293c6318a1c84c30984314899e93431aa46a8499f89fe2b82130c71704c126561b3872892a30b3420142618e1e0982382c46d0c3e4492130c2610c5213fc38289511b1e13fc4f7894f133d25466c78a408e0b13fc5308b83172a28044d5825d059a424474c8a8d03623482130c9510c522654382831307de13fc17e89a11b1e098459849a196de44d459b47058c5213fc3828a40932b0c4c27f8b9516823a6c1668b78932311d42f049518e1e254431489951342050c27f89a71322365c6c789ec934f2e3c6cb89fc934313fc6c849958c520c4c29780eb01d215cc2bf8fe312a23c8439483431a4a10cc57149919b1e2daa4afc4750bc925463878991062625443148995028613fc4d08f670e9a365c27f895f0dfe363c4f549a189fe267c4df86ff1b1e2da24cfcd8f16dd26564c8831312a2265489c919f04ba277438a8a00932b1c5c5ca49918c5214bc29880eb0ae615fc019803113220bd44b480e901d6) (q (ReplayFast.packedGroup 6 0x493a5fbc56f17ed11f601f84470a7611f492ac0f100e9494e19d82fa9b83199c6e087d6a4a30b1c220524f995a075c64e4f9f848215bc7cf4da383b6368a926c92f11b2097447147e980860c143f48c52a49700f403a524986821e02252c067094a22aa923c02d0931491601c809c8247048c0de5243a22a0bca920c57d238d48fe31981cca47b4454795523b9fca0d3a91cc4490ace12a291bc0d501d216ca53dc57314f548d600e9234819f0c9c067523580621262919c03300620e6c81c523184760a42917c87d102148b6007922b802a3d8a914c82f1185489e0bc81aca44b05841d851f781f647dc03a500f80ba403c14352238abe1682910cecd006a053c1d5521f82c218bc2f8521d8afa14aa90dc7b50f5e185290cc5370f151ca639487650e69485e1b183b4a42b174430b43cd879a3d0a908c3cd0d39444e34b91130d79483e02e8fdc9f23082404881151f2148360818ffc9ef308347bc520b83da07327f4c0611fd1482637387f690df040c1a985a1113a21ba903c03b023e075c07c81bd20ee01d2902c207118548062b691d6a3ff15848eb5005822201a410d9004a3f3024c19b80eca3eb159c22484a6a3db047c0fe81bc981b134c29d8c0ca3d70bdc17982510e69478e0978bc2904300ec41051db888a13142ef847a994b1ccc65251d9821615cc2a580b5004214aa8e5c6a50e6d47162cb868ca3831d8c39b51bf81f601d28c5c80100e9436e35588ea81c31f0c46f80e111961f4447291612316050c48d40e181ca03843e491bb22ee436a8dec103087146ee32c867ea36f15bc11d8f9ea35f13fc39a51ab8e6614b28cac25d126d46361be83f4a3171f0c52f862317c946161f381aca2f7050c2f351778c56297a8b1c7c900de01ac8a3c5cd0ce6186a897c7b30f560f2a894cc130da630da889cd83222309541668318a21f02d418f484b8082212a645c561191531861938c608b17086c2c54c5381ea314a613c0f3184d0a36032828c8a0b0234282507d865241f268bc0631a2d3e7e3698f9f00bd4426268803f00e9215642a8801203a001c14850dd9916132c78988b70026001486e51058112484a189c31308710d661b4835901d943fe39f878aa1ef016c24b5027822a3efa3b5c76b204d43d620a841301d943b6042817921cb18ac0d54d5981523562866c05700b607e2860c0e701d21e0285cc17b0c2e3eb430a50b39d563b520b9c173079542c63d687af02713526048809301b603746a450af820a02da855d12103594286354826d0532094a83bc8390ff9417610d842aa0b715cc2d85051841210a2827c20d03f141162e7845ea08305d409c4b6d872239f2142c7d116d9054e1428152a06b08343aa4f8185aa3e024dfc507137d40a617f8432a04b12fc33f861aa0431d8439b501b85fe33da6c5c7cd1b154066048809308053f7604a8fdca0270cbc17b50018b9a468a7fbc32f05e52ffe06a8bfe986701146194ff184860be27f7c38b07553f7622780349fb716943cd4fd786720bea76dcedb13853f4639182dc9f9f116c295413380d604cc5024e698fb63cf47344fc983d207b40d7478586821e127d6c581097d3b6676c8a009d271ef48274e8f8712468a618cc311d1e131c7494d1b9a362fe27d4c5d1027109ce0ba81a682a709cc76681529f4f44945854fa58f9e3aac3db415382a60eaa7cdc11d1eeb07fc7b94f6f889a3b327acc37d222d3cb61e581330f6d3b9606b80d508553b6e50582d514b13b665cf82d515813b563e88d8a9d9f054c01a4ecd871a0e3c01a4eab87263aaa735c0571cd5180e4ed861f13cd17de30185f70f6d3ace06b80d90f093aae1ca80349d4715dc2d84e0f80ca383a74ad18b075e0e3401a4e878b261512741c7d10ba20e543db497982f225e430985cf097d3a063ee8f510cce2dd273ec7d11e9539d60ac83b09ce72d3453e4e6f9592187c5694e6d9656187c5b34e698f762a1a5eec06717b9399e095812d0f6d1cb6117872c9c9708342154e478262185a2cac5950f2138fe2c9846d0c3e3b2a71ec0a9063538ee3f087b6957f196432f82eb0d4a1cec39b857f157e14aa68cc4071a3138de0548369063538b615d83a89c530c145d24e2582fe185a711c0d701aa10b270fc9f904ba294a70dc299079538261ee90309c0f0ccc2164e0192da0ea26f9c5cf236a117a6f3c4751bcd37be4ff825d14b937b615583ca9bcf11cc5794de188ea11cc5754ddd8d361c9a6ecc8930a210d861b08440975b08c46e94a758f9a1edc356c6ad1759150e33185428d17198c34540998cba02624b6c26b04f600d2231c7cd053e118a238c7031721026604c915108e225b44d1cb95171a19645b78a751345374e1f3903088e345444b6865908e228044fd89ef14ea375a238d15112da374c5c486591bb22e7c52c8b7b12c22d5c54481b108e137668a8896d1ba62e2432c8ddd1bb229d45e2825d148137764a78a609bb71f442314b798b9e1ab413049b987162de24b6c96d22a202645a8840b013245445c48a4b13ee2e3432c8b6f0b7a2b6c20d8a8521be0dec5c8917d1371268e32f8b3692db374c5c4865922a225b44e189fb13de1a5c2de841b1392066c3df89f9233e1c244ed496da2a2374c5c489a31bb625b46ecc94f1bb1376e52c896108362a226ecc65f1451268e8a886591712106c4d18a409baf) (ReplayFast.packedGroup 6 0x4c7c635808923c231c403281fb10023f84637931d10314c7e2b88569190a4c8463e531da3c231c4192931c9c1f084c6358089041a31b407c821b1906085c63490b723c231c40fd856d117e383c7898c7510023f8498f4bd3898213b463c803f17a622fa990c455174d4c7e15d8c6ea63b0aec63a531ba22a0bea98cc0fb262d2f465e88c78a62f4bbc5d142b3856631c298ac4f70b6d0ab61568c76a5ef03f47f4524b8abe111c2885231856231d27f6cc751e3b0b1463b4eff86822e9c2c1802d01d9002e005800d1fd922be3c4810306420cf419c8c7118e60af46378d531e3a4c0a44ac78911291d4e64280d70aca15bc2b8856b18fe31ec6418c7d0bf2320493b84b716e63c8432d86731dfe1bfc73687531646187c5af40e398d2081c641820318d61b341998c75068232143e680eb01c6037430b84bb24624be463e8723115e31bc1238035026a3c42918c2cd0ee649da19bc6cd19020c84028805d174631bc07e84d524961fec7bf92f718e60cdc9188c70a5ef31bc36692f7053a31c297bc23d06520a4291dc11718fe15842b192f718f53b5621d8c1a9bc70c8c17f923b1bc60b6a375c33d005e04d437587b71daa1f3415146eb805e0cf4375930105454c4e63b82a718dd4c4644288871e263da40b6930f80220a42149c4cb05261b343ca8782a61b01a408780ec9feb0c941948c751fea31ca856d0392159068e192856100ce040c2c2857f190631f4046930d18da08047d18fa123ea13240d18c80a61b02342b08067260a47d47d08fa3040e061c634530ba60a31d4081803d00ea1fec43f92f1190a15fc8fa8c7ca00b15b48028c82a61303f403a5307858631da982c4cb09922e8c0cf8c80a6070bfc1a943c3878631da933c57d24cd4c061de8c769b4b022c6d252ff98e6428c63542bda5fa0af20d1c1a318ed4bf6081832d09962fda53dc54714f522be17f88aea00b159c2b08c7d18fe025480252fb8a8e31e297cc64f1e410af65d182bd18ed4bde3058c82a5eb197c5e152f3854e31da978cc75064e040c2658bf725a731c48f0c2b318ed3e7e63b818d831a06445d184cd190135ee1a087e525a61e1242bc857031231b242bc1fb03fa08046358c83031a06443058ba3190231ec26688571f423ed48f048578c16215c639885f10d635ec638833d054e0ab41f38c6f18ea109411e82ff07de0b6a6bdc60b10ae31cc63d818d1746064464084cd0c0e1834048806b1f3e32141a08cc90fca306c217843108760ff463a87b706aa1e1c6bd4f9f9f3e30e40048dbca5df0b2463b52ed8c16180464186811901455636984450ade12ba602cc050b6d1b7e36f91549d97136c5d34c5f81da1dac43085770f35311e62f8c4709963b2a62fc4c3098e317a93cc5c724f14a861b392a09b471a0c7764cf19b4633c2975c5ff0bea1eda974c0f904514b9e56989750286284a972cd3f1519488e0bb81aa9a8b488c6a2853b18fd488e29e853718f9226607e889924454b8e5da8b86a5c304747c652df83e24b72896c0f122594b760298166a5b7016c0b352238a6e488a960d2c106393f4e7e985a0a5b33dcc68b8013094d4b5e1098402a5ab085432281cea5a71ecc3988ba8a5a31edc1fd873aa59f04d40e552cd8a9a190c92052cb8d364572964c2251e9109862e38260a58f118483552c587a24132184c09b05aa0c2289bc09b02860792661c5071d3523b616a88ec9937023c049913691db025404780930122026c6618c9b0a0e06d447652c3a28a406404c87b3256d4b0600d802b06ce0a1a95fc0950126024432987b10e754af616a8d8291d3420c47451cf812a024c8e752bb9e76233a818c3e701be037404a8093046240c422083632576234404c8c5998b21ce2690c0930122348295dc40b06c6234295cc0dd01b6234421252b7812a024c39d52b58bda126a841c0930122420a7fccc211ff2310a959c03300620e6a958c2751ce94abe0a881750c4e06aa956c3110666100c10980eca5571a9401882eb073223ac1f884030afe072429552a9812602541f84d3b892634ea953c2eb076a4a9618e92a3821202d2950c27506314a7e3399058827b0e0409e83a0a0a718ac82950578afe415a7eccfd911614a6694c8a34a53b1bd438e529ba28a234294cc47514514a5e21e8c1a9fcb3f941aa5295823a05ba44fc87f113d4a4e03c92919ff647d2947c54b021615cc2d9528d81560c7a945c87f10e54a262aa8e709c8703dc8fa85391c854a1e15182caa50b03f48845283828625fa6b8cd710ea94a060d382c9035149fe33d8860a4fb341c5a8524f87ae493a93dcd0715f106ee11881baa1db0f5c87651db8092476a067c103019d49e630d86150c46474293bc6ab0e6d48663a09219230d49d635592738ede1cda937d26f19ed49c6770926f88660b346ce526d81520c7a935c4ff1b8d49a61a19112a4cf116c3258532a4cb445417a526385ce100a849c01f2125498602980ba9ac318746b050b3a16600d292fc5cd1f9d2f6e0308bdaa4bb0dfc1d04bdb80c6019c5ed523ba4763f8292dc5c724af1f440bc8616a15f0134857503f8b8e40fa927c1790355262e4c58402a493161492450218d5640826d1d2571b46493a92cc79517991a6618280150012214440487f918a6099434c84690d751a761e7869c8ec31d846e3502781260cec813525783ba))) (q (ReplayFast.packedGroup 6 0x129a005cc75263205d46348203018a0224031881b103a229c40a8fab001631dc1d9830f02de32140d890b100620074011802917a630746418bb718e60cc48f08c71048205d46348203018a00c45e987d50cde18cc31a8c7d0a6614ac38f82e107de109421e8c6d0d0a152463f4bb782ea31a45e981b1216205bc6428c75061e002c1d98c1d190600a401180ed2632080c062808900c6206c40e88a7102a20e408d8031176e1f5433786330c6a31f43998532976f2f4c759842f0e660fbc5db4c1d8052008c018801d005e1f946bd8d8d085d206e00583b3061e05bc64281b1000631ec018801d004600a45e9855d0ada159c0768c8318fa1f948e68733066310bc5418ba8801731d418791e118e2000c63d817518d2008c0148bd3001615742b0900501da435c5d188b518d9002e63a931900150c3e0b78297868232120b7d1e118e205d46348203000631ec06286d30ade0a5c0018c7b23c231c4369811b004600a45e9816f061e03bc98f931901da31fc63a85770ae631dc6418c7d0876407c7fc430f800631ec2b791e118e21b4c0ba8c690406022403180c5103620747b48889246105be0018c7b0ade478463886d302ea31a41018089018a0ecc14a800318f605d4634811b004600a45e980ef263e03b463f85770ae6320c62e8c7c82d71b8c642400b82ea31a40448203023603147c64003800605ac9778ba300061b3400583b302ea31a4018816f18ee02f410381ff0406320c6368c6b0b0210f409a8137214631cc6a98f7f0ff64bc403d416f806200a4011801d02ea002c06280030d9a05bc14b83b317a631dc1878c75087610945418f9918fe4c7c6d28c7321463ea2187c17518d24bbc5d180030d9a031408d931920c2215214bc333067231d463993191b4905be98b80c10196000c366817518d2031408d829702d901e6789880100f1000e018816f097e000c2708c7e800700c40b784bf098205d463480230052162498f800319060c3c5d18331019607fc1018c6d18d630a463a84db18f24424402889d1066168429a91b31a8920ce3c387890b223212378c03f263e22642d08c7d0a6a46ca198c03102de05d41878ba3263e12fc2608c69023641fa187c03102de4c1a001d31f006205bc25f817518d2081c2b1800309d22e8a001c03102de12fc260817518d2031408d816d1ee63c4c001918a82df05d463480c5023615742c0857b0aea320c63e8c7f040e023498f8f72801705d463480c50236002c2ae85810af615d46418c7d18fe081c046931f1f19002e98b800b18ea4c6401886f1097e1b34062816f052f3c4c42a816b8dce31c2005c00b18fe00c437884bf004600a45e9816b022e3e647df88170ea5002e01886f1097e1b34062931f0016320c2fc8c8125de2e8c198816f09aa31d44198f13061e3da44008c7100ea001c14b43318016320c2fc8c8102de3c4c26a88010661002e98f80310de212fc36685d102ea31a4062811b040e158c7c68089001631ac63881350dd91bc6260816f1e2620049778ba30de231c41878c7506634c6403d430f80522f4c0b583311fe63e64993830f18fd1bc69778ba302de3c4c40088331ed213040628c1d0de231d4060816a8de3130406286f100e930768df86f1800e0a3a0b7c17518d2046c0b7416b866605d463480c5023600c4011802917a603b498680ef02262e8c63681ff02d63e347898089000620046358075026a04dc97842ad855a31c2187c55f190a31f43788c1d061d4cc62c0857b190618d463e532f831231da983c4e9097d48c6918805ea5e313047885231802a12ba915d30517ee2e8a853cfa123e93fd6011802917a603bc98f80ed0af231fa621d22b095d1bce15892f08ddb1bb437987b6818b0c846218c85005e03147fa86e305453fd698080c4983b00bc60e872f1d05310e62180c49ef30ffc6354c43864e48c25dbcc4318f921062659316861f0dcc3bf40c5817e0c8408d8031003a008c014802f17a631c419683250652321463a8c73018a03b49868ba3061e0fbc54183ff18d6210417a8bb7102631bc853877f19061b7c2ea853318fa3f8483b8c42908331c41948c73061e0ffc018802900460074541832d190a00bc3988841190617446c6860d02712106638832518ea00a40628023185231b47fa868518fd0c3e638832518ea2f4c0148321018a008c076832918e60cb4642802f05f63cac39883691d061092062c02318e23fd463f832518ea0cb464283210b0a320c18780c51ef21a1463640c5865a32142bf8c7d0b0631ec22485851906008c1948c73064a31d406680c7018a046c018801d00520fbc54183ff18d618d4621883b1082224c28a871f176e31bc11d87ef007a4c1a187c32d190a15fc63e858318f611242c28c83065231cc1928c75018e0314190811b005e1dd417a82fb061e0fbc1ff8c6f18d608ec621883b0fde00f498b4ff5865a32145e985791fe94cb63f087310f6d4cae3f387ab0e694ca62bf872f2205032606483bf10ad4c9e2b2856f0ad631fc63d8c7d012a3e62254c56f0da612a27dfc3351f7d4c9607c80749fa30cac7e84d179a2e129a5e9cbd318fe0834636821b26471a14641531f81fa4c5a98ec4c318494c1e9838ba297a74c5c1068217042631b463490b717a6383e78988b697a7086c641821718d2084c85b820d18da03e45e98e0f18f6) (q (ReplayFast.packedGroup 6 0x4bbc5d193190fd6133464081a3108231a42fe818b0dd6320a420c1a325de2e8c7f691e118e20c9403b8c7f03d64c643f584cd190207fc63681a118ed07ae36981ea8a2b159c2b68c7d190601dc63f857725de2e8c28a84c1098e4bec2d8451580ee31fc7f691e118e20c949778ba326322fdc0f5c2971909068e7f691e118e20c9498c81a3190a15bc45341a380ee0a5c63f407789423fb48f08c71064a4bbc5d1931917a64bf40d184cb0ac232143f586cd0a2a31cc049833b01da01ac63481eb00ee023445e8ce318f914568f08c7125de2e8c7f683250ac24c6426587eb0d9a4bf464284a1034609041a0884103d631a46e68091012a31ac63e82050892320c3f28785067e1c7c42f888f05c206dc28a41eb80062f4c101820703fe31ac6418c6d03d6226632281cc90834784638808b0ac24bbc5d184cb1fda0c9498c807780c201da064c0c918ed0d4e17e835290670c8c98140c98192081c634481b8a8e16ca3efc4cb26111bce03780ed005a12fa378c3271f450af62b084c320cd068e63d8c71057a31bc0d18c8525fa4c5a15ed31f057a32142bf8c7d10824bbc5d186f323e9068e19283430afe31f42c28c831082023498f855d03462e8c01e930b1fd21bae1008c6c8dc735dc64143bd8ff63ee406b82a718de03bc5e983bd0546216c11c8de318e50cfe98c8e5e866331e401f84d51066226463e8805113a1fec7c384d5000615ec3fb8c790d02320c3058c6910660cc40b690b725ea46ca198c0cb04061bc4635430f8d4a1b2a159c6e10fee2e9c38e84590d950a5e63b82b31e3a31d463b829718da4c643c98bd300ca0c9416482bf174631bc11d87971fc20ecc3fd8fb91efe0a441a086cd0b22378c6418c73018a2f3463e42c3a1f631aa14bc3351902045498c87930af20b0c1988c730ff63ee41878c71067e0a5a19ac1150f2615e498a4331a5de2e8c2bc807b09a6133463c8c7b0dc21fda187cbd31efe354c3668341087a1dfc38f907c85874bbc5d1879317a6409c037802518f601ec7fd91f518fa2f3439986cd14f62f4214bcbd300da1b8c8fc82ab0efe31cc637871f21390a2e2268eca819b10a463540c584024402005cc6d1746030406580cd001601b40628c7118ea31dc76a83b31ee1002e0b78bd300160cd4803416f800600ac00d802d012a31f42b38c7b0dc213848e940c586822f4c036806f18e231ec45a8567076631f43f2877b085e42dc63583ef0189002e63a8c6d1746002c63881690fca05bc3bd8c7d0ace31ec2fc81a682df2f4c3f28341216e31ac06283ef260210ba005c34117a622d41d987e5085e0fbc00590b718d603160658bcb0c660a2c45b400b8c8a2f2a001c031000631ec0058c6b026a04dc062855d0ade15b42b38c85190631f432785330e5e1edc3ef877a818b002c635817518d2031408d802300522f4c1618c83052e05bc64283310b0a03b41878c7f21ae4044636884d18e90c3e14b82c3190605bc6428331061e05d463480c502361bac7ba8c6c8dd70a5c1618c83061e000c63d92ef260a2e8c37586f39112201403d46eb800631ec982816f190a0b0c6418585001631ac01891f5094e31f4222864f0a56153463c416f852e0b0c6418023001631ac3798c75202231fc0018c7b0dd631c4369830f02ea31a4062816f03fe31b4977922a8de7000c63d86eb18e21b4c1618c83052e0c3c0ba8c69018a008c014816f03fe31b49778e2f17464bf463f42978dd631c40018c7b052e0d0464286d306660ce463a8c73115e354c63f88591112441c8aa8c7d1de231e214bc297001631ac1618c830c9e31f431986eb18e2000c63d86d3221a1c8c19c8c728dd70cf40058c6b026e1bcc3758c848de7206c15a8ba300061bcc63d481b8586320c187817518d2008c0148bd318fe38bc2bb8c6d01da07fc0888ba30586320c0058c6b000631ec0ba8c69018a046c7b98bdd011a131c63e8c790c9e3bc2187c02300522f4c077931f01da15dc63f42c3a5a60c3c636881b18ea000c63d8bb7190a1b4c0ba8c69018a31dc60e80f905853076103816e861f206c63a8333000631ec5db8c850da605d46348207001631ac0628023061e4c7c63f8f9118fa4c446104bb7903631d40ba8c69040e031408d83351fea3dcc198c00b18d600c4017808b011a31cc1988c7c85870b0c5d148a78da605ba40dd319061f05d46348207000631ec0058c6b018a00c4017816f0da63214187808b011a31cc63e833b066315fc39982fb039214ca187c17518d20314103811b1ee505be748922d095d002e0018c7b02ea31a403180c50112080c8f08c71114e31d400593190d9a05bc641856d103a2224621416f8052229c63a830f00462f4c98c881b01da05bc64291e118e205d40d8800318f631a4018801d0fca2edc2b38561200a31f463f90d7174631b445a8793076632941984bb782de32143f28029061e008c5e98175036200c400e8bb7076610bc5418fa8976f02248f08c7102ea31a410188a718ea4c6400586cd018a0a52453c16f190a05d46348089000631ec062802300522f4c19a8ff5103603b408b8c7f0ac2484a40dc16f190a05d463482030112000c63d8063018a15742bf8579103a31f463f8889114d002e0b78c8502ea31a41018089000631ec03180c518ea4c6440d881d1112002c2bf857918fa31fc453c4491082) (ReplayFast.packedGroup 6 0x208c0a440e38f561ebc17580cd1332100a067c73f22fd0336175873a8193148439d40c3868243ca03bc129241500f607f86f0801b084c827400b8202203a003c447219500162c687830afe1cea001d2d318ee000c19282c518e9000e00380030192001486b85630aca320c642929718ed001600192ef019a001c08c800b18fa31b40618c7b001a31a45d1803d18e200143fd8f871efe138467586cd261e22da005c00d18d24bbc2b5856900150016636803d18e2003463492ef1746033400381190006030c63d80ef203a01dc0028c791dee1b347078854807b4c4c9778ba3019a31d4064800701de035c5e98fe10ff63ee4067803d18e5033e0648003018631ec373885a819b0324001800701ae2f4c08b932718fe32142b18c831daa31da064c0030766032463880cb001a31a400380ef25de3dc45d140c98766032c0068c69000e03bc9778ba325e631bc8ee8fe081870034634800725de15842b7856d18fe435c005cc850016320a001c00325a500f611e8de280070034634800701de035c9778ba300062f4c0668c6f047600f43fd88011f723dfc423828f076631dc0648c751bc631cc0618431087a31b40ff92e91f0a075404482c281874bbc5d18bd3019a31bc11d800701de035c01e87fb1efe0a3c1d98fb9019231d46f18c730522003463480c321460a341018c6a807b033463792ef174600f400380ef2039033615f8c7681870034634800701de4bbc5d1808b0112030c6398c6b18123dc2064c00d18d2001c07792ef1746044c63681ff1ee231dc1d9843b0192022c04492fe819300346348007022631b40ff80ef25de2e8c0308e0c80ef4bbc5d1803f000e03bc977901d174500360b580c91efe001c03b811718fe03bc06c80d725de2e8c06683b30fa2033c638836f06ca3ec40718c73072200341968c851816106c3db82930c1231ea006c0cf18e203247bf80cd07663ec4639800700ee0dbc071816b022631b407792ef17460184147800d115607f47bc416b800e48ec03b40e3819e31c40648f7f019a0ecc7d88c73000e01dc0898c6d022e31fc07792ef174643ac6378797065a321477287e52645033e1e180cd80ee0ab40038077022e31fc06780c910fe001c03b811318da045c63f80ef25de2e8c2658561187247d42568c8518fa1b3492c8c7306522f7410088570dc503263fd800700ee045c63f80ef25de2e8c8468c810c0231ec265807a80ef01dc63d860b1906180464080c90d0231fa064c07718f6182c64186011902001c08a868318d901de63a80c918e20c9406687fb10fe3dfc03b80e303d60a4400a84aa81c74bbc003932f023101de06687fb18ea0324638832525de2e8c26584cd18fe32040f585fd00ee320a066d2ef1746001c0778f9f00f5032600380d702f2032463d86090c1e092c37382a28193001c07792ef174603243fd8fe12625032663a800701de4bbc5d1887f18ee06341538c6f1fc20ef436684ad0ade05aa03bc56d10fe001c07792ef1746018425684af0996003c86b86eb1155001e7f6931900ee31ec0b780cd000e16040648c82800f001c63f807718f601bc9778ba31fda4784638931917a642fc63981a30d9a354c7bf87fb01c618048468c8081c74bbc5d191e118e2001c63f8bd300ee31ec03790bf18e6068c3668d531efe1fec9428c79096e03346348203040e31ac64180910c0a17e4076833701c5068e066800718fe01dc63d92ef17463fb498c81a318d2081c64185f91902135403d87f70661068e0038c7f00ee033e9768c7a819b0334639816f00ee31ec0378fed23c231c419292ef17464c640308bd3019e3e8c0468c7d0af642fa067c0cd18e601dc63d806f17a642fc42992ef174601847f6931902de4784638832500ee31ec2bd8c7d011a205441c858119064404433800718fe160c642878906aa10c407580cd18e62f4c06787d5085a40bc1d983ef07fe0a3c6358011266206fa067cfed23c231c4192931925de2e8c030816f00ee31ec2bd8c7d011a2074438800718fe160c64287891eb60bf42c08c8301d6033463986810eba320438f85f50bfe4992066c00718fe05bc03b8c7b1fda4784638832525de2e8c98c806117a6022c6d28fa30d9a3ed49428c79089a033467591d1097e31f464280eb0e46033c2188e4e819b4bbc5d18fed09820cfa003c29700ee31ec9778ba31fda4c6400386cd1dee31e401f80cd1ade223a066c51500ee31ec2ba80070d9a12fc22181a318fa32145e9806f217e31cc391816f0a2214d46aa4007834631f4642807718f615d45e9806f0a2a001c85f8c730e464784638824102de3fb419280031aa6214442c8fab110621c4170875b07de1e1c2d985350a2618cc0db80cc800f068c63e808d000e3fb48f08c71064a4c640d18c7d011a4bbc5d1806102de01dc63d86cd1dee31e401f8f56800f05bc7f691e118e20c949778ba3263201847b180071ead145603b84e118f5068e03b8c7b0ea601dc63d84b700ee31ec22a8575180905be03b8c7b034631fc0b78515190a15ac63e875389c233aa0d1c1a3190601dc63d806f0aca157c6428c7d012a332228acbd300ee31ec037816f190a15ac63e8f930aba42fc3a9416f8346320c03b8c7b00de05bc66441a380ee31ec0378bd30ac615c42b48c7f190a31f41a08f9280ef14548f08c7100ee31fc0f58fed064a)))) (q (q (ReplayFast.packedGroup 6 0x57c01a44ad8f9a12b2620c1fd240d1d761f3875c983b11749944c0b83fe3f7a5f7c1ff25d12f562b2920c97a7159c625485189be21425e8c53724950a8631782a090e301a44384bcd8ac24c7252dc3e1256129663f2924894af0dac18c4a4f80724952523c62724b528f60eb91ec9167188c836460983e21822326c1e70c9922463e4927e83a708440e9485982164a22429c3951e5921462ba90088fbf1cd439d858317dd1b6e0838e7087cb13646aa4353a38622445dd42bd820e1b6a144c0591e81098e2a790970cba2eca11dc889100a407202fc3012489002602f800919a5017e11d805f1efe1fec02187df187a098c1638e88801308ec02f885911121b4c15e8ea910a621ac196825505120f9475c854f00123a2416581030f120d4c85743e58476017c42c88890da60f94429886b10a20cb42b7806708923fac4598c3d1d12040c6308a3d1ec608846fe43e58476017c42c88890da6021c046800f07ca334c75c91b70dfa1c0c260928f1d7e0af47548057089e153c24c4a3d8326061c6978d89008e04743f640098da647547bf87fb116600243ef8a3c91671b4c8ea8859111222cc51ec2c71879206e2b9881a9133085409481ef113128ce3278f08944f0cec3998f6c94231eb45ea424b8496311c26684c9098a3112125c24b1422134c2678c4e94233b1c26a8c408497092c76449639c823aba42ac5bd224a215431c46318c62296238ac3470e961e32318cc6f0c62289c38a8a33098218b45e885af1c7e1c4424a47158c6228f438a8a2714ae165c60e8a111c8a19744b14a3d979a18c632f8630943b17843d186ba8c631c5c52b8963183a284438a8e450b3631ba1ecc63107b11c5651e87150e161bfc50e8a47149e187c5198c630cb6289a51ec3ed14ae31b451e861d1e02296c3338c0b17a531be38d8a1c98db1c6c50e861f0caa28ca635c59b0a871e2c2a1868898d31f244a986110826355a62ec6670d1131463f38c438e7e291261cc4e5174d308633b8860983b45b452c4083810602a408c42a182be12342f842538542094a605d1f114b530260da863a980b16143c04bd38e0e293a5e6ca27179a28745e8c70b0dfe291c6318a4e979b1c5452c4bb788c2463a125c24b1da127a61b18b6483bf050c0ef47f98ff22e643a68b9c8ff31d0c3a38b968d332e6c5d08741173d098e11d8065060a010c04388510d3220243fc87ed202a04f413149e581da19dc3ba932a93c71dbc6e349a18e761cd419d878290bb022c42e499980b64ad246ad2b308ad1f4e17882528e930df41d1433d85960a8e19e82a28db3084c21646d587521ebc3e945d98d2a45a20cac61d13c6065438d8707179a275a176c15920a5065617689cf032a1e44343843885db180c3848195134227e417689c313ce180c2ec8a0108224a7c4e489ef06f61efc2de871322e627da2ecc9f9032a2792176c195058627e417685d913ca28022ecc3df11b223543e487e70cf643d42d1c23513310bb60ca89a085871c2430141958c3a278c5e88603032a273c17689c907aa103c0bc88d911aa1c24206875d13f203b42d182c286630cc439b42ed93c627a45e88195139e180c389870913ee27e434a87bf05da280420585d913950bb63848bb713f10b0e5db8a00832b278c5e886030e1227e40ca87c91cf628020cac9e313d22f44301870913f21c4c4fb86950daa27241eb8603010a18740bc81ad21da236446a83430f0e0bb43c58589052e0b0c30b84fd09120652161c3d702f2021425084b30db20a2473e82cb05863aaa176c21d0e7e1d1c3c48a0105da1a3236ac603010a0d341a388d7068618743df8bd307c2270c1bd86d50e920ee421a92130d06089479f89590cb227ba36ac6950daa1e2c250858909fa2f76230919097a72f4c4e587bf0c06021473d8a0117ba270c1bd893704aa0b2c14483b697bb236446a8f0f0716095413d826b24422ec4358913913f52f4e3df86950bb30e0c8c885d90f512f463838bd10e36275a5e8c61d0e362f361f68f0113ba2ede3a3878b0d0247c24f4c9e313a61c6c4f349e38c3a130430f859b0c060fb43838f0113c628dc4f44ba3808a11ec917809e968b1d346ee4a7b87b6447a502c4f3092926661b7844092e313dc2d748bd8ac2437245ac659179522be3bc87e6914f01bc7b740078ad6001a438c10d232d219e2b9852a90af13846aa48558a6e1a22410c11f104121062b490ce903b36f48fa480f841a08dc06b8424832b17442e780350f6a06543f5c2991cf91e5e16a8ae08ecf04b4502475d846a3d323a9c2eb25562afc5a246f187c623d2375c12903991b8e0298d7e8c9b04a410481cc8c13041c2d9c053016906360c6908f075d14563e6829f1e9605e45b687b50f66185430b8ee50b02086c25d80ed1f4a0ccc03e82c3059512b6315900a89571cec18e857f23910be601982f305f20cec3af443d808a03cc0ec90c9037910ee1ff864c87870f8473a43bd85d60c721aac27712e1028e3b380a2867f3b341d7433787120f440ae83ac86630b341f943258b9e12ec30b42c380b2013c0d542ad87120f4473e42a784ea1a7214bc9ff0b2e2782149c5730a9614ba148c0950afa43ba147c7370a650a361938f968497311c2688c5083d71aac352871c8347021c19183011eb5063624384930bde3a520b7c7410f1505ae39f91ca8203) (q (ReplayFast.packedGroup 6 0x38045358aff15f22bec4808a930de22b0c56287750cf61d3a378c019126e09543308597148a2704771873f0686274c3a7831f043602a437883190afa42fa378c7390e6a0b343d98cf70de2285a535ca6b08ea33cc7008a6b17cb3b3c5f28cd908ea464456391250d82187412a91a124e229b266cccd90c3a3432767c47517b929ae7008a95160a16f458989d509fe29aa562c01907d243d41b7844104661982535c6390cc6310c3a749d58b7a2c3c58989d5158a104453583830f7e165c3c587a914331cfc84f49d59626437c4ea8c430e721cd416687b319ee1bc450c4e0180321c743e386ab0ede278c07287370c3215f410d90bf067248f452a8f71053e10946ac866099e746445834be588ea2f9266cc7c11e6d2f965f2919113ae480c50d4be5a24a18741f18f0097bb464454b473d8d561dbc39e4bc18176460c02a830e94bf1f048454a599602379c58a493180323362495d2831601246e0a7890a92271dbc86d490b80323802472c01904d625b43588ee491bf1ac490e449d81523afa0b5c2cd02d503963b791a681a718b4780406f8ce61852036c7c70fce1cfc1f987a50e4d009600c81631d9d0066012916d003101ae389849c80d3111423d4019a2ee01ac00c802500d210fc8c2401980da006427b8a5e80330064036806f0e32039406988cb8cbe16d2037c01900da197c5e0401997ca01bc52c806b003101be03680e501a601bc67987190cb616d2037c02500da162407280d31eea246c2db890b0c3e382410e869080db297c012806f00d23dd446f806d07a623947bc892b0e1224c434a8bdd09fa188c48d91691226197c69f88ca97bb24ac3848bdd12613de63898a5e80db01b403482cb0e261c2412a892b126e24c27bac7130e1224ac498802507ba01b4034896905953c0e118844094b30f9c01249258ac2129a460c6330a5503868148ee0804b03841eb80e1004a23041f6890a9183296449288c101c20fb448d80e107c20fb403580690c5e069c09d916111bd2966781892501c20fb432e891a929302c418f492594b224943848930924b296446087bf00de01ac5ef866301c20f8446f837b1e7a25248b189250b7a45cc389892a9eb702f403a4a5987da0382460d15111c903868a880e111be296403580691182056487248c194b23c0c03580690c5606b2070ca5900d601a4070813b21c903868a88a590c560e74037806d00d6038430b8a1111813c263da83aa94b3454452f496984aa24da47bc6ab0ede295246dc2f1080510063db840124850936313824c8b470f9c2d1424d82c20f7c7a188db11d2093246dc06911ed09360b0908111b61ed42f8805d114e196c1ef8f39071e1ebc1268f5b1e12483c01a848712d2239c3d987af0f6a3dbc3d987af0f6a29647b8c2ab2539296652c86109edf1cd439d833b24853d8e19c8c4e92d3374c11a86111d4633244b44aa588c22a92784c2a12442120c7844f5b871a236a1ecc7c507b13d5e5398d8c99271f246bf8616804700c4011919b19261a72458c539116134067ab81db03b234027abc00303ae32d2694c0911a513d363338b6e9a2f1f9c217400fa5b2003c68b464b8c9615f47e7442b81b6420c2154f4b8fa2185c63387b51e613d0623a85449e630a148594f2d972a2e445c68c4d16dd3c7662285f09e13172c90f4ee58f6e17562ea85d300693b565e392db0d953b462ac8e708aff03342bf88ea9d971a946884ec9947a41dc72f4d5b83fa080c6ad4ec78d660ba439b4ebf85d60c6a75cc57f23552fc60498bf09d67084c1fe92ce9d2b035407485b69d23110411a80c2994b1ac43598c44975314dc39249e5994a3c124d8d0911ce521c63cd87e7022213ec75142498b9a18520cec1b10cb2067419c83410c820922323c9ff140239ec4fc46418d6214a439e4249836219640ce819306720d0406e818700d21cdc39c86470f661acc748419d833e061c0c9819d021a08340348237087e1904124887101da00b404a91810e764c1c633424980d2037c29389e5085e26c432985850e721cd43d987ab0d6204e412483ca9363149c3d885d50ba6284439d82498492301c785804d1361190603484050816190475987b50baa174c5d482f11d293ace29386530b0a1cd439c87b304a21ac409c8e9580fa3c2a320c0ed21c2025495f86410f5e1ecc9684e91827201f401a48958aca2252727ce4f03f134be03a8d2f0ff5074632b81d09cbf00ec07c901c9c9f19640e94e4181160c8c7d14e33822e16da004cec51c663afc75880091cb11a663fc8698911b2f4c44691f49c7f0bac8e54e0f8ec61f9a69bceed0a0e34da706c7bb135137f607a8f729bc7166c0b74dbd897e186a6d2c215039d36262de81b51e7e178c3418f489aff1f242268c4b097d35ee042862b244d35be27f89e29aaf1dbc38e4d538036491a5c9c6931725351635186ca9a5f3e1c4624ce98afe14aa671c08f062d31fe166927680330064011806918fd32967d68c66990b06d40ef4c838c323f3c30b4c8180ba1b248324c7f82ce06aa63ec4e1174d31ee1348277006931e62de8d4098ef04ec8764c7588da164c30f85e70d2207742a241cba59e3cc40e54c7388e645ea638ce71062d31be67489b698db075c21a4c618ec64a7a627c7af0f6a4c6a625c67b21b1074609a81d0988f03a407580df15063aac2124c4582a2) (ReplayFast.packedGroup 6 0x3d5a144c01905112c4600c8c7a961300646224b058032311a3efc0190fbd255600c8954867f006419f429180320a423b3c0190ecd1ab600c86ac94eb006453a418d8032063228ac0190a29028e00c80a295ff006477f4afd80323e4a57cc01921592bde00c920e818700640614aeb8032317a574c01925592b1600c8fa4958700648164abb8032363254cc01920050d6600c8358952b006487a4a9380323e42548c01924411dae00c876a8e5b00643964a8380323f720a9c01902a529ee00c8d1894d700647664a6980323aaa1fcc01907f10d8600c836092db00644b64a6780322a0a50ac019232d205e00c881693b3006487849d3803242fa4e8c01921c1269e00c8c28902700644094979803239da4bbc0191c5d24ae00c8cc8920b0064687426f803209ba47ec0191ddd03b600c80ec806b006401a45cb8032172a071cd07016229640718d7912fd038e5798659161616f469b8b2301c6106c30189611ce514660f280b1143e23f432f897f12560894722858922c2146247eca590bce449449588df8cb22c2a3a2c76305d623f20f2c1e50c53197c2edcf3b12fd07963b480b10c52237c4bb860315e625fc3a282250136176c0f246298ed202c44828b1512ee276c5798a5912fe283c3148991224a35b427f81b10b7633f458549778716198433985cd253e2ab48d6865307fe4a82482c65914b23e9a481c7170ed123fe15d879a81c71d8c17580e311fb0f8c3f34745816223f409d874491fb29642f247698ed2454458048df971202c228cc1e5012e179c89384610836156c53485210a3214748814769a2a21da23b6c6b117611da65648b1511be1db40588b2712fe23f447f8b35125645843b448ff964e089466b87f113b523f64bf82251c8a2c8447e8a1f1256449c32b8b0a91fb08941c58cd713b610dc17582cd1b062c8a46fcac90eda02c45938af314b225fc2cb8e45231e276c3f88d7916691fc61c583e111e91db632c865f162a2c9c5798a59161646444568b1d09fe141c4f18b228ed3106c537474f926223aa3a2c3e11fdd11de1128db88373437c4ed419189fe194a058c4770e2e02c432b8b01003211dc05881b90ed21d142e687c90ce64504448929f21ea46a420a83750396194c5b98bc90c36064474841b988ee06e40588769162a1d142e687c90ce64a7c8d4873f0eda4c6c3a7836706320c6c4cb80d520c6072c83987c196e6194a3a7c74f257a2c8a3b4c65901611d3e4e88d9b13b11d160588c6108ed11e61a58d0288ef11e48b6847688f311dc0588a7b0ce64a7c2e687c12076084c10b86532642186a23bc0b10cae02c45798b270b2e43fc94f41b98162195c54a8a9b15262a4423a870717b902c60dc8717016106e65858745037202c423b847915361d3c20889db12fe29bc0da83830ed24534591476980320f7c20888d10ec61d7c3b48f1f075605740a792211262090c8e047698f660e3479591c08e9f2c544ed8a1f125609743a44479816211dc00c91451122168c87a4477960202c40dc8a9b08ee11e4585447788ee2c2a3a2c65f037111e644887c90c3a16f432f897f036a18ec23c86630ed23f0c4bc8a6e88ef16f432f8ac912fe06d472291250b12118431f84ff1576156a058d151016206e423b8a9a8b3324dc58e447796161044537865f226625fa058c0b1160111a603e924e81632c2c0dc846915362c545938b232272095456480b114de11dc2cc40b187063b847e19117059a06d44ed897f01620c72350d2690f1911a658581b9162a2a6c23486a1163a1dbc2cc46a1953611a449b86a11b121b5632f897e8d43095409d92c5143e197c49545998f9616f423cc7e70cbe198c604897e88ef1cfc4ca878d13b60d0c4a4831f12fe025c15381b52046287a234c5bd08d211dc77082cd24ea2c7223bca6d13c61dbc27f86390cc6469a234c5bd0d2a29bc1c18fb685930ce48f587f1247906e6164871703710f8e74288df23810b261648af285b33df418d42d784aa295a164cb0103721c0c58a847523222c720dcc2c903722bac57487070da906e61f181b905ae2bdc6f08a6685af06e416482d71b362bfc2838f670e821c1c57d42d783720f8c1648afd134e46443838b1883730f8c164846915f22c4458285070b7a2c4c48289031dce3bb40db81b90cc6461c3a78b0f0e7e01b439282d905ae1a8445686651e0e270423b80f51ef511a654c8a951b362a4a164caf307c6285457b8a9311fe2bf457f88fd15f2141c5358afb0f8e11a45618e9b1ece0b5439f89d30fce198c31e81b512ee006448087e70cfa19ec2d7835921ea08cc054844105920462234c507233a3a6c7b3846908f20b6416b87450b322b1477387a707e92b160db81b91ef516662cc834d0f2129ae8c38afe94cf46745844a1587c62c5423a919d1645275639f8ee88de3025c0fc43e3942a1fc44f18a1514ce16ec37883e315d11bc650a8a670fe21ec453587350e761dd404989d50de22b1456146f195f62be43788afe93ab285453387f114d6275423a8be519e527564ea8b0495db06d404d8c9894d72a547678a9294cf285438e876f13c61ec43d68fcf0c32192c07580e914aa0a7c68b47f18f5a3f3c32587f0942f085c81d4a159c021c1c7008a1715d22bac36ac5bd07c72bb45778695126e09541f18a151a3e29ec53343e387c60ec465e86d4942f))) (q (ReplayFast.packedGroup 6 0x1ed43d78fcc9f0b05fc0cb86128d5b1f3435686f4914f3e9c453436187ba0d84908838902f237b21b0c3dd088208d410683612536038c2178eb1068240243cd4361888208d4106908307160d847f78f0f02ba065c0bf90771f0a12e44854f858c26319c2c286710e523f8c7c250779aaa41b675186129bdb1f446f650678dba4baa832c44d1e2d418e355905aa0c33a5c7ea505b9b16336401a504f99d647448214e8b89a2132c745502d8aa60a2c3cd449b8062126a814ceab0d95409e0ac81baa03f15d42db4b77964e165c57948618a5e2ddc4305011a1d21cea805cfa7012a113c5944fb39f66304a803c59d03213f167d78fc4a00b16740584bb9849602c24b1c96317712ca65358b289e133c242f84e61812a147c48544c79cc2131a7f4d2f71fd203c46684fe5861e2a0c1f84fe195061cea7d9ce530996395a002c0050e6d3cde39b8739012a24c2756c05b0935148e29186529b77152482d4d5b87520e3419e43039c4232fc1818e48977b3f8426587fb1d6a36ec7568bbd1ab63a3279ac9b3157244cc5bd4ec58bce2d7a61ac48523c930b62ba8e3298570d0479a4bbf807600e40014b1b9856130c6164963977e2c6a2cec963186a167461d4e799d863adc3918e789beb37d461d84c9186d37d62668df49d53306413e8f3723c92ca60aa83aa898f131c7544b1b96362ca2744c2d513cd334e2c98b3e865b3b1461e8e891cb2334c19680fb1fca36c261ad1fb098630d2758c0eb1f65131e61e84c71d613cde3648f3707513fb62398a1c97732ee45924c6d958629a48d2433fa31a31b47e54281867e23bc14091e7075205747f6406f8b9a1f240374b5389161b2c3d885f0875f3e0c7ce433f85020ebc19f87b316a50cfe14088ef075e0cfc3d98d3ca007024c04792c1063504ce099861296cb0d0c5b240838b4e020a7fdd12b102649b4076415b82b640647fa8b089ff325543cd4ff5872e0b9c7f9c40325ae1baa7f6c48514d5098635182609fd7121c53549038cfa240a7efc85b05953d8e0588b0297ef03c45fb46e998961ba248dc38b12353aae3518eaa9a0f420c683405f81e2017a45ec0f91179312e3e48c4a962f02c458b4c0d87f63d8a255c4ab0e6d068e07a81a28567160c1594895864e2252574c08f15d12fde0228c0c801708040054163865a2fda0a9c15302c50d560578354998302ac660442da5ae10b27d8c7cd0f663ec45354fdd815e3efe18f831d06ae0bea7dbc67b18bd10ae06e842a9f6312ec37a4fa987120f3c14f8e7c9f4f09ec02d83b087bf420c1ef49d1883e10744e8490b87c229ac4854a918cf62a5246fc8df0131242e548802f12153e9610d8fc692370f8448d8fee9daf09ec76b4f9f8aee15e468b47818af21e027cbc62320d53e4e33e90589f23174430d4ec990b60c626f0c6351d91071e0e38de084d3007c134910e9f1b05dc10d8bde9f0b1bac79148c79d66084c46383aa9eff0eac246848314d53de60b1827b04d63de2176c3e105d9058e1d483b102c629aa012c025075d3de60128a6b0755294610d8a509eeb0e2c78786d98db23c8a7abc1751d553b3676683189e97041c18d4f4584fa0f0a79bc487071a055279ad0c1085d340e2d1862915290f7e1f0838b1e1e340c7f7436187be102453d823506c13cce25d8a6a9e63472c1f887750a553b962e88ee484ff09f434e426d84fe09b401a4f1d84fe00d277fc0d701d616d277ec4851a1d3bbe8858f330b693ba63528e829dcf086c33f4ee58fa242e2767cbff1e893b364cb831a9d571a9c4f24ea58b5616940764e919976156a73bc0d901d208da717cf2f1d0538061b383b49bc317543294db3a3d61ce26cfc6591b663f522d6c0d501b219fa2d3c5a70b5a03b2041c72d01da204c04141a18342062c1e54d8d884203b20b2c417083203b20aac16502a934de42485f09a53086c076451587ae14520aac155006905ce1ca81729a33103c076433784f60cda687ca6917c9343625b8a4687a329a43db426f8712466c1e8826f0751263e4a0898f0865341e1ee8fef07163c7c681c26b04f633f63b3814f14e933662e78a74941f14a406648df87160f7447a42d78d5609820c8c0b1165629bc0c88a231949064666c80b116562c545378a9b19fa237c4bf8b0114462c2c3de82d713b61f6c33186570b9a3f0c6f38af30362064450742d78cae379c77082cd05ae1b0267ecac90bb6237e0588b2b14de1ef44d488de99b302c466c4cf38e863d9a66ccb2b164e29bc54d8ee1059a250439f87470e862c7493b8b22999f1d0c3504ccb8cbe2bca3b8c7710ee603b265ec4571e210b263b182c894bf0dd479a45199f762a6a164c2c907c502c60588a5f1b3e02c452f851912fe1044537840b197a2a6a664cc4b0c2132f67e181b5194b19545854c5f8b462a5252fcc5f14be2b2462f914f1e7614644bf4c7b8b8e29d262fc6270161311e2ed8ac897e30d5c1b280ec9533035c77e49038cf603b2457c8af120614e429b8cca92073a9429e8cce915f334475b853b1d4d1da61918e488c531f2433d88ae8a331974058400d801a40ea071c891152902c6058840b01c507961b78a9881c71da438b8b0112062b243b487170ed2079428c8b350c52038a00cc01917e1311600c8d28985300647a545d5803217525f2c0191e612f7600c8f1c964300646524b198032) (q (ReplayFast.packedGroup 6 0x17d61d587b30f5e1ed4784900b1edd0bb607380d505d916ae2fa85ff1979148e15a8fb08a2f3eb490d44b18eaa03a410d8dbc8903039c06a837687bb07343aa42ed86ee4a1a126c5ab08220024126823105d909362d5840b1dae23a448580090b4609341ee84b104ea02cc29184810a2e1ebc1d58a9501d6229a28bca95082610547cf85170ab5148e12685ab0816168c76b890b00660f7433085d5152a231c29144b18b5600241ee8f1f0f6a1ecc54a88c70962148c37386608a4719dc29148df9dde3822453c0e90a2e23ba397c7c90eea3752320c673253e17547ea85290e5e29ac55645aba2da0f7400485ab1a0e1c645fe86410fe2420c46f891b1e1e3fbc204803107163c8c0e688a7049a095434c89f51372291459b49f5973a44e45c848a78a3a101c47745ab8b56191e34e82ab055916ae2d582750c8d16ae3208bbd1832002438988a70cae093438d864704aa16ac34c878b13720a5c5588b870f2e2e324dcd1390d822ce449b847516a9229e0048ded0e361c4c04290270c82191c12a88a68c8f3b5c474890b0066002404283dd07623c7c38482a31cea0b2a320c0090e3237b4320908312361ac401983dd1fde3b5c00480851a0e1d9c323852917b60ffc32985910e6923be2408bae8c8f19041c580092106246c2598f8d00620f747f78f0f13721fc476b81cd08060ce432384811cc22eba323c641071626e4841891b006200242598f8d039a100c1668d070e360f7478782550fe2191c4fa88ef19b137b6315800899b32d0418589ba8c83002438c864097b71ac4616873b000a115422789ab9dfe13f2320c3dd0c823d0c0a7869d04d60e241538ed70012103479587091bd9190660c89ab07ba0eac3d787b511ce3b5c474890b0066002482984b30c56184411a8f2b1d6224ac3208ee6935726ac1d38ed711d2242c018800919b212cc31582751dae23a448586b1006600240428bdb1cc2113c71a84fc9d230d8c3848ec9059526ae78f8ed711d2242c0048085135639d63d787b509663e947e64e359dfe38926adca8b136e2dfc8998abc93571a7400483dd0e12356a392cf6713561c92716c7af0f6a086c5c24e2585e60012704c2c109f937b667e8d1ba56e2f9267ec6b11e6e3c2c3c14c2d8a3e1cea615c57d0e71306638c800897b71ac45ed4c05a27224dc5cb4bdb8e6a1cec19d9010977b1c240044baf87f23f142ad49f597322dfc7068ba091df39ec59d830b1359234623a8b62914f23f489c87de8dcf120428b845e8b5727fc5ce8abd22862a2a004c3dd00110f3624386ca8013002416083cc897b115c30b43cd80120ec40c9925080130f3400483dd1e050f3615d83dd1cea0022196c2d512e500268b68008853b147c1f8400980120e241e6921107ba0a74704817f1bd90a7614e800904fe1c7214ecfa9001312f438784bd07ba1b9c2208009053a40b44688ceb0b56229c071820d0cae356c1968ed712162bfc12a8fef0ebe23ba2d5c5ab020e156a477c8fd22722e1c88c8b948fbf26941b0cb6f156244cc542432d86c212f41ee88d10e1e1b9c6ad827504aa0aac14e8ceb0012195c22088a7177a083481687870862065c0bf8f891e0a156c2d585a50f2629ec3ef832d175e49f2468c70309791b9e1b884bd897a41dc25e88a7053a0f7425d86e707620eac1c7896c914f024c047908306362342373c29d097a0f743568059074e09ac36e905a8d5b1b9c16544bd853a0d8400483dd185a23bc25e83b107563ebc1c788a70ab611544b644bd80120d8414e8c2d11de12f435648ef8036023c04a908311a2156c47790548d5b33ac1ae836313ea1ab413e827b20aa156c74a8f988d5b33ac1ee83a90d5a229c74844bd853a12f471983dd06ba0d8c4fa8e2d1a0e002414e87cd07ba1ed43d988a72486156c370865721792ef65e5879b14be2a4477a429d801223a414e8bbd0cae0f747048371041a356c135827b180a3fbc7d38fb717b530160cb8f8502fe1d9c5e58fdb1e192f6e758867e977b23a414e80091dae242c83e86ad87ba30d438e429d8e0600241ee829d04d609ec35683ab0f6629ac6818d0704ea0be412a86fd0f9a3dc45de873b18552ef668386570dfa13fc28f851718be3cb45d7d13911fb3cd454446ad874e33f214ec6fd1a0e06443e683dd07620ea43da87b3071e0e340ae8fcd0cae3edc77c829d06c63fdc3568fe10b390a76165829d043610ba356c35d0562301435643618cb600268b6800906c209fc7d4871c856724f489c892e801345b460c82bb05660024474836107ba0ea43d988a70d961c72004cea9056630641b1835d11d20d0c1b083dd05761c741588f0f07620ea447e87af071e0e34921815d1fca47942308a8300122ddc3c88b26801323a41ee83a90f5e0ec47e68fb7180a3c3c5d78e250b5e2ef46fa8008977b04ec30e818517b61a64762916b1a3639e471a8c3f01f22ef27e6cfcd0c353aa6159836107ba23a4754871c856730641b083dd20fe23a415d82b105660ec41d4815d1f6141fe1b0824d1a0e16bc1ee86fd092a401a60cc361183241de83b907d84fa1c7283bc3dd1ab53066474824d06c216bc1ee8d0720ee0ec41d58c1904f612540c88a6b0976167283bc8e920ee01641d3826b19f941de3e683dd07520b2c3da86e7088238960cb8e249f9b0614308436186e20d827d3cf850756) (ReplayFast.packedGroup 6 0x4ec1268b5d01621c8473e833705322f9434985fe82ab034c164871702aa1c3c5ae83e108a2413412a8719175e02c20aac16102a91c8656f8c63159917fe8cc8989153e4b24598445181a61c5c164870f16ba39d40c6c719016105561f08f4301a60b2438b87c10e1e0f840c689aa81a70f84069815484271f243398a170425055622881550e422ddc12a869d08a21c8412681551d923a7c2ff8475179e04ec2f3861d00de46447774bcf88a205543908b7704aa378a390c7130e3a09fc0aa824d08a2386439091411c5e01ba390ce1904fa0934228815507c21f040ae814f158638bc48586cb0b9e16bc5e7813b0f92113477a86170302356c6fa87209c5f05740a78ac3027609f430e8ef50d95386613e8de387c20ec25e7c975159a2b4c63a8ac885db0a8c17690c50595055622883e10caa1f040aa8161031b188c2e38f7f0be1055622886550f820f840c68389234a1a4c0aa8b5d0162466459f8b3b1bc62cf20aac27d0d4e1aa40aa904c831b1954228818d13573b145ae418d8f8209f40b0818c88a30f84126845107121db44d5919b02ba053c73e8d7b0532447401a49ab88a209fc1f08ef888a309345e78f090e360f84228862b00de1f7c70c8eef010a464423088d11c5e1cfc40781ad02ee1f243f3860b13561092784c3e1179e114477cc0d30e3911463e4827d0e26128422883b09deb11842f38b5f16b214745708b6291d31d8c4744eef956e26b45ba9133150d23464688b3e9daf1afc3d186950bca2d625bbcec916ee24dc9714ec9971a2e445c3891715c12d7659b8b8d156226945b78917036a2d7248bc91717191c8658e89db0e422c8a476c91f126a24542ec892e8f8324f446788f311b22454476892884271f2433985cd00de40ec30d82130f813b1673a80b09d53279c597809b13253a7e53e8b5f13ce450c5514e9585d22d52744c7ab238139d62ff919918c61a5c5cb4e4b9b761e6a71ac7630f36476439a4e2f8f16265414b4e1995b62b7c56685d915a5385639b87390d6214aa704c7bf070645ca702c213039d37ce01a8767024e185233cc5290cf137c62928ded8eea1cd26f3d2a700a60ef2474cdf10fcd19e633c88c70ca5114602d86a525522da4793876711d1054e35292a902a60ea422784510f5e3dba215c69d04d60934156817905360aa472581a51c5e10aa6b3c4591f9910ae3e88389049a0cdc0bc842b20ba2f943b3803508b2186a6a1c2ab04f609ac1c4824d0fa2346c1e586b102f610ac4b64d3181461cda67ec389049a0ab40bc8cfd08560a6c018814f0ba204e448d8a3e85f324c417c803499fb0cdc1c4824d055a10ac14c893117c925567c98954980f1a5436b4c038b0a26825fecc0724e901be33987c9142e01ba5e7c3e10beb058431383b104d617d2164c7630f9231841644bbd8ec60b2616487e693d7095422f42519fe60944073c9eb0dd6039c17a92d697170b345704b5b96462bcc2838b0a962733ac83a8734959f02bc01a4aa987c2071a53cce051c32134460143dd8d660f724c7c4931fd5245e55882d513ed226673b8b8a8ddf467c373cadd1fd90f7649883dd01263cda2ffc5ff153d071e373838b122e071a322c0eb1551183e2e78d308bff29dc4f09143167916668c8919d172d14765af8e891545128613e830e88bf179c8c985e085f30be4616445381ae03643c143dd8b1a24c439880dd19f907de0fb831c838f1b9c1c590831236114c01887f1049a071c3af8f7501ce14720e3c4530cae093437387f10942114c841891b038e11341c58fef0062115c377845f0ab6160c1ee80e7179d117e7aa851c838f093437390831236114c018838b038e294428e41c789421b9c841891b049a174c229845f0f56411423087c300620e2c30e85fb038e147632b83dc838f1b9c841891b006612847f7813b1e72174c0e385e71779128622986e72106246c01887f10716174c1268e610a3a3dd407383dc88bf420c7f780330ece0e2c7e6821b11321d52229c4530e2e114c38c86e72106246c1c5845307be2ff479c8495049a3fbc09d8f0f04aa1fc42e982c10b32117c250845919d6115c3dc85ff0c1e06b454c8ecf1eea1cd439f86450c3e359a322cb5122ce2d6c567898f14f1117e09d8599092a117c322824a8b332c046f3859924f519165ff86610eaa19243228d432089117e0198495027618740c2876708be2c4c2ce8de7962a379c2f34b13892a1674580445f97fe19843aa86490c8a3a7c82244538dce37b4229871b1e1e2ff4841891b07160b0422f87c308ad117e2d78f39092a3c3c12a838b0c5a092c22f86930f8637ca22fc6bd161e2c4c73d8b1688a71b9c841891b0fe209342298eff1eea1ac42d784ed09c2117c70a44538dce420c48d8bfd1bda1c74787838b04aa18ac2598e0908c2113c22990390f7238d439f87350d3138d63ec86c117293856018838b07ba12cc7c64ded87be1b9a683cb630e862d9a5aad2a506312ce659c8b5516a133665d98fde997b2e445ca8e7b170d30667e18b47036a264a5edc4bb1215174e13d8e1488bf14a42e9845e93732ac45428b8d070626e25decb6714fa288c5a34baf96722dde49b90e3172d2d562368473166d2ce62378473165d27d646c82d511e526e6558911713ed1f062fc87c091df166c5bb48e9861e2a0c7b748a79cc23dba373c24d084d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbac2164a5f8ec6297c0714a5b87ce02147484a5985d615fc8528a7a8ee70bac86d877308590eae1d58fbe94ab02c457a4a179e8e0ed24dcc6ab158926ae63b8fca92db18cc30c49218f92171c13a491b82760cda485c72f18bd23d611684a08a3f103c28f48ed8d2619e2437c78910dd1c8635b872091cf0f5c6bd46af80623b920e8c38b03a1094e357825291cb1ac461648c7804641e2453c6a31ead10f60fe843c8213042457447f18f9237523efc3bd1ab2023c0568a7b0afe1ecc49881c3208d1f4e953801d004219543e087b31686411a3e0c0cd0afe14aa3bbc2eb11d64b5c3b880048e8b1d1c8ba472188ea11bc7b146efa56646d22ffd0010b9a17fa356c7d102f61744659469d8cf62fc233cd1751ffe191e39f91ae8757014c1d543cd8c4e0f32320c5c70c4e2f7214cc2990fa517fe1e3861a8beb0f5478145d587aa08c46bd45d38926121c63643cda07e291c0bc8fad1d560f322ccce671da9148e0bc81a484a70e4c129451f8caa1282255c5850f3512862e386270fa205e4659427384e600d222ecbb310b60f9c165445182ee4612215c22d046a0d821fcc2eb09550f867ec8db087bf17441e143cfa54e015c1de43c38f92391c55643ad89fe0eb21d8d043212e0c7a1d6c73f20850eae5aa85b301ae0bea1d4c0d517e50e3e17484aa855b1e541564389805600b435a4361a55209f21adc4231b190cde313906a85f3182c27e42ed9dbe35cc30a413382661842156c79302321daa153cb3716de141c5c6428185d63a243a2427f848e328213ec7770eea03b213dc74122b909d688a8fd684d70b3427f83f08427035c1ad83391d9a0c6c2ab879a838f0fe42ad415d934a089456d41538ec63a1439a87ab038d053e20990e88047008c1ef80230e0e008c7d480230f9a2aa40a985cd228219cc135815d029e3f347998a7482a7008c0a981590cba296c7a2827504fe26e20a9c02304d605840a986fd0fbe09f4384827b042509f61f088f500461bf4554870302ba1dbc8c089e31216398422784bb0e12148c2d7900682a7008c135827d02c2054c3ef827f9d3e1c2413d427d82ba2aa401186ab0ede2ff48e78bdb14a909ae1f088e702a609ac13a89b91d3e09ec384802284f71bbc0c8427587c2239c55480230d561dbc5fe91cf14aa12ec9398275071a0e3c7d88ff712da01f4356427580460eb46c5896c84d70f8447381530bea171c31389b90be22a941d8421389422a8a0a9c6fd0045039e02b8fbe80474544011406f98623a2c58d402382a6420c1c58213054e1a74135827b17ca01bc0118931013101be0a982130d3a09ac1c583cf1e860a9c03782750cae039a13ac1530426106c67e421380de197c0a987f1042509461758ff284272aa40a9838b210601bc1f0891b07561db45d8865704a1054e037865f02a62aa41e7821304ea1c3c215421382a609d4109825504fa301465e427582a633f455442138426054e03783e104fe054c13a88f525420d9c32b87b3071a3f5c71a831e82a7191c0a9424d8ec644f47528ff882a709fc12681530e1e0a02126c24d0f92071c3b188e91d0a1c6406b835f1c950a0638c89b91d3e02c4239859884ff0f84037827f054e09d447a83790f660e3464d84510502174c48586570fbe0ab4777919108c2128423980b1010a18ac2598b8f09fa147c8ec8fbe855b2adc5318aa315561a543df8fc084ff0f84037865b05da0e2432b82ad066e0a647a1813b029e09fc1b08be505f21a4c76483a904aa1af21b0c8cf123e23cc6c4892885db01bc32b845d02ba01bc32d824d0f920f841e1836104aa17543da87b3071a229c4dc8e9f1dde464423980b1010a0bb22eac06f07c20f0c6db8360878709f44908c3525720f0a250cc1914f9117603783e120be0ec412a865706c33bbc1b0893713490d86777893706c10f0e3d98a6b09221b2a0fbc34317e9071e7b0833911d1054e32d806f80de2e241f08153038e3054037415382a601bc1f083c304ea23d44738c0d03ed0f0e8a8806f182a054c1e1825504fa11745bb818d175e26e21e1c3c300dd054e1f08153038e350c34e415380de054c52d82c882a701bc52d806f02b20f8403781530f920eac1d887b50f6619647b784a10e5e14ac8e384550e363c041608971200912861f0806f07560e3c1d8827b0f921ed43d9923d1e6e1ddc0a9845d11da3de46f8872d20a61c720a9c27d02a6128222ec65d00df0f84037908307163c3c7f7825504d609f413d813b0bfe175432081c70fa22f9439086b508ae19e492b861d0c5618b406985e708b91c8603783e10c82071c6a18f0e8c830f840378f0f04f6420c13585ff0baa09f47f7838b155a1f2433986411ace1ad2320c7c904f609ac1c5908311ca072432046798caa17fe1f0806f1fde0e2c47a8f0f04d6039c2ff8d43038d17fe1f0806f1e1e09ac8418fef04f60e2c47a80e70eda2ca4330445d9dae2d420aac6930d7901be1f0806f038e055421583e100de071c6a1806f04270f8434e81c682ab0f84037827f038d034e59c8a5880df0f8412680d3054e23d40aa806f0c56084c33987b50f921cbc81d8679097e38b2228c275244905561f080d304ea489433040d38f920f8412680d311220b240aa86730b9a231c7ea8b732206117430d8e8f142d0556069871901a60b2438b87c108a20f841c481550e1e) (q (ReplayFast.packedGroup 6 0xdbc1b8807b0aee232a03dc0c100f608c41f382c717f1030603d83e701820b1c61b858102ae036c81884112375030603d83e7116a03041638c3f0da60ac460940c187ce030445a807b03aa10c491c8885110e211c7b481631eca1a1c0ff82c717ae17f461e416398763b0c15782b91cae4754718415784620f9c2c081e5043217e40d640c180f6386c1f38c8e80f7386c1f380c102ae01ec4158eb680f70f9c1188e2500f62004423843103aa055c11481fd0ffa20243fd887f018247d41f385fd0c163abc03881d521a61a1c66f8fc91b89055e1f382311c3637e41f382310436389403d87fd101207540ab90d302c60bdc2c281e5011e32b217bc23107ce37fa0b1c1d507ce08c410d8e2500f61ff4404815721a6058c6fb8cad0b02023c0f2416384620f9c0b182b11bbd055e1f382311bf5030610d80711c3608c41f381d506c60dbc0d2815705ee030407c80f101fa33647088cb5011e07b405b81e51b5214d42c085851c163874224835d110220e444190c70a220fbc38f8723202637aa1aec4a90562379217bc23107ce01c40d2821b1c3607541b7807b0ffa20245f782f7012207b40f2892b196e16046fc835d21a637ea1aeccb102c60ac465342f797de01ec3fe88090ff6386c11881d506c60d7417b88b50b4232346448c86991b36a48698c96991332dc80b80610406431c74683ef065647ac6f590d31951168611883e71bf10bde5f7807b0ff63e1c118821b1c360dbc04781e5125615742c082f71b4e41246ae42f786c60f9c0388231034a055c1b780b700f6201444e87fb111621fc1ae8df71bfe14d422492390a221c7c3a087230b420bdc6f54bef80f6200442383e703aa10c41148bef03fa353c03d8801108e07542188bef0ffa202411883e700e2069410d8e1b06de02440f681e5125616046c28d5f192a32340b182b11911357e01c809f0a72361a643cd5f21a6321a65bce17196e00e48688e1c9c4b03e407e8dfa9c3702542be821b03c9336607c80fd1abd283e66c870f25520f4c5074cd98d4a0f4c202870f081a10443f586fd1c492efe01a8a691c352c9e6a189c294b31bf44f48d9506c609e432e8cd8936309e404c43f9a2a22c9a14ec6a51a7a195c17588eb019a0a745339057208e296496b87731dbe26e21e7c6a5157e0bac18783f901920f3a4bbd0e7163910b620d842c91ff0a0c138803490cf2efc03a4765820e265a396c067011a159c7d140e780ba039a17bc09905ed013e38c870f04863f9c19c865f1cea1c5c12a80931c96008402e804f00b2015432c81f90cba1cb43c9886712ee398439a8d550f621eac15f8e81098e26c2396c8ff0eca1cb24d8c0231d12187459a924f13613a2658080d308be2c52740c18b0c3539d604c8ff09cc3042c08a81f900b21c3c725c24300460a1a723d0470f660332720c74313fa1f7431a918c92670f9c4994e3b8e821a8258cc5c7090e124c58c442d8cae1a9471f82eb1a7a23945338341208e4b5c2168edf1c7538d612e8023140538be06b80d5084938b607a8e409c4f197432d8e709c330444082855a9beb0ff485a4d018e2202c2390c0b1162e1c8457a449b803a126a42ec0d71c4d15b6729856d1cb50196032885c93eb27d449e4cf9854e3cb2129c2e704a52176120832910b9328e6808da91a02328c67c46c58d4a2b0c3628fdc9a7710fc6c645cb8f6234ec2e54d8d9e963b325c4c24719410ec63c587910e7e0d0c1d8429b8e221bf413c87eb171205e46fa86cb225e0ac414d8319059a0bec20d86570d323a046c64df58fd612462428491006a37c63618e8297131a947658d3d1df9283e37e87d1082227a46ca8de30e2605e43f5840d080a283c17d86a51dd23b2c5898057092e2a0c2e78b890c35378e6ca89e9015e1fac206840505f61a9477e8eca9bab291c2598b089b6f1f440b94d8d97362e7c6c0c6991bb930165c682a7230d1ab61ca8c048ceb18ac47386ad045a19d42504d7b973e3b646ee8b9a9acf1a940024c038b261a32507c4110caa300a128c6b1141e09426adc9b302862d7a6accb59028626b26a1c9e702862562698c39106ce3afc82382eb0152106467e8d30893b0e4420d9047082e33f43bb8365093933f635881c312622c4405683bc99c706d45204cd3836a46324d7c52509063602356c085004610342ea90ed11ce18ac11682350cea1ab407692db096a26bc4bb84fc997b1ac44f24cb3968211d45b348ef91de334c5934ca1a22a2d52636cca118da328449b8cb313c211bc4ed4ca1994246444fc4cb384ba1ae45149199143d3286901919114a5326e2cd8a3698db2c742378b3a986b016414346758fa205e420682490eba19c433a80ec98630bfc1f94767891a3e5a0a6c1790fa243b4315814d02ae00d43b384b30c2d1fae1c987ea985b1cfc6e3429987220a6260cc7710e6d01a69458068980b17448064c03a07e291c2c08ee697fb108c7524bf5855633b452b4bf38ec6448c3f3821b1d492f6e3da8be4979f024c6714955a2461d8c448913d12a90e3e359838e975f070c2014b8998061cd25bbcebf05760ef253dce3714f52d761b18b5787ce3c0a594c41508262a5457587ab0e512c6e1b1915712152ba60da8b56958b03fc7ca4aa985d60ef405780ab11ca023c53392d713a209f428d8738954b095450b4a758ec63e4c1098424885b) (ReplayFast.packedGroup 6 0x12c41e4864520490f2607482151b7901f632b827902661b0c3d987130cbe01f4814817906df05dc6b8407d8cbe09e466081330f6610744e88e77203201f43d587b11206312c7e6407d8e260f240d7807d06dd0f2613c8713058a0c7c057836f914e2b0a1a4c6a90d4a3f5c4f4413384f21b2c099834886c31e2c1fc43579a6629721a4c559063d04ce09982b1058a09e436582c7090a1c4438986fd06ae12fc0aa853505fa15641a4435782660dbc15882c506c609e436584851a7a1c4c37e8b0506ae0d843e883ca86c30d8c1b0435782660dbc15882c504f21b2c1b187130dfa0d5c1b0c6451afe154c33d858686af34f413c86cb090a0d8c58280e906ae0f244298f0b21420b9c817867b0ef904ce1b282b1058a09e416383632096197c011813306c21eb45088853042e3b5411b852286c30d5c13c86cb090a34f438786fd06c21e0c3bf87cb25520f421b0c2790d96121469e80df14d2468a099c3630e1e1bf409986451df504ce38982790d9612145d38365058a0b1c1b1904b1a7a008c32f87e10fca04cc1b080e9160a1edc11b85d10bee3b540d243618e2609e43658485174e0dbc1b283571a7a1c3c37e877f25520fc46e682e91f2200d2099c36506ae1c3c37e81330efe29441b041338fca1f841ab836304f21b2c69e80df01d210942ac831d05ce04ca1b7c2790a9a1b2a1a4c349187e0f8466a4349a2520f8466686d3197d0a7655f829c83ef089421c81f712f905560aa8adf06923cec4d6434986de055456f83491732437c4fc436f86922e6432f8b3b06de0f545cb862f11590f5632f836f16760d245cc83d5156e24d422f80cd19fa391a22fc4ff11590dbe1b78b870cba2ed21b7c3491732197c59d85970b3a117c1b782cd172e147c2838d3917261caa2cec3d5156e117c4d8436f82aa0dbc1ea8ab708be2d9404c445f86922e641ea8ab7157e27e40aa8adf0cbe271459d43498692117c2d089f90e1a36645c3445f88be16722d0c5a107aa2adc49a8e011a6209548488a8688bf1c3c5c38b1d0b420f5455b861f08e6008c22f89eb1c01117e70f845e8c5f141c28f45a1972e16845cd865d16b2197c32c8b3b226a2dd22d0c65d16b218bc5c3865f0cb22cec2d08b748c5f008c52983d5156e18bc20d8a870cbe1964140896113f118be5cb865d16b2197c32c8b3b176a2dd469c91250b7a1a0477645a78f660fec8e0454184aa49c2265cfbb04aa49ba254c3431b410f561a48fbb19ee09541ea8343059a0bfc18c89f887ab05541b7c43315bd05560aa84cb156e101c49a840906de12a47f18ea51676169c58e862f135a0f54543840b17361ef44d48c750f722dd2254c4cb156e0f54543840b17361ef48b2415589962adc1b7840708162e6c0aa8b870ff20bac6b3415589962adc205840706de150417584a902aa00122a0c4cb156e102c3fc8b9a8997008c52984cb135a0f545438383231a06d45ba865522b62d62265c349099619745ac865916ea197c59d8541173216863868705163915061ea8a8706de132c118865f16760e0c2cb8fbb0742095409d918d19ee06c416681f90632025c1a185410f1e13fc39183f1172d132e2658b750b420f545438a230cea2e6a265c4cb0f7319545ac44cb8692132c317cb5d06dd132e2eb83d5150e0e0c1b78d590746132c77045a1970e0fbc5cb85a116b218bc27f87f10ff22e6c41588870f7222d42e6880c916b2e5c2d080230c5e2dd42838b3b0cbe2dd45298b59135a35646c4482b8b7a20ac5ba48878d2e0f5454383830f5120ae2dd87c9101b19643398653082a072a3fcc3d50ff22a1a3f8cb970b422d6438c87f1170d18be2d08b59170e2e5c3178b990e321fc68cf8b1c8c5f2e1c5cb862f16ea31345cd880d1ece1cfc3f8462f8b42195c317480d8f0e0f5454389350ff2317c5cd462f970e2cec5da88ac8b4319545ba83d5150e0e0c32e913113590dbe406836f0cb62cea1b7c62f06de16842c9882a8b431684237882b963a1c6431745a193f216848c789ac8c5f20342d089ad13f20f545438b9910562cec04d85970046294c1bd8887170e387c1d1813b18da151431792c6910f0f5454385a1101a2e644158b3b0b2e008c529837b13f226b459d809b126a151423083370276057c0a883a315863532415c65b101b0d242d08d5907aa458454347f98f7a1fe43ec45a193f20f54543802314a60dec2d08b970132445c55b45a18cba2d641ea8a870b422e1c352867517361ef428f86478cce363c32387d68ceb24d448545a193f2008c52983d512c22a1a28fc65916e90f5628f83d5046211041b189f90b422c742ce851f080a2adc60a8a5306fa187c7f69117170e283c5cb45a1882224d433a459d8cba2d6228fc02314a6101455b837d08220e8428f8d5889970b34254c25506e30d8c18c436f8e1e2e1a1aecd350e4d0d260118a52860f1c2c05842f78f7e1eec54642cf8d9212520f2c96f028629f20b1c0230c61055e327921c81b7076c020811f0112019c2b78327103220547c18809037a027c31985350a5503064068569011a03cc61388190452095c1678349060d01ee2bb8d28805b0b1c1f38231116a00b40ab90310bf2489a016c3e706e201ec26080c10b3a386c06d865f0cba058c00d802d092d058e24a87110dfa410c7db869881b73b0c61f84cb1d6903062bb8e3280f7))) (q (ReplayFast.packedGroup 6 0x117c72a400b8016044472b80d9022a1b842fc817306de396a08ac00b0222395c06c81151cb6045c72887f7089a1b3483386e50c0235a40d18e4d02260cf20d1c0d501ae03440d18cbf00ae299c5348d168347044472b8e5d0f120c9c72d820700c615940778087237222843ad871f181a068c7244117822a396c0888e5709a20dbc60941158bf2002e26081111cae03bc7d98e53021e041408680670ac2130c7268cbf1bbe39440438115100e20240218e5d064e205400583ca8087043c72680670222395c2b0810d1bbe041465f8115100e222c7dc80510512109472d80431caa2f4c3198bca8087043c726810d1bbe041465f844f053639240218116884b044472b836f821a0cf63428dde85371ccc60692670dbe4732021c0431f72021c0888e5701b20c8c84e893b00161c7c6d78e5b0c9e14ca144c1111cae036429a85391caa113c75c852d0932392438f86c9213a388208ac051043e14d429c8e55089e045424b85ed1a11087e62981178582388208ac36f10961b2471041118216044465f8c131b62087c72e8111182604546ef810b197e045c726858901de036406b87fb0ffa3ed444588090512130419e83d11cb20a6c68484251cb611f41458e510f261b845d38ceb0efe110c72a871f0a7615a4288447d8982304c030803922f215b42f6805b1c5a392423e8e2118a6405429a81d503b23c9c87d8dae88fb0b3c36485351c960bf4050442598260f4472c8039084a45e402d879312e214d462980a11c420bf418086c908a7392c724442587a217e472c43d189a6133472883618516394a19ec20103fe0f4472d8d691cb213343058e5285131ff440487fb202e044460981151bbe042c65f81171c9a035c1448d0903ba212c613805f1c420bf472490e904860fbc7f38f9d1b5d0a261448e590ffa20243fd887f043e39740888c13021632fc01c81151bbe045c72680ef01aa0cf42128e5306c213b472892011cb6117c04e901500be0bf4229445f83aa07646d7812911750d8610f8e5d0b121e4c1b044539c42289c7244425843e397422a8c7c867b39549488e5309c239549488e531caa087c72e81111826042c65f828b0f261b84728845308fa1adc0584289822a377c1e88289084a395419e8348884b04546ef821f1cba0f4414484df26410cf608a8ddf043e39741e880ef0b12045c726810b197e0444609861d0536342440088470ff6018406a80c50646392419e822903aa07646d7812921f10cf608b8e4d0222304c0858cbf068a3cec5d2429b9002211c3fe88090ff601840ee884b184e08a402f8e2105fa0d147248a270d12031472a42899ca61fec7c3821f1cba04446098061021632fc08b8e4d0512159c2b68e550bfa35a48248daf0fca1dea144c7fb10fe3ed47168e49094e30948fa84431ca239542a38eb8843f0444609810b197e00e4077829b043e45e403a821f1ca615bc19e8e5b022e39341938111182601840858cbf010e04546ef80ef0ff60a2445581fd1b5d087e10f8e59067a0d262fc8e5a867b045c72683270222304c0858cbf0072021c08a8ddf01de0d2210fc29b1ca2045c72683270222304c030810b197e00e404381151bbe03bc26993250ff6087c72d8571040222aa10fc0ef022e04440858cbf022a377c14d8e51182600e42699325043e1ff44048fb500c2393406c80d7051236bc0ec81fd17ee017c04f809d18ca3954724853505fa15bc32590e91ca60fec22a84e11e210a263fe88090ff60a6c72881171c9a0c9c0888c1300c2042c65f8039010e04546ef80ef051222ac0ff8d69025e0cf429d8e550c9e478c0e981d500be0d3e1ff8e48867b028404f830103aa43ec724428981de045c088810b197e04546ef829b1ca2087c3fe880901b203442b7856b1ca6395422a91b30a6a16a41f58ceb1e2e342430286dd1cce0a2210fc80310da1ff44048fb51c9a0c9c60980611c42212c6299015060a342429d81d503b20d3c72a8daf043e04a46328bc30ae2396a14dc1171c9a0c9c0888c1300c2042c65f8039010e04546ef80ef0536394c2b7833d1cb2133499287fb0ffa200c43f88ab101221b410081fd03fe396c6d78d69084a388480a8305182d109608881151aee04bc068860d0c0e129c221828887ab021c60980391f1d0cf608a8ddf067a0f4610083cb83fe396c1e4c5fd1ad10cf614d8e530ade045c72683270222304c0858cbf0072021c19e436f8932266429a83eb1a110a6e08b8e4d064e0444609810b197e00e404381151bbe03bc14d85f91cb60d262b882011f1d0a6e26c844d1dee045c72683270222304c0858cbf0072021c08a8ddf0536182c6b483490ad639542a38ef102ae18cc6d785af21121bdc4b58d08869307fc19ec0ef1f1d0a6e08a8ddf1cb21a0c72d41739826395c7d984d10fee3942099ce2f13a501f638982790dfa04cc354807d1b2a0d8c89580af06922b0c20283e71266229c0cf833c80fb01f409986a50d523f5c387829b0d4a1bf41a0877f01d205ca14dc07d02661a9435487ab05363f5c3f3821b02e71aa43d5827922561b1418c82c5056205cc862429b80fa09e4387912b0536109a03ec2790dfa04cc36186a70d521a943d587b30f621c4c32f870f2032330432b807d05360dbc3d990190f561ec420e86e912061f9c30d884f15b205d4567855a85370f5c14d436f86de) (q (ReplayFast.packedGroup 6 0x19346d742f39b5e05fc8248d6880d32f34022853d00d10a6e268819918250a3e9428537088e47cc3fe424f8016196c1278d551d46189c72d8e590d062abc6ef4289a3ea394a127c5ef049e39542608e51088e175c3ff8cbf008a14ec23d887310fa21fc40291f5149e394c2718c12849f196c00585730b62093c3118e58849f196c00585730b6216d42f786550c321ffc65f8e530982394427d879318263974527856f0ff621fc8eb42458c1232fa119c89f0c4108be7108c130f32393418283e083b341246d74173899a048e22485671da6293a088c70f0b5d04160fa8dde81b703dc7e9809e81a312c4439400f8a7a2e8a005c00f1cb6002c6ef811100871a1472b400b801e396c06d80d901aa035c4bc8113197e39340058d09020a20ec06882fd0602010c7248daf040a093c17981db023e41ea068c1051016035406b80d912f232fc0868c13007203440888e5701de358c45880a11ca2395429a91c6820b035406b80d912f232fc086836f1825002e068800f1cb619346d7820501b6041412280d501ae03644bc8cbf010e04346098039022639340888e57001e396c2b1800b149e3fa43fe83270646202472e8e49181a0fec179873305fa22c472a410581aa035c06c8979197e021c0868c130072044c72681111cae003c72d8563001603bc7108a4f1fd20c143fe83270646202472e8e49116202841e58e5481a318cc08281231b5e034465f81d903b6377c684810d022605cc02c82ca82e7036c3198105024636bc0688cbf03b63424095865507f9034600780db0f6a18cc09186570caa194c6d7810503aa03440838ddf03ae3424095805324c24b741d3838b14d60e3429483aa8247036c08281d51d6504160888e57001e396c0058105197e05cc6ef810d18261a042128e591ca608bc3008d690512048c1198dae85130a2441d4233822639340868c130016010c60f422f801e10947298e5b0222395c3408e59040e18046b441738222395c00781158d0a396a082c1111cae003c72d81070679010e06d87b30f5e1ed406b82fd0602010a007c1111cae003c728810518264a143fd887f179a394c2fc828f1cb1043e32686330c9e2eac72a41058222395c08681051bbe394c2fc829a820b003c7288105197e01140888e570a7a2f34440888310120452007c1111cae003c2b2856106c23972021c4011c91003e06d81111cae05cc72c85f90bfa394c6b4800f1826087c6458ddf1e2641246d7822f1d65003e729800b01de043c08684f31c9a377c0ff800f064e010a0b9c1730c3a044472b8c130466045a1fec1d5078f008c0b3428f8c3a08cc28f8dde8467036c00580d901aa035c4bc8cbf149e1fec43f8f87051e35a48248daf1d660ff46fa82330ce628fa147c0db0f66002c0888e5701b20f1c3058e53046a08bc49291f5101e388c60d84431caa0fec5e4828e85371a1c72c421f8bf2136472940db8222395c06d8e59043e32fc0838116843f0a6c728853301a2036423e80d70a5a377c4ec8e4d043e304c06d8e590016044472b8a4f225a1fec40282fd060a0c04445889d1c42392481b8f6d1cba1c7c3998bd11ca90a6e29980d101b211f406b852d1bbe2764726821f1826002c14d912c8a6711f40888e570a72395429e92cd1ca114b606d8e590a3f0444242c6871cad087e06d8e5902e704440b98e56822b041465f810d1bbe0fac68480ef01aa027c08a81d503b218cc3758dae81b711f42428e530a3e32fc29680db043e394221ecfa11799087e0888e570a7a043c726800b087a39745ea88971012087a21ecbcb0222395c29e800b0c6610f46d7864f111a395221ec1111cae14f40868ddf087a047c0cc8d0881b714b40868ddf021e393428f8cbf010e044472b84851ca61584033847d01de036402884f30a6614d429c8e55089e49040ab84970c6636bc2f681fd1a1228f406d8f831cba20641e587688a6714b4279810f1c9a147c65f81111cae1214729800b0a6638846298811113a2f54021c0431cb914ce296847d09e601442fd85f320721edc3638849106d14b62428e5308fa14b430e868a8a5b304c08884d91cad045607780d507d6027c5e981148a3f044472b847d090a394c0828c13020e377c26cc5fd117a35a2258c87f179912162fc847d8222395c06c8e5b0d0239642128e5308bf13942d5442581aa035c06c81111cae396c3428ddf12f232fc0868c130072044c726800b08be395423e8597084a397419391f71cae14f47288e4d05370bf418283011c42392402e829a88fb117c72a80d501ae03640888e570d0a377c4bc8cbf010e04346098061022639342b1800b08fa0bf418283011c4239245138f6d1cba1c7c1938789112a315c3369085113511f606a80d701b2044472b86851bbe25e465f810d1826002c896445f8222395c3428ddf0226393406a80d701b225e465f810d1826158c005844908be22c4853880a88bf044472b85390016035c17e8305060238847248f6d0e3e1444144888e884b044c726810d1826044472b85630016036429a853d07963944724844f0a5a1c7c212828910bd1096180832300ce0b7484e82391c422bdc1448e2d040a081c6d7812f1ad10f2e29a853d1d72113c728436f80160a2214dc6c91c950a267da8a4e8347180472c400b8222395c0058e5909aa304c0b9c10d022f1a1c6ef41159a12) (ReplayFast.packedGroup 6 0x197c6b941d99ad203060ff80391a12047403181dd0082023400588c5105a20bc78988091ed621141f58149028e14d429d85d71ca2014427784971d46110c72d80c10fe5074601c8d090a96066465f880b1012021c079882f03b236bc0e8860103ad0766824818f1ad1074601c8d0903a217f40ebc8c51ad107467298067007234240058e5b0ada080440a88c3064235a41088afc837f15cc00584f70b61068e01c8e5f1a11064e01c8d0903ae047c72c81931d7a304c0cb8e50833300e468485350a960fac65f403d80162bf401e83331c9900f601c8d09023e07f441d81bd0c66002c57e83411cba0ce40cc8e59007a394c22a84df1e4242f43558cba807b07f404480670ade00f20cccef11ca200e4684811f02fe3af4341881f1cb621fc3058e530ade475a0cbc44f00a213bc6724193807234243438e5702fe03e434188211cb639443058ef11ca618cc2668c40830b18cc778417f843a00e430e81a882db163c40f4167a402246475e4159a40a35a2096c1731cb101de37e905480e3392402f8e4c80b7395c60984d503463eca022ce5d064e393201fc6190c2100e601c84c100b60564728803f00e2075403b85350a9632fc022812309f6304a091ca4f01e22faa03bc07103aa016c01f85730072130400585b500ee32fc27d87991826393460f82fd060a0c04710804f1c9101de3ff805a80e300fc02d800b00e2152c2d94071807204b40ac8e510072016c2708e53098232fc52787fb10fe13dc72c92011cb6200c43687fd101201c401f8573001601dc710810f0b6a14d48968c5305fa0c0c72688170902083c10c9184821f1e1c3cc87931c9a39741938f8a80ef00e402d803f0ae6093c00580590982008c389871902ce16d40178535050e0bf4896403f80b600e401f84f71cb100fe03b81811826395402d803909821384729810f1caa00e402d84e11ca6159c0ac8e51001601dc0c08c13007e018404684c1011e048c0f881ed1bbe36bc07c93250d0607f43fd8e5b115615dc10c832101d9048e029824f00ee049c1e340779caa0564728805b007213040058d6909ee138427d8e591ca6304c01f816d024647d465f8885111216cc78988050a6a4124992888d1b5e377c319820900ed05b60ac8e51007e00e426081d517ee32fc0f881ed1bbe36bc673932482b3016c2768038821f048c65f405b9cae016c72c86871bbe05fc6b48e5700b639643438ddf02b2396c0878e51007213040b68e5309ea304c1b08c8b0c663c4c8248daf0c9e395444681230a6a09120b6c10f1ca2136c01c416990fe3e1c253801302d9056672b805b024b1a0472c410f80b6396472b83cb024a377c0c9803900b611840928ddf02b235a472b8c13250a1fec7c3888b021e0762092c46100b600e40928d6902b3060417c412580720494096c085182504960b4805b043a01c40d6405b8c5600e602d862d0071046e00585350a762ffc42e8afd1ca900e602d861d007239441278197033206146ef8c131ad203e401f811b00ea1fec7c388b7209204b40928daf02b207bc5808a1f1a8225fa0acc15900122b24722897e8237046c02d824f032e377c0c28d6903fe066460980f900723944005829b22f2395c2ba85f90f261e646aa845f1cb63974726812b0ae20c9c8828daf0cbe074460980f925ba0f5465f4171874e2f1a096c21f0229046e01c8e5100b60664609803f032e377c07c81851ad204ec08d80750ff63e1c605802301d5046e02d80391ca2002c14d9179203e395a075d161143d016e09d824f213639640118b35074245841bc8e7d1ce500e60758e53049e016c0cc8c13007212540cb81851bbe35a445e81111cad00e602d80eb1ca6304c08d8e57030a35a401c81971bbd00e66098555197e151c72a81230ace112407888a90a6a00e42578db103fe1fec2528f87111605c428887bf0d361d4436b4039982603c401c823a8237016c0758e530236377c45e81851ad1046e0cb805b823603ac729824f001639640968c13099a0cf40df8f1306de395c2b086871bbe016c4448805149e1a0465f8e5b03e24b7c1078009046d016e08d80eb1ca6016c127800b23ea129c72a844315063ab435481e705e50dbe2aa8547197e05cc72a433d81d6394c127800b21ee113c72a8173197e18246ef8683067a396a096ce5901d6002c0c981811bbe184c096833d9d461212096c05b049e046c011865f02cd046e075824f025a049c24d8db70236396475586130786185c33187c31ce63cf473641bf900213346458a4f1cae155465f411b824e35a40948daf209220b4404824f1e4e14d40758e53032e06646ef8c1301f222f472b855519b632fa075c05b049e415422684970a6a0cf46d7836f071a00bc08d812b024e35a407586a31b1503ae101844d19d612fc7d69075209e3954075855d1cb6412431a882d1072220c0df851307de0bec8b5438d80464b6a1b7c24f00b611348f4433d849e016c82a809102522b0c22684970cbe016c82a80231da9079e09481e7198e002476a424f8bde0dbc609824f1cae189c72c838d1ad2394432a92850ff63e1c343833c86df093c72b862706de39621c6c6271cb2093c72b838d1ca6182c1e5c6811cb50e363138e59049e395c1c6868702fe377a1c6c6550c4e39641278e571ad20d84609836f8326045a1b0cc8b117a3c4c19ecddf2092)))) (q (q (ReplayFast.packedGroup 6 0x342400580691bbe07740a4800f1cb615cc0388daf0c9e08547788afd1ca2177c09a8d69023a099c29a877b0f92320a09ac64f0ae6079c0e9852f05de1dec1f18efe80e301a46ef81491cb600e468481dd001e39640bf8219007a208c0c940699cb2025401c8d0900d2304c07881351ca6133452781471b5e076c4108071001e0614728414780d2304c72c81351ca61334527880110ea13fc0dd8e5b0072342432781471de239440b6c5df0c41051e27f80690376396c3278135041e15f400781d51dbe478c786413589fe01a40dd8e5b007203de30581aa80d3396401c8d09001601a422a81971ca2177c07b84e31de6051c0c38d69026a36bc0b68bba826b3c84355809504122a4c09a8c1905de414207bc069032e39442bd80391a12002c72b800f0a7a07540ed8daf0412061c6228d6901ee396c327867f083a369207bc0f70ac607ba09ac4550af63c5c6758095005e007409b81350c2a418c97c419789ba0144131406980d239440cb81ec80d3394c72c81871ad200e4684821d0bbe131411d80690d1908ee9028f15240107b672c80391a12395c00781d503b636bc0c383cb0c9e15f46078f0c82931a0c72c41478072342472c800b1aaa151c72885df08aa15ec78b8ceb028e09240a485b68377304c07880128293396c01c8d091cb239442ef865b0dfe2c0426986831826061c6ef41478c6600e4684860b0c9e35a46d7820306a5040600584e10a96355206dc0f901fe304c061c2c71c99004e72c8e550026016e3408e56802700e46848c130076002c2b985490b62130403a87fb10fe13b40058e591ca2480442b8e52801f040472680db1826003c009805d00723424061811d1ad21b2402d8c1f05fa0c0422941018576004e00980db80723424061811d1ad2395c0c78187022e3962009c013174a304a009c21f182600e468480c3023a35a408f8daf0422004c0078e5701ee010404b800b0606205c80e87fb0ffa21fc40490d31caa08ec2bd89251ca5030e00780db1cae00e46848041012e002c0808e59049e07b40618c130246293c60f85350ffa0bf47b58149028e175c1ce829b1c42087c181825d065e0ddc17c84950e3606ec4d242f98e220bce38988ee85371b2480740c3801e093c02880c309ba098e675819d0cb601da0cec44f19ba1862061ce57001e040472c824f0072342402080c30a6a098c0a4881f202e0f2c22780391a12055c92085b91b5e18cc51e819d1bbd098e127800f089e030c29a80510bae13d424b40c39cae003c12780f700723424020809f1016208c0a485d7018507b626481ed1ca5093e0808e591cae03dc01c8d090082395429c809f1016208c0a4861f001e00e468480411cae396472a8539049e304c02885d70d02396c7218e53089a13747d684970e0e197c685424f89aa048a080ce5701ee00e468480410202304c1278e551cc6434a127c1f1001d04060078e57007234240cf8ddf031e35a413180f700820be2007ce571ca2308c609800f0986133c72982f31cb1003e72b8e511846304c01c8d09001e396408082f31ca50406619843d1015003e619880b104603dc2ef8ebd0026003a06dce5701ee00e46848041049e396406d8e51099e177c619800f1016004c08040db849e39643c38e5700723424020829b089a0cf472a85390abe036c26087030d023eb472d433d849e396472b83cb0536093c01c833d0c1606a219ec29b03da113419e8c1309ba1c0c675433d812a00e46848041149e048c29a861902ae18cc0388dae8537395c1278e5907961e1c72c8e530ac200e468480410992036c29c92cd1ca9030e27a80c2849f1e1c72b80f700723424020824f05e6394c14d8e51033e07c46ef818f1caa35a417cc539118a372c04f429b8ac20a6a179c0f70072342402084e70bf2180472d8d6902b2047441688091ed630cc04f81491ca214d42eb805121290a6e29e84c301b5093e72b80391a1201046098c231ca2093c091853904c707c472a424f9cae304c6118e5101ee3ecc0f685f91caa396c8698245901620bc0acc0391a1218040ac423b8982002c0f68fb30f32206a10fcc131c4238a4726406b8a9e002c738865d0016087c02b854f089e01aa0f8c4f1089e00e468481f103da17e43008e5b1ad2081c461882d1e2620244008a4f182601440cf8ddf0c4e31541f541f183e2395c2a381be83e307c46098627018507c607b81f11ca6158401c8d090082113c03a87fb100a21fc44e84a7002608ec6b485fd1cb61a146ef844f1ca607c407b80391a12010403a8805113a15843fd887f094e004c11d818b1ad108ee6458f130ac2025400588bd209222fc6ef8daf1cb60a440ab892b066614d472e8ffd1c99087e2a78e710cba425a061d097197e03dc0f8844f1ca6158402884970a6a087c72c80c3030e045a061c0950072002c6b4861318ce06a42be8291064244146d78a33142a030c39b421f807234240cf818f1bbe35a41f581ff02d2201a0f8c44f0b12394c01c8d09098213247d98e5900a2098c0cf8627092e32fc6ef818f0a6a0fac6b4880b105e23120f6c4c10a9a07b20f7c08700723424005811d040e3dcc4618321105a311440483eb1bbd07b6675800b0c3219541f284951cae1be437b88ee80e300e468481db023e1fec3fe9017101206f401c8d0903b6002c1028e5b0afa28544d3807083cf) (q (ReplayFast.packedGroup 6 0x12400385690402023408e88c51b8620b444180451826030465f805f1c9a00f402d405f809a08e40098e550572388411e8e49062243f417a85350e3e144202dc00700160c9c72e85790d0616dc27c8e58808b3c4c40081a2807b1e643c98044802300e468480111ad223147898801007a397c609403d80b600460098e55000e15a4100808d0072342402f8c13007603e40308daf0422004472c803d0c66074c7c780698122002c19080ed0af23974195834e807b1804729803d00be304c0308daf0422024407c80391a1200ec26080131caa001c2b48201011a002c72f8f8f0ff60c8444580ed17a615e429a8e5d0b5e0c9c3cc8e4c80c3304c01c8d09002639546f0800680bf001c0c78148807b004472c803d1b5e024402f821100c2063c60940618026395400380391a12002c030803b01f201d43fd887f018a0c8407685750511017e01c8d091ad2016c609803b01f234ba02dc0111cb213ac0098e5503b232fc2aa86270222281201ec0111cb2001c0098e550072342431a8c41147a304c41d882f002b063c0eb40118d06001e72d80150026395400385671ca6087401c860b2501001e00a821d007206bc01c8d09002a39640088e510bbe396c0098e550016001c72e858b125632fc048853b04ce047c6d74007807234240088e510092396c10d800b007a15dc4e98e49043a004c72a832b000e2414048808f1b5e07e46788cbf117214ec49d40078026395472487231ca2002c72684fb0582388484e88651126001c29a85b08023396c01e8011182613bc10d800b0aee274c724801305820b1c7108e4d00b639743c983410fca1e04617859080b703fc11e80131caa00e4684800b0e4634ac62d8787205632fa008ce5b0436002c01e857713a6392400a8e590026395404680391a1203e400884cd07a2394c72e860b06563e6c6b4401181f200e4684803b1cb6086c005803d0aee274c72493250ffa20240088cbf03ba027402f830305763932008c7fd1ed61fec7dc80391a1200ec10d800b0aee274c72480131caa023c7358859125601ec48282fd03aa39748b583211c9a3f4416f909d002241a201ec015090a396200ace5b0026395404680391a1217e47298567002a00f40348fb3197e0b1c0c78e4d1ad204742c58e5d064e213201ece5b007a004c72a85f91ca6159c033808d0072342400585770b6216dc29a805b0f321e4c7268e5d01fe0c9c40a880907d6155c65f4015802a396a034c0391a120774007405b83fe0f2200ac5f91ca6004c72a8039002a342201ec5f91ca6004c72a80391a12130400ac5fd23ea01ac6b44013802600540348348802b016c65f803d1bbe00e468481dd001e00547288049002606fc29a81d1182645e40914069807a377c02d8cbf007234240ee800f0ae6004c00584df02b220b440481990b61016e2a8805b1cae00f46ef80151ca2004c01c8d0900d217e42fe8e531ad215842618c2500d73c544624069807a377c02d81151cad016e0df8012807b004c01e8cbf00b615cc2a584f72011016e72b80151ca2004c02d87fb250a067c609405b802a3944009887f1f0e2f3472985f902b2396a01ec013033e025c0438013007234240058c1301e200f40ed8daf00b615ec22a85f90c02311472d8d69064204741038f730ae230e472e405b98260054728801300723424729917910ce1fec43f8f87184a032c2b688c3079100f660980f10072342400a8e510092004c007803d22f2048c27b811a807b003c01c8d09002a3944024801310a217e429a8e5b048a027a00ac01300d607c465f401380d232fc009804d00e20054728854f09ba067200ac0b303aa01c422a857b002a36bc01e8e5b040a00e4684811f00d232fc72c8ebd103e405c0de863300b614aa059c069197e004c026803d1cb6396400580b500b7152c02d407180d232fc009804d1cb200e4684800b1ca602cc05a85350a96153c72b80711ca102ce01e8e5b1cb2394c01c8d09002a36bc08f8069197e07540b3806b1ca1004e01e8e5b00d232fc72c84ff1826004c09a80f91cae377c0808e53099a07d401c8d0910b239442ef8233240100f60348cbf0aa215f401c8d09002a36bc08f8069197e396400580b31ca200f405c80b7215e07540108c131d7a2084295881f017a18cc715403d807234240598e51009215f400a8daf023e02240348cbf1cb2002c17e803d0042013402a852b0b72304c71086330e3e01842698c411bbe0a4419082e51c9208f416e885f1f6a1fbc94284451cae0404729403d816639440348cbf001602d40ea81050072342472c80151b5e047c75e88230d0e395c01e821902fd02ce034806b197d01c606891da802b01a465f8e59012a002c0388e57024a396c2be864f042a03b48e483211ca2133c00a81d51786007405a80b30a6a0bf449583331cba39342b2886e802b01c472b8e5900d232fc0928e5b0afa193c8e48e51099e00e468485df00920854005809501da051c6b4811d1d7a207c4148fb910fe21f48ff8e530c324be429a847b002a061408b8da4830b1c7c19083ef05de0b84724414780d232fc72c80711cae049472d91e3022f07a408b412580e2049472b4135982603f400940718c92002c0348cbf00e2396c72c91d903d21a0c6ef40718a960254327821502ae0a4c01880210d6210a405b88eb04fa3ef2034ce590072) (ReplayFast.packedGroup 6 0x4003803b09820a3c2708e568017001c2728000800f003c60980010026395404680391a12002c0088e51002a396c2b4800709a6134472c8e570c0215d46b485b7023a081c01e87991ee603ec7264007802a396c01c8d09001e304c01d8001000e01e40ac40078022394400080131caa002c00385350a6e355472b4007807200446848e511cb2177c00781ab02ea488c0098e55002a396c2b48447182600ec0038ddf08f621cc43e888b100a143c4208a4f0c6636bc3478cbe802b003c00080390c1617e40d54011801e004472b80010072005472c868101ee396a00ac00f1826395c07e80391a1200ec00085f91cb640f40ac40118002002c6aa800b0002005465f8575000e377c29a8011190216dc007822e802b15546aa400f800200540038ddf0016061c6b480391a1204740098e55001e395c2af808d05160b041638e5d1c42393419381030f123dcc69582071c92396c2c08a14802b000427480391a12394402480131caa111c0078e570a6e005472c85df099e11ec43c882510e63e1c43b86330002001c6ef800b008224040c38d69023a481475e8e5b03aa083c2c082371f6e19fa020c015007241aa00ac007033e377a007c0071bbe067c00084e30aea001c6ef800f1dee014403b80118cb64022007c0071bbe003c0c38d68801f3964728800109c6001c6ef82c11c42003c65f804d1079003e01c8d09023a018c0098e55088e01240038ddf011a00443fa87ed10da20b4007401180263954223853b007234242ef8049002a11fc08e80071bbe096c0a5881f0022209a00ac0391a12001c6ef887b10e600464368f87001f481472d810f1dd500060038ddf0002061c0078c13002a45e42a980071bbe00440078c13002a45e472984cd1cb207d465f84c103aa25c43cc865d059e087a00ac0391a1200ec0098e552526394a007c011000e377c0ea800f03ea32fa008c0011ca6001c6ef80131caa00e468480111cae061c6098fb3007603f440e4011800e377c00080131caa394c01c8d09030e304c0c58e5902e6133465f91f510b22214728887502d900060088001007234246b4811d0026395472984490ace019c0038ddf011a010c8fa8015105a220c4048bd30a2218cc38f80451cb618d46d7805b03aa07a465f8041013e03d405287ed1c9a0bf411c82d31502392202dc0071bbe082410380391a1204740098e550ace02340e7819f1cb208ec2648e511cae0b1c42c80691c9a37f465f40459ca6004c72a84490ace35a40008043095e005441688830a221c7c36680450b0a1f943c240459ca6004c72a84490ace35a40008043095e005441688830a221a6c5e980110072342408e8067011a39748b586d10582388402387ed047e011431b8dae808b019c0098e55011a00e4684811d0892011c3f682390ace220c288871f07fe3f5a00ac0131caa394c6b480010892159c00880391a12047403380071bbe023400588c3252a22fc82481fb0766396c6d782c11c42011c00a8511111e1fbc11c823d1c92428c50a8e9707fe3f9c21f8677039e07d418f40158016024449580130e3e0052021c0391a1204740098e550892159c0058881110a220c7898511252a22fc824871f0766396c6d78091125600568b5843b1d2e0ffc3f18274802335a472980131caa00e46848c130076004400a91f48023004401c8d09182600ec0008d69023a004c72a8e530892159c03380071bbe02342608fb3099a396419a8e5d0086396c10388bf1b8620b441a82391106222428884af0e3e45ac3a88f7301f603c47268cbf06222a02021c00b0aa63a8a008c0391a12304c6b480131caa394c2b380431ca1000601c8d091ad2004c72a8e530ace14d40008e510a7632fc0088c13008745e40248c25002b22144448f13100a3d6c46140118072342408e80131caa159c0038ddf009a2ecc15e819f03aa36bc72c8203098a3af40b4881e800335a40008e570a6a394c0038ddf0016004465f80151826067c277906c802b004c72a812d01e200e4684811d002639542b3808d001613ac2d78ea31cb6081c01e8f72802335a40008e57000e377c0fa8858800314d401c8d09023a004c72a8e530892019c0038ddf011a002c29c8537197e394402b86db22360af40ea8daf0406004407e8103182639340cf8311062a39647248e21000208f46e14011840600e4684811d1ca6001c6ef80131caa0044416882f10721cb40de83210c6a396c10789790b0a3974193832b1c9a0c447244011840600e44618d08800f001c02180070402004c72a80391a1200447288049008a016c00a84c109f2137c6098e5301f201d47da872c802b016c0088e51000e004c72a80391a12005465f853b07d6202c404882f00c20564729401580b6011400880070402004c72a80391a12017c72980db0e5a01ac417801522f1017e02d8045002639540088e51088e00e46848049000e15a4100808d001615d430081591ad220b47898063023a220c40c87f3109a03e47268c1300be0d7c2db406b808a001c10080131caa036c853872c80c301140098e55000e15a4100808d00ce036c40a405b8292001a022c0bf007234240088e510092004c72a80451ad2016c60980610c02394c8bc881c80c3087401c81ae80b701146b480c300160c8c1938e491cba024c4274045818e0c840098e550022394422380391a12))) (q (ReplayFast.packedGroup 6 0x6645ee419f810a0524311865b09663e5c590810f031604ac7af85c7243e195402884fd0ffe442c75f92b305ae2a9c389825502aa24dc0af412b82923d7c7cb81510b8e487c150865d0cb601441878de722562d5459082e505d219041cd8b7909662e3c42d812b010a0b2c1b283a915f9062e0a48f9702a2171c90f865505421974311865b00a2060c8af818b16420afc1878de716aa0ba4320839b0966043c30786131e3216d4095418ba2ae0adc89541498b8e0a8432e86230cb601442418149033e19542f781990346062c0d58e7709b63c320d5c62319e9068e0ba8d73006a2a0c72391208317171c31189530e3219540a484830cb63c145ef921b0316186425a8aa705ca1e0c39a41998d6606620cfc1490cba196c028913b12661b6c106843f1a7608d475f82e502da10ba0ccc2e90315065e16691150f92057c47e86991b05057e5428b6f02b3288c5ca41498916057c12a871b056605640af848b0b8e1f24123808509061974311805116222c240ba92af22be069c1f38149101d057e26d865d0c46056432a87c90906122c23085c70542185c0ba8d7302be063c38d870902aa4644497418f806a299c931415f82b21f242e382a10cba196c13a8b5482b31974311865b00a2136c5288159031e3ac40af418f8906188c26d8a5102b2063c32e865b00a206640498bcf06c6065a0ccc4830b8e0a8432e865b16120b9c5aa41979c46381c638418f8b8e0a8432e865b00a244ac5aa8e97181a0ce421782e7208200d20acc62309b6294424185c70542197402884f5032e195433f818f01be3ac49578158832f188c26d85c717be18443d781750906171c150865d00a219540cb91211621065e80c815982b200d20c7c67f07ce19120afcf531f8e39c44e9831680a3063c028815f148e171c3768dda82bf40fc523858123be12fa028ca4702f201440cc818f020a1f442e384ad096609fa028c199031e04143e885c702f2057c02884ad032e067c07e8dd482bf196c313865d02f2063c3e885c720d6057c8958b5501e2445458440518cb640fc52385810c4e05e40cc9093246a354c2268b09006a015c028831f134e069a0cfc3890f6d065e32d8199031e04143e885c7030a3e5c8d2865d091a05ec8958c7b032d064e0c983aa83331c4c13c818f0b8e27cc1e641978d6a09fc0c9c01f1941063e1eb818f07260e44082865d0c4e489c09682c11f7d063e0c9818f0cb60e44082865d153239dc81f8c4f13b236320c9c4110caa23d20c7d13b02fb197488e4105820a0e4c1ca817d031e025401a8455148d063e08287b30e6a40fc32a8bca82fb057c32a8a47020a1ecc32d86190e6a0a2c52381050f6605f432d86190e6a008461c906a83171cdc674873a830f00d419b844d148d05f608283930f664adc687817d030b120c7cb417d866e04141c98395006a1ecc32a903f0fa2171c2e98a83089a1cd42f491a10c2e05f47de87631aad04160c291a502f2189c8768104830b469435986b1030a061c0af803522560adc1528e7c826b29e426a8134830f455c5844185830a00bc01480310c8105ee27887d102f6136c90a418587ae06140bd8db70062007401780290fa248546f9858124110616018862b1be226620bfc6731b3e451a0b9d2bb11f505c651a8fbb154505b60918a9482d329840b3d161151905665a18f24829704c46c54149805e00747978aba828f049c4f28e668273008c52e413594f230042698e0280bb0174463412d8cb62eca095c71d010a18ac27e4125845a1142091c0d901be1dd4003411f864608f486a411da1fe410a08dc89106b5045e14e809f8816027a08ac6670fb902fe2198435069a02fa01cd2a90071044689e8a5e821f17244d741058d5632f2081c6b305310406095817081fb0f5c3f540fb98d2416207cc7d10bfd03de1a0821281e3173c25e40db8d560f72068c3431381031e36783b68183472c1668edc80eb030405e871100ea031a065c6551601031e37e8b2b1646030e88c815480fb37740aa407580ea1c4437e8ee9255210143528391050a09b438783cf07f22cac56489db12ee265203ac7110e1e0fe403e8b2b15362c8c1be8743018e25fc8ad80c31602196c03a40c78e1e0fe403e8b2316561d0c3c5865f11dd01f6063870f141e0fe456481b90d4a0fe413c807d0d96197447783b0818f283c62340c59e762b22061c33f1591030605e871114dd02f658a8717162e0fe473d80bd161d02fe1bd89411e7a4244794857104022f9a05ec707162902e62f48494816f466423788ec816722443b18f930426204c5f940a592d22aa204fc65f085901e67b3878b0a6e1aea03bc25d06960c341d281dd19ad01d61e986fd0b5e23bc51c40718f9249e4035d2b30ed900e601c83ce80d331bc21c8ae480cf195432e85c70062229c0a8817500ce1ebc28b921480cf00c409c87b725aa073c30980e91e2d018e1cd8161131e17c2030c27d0e9d010e02189c880bf1c8c318405b9386279c5938caa809b008c50f404983ca280a022c6a70d95010e71a8a8480831dc486d403f8ca23b7a01ec227237a1a4201dc279079d00e635280cd04e20a0c9558529006900562108bfd0f35004e92f803e802300cc0108286801f02b418d400b86ce2fca003ca9120b1000600380010016136c728400b807234240058e590bbe003c60980131caa) (q (ReplayFast.packedGroup 6 0x5ce5c08b0d08e61b0412a825d13e2064c0b98b33233e02dc5be41939af226720b9c949068642620b4c0971e81056e1be8aa10297165c1878461115a0eb43c54147859a33da086c6ab021904d68c38122826719743e94131a2b2412a096caa51a2504ae8ad87a71a81048e37e8154820f28a44b3809b138502361e78255073e0de432d803980721d4a045c3ed1ebd022617590470c92459439c4087a2a2021c46681071d7623e2043d1510cb2249c04388d70112023474c9033123a004c4a54087a2a2008c470810711f2021c04590df17c624b438789428233411c1cc841f00c1036e06d80cc821b15fc1758a7a820f0234044810722da249c0868e99123904368b68089010e197446681e1020e45b4493810d12961974044808d011618fc31e85bb0d06189c3e480710816381491e8db4821b041c8b68927011202348194107a2da041c32c88cc820f041c01188e0820f2acc32a891c81d31d8c4488c611f263854140813281bf103468c40dd97c22702049c093012a037406f8c5880c74aa447f8e95006900a6014813b0cba004c087805102c219540b4806301d2199c53f80eba2c22902074cf3d14ca25bc53b82251805019e4c48225159900a6313805100261914087906b246a171c028865d0052195403380e9039a424c6a9801301d6113424c8bf1026903ae30887af0eaa109a074c0e902ee01ae30990650c29019e01480670432083c0d48d1d034d019e32a80130cfe0144322406381d629ba014c0510cba00a40098e230b6500a600980511c46065a009c65d021a018c16b806700a2004c035802922ae1aac3b78ec7006a052c32a81071b8e196c30c4107a4ea0b943b78dc711ee3994155921d1982240a031c10d0052455c028801300d61f242e386550232018c0968b0880530144009810d00e229d48a887c90046043c2e381230256195409681eb154e0e6c014810d021e2a9c5898131020e3992096c247071d018e313806700a20434009806b0f92043c2e3865b1a6e2e2495480628257048c0338051021a004c035810f0ede473c6e386ab1d8e00d4313865b033a0f7a091c0510026043403581190ede473c763864082330144087810d22a2004c035807114ea07ac55380670f92008c2e386270cb60cdc5c481470735019e0878051002604340388a7522a2171c011801f003a0e6c0334071821a44ec0b6836900e2029c662407180a20434009806b0246043c32a865b0a56278c8a880711e623a1438e406b804601aa038c10d2276196c32a812b0246004c08780510a5600d44f18071208604b2038c0230b8e2f2c996813100e1004e205865b0cba004a033c1eb1559004e3138655021a014417587c90e5e385420f8c1b05da004c723406380ce018a086d151006719740c9840b02e6064c01983650c4e1f242e3810d02ee10744818cc901d9043631387c90b8e1854083c67d0d3900ce31381930066041c3e485c7026a043408c8615083a240a08cc7c902ee05d401a841d120603b425c8610821b1f242e38627020e064c019813502b605d401a8119089a1844086831f0bde020415f8d768233189c0c9865b020e056c0d1810f0162035408687c9066e060c0c081190b5e0ab43f3860b098d068e019813502ea2b0c18d83fb154d056e0838193006604d4313865b0f92043c2e3861702b611345338abb093227cc4f2415b8b8e189c3e481930066041c5ee831b07f603c2086c1930816189c2e38e771532056c089810c82b71f24481820b0c2904360838193006604d4313865b0816043c76787c9021a3414058812d006a0c6c18f8c0d15f2115c12541358042349c32041078326102c0478627032600cc09a87c9021e041c0ad8031114e2aea0adc08f006604d401a8ac3090e3442083c193011e00cc09a810f025a041a09ac08f0042015c320412d80622f643204107811e189c0c980330cb602d4083810b2546043c0588023025a014401a815b089a12ec19b81550e3a0a8c09d879b0e7e04d41658255126e067e56d81999e76269209ac155057e2d54166813503322e341ae8a4a833311bc34a8727167904d609a919102b904d609a8bfa82b7189c0c9808f006604b432d8655016a042c01a8107021e02c43e485c70c22092c78c90390bde35dc15f83fb16a900ce31387c9021e171c00f803314e60e5c69b865502b5064e3e485c70326007c32d8b888327014431389212292023c3e48023021e171c096865b03320cdc5ee86e3032609e446a8bb88333023c313865b025a1f24011923300ae1b6c5848272832f389c19b40638c4e171c01a806315862ec20c5c36b1b1a47f20a4cce31415043e0a491510e260214384818b0cb6188c7cb8655021e06640aa819709662e3c27e86930e321ffc18f82550d7a30145c84197821e052438991510cb601442e3865d0e12062c8ab8f9702a21954150864116223fd45aa8719032d062e08781490b8e1954150865d0cb601440c584b3096e1c4c8a88367057644ac5aa864105ce065a0c5c3430cba062c2c4915106c60d9c3c880688317188c0a4818a83332d2c30c818b810a13f2087c65b0caa04ac38c810e825700cc0cc410f8292062c89d864103160f9c0a48f97031644ec590810f0966188c32d88df0255062e3118051031604ac0cf8091012a455c0be8e47057242aa0cfc1490caa188c32d85c7033e) (ReplayFast.packedGroup 6 0x21e73d8086820b09fc1fc8105032204c40588b2b017a2c8c5ad8cf2821b04344ed4131820a2bcc13f83f9018a25fc0988a9b1f760954477815b0cb22c8c579827f07f22c2c5ad8d39230e04d62308d4502a904c613f83f9018a25fc09a8105157e04c20c8c0c50cb225fa09ac0cb159209fc1fc89db020a08fa098cb23018a25fc32c8b5b0269043613f83f90196437c56441058daa031606280cb8012287c086897f020a032c4ed8009143e064454d82890caa0a0c35281911536002450f8131021a25fc06589db15e6026c1418bc103222a6c58581b504fe0f9c64e81cf246e23bc66842838196276c086897f04fe0fe432d8af3013619545ad8f06832309fc1fc80cb13b6002450f810d12fe0a0c05e840514de196c57989ed037e0642141c009143e032c6cc89da832319545ad40cb8012287c13f83f903222c8c0658b2b0162102c54d828302b62bca141c0cb1656102c54d8009143e04344bf865b140e2c02065c10d12fe002450f80cb020b2c040a181051f962a6a082c009143e10148b08a6e81970644591810d0012287c0828a6f01962a6c8b0813b2122095419b83bd0ab21f4a065c19116460414537810d07de288c0658b0a832304344bf827f07f2002450f81911536281c580828316561d0c4a0805114dd0a0e0048a1f021a25fc0c88a9b140e01c4580419184fe0fe40c88b2b050202c20c8c10d12fe002450f827f07f2101453785c11a7e199c6528b00821b197c08682831645043614780bd03222a6c0048a1f121e1014537810d12c2276a086c7df04aa04340f4428f84fe0fe40048a1f05260a3c59142938cbe0a0e32c8af303222a6c13f83f9161629342058b2a832309fc1fc8009143e06444ed828305262c8c14ac79702450a4e0048a1f03220a0c13f83f9051f283c53781bf19950a0e14489da8323002450f827f07f23eec0c882551646197c6a58af311de025c0a585450cba034a0c8c3ef04fe0fe432f828103220f4c32e81cc85031bf44f48b8b02a909fe1408283080a2b242ed827f16160a0c0118a1f05020a3c4ed841b16561c3c05e829184ba0e7c3d089a8851f0a0c140890f1a6209fc585870f01622cac333828f0cbe2d6a147c28304fe2c2c4188290850729bc38780b116561ef413f89a916150a06141870f0502276c13f80b116560a4c4bf828f06d617d2149ca9b16162ba4148c05116010a3e5648a9b0046287c14084cb13b50a060118281143d0a2667d80bc85071c3c0c8427f84fe0132140c70f017a097428c40cb9536002450f897f06fa456c065427f8cae1c3c32a8af30cb202f45808d9312fd08be117915116bd08be0118631045e26cc6ad8c9f004618c47e5841b157108be35b871b031a02c20e0c76311d21c64199833922463a14117885c8233156c32b8461224a04ca04ac39711b5018617581c1063a3afc1b2827700c2391c04a811880c30bac0e0831d04ee3afc1b2809100c1070604780a9015a0464030c1c303820182138c81304e109ce1b382719c7a2baa133c42102362244211836d01520b647fd42538f56094a132cfbb1571098e34a869b1719094e3f088ea8493454411a8249004605b458d88e3125e49346c8424f956209745054249a55210ac11a8006848b008c3778530805b00b45ab423f86961e1c179879084771d640f64239841a381a119c9671e76284a117c5490f35087e54c8e77188a08dc20c903484330db49464015979e005210acecd04d2494a109c61f168d07be4a08f3d0ae20dec219843521223ca407f820103dd037606e8db88423199c8f8420ba2a22b4a103c71715a5081633e8b84808b121c02242038b9609c412941ff848e017461a85f082e305c45698dcf004628d4381870f02aa46545a841fb95a63cec4c941718f920bf448f817101c6035c1ba81fb08162fcc164417182e207ee2058b5f004628d47ac8aa282e3008c5b18a3508162a8c0b8825d16a2008c51a837d0d4a1c4c1988b010e7e45c20f4c93702a902fe0f484a2810f021c05f41f5810e4b820f8c0871ef507be0438be683db021c42641eb810e1fca00bc087002d07a604387ec83cf021c40c41d9810e22aa0ebc0870fdd074e043829483a3021c7ae41cd8b5e125447780d31d4d03062cb890d02961cfc12a80c0837f2ad40a541bd82860e8a0d7d27702a906a61188e4e832f173425a86710c21063630f8fec826704cc0c68b7f0e360fe20c6c173031a1c341838b0a8327026c4da4133835205cc0998193032e2c2c2058aab1f7609542088a5a826705cc0c98b0b0352065c09981ae8377050c32d8b46826706ec12a8ad70266132c55541338e262dbc489815515522cc42ec8133168d06be0b981af035106ee7dd8aab212206ea0d7c19316f6065c58581af16de06f45988d9b00262d1a0dec65f1336196c5a38a071a7e2aac0ddc41b14fd06e66ce878c835f021c5bd892305fa1adc37e815515c206bc5559187083629fc1bd909122c245f4023823d04ca048422585c2835f1bf40aa8b7b15c20b343a0837d1f760e8412a81b90cbe06bc59841b98276266c5038b470c462d4a0d7c4a9063106a60b98197032606a458541aba2b62d1a0d4c71316de27bc12e893703471c240aa41978326008c52041938e3634020b9c17316e21c445c1417397060fb40b98f5f169105ce5c1871717061c6c0b980231485))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c346815502ba1f341568cf90cba269431385c7125e0b4c35582d7072e196c59b8593058e12ec1928a3b02ee16b433f80410a4a27dc5db904485a72e547a681550cb60b3e59b85930982197434691ef02ba0ab45c842c7925e196c59b865d134a1f043208bb713ed0ad620c84a0855b002452582ad175a2692156c40b172a101454287bd056a2d4415687da856b102c5ca8405150a1ef42eb87db0e323d3402682b3a4fa195c59c917a8563008c5258405150a197c4d2865b1a7e2d42156c6551e990aae0118a4a854301844fb840b0cb201c43e4802314960a845c885a71c1e106c32f87630cba1db490e8a850e062d4439a81550b7a1a4c68f42a1a1be2b6a14cc29915b6008c52585350cb62d4432f89a502ba456c0a18d1308720dfc3f4897c853b197c4d24299966e165c0b781a2840734841c88203130d0a4e14c840505260a6e9728b668533008c53042938cbe26ea125c24b09fa0132147c63114963b6c74d42898f622f6a141cd2105d605944958c2a84ff0e4401c423f8de612e48e941c3986210ca0ddc65900e1064632b807082e7121c2498a6881e31d0c3184071a2a205cc0dd8b3101e22dbc03881c308ea06420e1c1c3009a03c45b78213a322068a0e1c1c301e22dbc5bf81bb166211bc8ce80b716f5070e12a81c306ce0c7c04b81bb166203c45b781ed88de3a1a0b9c17314fe008c8488a4082e7008c5208fbb1556070c494807103da084c0b941ed804629047dd8aab03da2dec109c0f116de06ec5988071178a06420f6c1c300e224a469841c3804629040dd8b3101e22dbc4f7825d073e0e943d2813b0d7e11842378475009a3e5c5a341b9944a1afa0b9c49d16f503c60b981bb166203c45bd86a50e263b2c387804d08c219e45bf40f181e205cc37e815504f21d046ee82cd0371064632e8b4682e7008c52089ef02e62aac3878b7f03762cc414a815b16f505ce0b9840b00e202644f7870f16fe2b5c0dd80c1166105ce3878b7f02e606ec0c88b30835f1cfc3a381ae8377197c03841ab88e603120a7c595009904ce239804c824304840f740eb8cb600a2038d15101d601c479d8ad6826325a40aa40eba2a2266a065c73f0f1d01c68b680cb00e2008c520899b01d62aac1be8051035503ae20280708197032c0b9841100e1032e4f78023148201c40658b6f141e2dec06ec6fd0185032e12e8fbb080a2aaa038c02322da290453f80eb16de04cc038804d021e04c2038c0dd22da03ac5b7807102e6053c06580dd22da03ac5b78131016e196c598414fa2da03ac5b78023148236644f74071a2da03ac5b78a7f00462904038813392c227ba038c071026345b40118131148103ae389916d02662cc402680eb091e1bf40aa80dd1cf605cc3e4821318d503ae8b686fd02aa03748b680eb0b36326c0b9840b0f161cfc3a08b7b061e053c8e54133a2da03ac4f7899b01ba026c0dd87d502663c1c27f86fd22ea055439f874120862dea0ddc17303231c4c026874502450416389804c81d745b408280231482266c0758143168e0f9c52c4105a2da266c0118a41037603ae8b68a7f004603aa06ed16d16fe03748b681050263266c53f8d3f168d0416082916d16de45b4381865b166245b4095c155021b318c0624105a2da03c63878b7e81bb008c8b68a408197333c5bd40c98d6600bc178809501922d0a062c719009902f6384804c8163177c7e540ad9a0e2d7a03ac62b24ad013603a804d07b2031202fc6670c7226a408a84ff0f421cfc1f98dc700bd01d606580ad017a0374062802300ea286c57d8b07016236644eb40b1816201d458f8023143603c454b8ae912f6132c5ae8ac681e301341ed80b100ea2c7c48380bd0f8a10141c88ac7020a18740bc86af16da03c415882ab056a2efc18f8053249d04162de807513222bbc03a9087044a197c4bd40dd80ea037408280cb1e762b1a082c0dd004601348a5861d00ea1c1c50d812b15f5037603a80cb0cb225ea062c0cb00ea29b40c88ac7020a2c7c01181ef143501d608280dd0d9a03144b18f51020a01d453887bf021a0374592869b004628840cd865d160616f432c8132821b04c408680bc826304140988023144104c608280dd164a013438583f90d9a258c2c6807514e2260434d837b0e4e456c1668b03230e196c27f8af50b5e0fb42cb8e7880eb04141d98023144201d4086c10501ba2c94086804d0e2e38ec1fc40dd821a041409880dd1596070c50b80ad12d202f20e1c131020a070c0118a21015a02f454e837d232207b432f865d0e4107b60118a21009a26048ad83d91605070e098810514e204c4082802314420dec06e8acb0f7e02b405e810d126e46448b9916104aa17749388b03153a197432d87d281bb02b4098810503862954026914b0c3a1c5c1f480dd07f1070e0048a21009a452c30e865f0cae196c4c0813318f22c0a0c8d16d0099043605680bd020a0434098919513b904c602687171cf60fe2090c7bb0d2a066c4a091611d2610d421981210eb21d5c0f6410d821a008c0828a21137a013438b899f07f10436026916d139a02b405e8023232a2832082cd01009901e634b807881971c1c02640c58e2e0132056c711009902a605480ad07220594823857f038624c2026c04d04fe032c56483f9121e03144bf813101622cac0868105010e29bc24e84cb1535) (q (ReplayFast.packedGroup 6 0x296a0b1c6550cb209540b182b196be344c4d942ad880a2a22150c65904ca195c0658363080a365413c89e90dfa1172132c6550cb2008c15086308197008c31889fb055a009c12e80cb04c90ab63878083173e2e74153c6fd02aa326c08242a19ab63f2c55c429981062e7c0388d7d10a9032e2028163013226cc0658c9f16bd032e5448083173e1ef40418b9f0fb619546be408381962b8c041840b1571020e04180230c6226cc1be82990caa44c403840cb8196106c0118631010626cc54482a11a7e2d7a150ca890066008c31889fb045e0a844fd422f86f6351c01340cb9572008c3188083136608bc06582a1006627ea150c08313660a7623c870f1739032e011863115720df401380cb1a8e27ea14cc0230c62020c4d9822f940e2d7a065c027010600cc1174083853a1c3c0658ae3004618c40418ab906fa009c6a38298853b032c57180230c62020c14e40cb8cbe2cf43e48bad173a165c5ab802d0686032c3f340838106102c57140838106008c318865900e20264150865d16be16f432f8b3d173a24e420d8a8922c2424421a84330282051412a8221044e0d0c1a3831f0dfa025c0aa8f071a3e1a7c28240838cbe2cf432c8071013224f4387865d004e2d7c23a85bd083a178456e841f1122020a150c02700e2008c318841b151219745af85bd04e2348c0d1429d95722e7486f8299899627ea138c6e7009909164ff89fb0e86280210cd2030c0503c653080f114b907ae1ff8a4883bf19cc03841bd87221eda0d4c7b120e503363db857f019a3f3c06682eb1315067e7ea8070833342a44dc419781fa3f5a0c9c79b081e028a0c6c65500e1057e1a3843282bb42ec0f5414d81fa05320acc18d0099035e876860281ab11b402640bd964e147476d8143065a356a054ca8b1512293453b404188e602f2013c041150a009c06b815900e2269406a8655009a0aac1598b508083010455882ab06fa05740548adb01aa009c0af840f0941057e0138b951e9a01c40268041156202a456d8b5124fa2ba47a789a5175a2e420aec659134a195417940d581aa05e43e8862b00822ac40548adb125e175420688e721da1d744d2821d045a04ec0768f49032e01c206ac027150a056403880d502aa1c640138b951cf62e4206ac027172a035454240d7804e057a06ac5cd0c56454c4a940418082008c17740418046010406a8027134503560138b951e9a01c4020865d16a216f40548adb1496101454287bd01a901060548adb004e0104158866081ab0dec0388027172a18e43eb87a909fe2862054c19901aa009c0548b9481ab10c406a815d086903560138ab108622e5415a82de804f009c32e80d5033d009e0118a4b16a2009c4d281431f962ac420d89c6804f009c5c88b5101ae2cdc06a865900e2064c55882a1171a1c1414c804c832703545a8802314962b6c26580d70326269415681a8804f2d4401389a50cb201c42de87c901ae2cdc0de8b8d054e1c14776804d0cc61c043f3873f0e4906f601389a50cb21f2406b802314960a847078ab1028f051c1f1402796a2008c525814301aa2b6c11281d501ae077c7e581b1156219843398c61004e44fa0c9c0231496035c59b80d515b6064c4fb40d78cae197c0118a4b134a196c5a8814301ae106c4c64111862625f206bc07101aa008c5258ab10cbe26940ae8c850cb62d4206ac11101ae035432d829c8223102c55880d713ee03545c884310046292c3ea8b3702222e3412289a501363c1c7c084ff054e06c489f4111925e242a06bc40b0046292c558837d01aa035c32c8657134a0b1c17940d79562035c4d280231496004c5038b5081af01c406a8b91156224bc32f8b1b171a30141538155002618a4170866300da2a541668e3681ab035c06a810b8f923184088840b1779035e1b5892f01aa448c12491fd1652042c78d40d5971a10c43ea871f125e1f2444880e301ae03542058ab1037a197c12282711efa3fea0dec0231496269438f82f500e224bc071837d036a3e044fb801316a219840de825504310bd649780e301aa22443e480230cb21734339840b082246a40e5913f0dde440a177c659134a292c1778adb0caa2d440a1840513190bce8ad8b5085df19640cc41a983522ac2173c70500990b7e56d89f70866008c525901b1f7506a617383ef125e10c40d482df172a0914176c02d0b461f2420a841304fa345a0afc65902bd0b9e4fb8adb05ce3054525837d03863eea173cadb150a008c52580e181c23eea0d4cc1514960f5c7e5813b07de08c40d490af0a4506a65d682310cba06a40e6808503490b864188b50848b2b6c5ca82ad122e2e3459b87c91ec2197432c8b5100e20a9c38285bd082208c402682450c5639fc6d18de8856b02a455882df182a132c52540a981520ad44fb87db21be11c45a740a985be0ad449780a90cbe2e3459b87db0f3e3bb40dd40a981523d1c75f42df950a1ef44d481ba85b3199c6e442d399fa0332163c65517222cdc2cb8071036a0b1c8c789f700a2004c0af42c788c20b1c04d853b13ee40cc0098b94858f246c0f1429d853a2d440118a4b028627dc5c882c705622ac4167cd8903210b1e23c8ada856b19647a642ad85420262020cb951e9a010402682ad0f7a2d3c6868a84855b1f5c38c8b910e8e068a020c65b166e164c32e8b9509820ad454287bd1e9a) (ReplayFast.packedGroup 6 0x2ce011800b002a1c3c801826702150056044800b0cba197c38181550046106c3878027002a17644ab8a34802b03dc514400b8166195c00a80e901f2002c06240f98e2e1c3c15540e980461c5c514400b804600540598657001607b438b8106802b1c3c00580150166195c38b802701d2043407bc9e112c229da074c7030e2e0552059c7170e1e1c0c38c804d02aa009c03880b318c603dc32d8066817711bc02640b99b06009a059c0150816042a00ac719009a0054005870f08421f2c38180231122108c05980bb097e1bcc00885cf08b2115c0de81cb227e01c405c80e907760f14780815306e6196c43882ca81d302cc38187cb08460054005870f0176224425f84590b9e06f40e5913f00e2013439f871702aa020c013826301f2196c08d40b981661c0c3e58423002a002c38780bb112212fc22c85cf037a072c89f84570046004401084210de61fdc2fc87e708221e4c3ca83bb078a02e470c82ca817702ec32d80b301d201c4026871702a71044387818a8237467c28e872681f3020c0138d51040d02ee05980e9148e198205cc661017602e431288af00cd03a63e5841b02fd02ce3818ceb016619cc94f8c1d01f102ce27f8891002a002c38787cb00462184568865b06f20e4438b8083004e0a3c4a78d430741005600584210f961d8c20d8e0f1b66086c2be8643049a2ef2005c0150166108408d913d001602cc00a8c61046902ce00a811b227a042c20580b301d1046e3e58253021500563e4801502161c5c0444015802a1c3c20d8717004e08bc89c8255225607040a98318802b1c3c11a8717004e08bc89c8255002a1e5418f80ab0235005611a870f0e2e009c117913904aa0d9c00a423580a21982117c7170105081e01189e1153e33ec514411b8046400c08d41c186da1f2c610835a82a7173413a410b8e2e070410380830592070410380830216081c04189550382081c041854902a50706103808300de1f240e04207840e008c11789c31416280c1c1871f1db61c0c0aa869b0e1e009c3e4871904920134339823518c628a211ac0231416197c4b38149229908be0628207045e08d438780270e06055432d8c6313c108d611a822f8e1e009c67d822e846b081c11a870f004e279c38c8bad009a180c6398958846b081c138870f004e09a41be82351a8e272211ac27104d2008c103870302aa1e1c7ac89cf0f7e0df411a8fbb086610d4113822107723b84419922910d509a6011820704d109c610380231416272c13881a0840f0314387802700de1c0c0aa869b0026467c35e8a7d15461504103427386fa0dec531427192c2298a117c22f14c509a65018a0b2286270a124c7e70e7e1c9a11ac9c3041b45844e44193945209744f04089811201bc32d870f0051037e4cb87d28113037c5b080230326037c03782550112107c20e841b0f9203a4041870f041a400c13941c58b260132044c19301be0714387902102aa009c34a8255011232cc35f4089a04205543dd87d90e7e383447580710f6602220e2c06f04aa008c0c980df01061c3c106870302aa09240d881c500e208d45b58b410e9a3702124c08308060de488c8241873e298211ac2d916cd08b61cc8bae841b009c0338bc503f5064e32f819283530e442018433036225d497381e283271c640c981a18e1e009a0c9c04d0cae01c403780f681bf0bac041806f0e3201340c9870f004e1a5c06f919900cd037e0dd82eb03261c3c013806f0e32020c16681a10cba037a0d0ccc300cd064e38c804d0cbe195c038806f0e1e196c0c5c02701ef34940fd406780ce10d456640e3804e037e069919c81470ed4041407ba2c229f2037c719009a1c3c013914506d62eb449985a30e0608340aa80df00f61e6c39f834115fe028c3b5808305ee10bc1f78c071b060dac218878705fa0b34120832914ae0c6c16d82c11da23eac037886906a101ee03d80df07ce24cc10685a3175a032c38c914501ee36ec752818b0cc2038c830407b8b462eb48a2892b1fc603dc03d40df8b4645141b580df032615dc25541938e3245140bc80fd0fa2168c06f8405126608341b581a906aa16943cd819315fe2fd46148e65034106a61f391450b46037c2028bad06d6062c0cb81930e52215c0d440cb80a2032a0fcc5c70c4e28ea065c65d0e320dac1f38933046a1c0c0aa80cb1fc6196c80480f7031609a40fc824905d63ac20fcc65500e21c64026870f004e0bec2058e0d18c62d02065c933045a08d43878027228a0dac39f80a32226020e041865503f1020e06581f901062e7c6be8f3d0541032e4fd80cb15c609c486f8b9c84e327ec011819b0c6107e6011863104e227ec06581f913662b8c15882551ab607da138cb5f019607e457189b3004618c44c1829d004d07e60dd8b5f01962b8c0fc8f3b136507e61388083173e18cc6be8c150c623cfc0d880cb15c6020c5cf8d7d0cbe10d46248b3d043a04ec14c81f90d0e177c578427181062e7c5118a8884cb0894088419b8e1e366401340c78f7a066c0f7837b018e1f620b1c105004d032e0b1807104e226cc15682651572032c0418b9f021e2ba45af42ad84ca2ae40b18071001218c41568cd313650ab60b1804d00e2197432f896516bd0a860288a8884e32d7406542658106058c5cf82ad0f7a26a403841638caa2d7c0b182a1004e09940658271080a))) (q (ReplayFast.packedGroup 6 0x29dc597837b0b7a45f40aa870901a60704892410d8a0e02a4572820b08ea22b2054c5071ece02a414088d116c610d4341912481531d0445681550e1202ea030c00f00c2020a007c1bb001e057405490470f6604fc47540a98112054c01380830d2e197c054815d001e2cfc283810d15160e444ef8402821b2cfc2838153004e1a5c3de822d0f4e4622054c65f001e057408680830e86054c0138dd10cce1e1c20183910fb61ef4054410d821a003a116c7a90b7a19745b1415d845a06c4048800f2066057427f82d3010508b632e81b1001e197c3338f3f165d05762839032801f02240dd865f1742003c0418b410a0e054c0138b4102ba22b2007c0890cbe2d044a68ba104ea003a0aec65d1965003e175822d0f16270439f8343001e1d3a0a9cabf0cbe1c3c041815d0376197414c8ba116822d9c28388ad01aa461c0a9429981061bf40aa8699137e3d445a0428f8dfa1a6213ac59717410576205841b157e008c3878083006606ec13c865f03aa1bf40aa869b04ea14342838b3f122229dc3a0837b212245f48b08727047a16f42e2804702b909d637e81550cbe09d48c38b3e84eb1bf40aa8bed059a4b2c18c834304e908be2d788ef045e3ada140d0c316c509d63a0843315c909c65228acc84d327846cb8a2884cf141c04140a3a2c20e841d2825915162a343d0825507ee028a0e7c0270e06073a131c1e10fad097e4b78cd314c5093612689ca84b309cc1d0424d81362a7a124d16112dd08e68b08a8a846f29840a189ba846b2cfc3a18b40845f3b0431a8dbe840f14fc0c940cb819600a2034c34306ce0d8c0344205945236644f0407d81e201f20f6c6fb004d07865308a5d0e7e03c43a3815502c6371a0e7d19102a9072e0bf81cb1452017c0058a5d0f92077c62841cb80be05fc009818e82ff00cc505805f12ce05fc0c881b508223f0c501417f82fe0644509805f001629740198a0b12ce4b240da813b1d3a3f0c04b8a0321da0f5c6788899038e36fa0bfc05f006608cc0c8841502fd013626b804c8393119402641c78b3601320e0c61f0099063e3198660831718cc33f417f8c66073a038c65300e1058e290807082af149c0384119839201c208bc5cd00e103ee388828081cf007c07340f792261dca05bc7c90409027e954809e814b10fc11c407f801603ea03cd2a9022d00ce01986570066197c02f8071016e28d403c8b350b7a002c52e80a501060fbc17e88dd12ce102c509822500fe18ec31c868d0366142c2cf841b1406068c570917d08720e14608407f80be00cc038800b14ba029405b8a3500f2102c4b38a13044a2cd430e87c90106238c331868100fe03dc31a81e1012e046425b811b82de055208ccbdf0c2205d40bb8d730f6a173c201818f05c612240e340f79d32461c0d881550df612dc51d80270f6a254474d407f810613fc8c381a280f301c405b8a350b7a017c3e480330016297405288e300f2259c07b85890b3601342058a131ada178433184610c56046427f8f211d3213f45ef8611036201fc0ba845b031d046633185890faa046404b80ab1d3a18d420f82371c2503de4b3805f1c8a102c50940798cbe00ce052805f001603dc0138079006628a4041807114ba165c94c8d3880f3017c03c840b1426002c5148a5d0026196451a896718ea11dc6b0804c80f3017c0058a5d1452029404180f700f2009a07bc1231452017c0058a5d014a020c05b8a3504f2165c0b1807115c20b3432c831d12ce025c07b40b780be00cc052c05f016e029439f810b9452002c5228a5c816f238c02f800b1226055408b8aa912d2009a052c05f1226055412982eb1c7e23ac39c80270f661ac420180a502ae1f9a02fc0b714ba022453080b714ba01bc5098a0b00be01c432c81059e76259a02fc9a90f3e017a05bc105004e1e1c05b808301e21a8205bc1050216009c08d804d016e195c514411b8e12298473d8154821701c4530810b0cce020c8f88155023604fe39f8114823729846e384ff1b1e288c51a80511405041609f8a2902fe28d408d896718ea041208dc659023505fe32a811b8e1e046a02fc05f02931eec0aa411b94ba298408d8070827f1c3c5308a5d0236064205cc18b0322297405c804d0cb61f240bf40b982aa03a432d8a350b7a282c05c88e3126e464412f825908d604fc2ef8d8912ce05347048a02827f196c51a85bd141618cc38f853511ba449c32f89670292302409f8e990cca376400b418b8e1201343e38a5d0cb605fe59a8c6a8257282c32b807115d204aa05cca0b010602e4078817f0822450c501417f94ba437c50940b985fa3b6c0418a5d141601f46c180270cb637740aa806d0df6198c0268b351e9d01f676d808300fa020c76d86fd0171051e2cb8a2880fb1c7c078807c8237288c501811b00a228d42de81470cbe28a40b1c7050209054e37d8154828f282c3338c0912cd04ae32f89668237042c041810d85d606bc08a410b8e86045203cc1550e8201e207cc39d1e764b9a07bcc751e82058a074c713004d0316230849f009902ce265897280171c5c005401583564642005c00b0cbe0054387802700461c0c0aa80b3145246544f040b38e1e009c381812a802b1c0c0aa800b0e1e197c32e8027002a04345974015802a002c32c865f0e1e009c011810b0f961c0c0aa85d9153e28a405981471c1d) (q (ReplayFast.packedGroup 6 0x430c04189e302aa14040a48f3f036e21540e0814d01620194509414d9356238c0a640658382002c0588a5d1406437c21991c507063b843df80ff00ca0eda058c0b10e26053e8c88026829306ec32e809500c2008c08580c7001623cc5478a0b11e22a8c55e88551e7e20c421991c5068e070428080ff03fa05340f383af04b1031e08581bb00c202540a480c7158105260dd865d0046042c0a4894d15ce054c530814d0e262a3401384cb12c228020a4c1bb00c2031c085c65f004628a404a8a9f159a3eec1be83f30866132c17f89e0818f1f6c0a487db0f3e031a030c1bb00c2199c1164061812a197c011800b00c228a454f8acd167e437c26589e080c3198c08580230cba06ec03082e7012a19745518a350996082a030c10d029e0182085c0230f921f9c39f80950cbe08ac09d81f311ce0964085422b8c5643b481d8217045633d2116c1bb0cba197c5a08ae716ce16f4116802713221a0c21a422d8cba06ec32f8b410e26054e5b38e6d029f035489240c79dda18e43ee873f24d6020a04cc1c118b9025606080950cba09d204ac0d701321a94060809503761974116814f018e29943de8646818f06ec32e822d029e030404a85bd02a62a2c063813882a7035c01281218dfa04820a7c0c1006e035c0128ae717420d2c389865f029e2d02060c70f01ad025601b839102a6009406b800f080a090486f8ba1086a08743e880950f621a946d540958722054c00780370182035c74182850dfa09b40aa86cb2232433404180951a35090657382a715c907ae6c0808282a706c40dd865d045a00dc06b8099080a3a6427f81eb07e10266007809881af19740078023037600dc04c8025004e08b406b824102a61afa120c7a50522090206bc22d0046197c14c8027253211d406b8acc8483298412e8240853b09540f48026828f051c52e415384ba054a14cc65d175a09d2138c74702a906565148193073d04864cf8154809f230462c4025801e0094027865f13c20714090870102a90486007804f0cbe278432e89e70e1e1764013404f804a003c32f8296804b003c6eb800f006e28040dd8025004e3174007870f13fe19740ca4025801e06ec32e89e7004a11d48928231009e374c4ff404f8cba003c0ca4025801e00dc50081bb0cce009479e89c8804b003c32f80250e7e0a04007865f0cba08b44e7870f004e035c0a94025801e197c32e822d13c2009414b81c50e1e1c0401385d902a900961c8865f0376197411685bd001e278401b8a01139e026446c918909fe1ce4821873505e2009c09086b101ae013c01289c28243003c0138a0104e227240908023138509c632e800f1402009c4ff84310132279c23a8a3702aa1f3c35581bd0b76178446c861d0a29035e00785d7006e06ec2de8271140227844af8121132204ec06b89c885231a4c3ce864684e309740078037037642441488a8d04e20262148c1bb04ba003c1c8843503720e9410e813302760264148840303623cfc74c866309fe1cec3d8895c85230b341ff86f117c508b6116829102a909f686f89e6845b08b45b1803716ce1eec13e422d804628d4387822d004d0a4600780990d5600dc5b381bb0cce003c04c829109fe1cd439f87dc852300dc0dd8a2f16cd09f60dd803716ce199c8f74275880a06ec01b827516ce288c53e42758cbe06ec0078037013210145ab834304e22e844e08b4084e3199c6c781151cd213fc6164257829a0702116c00f037600dc4f3829116cd054e0dd865f004600dc530866702a62974514916f0046054c52e8a35006e29840aec1c10422068a0a9c00f006e030438780270046298451a81bb0cce16f432f8a29004628d44c881c11e7a0534501413f8fb22e82060cd492586024c04c40378376003c04c803709fe03043d987c90f6a4b42086c1c102e2180a060c40b001e026413882f1059a107c80c803709fe1974103815d0046106c005810d0e7e4cb413e87310cbe03bc11680c1027e19a40a989ff127e2b945b18a5d167e45848488433008e050412b83450a09054e0118153159a052c2e88bb11e3904fe060827502a604fc509427596c62cfc42a87130381054e4ca8153138504360aa800b0046410c39a80270d260a6413a89370086348c08689c28533273c8ca8a12818327240608a8a84e300dc27f800f0cba081c0ae81550046106c04c800b07e21cec39c840b0806009c349873f0362197c085829d0c7500de138800f0cba081c0ae80230836026438f800b0c72102c31f81b1012a100c15183790f6600dc39b873f0eea197c460810b02aa0a640138695053b348c13a8a648533113c51542718cbe09c213ac02702aa0a6449b82750086347c4e14299951629746f7909084eb335c3428ee284e3197400782070c72198c3e4840b059a057420d87e70e7e08b4005828104ea09c4572428193fe0a5c3c54275801605c44ca8b3f0e26071406a853e845b05540058023004e042c69189c900862a2c76e8a6482bb003c32e80230132002c37e89e30cbe0572103c5bd00c1057601384ff0e1223bc06982070d81054e0df89e0818329940608a76827f06fc566410d82aa1efc005802314ba0d2c46e802722e6464449b8639087226541c38385088e012c2b5822704421d2c0f8406182e2279a007c00f0836197c007840b00c2008c019800b02a619740dd8027021a) (ReplayFast.packedGroup 6 0x55438481c1005e1a22009ca610d0a199c3ec81e10026463c514401394ba03c40f092991452052401340118466102c53080110026007c3488191028d007e33181170012298452e8a350c3a07043408953003728dc0aa401394c229748e28a2904c610143de8a028023002452e8a3502ba421a004c08b00ba004c031801f0012017c00882550036019e6c8802680c7022c02e801b01d5017600882550116006c01385c70046189c0ff87cd03d101160e389fe805f071c52e4011805e004400f808b0cb623ba017c0230cb600ba008c0230cb6004400f85af005f022c00d80cb004e007c0e780bb0409004632d80108053017c1b180a28023022c00d801f00220cdc09d8161005e197400d808b00520d8c18f85a30b6500be0138269017614fc71c919d029e073c27f8def010643fc6e34011804600bc230808b0036009c8ce80830022053c02281f88023022c32e84610036009c8ce80830862007c91a90930c4e00442e38663031a1b0435d91910f46055431c863b0f9a0b5c02284ff0c2e0e6c3b0817708161f4c6f7818b03261e443c5855d0a8a03d4182828d064e234c0d981d0805f1184045865d0c4e006c01380110b8e00a48ce8083029e1f3402286110cc600bc0c64045851606344b68dc6805f009c35d87a30c761b04013819300861514083920312b2076c8b0401b805e006c3648336803700bc00d805d008a0cda02ec08b003e196c38788ef122a2cfc3c5873f0dfa05542d18a37000e2d02022c06300360114045801f0e1e196c02e80671a9627fa033c09b07ce08aa02ec461011606340a5805c80c7022c00f818d0cba196c38788ef131226dc0318461029634e404140638d960c3c37e8693010609ec0aa4045805e0cdc045865d0e1e196c00885c70926460c738801316aa0b347a983fb0fa627cc0f5401b811600bc0118045031a197432d870f0022189c19b84610926019c00d8bb323061b6c0098b55034e0b340ba86fd00c607aa033c967131225bc4db81bf00bb099c456401b80360174045802f003e196c38788ef0b5e19740c68cd11a5a07746fd8209198e48fc04092ae80bb06c4045802f003e196c38785af11de017432e83370d86171c37e82c502aa0c7c03387c9154e35fc05b8b19259d019e045865b0e1e063400f88ef045a28dc3c88ae70696280200dc02f0116007c32d870f11de16bc32e83370c4e06342e38ca31cee1bf403381891926006c035406799a236fc0ed8d2c80bb1974048808f119e05f46514051859a07aa017c02f0cba060c093818d0bd617bc32d801f01161c3c0c085af02ee092c91f896d0c1608ba017c5eb0bde196c32e801f1d561b2c8d8870f0b5e0144930802f00ba008c59682c10576092c0a8865b031a25b4045801f0b5e23bc00891d3073612e45d889a10b1a1a640f5828119c20c04750405d8022171c3e682611cce091c1d3839a80a3007c2f58eab0bde3442017c65d031a17bc2f5801f1d561b2c017865b0e1e16bc8d880510dfa0b041258409080e007c0a885a3047d01460458011003e17ac755870f0cb619740c685ef0d9616bc47785c70dfa0afc16081ad0496087454c8e7712da1a34331861524361f244d086d8805f00bc1cb8f2504864b5c91f402b9b2e009a00fc7190e121c4c01180510cba022c087802702aa007c09d865b00224644015893704d24934021921901060174485823280bb256c00f402b8056009a028c08b021e009c00f813b0cb60044010802b9bde29745168a8a804305540138269148a1d1c500919514c1007e0458623116641ac01384610425006e107818a80230044388903f148e160400d818d0822103c0c5401b802200ac00f801b0042124c320402b8056054402e402b8fa2171c313802b002205e475581bd148e196c32e8051066e46940ce81731ede233c4fa911d19dd0176313802b002205e475585c70fa21edc1bc813b0cba008c02e85d30d9609541d2823280bb0e84471402b8e26004601183d901fa014401587d10b8e019c008805d0c81019e32e818d00ce40fc0bd821b247d05ee01580310c8205ec5ec40678cb6014432e80672306498419b40678cb6014432e8027030a019c4b381b912b1019e028818d0cb6009c0338193030e270c126813b0c4e11a20c3c25d0136078c09d82410a8a1d9c0e241858cb61974013802b031a061c0c289670373262412e81b8830b0634015865b00a2061c01380670326097404d81e30276090435680350a8a06140e241e383c625f40da8a13080a282a0c3c0511386061c126cfcb0742272c3d0841b135228020c3c13b0d5a061a033c65b00a21974013818d00ce270c4f081b9874a06e409d824080cf094c1268391080a100c166830b00cd093612683d71971094e0da8c991f76041a015c65b031a197402880910056006c0478d21050e0f6446c88f3122a493457688ce829f053c0aa424188c23e5c05d422d85b22e82115c8ef0b5e33420feccfb004d07ce3f38779152907ae0f58154825702e41f78a610cb604ac51a40b993860fbc05c41539dc2250416681ae829b008c0308357004629747e58abd22c2106c5454149829609544f6826b0615042e66b841b1395031e1298064816325cc0a18aa280cb1a9406688a5079d018632e8023018e002c0a48061146a082c5b184cb04f9018606381bb0046018441884ff0216)))) (q (q (ReplayFast.packedGroup 6 0x25ca021c1bb0083008c20d8033004e364412a83b50fa60d0c034804122c2270453b40419382020201fc1571bd900e6545803186ae28b2010c0230042003c002806f00120d5c2028028804300140198021242e020c3a180310072009c3a18005001e0fdc20287bd001207940208a7c80731bec01ac1c70f1500c6002806f01061d0c3c6834300a20c62010c005242e00cc0028405000a01bc5d08083001e26ec00f80210062009c37d81c70f16456c0c680ac806300140378ba101061a5c38481c70d761e2c05d81910469008603781eb059a0dc200ed16114c9006e0d88070800b0224000c00f0002006c1c89047000a0ef400e812900b200c200ec001000a3afc1de82b70002001475f801b082e0ef415c8391012600740d281130eee0a94897401d800200141de801b0722411c007812f04ee00c2002c00100360bac0078097003a00847a18005015e029c06f8ecd068606a2002c00f0002006c010801d0722411c1758417012600c409b812f033200148978035015600e410f81a480730abc15483b4806b2ecc15e81a480630e4482382eb082e1064049893101b6001401f819880430e4482382eb082e024c094825100a600d449880c9000a1f3c066401d8002006c1c8904705d6105c049800f004200740188119007202d406c804e80730004049801b00420e448238137077e0bac05581650506146c39c858320e10086175800f004203244728ace8043003c1c882eb0782033449880a7058a3b3200dc001001e010c00d82f702aa03dc1c5802103f5006e02b8e23001e00e400082eb0126009c00d83b51d9a095402a88e514ce03dc0f4401b80ae1914007800100860bac011810900661ecc39b873f00361f6414d4057801e000402182eb077a3afc0528e0725ae085c15c82b702020692021ce2316ee196c06f4001801200040418023008501067a887d902aa1e7c02085e48003015c041800f00ba00044dd8f3b15cd000601c8027001e1b34690839107661d0c1fb8f670f421f740fd856900be10d42198347040203fc14f81d307ae000202fc97522b62de4137805e80bb015c01c808300b7009c71d815480af003c4db8f3b15c900e601c80498046017a01cc0390bae015c38780488073003c01c808300b603744dd405b8e1e00e4041805b00ba018c1d9814322b6344c6bc813d24ba1e943d08255009611841fb8d4515ce251c0aa8699230e1b5c38a8447017d018e00789b71742344c6bc911904aa04d202ec039010603745b3405b8072020c1ce870f008700840214039873a1c3c03c827f0071015e387839d0076020c01c8203018501265b38023006602345d08083001e26ec573839d00720e44101815515c20b3421b4039804200cc024807900721ebc032404981060024021cb6316ce242453e4021801e072c00d814322c20e845458a65003e04b4041401b804226da001c0950006004c00880090086006c1ce804912de29f402b8a77032216f42f187191699015e4e49137043a374a021c00900220e740098043009225bc53282651391010e00180110012006e1bd801b1a8600ae6a381a08037458400840178b7a0a443d440158746095438980c5061d000e0018013151600240088d3322c1004e0018011073a00240098d4303360d5a009c4050026256479d89ce8027000c00880130e1e00aa009c9b715ca31bc08840038026106c00b801500220e7400d804300220e9400a801307221f44008839d0012095412e8103004e4aa4352830f0b322f94230849100ae32ac75480028087005c00a878700220e74041801b1b2e009c14783a514620d7200dc00921be4b9a00bc4050025005600a841b0025005600480111a86279c469839d1402005402d83a1074a32bc230804b0f4a0dfc1c08255061e009c099846b0e12005c0aa888923e2480464840138022006c00980431392280404389ce8087004c008839d0012010c01781668087004400d80130042010c02e800914fa260c013405d82422992021c39d0012021c9739160804326ec4b7808712e9004e00d8013139225bc23c8a6480270044004801300220dec00d802121be25d2010c00922b605c200dc0630022006c106800902e245841d28caf169a1c4c021401b80c600440048021003601741d2825d004e1bf4108815480bb2d9c54685bd15aa0dec23083a304aa097401386fd061e05548be80828037004403181670042018c00883a50f0e097401381910dfa1c4c477801a8043018c008800913ce2724500837b0f7a005404580210e8e05541618cae804327241bd839d0746064402e825513c2052c01040158f0e091400a408b93ce16f43d48ad50746118412a86b9061e009a035c0d5231d018e00880091a86018c0418009073a0124205802f0f7a01ac3eb866703222914040cb2f0286262202ec05d0f1501ae004873f0e8e055438486fd004e097490186bd01a61e8c6e384ff2312058a031c01100120e74024840b121200ba02ec709038d00be11b8b66803f1e841bd83f71519005604180110012279c6a1801502aa08344ac88d307de456c65583a51bba0dfc1c0804b230e101422389cf03ae217c08f8432802b00544e4839108c5005600480110027350c8b04011804600443818009146a05543878015004d0046119840b002229741198009146a259c4e18a61080a280c3de801323e2) (q (ReplayFast.packedGroup 6 0x1e41ae804b08ce075c3c7885f023d01ee005807080f317941d087a5175101c6000800280db002c030806501061d0c1fb89fd149a1f743d084ff0cc60fd40d8819e80cb020c57389bb00ca2b041848a01140e0122032cae70002437c50040578242009a020c04101a9011e01180b880571ef401582710fb100ae3de87d90e7e1d0c7708c7f0105002e011806500160184082400b80ca00ac0368057008e3eec015800b00da01948c68cf71f9610d421982ff1402272451190891d25011e1be8fbb008e070c4f340479f9604ec8768fbb0e1e009c12d8fcb0282011c1be81c1224a17846a385bf11a646340eb8435107628f2015c06d00ca015c005807901822a8c47989cb00e2095c2f087a7005501e6036800300ae2a8c6bc897280e32b045318f3d1282458474981ef086610d43358141047501b602b806d0e321c3c0e08a1d004d01b6005800500ca132c55140658416015c38780270e3239bc50e405780460194509800b00e2273c0028a8f00ae0194105865f00da2b32038c0650046284c03c80c100e22a3a03cc02300ca284c17e8069841625d45038003151d01960118069018201945518a350996279c038c70f03f901b623a81a080d301940348023132628d419f8003154501a6011800b000a072c0328aa3067e264a032c70f0356009a031c4050001017612a80599f7602c41d2404f838207ea01fc1910019003e00688cf123e23cc0a182ce801b00fc0068b5d001600240278b63004629740078055940e26da027c03f001a003c0278055227605b41b48fbb222233da02ac04f00120164013805d001a020c02a891f00bf38ec681815480ab020c2cb800f001a1f5423a80551a72017a02ec00f001a0fbc48a83631636168c5ae8215000d0166006805d122a016407d800c80bb0034004800f009e291439f90590cc6077c67b818f059a38dc8e580070106430c48f404f8046072c5ae800c807f008c005803f14ba28a44e1804f18864162027c00d0046238c0058a5d1452002451a800f009e020c0b680ef11ba10c433181df1e7e471441881b7036a08a428084111086280c0ec838305a20fca027c00f0f2e0b540aa806d0cc6430c0ef403f801e00fc027805d0106018c3cb82d502aa28240ef806c80c70174041804f007e07540078009001a002c3ea89e113ce0a5c6a180551b12017e08b81df0c5601fa02ec00f001200fc1be805d22b6279a02ec00f00120df40b881430e92097400a8026809f002c01f800903aa34cc7e5800e807f003400783ef00ba00fc48a8989009e278202ec00f07de00340058945136e27fc027c41105da3d64041403f801a00fc4ac88cf009e01664858082809f3d64007403f801a165c0168b5717d24162006c009007e00dc007837d00462b340068713004e132c0ca404188ea03a201fc03f02e2279c02c800f006e3eec12a837d074204ec006927121da29f201fc00f006e013c0208597001a010c01f808280b3013c0208597001a082c02c8083008734e42838475230e010a02cc20b001e00dc020803f82b600fc013404f809e018401b800f0046015e9738fca809f01840fd8061001e00dc1be8041009e33dc1668435044a089c11088c907423eec0af843321be05140a08a3d04aa08f41a18d43107620fc7c1831703ae218c0f3809705ba1424783404f801e463401b400d801a00de0308036801b003404180e3001e0fbc3ea8041001623bc0068083009e01547dd8255123e082c02b861d021a49c453e81791d561b2c5b480e7212a30a202bc20b08ee01844c9405585ce070406a8db922de179c8bd88ad0a8a178410080f30cc6051427f85030cde16ec4518071101206c47c0809c809f2cbc0e0805302de048a006c00f06fa002c4778041009e2cbc1d08fbb038204ec040825500a6003408e4053804e034c50e400d801623bc00783ef03821a2433187c9061e118484b85e1001a16ec83980e51afd013e020800f02b6002c02080d3115a35bc38e4041801605340c6802300162974007837d074204ec572839f167e00245b182e700821c4c013825b21da2a2c7708433086a02a45624041801e008c0058a5d06fa351c074403391de1e2a007c00f000600ca01dd195004d00de011823280672a7c00789cb0046282c0058abd0b2e00cc1398a63073e093c0df808302461d0457082ff0f1d00ce0058abd0822437c547400f806e003c54f800b01062af42cb811b01061bf4013919d08ea014a007c40b001d006e0058238801f002420d800f004600cc04180410f92002c01d801b09fe2dcc027824922c22a2c5328477022e077c6b5404f801e008c019800b06ae03e445691871326035423a804383da055200dc00f004600cc00d92e703ca077c8488255022e01c4219834307fe0c6200dc00f004600cc03d801b12ea29941bd811703be0e8c038825503620ffc6b29022803745844b78cff022e077c00d4041801e063a01dc081130900de01d8037004600cc063804080770024551800b00762a7c55e82e701d200fe23a85d9115a35bc0aa403b8046010c35287130dfa3b2c01d803f20de002408b81df1e4e2da455690730735010e01180431416013c20881bb031a298c4b98d3f1545013e0138043153e002c027805502aa1c2400483d7039901560c685d91545013e0218a63009e014e0048aa2809f008c5058d3f00c2) (ReplayFast.packedGroup 6 0x430c5a0401388160002007c2fd0006003c008c0071546002c6898972801f001c0028aa3001625cc058800f153e004489b806b043a239c12c400f800e2a8c002800f15820e741278713038e02640c8400f873a001c127800505fa1f24389810d038e150a003c00b073a001c007802f1f95003e007800706fa004c4f38015222e00740414015800a003c4f3800706fa0fbc00080150741004e0078007000a0fbc0058001140e25640098fcb002b3eec09d825d21da009c0e38a0f0049004e002800b140e00ac4b7400f8002001c00283e706c6003c8ab8013004e0054042862b024a1c240aa89371c7609540418cc106320c7c52d82e505d203b40578289096a01d200ac02722ae00143c38067038e056412a878b16ce02b418c831f0e7e39ec3af82e9003a02bc0aa82891371004e000836322ae002c002837d073a1bf407d87131bc6055404181c7003a28dc11b8014801f001c0028787002609e437e800f02aa1c4c5a087470065004e00583ef00ba009c003800500262cbc5a081591cf6068a009c00500020d8c013800706fa165c3c58017002600041f380050f0e0e8463b81cc802f00143c38699015a1c240ac4013863e05a400e400f800a003c0688318801f0014166814b0026020c00789d5022d004e16683ef000a1e1c0a581eb001e1f3419d931a801f0b341f780050f0e33b40f587cd0df6351435180e7212a1bd2003c00b07de00040068013002e003c33e867b06b2016412a831f063202ac00c8006802f00340c880130cc6002c1038639181213fc4ac837d19ee445c16680830e7a0fc401d815480271f2400287e70e7e004c01387130069004e0008cf7059a004c1b1800d000242943e4831922ae07cc09840138016000467b82cd082200341f78013010649d40c88155040e348c12f4013801633dc00683ef073a1c7c7ac80bd0a3a0b3c4ac400b800a000400587c9005a2d5c06787e68017002c5ae80008017002c04a801b004a006c0418017002600143c3800b052a0112012c6fd000a1e1c0aa8699146e35ea00dc01706fa004c002800b03aa00042188a0f038e007400a81c1028a006c344869104aa0804039830f08c2013200ec00516ce054c53e401b9f76005e0098005012a2a8c56081c7013206ea009c713001500462cb8a9e8017019c06b802704ba279c00083e70462056431580850baa04947bb4005800a1c6438780110016009c099802300020014037821916690046002800100de008c0138a351b32279a005c0050e321c3c02d8026800b0004002800b08162e82005c7d5000a000c0318a8b14461f54002800300c62a2c04a802104aa008c0188a5c800b04e455e8b6300aa197c00280010022283c00540118002008c5b18b3f14ba01041f3800b195607342ea8356801700040118b6314ba00141f3800b06c60bf40068ba115160dec3de801700222af4012802104aa00e2008cee1059a0c6418d844103761d92005c02314ba000c55e837d0016009c6f7839e801700340028003157a00045078a8b17421ef4770816b027d0016002800b00021c241f381cc800b00340028ba08017020c0068001001627a437e8050801700345d0812313fe2d1416a8010800b055434c8f508003002c00281390026018400580051a663f2c55e80010836006a009c00b00c2001409c8d331f9600460018abc800b0014008803700c201a2008c037073a018400292e700163f2c547800108360072002c061006e00fc0088013000a0162009c011007e00f401b80610026344c4dd401380c2004401b8fbb007a021c68983a503ca004c4b94011807a018401b801104aa011c0018255073a012c5038d7913961184187824e808f00fc01b8061000a02cc01b803d028607da01fc061007e011c025d0df12b1011e0068011008e2aa4489809f0539011e01f8061016600da01fc011001a14d401b803d028635e47e58461074a456c12a804b07020dfc040830f004e01dc235803f025a23c40eb880b014225f201fc003139500f6008806d007a095401f800d1552000a01fc06d006e01844c9800b16ce00044f3807700ad00f6036803700c2264c005803d000211e44f3403da122106c53e401180c2002c0328023001a00f40e580470022282a01ec06103f6019401e85bd007d00f603280610106013c01e80790836079203cc37b22fa01c60aa86fd0e120564013405b8266287201ec06500c2050c0a0814500e2016401f8973007a25bc07084cb12b100f60af88c902f20ecc09d83d721da065c0e081c70bc200f434886890392088433281f503e208f46ba404f80ca018402782491f96106c4b9404f80ca018403885e322c2013c02d83a5007e09544be82252592025c53180fd1f7e042a02dc08300061c4c384805a80e3008c0308a1312ea082c68a8071004601845098975041601e43d3915a80f3008c0308a1312ea082c6a0804f0e12055420d8d1f14c901c6011806114264b9c038406580c201940118a1325ce01ec038cfcb151d0196030806500e201ec03c80610046041203cc08300f202243a1807e8113281c5604081869a088c21c407f8fb21e848ad4079810626ec4b989891c820642038c00b00e10196005806500e301c4036caa30046082c0308993067e28d2032c00b01060184032874300da01ec47889730046282c8ad80b11a2635e409e87a706fe))) (q (ReplayFast.packedGroup 3 0x8c0038a0b000a1e1c03e8a610002283c0a98a028017001c02480070046003432f817e800f003c0008007001623cc4858007001600145518ac11cf601c2007c001001e001c00589cb000a020c1b180fb004e004c5608011222236b2009c001000a002c003800f1396020c07d802711e6017a005c00b0002000c202839d000a004c00a82eb002e00bc0f281af1281005e0098001000610141ce80050f0e00a200ac0150002000c20280050106004c00f8aa10041005604180130032020c00287870002005c3a1801501590066005839d000a0004333802f16ce0a4c8938b4103821a040214017800204545b380158526) (q (ReplayFast.packedGroup 1 0x2c00380050f0e008c000800d0172000c50540018046002c0018001000e00143c380270016000c5058a3502564a648c881550e122cd402940018016) (ReplayFast.packedGroup 0 0x11510012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40746 : (runProg 6 (evenMask 217) (s40746,get4 s40746 0) p40746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h60 h61 h64 h76 h84 h94 h95 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s40746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z714 7),(R Z5312 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1490,Z6788,Z1490,Z1490⟩,⟨(R u107 Z2224 107),Z7461,(R u107 Z2224 107),(R u107 Z2224 107)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3644,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z908,Z5494,Z908,Z908⟩,⟨Z1739,Z6897,Z1739,Z1739⟩,⟨(R u48 Z2459 48),(R Z7689 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u7 Z343 7),Z4476,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R Z5670 u60 60),Z1079,Z1079⟩,⟨Z1873,Z7077,Z1873,Z1873⟩,(R u116 Z2698 116)⟩,⟨⟨(R u76 Z574 76),Z5001,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1245 57),Z5836,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2021 71),(R Z7249 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2875⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3413,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 Z768 48),Z5362,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u95 Z1597 95),(R Z6819 u28 28),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R (R (R Z2266 u12 12) u43 43) u60 60),(R Z7491 u28 28),(R (R (R Z2266 u12 12) u43 43) u60 60),(R (R (R Z2266 u12 12) u43 43) u60 60)⟩⟩,⟨⟨Z270,Z3729,Z270,Z270⟩,⟨Z958,Z5547,Z958,Z958⟩,⟨Z1765,Z6926,Z1765,Z1765⟩,⟨(R u57 Z2524 57),Z7726,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4631,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1129,Z5702,Z1129,Z1129⟩,⟨Z1905,Z7122,Z1905,Z1905⟩,Z2731⟩,⟨⟨(R u76 Z591 76),Z5043,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5872 u60 60),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2053,Z7295,Z2053,Z2053⟩,(R u57 Z2941 57)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3449,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z5395 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6856,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u110 Z2322 110),Z7553,(R u110 Z2322 110),(R u110 Z2322 110)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3967 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5586 u60 60),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1818,Z6965,Z1818,Z1818⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7760 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z450,(R Z4722 u60 60),Z450,Z450⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5752 u60 60),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7154,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2826⟩,⟨⟨Z628,Z5204,Z628,Z628⟩,⟨(R u95 Z1374 95),Z6737,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u57 Z2093 57),Z7370,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3045 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3522,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,(R Z5417 u60 60),Z884,Z884⟩,⟨Z1712,Z6875,Z1712,Z1712⟩,⟨(R (R u110 Z2396 110) u112 112),Z7608,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4307 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1049,Z5647,Z1049,Z1049⟩,⟨(R u116 Z1850 116),Z7030,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2645 116)⟩,⟨⟨(R u76 Z482 76),Z4947,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1217,Z5785,Z1217,Z1217⟩,⟨(R u7 Z1984 7),Z7208,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2852⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5266 u60 60),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6760,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7416,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3373,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z5336,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 Z1582 95),(R Z6796 u28 28),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u107 Z2230 107),Z7468,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3651,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,(R Z5504 u60 60),Z917,Z917⟩,⟨Z1751,Z6904,Z1751,Z1751⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7693 u28 28),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4505 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5683,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1883,(R Z7097 u28 28),Z1883,Z1883⟩,(R u116 (R u84 Z2702 84) 116)⟩,⟨⟨(R u76 Z578 76),(R Z5010 u60 60),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1265 121),Z5856,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2030,(R Z7253 u28 28),Z2030,Z2030⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3420,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z779 u12 12),(R Z5371 u60 60),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u95 Z1602 95),(R Z6829 u28 28),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u107 Z2276 107),Z7515,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z287,Z3757,Z287,Z287⟩,⟨(R u84 Z999 84),Z5563,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1788,Z6934,Z1788,Z1788⟩,⟨(R u121 Z2542 121),(R Z7744 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4644 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z5706,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1914,(R Z7130 u28 28),Z1914,Z1914⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z595 76),Z5047,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6716,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2069,Z7302,Z2069,Z2069⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),Z5405,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z6860,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u110 Z2330 110),(R Z7568 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4113 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5596 u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1823,Z6986,Z1823,Z1823⟩,⟨(R u116 Z2602 116),Z7799,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4730 u60 60),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1196,Z5767,Z1196,Z1196⟩,⟨(R u110 Z1952 110),Z7160,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2831⟩,⟨⟨Z644,(R Z5220 u60 60),Z644,Z644⟩,⟨(R u95 Z1386 95),Z6742,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u121 Z2117 121),Z7384,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z891 84),Z5446,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1718,Z6884,Z1718,Z1718⟩,⟨(R u48 Z2405 48),Z7618,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u71 Z331 71),Z4376,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1056,Z5653,Z1056,Z1056⟩,⟨(R u116 Z1854 116),Z7048,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2651⟩,⟨⟨Z493,Z4951,Z493,Z493⟩,⟨Z1222,Z5823,Z1222,Z1222⟩,⟨(R u7 Z1992 7),(R Z7217 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2856⟩,⟨⟨Z680,Z5276,Z680,Z680⟩,⟨(R u84 Z1438 84),Z6772,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u110 Z2173 110),Z7428,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z742 71),Z5348,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1586 95),Z6802,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u107 Z2236 107),Z7474,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3668,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),Z5521,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1757,Z6912,Z1757,Z1757⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z7712,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4545 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,Z5694,Z1105,Z1105⟩,⟨Z1894,Z7102,Z1894,Z1894⟩,(R u116 (R u84 Z2707 84) 116)⟩,⟨⟨(R u76 Z582 76),Z5017,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1274 121),(R Z5860 u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2038 48),Z7268,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z796 76),Z5377,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1606,Z6834,Z1606,Z1606⟩,⟨(R u76 Z2284 76),(R Z7526 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨Z293,Z3825,Z293,Z293⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5575 u60 60),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1792,Z6939,Z1792,Z1792⟩,⟨(R u121 Z2550 121),(R Z7750 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4702 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),(R Z5730 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1922,(R Z7136 u28 28),Z1922,Z1922⟩,Z2758⟩,⟨⟨Z599,Z5051,Z599,Z599⟩,⟨(R (R Z1340 u94 94) u122 122),Z6723,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2078 u112 112),Z7326,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z5409,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z6865,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2339,(R Z7589 u28 28),Z2339,Z2339⟩⟩,⟨⟨(R u71 Z318 71),Z4200,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1025,Z5613,Z1025,Z1025⟩,⟨Z1831,(R Z6996 u28 28),Z1831,Z1831⟩,⟨Z2630,Z7823,Z2630,Z2630⟩⟩,⟨⟨(R u76 Z470 76),Z4926,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1204 u20 20),(R Z5777 u60 60),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u110 Z1959 110),Z7180,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2838⟩,⟨⟨Z650,Z5247,Z650,Z650⟩,⟨(R u76 Z1423 76),Z6748,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7399,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨Z897,Z5453,Z897,Z897⟩,⟨Z1725,Z6888,Z1725,Z1725⟩,⟨(R u107 Z2438 107),Z7637,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4413 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1067,Z5659,Z1067,Z1067⟩,⟨(R u116 Z1858 116),(R Z7058 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2658⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4975,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u84 Z1226 84),Z5827,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1997 7),Z7222,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2863⟩,⟨⟨Z689,Z5291,Z689,Z689⟩,⟨Z1464,Z6779,Z1464,Z1464⟩,⟨(R Z2186 u122 122),Z7438,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z749 71),Z5357,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u95 Z1591 95),Z6812,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u107 Z2240 107),Z7479,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z263,Z3691,Z263,Z263⟩,⟨(R u84 Z945 84),Z5528,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1761,Z6918,Z1761,Z1761⟩,⟨(R u57 Z2515 57),Z7719,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z386,(R Z4581 u60 60),Z386,Z386⟩,⟨(R (R Z1124 u94 94) u118 118),Z5698,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1899,Z7112,Z1899,Z1899⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨(R u76 Z587 76),Z5033,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1280 121),(R Z5866 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2046,Z7278,Z2046,Z2046⟩,(R u116 Z2923 116)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3443,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,Z5391,Z811,Z811⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6842 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7541,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z297,Z3898,Z297,Z297⟩,⟨(R u84 Z1008 84),(R Z5582 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z1802 107),(R Z6949 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2570,(R Z7755 u28 28),Z2570,Z2570⟩⟩,⟨⟨Z436,(R Z4713 u60 60),Z436,Z436⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5743,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z1928,Z7149,Z1928,Z1928⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z618,Z5055,Z618,Z618⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z6727,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R Z2082 u112 112),Z7347,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z871,(R Z5413 u60 60),Z871,Z871⟩,⟨(R u65 Z1701 65),Z6870,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7593 u28 28),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4248 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1041,Z5640,Z1041,Z1041⟩,⟨Z1845,Z7010,Z1845,Z1845⟩,⟨(R (R Z2636 u52 52) u179 179),Z7845,(R (R Z2636 u52 52) u179 179),(R (R Z2636 u52 52) u179 179)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4935 u60 60),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1210,(R Z5781 u60 60),Z1210,Z1210⟩,⟨(R u110 Z1968 110),Z7194,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2843⟩,⟨⟨Z654,Z5254,Z654,Z654⟩,⟨(R u84 Z1429 84),Z6756,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2138,Z7405,Z2138,Z2138⟩,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3637,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z903 84),Z5468,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1731,Z6893,Z1731,Z1731⟩,⟨Z2443,(R Z7647 u28 28),Z2443,Z2443⟩⟩,⟨⟨(R u7 Z339 7),(R Z4463 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1074,Z5666,Z1074,Z1074⟩,⟨Z1862,Z7063,Z1862,Z1862⟩,(R u116 Z2694 116)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4996,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1235,Z5832,Z1235,Z1235⟩,⟨(R u71 Z2013 71),Z7240,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2868⟩,⟨⟨(R Z699 u94 94),(R Z5305 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6783 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2220 107),(R Z7447 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),(R Z5325 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6789,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2225 107),Z7463,(R u107 Z2225 107),(R u107 Z2225 107)⟩⟩,⟨⟨(R u76 Z185 76),Z3645,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z909,Z5495,Z909,Z909⟩,⟨Z1740,Z6898,Z1740,Z1740⟩,⟨(R u48 Z2461 48),(R Z7690 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u7 Z344 7),Z4489,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,Z5671,Z1082,Z1082⟩,⟨Z1874,Z7088,Z1874,Z1874⟩,(R u116 (R u84 Z2699 84) 116)⟩,⟨⟨(R u76 Z575 76),Z5006,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 Z1248 57),(R Z5837 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2022 71),(R Z7250 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2876⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z772,Z5367,Z772,Z772⟩,⟨(R u95 Z1598 95),Z6822,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u107 Z2270 107),Z7495,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z271,Z3752,Z271,Z271⟩,⟨Z969,(R Z5549 u60 60),Z969,Z969⟩,⟨Z1768,Z6927,Z1768,Z1768⟩,⟨(R u121 Z2535 121),(R Z7741 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4641 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R Z5703 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1908,Z7123,Z1908,Z1908⟩,Z2735⟩,⟨⟨(R u76 Z592 76),Z5044,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6713,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2057,(R Z7297 u28 28),Z2057,Z2057⟩,(R u57 Z2945 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3469,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),Z5396,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z6857,Z1659,Z1659⟩,⟨(R u110 Z2323 110),Z7554,(R u110 Z2323 110),(R u110 Z2323 110)⟩⟩,⟨⟨(R u7 Z308 7),Z4082,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1013 84),Z5588,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1819,Z6976,Z1819,Z1819⟩,⟨(R u116 Z2589 116),(R Z7762 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z459,(R Z4723 u60 60),Z459,Z459⟩,⟨Z1182,Z5764,Z1182,Z1182⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7157,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2827⟩,⟨⟨Z631,(R Z5206 u60 60),Z631,Z631⟩,⟨Z1375,(R Z6738 u28 28),Z1375,Z1375⟩,⟨(R u57 Z2100 57),Z7371,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3524,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z885 u20 20),(R Z5429 u60 60),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1713,Z6877,Z1713,Z1713⟩,⟨Z2401,Z7612,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z328 71),(R Z4308 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1051,(R Z5648 u60 60),Z1051,Z1051⟩,⟨Z1851,Z7045,Z1851,Z1851⟩,(R u116 Z2646 116)⟩,⟨⟨Z483,Z4948,Z483,Z483⟩,⟨(R u84 Z1219 84),(R Z5786 u60 60),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1986 7),Z7209,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2853⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5272,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),Z6764,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7417,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z736 71),(R Z5338 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u95 Z1583 95),Z6799,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u107 Z2233 107),Z7469,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z928,(R Z5506 u60 60),Z928,Z928⟩,⟨Z1752,Z6909,Z1752,Z1752⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z7705,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4506 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5685 u60 60),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1885,Z7099,Z1885,Z1885⟩,(R u116 Z2703 116)⟩,⟨⟨(R u76 Z579 76),Z5011,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1268 121),Z5857,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2032 48),Z7265,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z785 76),Z5372,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u95 Z1603 95),Z6831,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7516,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩⟩,⟨⟨Z289,Z3818,Z289,Z289⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5564 u60 60),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1789 u43 43),Z6935,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2544 121),(R Z7747 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4686 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),(R Z5707 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1919,(R Z7131 u28 28),Z1919,Z1919⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z596 76),Z5048,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6718,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2072,Z7313,Z2072,Z2072⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R Z5406 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1677 1),Z6862,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2332,Z7572,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z315 7),(R Z4114 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),Z5597,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,(R Z6993 u28 28),Z1825,Z1825⟩,⟨(R (R Z2611 u118 118) u122 122),Z7808,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4731 u60 60),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1197,Z5774,Z1197,Z1197⟩,⟨Z1954,Z7163,Z1954,Z1954⟩,Z2832⟩,⟨⟨Z646,(R Z5233 u60 60),Z646,Z646⟩,⟨Z1391,Z6743,Z1391,Z1391⟩,⟨(R u121 Z2119 121),Z7385,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3057 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3547,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z892 84),Z5448,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1720,Z6885,Z1720,Z1720⟩,⟨(R u48 Z2409 48),Z7619,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u71 Z332 71),Z4403,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1058,Z5655,Z1058,Z1058⟩,⟨Z1855,Z7049,Z1855,Z1855⟩,Z2652⟩,⟨⟨(R Z514 u12 12),Z4955,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1223,Z5824,Z1223,Z1223⟩,⟨(R u7 Z1993 7),Z7219,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2859⟩,⟨⟨(R u110 Z682 110),Z5287,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u76 Z1439 76),Z6773,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u110 Z2175 110),Z7429,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u95 (R u71 Z745 71) 95),(R Z5350 u60 60),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1588 95),(R Z6808 u28 28),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u107 Z2237 107),Z7475,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3670,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z941 u20 20),Z5522,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1758,Z6913,Z1758,Z1758⟩,⟨Z2507,Z7713,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z368 71),(R Z4546 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,Z5695,Z1108,Z1108⟩,⟨Z1895,Z7106,Z1895,Z1895⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨(R u76 Z583 76),(R Z5019 u60 60),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1276 121),Z5861,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2041 48),Z7273,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u116 Z2910 116)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3428,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z798,Z5378,Z798,Z798⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z6835,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2295,(R Z7527 u28 28),Z2295,Z2295⟩⟩,⟨⟨Z294,Z3854,Z294,Z294⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5576,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u107 Z1793 107),Z6940,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2551 121),(R Z7751 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4703 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5731,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z1923,Z7145,Z1923,Z1923⟩,Z2761⟩,⟨⟨Z603,(R Z5052 u60 60),Z603,Z603⟩,⟨Z1341,Z6724,Z1341,Z1341⟩,⟨Z2079,Z7337,Z2079,Z2079⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R Z5410 u60 60),Z859,Z859⟩,⟨(R u65 Z1695 65),Z6866,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2347 u125 125),(R Z7590 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4245 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1030,(R Z5615 u60 60),Z1030,Z1030⟩,⟨Z1833,(R Z6997 u28 28),Z1833,Z1833⟩,⟨Z2632,Z7827,Z2632,Z2632⟩⟩,⟨⟨Z472,Z4927,Z472,Z472⟩,⟨(R Z1205 u20 20),Z5778,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u110 Z1961 110),Z7181,(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2839⟩,⟨⟨Z651,Z5248,Z651,Z651⟩,⟨(R u84 Z1425 84),Z6749,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2126 121),Z7400,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3632,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z899,Z5458,Z899,Z899⟩,⟨Z1726,Z6889,Z1726,Z1726⟩,⟨(R u107 Z2439 107),(R Z7644 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1070,(R Z5661 u60 60),Z1070,Z1070⟩,⟨Z1859,Z7060,Z1859,Z1859⟩,Z2659⟩,⟨⟨(R u76 Z522 76),(R Z4977 u60 60),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1227 84),Z5829,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2007 71),Z7223,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2864⟩,⟨⟨(R u110 Z691 110),Z5298,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z6780,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u107 Z2216 107),Z7439,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u95 (R u71 Z751 71) 95),Z5358,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u95 Z1592 95),Z6813,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R u107 Z2241 107),Z7480,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z267,Z3694,Z267,Z267⟩,⟨(R u84 Z948 84),(R Z5530 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1762,Z6920,Z1762,Z1762⟩,⟨(R u57 Z2518 57),Z7720,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z387,(R Z4582 u60 60),Z387,Z387⟩,⟨(R (R Z1126 u94 94) u118 118),Z5699,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1900,Z7113,Z1900,Z1900⟩,(R u116 (R u84 Z2712 84) 116)⟩,⟨⟨(R u76 Z588 76),(R Z5034 u60 60),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1282,(R Z5868 u60 60),Z1282,Z1282⟩,⟨(R u48 Z2047 48),Z7283,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3445,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z5392,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u95 Z1637 95),(R Z6843 u28 28),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7547,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z298,Z3923,Z298,Z298⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5583,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u107 Z1805 107),Z6953,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7756 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z440,(R Z4714 u60 60),Z440,Z440⟩,⟨(R u71 Z1171 71),(R Z5745 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1931,Z7151,Z1931,Z1931⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z620,(R Z5056 u60 60),Z620,Z620⟩,⟨(R u95 Z1368 95),Z6731,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2083,(R Z7355 u28 28),Z2083,Z2083⟩,(R u57 Z3029 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,Z5414,Z873,Z873⟩,⟨(R u65 Z1703 65),Z6871,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7594 u28 28),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4295,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1044,(R Z5641 u60 60),Z1044,Z1044⟩,⟨(R u116 Z1847 116),Z7016,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2640 116),Z7847,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u76 Z479 76),Z4941,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1212,Z5782,Z1212,Z1212⟩,⟨(R Z1973 u118 118),Z7195,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2848⟩,⟨⟨Z657,(R Z5256 u60 60),Z657,Z657⟩,⟨(R u76 Z1430 76),Z6757,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2140,Z7406,Z2140,Z2140⟩,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3639,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z904 84),Z5469,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1734,Z6894,Z1734,Z1734⟩,⟨(R u107 Z2444 107),Z7669,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4464 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1075,Z5667,Z1075,Z1075⟩,⟨(R u116 Z1863 116),Z7070,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z2695 116)⟩,⟨⟨(R u107 Z535 107),Z4997,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u57 Z1239 57),(R Z5833 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2016 71),Z7242,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2872⟩,⟨⟨Z705,(R Z5308 u60 60),Z705,Z705⟩,⟨(R u95 Z1484 95),Z6785,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u107 Z2221 107),(R Z7448 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z720 7),Z5330,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 Z1580 95),Z6790,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u107 Z2226 107),Z7464,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3647,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z910,(R Z5497 u60 60),Z910,Z910⟩,⟨Z1744,Z6900,Z1744,Z1744⟩,⟨(R u48 Z2463 48),(R Z7691 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u71 Z361 71),Z4491,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z5681,Z1088,Z1088⟩,⟨Z1876,Z7089,Z1876,Z1876⟩,(R u116 Z2700 116)⟩,⟨⟨(R u76 Z576 76),Z5007,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1250 57),Z5854,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2023 71),(R Z7251 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2877⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3417,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 Z774 48),Z5368,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u95 Z1600 95),Z6823,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u107 Z2271 107),Z7505,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z272,Z3753,Z272,Z272⟩,⟨(R u84 Z997 84),Z5550,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1771,Z6932,Z1771,Z1771⟩,⟨(R u121 Z2538 121),(R Z7742 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4642 u60 60),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1135 7),Z5704,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1909,Z7127,Z1909,Z1909⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z593 76),(R Z5045 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6714,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2059,Z7300,Z2059,Z2059⟩,(R u57 Z2946 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3471,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),Z5403,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u110 Z2325 110),Z7557,(R u110 Z2325 110),(R u110 Z2325 110)⟩⟩,⟨⟨(R u7 Z309 7),Z4098,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5592,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1820,(R Z6982 u28 28),Z1820,Z1820⟩,⟨(R u116 Z2590 116),(R Z7765 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z460,(R Z4724 u60 60),Z460,Z460⟩,⟨Z1184,Z5765,Z1184,Z1184⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7158,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2828⟩,⟨⟨Z635,Z5216,Z635,Z635⟩,⟨(R u95 Z1378 95),Z6740,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u57 Z2102 57),Z7379,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3525,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z887 u20 20),(R Z5441 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1714,Z6878,Z1714,Z1714⟩,⟨(R u48 Z2403 48),Z7613,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4362 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1053,(R Z5650 u60 60),Z1053,Z1053⟩,⟨(R u116 Z1852 116),Z7046,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2647 116)⟩,⟨⟨Z486,Z4949,Z486,Z486⟩,⟨(R u84 Z1220 84),Z5787,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1987 7),Z7210,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2854⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5273,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1436 76),(R Z6769 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7418,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3376,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u95 (R u71 Z739 71) 95),Z5340,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1584 95),Z6800,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u107 Z2234 107),Z7470,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,(R Z5508 u60 60),Z935,Z935⟩,⟨Z1753,Z6910,Z1753,Z1753⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7706,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4507 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5686,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1888,Z7100,Z1888,Z1888⟩,(R u116 Z2704 116)⟩,⟨⟨(R u76 Z580 76),Z5015,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1270 121),(R Z5858 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2035 48),Z7266,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z790 76),Z5374,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u95 Z1604 95),Z6832,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7524 u28 28),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,⟨(R u84 Z1001 84),Z5572,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1790 u43 43),(R Z6936 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2547 121),(R Z7748 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4687 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5713,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1920,(R Z7132 u28 28),Z1920,Z1920⟩,(R (R Z2745 u61 61) u181 181)⟩,⟨⟨(R u76 Z597 76),(R Z5049 u60 60),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1338 u122 122),Z6720,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2075,Z7314,Z2075,Z2075⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),Z5407,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),Z6863,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2334,(R Z7578 u28 28),Z2334,Z2334⟩⟩,⟨⟨(R u7 Z316 7),(R Z4115 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,(R Z5606 u60 60),Z1023,Z1023⟩,⟨Z1827,(R Z6994 u28 28),Z1827,Z1827⟩,⟨Z2613,Z7809,Z2613,Z2613⟩⟩,⟨⟨(R u76 Z467 76),(R Z4732 u60 60),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1202,Z5775,Z1202,Z1202⟩,⟨(R u110 Z1955 110),Z7171,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2836⟩,⟨⟨Z647,Z5235,Z647,Z647⟩,⟨Z1421,Z6744,Z1421,Z1421⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7387,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3550,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z894 84),Z5449,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1723,Z6886,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z7623,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u71 Z333 71),Z4408,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1060,Z5657,Z1060,Z1060⟩,⟨(R u116 Z1856 116),Z7050,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2655⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4962,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1224,Z5825,Z1224,Z1224⟩,⟨(R u7 Z1995 7),Z7220,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2860⟩,⟨⟨Z683,Z5288,Z683,Z683⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6774,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2177,(R Z7434 u28 28),Z2177,Z2177⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z746 71),Z5352,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1589 95),Z6810,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u107 Z2238 107),Z7476,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3689,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z942 u20 20),Z5526,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1759,Z6916,Z1759,Z1759⟩,⟨(R u57 Z2509 57),Z7714,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4548 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,(R Z5696 u60 60),Z1114,Z1114⟩,⟨Z1897,Z7110,Z1897,Z1897⟩,(R u116 Z2709 116)⟩,⟨⟨(R u76 Z584 76),Z5020,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1277 121),(R Z5862 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2042,Z7274,Z2042,Z2042⟩,(R u116 Z2911 116)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z801 76),(R Z5380 u60 60),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z6840 u28 28),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2310,(R Z7530 u28 28),Z2310,Z2310⟩⟩,⟨⟨Z295,Z3866,Z295,Z295⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5578,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u107 Z1796 107),Z6941,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2556,(R Z7753 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u65 Z430 65),(R Z4704 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),Z5739,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1924,Z7146,Z1924,Z1924⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z609,Z5053,Z609,Z609⟩,⟨Z1355,Z6725,Z1355,Z1355⟩,⟨(R Z2080 u112 112),Z7339,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z5411,Z864,Z864⟩,⟨(R u65 Z1698 65),Z6868,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7591 u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4246 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,Z5628,Z1032,Z1032⟩,⟨Z1836,(R Z7000 u28 28),Z1836,Z1836⟩,⟨(R (R Z2634 u52 52) u179 179),Z7829,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z476,Z4931,Z476,Z476⟩,⟨(R Z1207 u20 20),Z5779,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1963,Z7182,Z1963,Z1963⟩,Z2840⟩,⟨⟨Z652,Z5252,Z652,Z652⟩,⟨(R u76 Z1426 76),Z6751,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2128 121),Z7403,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3211⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3633,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z901 84),Z5460,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1729,Z6890,Z1729,Z1729⟩,⟨(R u107 Z2440 107),(R Z7645 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u7 Z337 7),Z4451,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1072,Z5662,Z1072,Z1072⟩,⟨(R u116 Z1860 116),Z7061,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2665⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4989 u60 60),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1228,(R Z5830 u60 60),Z1228,Z1228⟩,⟨(R u71 Z2010 71),(R Z7228 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2865⟩,⟨⟨(R u110 Z693 110),Z5299,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z6781,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u107 Z2217 107),(R Z7445 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,Z5359,Z758,Z758⟩,⟨(R u95 Z1594 95),Z6814,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2242,Z7482,Z2242,Z2242⟩⟩,⟨⟨Z268,Z3696,Z268,Z268⟩,⟨(R u84 Z950 84),Z5531,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1763,(R Z6922 u28 28),Z1763,Z1763⟩,⟨(R u57 Z2521 57),Z7722,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4583 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5700 u60 60),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1902,Z7120,Z1902,Z1902⟩,(R u116 Z2713 116)⟩,⟨⟨(R u76 Z589 76),Z5035,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1288,(R Z5869 u60 60),Z1288,Z1288⟩,⟨(R u48 Z2048 48),Z7289,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u57 Z2939 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3446,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z5393,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u95 Z1638 95),(R Z6844 u28 28),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7548,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 Z304 7),Z3927,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1010 84),(R Z5584 u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u107 Z1808 107),Z6956,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7758 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z446,(R Z4716 u60 60),Z446,Z446⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5748 u60 60),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z1937,Z7152,Z1937,Z1937⟩,(R Z2771 u125 125)⟩,⟨⟨Z621,Z5196,Z621,Z621⟩,⟨(R u95 Z1372 95),Z6733,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u57 Z2089 57),(R Z7356 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3031 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,(R Z5415 u60 60),Z882,Z882⟩,⟨(R u65 Z1704 65),Z6873,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7596 u28 28),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4305 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1046,Z5642,Z1046,Z1046⟩,⟨Z1848,Z7017,Z1848,Z1848⟩,(R u116 Z2642 116)⟩,⟨⟨(R u76 Z480 76),Z4942,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1213 84),Z5783,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1977,Z7196,Z1977,Z1977⟩,Z2849⟩,⟨⟨Z663,Z5257,Z663,Z663⟩,⟨(R u84 Z1431 84),Z6758,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2145,Z7412,Z2145,Z2145⟩,(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3641,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z905 84),(R Z5471 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1735,Z6895,Z1735,Z1735⟩,⟨(R u107 Z2446 107),Z7672,(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u7 Z341 7),Z4473,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,Z5668,Z1076,Z1076⟩,⟨Z1866,(R Z7072 u28 28),Z1866,Z1866⟩,(R u116 (R u84 Z2696 84) 116)⟩,⟨⟨(R u107 Z538 107),Z4998,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u57 Z1242 57),Z5834,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),Z7243,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2873⟩,⟨⟨(R u7 Z707 7),Z5309,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1485 95),Z6786,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u107 Z2222 107),(R Z7449 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z723 7),Z5334,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u95 Z1581 95),Z6792,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u107 Z2228 107),Z7465,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3649,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,(R Z5501 u60 60),Z915,Z915⟩,⟨Z1746,Z6902,Z1746,Z1746⟩,⟨(R u48 Z2472 48),(R Z7692 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u71 Z362 71),Z4496,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5682,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1879,Z7090,Z1879,Z1879⟩,(R u116 (R u84 Z2701 84) 116)⟩,⟨⟨(R u76 Z577 76),Z5008,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1251 57),(R Z5855 u60 60),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2024,(R Z7252 u28 28),Z2024,Z2024⟩,Z2878⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3418,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u48 Z778 48),Z5369,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u95 Z1601 95),Z6824,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7506,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩⟩,⟨⟨Z285,Z3756,Z285,Z285⟩,⟨(R u84 Z998 84),Z5562,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1787 u43 43),Z6933,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2541 121),(R Z7743 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4643 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R Z5705 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1911,(R Z7129 u28 28),Z1911,Z1911⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z594 76),Z5046,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1322,Z6715,Z1322,Z1322⟩,⟨Z2062,Z7301,Z2062,Z2062⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3472,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),Z5404,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z6859,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u110 Z2326 110),Z7558,(R u110 Z2326 110),(R u110 Z2326 110)⟩⟩,⟨⟨(R u7 Z312 7),Z4103,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5593,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1822,Z6985,Z1822,Z1822⟩,⟨Z2596,Z7798,Z2596,Z2596⟩⟩,⟨⟨(R Z461 u12 12),(R Z4729 u60 60),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1191,(R Z5766 u60 60),Z1191,Z1191⟩,⟨Z1951,Z7159,Z1951,Z1951⟩,Z2830⟩,⟨⟨Z641,Z5218,Z641,Z641⟩,⟨(R u95 Z1379 95),Z6741,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7383,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z3055 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3545,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z888 u20 20),Z5443,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1717,Z6880,Z1717,Z1717⟩,⟨(R u48 Z2404 48),Z7614,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4364 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1054,(R Z5652 u60 60),Z1054,Z1054⟩,⟨Z1853,Z7047,Z1853,Z1853⟩,(R u116 Z2649 116)⟩,⟨⟨Z491,(R Z4950 u60 60),Z491,Z491⟩,⟨(R u84 Z1221 84),(R Z5788 u60 60),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1990 7),Z7211,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2855⟩,⟨⟨Z679,(R Z5275 u60 60),Z679,Z679⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6771,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7427,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3378,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z740 71),Z5342,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1585 95),Z6801,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u107 Z2235 107),Z7471,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3665,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),(R Z5519 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,Z6911,Z1755,Z1755⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),Z7707,(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4508 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,Z5693,Z1103,Z1103⟩,⟨Z1893,Z7101,Z1893,Z1893⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨(R u76 Z581 76),Z5016,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1271 121),Z5859,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2036,Z7267,Z2036,Z2036⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z795 76),Z5376,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u95 Z1605 95),Z6833,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u76 Z2283 76),(R Z7525 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩⟩,⟨⟨Z292,Z3824,Z292,Z292⟩,⟨(R u84 Z1002 84),Z5574,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1791 u43 43),Z6938,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2548 121),(R Z7749 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4688 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),(R Z5715 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1921,(R Z7133 u28 28),Z1921,Z1921⟩,Z2757⟩,⟨⟨(R u76 Z598 76),Z5050,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6721 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2077 u112 112),(R Z7322 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z5408,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z6864,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2336,Z7582,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z317 7),(R Z4116 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1024,Z5612,Z1024,Z1024⟩,⟨Z1829,(R Z6995 u28 28),Z1829,Z1829⟩,⟨Z2626,Z7814,Z2626,Z2626⟩⟩,⟨⟨(R u76 Z469 76),Z4921,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1203 u20 20),Z5776,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1957,(R Z7178 u28 28),Z1957,Z1957⟩,Z2837⟩,⟨⟨Z649,(R Z5245 u60 60),Z649,Z649⟩,⟨(R u84 Z1422 84),Z6747,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7398,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3551,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,(R Z5452 u60 60),Z895,Z895⟩,⟨Z1724,Z6887,Z1724,Z1724⟩,⟨(R Z2427 u43 43),Z7636,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨Z334,Z4412,Z334,Z334⟩,⟨Z1064,Z5658,Z1064,Z1064⟩,⟨Z1857,Z7056,Z1857,Z1857⟩,Z2656⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4964 u60 60),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u84 Z1225 84),(R Z5826 u60 60),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1996 7),Z7221,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2862⟩,⟨⟨(R u110 Z685 110),(R Z5290 u60 60),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1447,Z6775,Z1447,Z1447⟩,⟨(R u110 Z2180 110),Z7437,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u95 (R u71 Z748 71) 95),Z5353,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1590 95),Z6811,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u107 Z2239 107),Z7478,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z247,Z3690,Z247,Z247⟩,⟨Z943,Z5527,Z943,Z943⟩,⟨Z1760,Z6917,Z1760,Z1760⟩,⟨(R u57 Z2512 57),Z7718,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4571,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1123 u94 94),Z5697,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1898,Z7111,Z1898,Z1898⟩,(R u116 (R u84 Z2710 84) 116)⟩,⟨⟨(R u76 Z585 76),Z5032,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1279 121),(R Z5864 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2044 48),Z7275,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2914⟩⟩,⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨(R Z808 u112 112),Z5381,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R Z6841 u28 28),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2313,Z7540,Z2313,Z2313⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨(R u84 Z1007 84),(R Z5579 u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 Z1799 107),Z6945,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2560,(R Z7754 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z431 65),Z4707,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),(R Z5741 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1925,Z7147,Z1925,Z1925⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z615,(R Z5054 u60 60),Z615,Z615⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z6726,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R Z2081 u112 112),Z7346,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,Z5412,Z869,Z869⟩,⟨(R u65 Z1700 65),Z6869,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7592 u28 28),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4247 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1038,(R Z5630 u60 60),Z1038,Z1038⟩,⟨(R (R Z1844 u52 52) u164 164),Z7009,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7837,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u76 Z477 76),Z4933,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1209 84),Z5780,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u110 Z1965 110),Z7183,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2842⟩,⟨⟨Z653,Z5253,Z653,Z653⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6754 u28 28),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2136,Z7404,Z2136,Z2136⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3635,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z902 84),(R Z5462 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1730,(R Z6891 u28 28),Z1730,Z1730⟩,⟨Z2441,(R Z7646 u28 28),Z2441,Z2441⟩⟩,⟨⟨(R u7 Z338 7),(R Z4462 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1073,Z5664,Z1073,Z1073⟩,⟨(R u116 Z1861 116),Z7062,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u116 Z2693 116)⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4992,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1232,Z5831,Z1232,Z1232⟩,⟨(R u71 Z2012 71),Z7232,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2866⟩,⟨⟨(R u110 Z696 110),(R Z5301 u60 60),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z6782,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u107 Z2219 107),(R Z7446 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z761,(R Z5361 u60 60),Z761,Z761⟩,⟨(R u95 Z1595 95),Z6818,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R u48 Z2253 48),Z7487,(R u48 Z2253 48),(R u48 Z2253 48)⟩⟩,⟨⟨Z269,Z3725,Z269,Z269⟩,⟨(R u84 Z952 84),(R Z5540 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1764,Z6925,Z1764,Z1764⟩,⟨(R u57 Z2522 57),Z7723,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4584 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5701,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1903,Z7121,Z1903,Z1903⟩,Z2719⟩,⟨⟨(R u76 Z590 76),Z5042,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5871 u60 60),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2050 48),Z7293,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u57 Z2940 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3447,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z819 1),Z5394,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u95 Z1640 95),(R Z6847 u28 28),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7552,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 Z305 7),Z3931,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5585,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1814,(R Z6961 u28 28),Z1814,Z1814⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7759 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z447,(R Z4721 u60 60),Z447,Z447⟩,⟨(R u71 Z1174 71),(R Z5750 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7153,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2825⟩,⟨⟨Z625,Z5202,Z625,Z625⟩,⟨(R u95 Z1373 95),Z6735,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u57 Z2091 57),(R Z7357 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨Z883,Z5416,Z883,Z883⟩,⟨Z1706,Z6874,Z1706,Z1706⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7606,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4306 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1047,(R Z5645 u60 60),Z1047,Z1047⟩,⟨Z1849,Z7018,Z1849,Z1849⟩,(R u116 Z2644 116)⟩,⟨⟨(R u76 Z481 76),Z4946,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1215 84),(R Z5784 u60 60),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1981 7),Z7197,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2850⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5264,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1432 76),Z6759,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2151,(R Z7413 u28 28),Z2151,Z2151⟩,Z3254⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3642,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u84 Z906 84),(R Z5486 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1737,Z6896,Z1737,Z1737⟩,⟨(R Z2451 u112 112),Z7674,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u7 Z342 7),Z4475,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,Z5669,Z1077,Z1077⟩,⟨Z1871,Z7075,Z1871,Z1871⟩,(R u116 Z2697 116)⟩,⟨⟨(R u76 Z573 76),(R Z5000 u60 60),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1244 57),(R Z5835 u60 60),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2019 71),Z7244,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2874⟩,⟨⟨(R u7 Z710 7),(R Z5310 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1487 95),Z6787,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u107 Z2223 107),(R Z7452 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40746 ok40746)
