import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s16026 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035953265466703958) (lf 155653) (lf 155653)) (node (lf 7449485359) (lf 828755800259641370) (lf 7449485359) (lf 7449485359)) (lf 9224435015574619766954) (lf 9060728918)) (node (node (lf 1187975) (lf 138001461182484) (lf 1187975) (lf 1187975)) (lf 1515703) (lf 8121147447) (lf 1026906485403975708)) (node (node (lf 828750302433935496) (lf 5534653800828964536328) (lf 828750302433935496) (lf 828750302433935496)) (lf 14027366541) (lf 3195179) (lf 1035926877187604532)) (node (node (lf 30239724199971) (lf 828759097586614280) (lf 30239724199971) (lf 30239724199971)) (lf 14967062734) (lf 3375481) (lf 1053968763756265530))) (node (node (node (lf 1409359877) (lf 1035947769519194202) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605713) (lf 855777398694952996) (lf 35737416605713) (lf 35737416605713)) (lf 69826438324327) (lf 1053967666459263076)) (node (node (lf 3288604689) (lf 1130496975696117792) (lf 3288604689) (lf 3288604689)) (lf 175926222913568) (lf 140754267504828) (lf 94566053576748)) (node (node (lf 2214830101) (lf 7231790284410349322248) (lf 2214830101) (lf 2214830101)) (lf 14966989007) (lf 3359035) (lf 1026920777309962294)) (node (node (lf 12416491657) (lf 882780298453483528) (lf 12416491657) (lf 12416491657)) (lf 15772475619) (lf 1035913685262712860) (lf 1080983764853276736))) (node (node (node (lf 319495) (lf 1035953267077333092) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 111063426596938) (lf 12148170915) (lf 12148170915)) (lf 7584211025) (lf 8486276978811053899804)) (node (node (lf 1220629) (lf 138001461362730) (lf 1220629) (lf 1220629)) (lf 15369543813) (lf 3547567) (lf 8855473077860397006892)) (node (node (lf 1318945) (lf 5903651732698609958920) (lf 1318945) (lf 1318945)) (lf 1794259) (lf 3195211) (lf 981884782378696758)) (node (node (lf 90068884532267569981440010) (lf 855774098549407756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 7449927719) (lf 98964099989515) (lf 126450683002952))) (node (node (node (lf 1269899) (lf 138001058430984) (lf 1269899) (lf 1269899)) (lf 1499191) (lf 811059) (lf 85767678918684)) (node (node (lf 10256777031044682629126) (lf 16845832262) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1663051) (lf 3227925) (lf 98964100087860)) (node (node (lf 12013887651) (lf 855774098280972296) (lf 12013887651) (lf 12013887651)) (lf 50033349713947) (lf 3539301) (lf 6443040826)) (node (node (lf 103915728511147) (lf 936830091722801172) (lf 103915728511147) (lf 103915728511147)) (lf 7584145481) (lf 9060401224) (lf 125352379449416)))) (node (node (node (node (lf 1106053) (lf 131949449314390) (lf 1106053) (lf 1106053)) (node (lf 11879702699) (lf 104465953931290) (lf 11879702699) (lf 11879702699)) (lf 1941739) (lf 1026940571136852058)) (node (node (lf 1695883) (lf 138001461198870) (lf 1695883) (lf 1695883)) (lf 172627285393434) (lf 7986798679) (lf 1080949680529866780)) (node (node (lf 85232590831888008332066826) (lf 6272523563778688778248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 129756332327052) (lf 3457325) (lf 8486529193584326639668)) (node (node (lf 88859811120685952352403462) (lf 7674638242969750470664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14967062734) (lf 3539321) (lf 128650914381882))) (node (node (node (lf 2483134469) (lf 1080983765792981082) (lf 2483134469) (lf 2483134469)) (node (lf 132503030849709) (lf 909831589339938852) (lf 132503030849709) (lf 132503030849709)) (lf 132507192090855) (lf 125352379449351)) (node (node (lf 11879456909) (lf 1130534359092019232) (lf 11879456909) (lf 11879456909)) (lf 5033746499) (lf 210015244632158) (lf 94566053756972)) (node (node (lf 88521223348365) (lf 8191020976244990836744) (lf 88521223348365) (lf 88521223348365)) (lf 16040845519) (lf 3522875) (lf 1026920777310011446)) (node (node (lf 96768164659336) (lf 936823494653034504) (lf 96768164659336) (lf 96768164659336)) (lf 8634112179769926238370) (lf 94567060275244) (lf 1035953265466703936))) (node (node (node (lf 1368199) (lf 1080989262948466788) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 122058542137414) (lf 1482805) (lf 1482805)) (lf 132507191877809) (lf 8855247889082935050268)) (node (node (lf 10537312403) (lf 1130517867088445482) (lf 10537312403) (lf 10537312403)) (lf 98530627489893313900199942) (lf 3227913) (lf 1053936878858616876)) (node (node (lf 10625756950164884652048) (lf 855768600722751496) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14698569875) (lf 3342667) (lf 100063611977782)) (node (node (lf 8633859947400709554314) (lf 855780695619272716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 131407143526567) (lf 100064887242806) (lf 8456421448))) (node (node (node (lf 80999653353768227677749252) (lf 1130517864806744072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1396180759362289686) (lf 2023651) (lf 1035913683047874588)) (node (node (lf 10805764245) (lf 138002266832970) (lf 10805764245) (lf 10805764245)) (lf 12175328519692063694858) (lf 3277079) (lf 1080962874132201524)) (node (node (lf 55528894341157) (lf 6272640657369000624136) (lf 55528894341157) (lf 55528894341157)) (lf 1126020317460381850) (lf 3457387) (lf 8053768250)) (node (node (lf 103915460059277) (lf 855777397755428886) (lf 103915460059277) (lf 103915460059277)) (lf 8121000009) (lf 9328918600) (lf 126451891093576)))) (node (node (node (node (lf 1597575) (lf 119854821277786) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 909811792090808346) (lf 11745452199) (lf 11745452199)) (lf 16175177901) (lf 119856096542810)) (node (node (lf 927837190414745734) (lf 1130491477735243802) (lf 927837190414745734) (lf 927837190414745734)) (lf 12685058205) (lf 2056427) (lf 810742499382820908)) (node (node (lf 981870491076804746) (lf 7231754255613330292744) (lf 981870491076804746) (lf 981870491076804746)) (lf 7449747535) (lf 3391797) (lf 8855473082258443518004)) (node (node (lf 11879637157) (lf 909828288926007304) (lf 11879637157) (lf 11879637157)) (lf 6913040483) (lf 3359103) (lf 119852807815232))) (node (node (node (lf 11074117765) (lf 125352782102624) (lf 11074117765) (lf 11074117765)) (node (lf 16174686353) (lf 8781442906086034505770) (lf 16174686353) (lf 16174686353)) (lf 131407411994831) (lf 1053968765970890854)) (node (node (lf 1204243) (lf 1130496976098770982) (lf 1204243) (lf 1204243)) (lf 15235326147) (lf 3195139) (lf 981879285223211052)) (node (node (lf 846763051944411276) (lf 6272568599774962565128) (lf 846763051944411276) (lf 846763051944411276)) (lf 101553901350691461298454544) (lf 3440961) (lf 1053942375476953142)) (node (node (lf 1400875) (lf 8191264170624869285896) (lf 1400875) (lf 1400875)) (lf 129757741859012) (lf 94567060668460) (lf 125352782102592))) (node (node (node (lf 9740205138888510980100) (lf 1080990362460094566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 169328347742228) (lf 1153054011731837104) (lf 8486322014807327686684)) (node (node (lf 12147925125) (lf 138001461411888) (lf 12147925125) (lf 12147925125)) (lf 4899528773) (lf 3244301) (lf 8412535051706494795828)) (node (node (lf 2617548835) (lf 6493974564656153624584) (lf 2617548835) (lf 2617548835)) (lf 52232641372183) (lf 3424599) (lf 1026920779055136822)) (node (node (lf 1417261) (lf 882782497476739084) (lf 1417261) (lf 1417261)) (lf 130857387704486) (lf 125353654517818) (lf 119855223881800))) (node (node (node (lf 11611119757) (lf 1130491476795719692) (lf 11611119757) (lf 11611119757)) (lf 105015642742935) (lf 2056371) (lf 85769960734748)) (node (node (lf 1237129) (lf 1130525565414785092) (lf 1237129) (lf 1237129)) (lf 14698504387) (lf 3277083) (lf 1053941275965440052)) (node (node (lf 125905692565667) (lf 7453232278088559411208) (lf 125905692565667) (lf 125905692565667)) (lf 794653) (lf 3342703) (lf 119854821228602)) (node (node (lf 8707709976289488486564) (lf 999881586957139990) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 61030076604459) (lf 126453166161992) (lf 128651317035080)))) (node (node (node (node (lf 1597587) (lf 1026940569861783642) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 999903581619077152) (lf 16040452263) (lf 16040452263)) (lf 1957999) (lf 9060728928)) (node (node (lf 5435957261) (lf 138001461231642) (lf 5435957261) (lf 5435957261)) (lf 1564846) (lf 2056381) (lf 1053936877918699564)) (node (node (lf 18143888236557) (lf 8781280757807751200776) (lf 18143888236557) (lf 18143888236557)) (lf 6375989319) (lf 3359031) (lf 1080962874669400116)) (node (node (lf 11879637129) (lf 104462732017672) (lf 11879637129) (lf 11879637129)) (lf 15504023779) (lf 3506559) (lf 8456306752))) (node (node (node (lf 13221798021) (lf 8456700000) (lf 13221798021) (lf 13221798021)) (node (lf 3959857203) (lf 1071961176328224810) (lf 3959857203) (lf 3959857203)) (lf 1080995317913600174) (lf 128652189565034)) (node (node (lf 5570256915) (lf 1130514568285077542) (lf 5570256915) (lf 5570256915)) (lf 15369543875) (lf 3285391) (lf 8486529189186280128556)) (node (node (lf 6375612447) (lf 675614715594063880) (lf 6375612447) (lf 6375612447)) (lf 1728595) (lf 3211591) (lf 1026920777310191670)) (node (node (lf 58827831894059) (lf 855768600991186956) (lf 58827831894059) (lf 58827831894059)) (lf 129757741613220) (lf 98965106786356) (lf 128650914381888))) (node (node (node (lf 221195) (lf 131949852033136) (lf 221195) (lf 221195)) (lf 846777897163571348) (lf 1153054011597390000) (lf 85769960505372)) (node (node (lf 12147990677) (lf 1130517867491098672) (lf 12147990677) (lf 12147990677)) (lf 4899528713) (lf 3293455) (lf 98964100038708)) (node (node (lf 11476967587) (lf 7674566185375712411656) (lf 11476967587) (lf 11476967587)) (lf 6376087635) (lf 3514795) (lf 125351036977210)) (node (node (lf 26941055082509) (lf 855771900062990356) (lf 26941055082509) (lf 26941055082509)) (lf 7584145509) (lf 9329115194) (lf 8456503368))) (node (node (node (lf 385041) (lf 138001461116940) (lf 385041) (lf 385041)) (lf 9076653869361651826838) (lf 1126035161941164210) (lf 85769960816668)) (node (node (lf 12416458889) (lf 1130525565817438282) (lf 12416458889) (lf 12416458889)) (lf 8634058124478159274122) (lf 3227943) (lf 8855419039062914973748)) (node (node (lf 15369412773) (lf 855777396815904776) (lf 15369412773) (lf 15369412773)) (lf 69825498701915) (lf 3424627) (lf 1035953265466703930)) (node (node (lf 8707709976289488437388) (lf 855774099488931866) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 131407411962059) (lf 9329115208) (lf 119854821228630))))) (node (node (node (node (node (lf 286725) (lf 125352379449430) (lf 286725) (lf 286725)) (node (lf 3154468903) (lf 855777398023864346) (lf 3154468903) (lf 3154468903)) (lf 9224444022773874507946) (lf 119855827910746)) (node (node (lf 1433745) (lf 1130534358286712852) (lf 1433745) (lf 1433745)) (lf 1515701) (lf 8523800679) (lf 8855473069064303984668)) (node (node (lf 1269787) (lf 5682227753418909384712) (lf 1269787) (lf 1269787)) (lf 129756332376260) (lf 3244331) (lf 1053941275965521972)) (node (node (lf 10846928735012479320070) (lf 855780695350837256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1827034) (lf 3408249) (lf 1080990361923141690))) (node (node (node (lf 2483101701) (lf 8855491117547673960538) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446957) (lf 7453250307880231714852) (lf 62126769446957) (lf 62126769446957)) (lf 69826438324303) (lf 1080989262411497479)) (node (node (lf 5436088337) (lf 1130500274231050272) (lf 5436088337) (lf 5436088337)) (lf 1597507) (lf 1720444884563640414) (lf 94563771940908)) (node (node (lf 88521223397517) (lf 666607516339306504) (lf 88521223397517) (lf 88521223397517)) (lf 16040730831) (lf 3391803) (lf 1053942375476838454)) (node (node (lf 12416589961) (lf 7453367386077380771848) (lf 12416589961) (lf 12416589961)) (lf 15504007363) (lf 85770967646236) (lf 119854821228608))) (node (node (node (lf 581639) (lf 8855491123045232099428) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 107764488126532) (lf 12148170899) (lf 12148170899)) (lf 7584210993) (lf 774704905868115996)) (node (node (lf 10182836931262867980292) (lf 1130511270018580522) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 47833655337027) (lf 3383707) (lf 1035922480349102124)) (node (node (lf 53328528793629) (lf 6125012661583527231496) (lf 53328528793629) (lf 53328528793629)) (lf 1728707) (lf 3244363) (lf 981884782781349942)) (node (node (lf 129204361732267) (lf 747674508655378444) (lf 129204361732267) (lf 129204361732267)) (lf 7986798663) (lf 98965375615028) (lf 128649974693960))) (node (node (node (lf 1400971) (lf 138001461084168) (lf 1400971) (lf 1400971)) (lf 30239992635415) (lf 679987) (lf 981870486714122268)) (node (node (lf 84023517546408279781031942) (lf 138003608961118) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 58829174300739) (lf 3162391) (lf 98961818452020)) (node (node (lf 15235113123) (lf 7231862342004387381256) (lf 15235113123) (lf 15235113123)) (lf 1126021967331868874) (lf 3342697) (lf 126450682888250)) (node (node (lf 97318390292621) (lf 999880487445512212) (lf 97318390292621) (lf 97318390292621)) (lf 8121016393) (lf 119855827861576) (lf 125352782102600)))) (node (node (node (node (lf 1138821) (lf 131949851967574) (lf 1138821) (lf 1138821)) (node (lf 11879702695) (lf 101165405093914) (lf 11879702695) (lf 11879702695)) (lf 15906726061) (lf 1035947770123173978)) (node (node (lf 1433735) (lf 1130517865746268182) (lf 1433735) (lf 1433735)) (lf 172627285327898) (lf 16577781943) (lf 85770363666460)) (node (node (lf 120407060603027) (lf 6493884492663606050824) (lf 120407060603027) (lf 120407060603027)) (lf 1695823) (lf 3178801) (lf 8855464075059188760628)) (node (node (lf 15503646887) (lf 104465953783816) (lf 15503646887) (lf 15503646887)) (lf 6510338081) (lf 3187075) (lf 131949449314362))) (node (node (node (lf 2483200005) (lf 119855224127578) (lf 2483200005) (lf 2483200005)) (node (lf 16174686383) (lf 104465954029606) (lf 16174686383) (lf 16174686383)) (lf 132507192090799) (lf 125353386246244)) (node (node (lf 14026940557) (lf 1130500274499485732) (lf 14026940557) (lf 14026940557)) (lf 6644392003) (lf 2105584) (lf 8412697176895033917484)) (node (node (lf 720662262378037388) (lf 5682272789415183171592) (lf 720662262378037388) (lf 720662262378037388)) (lf 1712209) (lf 3350935) (lf 1053942375476887606)) (node (node (lf 101166211170440) (lf 999873890375745544) (lf 101166211170440) (lf 101166211170440)) (lf 1876069) (lf 1026915282369413164) (lf 1053967664244621376))) (node (node (node (lf 1122313) (lf 1080989263351119972) (lf 1122313) (lf 1122313)) (node (lf 169328347856932) (lf 999913479236993104) (lf 169328347856932) (lf 169328347856932)) (lf 132507057660081) (lf 810733702887145500)) (node (node (lf 12147925139) (lf 1130525563669954602) (lf 12147925139) (lf 12147925139)) (lf 98531217785703672605851654) (lf 3326217) (lf 1053936879261270060)) (node (node (lf 10805813393) (lf 7674539163777948139528) (lf 10805813393) (lf 10805813393)) (lf 1728709) (lf 3178833) (lf 8486529194683838267446)) (node (node (lf 1053937981860438154) (lf 792710504929165324) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 135805726941351) (lf 100064014286859) (lf 119853210615880))) (node (node (node (lf 9887580933094851559428) (lf 1130525561388253192) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 1396180759362191382) (lf 2023635) (lf 85769960620060)) (node (node (lf 10134659209) (lf 138002669486160) (lf 10134659209) (lf 10134659209)) (lf 99740291233317385788735498) (lf 3293463) (lf 98964100153396)) (node (node (lf 55528894275589) (lf 828753600028393480) (lf 55528894275589) (lf 55528894275589)) (lf 9224371956382669815962) (lf 3244399) (lf 1026940568519524410)) (node (node (lf 97318390243469) (lf 855780696290361366) (lf 97318390243469) (lf 97318390243469)) (lf 8121098313) (lf 125353386082376) (lf 126452293746760)))) (node (node (node (node (lf 1204363) (lf 119855223930970) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 936833390257684506) (lf 12819226795) (lf 12819226795)) (lf 1941733) (lf 119856096591962)) (node (node (lf 1140957193) (lf 1130494776270176282) (lf 1140957193) (lf 1140957193)) (lf 12684992669) (lf 2056411) (lf 8412535047308448284716)) (node (node (lf 119857170497674) (lf 7453115184498247565320) (lf 119857170497674) (lf 119857170497674)) (lf 5302214727) (lf 3424565) (lf 1035926878395613236)) (node (node (lf 12416508069) (lf 936849886690279432) (lf 12416508069) (lf 12416508069)) (lf 7181475939) (lf 3383707) (lf 6443040832))) (node (node (node (lf 13221601413) (lf 126451891093600) (lf 13221601413) (lf 13221601413)) (node (lf 1080961229026328720) (lf 909828291207708714) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1080995317913796814) (lf 126452897874022)) (node (node (lf 1543675923) (lf 1130500274633703462) (lf 1543675923) (lf 1543675923)) (lf 1613893) (lf 3219847) (lf 1026915279752134700)) (node (node (lf 846764701413179532) (lf 828744803935240200) (lf 846764701413179532) (lf 846764701413179532)) (lf 16174948559) (lf 3522881) (lf 1080963973643829302)) (node (node (lf 32438747504683) (lf 8191291192222633558024) (lf 32438747504683) (lf 32438747504683)) (lf 129757741858980) (lf 94566053412875) (lf 1053968763756265536))) (node (node (node (lf 1188989885118226438) (lf 126452293894246) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 103915996995749) (lf 1085498367919390896) (lf 819740902141902876)) (node (node (lf 1220741) (lf 1130511270421233712) (lf 1220741) (lf 1220741)) (lf 40136939708425) (lf 3162383) (lf 98960878813236)) (node (node (lf 2885984291) (lf 828750301493461000) (lf 2885984291) (lf 2885984291)) (lf 12618104422856248672326) (lf 3490135) (lf 8855491097756464660534)) (node (node (lf 26941055131685) (lf 909804095509413900) (lf 26941055131685) (lf 26941055131685)) (lf 135255434215590) (lf 128649974464519) (lf 125351037239368))) (node (node (node (lf 6346382602072256233604) (lf 1130494775330652172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 7010591510958326464662) (lf 1859795) (lf 981870488727535644)) (node (node (lf 1515671) (lf 138002265882694) (lf 1515671) (lf 1515671)) (lf 15772246211) (lf 3178785) (lf 98964100268084)) (node (node (lf 12148121765) (lf 7674593206973476683784) (lf 12148121765) (lf 12148121765)) (lf 191321466421276) (lf 3482023) (lf 125351037239354)) (node (node (lf 8707655931444491223180) (lf 855771900465643546) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1630363545429098570) (lf 131950455947336) (lf 131949449314376)))) (node (node (node (node (lf 1597603) (lf 1026940570264436826) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 882793492593016864) (lf 16040583343) (lf 16040583343)) (lf 62129856929895) (lf 9329164384)) (node (node (lf 2214731785) (lf 1130514567479771162) (lf 2214731785) (lf 2214731785)) (lf 12819284142) (lf 2105581) (lf 94566053527596)) (node (node (lf 2214830107) (lf 5534689829625983565832) (lf 2214830107) (lf 2214830107)) (lf 7449731143) (lf 3408183) (lf 1080962875072053300)) (node (node (lf 12416508041) (lf 909831587460890632) (lf 12416508041) (lf 12416508041)) (lf 15772459235) (lf 3539327) (lf 125351037157440))) (node (node (node (lf 1105927) (lf 8634112179761805312100) (lf 1105927) (lf 1105927)) (node (lf 3959873587) (lf 104465416372272) (lf 3959873587) (lf 3959873587)) (lf 1080995317645164718) (lf 131949449314315)) (node (node (lf 10403094675) (lf 1130525563401519142) (lf 10403094675) (lf 10403094675)) (lf 1876165) (lf 3293443) (lf 1026915281094344748)) (node (node (lf 2080595991) (lf 7453160220494521352200) (lf 2080595991) (lf 2080595991)) (lf 6107619411) (lf 3227975) (lf 100064014549046)) (node (node (lf 58827831861283) (lf 693631313126834188) (lf 58827831861283) (lf 58827831861283)) (lf 1892455) (lf 1026919677798285323) (lf 131949449314368))) (node (node (node (lf 352267) (lf 1130485978969063432) (lf 352267) (lf 352267)) (lf 828761849185206420) (lf 974947) (lf 85766739329052)) (node (node (lf 12147925125) (lf 1130525564072607792) (lf 12147925125) (lf 12147925125)) (lf 5436416069) (lf 3326223) (lf 98960878862388)) (node (node (lf 12013838499) (lf 8191075019440519381000) (lf 12013838499) (lf 12013838499)) (lf 6376087579) (lf 3391845) (lf 128649974513722)) (node (node (lf 1351106279510458404) (lf 101165002440724) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 8121016421) (lf 9060286528) (lf 1035953265466703944))) (node (node (node (lf 647215) (lf 1130517865075179532) (lf 647215) (lf 647215)) (lf 9076653868811560468630) (lf 8523817079) (lf 85770363469852)) (node (node (lf 1319049) (lf 1130534361910591562) (lf 1319049) (lf 1319049)) (lf 14027415749) (lf 3260711) (lf 981883682867068980)) (node (node (lf 15369281669) (lf 765686708141637640) (lf 15369281669) (lf 15369281669)) (lf 69825498701911) (lf 3506547) (lf 1053967664244621370)) (node (node (lf 1433647) (lf 738675005982015514) (lf 1433647) (lf 1433647)) (lf 9224444023324234498250) (lf 9060728904) (lf 125351037239382))))) (node (node (node (node (node (lf 548869) (lf 126451891093590) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 765696603746287642) (lf 7449468971) (lf 7449468971)) (lf 16175177963) (lf 119856096346202)) (node (node (lf 1695889) (lf 1130494776001740822) (lf 1695889) (lf 1695889)) (lf 32439015923739) (lf 8523800663) (lf 1035913684256079900)) (node (node (lf 50031738724379) (lf 5903588682303826657288) (lf 50031738724379) (lf 50031738724379)) (lf 129756332376204) (lf 3375405) (lf 1080962874132398132)) (node (node (lf 10847144907794593103878) (lf 7231916385199915925512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14967062734) (lf 3424633) (lf 126451891093562))) (node (node (node (lf 4630585349) (lf 1053962167626055770) (lf 4630585349) (lf 4630585349)) (node (lf 11216124826914795126800) (lf 855780697229885476) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 69826438324271) (lf 1080989262411497483)) (node (node (lf 5436219409) (lf 138001461280800) (lf 5436219409) (lf 5436219409)) (lf 4765294659) (lf 210015244697710) (lf 94566053642284)) (node (node (lf 103914654638235) (lf 7453151213295266594824) (lf 103914654638235) (lf 103914654638235)) (lf 14966972619) (lf 3440955) (lf 100063611666486)) (node (node (lf 828759099600830600) (lf 7674728314962298044424) (lf 828759099600830600) (lf 828759099600830600)) (lf 15504007331) (lf 85769960259595) (lf 125351037239360))) (node (node (node (lf 1122439) (lf 1053967665184194660) (lf 1122439) (lf 1122439)) (node (lf 12282388643) (lf 114361557975110) (lf 12282388643) (lf 12282388643)) (lf 62129856716849) (lf 8043591149838238384156)) (node (node (lf 1243008891726479364) (lf 138000118366250) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 47834058006599) (lf 3178761) (lf 1035922480751755308)) (node (node (lf 53330676293663) (lf 6272586614173472079880) (lf 53330676293663) (lf 53330676293663)) (lf 1728659) (lf 3260747) (lf 1026920777310273590)) (node (node (lf 129204227498147) (lf 855777397084340236) (lf 129204227498147) (lf 129204227498147)) (lf 6912794663) (lf 100059450884107) (lf 131948912230472))) (node (node (node (lf 1663115) (lf 137997836664840) (lf 1663115) (lf 1663115)) (lf 1396146124410372118) (lf 1666396739890462770) (lf 85768350007324)) (node (node (lf 12282159251) (lf 138004682702958) (lf 12282159251) (lf 12282159251)) (lf 12175256455500754599946) (lf 3211543) (lf 98962489540660)) (node (node (lf 1351717) (lf 7453223270889304653832) (lf 1351717) (lf 1351717)) (lf 1126021967331868826) (lf 3359083) (lf 8053653562)) (node (node (lf 103915460059301) (lf 693636810684973078) (lf 103915460059301) (lf 103915460059301)) (lf 8121098341) (lf 119856096297032) (lf 1053968763756265544)))) (node (node (node (node (lf 1204359) (lf 8456699990) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 104463939977242) (lf 12819243183) (lf 12819243183)) (lf 16175177957) (lf 1035947770391609434)) (node (node (lf 1695879) (lf 1130525562327777302) (lf 1695879) (lf 1695879)) (lf 1414162721943142426) (lf 16577773750) (lf 8043591158634331406380)) (node (node (lf 85772310036618) (lf 828739306377019400) (lf 85772310036618) (lf 85772310036618)) (lf 5436465227) (lf 3211569) (lf 1026919679140855860)) (node (node (lf 127005875298467) (lf 882806691161735176) (lf 127005875298467) (lf 127005875298467)) (lf 53332689952801) (lf 3219847) (lf 8456699962))) (node (node (node (lf 4630683653) (lf 1035953265466703968) (lf 4630683653) (lf 4630683653)) (node (lf 16174686381) (lf 882796791127900198) (lf 16174686381) (lf 16174686381)) (lf 132507192058063) (lf 125352379449355)) (node (node (lf 11879587985) (lf 138001461313572) (lf 11879587985) (lf 11879587985)) (lf 13624713411) (lf 3162371) (lf 8486484153190006341676)) (node (node (lf 846764701413228692) (lf 5903633718300100444168) (lf 846764701413228692) (lf 846764701413228692)) (lf 12396644407632502259728) (lf 3375425) (lf 100061330079798)) (node (node (lf 101166882275464) (lf 1071931485487415304) (lf 101166882275464) (lf 101166882275464)) (lf 6778560549) (lf 1053936880133685292) (lf 1080989262411497536))) (node (node (node (lf 1188959098322862084) (lf 125352782266468) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 169328347856916) (lf 909834881834991684) (lf 169328347856916) (lf 169328347856916)) (lf 141303419117745) (lf 819740898920677404)) (node (node (lf 12147990677) (lf 1130534359763107882) (lf 12147990677) (lf 12147990677)) (lf 98531217821735768226848774) (lf 3178765) (lf 1080958477025542188)) (node (node (lf 10805805200) (lf 8191047997842755108872) (lf 10805805200) (lf 10805805200)) (lf 1613973) (lf 3359063) (lf 8634103147273783115830)) (node (node (lf 1053936882281627786) (lf 101164465569804) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 135255904018658) (lf 4832313355) (lf 1035947767908483144))) (node (node (node (lf 9887652990688889487364) (lf 1130534357481406472) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 105015777091751) (lf 2023603) (lf 85770363273244)) (node (node (lf 10805764233) (lf 138003609010270) (lf 10805764233) (lf 10805764233)) (lf 14698537163) (lf 3195163) (lf 98964502806580)) (node (node (lf 12148056227) (lf 855775197792616456) (lf 12148056227) (lf 12148056227)) (lf 794715) (lf 3285391) (lf 1035947767908483130)) (node (node (lf 103915460010125) (lf 882787995034877974) (lf 103915460010125) (lf 103915460010125)) (lf 1621361844068057160) (lf 125353654517832) (lf 1080992560946430024)))) (node (node (node (node (lf 1335435) (lf 8486529214475047567450) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 765699902281170976) (lf 16040452267) (lf 16040452267)) (lf 15906676909) (lf 8053850123)) (node (node (lf 2214731789) (lf 1130496975293464602) (lf 2214731789) (lf 2214731789)) (lf 12819284142) (lf 2105595) (lf 8633895976193365557292)) (node (node (lf 1286173) (lf 7674476113383164837896) (lf 1286173) (lf 1286173)) (lf 6375989323) (lf 3473717) (lf 1053941276905127988)) (node (node (lf 11208532105) (lf 999900281473581064) (lf 11208532105) (lf 11208532105)) (lf 7181492323) (lf 3408255) (lf 125351037042752))) (node (node (node (lf 11074183301) (lf 128650914381920) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 104465013719082) (lf 1466419) (lf 1466419)) (lf 1080995317913796782) (lf 126453166309478)) (node (node (lf 1812111379) (lf 138001461329958) (lf 1812111379) (lf 1812111379)) (lf 1614019) (lf 3227907) (lf 1035922479141093420)) (node (node (lf 2214846491) (lf 855766401699463176) (lf 2214846491) (lf 2214846491)) (lf 16174948497) (lf 3547567) (lf 100063611781174)) (node (node (lf 32438613270563) (lf 855765302456254476) (lf 32438613270563) (lf 32438613270563)) (lf 125909249589412) (lf 94567329103916) (lf 126451891093568))) (node (node (node (lf 1138699) (lf 1080992561483350122) (lf 1138699) (lf 1138699)) (lf 103915996881045) (lf 9445818464107209818288) (lf 85766739279900)) (node (node (lf 1482901) (lf 138000521019440) (lf 1482901) (lf 1482901)) (lf 5436416071) (lf 3211535) (lf 98962489425972)) (node (node (lf 2886000675) (lf 7231844327605877866504) (lf 2886000675) (lf 2886000675)) (lf 12618104422856248672278) (lf 3178845) (lf 1053942376416755766)) (node (node (lf 26941055131661) (lf 1071933684510670860) (lf 26941055131661) (lf 26941055131661)) (lf 135255904018598) (lf 128649974464523) (lf 126450683084872))) (node (node (node (lf 139275) (lf 1130496974353940492) (lf 139275) (lf 139275)) (lf 9076653869361651925142) (lf 1859763) (lf 981870489130188828)) (node (node (lf 12416458901) (lf 138003608223814) (lf 12416458901) (lf 12416458901)) (lf 15772377291) (lf 3162407) (lf 8412697181293080428596)) (node (node (lf 15369347237) (lf 8191102041038283653128) (lf 15369347237) (lf 15369347237)) (lf 1826911) (lf 3359091) (lf 126450683084858)) (node (node (lf 8707709976289488486540) (lf 720660607472500762) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1630363545429098538) (lf 131950724382792) (lf 8456699976)))) (node (node (node (node (lf 7158066364012550996100) (lf 8634112174264247173210) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 936836688792567840) (lf 1450033) (lf 1450033)) (lf 69826572574827) (lf 1035953267681312868)) (node (node (lf 3288473609) (lf 1130517866014703642) (lf 3288473609) (lf 3288473609)) (lf 21475369008) (lf 2105533) (lf 94566456180780)) (node (node (lf 15944730714125) (lf 5682263782215928414216) (lf 15944730714125) (lf 15944730714125)) (lf 7449862223) (lf 3424567) (lf 98964503199796)) (node (node (lf 12416589989) (lf 936853185225162760) (lf 12416589989) (lf 12416589989)) (lf 15369789635) (lf 85770967253020) (lf 8053768256))) (node (node (node (lf 73735) (lf 8855473108646722584676) (lf 73735) (lf 73735)) (node (lf 3959840787) (lf 909831590145245232) (lf 3959840787) (lf 3959840787)) (lf 1076488969238724782) (lf 131950724448368)) (node (node (lf 10403111059) (lf 1130534359494672422) (lf 10403111059) (lf 10403111059)) (lf 1613957) (lf 3318163) (lf 1026915281496997932)) (node (node (lf 6375596059) (lf 7674521149379438624776) (lf 6375596059) (lf 6375596059)) (lf 5839151171) (lf 3293511) (lf 8412697182392592056374)) (node (node (lf 90067113590792198824411146) (lf 855771899526119436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6913024071) (lf 1026919680415924276) (lf 8456699968))) (node (node (node (lf 614411) (lf 1130496974085505032) (lf 614411) (lf 614411)) (lf 846776247694688404) (lf 974899) (lf 1026906483658850332)) (node (node (lf 1237015) (lf 1130534360165761072) (lf 1237015) (lf 1237015)) (lf 4899512329) (lf 3178773) (lf 1026919677798383668)) (node (node (lf 15235063971) (lf 8781370829800298774536) (lf 15235063971) (lf 15235063971)) (lf 6107521051) (lf 3424613) (lf 8053588026)) (node (node (lf 1351106279510458380) (lf 999903580813770772) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6913040457) (lf 8053587979) (lf 1053967664244621384))) (node (node (node (lf 81605370723245044590002182) (lf 1130525561656688652) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12416639157) (lf 8121147495) (lf 8486529180390187106332)) (node (node (lf 1515681) (lf 1130525566220091472) (lf 1515681) (lf 1515681)) (lf 14027415693) (lf 3309863) (lf 981883683269722164)) (node (node (lf 125905692565637) (lf 7453250292487068925960) (lf 125905692565637) (lf 125905692565637)) (lf 69825364451415) (lf 3539315) (lf 125352379449402)) (node (node (lf 3288719403) (lf 855775199000576026) (lf 3288719403) (lf 3288719403)) (lf 9224444023324234498218) (lf 9060483158) (lf 128649974775894))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 126452293746774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468967) (lf 855780696558796826) (lf 7449468967) (lf 7449468967)) (lf 15906726117) (lf 1026940570868416602)) (node (node (lf 1433739) (lf 1130500273559961622) (lf 1433739) (lf 1433739)) (lf 172627285393450) (lf 8523800631) (lf 1053928082765594652)) (node (node (lf 50031738740763) (lf 6124949611188743929864) (lf 50031738740763) (lf 50031738740763)) (lf 129755929673868) (lf 3391789) (lf 98964100350004)) (node (node (lf 10847144912193109417990) (lf 7453277314084833198088) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1827022) (lf 3449251) (lf 1080992560946430010))) (node (node (node (lf 1409392645) (lf 1080983765390327898) (lf 1409392645) (lf 1409392645)) (node (lf 11879702701) (lf 104464611065892) (lf 11879702701) (lf 11879702701)) (lf 110620845065368920025317422) (lf 1080989264223535204)) (node (node (lf 9731940489) (lf 1130517866417356832) (lf 9731940489) (lf 9731940489)) (lf 5033730115) (lf 210015244697694) (lf 94566456295468)) (node (node (lf 86322065875085) (lf 7674512142180183867400) (lf 86322065875085) (lf 86322065875085)) (lf 16040714443) (lf 3473723) (lf 100060390490166)) (node (node (lf 101166882275492) (lf 909801896486158344) (lf 101166882275492) (lf 101166882275492)) (lf 15772442787) (lf 85771236081692) (lf 8053850176))) (node (node (node (lf 1237127) (lf 1053967665586847844) (lf 1237127) (lf 1237127)) (node (lf 12282388627) (lf 122058139484230) (lf 12282388627) (lf 12282388627)) (lf 141303419363537) (lf 8486313007608072929308)) (node (node (lf 1220755) (lf 1130514568553513002) (lf 1220755) (lf 1220755)) (lf 56630687899719) (lf 3211529) (lf 8855491092258906521644)) (node (node (lf 53330676293661) (lf 828747002958528520) (lf 53330676293661) (lf 53330676293661)) (lf 14698569923) (lf 3293515) (lf 1035927976699232310)) (node (node (lf 783720904639398026) (lf 765688907164893196) (lf 783720904639398026) (lf 783720904639398026)) (lf 61029808136231) (lf 100064618414134) (lf 8053768264))) (node (node (node (lf 1155085) (lf 1130514566271811592) (lf 1155085) (lf 1155085)) (lf 1396180759362289702) (lf 2056439) (lf 1026906483658915868)) (node (node (lf 100065692762246) (lf 16845881414) (lf 100065692762246) (lf 100065692762246)) (lf 12175328513094792527882) (lf 3227927) (lf 1035926877187407924)) (node (node (lf 55528894275619) (lf 7674584199774221926408) (lf 55528894275619) (lf 55528894275619)) (lf 1126021967331803290) (lf 3391851) (lf 8456306746)) (node (node (lf 95119232770189) (lf 747680006213517334) (lf 95119232770189) (lf 95119232770189)) (lf 7584129097) (lf 9060483144) (lf 1080990361923141704)))) (node (node (node (node (lf 1335431) (lf 1026940568519573594) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 882790194058133530) (lf 16040468655) (lf 16040468655)) (lf 1974509) (lf 119855828107354)) (node (node (lf 1695919) (lf 1130534358420930582) (lf 1695919) (lf 1695919)) (lf 12685058221) (lf 25233924214) (lf 810742498980167724)) (node (node (lf 119857237680266) (lf 855760904141242376) (lf 119857237680266) (lf 119857237680266)) (lf 5436465223) (lf 3375413) (lf 1026919679543509044)) (node (node (lf 8486322024707295297670) (lf 101164197134344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1859683) (lf 3416479) (lf 5771952192))) (node (node (node (lf 9463472261) (lf 125352379449440) (lf 9463472261) (lf 9463472261)) (node (lf 132503030833297) (lf 855780697632538666) (lf 132503030833297) (lf 132503030833297)) (lf 132507192058031) (lf 125353654681700)) (node (node (lf 14027202705) (lf 1130534359360454692) (lf 14027202705) (lf 14027202705)) (lf 14161584323) (lf 3187075) (lf 981879284820557868)) (node (node (lf 846764701413228684) (lf 6124994647185017716744) (lf 846764701413228684) (lf 846764701413228684)) (lf 12396716465226540187664) (lf 3408193) (lf 100062001168438)) (node (node (lf 101166882259080) (lf 7674755336560062316552) (lf 101166882259080) (lf 101166882259080)) (lf 1603336999258325028) (lf 94566053412871) (lf 125352379449408))) (node (node (node (lf 9740205138888510980100) (lf 8855491124144743727206) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387137825643986964) (lf 1071964470836248644) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1153054011731837136) (lf 8412535038512355262492)) (node (node (lf 1286293) (lf 138001058758704) (lf 1286293) (lf 1286293)) (lf 98531217821735768159698950) (lf 3195149) (lf 94566456688684)) (node (node (lf 1335331) (lf 6125039683181291503624) (lf 1335331) (lf 1335331)) (lf 14094467220) (lf 3408215) (lf 8855464076158700388406)) (node (node (lf 1053937981793255562) (lf 999903580276899852) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1108016365720846502) (lf 125351036928011) (lf 119854821228616))) (node (node (node (lf 9887652997286160605194) (lf 1130488178260787212) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 105015777091735) (lf 2056419) (lf 1026906483659030556)) (node (node (lf 1319063) (lf 138004682752110) (lf 1319063) (lf 1319063)) (lf 15772278987) (lf 3244315) (lf 1026919677798563892)) (node (node (lf 15369281699) (lf 7231871349203642138632) (lf 15369281699) (lf 15369281699)) (lf 745501) (lf 3309935) (lf 1080983764853276730)) (node (node (lf 6936768500368374268044) (lf 936831191234428950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1925227) (lf 126452897726536) (lf 128650914381896)))) (node (node (node (node (lf 1335443) (lf 8855464095949909688410) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 882806692772347936) (lf 12819226791) (lf 12819226791)) (lf 1941677) (lf 9329115232)) (node (node (lf 3288473613) (lf 1130500273828397082) (lf 3288473613) (lf 3288473613)) (lf 1564854) (lf 2056429) (lf 1035922479140782124)) (node (node (lf 18143888236565) (lf 8190984947447971807240) (lf 18143888236565) (lf 18143888236565)) (lf 7449731147) (lf 3522869) (lf 1053941277307781172)) (node (node (lf 12416589991) (lf 882809989696618504) (lf 12416589991) (lf 12416589991)) (lf 7181459523) (lf 3441023) (lf 8053653568))) (node (node (node (lf 13221666949) (lf 131949449314400) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 909831589742592042) (lf 3691421747) (lf 3691421747)) (lf 8855513644349823500462) (lf 128650914381835)) (node (node (lf 1812127763) (lf 137999849930790) (lf 1812127763) (lf 1812127763)) (lf 15369543875) (lf 3252619) (lf 94566053838892)) (node (node (lf 2214846487) (lf 7231799291609604079624) (lf 2214846487) (lf 2214846487)) (lf 131955422773392) (lf 3162439) (lf 100064014434358)) (node (node (lf 58827831877675) (lf 675616914617319436) (lf 58827831877675) (lf 58827831877675)) (lf 1062975421309026468) (lf 98959939239947) (lf 1080992560946430016))) (node (node (node (lf 106507) (lf 128651317149802) (lf 106507) (lf 106507)) (lf 846777897163571364) (lf 1153054011731607728) (lf 981870486714007580)) (node (node (lf 10537312389) (lf 1130514568956166192) (lf 10537312389) (lf 10537312389)) (lf 44535120453641) (lf 3244303) (lf 1026919677798334516)) (node (node (lf 11208532131) (lf 7453205256490795139080) (lf 11208532131) (lf 11208532131)) (lf 1794139) (lf 3318163) (lf 4832362554)) (node (node (lf 24741897609229) (lf 855768601528057876) (lf 24741897609229) (lf 24741897609229)) (lf 1108016365720846502) (lf 8053538827) (lf 8053850184))) (node (node (node (lf 253969) (lf 1130500272888872972) (lf 253969) (lf 253969)) (lf 9076626847213796245654) (lf 1728691) (lf 1026906483659112476)) (node (node (lf 1515669) (lf 138004682096710) (lf 1515669) (lf 1515669)) (lf 129207314768067) (lf 3211559) (lf 8486484157588052852788)) (node (node (lf 12148056197) (lf 828755799051681800) (lf 12148056197) (lf 12148056197)) (lf 53332690034775) (lf 3391859) (lf 8053850170)) (node (node (lf 8707709974640019669132) (lf 6272631660065350516762) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1630361895557480490) (lf 9060679752) (lf 1026940568519524438)))) (node (node (node (node (lf 872488965) (lf 8855473103149164445786) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 999887084515278880) (lf 35737416622125) (lf 35737416622125)) (lf 69826572574823) (lf 1035953267949748324)) (node (node (lf 5435957257) (lf 1130534358689366042) (lf 5435957257) (lf 5435957257)) (lf 21475368992) (lf 1941693) (lf 1053936877918748716)) (node (node (lf 18143888187405) (lf 6124985639985762959368) (lf 18143888187405) (lf 18143888187405)) (lf 14027448523) (lf 3522871) (lf 100062001053750)) (node (node (lf 11879620745) (lf 1071961174046523400) (lf 11879620745) (lf 11879620745)) (lf 15369789603) (lf 1026906486276390940) (lf 1026940568519524416))) (node (node (node (lf 188423) (lf 1035953266674679908) (lf 188423) (lf 188423)) (node (lf 12282405043) (lf 12752191558) (lf 12282405043) (lf 12282405043)) (lf 1974385) (lf 9329164408)) (node (node (lf 7748434236364146507923) (lf 1130500274902138922) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15369543813) (lf 3449251) (lf 8634112148975479734316)) (node (node (lf 6375596055) (lf 8191029983444245594120) (lf 6375596055) (lf 6375596055)) (lf 5839151123) (lf 3162443) (lf 8855419040162426601526)) (node (node (lf 90068884478223274941366282) (lf 720652910891106316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7449927751) (lf 98965107179572) (lf 125351037157448))) (node (node (node (lf 1155211) (lf 1130500272620437512) (lf 1155211) (lf 1155211)) (lf 846777897163456660) (lf 811091) (lf 85769960554524)) (node (node (lf 10256632915856606773254) (lf 16845881528) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 5436416009) (lf 3195157) (lf 1053941275965259828)) (node (node (lf 11476983971) (lf 828752500516749320) (lf 11476983971) (lf 11476983971)) (lf 52232909840411) (lf 3457381) (lf 5771952186)) (node (node (lf 97318390292645) (lf 882786895523250196) (lf 97318390292645) (lf 97318390292645)) (lf 8121098343) (lf 9329115200) (lf 1080989262411497544))) (node (node (node (lf 1187979) (lf 1130534357749841932) (lf 1187979) (lf 1187979)) (lf 12416639157) (lf 8121147479) (lf 1026906485001322524)) (node (node (lf 1515657) (lf 1130534363252768862) (lf 1515657) (lf 1515657)) (lf 13624713357) (lf 3162411) (lf 1026919677798645812)) (node (node (lf 8412526040113556504708) (lf 8191120055436793167880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69825364418591) (lf 3252619) (lf 125352782102586)) (node (node (lf 3288719399) (lf 747682205236772890) (lf 3288719399) (lf 3288719399)) (lf 9224444023324234301610) (lf 9329115222) (lf 8053850198))))))
set_option maxRecDepth 524288 in
private def p16026 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12dc262853b000b001402841838afe14ea07ac491109e1e0c0db82248147010402188b681332acc471407782aa061203ac0e9000222cc04c887f00ea01dc10b88bf030603d446c80a301da228a07ac1551542225c17484f7096603d446d832114c90ba610380410d99060e55981ac81eb2a8c2a082fd11ae0fc41af82e880ef21fc03b8099000203a445982070082221c10b88bf02aa0eb442f809b11461b2c07a8897030602dc27d84b909d2037a1d6c0e90002026410b88cf116622fc0aa8aa3040e010424c8497092a11bc23381a108a20f3c45583b303e20f040c284f9096e15ac1d688d908821b0421388d3836e1e0a1d6c49106020bf446988d7075a0fc441d4aab88e2119c13b8296954b0aa41a882ce90ff026402f80e9116600045558217117e0a640478aad10fe2a92556c155040e01043668aa1112e2a8c103804109f212dc26b807d027a299446d4aab8922016402d8897117e2a7c1098aa9802e073a552caa3040e010403e84d7096e13e447282610536084c45f81550d992396020849103062abc0a788bf0426073a43fc05f11ca21fc54cc6cb1145026604c829691cb04d409b88971552221a366c3c1030902660748001013223644598691156a22fc0aa8207008209840c184f9096e135c43b8057154611c423388e500fa02544518a990d992a8e18d88d4953321dc02b849314da236c18e807d012603b442f48e5892623945508897027a29b446d409991661a4455a88bf02aa081c0208261030613e425b84d710ee015c04c831100fa23945508897027a2a6446d4aa180c22aa254cc057062213dc259854114ca0c9446b88d507e20aa41734a6589260e12472c47108ce1b3614082768d8f124436086c708421b3246ec07d09a612bc2858443044923362c6850c917b15fc27348af892e125422848a989ce227e2bf84d6911b04ec09e888c800b0014165488f80b2016c44a4869814a02744344883856e0ec243fc8970276221a436c58b09c504a601f81288d6700fc011809b0d3b013403e84f1954a1312071c56d09e1000600084ed11b9000600080e30932125c10e81f1042f084c14c41eb83fe010403e84d7096e0a5c27c8261030503d6130829681d3085c14c40018d3a000445486cb113e0a5c13086b310da00f407181eb11ba079c46681fd01d212bc27184f5155e22f4138888f154204ec06f40e9852e1a7407181eb11ba1acc436809d007a0004454847108ce131402680e90042220c14c80f5042e09da365c123029103a601e80e9009a0084441400180021acc43640018532085c45e82970d3a038c0f588dd03ce23340aa81fd04c2000455646b383422392358c58b09e91a7607184ed0d23126424b849103ea07e4031821302b2073a2bac58b0a6d0cb61878043027a01f426984d7095e12dc2a5853b065a0ddc16444f38b1a1352276c20d0531038e07188e48293124c030810e81c7038c14c4129816e01f426984d509ae12bc25984b709e613b4273814902120ddc07040e3852e020c0438ab5119a038c10688dd03a622bc0ea887f006201cc10b88bd02aa07ec130826f111e068443680011152048c0948574800301040c184f5095e131404e8ab10d22000402646918082037c0c184e90ada13ea2bac89f016e04ec0208883034221b4010809d01be0134271858b098913ae2c684de81c70a5c54c849309d61ac45558ab5119a223c07184850d5e12945308a5c89d70a5c54c8ab5119a13ac14c8217052e1244365869d15562a8c359847108ce223c13b80e304fa0cec367869108fe297411c8a650b02164c2ba4ab58922018c55b44eb956a124c27588ff0532023c1c440e381c62a8605880b7154113ae4478aab09260df455f835f113e01840898ab901622334071c03f052e0a6413081fb042e038c45e84eb02aa060c560c4bd09f92afe249849111f601941ad889f0226006417c808f05312af62ca85678b1e159a55dc4fd00fa12f426c4aa989262aa255cc491156f084c0e54ab591ca2ace137829695572aac14c4ab1892604d409b889f111e01845544aaf82aa060a555c493010e023c555838511fd2ab654c888e9557124c09f813d111e227c554c0bd02252a9e03e850b154b162c2694aa3892e11bc15d83b09543227c54fc493153b01840894a9984de2392359c4930d561af43598379153223fa28fc21b05311306260851e94ff29fc2904a9b951a2a0a54bc47b152e2a36546859095331aec54c8a870d792a661ba85810986164435e8a9788f6129a53dca7b0a412a5611c8a93891e0934548c5830a23163c2884a8f8a620a72546c4c30b02123a545c489058e0d4a544c23f04b12a1e23d848e82b7056c00e4a85898614b2541c487094d1466261852d053d144e2c98518897f144c14f84bf0a612a062c88a7f8b26143a53ec237049915e62bc846494f7164c2c04a79897e1474134454d8b26153253bc5870a2529d620482f5060529ce243826683cb05640f281c694e3089427a858b0a1505762b684e882b7056c0ae847890d70d5c536886a94df14dc2c5854a90d7219c1af886a94db0c841c24a6b842a072a534c15f038d156e2c7855a94cf105c2504a6587261192531c4a514c3160452fc5930b21297623f848e94b712042474a5986860d1400e4a57891e11741254a5584760a1a529c15f0422063a528c22303b5) (q (ReplayFast.packedGroup 6 0x14c2278c15f0422073a25dc557097513a603e84d989e2013a264c44908710f0628c8520847b161c2c241bf89b201f2088c89915422222087c5530ab21662061c239049900be01780c30d2e044455088890992229409b803f11a208f424c84930922044c087800d003202ec09984e9118206fc27a88ef07820c2c18b82f911d10f060fe805b078113d64528889092212dc191832911d623b4473838d06a21ff225bc495092e12440488439015611620dfc8d1118207f402d80a1047a124c248808f05f223a427a8219116a03bc0aa83bb037e10cc280843f096d13d646888c103fa016c05088ef062e2372274c07109d1132611e8aa1111200fc46884930922044c08786cb002e006405d811510f2220402b8097004e01a426784cd0b1a162c26a850d09fe13240e7808f03f6085417c822511de23a4222831711d601f4536813f11d9132643c805711a223040fe81bf02aa054c45a88ad0326237a11ec499092e1244031805f03ea16b2061c02f0d2e226423788df033a125c1d98aa108e2119c0cb827b092208f406186950e9a08b43a983e70e61030e061821d04760704144423d892211bc0ce84970766065c233869f0f5608b43db83d907a61eca0e0c29d150a1482061c4910d3208b4113829911be12443c3846f08ce125c0cb819d07661dec1ec83d30f0100be01784ed038100be0e0802f1132237c550821d08e2119c248819704f61c8c3ad81d109d22a8414e8889118222d4297820304c6144406141c1805e1a5c08888d1092207043ad412382ca048a110ca910495070646f8221043e074427484910baa174c460868303a622d44568155034207044318503024e15fc264804c82231a5c44c40a7890a0dec253402f8d2e13d405385210b2614b401788d111be0674456829d047900be27a8899154222240e884e9118206cc05385210b26143c0e981d510f2044444080b3005e15b611c824a89eb029c29085930a1e0744130823b0ada13d427488c10366030c45a88df0d07064c0cb88ad03a62342061c26109ea074427488c100b6237c06181d303ae234443c81a310c602a4550888900c2124c24881130d96003400c88a5026e1acc185809105f2083c474831711dd13a6030849109d1030e46f806103a21244456824b0342067443188d1018621e40ea88c102b20732061c09d024e2a844448111110202cc2598683018515b6130889909eb083414d44e9839a138e00b8a9e847b11bc24b849107661cac13e86df02d21eaa091c24b0a2e14d42c48a5a814f0a24145823d047608e40d9802f89ea1a5c0e8889910c61ad443c8aa11112029c0178123114a04dc0888881007e037c27184e90b1615b426e84fb01862abc01588b5032a22b235ac1d703aa22b40cf88d089eb1a5c44c86b5114a1b2c43c809309e91ad604d84f5824e00f402684c5098e162c2c684f509be2abc45a80c310f2075c0ea88ad03222342061c0610926044444080c3022a043a088c06109260442093c0610926007c01088791102044605d812702211a5e14c820d84360834001469184760a22341c4df0b1a131a320c459087116461e9843c8ad7147c00144c3814e00ba109c239098507ae03182130922073c0a781ea8a6f028c557450b8afe1322259c0410965130e1258a7f051112be2c98520800712bc00144b7919a0892001c0e900062aaa259c021009912be14082968783028446e43ad91720f1c47941a58b1a133a0a1caa70449000e000800301d2050c1df88b6828700041e0800281eb130c2c884a681df016c020815500ee06fc27b80a58b1a1402051c89f09f101d602080768007000403a80e9092e1254237846707ae000c051844308a21244469884e814703bc001805b01d2028c233846f07ae2a8400080750402125c24a81431126055403b84f509ee12bc259850b0a0206fc1f8889b05fa115444e80a5088a03d20a1c497028603bc074846708de0f5c0008075092a069422a84430759108e20e8820875b01c425b41a5800603bc07480a308ce11bc1eb8aa1000201d410082fd115e108c22184b7075a0692211c49309220fc41ae881c834b22e44338077013a29c20a1c0ef0006016c074846708de0f5c55080750002125c24a849309221ab434b86bf0d8a06940dd83f10846115417e88b91136041c08281eb0c8202741d6886a81df000c02d80e90146119c23783d71542000403a82010932124c248869101de04bc29b856b03aa025c35686970d7e19040dd81051126224435a814303d515ae02d887310de21c403b80a1026a2aea29bc49306160c7418d838511e9069624886bf0d8a1074363400381d2028c550800100ea080407881a5118a217418d809d000621d400f80ef10ea225444788a1097b04d408c807d00d612e6269858b0999000e07880e9034a2174462800305ae0b4c46483011185069624880630426072c0d28690805f017c0178072896f124c40f8783020a1a0a1d6c49901da03ac096400589ea13f425784bd098a14f4002400381d20694051846708de0f5c550800100ea080445888c510ba0c6c04e83ad05fa231c15482cb0a6e14f425784bd098a13f402880030309110626b807c875b125c24a84550759069602f84910426072c14d81e704de06921d6c8690402124c4478895118a232442e831b088a207c3c1810705d301f426984d7095e) (ReplayFast.packedGroup 6 0x407480050022016401e8493092222d4460810700c60f1c40e86971042053c20e81cd03a2050a00dc00101d2006c47340e98b220cc200dc01b0132174c02c803d00fa22d426b857f09f200f410b401b80361364460401b800223aa002c099061a000c18684190d7d000604c8495092e0cac000830b061e0d6c22c830f062223dc248830b086611bc23383d280030264000800300090006000832b000a086c14d801b04da238200dc09911aa190410d829b04c2016401e8329116e23d40ff813d03d601f429b88c4800b239c000c32b01320044249846f08ce125424b84910036115400280e900020f5c18d832f11660f1c211881c800b0014249818700360cb429186c701320eb4468432d8656026424a849700361154008846f08ce0f5c08388d106371114197401b800a0cac04c8495092e124419680990656001402984930036061e1c4833080a7125424b84910635006e16b809900b200f400d85d300fa134c2c584c500a5006e186801b03fe22d200dc00500b200f4248807d1182006c10a8683030d0c3604c88d0800b0cac04c80110926125424b8491000a148c18680e908aa234425b8331020e2304192844511d20fc441144b781320014291830d01d2234436383ad85ae016401e807d09a6162c2a582d3020d0c36002808f06520c34198850311190c360478299064e023c16b809900b200f4248830d000a008e29188c0800b0b5c1958099002211bc2338495092e008c22a83d7075a041c1978445000a2342197c493092220a44118421103d001601e88b3065e0f1c00243ad8d3a12dc0004023811e0ca401182990661008e047829900450cbe047829b04c2022447288b28047023c04482d70132016401e8491065e23040e78159116a234445681ff00450cbe193808f05ae026402c803d09220c362e9807d09a6061c2c583bb0a9610d421f832e81330c3404c820b05310bae15482ea866304f4476430d91be065c04c418789ae15fc29d830d11d1026627680988147028c03e40998022026447580af030e0c2c1984187813223ac0578011030e23b41908330830f026447580af002204f40c383318546239c08388b5092611bc2338491078e0f5c305860d103a1db44108091083a082440f88c1045206dc35642a38922083c2644187813223ac45a8059007a0c7c19188e911ce1a7408382a9078e01f426b857f0a76061a04cc099116a0a8c249838900220164194832511ce041c47483c705521b3418642cd8b1a150204cc30b061e0c4404c88f68547239c0088059007a124c237846709220c3c16b872301321a741eb88ed116a041c09e83c700fa208440e84d309ae10742c5857f0a9614ec198837b05920b3415182a909720eb447d472385ae0c3c0088059007a124c2378467092223b445a813d0e46041c34e83d7078e01f4410881d09a6135c20e858b0afe152c29d833106f60b32391c30f0022016419388e905521b341e2830c8d9b14e42c6854105c9078e43c81e311811afe28f81068d3f01f445480e08c83125424b8491065b086c32040118022124c19683848b23124c53688ea8a0709c414d44b98926124403282f8865b0044192808f06ba0cb225bc201040e22ca1adc495092e1244195831111ee0c6e10c864085a711141974217878a01da04cc46f08ce12441078590802300441ad869f11ea085c25b88ed05a6026444642d391fe0b4c102831b00b200f40aa83c70d2d12de049809f0d99085e1ad88cb042e23b20f1c20903c50b4e07488ba804b075401241fb84c20a6a0dec0650926124418f80af0e460be2083c00111dd009600f806c8023016401e84930922041c1ad869f00ca0c9c00d82f911ea232c15182ad11e2009416984b711fa0bf443e8093002207ec107821911b622ec0ea8155037a0144285850280230194193849309220be400884b9087112de25b830f013e124421c843d087e0eec1978a6f0d7d1a7e1ad835d11f10c36186803d05521a7a35fc03d0d3f0b5c16544f1813a024c43b43098922018c0e7800f061112e603286de8613126424b849100c6072c0e7809102b213c2083c107061212de10d88ec86130a644764107820a041c02c803d06120cac25b81fb041e086c10a86bf11821a7c4688093003e075425c8068896f0c241918493092210e425b806505f20cd4391c011012112de1af832d853223a2184c0590926125c248872300ca0c9c17c82a3055a0c2403384b703f6086c35f832d11cd12de24b84910e460194249832705f20ab41848011012202a425b472386be147c47446df866a0242278c0ab03f1006e0318491042a073c00d8493064e0be226cc32308de119c248806309e208542c8432d813e0b5c196402380fa008c26c46cd90fa0bf447e46bf91da23ac43c835f0d7d136e26d807c8d8f230410288ee8d8b00f407042eb87e20baa174c2d9007a0ba2360c4d300f91afe17e88e88d6b174c46046b3828623040e988ac8d3f0c64473469d91de081c45a4699878e01da34bcabb030915de2c7857708c91a5601e802300991a0e1dd843c8bab00f434e45d383fa23420c3c2d90595028e05181868b5b22f427744f3800e01f427984b083c7017c24881e3039512e625c807c8b33135403e4585841e113a291c06309e1148602d81bc8a3308240e744f1892213c2280c59509ff163c29144f5847a))) (q (q (ReplayFast.packedGroup 6 0xe4c1d7426b892a296a132c26508ba09aa195c32b09a1141e20983b08a07073c26344fd807e1a7a01cc039003913e61d184f1891611e2276c23f05220962274c0710265139e066825889c305cc12b44df883a12921fbc38f07ed1366206845889af0a8c12544d586820d3a269c2bb069d133e11b8268899308fc12d44bd85ea049a25dc2bb076d02ee09380bb01f112de2928a77018512d617a81128967035c1a744b1873e0e7400e44ad8682044a24ac4f5053d119606c825c88ab088c0ee428d84720a32226c23d091d11161c983f6862f017418b82e280470aa416c82cb00460142034c11f00d1108e1d08106817b02f407c4403882e0c1a200c3a108710e262038388815b02b402743ff80e204ba1fec341024d0fee148825687af08fc12b43c7881205221d6c39b07610e36226844b09410e261cd814886e710140a4436b84720a1a1b4c24b06cf14441b2c52f05390d8e07085ad02110d6e0a4839b074e05fa0f9c40b03e107be0f9849f03dd09b620484a08437086c04841e384da078a198c069065f1344196c50b009901f6010807d00990cae17480c485630b4c14f42af85620abc23c431f8a26143a13cc4d100d509ce139846d04f104a609e81288637010434b40a38082028a188c3151549027e09b809e861f04dc36240ef840603ba028c03d00a1013601e804c80db015c036410980b20422165c043059501a602b806885cf017417342cf80860b3a0c4c0410311038601f80e081bf00fc06f42e580ba0b92035c05700d501be02b806e861b161c2bc430b8b0e1542184c5870a390be62c3855c85d7163c28340078afe001a174c57f09c10b8e2c586c0839b162c0e642d78b1614fa169c5350a650b2629a8528854714d428b426d8ab2154a10bc5730ad1083e2b9855e841b164c2b2420b8a5615c2102c52b0ac507ae2ab856e839f16340e741e58afa11920f1c57b08c9001e25a8006839f12c400341cd895a001a0e5c06303c9072624883fc831f01240c741c780c6073a0dec063038d066e03181c8830f018c0e5418580c629a20a7c49306c905262488400826b124c1b3412789260da2089c49306c5039e02380e680e7017c039411189220ffa086c4910805041e24883fa81f3018408640e989260daa04ec063013902be0248a528003000443240a98002216a03ec4c70b1a137c062402f8ae61422008c52b0a91001646f8011000a23a4054819b034203e4550807d0206044445a88a511a222b409b80a1153e05440ff805d020600bc05880bb110200ac0578697030a0b8c05640af878a239a056c007097613f2054c00110c5027e05980de8037018400d409d8922146204cc00110c101f601f804111090016002800110c6066c46f407781ca02fa002c0051131014e0318a6a800b001446f800101f2218a002c01111d200141ae810711a211bc2338495092e11441e78443065d001646f88b5000a0ca45324005914a04d402c88ed062a014c19180050002218c19188d1014201040ff807d09ae15fc27c88c100ee0684359407783fe0104248843f08660eec03b4053914a04d402c88d1014201040ff88ed062a01f4269858b0aaa0d7c475838d02360dca027c0410309009604a84bc803702bc19080908023000443181a311bd000e11580908003000410682990003000401e84930922004444c88d1022201845508113004a005c00c80b1003623a417c88e7011e0c2c193831f064a000c0e786c7020e23b402d813f009e01f200dc001022222642498011004a049c017805d003622d429188c10d6a0fc408380990baa04fc476832914da014a04cc31311cd006e02e8001022222642498061022602ec4408149022a004401281270966131c2c684cf003604dc45286cb00d621e200dc01111a2000444c849300c2044c05d8881004a12cc262858b09a607fc02e803d00fa0c2c18a801a809f00f426984d70b1615fc2a584e7009e222c04c88fc809f0b5c16940258136027454c84f080230004017803d0926124400888990222041c0308113024e0064012805b040a0fc447482f911ce0c2c18f8325013e23ac47682d7027e13a2012c00304122302008c0010932124c1078011013e226447580610292044c00680bb009e00040888899024e00f41858327065223a447688e705520092027c04f0121027e000809b0126027c453887b0d96227204cc35101c1013e05480ad0265009616b8351009e0b24011c5750989004619182a2800700042498491113223040308aa902250006000856b09da0006000809d11a2008c0088001013e000c475849308de119c2488025041606f408388e911ce0fc41e683bf1039009601180110002024c04f800311d621e408382fd11d20fc445a8107092611bc233849107ae239c1e3881c8047000404e88d10002024c0f1400380060c8c1518001013a2342001c001013e23aa000c0990002000c28f800191ce000418584930632006e1c288ec800b0854184400181320004001851f0003239c011814f000203a402c803d000a026400d85230d6a01f426a858d0a82134c2c584cd002223ac08382eb11d20bf401288788047008c00d414f800203a402c80990036148c35a8491043223ac191843d07760ba4473401b91ce00040748059007a006c34e807d09ae15fc27c814f116a1a64083414f88ce006c23783d70d3a) (ReplayFast.packedGroup 6 0x24022802d05a2265a016c0010012037c092809b009a03f407b80b301160124022803b001e028c4ab89711346261c09b82a5005a02840ff809f034a073c30e815112fa25940de81d103ce01a44894181826e028427e40a38002013400480df024a026c07e83130116012402282d112de25544c283c5026e02840ff81fb01450496092805d008a0bf416889a2824b015c02282d11221027e272809f0b31037e004804d0b7e011406f899c823b01140068115022e03e44a540df81160a0414a409f858a038204dc009009a000416d8099089201241e8844b045a067414183b9008a0b44305858f12c502660468081066d01d60458081046501b602282d112a901360228009009a162c4c9404d808a0024000855b01ee01140238009126602cc024896b01320004046808100760c04486802705f6264418982a9066e00844a9806d09ca013409d8947024a118a036c057009201144b5808b0076003c16681a5039e1874173815112ee0fbc4af819b03a2077c036809713010136004804501ee011c4998001016602340708351070e2652010c02700ae02cc09b8613012a134426688bd000e0b8c0c080de80130b64000c5930002174c2c980f70002008400682df148a0c044e68093009a131c0d2806b022a047407c8a0a800303f42c980f70002002401089bf012601d413c89bf0126072a03ac11508ba003407c400985be0b7450e83011435000600480750002164c07b804713de01f6059809b00f901d600080f7001a045408b800901f2284a004c2df0b25000600081370b2603dc023809b00420b744f6804d0602131c4db81a50c2500062c980f7011a02042bc8337001201d404f8000839700841964001813600840228001007612841c6844705ba013426284c7034a184c4e589d513a207fc17d831713a5027e0468081066e15e418082fd0136008402280010076128422381ed040e0b7452685d5009901d62c980f7009201d44e1830105ba28b203ac0470092279c059809b00420caa004c59305ba00242c980f701360084024807513860cbc30940758012164c07b809b0042013426381a50c26027c4e882fb00e9027e0458049008a003c0de81cb03c206a203ac09b0042011c01d804d098a131c43686b1034a184c4db89d3138e02cc187809f0406187403a8263062a0cf415581e28013164c07b809b0042011c18082fd0012013426384eb05ba27b405980c483db0b745274009810204540048073022e026c0108049008e00ec00681e903da03e450889fb140a283c4ff89e5054e1a54059861d098d184e08f86128c3b016c0aa81ce8c33009c309c09500d5183e1cc8607881e0eca092c00d024a03e2302c0270c07025419543d585760ec4188c473069d03de022831107aa180c30280f71245181602282d101ee2482301c3d50622011430242db808a180c4d082db135118162ad898e8c070b54302453985a224da1eac2dd06220b6452180f713bd0d2e206856286230d3430183d506960b6402283190092011c01d89271236247c17d892505520f141888539059a0b941ab835f0b222472301c2d5069701141a5834d13c20b7c4914601836e29522fec41f0a310d2e1ea837505f60d2c08986010bfa180c1be86188c030f541ba82fb0696044c15d86010c0e0fa4307460186f20ddc300431b82aa0c6a2adc2d113190f5602283d50c26156c494461b878a182c319461387aa011430980f7131d184e07b804507aa0b441a6898c8c1b0e641d9460b87c60fa430e460585a226922eac31709890f561ea80f70ba90f5616c83d48bc7144412843d5811a0e1c4f143d187aa11a41e845d58baa0b644ed45d5869a174e16e82d91485118e1c681ac8657047c195445d88ba27d408e89be88bb047c08b89ba86a7118c22e83528b7f0b7c2d645b185ea041a2d6c2d50b2701140458299133115ae0a8856a8a4704ec2914591801a2a722c7c5b10b7e05a4315458d8b1a241408e89408b1b047c08b89028ab702341c3432b865601aa2a7c55b0a9d162e02282d5131d161e1c3895a8aff011c02282d5127115f620683b08af70db42f14369846e0da2200c3d308020f522bcc08d0102103c19b4575950615ce14e857185a6166a274c29309d115be1cc83d283c712240f18a8a8ad707fc18d454782a2081c027410d8742043224dc085010610f222bc0b5023a04220dfc2e7084e07ac2a3403f807e04fc0df418984060622229c4530936115a1b1c13b016e045c1b1456984fe13b22b2c2f5060d158e1cc83b08ac3126c17783048abf0a4c20b807103e9135e26b85608abb1574302837b0c2515761bb837d0c3515660db8a0106ba28ca21dc149021a101421d4557885211422aac17503dd154e02f8061026115461ae8a368a97075c0e989c88a93160c288856c83ab27040ea8a248a83041429fc61107fb019403083fc8a7710440fa4537842e149a011c313004514a602f8061023304642944269890209a208cc11913b204744de453594f2165a294c52913e509a6134848f09821622299c337060914ae00980e6861b0c342cb452993ae047c4dc4119822e04644da445f88b6117c1a9416182c2058c23c41cd808205440e64523816e13f218ac05d062a0b8a28ec0970142241228cc4830949145e29785310a2208f452b450b87d20f943f3450987be0f8c1ed87de892b)) (q (ReplayFast.packedGroup 6 0x9d42ce430780be0194183427b80c20194093427584ea064c13d45bf86da1f5a2dcc0e504ed16b61ce88828b4306dc1b544d1881a0b0426843f388f60fca1e5c3cb08f116760a881fb000208842e34563873e05c41d945618702158c408447d86661582035c06b08f9164e0fb81f90452071a0e6c1cd0ad916460db828a83b706dc0ed458f858e20322c6c1b102060a2a2c5c429039115e60e9836a8137026c1e84523893a04ca06fc0df145e27140ec8a2086431274228420986420e1a070c209030d02ce05980e0897315e434740058972001225fc4bf04950fce03583f2864b0c9409344cf86a2148a18fc2e7063e133a2c3c1b703a91616245856908f115fe3bb837b0ed1083610683f48af31b640db87148857052421581bc8ae70904121801c8ad30914123801c89e711ec279402d88f600b22b1c37b0ff1156e0388304819b033412f44a9850e1404254414b829602420eac1d50ad911f623e88068a7311ec23f880a89af00042d443f3890620121d1c6c302d21c4a1acc39307e50bf61ee885083cb05a424382fd09ee08dc151835903c903d61ba80f480670e8c019435586861472087c10f06a907fe05381ff0b2d118626b849484a30be453b82510496030423084fd069d14ce52c851d856a0d3a285c16d02ee0072284c29f09ea297227ec2b3075d13de5418a8105cd0216042838689e7298c24740a38506028a278c4830f8113ae1cc83b489cf122c1e944e5881a0ee226ec39909e113460bd83b8899b08dc2408266864b0c941c344c780be019403f80890a651316067834e89670fac37344a384460a72244c2f10039118e23d8a9288bb122c0c58399079d048e11b8122889715cc252418d831a0f4a224c4130576158a21ac43507ca0fac3ee443590860fa43f6443386e21a1a13cc37904f10e3624583a508f10e061be83790ffd0cde19b881106de19e219bc36d06e219ca198c3710c890cae1be87fa849f29dc17c824f06560eba197c7a706e2197a196c39f02de0eca195c2b301820d3a193c70706e2192a0dfca5b04d616041c581be862f051c14f42dd88420b7455e85188543087415042bf857e161422c431587320b5e24582d6861f05a4110c22114b50a860a082a0800708c400142fd82d20b9e11b824a85c718341e8819108a50b7e0b2860c85bb0e5421083f2859b08dc16642db843a07c216bc18b07a50a9e11682a6859b059412542bf864e10f2155c2b10b350a9e0ba81f0844308dc11042a58186093411b87208397072c247428d8192007213cc37b0fed098e1f283e70fdd084615e84b2840f14940ffc47b089907ee00085f683db00042ed41e982060a320f1c501094d005e00b8a9c83c3121c25241df8182040c09841d594fe0daa0e6ca810949057e0b2815e8397178c2c141bf94be2a0a0c4c28d14fe15b20c2c14704d5060615f817d076d057e10e81f882af0f8c4164151800216e209bc17507710496000859c823f057c10881c6823b051c3dd40f7890e2a6a06fc54b03a902b6020861c81530f6c28540a38522139a04fc0cd0ad1026e10881848133173c046c05900b60a3203dc47507a501e61cd8407076501b60aa818880d7122423f848510a501a61f383e107d620fa033c0670fd6106c3f84067883e10743f2404f87b20f9c1f287e8809b1f8428487da804f007c013403b8682053a019c3a50039009e0498330804b055c0c740218866023c21a400f806601ca004c059016e04ec2794001808e0114004804d0002003c16c80fd1259003e00082d901ee002402380450042240408f8141001e0004060808d010204cc2df893d0af20cdc0228047009224bc05484a1088e0f441e285a0804301140048047000200842bf893c8043011402383010a71003e00082d1009a03f402380450012000407b808b009200ec00782d9125e24b401089370b5a24f418082fb120224ec01383130552184c26682d705ca0b9c1ab83ef0b2224ac0128203038e24c2010c08b008e0114007805b00ae24c40108900805b2a34251402183d206f2006c4f7009d002600080f7009a0024016806905aa03f4059804500760aec006802100d626bc4ac805d0552019c03c80a1131206744b383c500560544056406785520174059804500ce26240ce89670056073426e811d0189019e09b82a9062601740468045007607fc0c0809f06a20b3403389b280d703f415d800d004202cc046804500760c04489890500ba0c4c154806d026e242c05081ff0302027c1a882cd122e019e03d82e48043012402289730602241a006c0b300920114013800d0c06253a006c067011a0204022803b0042256419b806b0132254428e800d027e161a04cc04908920f4430d406b83fe081c4a8844912b9003601d802700ce015c0598045001a027c0d2806b022a03e42c64021804e015c0598137012a0084309407b86ae0e02036c2a9062601140248301120e022c0078099087e11241e28919040e06fc1f783f1038e2422034c02d05f6002402680fd01ee02cc0008049008a00ec17f806d00d216fc4b98959026e047c04a8619004313440d288bd013e038403d82c3004101a60048001008a01a2036c04500ae01a616a8914805b002402680fd01ee02cc0008049008a00ec04d80df024a00b4036813705fa0b444b78985122207fc050811f0c32069404f402d8002) (ReplayFast.packedGroup 6 0xefc10640898c6a0e2431c8089010e025a036c027001a012c044808700fe018c31e806d0b6a08cc11180e90c6a0f6431783890c7210dc20d80b7146103a600580150916062c2b785e680db18f4036862f07ce17e2036c41502ea183403740278bbe01b431e85c30b92021c2ec8295004e03a410e829d0a82178a074c5c3046e01840748541140d03a602f8063044616d40f781650426046c25f4027801a177c2e48087052a01b431e85c300c6169c07480270446157c2da402780be018c51783691392152c01340e98bbe170c043807f00be018c10e823306d20a4c0b280df882e07da036c5c30bbe021c005801501be08b42ec829501d21034202817f00da18e2074c5c9045a16d410e806500c603a430880ed036e18e41c481490c5e0e3c0f2863e81db087429a40e980ca018c030812708e6052431c81b70a69039e02f806300c226e450181d70425037e073849f0b861724043805f00c6176414a80df03de0a4c0b285a70a82084a06fc5c300ca002c03185b501be05941ad82e70c72143c0db84af14a9039e2e485c3010e002c00a80950b6a176414a80df02ca05fc17383890a1e18e425785a0812b017c031853a805328341e289fc801b003404a801300520e2404480870c7218d42da80978bb206dc21e808700c618fc14c80e6812b025c006802900de08b42da8635071218e40318191033e025405bc1b70bb1025e006802900de103415d83b880df18d431e83e10bf100a60148315001900a600683890112021c0378029012e067c0cc860f08720f4204bc399010e0a5430c808700fe08cc307819d131502564bd83c512d100a6075800d00de03b41c48089010e10f4014864480df03ac006838900ca017c0318061016e18e429585d9133225244bc890f1336260c49a81b9036e06ec04b806e805300341c480290c620f1404a40df80be018c06f40b7871218e40438063002a177c00985b5016e063c0ca860f0c7a088c2ec81b7145d02de00985b5071218e42e4806301d218d41e8852b0bb2106411d81b70c7e17fc51a89e906a212a2009c05f00c61552006c00d002602da074c05f00c6180c0d080e881db18d40438015031e068c14a8602816f18bc32b86350bf20f9c31e80b701d7021c14d40b780c615942e4805f0c7e02dc0cc819501d307bc06f85b4816f121c31c839307a210642ec81e10476165427f85670aee1a441ac835d067209ec308407b88da01ea009c62f016e18f41ec86350916062c00940b78c5e018c05b856501c7195c31a40b7801a18fc044808700c618e433285d901c609f411f84650b6a06dc05b818b0c6a10f4073c421147102de02f806104e6027c05b40e380c2018c2ec805f0016005403681a1032a05fc0cf8273082207d414980b78b4e03b4075811880db017c031806d045a07ba036c0630b6a14840db8a20801b003431a800d0ce60f0c1df83bd0c7e1764044808700ca018c030829912f2266c4a4899f0a320a1421e859500da15dc2398361097a184204ac087002a063c14d896c80db0224043806500c610ea014c0870112018c1f7843d005225e41f8899e805301944cd40138112021c200400d801a00a4009867300ca018430885ff06a226c41ae894c801b0034043806500c2049c235847307a6062c14d401380260ff4014c0890709004e006806500c60184009894512fa24c44bf835f0129004e014800d002601b4073806504de264204ac08705360194030827109ce11cc074861080db14fc1ab800d077619cc0098061012a14f4560806d01cd025615483130776004c16780e704de15744ca406d84c209c4036894306be25d2014c3bb0ce6019402f80611256240449f893b06be0c6409e82a905ca150c2a2818301c60b2c22b82d112360d3449b400d93160a044c5863f077619cc2e4848700ca017c02a806300c2177c487899b129225e418982830b8608dc0068165097e0da427b831f012a07f4267400d8506018c4bc805f12c214840f7852b032e019402f8061121e266c4a4893512da258415480b704060554014800c8ce72664332c0870531198e317865787ba17e2322c38900c625ec03289a7135a0fc431c448986820d3c06980cf0176031c24440cd82e60332188c2bb062212ea1a3c019068e03e607c81268c830dc432b46338cea0dc44094403856a0bc4201438980c601941c4462b851e05cc0f8461d8bc60a7a30dc40b0742072216dca55053a06c416d461982ea10541d9410f890a043c253456587421592309c41307710f5e13e83d68c1710a42114603947e0f145154051812601422ccc215038d14d60e08a548a4318bc2da81690b8513b6336866506f2198a056c4070c050036056800c861b035412f41a581b213b20c3c30d094d04ee1d083ce814b121c29a8a8280df0aa4189804300ba04ec26d8599002202940d282e50a4204140374163830e06f40b181068c070e6c0e445e38bc614ba2f3c17f0351178e27f85db84720a222eac1030d21174e27f82868b9f00042f345038a0601422cec1b103e1162e0b081c68acb10142c5456380e2100a066c2910199060620b81808977104c25d44e188121592268c4150ac504a602c812888cb0a3c27042758526299a045c40d01160a440bc83b308ea1192045c4d1081a0cb415d85ad07720ec40b2847308ea11a41a780c9060e0074023808b0532)))) (q (q (ReplayFast.packedGroup 6 0x86a04bc001012d066e000858482a30004258414b8002052a092c0010ae5048e000856881d30004285401b8002006a048c00101210076000801c80eb000452c4061853a06c410e855e8093105c03881f6808f102c2504017800201c40408229045e04c40308333012a0bbc17680170335000602382810001011614981f0800300042fb804702a200042e38049008a01d409181a880eb011c0f6821d033a0d9400085c700ea03a4288812514f903a600085eb0002012402283db0bde0f442fd841901d205940b481a9045a16a20a8c28302a101d600085f300ea0f942f54075808e00042f985c703da0a0c0a8807502ca05d426b822306d10496060831080eb00042f98049008a0f7c0d485ef009e01d2040c29300e2105c0fc40478102173c02380cf06e2049212ec0d9052207ee1a7847704b102060fd82b30002173c04083410af50206040825c83f707b40fd800104c6050428485e084c7011c1a680cf0b9e285c0a38124808f011c022810084bb13140a6424581da11cc25a423f88260f52119c435108a098c42a406180c202420dac47f0369089652c834e8393102c1d381c5039108661958830841b296c53081e0840b016c0fe8440801f0c14007830280ef091c03b42038406013c10282930cfe1a241f3866a840b0a4c2d185a7093a127c116845108b210b421786de84070a4c3428337052619ac14985a30b4e0f7433f82bb09a2122208cc49d093e08b40ba80790232114209bc3710e01046624e849f02ea04dc26c84d10231079e1e0869082330c0408c41e58a52169a0eec1b10c35076e3ec83e91061075e3bb83710cb1002e24e849f0015024e11d80931505047641b811d0d1106ee0b28212822f045c14f41b982ea13920b0c47508da11c423b8161023e16641e741b5890211ec39d40d38ac220aa063c0c701a600720d9c2f1068d033614180cc835f101c1d641a3880a182a010c49108ce11bc1e9802083431014215419b8822164a035c47b00d5066620a82a6832f09141c6415b881a0b8a012c025035900d601a815a831f035c064803283070a7c27a8a8682ab0554378417f88260aec2d6857d08e60e7c1a7821105190566184826682ab1c0c38a8a5d0b02297c05387168293121414e8571094d050e1cc84ba827b08640d6413b85760d2a08cc59903dd020e0418473097902965438a970b120e2c1584093814a16542cd851109fe0b4c04980c2821b040c30e4093853e0d8c14440738a922a1a018c39b0106104c04984e102b200c40f3807280ff01fc0a640eb87ea14dc14340058ae6001423c40698ac220e2026c04d00d203ac1f483e3107903ae03480eb109103b620485b081d70eac03482fc81d30b9c54081e081cf0ed41dc8475093e0972071c2bd069d034611f827f01a2096a06fc293025902e6147817307ad018e1018062816f040c09380ab85c20b72054c0a10285020e17a83c680e701cc04180ab14ea066a04bc5330039025620b855a809f10540ba860c809b0134054804f0fe50226177808880df07f4037409387360eda044c4090845021e1e483ca80730abc01c406f83a60892031c05b0635015625b85da80a31044116862a804b00940d7402994b61d42011c4290275004e24284f08013008c004804b00260fa4014401582d2161a009c0510096005411680950526004a00ac05100c601542b2801480ab16ac31080550b7a012c032806300c201bc14085590ba101be2d58621010e019403185d1052a06dc2a880e680ab0a0c025808700ca018402a829514820d745044055813e004a028c02300aa0142036c18b0359012e1fe804a802b002400a85ed07c6187a02fc06500c60dca02ac00907d20fac3134051801217d41f285ec80970024011860907d21792011c413004500f652d8a7b14a900a61b685e880470aec183401f852203642a9401580120fa41ed85f080270dbc2cf400d85562a0a005c22d08a100262ef80090c6a198c006800b0012004c30b85d904fa08fc23285b50c6a012c03f806307560e240bc8639035e0fec0db821d00de169c0a68097087e051c02882d91429004e0048087002a063c0058061052a004c0148283010e0a5403280b71481004e31a80098776002c006804b00be018c2ec801300120f44013803d0b6a03ac0118639036e007c4e2402380ca018c086401f803e024c0328063146e008c51a403d80be018c0b98465032e07ba013c46d08ea0f32004c00d0096002c009805f00c60024147817301bd002629585c90bb200f4043807f00ca017c03180610b6a03ac2ef80270c7a08cc1118a07145e28ec4e48a3d13d606d40d983130552024c00f8008804f106403185650c7218fc0db8a550a020782009c5d904fa08fc0c5846507a2139c0d681ab0b6a10641c783a1043a059431c81db036e0834282400b8bbe009c006804b00da002c11680130c5e038c0c582810359002e03680270b86018c2da800b0916062c2b2856f0c7214842c385d8801716d431a8089001a16d403685c300ca002c03180150c5e14840bf83dd072203a431c84050c7e044420c85d9090600f4043806500be0154031806104720a6428c8a211382289c4fc8a290b2a06d4049801f055215dc05c850281d316d4032806300c217640db89f7144602de1ae853e80a3007c1f68051040a132a04bc39500be018c0ee89c70a0a) (q (ReplayFast.packedGroup 6 0x3a412d40a38c660db41b7867a806f05dc01b825e812f11dc28e806680db036c074825e80cf090406d80e30249014609687fa809f09e40d5403583ce143a005c0350016013403381790576184a01ac021009e01b403380350146013e033800b00a2025c1f183e90042022c0274051804201440b9822d015e0a0c0d3409787c60fa4033800b012e00d620782bb047e1394065803480cf019c01080a501ed028e005827107b6046c334406780160fa41f180a300ce1c2404583e3026e191a054c2bb0319028e051800b07d60f8c1f4883d014b104c0fe40a38016028c05283e307d20084045874b0902123c2c1851107c60fa4010874b045a0b3404040a5814600240bf83e307d2002c010804f809e1d2a051c0a30016029424082bb02dd02961f180210ca20dc43a340a380160fa41f180978cfa0dc4052406d8116037a027c3e307d2002c35c883b01ce1de2005c4490016009e01080de8017009c027802700160fac1f4802110861eb43a786230c4a0744054884a8017009c027802700160a3c059400b804e00841f48297036a123c2c1851100160594036841909e61d44173809680db0f440c98195147e0b644c5400b804206d4247858905a6160c27f84110016106427987b10ea21dfc036829305b5002e1168411001607c408f83d080db00843d881db0d0206143a840278892055c03683e901ba04a41068419004e028a06ec0210d261d343a287510e721c8405180a7036e08d42e9859480db00841f483bb01ba1204094848f0b02297c0ae80a700d905763d280630ee5055e01083e902ae057432e8677037e1a020aec02107d2055c1dd812900f609ac03181470ee5055e32783710e89052e23d84a4827f11440c883d0815308340548a968253211c35e877f01cf06dc01e40dd81ce1d42054c42514b61624169820d063a09ac14e8139015102ce0b9828300a2058412b406d87d20eec0108a870b061604288851309e62a5c07380b300da0372059c221099a08dc152854704d213ec09f815d0165039e39087290da2055c349406d80c61b72035c119033100b60a58132804300840ff806d005a019c22e841900d60fac37681290db501ae279871a805b09f40bc84c9069a00b2033c06707be12ca033c6e907c61c42016c17901cd008603682bb02f60fac1ef806d035e00843e0806b0fd6019c016837d0f9a13540608a950ec50086036817b07d607fc0c5845d0436060c01084dd069e059411a80c108c6072c23f87c8848f0aec0d7418d882608fc30980c9006905ee03682bb03fe14e4036816f8012184c0b2817b02de072c060800081cf00241da80e7073a0e7c06d41838732122c00483b309d6125c16082b9031a060a01ac5ad00120ec4239846f08d200d210cc30108a507fe036840d03fb00242d682bb047e0ec41cf80c681230cd4199809082af2a1c2c482d30b0613fc0398579053902961f4815680db07f403683e30fa601b41f181fd014a1f8a096c3710cdd0296052806d07c607f43ca4085810a003a036c1fd00da2104036812d105907f603683db07d21fac03683e907b61f541f483db00da07fc3e041ed87c621020d5c219101d058e0b1811081770d0405d418380ea066a087c49f0641036e06d810e81bb1b4c1f486d680db01b4068809701ba07fc078c6e507d21bfa06ec6e307d21bba04bc6ed07d21c3a036c48b0316002414081e300da03c40c183e90f261e3c06e821b0f22124c0cb809704fd060e140818b0916078c004879b01ba086c3cf8493032e01ec04bc0cf012d03c63cc83e90f6101ee3d283710cb901b6140848b031601b4078807b04ed0346140818b0916078c00480d080db062c03681ab043a05940c140d181a200cc27340dd8916037423a84e6821f032c00e40dd86fa0cec13b80dd021d078e12385b883530d9c2b64035806a0d3a0c1c517053904b60ff880082532a1c2c482d309e6110c14e40d182ee034208dc3710fa904160b2804881ef037c3eb81a901be1f5c3fa87970eca1cd43f080f70dd60db43e7800d071615d427b821d02ca02040f640f783c6037e06f812902362a1c54b80f70b0616042c484ff03ce0b4c34884ed020a1e4418b87ca82371d9c3cc866d14b609ac2c184ff02361a42094c7370c9a1c9c0c181470e5d03de3ab8655030a1d8206fc26701be04b40948793150e03dc2c0837903ce1e42094c115025104b613380df0ec207fc3af40df8ece1f8c3cc8a5b04d6160c0a084ff0d22033c081812d01be0a44353830f0dd904a611d8a5b01ee08340c182690b06162418e84ff05a62954144829d03fa04a2133c7370e5e07fc39641e794be12bc541837504cd078e3cb80d905221d9439a87f5090e0a141a0834f001a0504099812d05fe040c256869106ea078a006c00d03ce0a361ba810300750a162df87ce84cf175401d41dd83ba0daa094c0a10251018e11d847b041a296c13585830b02162407b813909fe144c169831d14aa099c14e80a100c509fe1b8865a84f70dc43eb42718cce0dc43e9426f836e111205fc0bf04c7038c00e422f83521f5a04bc211012d089627482a1010107b60f686ea80930a4c024421b88e60b5a0f6c1690d4906a61b8866a800300041124035800200d2063c001018d063e000818e82ff00040bf40038002000a019c0010065001600080048073000401c419d8002) (ReplayFast.packedGroup 6 0x1f8206ec4ff03b9036638380d90e02003c1ed86fe81b3112407840bf8eee03643b080dd0e3e02fc1f18774817f000405f86d481bb00843bb40d98ee61ddc1f4876081af000437540d58f7a20e40a3868a80a7014c06a400f8576003a06ac0d70e09014e01080a900fe1c2a024c29300e20374024403785ea102401b8419048a04441ba81b11506140452a400380a6000a05fc0d5044100e60db841d050e03ac164845b0b36137a00dc07109c202fc17a8493082e03b40e4811108e611d423481c3097a006c01c80d881bb04c40d881e8816f08e42418421072a14642ca84ff0aee176c19c80b6817f042c1a484bc806f121c252859509fe00da04fc1650099025617f81268037025400d8112810b037c06e80c9013e0e6c0c08389017e021400e409f856e027a06ec0df0712037206fc071052610542688175015d036e06d878480c3037c06080c30a1e1444257852f00c20daa06fc071052613a409881410219036e42980db01c215b415180de81c303841b582c901bd03860b280e30362074c361804904920382071c2490f6a0a740d4852f0a2213fc061836b018206c40b280e100920e8c188883e81c31ed43898685018e037e2cd81290145020603880810a5e144427f80c303be176a040c29f053a050410e83ff0102040c0dd40db80021c4a068c357070501163f9802101be002c03c81650e66120424785830a220b9c02240cb8556029a022c0010dd1004e068878f0f921d7c065801301b61efc11c80e1039a12940b285950b3613fc16980c7050e0a7433081b1043a074c35184150089038606d87bf01961f0420c841f08421f143e1839b015a06c40ea81650c0d036e06587c107b61f1a068c0010dc5032e06880cb0f8a1efc1f287c68197036c21480ca81a30c5406840db8196036c3e281a301c2056c17d834a81c31f1c3df807f01b61f1401180ca81b71f1c06d83e50f7d036e22e80d180021b8c396823701a2160c288824b01ab05940a140d18f8e2a1c3e440cb80161f1a063c2d305460b2407140bf82fa05c400e40bd86f6052205cc02100fd02c60b4823908c102962cd80a681470fcc253409f85e6158a032c06510a5025e1a0811e81230bbc0b140478922011a043c493068206cc0cb80c704c500b6067802c810b071402440838386157a03fc3e90756037a01ec03d0ac901d6202855680db04941f481ec805b154c016406989260ff41a0819a80cf11cc065834e809f12ac250404d80f2002a01ec1b10079003e0d7800a8003003c06880008033190c1b886b6801f003c04f8000801f0064026800104fa02e400783fd009d006606a800104fa02e4264816d02ee006402740658b1e1fd2026c0d5000209f402684c880bf0214422404f809e0cda002c0050d11008e245818b0045003e06a84c9151212741aa81a5081e03a4072800f066a05340808195033e0194139400f881e113c24d82bf001d01462238304809f0084000401987fa0d0400c80db093e01b201bc691003e2952012c44d0a49007e0d88103010500263ac81e70f6100161b8883680030a0c000400381c2043a000c00901aa007c02f848d093e127400080030522009412d819f08b21144191841902da00dc14784c3009e03dc15e8355052e0294074800501620ea407d806d0706046c028405f803e127c06a849d0002000c148802504b6067c22c8451051e0a5c04d842f001603e4048405180d2277450c8605139d009614b8475012e017c00580f88007007c00080d5009e127c01b8355051e0a4424c849d0006123402880a5012e096c23c816d0752019c012822b04620244007406785f60fe422740518a5601fc0804003803e127c06a8001052e0a3c1488499093a026c00580f9014a025c12d813f085a021c00181ac806f0c1c01b404f82f2181c23a825a804b114409e8024806f02941a74001803e0a3c01b8179009e05b4005849f098e094c0bb825502ca0a441aa800100ea0acc03380a3017e040c05e852505920be42cd810700a22134053882e817b002c05e83710d6e1ddc3a48601106902f634386590b22190a051c0bd023d02163be81b70d75013e00f8037009e01360bc804c80db0bd425a82090109013e0b6828f074201b417a838302f203dc24f84c702ee05b412a82970522000417d813700d2028c1f4804e826f292c16a8a48806f007c06a825b093e131c04b401f806e007c12e8036825b121c25281590b2d04963f587f507b61f8a08dc3e307d22104106874a806f00dc0b9830c820f1254119406d88120f1c08d8106806f0a5c06a830d04b205b4121803701f20d5403640f980fe079201bc0d504b211d4186816d0016049407c803703f50496092800a8253214c419837b1009026e2b28429013503e620281a1020d006600c80f8824b12ac248826c81f30bdc07c411f864a053a069c3710cfd01a62b0806901a60ddc40640d983de07e4205858a80cf002c19b406588b2114419a83330339007e00f80d900cd00de01b8065055a036e09280da823708540de4117900620641be884c80cf0ad403340db81b60962073c433106900ce27c80330335038e2ed81170185037618882bb09a205f400040d786e21922033c06704b1032e06b80c902a102ce1b8883080cf11dc03340178526005a04ec499092e07e404e81f6815f07e40fb8227038d029623b83450686))) (q (q (ReplayFast.packedGroup 6 0x1206ac00901a9036e00480da80cb0024032410d801212e2084c009064d041e00481d68033002400c410180120cba07dc009023903e6004820281ef00241c040f580120cda078c0090b8503be00485a681db00242d740eb80122022074c0090ed1039e00486f281cb00243ae40e380121e9a070c0090f75037e004867881bb002434340d780121b82069c0090db1031e00487b88183002442a40b980121d52059c009106902be0048638815b002435b40a580121a82051c0090d91027e00486ce813b00243a4409980121ef204ac00910b10246004878c811b00244064085801220e2041c0090f1101fe004869a80f700243c5407580121c92039c0090bb101b6004871c80cf002432f40638012196202fc0090d15017600486a880ab002434740518012215a027c0090c9501260048670808b0024329403d8012039a01ac0350ad900ee1ee801280530d04011401b80e2124413a82930816006a010c5db053e040c0a08020802f0a4c0388131082e005c02784e30139003e0898022800f00ec01140038f5e003c0018023109a1df411c8803022e12140a484a7043a16542cd851109fe031c2b682870cfe05940d8803d03a61aec14981f2800720bc069884d10061df424287af00021c3411c8003094e16542cd84ff05a60a2414f81410051000e000870d0472121408a83570c520dd41bf80030a2213fc126824b050e0a2405a802b02a6040c084814f026a13bc19c80070aee0e5c17a884480070dd43d780010e1a14bc14f8141051a015406084d5007612b417f8002807f015406181030a1e03d40a7403d80be1ebc1b7867f00c2003a001c77d020604cc3d7829105261c3435d80031092088c017c1c10bb5000e09982930522148c42686bb0e1a1ebc3be81030426176c16484ff0b3614bc14e821d03a60764001807501b6146420c810e8007043c001851f138900a63be8511018603040818021812a04aa007c0010e19002e3ce80098042003c03f800b0e5212043d2848f0b02009c0048728801700a42c08a5f00161d4439c80a70e89002e00983e30002002c01e802900c616042c486d714be00ba01ec01307d61dfc036803d109500a65438028804f0db40114025825e16340fa402380a20094011803f0092022c0228027102901160118049008a002c01f802501161cf43b5823b0aca06c41038286809302e401140458042008a020c4ff0a2215b4061816500910096011800b004600840128041102e01fc01140258046010401083e50f3e1cf424080250d56128c2268530804b008c010804107ca1cf400086f500a208dc0e880250ed50106011804500821e82022c023008a0174010873e80bb0104011404580a2008c00080450df2027c292859703c2106405681b114aa1dba022c023090200fc042800107be0114070868d0dee128c22581430a5e10640b280e2808b008c01f80850002088c346809f0b2e110c0f04023807e0174413802301162062011c771007e1e8c02280510046000437d816900cd008e3b887a3007e008c022c6af00c20112011c811008a1dc402887a300ba209c11c8169097e15b42c3838b0a1e209452f80230145019e37d87a310221d0411b84f7071612fa02ec04d10320aec01f804d10321844033804d0a0e2062026c3e70025011600086fa807f0114408800b008a2044123803e808b19040008331008a059419b807300a1011619b804d007f008401f807f0e7900fe130807f00f600fc130807f01661a02020c3eb002500fe01f8041053900fe013800b07de296c1068a9704d61604221820102720c740508513007e109a020c531047a296a01fc20b03d6016401f804104c9009e1f18012804b0f7c23d83ef004e1ea402280ef004a0daa022c4cd025a146c20c80dc804f0f7c01380ef099a04b41848443151d009e1b585350592110c2cd814a803f0f841f580da8027007c013801300fe008400940398452020a00fc00f0027035c3b287f5047209ec33580130f2e011403086a501be00e414e81a90fde14b40b281690812297c01385fd00b9004e14280d700261a94046802702d21d942c381d50426007c3f7408d811608ba009c0010dd61d9400980af052602043cb40798efa05a436c405d8c1a036a017c1e115060c7411b82d30546130414e829f05ce29cc0508139005e15aa01fc02f007d016e01781ce80b300bc26d4007805e001a02bc0a506d501463e8882b00021bf41f5802100160f8c1f488290e861014410881b05be0882024c0c1009100be017802100ae01442c1802f150e172a02bc0510b06296c017405180a213fc02c805b00020a2c2db4051849213fc02b805d02ca023403c8050811b13fc046802f07d2173202ec4ff011a00bc28882e70042171202bc00b005d014604c85ba8037006c17a8050805f00bc04885a4805f175c2ee80010b8200bc2d9805900b60234072818909fe03040b2852f044900be2ee805900ba015c02d80010b82175c04681890a4e05940b4802f042e18b422a863b00f2181c1fb8636814b0b2405240e5896e0232048c3710c29023e0478090812b0d0404a84d4808f0a4c023409f94ee027c173405380a61c62044c4310111038e17580ad03622942070c09f06d1037e3cb82230d4902be3eb87f50cd61e5c0a380ca80d710341968175037201ac08c822d015e166410c4027804e) (ReplayFast.packedGroup 5 0x4e002807301ca001c00882490006105c019400780060014008801302d2001c04880e9004a036c03980bf021e13dc03a836d003e00a42628211032e0ad4025801d031e020c03b4007800e004411c8003002605a4018802f0012009c23040318006013404a402f800e026c03240078022000c00981690ada1444297850f14be00bc10984a30b0e040c004800701d6026c01b402f8026004400181690016009406d802704721184026800901360382003c485094e0dd41be8006802700140088115014a01fc02e809f002602b2015c149005e0dd41be8103000d004e02180cb017a029c02b81450142165428884ff0ada030c2ed802b016a031401882e904090046008800100320152008c00100da034c06b80e70006010c06c836d019602f405380a1028a087c2ca80250062004c02c856701b6004402782e5008900f601e80b0809f0224011404b8052012c0cd4023870e003e011800e809302b41bd805c808b09bc004403f80160184024403b80f60004070806100a500de06d803b000500d607b808506ee0232007c029001d004e161801280630b14009402785a2004a012c2c70025008e17a8022803f124c011401b8812023a00cc0d9004e007c02980f10032002400d80048033007c02983ef03a20064002401f801a001200cc02100a900360288012800b004c0068019000a112400f4019801a03d415d803100120d042698025027602ec05580da801b000c083800d008a03d400983fd00d20202006c0010212009407a8341090e00dc01a803f001205a400c8101016e003406d8121009d011604e83710089013e07a801300ce112400180df0002013c1c5836d082e051c07c80ef07ba0f9c06d80fb045a03540318069008a13dc04981650b3a015a034c2810316122c0f1808680bf0db40564025810a0dc402f402180e201ac149800900061044010802500d1020e085802280d3024405f80e900d2034a019c025017e004c038836d0046124c1a08403012e0844091810b006602061ee80da80d3029c1b685970b36008c1698341053a057c128402580e20a4c030806d01b2039c05e80cb014e08740a0859509fe009201ec36d0566008c1a084c480430e4c04c80d701c60394005823906f612140538057030e165c0d88339020a093a004c009007a0a4c063800102aa02040414009804203740098009018201461f380a9000500861b880b2801300f4004802306da02ca004c0a3068202bc0458003018e01441088013010600040aa816904a215b410985250a62143c081802103ce049c06483dd01720bc400e80db074a01a2001c009000501e60048078821f00242bf40058012)) (q (ReplayFast.packedGroup 3 0x2c124800900060084006400380060e4c1248007002a03a403f8079017e043c1b68029098a0acc23083af0a9e0d4a00ac017002a017a00bc239072600a426282b3016203b402e80ad00921184242802b0196015c0c3816702d6028419f833d009a016c286806e8023002c0018091010a00440048061007a027a009c03908fa00b2008c08506da013c01b400d801a00ea005c0e50472026400580070006038c1bd8011014a05a412585150a1e0db4107854d0052117c27e84c48023005c0724007800a00440038013002f01042ca8115007e018404c80a701c5004e00980050122001c0088075019e043c27b8165002d) (ReplayFast.packedGroup 2 0x140548005000600240058001000e01b407380d301b20434053837b0b2a165c27f830b06a60a1a005c0030016002606680188007000c004800b8016003c01183290035002e00380d1006a291c08a80cf13c603fc07e80f31356287c03e89f08013000c1498071008e004c25540038022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16026 : (runProg 6 (evenMask 217) (s16026,get4 s16026 0) p16026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h76 h79 h84 h93 h96 h99 h102 h106 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s16026 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5802 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1139 7),(R Z7333 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2770,(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R u71 Z319 71),(R Z6136 u31 31),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 (R u76 Z1428 76) 84),(R u57 Z3022 57),(R Z5046 u127 127)⟩,⟨⟨(R u76 Z593 76),Z6714,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u102 Z1963 102),Z3519,(R Z5398 u112 112)⟩,⟨⟨Z928,(R Z6829 u28 28),Z928,Z928⟩,(R (R (R Z2449 u79 79) u107 107) u112 112),Z3858,(R Z5577 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5831 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1196,(R Z7503 u31 31),Z1196,Z1196⟩,Z2836,Z4680⟩,⟨⟨(R u7 Z342 7),Z6304,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z5245 u96 96) u124 124)⟩,⟨⟨(R u46 Z665 46),Z6740,(R u46 Z665 46),(R u46 Z665 46)⟩,(R u71 Z2012 71),Z3589,(R Z5425 u93 93)⟩,⟨⟨(R u84 Z1010 84),(R Z6856 u99 99),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u121 Z2544 121),Z4102,(R Z5629 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5856 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1270 121),(R (R Z7735 u28 28) u31 31),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u52 Z2884 52),Z4932⟩,⟨⟨Z440,(R Z6460 u31 31),Z440,Z440⟩,(R u106 Z1758 106),Z3339,Z5304⟩,⟨⟨Z758,Z6764,Z758,Z758⟩,(R u121 (R u106 Z2115 106) 121),Z3663,(R Z5486 u124 124)⟩,⟨⟨Z1049,(R Z6950 u31 31),Z1049,Z1049⟩,(R u52 Z2620 52),(R Z4307 u124 124),(R (R Z5675 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5992 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1341,(R u57 Z2946 57),(R (R Z4993 u100 100) u107 107)⟩,⟨⟨(R Z515 u12 12),(R (R Z6544 u28 28) u99 99),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1871,Z3415,(R (R Z5350 u96 96) u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z6797 u31 31),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2313,Z3783,(R (R (R Z5525 u93 93) u100 100) u112 112)⟩,⟨⟨Z1104,(R Z7153 u99 99),Z1104,Z1104⟩,(R u52 Z2672 52),(R (R Z4478 u100 100) u107 107),(R (R Z5696 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5814 u107 107) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1158 71),(R (R Z7353 u28 28) u31 31),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 (R u102 Z2806 102) 126),Z4628⟩,⟨⟨(R u71 Z326 71),(R Z6200 u31 31),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u57 Z3032 57),(R Z5054 u124 124)⟩,⟨⟨Z621,Z6719,Z621,Z621⟩,(R (R u102 Z1976 102) u110 110),Z3531,Z5403⟩,⟨⟨Z943,Z6834,Z943,Z943⟩,(R (R (R Z2453 u79 79) u107 107) u127 127),Z3864,(R (R Z5582 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5836 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1212,(R Z7533 u31 31),Z1212,Z1212⟩,Z2852,(R Z4685 u124 124)⟩,⟨⟨(R u71 Z363 71),Z6348,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u1 Z1672 1),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z5283 u107 107) u124 124)⟩,⟨⟨Z689,Z6745,Z689,Z689⟩,(R u71 Z2023 71),Z3596,(R Z5437 u96 96)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6864 u99 99),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2556,(R Z4206 u100 100),(R Z5638 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5860 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1288,(R (R Z7779 u31 31) u99 99),Z1288,Z1288⟩,Z2914,Z4949⟩,⟨⟨(R u106 Z473 106),Z6476,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1787,Z3353,(R Z5308 u124 124)⟩,⟨⟨(R Z780 u12 12),(R Z6770 u31 31),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u121 Z2128 121),Z3670,(R (R Z5492 u112 112) u124 124)⟩,⟨⟨Z1072,(R Z6983 u31 31),Z1072,Z1072⟩,Z2652,(R Z4364 u124 124),(R (R (R Z5679 u100 100) u107 107) u127 127)⟩⟩,⟨⟨⟨Z268,Z6012,Z268,Z268⟩,(R (R Z1364 u28 28) u31 31),(R u121 Z2955 121),(R Z4997 u100 100)⟩,⟨⟨(R u76 Z573 76),(R Z6580 u31 31),(R u76 Z573 76),(R u76 Z573 76)⟩,(R Z1895 u38 38),Z3427,(R Z5360 u100 100)⟩,⟨⟨Z882,Z6806,Z882,Z882⟩,(R Z2346 u110 110),Z3806,(R (R (R Z5557 u93 93) u107 107) u124 124)⟩,⟨⟨Z1110,(R Z7229 u31 31),Z1110,Z1110⟩,(R u52 Z2680 52),(R (R Z4488 u100 100) u112 112),(R (R Z5700 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5821 u112 112) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R Z7377 u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2813 126),(R Z4644 u124 124)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z6236,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,(R u126 Z1545 126),(R u126 (R u121 Z3155 121) 126),(R Z5207 u127 127)⟩,⟨⟨(R Z650 u93 93),Z6723,(R Z650 u93 93),(R Z650 u93 93)⟩,(R u7 Z1987 7),Z3564,Z5409⟩,⟨⟨(R u84 Z997 84),(R Z6842 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u57 Z2509 57),Z3880,(R (R Z5590 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5842 u112 112) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1227 84),Z7642,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2863,Z4696⟩,⟨⟨Z387,Z6404,Z387,Z387⟩,(R u65 Z1695 65),Z3319,(R Z5291 u127 127)⟩,⟨⟨(R Z703 u110 110),Z6752,(R Z703 u110 110),(R Z703 u110 110)⟩,Z2055,Z3616,(R Z5450 u100 100)⟩,⟨⟨Z1023,Z6871,Z1023,Z1023⟩,(R (R Z2607 u116 116) u122 122),(R Z4246 u124 124),(R (R Z5642 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5866 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2926 u116 116),Z4961⟩,⟨⟨(R u76 Z480 76),(R Z6500 u31 31),(R u76 Z480 76),(R u76 Z480 76)⟩,(R u52 Z1821 52),Z3375,Z5321⟩,⟨⟨(R u1 Z814 1),Z6782,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2207,Z3719,(R Z5498 u127 127)⟩,⟨⟨Z1076,(R Z7009 u99 99),Z1076,Z1076⟩,(R (R Z2662 u99 99) u116 116),(R Z4400 u93 93),(R (R Z5686 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z6044,(R u102 Z293 102),(R u102 Z293 102)⟩,Z1384,(R u121 Z2960 121),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z6620,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,(R u102 Z1902 102),Z3446,(R Z5386 u107 107)⟩,⟨⟨Z897,Z6812,Z897,Z897⟩,(R u62 (R u46 Z2364 46) 62),Z3825,(R (R Z5564 u93 93) u124 124)⟩,⟨⟨Z1124,(R Z7275 u99 99),Z1124,Z1124⟩,Z2735,(R Z4496 u100 100),(R (R Z5704 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5826 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),(R Z7458 u31 31),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2825,(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u7 Z338 7),(R Z6260 u31 31),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R u126 Z3199 126),(R Z5231 u93 93)⟩,⟨⟨Z654,Z6730,Z654,Z654⟩,(R u7 Z1995 7),Z3572,(R Z5415 u124 124)⟩,⟨⟨(R u84 Z1002 84),(R (R Z6849 u31 31) u99 99),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2535 121),Z3885,(R (R (R Z5597 u96 96) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5852 u112 112) u124 124) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1242 57),(R Z7659 u31 31),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2875 u127 127),(R Z4716 u124 124)⟩,⟨⟨(R u1 Z405 1),Z6428,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u106 Z1746 106),Z3324,Z5298⟩,⟨⟨(R u7 Z714 7),(R Z6757 u99 99),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2083,Z3644,(R Z5475 u107 107)⟩,⟨⟨Z1038,(R Z6923 u31 31),Z1038,Z1038⟩,(R (R Z2612 u116 116) u122 122),(R Z4266 u100 100),(R (R Z5648 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5872 u124 124) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1337 u122 122),(R Z2930 u116 116),(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R u106 Z485 106),Z6516,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u52 Z1828 52),Z3388,(R (R Z5338 u93 93) u124 124)⟩,⟨⟨(R u65 Z843 65),Z6788,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u46 Z2296 46),Z3763,(R (R Z5515 u93 93) u96 96)⟩,⟨⟨Z1088,(R Z7073 u31 31),Z1088,Z1088⟩,(R u52 Z2667 52),(R (R Z4416 u93 93) u124 124),(R (R (R Z5692 u100 100) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6068 u31 31),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1392,(R (R u121 Z2964 121) u122 122),(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u76 Z589 76),Z6664,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1923,Z3501,Z5394⟩,⟨⟨(R u84 Z905 84),(R Z6820 u31 31),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2404,Z3837,(R Z5572 u93 93)⟩,⟨⟨Z1128,(R Z7311 u31 31),Z1128,Z1128⟩,Z2757,(R (R Z4508 u100 100) u124 124),(R (R Z5794 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5805 u107 107) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1141 7),(R Z7334 u31 31),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2771,(R Z4622 u112 112)⟩,⟨⟨(R u71 Z321 71),Z6168,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 (R u76 Z1434 76) 84),(R u57 Z3029 57),Z5048⟩,⟨⟨Z599,Z6715,Z599,Z599⟩,(R (R u102 Z1971 102) u110 110),Z3521,(R Z5399 u112 112)⟩,⟨⟨(R Z938 u20 20),(R Z6830 u31 31),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),Z3859,(R Z5578 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5832,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1197,Z7506,Z1197,Z1197⟩,Z2839,Z4681⟩,⟨⟨(R u7 Z343 7),Z6308,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1659,(R (R Z3232 u61 61) u64 64),(R (R Z5249 u100 100) u107 107)⟩,⟨⟨Z680,(R Z6741 u99 99),Z680,Z680⟩,(R u71 Z2013 71),Z3591,(R Z5427 u93 93)⟩,⟨⟨(R u84 Z1013 84),Z6857,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u121 Z2547 121),(R Z4114 u124 124),(R (R Z5630 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5857,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1271 121),(R (R Z7741 u28 28) u99 99),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u52 Z2885 52),(R Z4935 u124 124)⟩,⟨⟨(R Z461 u12 12),Z6464,(R Z461 u12 12),(R Z461 u12 12)⟩,Z1767,Z3341,(R Z5305 u124 124)⟩,⟨⟨Z762,Z6766,Z762,Z762⟩,(R u121 (R u106 Z2117 106) 121),Z3665,(R Z5487 u127 127)⟩,⟨⟨Z1053,(R Z6964 u99 99),Z1053,Z1053⟩,(R u52 Z2621 52),(R Z4308 u124 124),(R (R Z5676 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5996 u31 31),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1355,(R u57 Z2947 57),(R Z4994 u100 100)⟩,⟨⟨Z519,(R Z6560 u28 28),Z519,Z519⟩,Z1883,Z3422,(R (R Z5354 u100 100) u107 107)⟩,⟨⟨(R u65 Z856 65),Z6798,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2342 u110 110),Z3800,(R (R Z5527 u93 93) u100 100)⟩,⟨⟨Z1105,(R Z7155 u99 99),Z1105,Z1105⟩,(R u52 Z2674 52),(R Z4482 u100 100),(R (R Z5697 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5815 u107 107) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1161 71),(R (R Z7355 u28 28) u99 99),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2807 126),Z4630⟩,⟨⟨(R u71 Z328 71),Z6216,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u121 Z3059 121),(R (R Z5056 u124 124) u127 127)⟩,⟨⟨Z632,Z6720,Z632,Z632⟩,Z1977,Z3545,Z5405⟩,⟨⟨(R u84 Z952 84),(R (R Z6839 u28 28) u31 31),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u46 Z2458 46),Z3866,(R (R Z5584 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5837 u124 124) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1215 84),(R (R Z7588 u28 28) u31 31),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2855,(R Z4686 u124 124)⟩,⟨⟨(R u71 Z364 71),Z6360,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u1 Z1678 1),(R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127),Z5286⟩,⟨⟨(R Z700 u110 110),Z6748,(R Z700 u110 110),(R Z700 u110 110)⟩,Z2030,Z3613,(R Z5439 u96 96)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6866 u99 99),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2560,Z4232,(R Z5639 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5861 u127 127),Z141,Z141⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7788 u31 31),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2920,(R Z4950 u124 124)⟩,⟨⟨(R u106 Z476 106),Z6484,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1788,Z3359,(R Z5309 u127 127)⟩,⟨⟨(R u76 Z795 76),Z6774,(R u76 Z795 76),(R u76 Z795 76)⟩,(R u108 (R u106 Z2164 106) 108),Z3689,Z5494⟩,⟨⟨(R Z1073 u93 93),(R Z6985 u99 99),(R Z1073 u93 93),(R Z1073 u93 93)⟩,Z2657,(R Z4367 u127 127),(R (R Z5680 u100 100) u112 112)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z6020,(R Z269 u38 38),(R Z269 u38 38)⟩,(R (R Z1366 u28 28) u31 31),(R u121 Z2956 121),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u76 Z574 76),(R Z6584 u31 31),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1897,Z3428,(R (R Z5361 u100 100) u124 124)⟩,⟨⟨Z884,(R Z6808 u28 28),Z884,Z884⟩,Z2347,Z3821,(R Z5560 u93 93)⟩,⟨⟨Z1114,(R Z7239 u31 31),Z1114,Z1114⟩,(R u52 Z2683 52),(R Z4490 u100 100),(R (R Z5701 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5822 u112 112) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R Z7378 u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4648 u127 127)⟩,⟨⟨(R u7 Z335 7),Z6244,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u126 Z1546 126),(R u126 (R u121 Z3156 121) 126),Z5216⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6725,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,(R u7 Z1990 7),Z3566,(R Z5410 u124 124)⟩,⟨⟨(R u84 Z998 84),(R Z6843 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u57 Z2512 57),Z3881,(R (R (R Z5591 u96 96) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5845 u112 112) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1232 u96 96),(R Z7646 u28 28),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2872 u127 127),(R Z4702 u124 124)⟩,⟨⟨(R u1 Z389 1),Z6408,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1712,Z3320,(R Z5292 u112 112)⟩,⟨⟨(R Z704 u110 110),(R Z6754 u28 28),(R Z704 u110 110),(R Z704 u110 110)⟩,(R u102 Z2059 102),Z3619,(R Z5451 u100 100)⟩,⟨⟨Z1025,Z6875,Z1025,Z1025⟩,(R (R Z2608 u116 116) u122 122),(R Z4247 u124 124),(R Z5643 u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5868 u124 124) u127 127),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,Z1319,(R Z2927 u116 116),(R Z4964 u124 124)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z6504,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,Z1822,Z3382,(R (R Z5328 u93 93) u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z6783 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2210 u44 44),Z3722,Z5503⟩,⟨⟨Z1077,(R Z7016 u99 99),Z1077,Z1077⟩,(R (R Z2663 u99 99) u116 116),(R Z4405 u93 93),(R (R Z5687 u100 100) u112 112)⟩⟩,⟨⟨⟨Z294,Z6052,Z294,Z294⟩,Z1388,(R u121 Z2961 121),(R Z5034 u124 124)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z6632 u99 99),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,(R u102 Z1903 102),Z3469,(R (R Z5388 u107 107) u124 124)⟩,⟨⟨(R u84 Z901 84),Z6813,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3830,(R (R Z5566 u93 93) u112 112)⟩,⟨⟨Z1125,(R Z7298 u31 31),Z1125,Z1125⟩,(R (R Z2740 u54 54) u61 61),(R Z4502 u100 100),(R (R Z5705 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5827 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),(R Z7461 u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2826,(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u7 Z339 7),Z6272,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1605 u79 79) u93 93) u127 127),(R u126 Z3201 126),(R (R Z5233 u93 93) u124 124)⟩,⟨⟨(R u46 Z656 46),Z6731,(R u46 Z656 46),(R u46 Z656 46)⟩,(R u7 Z1996 7),Z3574,(R Z5416 u127 127)⟩,⟨⟨(R u84 Z1004 84),(R Z6850 u31 31),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u121 Z2538 121),Z3886,(R (R Z5619 u96 96) u107 107)⟩⟩,⟨⟨⟨Z88,Z5853,Z88,Z88⟩,⟨(R u57 Z1248 57),(R (R Z7698 u31 31) u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2876 u127 127),(R Z4723 u124 124)⟩,⟨⟨(R u65 Z418 65),Z6440,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u106 (R u102 Z1755 102) 106),Z3325,(R Z5301 u124 124)⟩,⟨⟨(R u7 Z716 7),Z6758,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u57 Z2095 57),Z3645,(R (R Z5480 u107 107) u127 127)⟩,⟨⟨Z1041,(R Z6925 u99 99),Z1041,Z1041⟩,Z2613,Z4291,(R (R Z5650 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5964,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1338 u122 122),(R u57 Z2939 57),(R (R Z4979 u96 96) u100 100)⟩,⟨⟨(R u106 Z486 106),Z6524,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u52 Z1830 52),Z3390,(R (R Z5340 u96 96) u100 100)⟩,⟨⟨(R u65 Z845 65),Z6790,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u46 Z2299 46),Z3776,(R (R Z5517 u93 93) u96 96)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z7130 u28 28) u99 99),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u52 Z2668 52),(R (R Z4422 u96 96) u100 100),(R Z5693 u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6084,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1393,(R u57 Z3019 57),(R (R Z5041 u112 112) u127 127)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z6672,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,(R u102 Z1951 102),Z3503,(R Z5395 u124 124)⟩,⟨⟨(R u84 Z906 84),(R Z6822 u99 99),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2407,Z3840,(R Z5573 u93 93)⟩,⟨⟨Z1129,(R Z7313 u99 99),Z1129,Z1129⟩,Z2766,(R (R Z4510 u100 100) u127 127),(R (R Z5796 u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5809 u107 107) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),(R Z7336 u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2800 126),(R Z4624 u112 112)⟩,⟨⟨(R u71 Z322 71),Z6184,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1464,(R u57 Z3030 57),(R Z5049 u124 124)⟩,⟨⟨Z609,Z6716,Z609,Z609⟩,(R (R u102 Z1974 102) u110 110),Z3527,(R Z5400 u112 112)⟩,⟨⟨(R Z940 u20 20),Z6831,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R Z2451 u79 79) u112 112) u127 127),Z3860,(R (R Z5579 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5833 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1205 u20 20),(R Z7513 u31 31),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2840,Z4683⟩,⟨⟨(R u7 Z344 7),(R Z6316 u31 31),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u1 Z1663 1),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z5256 u100 100) u124 124)⟩,⟨⟨Z681,Z6742,Z681,Z681⟩,(R u71 Z2018 71),Z3593,(R (R Z5429 u93 93) u124 124)⟩,⟨⟨(R u84 Z1017 84),Z6858,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u121 Z2548 121),(R Z4115 u124 124),(R (R Z5632 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5858 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z7749 u28 28) u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2888,Z4944⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z6468 u99 99),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,Z1770,Z3351,(R Z5306 u127 127)⟩,⟨⟨Z768,Z6767,Z768,Z768⟩,(R u121 (R u106 Z2119 106) 121),Z3666,(R Z5488 u112 112)⟩,⟨⟨Z1056,(R Z6973 u31 31),Z1056,Z1056⟩,(R u52 Z2623 52),(R Z4315 u93 93),(R (R Z5677 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6004 u99 99),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1362 u28 28) u31 31),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u76 Z522 76),(R Z6568 u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1893 u38 38),Z3424,(R (R Z5356 u100 100) u112 112)⟩,⟨⟨Z864,Z6800,Z864,Z864⟩,(R Z2344 u110 110),Z3801,(R (R (R Z5530 u93 93) u100 100) u124 124)⟩,⟨⟨Z1107,(R Z7181 u99 99),Z1107,Z1107⟩,(R u52 Z2677 52),(R Z4484 u100 100),(R Z5698 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5816 u107 107) u124 124) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),(R (R Z7363 u31 31) u99 99),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2809 126),Z4632⟩,⟨⟨(R u71 Z329 71),Z6224,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1472 u30 30) u61 61),(R (R (R Z3069 u107 107) u124 124) u127 127),Z5200⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z6721 u28 28),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,(R u7 Z1981 7),Z3546,(R Z5406 u124 124)⟩,⟨⟨Z958,(R Z6840 u28 28),Z958,Z958⟩,Z2463,Z3868,(R (R (R Z5586 u93 93) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5838 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1221 84),(R Z7605 u99 99),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2857,(R Z4687 u124 124)⟩,⟨⟨(R u71 Z368 71),(R Z6368 u31 31),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1692 65),Z3317,Z5287⟩,⟨⟨(R Z701 u110 110),Z6749,(R Z701 u110 110),(R Z701 u110 110)⟩,(R Z2052 u38 38),Z3614,(R (R Z5445 u100 100) u107 107)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6868 u99 99),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u52 Z2576 52),Z4240,(R Z5640 u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5862 u124 124) u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7797 u99 99),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2924,(R Z4954 u100 100)⟩,⟨⟨(R u76 Z478 76),Z6492,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1790,Z3372,(R Z5311 u127 127)⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z6776,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,(R u108 (R u106 Z2177 106) 108),Z3716,Z5495⟩,⟨⟨(R Z1074 u93 93),(R (R Z6994 u28 28) u99 99),(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R (R Z2660 u99 99) u116 116),(R (R Z4375 u93 93) u100 100),(R Z5682 u100 100)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z6028,(R Z270 u38 38),(R Z270 u38 38)⟩,Z1372,(R u121 Z2957 121),(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R u76 Z577 76),(R Z6592 u31 31),(R u76 Z577 76),(R u76 Z577 76)⟩,(R u102 Z1899 102),Z3443,(R (R Z5362 u100 100) u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z6809 u31 31),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u62 (R u46 Z2351 46) 62),Z3823,(R Z5561 u93 93)⟩,⟨⟨Z1119,(R Z7265 u99 99),Z1119,Z1119⟩,(R u52 (R Z2692 u20 20) 52),(R Z4492 u100 100),(R Z5702 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R Z7427 u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2816 126),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u7 Z336 7),Z6248,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1600 u79 79) u93 93) u96 96),(R u126 Z3195 126),Z5218⟩,⟨⟨Z652,Z6726,Z652,Z652⟩,(R u7 Z1992 7),Z3568,(R Z5413 u124 124)⟩,⟨⟨(R u84 Z999 84),(R Z6845 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u57 Z2518 57),Z3882,(R (R Z5592 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5848 u112 112) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,(R (R Z7653 u31 31) u99 99),Z1235,Z1235⟩,(R Z2873 u127 127),(R Z4704 u124 124)⟩,⟨⟨(R u1 Z392 1),(R Z6416 u31 31),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u106 (R u102 Z1743 102) 106),Z3321,(R Z5293 u112 112)⟩,⟨⟨(R u7 Z707 7),(R Z6755 u31 31),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u102 Z2072 102),Z3620,(R (R Z5452 u100 100) u124 124)⟩,⟨⟨Z1028,(R Z6892 u31 31),Z1028,Z1028⟩,(R (R Z2610 u116 116) u122 122),(R Z4248 u124 124),(R (R Z5645 u96 96) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z5869 u124 124),Z194,Z194⟩,Z1331,Z2928,(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R u106 (R u76 Z482 76) 106),(R Z6508 u99 99),(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,(R u52 Z1824 52),Z3384,(R (R Z5333 u93 93) u112 112)⟩,⟨⟨(R u1 Z823 1),Z6785,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2212 u44 44),Z3742,(R Z5504 u124 124)⟩,⟨⟨Z1079,(R Z7021 u99 99),Z1079,Z1079⟩,(R (R Z2664 u99 99) u116 116),(R Z4407 u93 93),(R (R Z5688 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z6056,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1390,(R u121 Z2962 121),(R Z5035 u127 127)⟩,⟨⟨(R u76 Z584 76),(R Z6644 u99 99),(R u76 Z584 76),(R u76 Z584 76)⟩,(R u102 Z1905 102),Z3498,Z5391⟩,⟨⟨(R u84 Z903 84),Z6815,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2401,Z3833,(R (R Z5567 u93 93) u112 112)⟩,⟨⟨Z1126,(R Z7300 u99 99),Z1126,Z1126⟩,(R (R Z2741 u54 54) u61 61),(R Z4504 u100 100),(R (R (R Z5707 u100 100) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R Z7469 u99 99),Z1182,Z1182⟩,Z2827,Z4674⟩,⟨⟨(R u7 Z340 7),Z6276,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u126 Z3203 126),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨Z657,Z6732,Z657,Z657⟩,(R u7 Z1997 7),Z3575,(R (R Z5417 u124 124) u127 127)⟩,⟨⟨(R u84 Z1007 84),(R Z6851 u31 31),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u121 Z2541 121),(R Z4074 u100 100),(R (R (R Z5623 u96 96) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1254 57),(R Z7699 u31 31),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2877 u127 127),(R Z4724 u124 124)⟩,⟨⟨(R u65 Z424 65),Z6448,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u106 (R u102 Z1756 102) 106),Z3326,(R Z5302 u127 127)⟩,⟨⟨(R u7 Z720 7),Z6759,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u57 Z2097 57),Z3649,Z5482⟩,⟨⟨Z1044,(R Z6937 u31 31),Z1044,Z1044⟩,(R u52 Z2616 52),Z4292,(R (R (R Z5652 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5984,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1339 u122 122),(R u57 Z2941 57),(R Z4985 u96 96)⟩,⟨⟨Z493,Z6532,Z493,Z493⟩,(R u52 Z1834 52),Z3412,(R Z5346 u96 96)⟩,⟨⟨(R u65 Z847 65),Z6792,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u46 Z2304 46),Z3778,(R (R (R Z5519 u93 93) u96 96) u124 124)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z7142 u31 31),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u52 Z2669 52),(R (R Z4463 u96 96) u124 124),(R Z5694 u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z6092,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u84 Z1422 84),(R u57 Z3020 57),Z5042⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z6680,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,(R u102 Z1954 102),Z3505,(R Z5396 u127 127)⟩,⟨⟨Z909,Z6823,Z909,Z909⟩,Z2413,Z3841,(R (R Z5575 u93 93) u124 124)⟩,⟨⟨(R u7 Z1132 7),(R Z7323 u31 31),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2767,(R (R Z4594 u107 107) u112 112),(R (R Z5798 u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5810 u107 107) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1148 7),(R Z7344 u31 31),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2803 126),Z4626⟩,⟨⟨(R u71 Z325 71),Z6192,(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u57 Z3031 57),(R Z5052 u124 124)⟩,⟨⟨Z615,Z6718,Z615,Z615⟩,(R (R u102 Z1975 102) u110 110),Z3528,(R (R Z5401 u112 112) u124 124)⟩,⟨⟨(R Z942 u20 20),Z6833,(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),Z3861,(R Z5581 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5835 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1209 84),(R (R Z7532 u31 31) u99 99),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2848,Z4684⟩,⟨⟨(R u71 Z361 71),Z6332,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u1 Z1666 1),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z5257 u100 100) u127 127)⟩,⟨⟨Z683,Z6743,Z683,Z683⟩,(R u71 Z2019 71),Z3594,(R (R Z5431 u96 96) u100 100)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6863 u99 99),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u121 Z2551 121),(R Z4116 u124 124),(R (R (R Z5636 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5859 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z7751 u28 28) u99 99),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2912,Z4947⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z6472,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,Z1773,Z3352,Z5307⟩,⟨⟨Z774,(R Z6769 u28 28),Z774,Z774⟩,(R u121 Z2126 121),Z3668,(R Z5489 u112 112)⟩,⟨⟨(R Z1070 u93 93),(R Z6975 u99 99),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2632,(R Z4322 u100 100),(R (R (R Z5678 u100 100) u107 107) u124 124)⟩⟩,⟨⟨⟨Z247,Z6008,Z247,Z247⟩,(R (R Z1363 u28 28) u31 31),(R u121 Z2954 121),(R Z4996 u100 100)⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z6576 u31 31) u99 99),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,(R Z1894 u38 38),Z3425,(R Z5358 u100 100)⟩,⟨⟨Z873,Z6801,Z873,Z873⟩,(R Z2345 u110 110),Z3803,(R (R (R Z5531 u93 93) u100 100) u127 127)⟩,⟨⟨Z1108,(R Z7220 u99 99),Z1108,Z1108⟩,(R u52 Z2678 52),(R (R Z4486 u100 100) u112 112),(R Z5699 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5817 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),(R Z7370 u99 99),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 (R u102 Z2812 102) 126),(R Z4642 u124 124)⟩,⟨⟨(R u71 Z332 71),Z6232,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u126 Z1544 126),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5206 u124 124)⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z6722 u31 31),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,(R u7 Z1984 7),Z3563,(R Z5407 u127 127)⟩,⟨⟨Z969,(R (R Z6841 u28 28) u99 99),Z969,Z969⟩,Z2507,Z3875,(R (R (R Z5589 u96 96) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5841 u112 112) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1224,(R Z7634 u31 31),Z1224,Z1224⟩,Z2858,(R Z4688 u124 124)⟩,⟨⟨(R u71 Z370 71),Z6400,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1694 65),Z3318,(R Z5290 u124 124)⟩,⟨⟨(R Z702 u110 110),Z6751,(R Z702 u110 110),(R Z702 u110 110)⟩,(R Z2053 u38 38),Z3615,(R (R Z5447 u100 100) u112 112)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6869,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R Z2585 u54 54) u58 58),(R Z4245 u124 124),(R (R Z5641 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5863,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7802 u99 99),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2925 u116 116),Z4960⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z6496 u28 28),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,Z1791,Z3373,(R (R Z5312 u124 124) u127 127)⟩,⟨⟨Z811,Z6780,Z811,Z811⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3718,Z5496⟩,⟨⟨(R Z1075 u93 93),(R Z7006 u31 31),(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R Z2661 u116 116),(R Z4399 u93 93),(R (R Z5685 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z271 u38 38),Z6040,(R Z271 u38 38),(R Z271 u38 38)⟩,Z1373,(R u121 Z2958 121),(R Z5023 u107 107)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z6600 u31 31),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,(R u102 Z1900 102),Z3445,(R Z5384 u107 107)⟩,⟨⟨(R u84 Z894 84),Z6810,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u62 (R u46 Z2358 46) 62),Z3824,(R Z5563 u93 93)⟩,⟨⟨Z1123,(R Z7273 u99 99),Z1123,Z1123⟩,Z2719,(R Z4494 u100 100),(R (R Z5703 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),(R Z7445 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 (R u102 Z2818 102) 126),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R u7 Z337 7),Z6252,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R u126 Z3197 126),(R Z5230 u93 93)⟩,⟨⟨Z653,Z6728,Z653,Z653⟩,(R u7 Z1993 7),Z3570,(R Z5414 u127 127)⟩,⟨⟨(R u84 Z1001 84),(R Z6848 u31 31),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u57 Z2524 57),Z3883,(R (R (R Z5596 u96 96) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5850 u112 112) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),(R Z7654 u31 31),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2874,(R Z4715 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z6424 u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u102 Z1744 102),Z3322,(R (R Z5296 u112 112) u124 124)⟩,⟨⟨(R u7 Z710 7),Z6756,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z2081 u100 100) u112 112),Z3642,(R (R Z5453 u100 100) u127 127)⟩,⟨⟨Z1032,(R Z6910 u99 99),Z1032,Z1032⟩,(R Z2611 u122 122),(R Z4259 u93 93),(R Z5647 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5871 u124 124) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1336 u122 122),(R Z2929 u116 116),(R Z4971 u93 93)⟩,⟨⟨(R u106 Z484 106),Z6512,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1825,Z3385,(R Z5334 u93 93)⟩,⟨⟨(R u65 Z840 65),Z6787,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2295,Z3756,(R (R (R Z5509 u93 93) u96 96) u100 100)⟩,⟨⟨Z1082,(R Z7059 u31 31),Z1082,Z1082⟩,(R Z2665 u99 99),(R (R Z4415 u93 93) u124 124),(R (R (R Z5691 u100 100) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6060,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1391,(R u121 Z2963 121),(R Z5036 u112 112)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z6652 u99 99),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,Z1914,Z3500,Z5392⟩,⟨⟨(R u84 Z904 84),(R Z6819 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2402,Z3835,(R (R (R Z5570 u93 93) u112 112) u124 124)⟩,⟨⟨Z1127,Z7308,Z1127,Z1127⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4506 u100 100) u124 124),(R Z5790 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,(R Z7471 u99 99),Z1184,Z1184⟩,Z2830,Z4676⟩,⟨⟨(R u7 Z341 7),Z6292,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u126 Z3208 126),(R Z5243 u96 96)⟩,⟨⟨Z663,Z6735,Z663,Z663⟩,(R u71 Z2007 71),Z3579,(R (R Z5424 u93 93) u112 112)⟩,⟨⟨(R u84 Z1008 84),(R Z6855 u31 31),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u121 Z2542 121),Z4100,(R Z5626 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5855 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2878,(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z436,Z6452,Z436,Z436⟩,(R u102 Z1757 102),Z3333,Z5303⟩,⟨⟨(R u7 Z723 7),Z6761,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u57 Z2099 57),Z3661,Z5485⟩,⟨⟨Z1046,(R Z6939 u99 99),Z1046,Z1046⟩,(R u52 Z2619 52),(R Z4306 u124 124),(R (R Z5674 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5988,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1340 u122 122),(R u57 Z2945 57),(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R Z514 u12 12),(R (R Z6536 u28 28) u31 31),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u52 Z1837 52),Z3413,(R Z5348 u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z6796 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2310,Z3780,(R (R (R Z5523 u93 93) u100 100) u107 107)⟩,⟨⟨Z1103,(R Z7145 u99 99),Z1103,Z1103⟩,(R u52 Z2671 52),(R (R Z4464 u96 96) u124 124),(R Z5695 u100 100)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z6100,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u76 Z1423 76),(R u57 Z3021 57),(R Z5045 u124 124)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z6708,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,(R u102 Z1957 102),Z3517,(R Z5397 u112 112)⟩,⟨⟨Z915,Z6826,Z915,Z915⟩,Z2420,Z3854,(R (R Z5576 u93 93) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z7325 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2769,(R (R Z4616 u107 107) u124 124),(R (R (R Z5800 u107 107) u112 112) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16026 ok16026)
