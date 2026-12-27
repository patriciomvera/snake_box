import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s25386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981323) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 131952938975276) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 720658412878430230) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762097385646) (lf 909828290939273254) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 42334217805837) (lf 1080992560946429963) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 14227898452) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 122058139828318) (lf 66526426882121) (lf 66526426882121)) (lf 1720444884563509310)) (node (node (lf 117108525670547) (lf 1035951066443415576) (lf 117108525670547) (lf 117108525670547)) (node (lf 532525) (lf 8634031095177303195712) (lf 532525) (lf 532525)) (node (lf 1144036915530023070) (lf 7305793435686459179020) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522881)) (node (node (lf 4228112411) (lf 1116987273641295912) (lf 4228112411) (lf 4228112411)) (node (lf 116561454579844) (lf 1117021358502264918) (lf 116561454579844) (lf 116561454579844)) (node (lf 6912811049) (lf 6051252716781923729434) (lf 6912811049) (lf 6912811049)) (lf 3391859))) (node (node (node (lf 1597575) (lf 981890277923356683) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 105565330604086) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353681) (lf 882790198487318554) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 7453367404769078444074) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 4832165912) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 126458467762266) (lf 132504104607889) (lf 132504104607889)) (node (lf 16644776148) (lf 936859782294929482) (lf 16644776148) (lf 16644776148)) (lf 3383707)) (node (node (lf 86871553228934) (lf 1035913683047612444) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117047) (lf 1117009263874179144) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709890961617) (lf 8191048004439824875540) (lf 123709890961617) (lf 123709890961617)) (lf 3244369)) (node (node (lf 35736342732825) (lf 100062269456424) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453701) (lf 1117019159478976612) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 6125057710773940551712) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473791))) (node (node (node (lf 13221568645) (lf 131948912148491) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577771) (lf 12885606464) (lf 130304007577771) (lf 130304007577771)) (node (lf 981901281160872082) (lf 882795696045457444) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2040053) (lf 8191291225207982391364) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 16107044888) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 136354877866086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867210) (lf 7674512144379207122956) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244315)) (node (node (lf 14698127515) (lf 136349911810076) (lf 14698127515) (lf 14698127515)) (node (lf 106115691389105) (lf 139646433263688) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442819) (lf 7674728321559367811092) (lf 15772442819) (lf 15772442819)) (lf 3440987)) (node (node (lf 1008894837821505680) (lf 116554944118824) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129206509461699) (lf 1103490771363348516) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177963) (lf 7674728328156437577760) (lf 16175177963) (lf 16175177963)) (lf 1105960))) (node (node (node (lf 79174032212100) (lf 1080983764853276683) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 16107044936) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 1071947979906990118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781943)) (node (node (lf 3422724115) (lf 139646433034264) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 981884781036519478) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 7305631306099873546252) (lf 69825364451415) (lf 69825364451415)) (lf 3309867)) (node (node (lf 121506572230805) (lf 1144000075715411996) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 1008922871206690900) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 7231871356900223533078) (lf 135805189808295) (lf 135805189808295)) (lf 3457381)) (node (node (lf 15235113123) (lf 1080990361923141672) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 882782501905924108) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 8191210142822503530532) (lf 132507192090799) (lf 132507192090799)) (lf 589835)))) (node (node (node (node (lf 286731) (lf 954863182198259723) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 8265006130714777223212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 792716006916489238) (lf 1712209) (lf 1712209)) (node (lf 7584210993) (lf 1071957877524906022) (lf 7584210993) (lf 7584210993))) (node (node (lf 81000834017453136398098442) (lf 774704900767711256) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62125695672337) (lf 136353669906516) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769429) (lf 936853185225162814) (lf 66526963769429) (lf 66526963769429)) (lf 140203773386943)) (node (node (lf 116558702747794) (lf 139646433263640) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823350956087) (lf 8486511185782886891584) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332689952801) (lf 7674755338759085572108) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 6375858207) (lf 622632) (lf 6375858207) (lf 6375858207)) (node (lf 14228693124) (lf 1008926170010091610) (lf 14228693124) (lf 14228693124)) (node (lf 8121000009) (lf 7305631313796454940698) (lf 8121000009) (lf 8121000009)) (lf 3375481))) (node (node (node (lf 1335443) (lf 1053947873035026443) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 12214517814) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069898670224) (lf 747685508200841248) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1666396739890462770) (lf 8191246178216592326704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433739) (lf 11543085080) (lf 1433739) (lf 1433739)) (node (lf 8855301943827497320592) (lf 15033204832) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232909840411) (lf 5534689831825006821388) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 18143619768341) (lf 8264916049926136627228) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819292319) (lf 6711590984) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 7674566191972782178324) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375445)) (node (node (lf 53330676293657) (lf 1008911876090232872) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436416071) (lf 9372063010803357253738) (lf 5436416071) (lf 5436416071)) (node (lf 131407546245323) (lf 8191093047033168429088) (lf 131407546245323) (lf 131407546245323)) (lf 9060286488))) (node (node (node (lf 11074183301) (lf 1053958868151468043) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 126456722931776) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522401300) (lf 972867688593031204) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147479) (lf 8191327260602071187536) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 105559827677208) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 136355548954736) (lf 105015777091751) (lf 105015777091751)) (node (lf 999919527894007962) (lf 6124994649384040972300) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178785)) (node (node (lf 1286173) (lf 864776896133988380) (lf 1286173) (lf 1286173)) (node (lf 869299194036617376) (lf 1117009263874179148) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1603336999258325028) (lf 7674755343157132083220) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244383)) (node (node (lf 1008911880453062800) (lf 126450683002920) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1053955576127045770) (lf 1103489672254357546) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 7969930276531855818784) (lf 1957999) (lf 1957999)) (lf 105562176487464))) (node (node (node (lf 9664798854) (lf 1035951068658057312) (lf 9664798854) (lf 9664798854)) (node (lf 7449468967) (lf 704588) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 936842190108885034) (lf 48934106488855) (lf 48934106488855)) (lf 136905708437720)) (node (node (lf 10403094675) (lf 1008922871206674456) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 9371981917422762115126) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 7969732107153134878732) (lf 123710025195727) (lf 123710025195727)) (lf 3211569)) (node (node (lf 121506840682637) (lf 1008892085149630492) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 9150566961834990714964) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 7231889371298733047830) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3441003)) (node (node (lf 11544076450) (lf 1117024657037197352) (lf 11544076450) (lf 11544076450)) (node (lf 7449747535) (lf 675621317093015572) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 7674737337554715590692) (lf 140203907735759) (lf 140203907735759)) (lf 704523)))) (node (node (node (node (lf 1106053) (lf 1035927979182309430) (lf 1106053) (lf 1106053)) (node (lf 3288670245) (lf 1116987273641558060) (lf 3288670245) (lf 3288670245)) (node (lf 62127843418185) (lf 909809597228335126) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107185) (lf 7969885243834116915238) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 702640716170477700) (lf 1008892084880637976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91882494649641645491191824) (lf 819286) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426865689) (lf 936856483760046148) (lf 66526426865689) (lf 66526426865689)) (lf 140203706269886)) (node (node (lf 1237015) (lf 1144050653250650136) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608588390430) (lf 5771984968) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12986944728738332016672) (lf 6124994653782087483412) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195211)) (node (node (lf 14966595743) (lf 15033172008) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 9371999951612480929882) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121098281) (lf 7453250302382673575962) (lf 8121098281) (lf 8121098281)) (lf 3506553))) (node (node (node (lf 1089541) (lf 123154362794056) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 126456051843126) (lf 3020251173) (lf 3020251173)) (node (lf 5839167571) (lf 891800696276959264) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 972885284000301124) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 12885426200) (lf 1695879) (lf 1695879)) (node (lf 3691405347) (lf 136354475212896) (lf 3691405347) (lf 3691405347)) (node (lf 1558295504352788506) (lf 6124985642184786214924) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293455)) (node (node (lf 1261056276323049492) (lf 10469605404) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 140200551833775) (lf 119853479051336) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013430876934635680) (lf 828753600833699860) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3490133)) (node (node (lf 106113677910173) (lf 126450682888232) (lf 106113677910173) (lf 106113677910173)) (node (lf 5973286981) (lf 134703463071814) (lf 5973286981) (lf 5973286981)) (node (lf 131407411962027) (lf 7231916398394055458848) (lf 131407411962027) (lf 131407411962027)) (lf 123154362794008))) (node (node (node (lf 1105927) (lf 126453166162006) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 622664) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 792724803009511462) (lf 117112149942421) (lf 117112149942421)) (lf 8523800631)) (node (node (lf 10805715081) (lf 5100863512) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669463) (lf 100062269603894) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305045) (lf 7231817308207136849932) (lf 15101305045) (lf 15101305045)) (lf 3326241)) (node (node (lf 1946378253) (lf 9371810766343270563868) (lf 1946378253) (lf 1946378253)) (node (lf 106115221553312) (lf 1117015860944044108) (lf 106115221553312) (lf 106115221553312)) (node (lf 6912794663) (lf 6125012669280108625942) (lf 6912794663) (lf 6912794663)) (lf 3440993)) (node (node (lf 2886000675) (lf 1035951066443415592) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 666609719791747084) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 828753601907441700) (lf 69826438324303) (lf 69826438324303)) (lf 9328951336))) (node (node (node (lf 221195) (lf 1117015861950873696) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 15435874380) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 936845488643768368) (lf 1777753) (lf 1777753)) (lf 2007277)) (node (node (lf 12013723795) (lf 123151745466392) (lf 12013723795) (lf 12013723795)) (node (lf 12819259547) (lf 105558217130048) (lf 12819259547) (lf 12819259547)) (node (lf 140202833862815) (lf 7453250294686092181516) (lf 140202833862815) (lf 140202833862815)) (lf 3309875)) (node (node (lf 990879889489084556) (lf 1035913683048103964) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 9371999948313946046548) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121016421) (lf 7969786155846221561878) (lf 8121016421) (lf 8121016421)) (lf 3162479)) (node (node (lf 11544076420) (lf 11543347244) (lf 11544076420) (lf 11544076420)) (node (lf 7449731143) (lf 747678911131074580) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485263) (lf 8781587017975575740452) (lf 140203773485263) (lf 140203773485263)) (lf 1138788)))) (node (node (node (node (lf 1597573) (lf 105557948629003) (lf 1597573) (lf 1597573)) (node (lf 10994736874783047434250) (lf 9150539918246993887276) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 101553901283135817486237712) (lf 1071939183813967894) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124990128) (lf 8191327237512327004198) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647199) (lf 1080949679992307736) (lf 647199) (lf 647199)) (node (lf 132504104607919) (lf 16643981398) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426767385) (lf 936857583271673926) (lf 66526426767385) (lf 66526426767385)) (lf 3326211)) (node (node (lf 47832446984211) (lf 85767007567900) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953575583) (lf 128649974612040) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212065) (lf 6051225691885624573972) (lf 123710025212065) (lf 123710025212065)) (lf 3457357)) (node (node (lf 12819095703) (lf 16107044904) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 9371981940512506298464) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 882806692369694746) (lf 61030076801099) (lf 61030076801099)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 119852807847947) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 139650191573046) (lf 3020201997) (lf 3020201997)) (node (lf 14295916739) (lf 747687707224096804) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 999910180299456586) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 15033171992) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 16107044964) (lf 1466531) (lf 1466531)) (node (lf 121510733373595) (lf 7010429357724455305228) (lf 121510733373595) (lf 121510733373595)) (lf 3293463)) (node (node (lf 10671595675) (lf 10469802012) (lf 10671595675) (lf 10671595675)) (node (lf 4362592289) (lf 1117015860944044104) (lf 4362592289) (lf 4362592289)) (node (lf 7181492323) (lf 891813891221798932) (lf 7181492323) (lf 7181492323)) (lf 3424599)) (node (node (lf 123705863938193) (lf 128649974612008) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979639883) (lf 1103472078591655956) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071986469458690218) (lf 8781442900588476366880) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 136348502523928))) (node (node (node (lf 1122439) (lf 136348502523990) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 15033172040) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 909818393321357350) (lf 121510330671253) (lf 121510330671253)) (lf 16712130791)) (node (node (lf 14027071633) (lf 6711476248) (lf 14027071633) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 1008906378532274230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 6051252709085342334988) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 10477894764999764770828) (lf 1035913683047874588) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033746499) (lf 1117021358502264908) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 7231862349700968775702) (lf 127008828350631) (lf 127008828350631)) (lf 3539297)) (node (node (lf 15235063971) (lf 126450683117608) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104516) (lf 747674513084563468) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110621361574202983892762670) (lf 7969786163542802956324) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 11543085067))) (node (node (node (lf 1269899) (lf 131948912345099) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 17046683724) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 108864000294982) (lf 48934106603545) (lf 48934106603545)) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 1008926169741606936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12752142490) (lf 1053947873035124800) (lf 12752142490) (lf 12752142490)) (node (lf 1008928926708908190) (lf 8781415867995595816972) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277119)) (node (node (lf 2214846487) (lf 11543085096) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 1080987063388209238) (lf 55531042021381) (lf 55531042021381)) (node (lf 7584145481) (lf 8191264178321450680342) (lf 7584145481) (lf 7584145481)) (lf 3309935)) (node (node (lf 88859811084653856798556166) (lf 123156845821996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966989007) (lf 891794099207192596) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762366017742) (lf 828759099599880230) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 15704612970))))) (node (node (node (node (node (lf 155653) (lf 17046683659) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 136350985551916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 738672811387944982) (lf 14966972615) (lf 14966972615)) (node (lf 9372022478413690945710) (lf 936849888703545382) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 80999653353768227677749252) (lf 1117021359777448042) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 126458065109076) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106505241) (lf 130854232850542) (lf 48934106505241) (lf 48934106505241)) (lf 140204310388959)) (node (node (lf 117108525670533) (lf 1080987063388209176) (lf 117108525670533) (lf 117108525670533)) (node (lf 532509) (lf 9371900858127027437632) (lf 532509) (lf 532509)) (node (lf 1843297) (lf 7674728317161321299980) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 6375596059) (lf 12214255656) (lf 6375596059) (lf 6375596059)) (node (lf 13222035588) (lf 1144042956669141078) (lf 13222035588) (lf 13222035588)) (node (lf 8121098341) (lf 6125039693076896153626) (lf 8121098341) (lf 8121098341)) (lf 3424627))) (node (node (node (lf 1204363) (lf 1008911876090232843) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 12214403126) (lf 11745452195) (lf 11745452195)) (node (lf 131956429430990) (lf 891797397742075930) (lf 131956429430990) (lf 131956429430990)) (node (lf 974931) (lf 7305793455477668479024) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 123151745089560) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 128657491050586) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16644833497) (lf 972891877848842320) (lf 16644833497) (lf 16644833497)) (lf 3178765)) (node (node (lf 100065692762246) (lf 94568469331996) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200686117039) (lf 1144030862041055304) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709890961569) (lf 6051252713483388846100) (lf 123709890961569) (lf 123709890961569)) (lf 3260753)) (node (node (lf 53328528777241) (lf 1035927976698888232) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964805) (lf 1144042956669141092) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545428901930) (lf 6493992592248802672672) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 136348770959436) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 119859653066816) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 891802895300214820) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 8781560015069509140550) (lf 2007253) (lf 2007253))) (node (node (lf 3288604689) (lf 16643981336) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 139653412798566) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867162) (lf 8191020978444014092300) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277083)) (node (node (lf 14698143899) (lf 139648446742556) (lf 14698143899) (lf 14698143899)) (node (lf 106115691389089) (lf 1117019159478976584) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442787) (lf 7969876226739257507860) (lf 15772442787) (lf 15772442787)) (lf 3473755)) (node (node (lf 1008911880453079196) (lf 1144030862041055272) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 129207314800843) (lf 1103500666968145956) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726061) (lf 8191237162221244547104) (lf 15906726061) (lf 15906726061)) (lf 327691))) (node (node (node (lf 79174032212100) (lf 1117012563684425818) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 16643981384) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 792727002032767018) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2039929)) (node (node (lf 1812127763) (lf 123151745384472) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 8486511180285328752694) (lf 136902151184567) (lf 136902151184567)) (node (lf 105784551419033653416149022) (lf 7453205258689818394636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326251)) (node (node (lf 121506572230797) (lf 1008892084881113116) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 116554944135252) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 7305658333195195957270) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506533)) (node (node (lf 1351717) (lf 1117019159478976552) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 891789701160681484) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735783) (lf 7305793448880598712356) (lf 140203907735783) (lf 140203907735783)) (lf 1138760)))) (node (node (node (node (lf 548875) (lf 100064618528822) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 94563100852268) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412361) (lf 101165137199126) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 7305766428382346068006) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86321394720901) (lf 10469212184) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695639569) (lf 139652204838996) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332287332377) (lf 999903580008464446) (lf 53332287332377) (lf 53332287332377)) (lf 140204243271902)) (node (node (lf 116558232961156) (lf 1144040757645852696) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216672815) (lf 8855446067257749012544) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 8191264172823892541452) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 10805829787) (lf 14227767336) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 8120999977) (lf 7453205266386399789082) (lf 8120999977) (lf 8120999977)) (lf 3408249))) (node (node (node (lf 1597587) (lf 1080969471201902603) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670224) (lf 792721504474628128) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023669) (lf 8191327243009885143088) (lf 2023669) (lf 2023669))) (node (node (lf 1695883) (lf 864785690750451736) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880016) (lf 126458870415456) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1558297154224275530) (lf 5682263784414951669772) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162383)) (node (node (lf 48929945346069) (lf 100066027552796) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325175) (lf 128649974693960) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764448) (lf 7010501419716539875348) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391829)) (node (node (lf 87045020344130017658339344) (lf 1053947873035026472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973286983) (lf 134700107628564) (lf 5973286983) (lf 5973286983)) (node (lf 131407546245291) (lf 8781388857392947822624) (lf 131407546245291) (lf 131407546245291)) (lf 9060319256))) (node (node (node (lf 13221666949) (lf 123154362794070) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 128655746220096) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237843) (lf 999889286357303332) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147447) (lf 8781650092559614853200) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 1035933474257109016) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091735) (lf 139654620758136) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 6493929530858903093260) (lf 15101305051) (lf 15101305051)) (lf 3211553)) (node (node (lf 18143888236565) (lf 864776897073512476) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272048) (lf 123151745466444) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892455) (lf 7969930269934786052116) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 1335331) (lf 128649974693928) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212746) (lf 1103490771766001706) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826572574827) (lf 8191291205416773091360) (lf 69826572574827) (lf 69826572574827)) (lf 9328721960))) (node (node (node (lf 9664798852) (lf 1053965465221333003) (lf 9664798852) (lf 9664798852)) (node (lf 7449600047) (lf 14630469708) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 101166882029616) (lf 52232641372183) (lf 52232641372183)) (lf 136905708437688)) (node (node (lf 12013707411) (lf 1053958868151468056) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 9150639002936354357302) (lf 16644513974) (lf 16644513974)) (node (lf 140202833862875) (lf 828753600296828940) (lf 140202833862875) (lf 140202833862875)) (lf 3244337)) (node (node (lf 121506572181645) (lf 8486511165991677591580) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 1008922871475208276) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 7231916392896497319958) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457387)) (node (node (lf 94569074278532) (lf 100067101294636) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 693635715602530324) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735727) (lf 7969885242734605287460) (lf 140203907735727) (lf 140203907735727)) (lf 14630469639)))) (node (node (node (node (lf 1138821) (lf 1053942375476805643) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1144008871808434220) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 936831194992607254) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 8191246172719034187814) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 774698310208405636) (lf 85768618082328) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91882494649641645491159056) (lf 15435874390) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769417) (lf 972885280779075652) (lf 66526963769417) (lf 66526963769417)) (lf 3195139)) (node (node (lf 47830433718291) (lf 10469310492) (lf 47830433718291) (lf 47830433718291)) (node (lf 11732696719070564040734) (lf 119852807848008) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401054597152) (lf 7231799298206673846292) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342667)) (node (node (lf 10671579287) (lf 819240) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 9372063002007264231514) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7583899689) (lf 7674611231267590848538) (lf 7583899689) (lf 7583899689)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 126453166161992) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 128655075131446) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 936836692550746144) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 999906881764573252) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 589848) (lf 1433759) (lf 1433759)) (node (lf 1378131176212152338) (lf 139653010145376) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 122610379350219) (lf 6272559594774731063308) (lf 122610379350219) (lf 122610379350219)) (lf 3326223)) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 1144034160575987784) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859683) (lf 7969741118750436147220) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 123705863954589) (lf 136347495497768) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973352521) (lf 134704671031384) (lf 5973352521) (lf 5973352521)) (node (lf 131407411765419) (lf 7305703374689027883040) (lf 131407411765419) (lf 131407411765419)) (lf 123151744958475))) (node (node (node (lf 188423) (lf 128649974693899) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 14227767368) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237829) (lf 101166210940966) (lf 121510599237829) (lf 121510599237829)) (lf 7986798679)) (node (node (lf 11879456905) (lf 116553870278680) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 1053942375476953142) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101304989) (lf 7305604284502109274124) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 18143888187405) (lf 85767007830044) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1144037459110920268) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 6125039690877872898070) (lf 61029808136231) (lf 61029808136231)) (lf 3473761)) (node (node (lf 11208532131) (lf 1053965465221333032) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 693631317556019212) (lf 44535388921869) (lf 44535388921869)) (node (lf 110620845065368920025317422) (lf 8191102056431446442020) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 126453166161960))) (node (node (node (lf 352267) (lf 1117015860944044043) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 15704342604) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 972874285662797872) (lf 53332287348821) (lf 53332287348821)) (lf 2007261)) (node (node (lf 14161207443) (lf 128649974693912) (lf 14161207443) (lf 14161207443)) (node (lf 12819194011) (lf 954868679756546112) (lf 12819194011) (lf 12819194011)) (node (lf 140202699612367) (lf 7674611223571009454092) (lf 140202699612367) (lf 140202699612367)) (lf 3424567)) (node (node (lf 990878240020267148) (lf 1080949679992897564) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505183301) (lf 119853479051350) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040457) (lf 936849887629803542) (lf 6913040457) (lf 6913040457)) (lf 3244399)) (node (node (lf 56627600613411) (lf 116559775957036) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449862223) (lf 792714907404861460) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 8191327236412815376420) (lf 140203773485231) (lf 140203773485231)) (lf 15435874315)))) (node (node (node (node (lf 1138823) (lf 105558217064459) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 9371900847131911159852) (lf 11745468587) (lf 11745468587)) (node (lf 101553901350691461298487312) (lf 720660611901685786) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1085498367919390896) (lf 8781650069469870669862) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81605370723245044590002182) (lf 1144000075715018776) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 17046683734) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 972886380290703430) (lf 136904298930389) (lf 136904298930389)) (lf 3350935)) (node (node (lf 84023517438318590189256710) (lf 85767678656540) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114341567) (lf 136347495530568) (lf 17114341567) (lf 17114341567)) (node (lf 123710025179345) (lf 7231817312605183361044) (lf 123710025179345) (lf 123710025179345)) (lf 3490125)) (node (node (lf 14966579351) (lf 16643981352) (lf 14966579351) (lf 14966579351)) (node (lf 126457193447558) (lf 9371999954911015813216) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076604459) (lf 972878684917268506) (lf 61030076604459) (lf 61030076604459)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 123151745384459) (lf 9463472261) (lf 9463472261)) (node (lf 11068262641749675245580) (lf 12885491776) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 765702105733611556) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 999917876880851032) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 819224) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 16643981412) (lf 1466515) (lf 1466515)) (node (lf 122610245066955) (lf 7231790286609372577804) (lf 122610245066955) (lf 122610245066955)) (lf 3522841)) (node (node (lf 120407194837147) (lf 126454307012636) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 1144037459110920264) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 936849887495585812) (lf 15772475619) (lf 15772475619)) (lf 3490135)) (node (node (lf 123708011454621) (lf 131948912148520) (lf 123708011454621) (lf 123708011454621)) (node (lf 99739700883462732043010058) (lf 134702523777060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458493610) (lf 936849888300892192) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 10469212171))) (node (node (node (lf 1237127) (lf 139646433148939) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 819272) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 936839991085629478) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130743)) (node (node (lf 14027202705) (lf 128649974579224) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 100062269718582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 6272613637970259607564) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)) (node (node (lf 88521223397525) (lf 1144000075715379228) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 1144042956669141068) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 7969732112650693017622) (lf 135805726941383) (lf 135805726941383)) (lf 3375461)) (node (node (lf 11476983971) (lf 131948912345128) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104460) (lf 765688911594078220) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192090855) (lf 855785095276511268) (lf 132507192090855) (lf 132507192090855)) (lf 12214255627))) (node (node (node (lf 1400971) (lf 136348770959460) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 14227783764) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348809) (lf 111063023550538) (lf 53332287348809) (lf 53332287348809)) (lf 69826438225983)) (node (node (lf 1220629) (lf 1117012562409111576) (lf 1220629) (lf 1220629)) (node (lf 12752076954) (lf 1144019866924712000) (lf 12752076954) (lf 12752076954)) (node (lf 1144037465621479582) (lf 7453277316283856453644) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309887)) (node (node (lf 4228128799) (lf 94562832187432) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 1117015860944044118) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584145449) (lf 8191291199919214952470) (lf 7584145449) (lf 7584145449)) (lf 3342703)) (node (node (lf 88859811120685952352403462) (lf 11543543852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040730831) (lf 936830095480979476) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017710) (lf 855785095410728998) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 16107044875))))) (node (node (node (node (node (lf 286725) (lf 864791193073483830) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 139649520484396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 747680010642702358) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 972878685722574886) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 1144046255204073483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055115281) (lf 128657088397396) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526426882073) (lf 882809989696618558) (lf 66526426882073) (lf 66526426882073)) (lf 140204310388927)) (node (node (lf 85771907383428) (lf 1144037459110920216) (lf 85771907383428) (lf 85771907383428)) (node (lf 368669) (lf 1053947873035206720) (lf 368669) (lf 368669)) (node (lf 53332690018385) (lf 7674737324360576057356) (lf 53332690018385) (lf 53332690018385)) (lf 3195205)) (node (node (lf 4228112407) (lf 12885426216) (lf 4228112407) (lf 4228112407)) (node (lf 116561454579844) (lf 1144046255204073558) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584129097) (lf 6272613645666841002010) (lf 7584129097) (lf 7584129097)) (lf 3506547))) (node (node (node (lf 1335435) (lf 105562176782400) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 12214435894) (lf 15772016811) (lf 15772016811)) (node (lf 123159329751184) (lf 936833394015862810) (lf 123159329751184) (lf 123159329751184)) (node (lf 811091) (lf 7674728336952530599984) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 131948911853592) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880044) (lf 136354072559706) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136354476007636) (lf 999913475613114448) (lf 136354476007636) (lf 136354476007636)) (lf 3195149)) (node (node (lf 100066162565254) (lf 7084324429206577840156) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200686117023) (lf 119852807929928) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709890896033) (lf 7231844334202947633172) (lf 123709890896033) (lf 123709890896033)) (lf 3293521)) (node (node (lf 53330676293661) (lf 105558217064488) (lf 53330676293661) (lf 53330676293661)) (node (lf 4899528773) (lf 1117024657037197412) (lf 4899528773) (lf 4899528773)) (node (lf 1630361895557480490) (lf 7010501426313609642016) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9060401163))) (node (node (node (lf 11074117765) (lf 139646433067019) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 123158187999296) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531272257522516036) (lf 909817293809729572) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023543) (lf 8781587036667273412678) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 17046683672) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 136355146301546) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253801626) (lf 8781316788803793485836) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293467)) (node (node (lf 14698111123) (lf 7084369465202851627036) (lf 14698111123) (lf 14698111123)) (node (lf 106115691323553) (lf 1144042956669141064) (lf 106115691323553) (lf 106115691323553)) (node (lf 1053968771877191842) (lf 7674737328758622568468) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3490139)) (node (node (lf 8265006124671624773776) (lf 123151745466408) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129207314768067) (lf 1103503965503078436) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177901) (lf 7674737335355692335136) (lf 16175177901) (lf 16175177901)) (lf 1138728))) (node (node (node (lf 79174032212100) (lf 1144034160575987723) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 17046683720) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 101166479376426) (lf 52232775721031) (lf 52232775721031)) (lf 206716307161176)) (node (node (lf 3422773267) (lf 131948912148504) (lf 3422773267) (lf 3422773267)) (node (lf 12886417590) (lf 1035927976699265078) (lf 12886417590) (lf 12886417590)) (node (lf 105785658228184424664121374) (lf 7674566187574735667212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522861)) (node (node (lf 88521223348365) (lf 1144000075715493916) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 1053958868151484500) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 7674593214670058078230) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359083)) (node (node (lf 55528357437477) (lf 1144040757645852712) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465223) (lf 909804099670196236) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 7674728330355460833316) (lf 132507192058063) (lf 132507192058063)) (lf 622603)))) (node (node (node (node (lf 548899) (lf 1008906381149601846) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 94564711465004) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434569) (lf 882787999464062998) (lf 62127843434569) (lf 62127843434569)) (node (lf 7583965233) (lf 7453376409769309945894) (lf 7583965233) (lf 7583965233))) (node (node (lf 95118293082253) (lf 85767007469592) (lf 95118293082253) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 14630469718) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865737) (lf 891820487486259268) (lf 66526426865737) (lf 66526426865737)) (lf 140204243271870)) (node (node (lf 954848892909928580) (lf 1117021358502264856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732417495893667069982) (lf 9371954901322555981888) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315920) (lf 8781559983183671934988) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293511)) (node (node (lf 10805829783) (lf 704552) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 1144034160576069722) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778593321) (lf 7674566195271317061658) (lf 6778593321) (lf 6778593321)) (lf 3424633))) (node (node (node (lf 1597603) (lf 1144019866924613643) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 123157516910646) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429430928) (lf 101165808287776) (lf 131956429430928) (lf 131956429430928)) (node (lf 2007267) (lf 999903583229689918) (lf 2007267) (lf 2007267))) (node (node (lf 1302663) (lf 1008900880973791256) (lf 1302663) (lf 1302663)) (node (lf 1080969475564863632) (lf 128657893703776) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558297154224275482) (lf 5903624713299868942348) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211535)) (node (node (lf 48930482233367) (lf 105563585773596) (lf 48930482233367) (lf 48930482233367)) (node (lf 17114325167) (lf 136347495612488) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714698912) (lf 7969732111551181389844) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424597)) (node (node (lf 87046200935750735069642768) (lf 5100863528) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852101) (lf 134701181370404) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307900137643) (lf 6494001599448057430048) (lf 130307900137643) (lf 130307900137643)) (lf 116557292929048))) (node (node (node (lf 13221798021) (lf 123151745466379) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 136352327729216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 1071946880395362340) (lf 119311307530437) (lf 119311307530437)) (lf 8523800679)) (node (node (lf 11879456909) (lf 1080969471201902616) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 100060658991158) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 6051225687487578062860) (lf 14832853205) (lf 14832853205)) (lf 3244321)) (node (node (lf 18143888236557) (lf 8486367050803601473564) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272032) (lf 136347495612492) (lf 106115624272032) (lf 106115624272032)) (node (lf 7449927751) (lf 8191291198819703324692) (lf 7449927751) (lf 7449927751)) (lf 3375457)) (node (node (lf 2617548835) (lf 1144034160575987752) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173196812426) (lf 1103500667370799146) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826572574823) (lf 8781587015776552484896) (lf 69826572574823) (lf 69826572574823)) (lf 9060401192))) (node (node (node (lf 1138699) (lf 1080987064931844192) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 15033172044) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 882802293115224112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1121531563521802424)) (node (node (lf 14161191059) (lf 1117009263874179096) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 9371999931821271629878) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195679) (lf 8191102043237306908684) (lf 123710025195679) (lf 123710025195679)) (lf 3309873)) (node (node (lf 720662262378037388) (lf 8855446047466539712540) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 9150593983432754987092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 7305703369191469744150) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506539)) (node (node (lf 11074289796) (lf 105564659515436) (lf 11074289796) (lf 11074289796)) (node (lf 6375989323) (lf 720657313366802452) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485287) (lf 8191246171619522560036) (lf 140203773485287) (lf 140203773485287)) (lf 14630469643)))) (node (node (node (node (lf 1204357) (lf 1080963973643681803) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 954857684774584364) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192777) (lf 972859992011636758) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 8781559997477323096102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 774704907479523466) (lf 1035913683047514136) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 106114751783085) (lf 15704342614) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287234073) (lf 999906878543347780) (lf 53332287234073) (lf 53332287234073)) (lf 3260675)) (node (node (lf 47830836387863) (lf 864776894657396764) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575607) (lf 6711509064) (lf 12953575607) (lf 12953575607)) (node (lf 123710025212121) (lf 7305586274501646270484) (lf 123710025212121) (lf 123710025212121)) (lf 3375437)) (node (node (lf 12819095707) (lf 15435874344) (lf 12819095707) (lf 12819095707)) (node (lf 127007486173379) (lf 1053965465221365856) (lf 127007486173379) (lf 127007486173379)) (node (lf 8120770601) (lf 8191120065332397817882) (lf 8120770601) (lf 8120770601)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 136348502523976) (lf 2483134469) (lf 2483134469)) (node (lf 3020251149) (lf 131953610063926) (lf 3020251149) (lf 3020251149)) (node (lf 6107619411) (lf 972865489569775648) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 999907981276201030) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 622616) (lf 1695903) (lf 1695903)) (node (lf 1499315) (lf 15435874404) (lf 1499315) (lf 1499315)) (node (lf 122610379350171) (lf 6493920523659648335884) (lf 122610379350171) (lf 122610379350171)) (lf 3277077)) (node (node (lf 10404098780955983101962) (lf 10469687324) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9371810785588483047582) (lf 123152013983816) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913040483) (lf 7969786154746709934100) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 123708011454623) (lf 5771984936) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663051) (lf 1103463281961631756) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 7674638256163890004000) (lf 129207851638955) (lf 129207851638955)) (lf 9060515864))) (node (node (node (lf 319495) (lf 131950455947350) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 704584) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237781) (lf 882796795557085222) (lf 121510599237781) (lf 121510599237781)) (lf 7986667575)) (node (node (lf 14026940553) (lf 5771952152) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841239) (lf 1035927976699068470) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832803997) (lf 7453178237092054122508) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 2214830101) (lf 1008892084880998428) (lf 2214830101) (lf 2214830101)) (node (lf 4765294659) (lf 131948912345164) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 7674566193072293806102) (lf 131407143526599) (lf 131407143526599)) (lf 3490145)) (node (node (lf 11476967587) (lf 1080987063388209192) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 720652915320291340) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361578709332567638062) (lf 7969759141945038684196) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 131948911853575))) (node (node (node (lf 614411) (lf 1144037459110920203) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 16107044940) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603593) (lf 999895883427070000) (lf 48934106603593) (lf 48934106603593)) (lf 1941725)) (node (node (lf 12013756563) (lf 136347495612440) (lf 12013756563) (lf 12013756563)) (node (lf 12013887643) (lf 105559827742784) (lf 12013887643) (lf 12013887643)) (node (lf 140202699612319) (lf 7969759128750899150860) (lf 140202699612319) (lf 140202699612319)) (lf 3162431)) (node (node (lf 990879889489035404) (lf 8855473069064303984668) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042054213) (lf 1117012562409111638) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040425) (lf 972878684648833046) (lf 6913040425) (lf 6913040425)) (lf 3260783)) (node (node (lf 56628003282983) (lf 11543429164) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027448523) (lf 101165002981396) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452495) (lf 8781650068370359042084) (lf 140203773452495) (lf 140203773452495)) (lf 15704580202)))) (node (node (node (node (lf 1204359) (lf 954868679756480523) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 1053936877918928940) (lf 11611234467) (lf 11611234467)) (node (lf 101553901350691461298454544) (lf 747682209665957914) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124760752) (lf 7969786166841337839658) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1187979) (lf 327704) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 123159932829786) (lf 132504104607917) (lf 132504104607917)) (node (lf 15034163412) (lf 999907978054975558) (lf 15034163412) (lf 15034163412)) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 1008892084880736284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372719) (lf 116554004594760) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179297) (lf 7305604288900155785236) (lf 123710025179297) (lf 123710025179297)) (lf 3178833)) (node (node (lf 14966841503) (lf 17046683688) (lf 14966841503) (lf 14966841503)) (node (lf 126457663250566) (lf 9372063005305799114848) (lf 126457663250566) (lf 126457663250566)) (node (lf 58830516477995) (lf 7674701303260138422298) (lf 58830516477995) (lf 58830516477995)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 6711509003) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 12885524544) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 792723703497883684) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 1071975470918910040) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 15435874328) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 17046683748) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 7305577262904345001996) (lf 122610245066907) (lf 122610245066907)) (lf 3162395)) (node (node (lf 10537361555) (lf 128653330300956) (lf 10537361555) (lf 10537361555)) (node (lf 4362477601) (lf 126450683117640) (lf 4362477601) (lf 4362477601)) (node (lf 15504007363) (lf 7305793440084505690132) (lf 15504007363) (lf 15504007363)) (lf 3359067)) (node (node (lf 123708011454609) (lf 136347495530536) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291179273090748661770) (lf 1103486373316771876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 972878685319921696) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 94567328481320))) (node (node (node (lf 1368199) (lf 1008926169741606923) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 15435874376) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 972868788104658982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 131948912115736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651925142) (lf 1116992771199778870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 6493974566855176880140) (lf 69825498701915) (lf 69825498701915)) (lf 3326247)) (node (node (lf 88521223397517) (lf 1008892084881031196) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 1144046255204073548) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 8191093041535610290198) (lf 135805726941351) (lf 135805726941351)) (lf 3391845)) (node (node (lf 12013854883) (lf 136347495727144) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 792710509358350348) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735787) (lf 972878685588357156) (lf 140203907735787) (lf 140203907735787)) (lf 12885426187))) (node (node (node (lf 1663115) (lf 1053968765970890854) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 119860995244116) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 114361558433872) (lf 66526963769431) (lf 66526963769431)) (lf 1720444884563640414)) (node (node (lf 46731190542357) (lf 1144034160575987736) (lf 46731190542357) (lf 46731190542357)) (node (lf 11946770586) (lf 954868679890862144) (lf 11946770586) (lf 11946770586)) (node (lf 9371954918371161129118) (lf 7969786150348663422988) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326271)) (node (node (lf 6375612447) (lf 94563100622888) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 126450683117654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121016393) (lf 8781587010278994346006) (lf 8121016393) (lf 8121016393)) (lf 3482023)) (node (node (lf 127005875298467) (lf 126455380754476) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 972858892500008980) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 882806693175001126) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 16643981319))))) (node (node (node (node (node (lf 548871) (lf 100060658843659) (lf 548871) (lf 548871)) (node (lf 1035927981531652230) (lf 7822239236948668891180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 765694409152217110) (lf 16040845519) (lf 16040845519)) (node (lf 7584211025) (lf 999900283486847014) (lf 7584211025) (lf 7584211025))) (node (node (lf 81000834017446539126980612) (lf 85764591550488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 131955623329876) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287332425) (lf 891817188951375934) (lf 53332287332425) (lf 53332287332425)) (lf 140204310257855)) (node (node (lf 954848892909928580) (lf 131948912345112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 1008911876358930496) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 8191246158425383026700) (lf 53332690018337) (lf 53332690018337)) (lf 3162439)) (node (node (lf 6375596055) (lf 589864) (lf 6375596055) (lf 6375596055)) (node (lf 116561454579844) (lf 1144050653250650198) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584129065) (lf 7231844337501482516506) (lf 7584129065) (lf 7584129065)) (lf 3252619))) (node (node (node (lf 1597579) (lf 1035933476472012864) (lf 1597579) (lf 1597579)) (node (lf 15771984035) (lf 116560447045686) (lf 15771984035) (lf 15771984035)) (node (lf 131955422773392) (lf 738678308946083872) (lf 131955422773392) (lf 131955422773392)) (node (lf 679987) (lf 7674737344151785357360) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 136347495235608) (lf 1302667) (lf 1302667)) (node (lf 1080961229026328720) (lf 139652607492186) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1794139) (lf 999917873659625560) (lf 1794139) (lf 1794139)) (lf 3260685)) (node (node (lf 819742003734659206) (lf 774704902915325980) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 123151745466440) (lf 12819292335) (lf 12819292335)) (node (lf 123709622460577) (lf 7305631310497920057364) (lf 123709622460577) (lf 123709622460577)) (lf 3342673)) (node (node (lf 35736342700049) (lf 954868679756480552) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933703852103) (lf 9150666050922397696102) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355938164155175485482) (lf 7969732118148251156512) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 9060024344))) (node (node (node (lf 13221601413) (lf 116557292945492) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 12885721152) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522515988) (lf 936838891574001700) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523817079) (lf 8781650087062056714310) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436219409) (lf 105558888153112) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 139653681234026) (lf 101717107957911) (lf 101717107957911)) (node (lf 990912328639266970) (lf 5903633720499123699724) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440925)) (node (node (lf 8043492070650799079562) (lf 864776895194464284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288670369) (lf 1144046255204073544) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778560549) (lf 7969885233938512265236) (lf 6778560549) (lf 6778560549)) (lf 3162463)) (node (node (lf 1008911880453079184) (lf 6711590952) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 981897982089117834) (lf 134702523793446) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302050988) (lf 7674755349754201849888) (lf 131957302050988) (lf 131957302050988)) (lf 100064618266664))) (node (node (node (lf 9195012228) (lf 123154362826848) (lf 9195012228) (lf 9195012228)) (node (lf 4228243495) (lf 14227767372) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 891806193835098154) (lf 52232775720983) (lf 52232775720983)) (lf 136905775325369)) (node (node (lf 10134659219) (lf 116554004594712) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 8855473083357955145782) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658223678075989245982) (lf 7231862344203410636812) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3178801)) (node (node (lf 121506840682645) (lf 9371927859933582409756) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 1117009263874195540) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 7969741119849947774998) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391851)) (node (node (lf 94569074278532) (lf 1144042956669141032) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 936825697434468364) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 8191237164420267802660) (lf 132507192058031) (lf 132507192058031)) (lf 14227767307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906378532012043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1053936877918847020) (lf 3288670247) (lf 3288670247)) (node (lf 53331750395977) (lf 891795198718820374) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 7674737338654227218470) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95118293049477) (lf 85767678558232) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494582086001678942224) (lf 15033172054) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972287513) (lf 909834885995774020) (lf 48933972287513) (lf 48933972287513)) (lf 140204243140798)) (node (node (lf 116558702747780) (lf 1144042956669141016) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732696719620923834398) (lf 116553870311496) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1585320401457315872) (lf 8781650055176219508748) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162443)) (node (node (lf 12819112095) (lf 14630469672) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 9150639022727563657306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098313) (lf 828753601236353050) (lf 8121098313) (lf 8121098313)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 9060401224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 12214632502) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 882793497022201888) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 909834889216999492) (lf 2007251) (lf 2007251))) (node (node (lf 1433735) (lf 12214255640) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 6051198665889813790732) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244303)) (node (node (lf 48930482233365) (lf 10469572636) (lf 48930482233365) (lf 48930482233365)) (node (lf 17114325151) (lf 1008926169741606984) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976446263456) (lf 8781388850795878055956) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473749)) (node (node (lf 87046201075363972919820304) (lf 6711476264) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436416069) (lf 16443179144) (lf 5436416069) (lf 5436416069)) (node (lf 131407411962059) (lf 828753601639006240) (lf 131407411962059) (lf 131407411962059)) (lf 9060401176))) (node (node (node (lf 7231862348606289805445) (lf 126452897726550) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062946280693907620) (lf 139650862661696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 765703205245239334) (lf 119311307530389) (lf 119311307530389)) (lf 8523800663)) (node (node (lf 14026940557) (lf 1144019866924613656) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 954863182198407222) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 6272586616372495335436) (lf 14832853149) (lf 14832853149)) (lf 3277089)) (node (node (lf 15944730714125) (lf 8855301932278463594524) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624206496) (lf 139646433149004) (lf 106115624206496) (lf 106115624206496)) (node (lf 7449927719) (lf 8191327227616722354196) (lf 7449927719) (lf 7449927719)) (lf 3408225)) (node (node (lf 2885984291) (lf 123152013983784) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 134704671424600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 8191327234213792120864) (lf 69826438324327) (lf 69826438324327)) (lf 123154362794024))) (node (node (node (lf 106507) (lf 1080987063388209163) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 819276) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 891809492369981488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905573990584)) (node (node (lf 10403111059) (lf 119852807929880) (lf 10403111059) (lf 10403111059)) (node (lf 12819259563) (lf 9372062982216054931510) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862863) (lf 7010528436916257636364) (lf 140202833862863) (lf 140202833862863)) (lf 3326257)) (node (node (lf 990879889489084564) (lf 9371954881531346681884) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021443) (lf 1117009263874310228) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584145509) (lf 7674638250666331865110) (lf 7584145509) (lf 7584145509)) (lf 3539307)) (node (node (lf 94569074278532) (lf 11543314476) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 738671711876317204) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 8191264186018032074788) (lf 131407411994831) (lf 131407411994831)) (lf 819211)))) (node (node (node (node (lf 1335429) (lf 105562176553024) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 8634031084182186917932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 999881589775908886) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124990160) (lf 8781587019075087368230) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 774704907278172292) (lf 1053928081825431576) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132503030849709) (lf 16107044950) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769369) (lf 909835985507401798) (lf 66526963769369) (lf 66526963769369)) (lf 3318163)) (node (node (lf 47832447000599) (lf 85766739132444) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575599) (lf 126450682921032) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212113) (lf 7969669061156398088212) (lf 123710025212113) (lf 123710025212113)) (lf 3391821)) (node (node (lf 14966579355) (lf 15704342568) (lf 14966579355) (lf 14966579355)) (node (lf 113263053914246) (lf 1144037459110953056) (lf 113263053914246) (lf 113263053914246)) (node (lf 1925227) (lf 7453277323980437848090) (lf 1925227) (lf 1925227)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 136348770959432) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 136351656640566) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 999887087334047776) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 972888582535184458) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 704536) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 15704342628) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 828743704692031500) (lf 121510733439179) (lf 121510733439179)) (lf 3227927)) (node (node (lf 85232590831888008332066826) (lf 123155772080156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 1035951066443415624) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 882806691967041556) (lf 7181475939) (lf 7181475939)) (lf 3408215)) (node (node (lf 106113677893777) (lf 123151745384488) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979623499) (lf 1103472078054785036) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690250) (lf 7969786161343779700768) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 126453166161944))) (node (node (node (lf 581639) (lf 131948912230411) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 14630469704) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 891803994811842598) (lf 119311307415701) (lf 119311307415701)) (lf 17114800375)) (node (node (lf 11879587985) (lf 123151745351704) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 8634031089679745056822) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008927827197329564) (lf 7674539165976971395084) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3227943)) (node (node (lf 1946329101) (lf 85768618442780) (lf 1946329101) (lf 1946329101)) (node (lf 5033730115) (lf 136347495727180) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 7010501420816051503126) (lf 131407143526567) (lf 131407143526567)) (lf 3514795)) (node (node (lf 12013838499) (lf 1144037459110920232) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 738667313829806092) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332299202606) (lf 7305703376888051138596) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 131948911853579))) (node (node (node (lf 1155211) (lf 126453166162020) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 16643981388) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 107764488667204) (lf 66526426882133) (lf 66526426882133)) (lf 16376496348)) (node (node (lf 14161240211) (lf 139646433148952) (lf 14161240211) (lf 14161240211)) (node (lf 12752142506) (lf 1053947873035092032) (lf 12752142506) (lf 12752142506)) (node (lf 1144037465621479630) (lf 8191120057635816423436) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3244351)) (node (node (lf 2214846491) (lf 9371999917527620468764) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 123152013983830) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121098343) (lf 999900282413105174) (lf 8121098343) (lf 8121098343)) (lf 3285391)) (node (node (lf 56628540153895) (lf 119858310889516) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448519) (lf 882786899952435220) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452463) (lf 828755801064947750) (lf 140203773452463) (lf 140203773452463)) (lf 15704342539)))) (node (node (node (node (lf 1335431) (lf 105562176667712) (lf 1335431) (lf 1335431)) (node (lf 129204227498147) (lf 1116987273641754668) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353743) (lf 101165405634586) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506990543024) (lf 972878685991010346) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1187975) (lf 105557411561496) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 14630551642) (lf 132503030833297) (lf 132503030833297)) (node (lf 136354476007636) (lf 1071965572093034566) (lf 136354476007636) (lf 136354476007636)) (lf 3514795)) (node (node (lf 819742003734659206) (lf 85768618180636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372703) (lf 1008922871206674504) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025113761) (lf 7674539170375017906196) (lf 123710025113761) (lf 123710025113761)) (lf 3211601)) (node (node (lf 1318945) (lf 100060390408232) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 1080990361923141732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098570) (lf 7674755346455666966554) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 128649974611979) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 116561118134336) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 101166076723236) (lf 14698569875) (lf 14698569875)) (node (lf 1108019663920054450) (lf 8191246189211708604484) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473613) (lf 15704342552) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 128658296356966) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 120407060603027) (lf 131951865233436) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047604256) (lf 136347495727176) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 7453367392674450538516) (lf 15504007331) (lf 15504007331)) (lf 3391835)) (node (node (lf 864779649745649808) (lf 1008922871206674472) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 120410416439491) (lf 1103489671851704356) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071985919098699946) (lf 7305793446681575456800) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 327687))) (node (node (node (lf 1630343) (lf 1053962166686400523) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 15704342600) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 999890385868931110) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783927)) (node (node (lf 1543675923) (lf 136347495497752) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1144014369366655030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 7231844329804901122060) (lf 69825498701911) (lf 69825498701911)) (lf 3195179)) (node (node (lf 121506840682651) (lf 1080949679992700956) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161584323) (lf 1144050653250650188) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 828753600967917590) (lf 131407143297191) (lf 131407143297191)) (lf 3424613)) (node (node (lf 15235080355) (lf 139646433263656) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920055308) (lf 101164466110476) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192090831) (lf 7674701308757696561188) (lf 132507192090831) (lf 132507192090831)) (lf 1105992))) (node (node (node (lf 1155085) (lf 1080990363735162982) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 123159530176596) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348761) (lf 118759604944984) (lf 53332287348761) (lf 53332287348761)) (lf 1720444884563640382)) (node (node (lf 10182728842672787832836) (lf 123152013983768) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 104465551409306) (lf 954868680830386240) (lf 104465551409306) (lf 104465551409306)) (node (lf 1144037465621381278) (lf 7453340366678639755276) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3350935)) (node (node (lf 2080595991) (lf 954857684640038952) (lf 2080595991) (lf 2080595991)) (node (lf 14228693186) (lf 139646433263702) (lf 14228693186) (lf 14228693186)) (node (lf 8121016361) (lf 8191327228716233981974) (lf 8121016361) (lf 8121016361)) (lf 3359091)) (node (node (lf 127005875364007) (lf 128654404042796) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 999880490264281108) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762365821102) (lf 891813892429758502) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 16644104312))))))
set_option maxRecDepth 524288 in
private def p25386 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9c78d477b84ba3c720c0c26703011de626a8e8e8eef0124743406580be01923b8c05f1e791dae1308ee6826b01c409a408780de021a10bc073042d04de03881368723015c1c8408380de020a1dec07507790e3e02b838e8727015c1c941fb80aa07ea0fcc05503f10476029811c8237014c08d43bb80ea0eea042c06f010902260378088843301cc10c475f8f1e1e0a39cc78f0e711d5e3c7875e8e2f1e5c38b46ab8f261aaa387c7930ee11c0e3c9870e8e031c0c38046e58e061b9235dc7030d751d563ab87548e8b1d5c3a247318eae1cc238dc7570e351d963be876a8e331df438c47618efa1d8234cc79b0d311d2e3cd87648dff1bfc3bd47278dfe1c9a159c74b05651c163a587788d9f1ddc36746f18f2a1c12314c7850c511a663bf862885671bc4159400f8d32003a34ac695001d3c1e02e8f069d4301ec7504e9b80f63a6a731c05f1cc50f1e03e83c6812f01dc04b409380ee024a100c05d04010f2603e83c8879b01f41e6420980ba0822102c05d0409080e02e8202840f0174103422980f608a222ec64308b9049602d8124824f016c093409580ee0252091c05b0245048602d812088c7190c231445f8c86117a22dc64308b5118632184608cd71904335466d8c8219b272bc0791cad051e03c81468737017c1cd439d80be0e727aac6590cd139fe1b18e7e9c9f01747274f538a8200ba7a8c5c10c3d024603b80909e9f0974061833b05193d360c8851d03810e7e02f839e8f0f170c12846fb8bba1a4237bc74b0df51b5e36b87870ded1c4e37f87128d7b1e4c35e4f4b80f2065c79d4f49831a02e27a3c2790c053d16201856c9d9f00ec02c8ece9e8700fc3a34f41868e0b9279fc03f1ce501a605080ad00d13cf606d83f701713cee06d8f3987f202e2030c01f002e018279bc0d31e6b0164034406b808201aa35ac7770d693cce30584188e231e543884f3180f609b405c43cb80fa0f2a797c29f01713cb606b81c09e57033479343cf80fa0f3a793c05d04de02e20c0c18100e23c9a794c33b128d3c9e07182bf0dd93c9605282aa8d671c7420c409b8d66026a791c67b06253c8622b84a48d571aac04d41f183e207e23c0c7970f0218a278fc04902093c7619d82929e37142420e4edd8cf60c4237cc7770df11b0635b86c08d27003c04d8edd0d251b863a586e09e33016c0cd81209e2f07541284f1583aa079a356c6ad013539b604d841d1cda1aaa76fc1d31dbd3c4e33182ea823f016c0cc811e9e2310d426d84ac9e1f136c5cb4f0d8866111210ac07304293c2e14e81e69e131c9c37f86a88d371a6c3934f0784de0802782c42d0a1d3c0e3ce873f8f2e1cfa3c6c78f0f191ac6358809a8e771cec3ab87a28e571e5c3954f0183760d3a77fc64f09be1a023ccc79b0f323b2277ec0131d213bee1fd80b89dab016c0cc8ed48dbf085c04d8edd0dbd3be601f8e909def016406a80689deb1e1c36b406780b200f403346ed80a6026c376811c9de700f43a346a58f2a1a92778ced3051d3b9e039805503a23b9c10b8eef8daa3bb63ca86de9dd706ec1a84ee980aa3b9a34dc09b0d361aca357c6af01351c2e3c3870a9dcf07440fc4ee5807e39c2374c6a50f2a1ba2771c07d1dc30fd405c46b78f0e1ada376c6b70f0e1aba34bc6970dd93b7e13d805d05920802361c7770d851afe3ca86be8e0f1e4c3834edd8f2a1ab276dc0a105451b6e34b86da9db3167c76bc79d0ecf1e5c3b34ed58596047a0f8c6db01361a5c35841e983d2005c0f84ed381361b9c3c986aa9da301040314ecf81920192766c5e30d19077e0ee81df0c7d1a7e39886650d3e1e42350c6a10f313b2e0d1850e9d93191c34046a18d421e2433246538ca60e342364ec7816e13fa762c65b0c820b8c33646698c8219a2761ce81005d3b06396844683d701140f54ebf8ca21a0275ec50d0e561e5c3a74ebb8866111a3c1c7830c511cb63c7872c9d73195c3464eb789de3a9275ac48318293ace1a0861c8e7b1ca4379c79b0e791a760dd853085831a7437982c09d6312b431487410f1e1e0a757c46d1d5b1ca439ac79b0e693aae17c82fb057208a2754cea30c7d3a9e1a78ea585420a6405c4ea3805200ac2a24ea183c209e41144e9f8caa11fc74ec11708dd3a6e13a8228885b1e343c787508847108c052842c9d3310c42224e97802a00ac1c04e9585f20bf403d81d504ee08a2749c31b05f13a3e2688e8e9d2301640334e8f838607040c7834a9d1b03ac0824e6986c639a2745c07d07fa0d8c1e74e899d12328c1d48c9a9d130ecc1d58c989d0f041401481ec8da71b4c3c986e68deb1e4c37a4e85814a02d40e0439780be0e5a741c0ab016200ba740c1d703b218fa73fc05f07fa0e5a73ec65709ed39ee30b861f04e639e620380b89cef064427c474781a239c20e4c7930e8d070e0e480a1038519be320866e9ceb190432b866c9ce7016406980649ce301640324e6f8e0e39b63c9871c9cd709cc3004e6980fa0ff41e34e678a4a19da732c5170ced13ee03e835d1cc913de27d80b509ed0e6602c83f70731018e02c80d500c539961fa83c69cc70fdc1cb4e618c96125c332475d8f2e1d7272fc3b70961397633f8e5b8f1239663cd87989caf03dc0a34e558c7218d42b4856304fa0802729c64b0cc9394621c843b005d393e0ed82750411393626d84350955) (q (ReplayFast.packedGroup 6 0x83c61550f186360d3a877c4cf0ced43b602c8c32a1d70164623805d00b2083462d47c78cae19aa3d3c7a70f9a045c3e350e98162027c21250e78e6a1d32872c0170401438e2d985b50ac5438615a82f8a1bf064c09050dd899e05d286dc35507460e3a86cc1cd04d207e286bc4d508b543560208e90a1a710141cf50d1816a02940e350cf8bde14ec2b150cd86ba0f1a865c65f0d1942760ef82009e4706241358f228ed705fc071811c8dc7014c0c386b085170d0c17b428986d618fa142c09f013a0d74025802e842f01d42cd81d1042e07c40fc876b0dba0a2437f85d2842f0a1410b86e31dda1bfc356828b0ba50a161438285213a174a864c4010b5e0dac1e450c79fae42da862c7650e85430e09082e0a18322ec49c80fd150142fe32b8668a17b178c85dc65d0d1542e632d8668a16f134c29650b58cbe0c843475035831e4122311c4dd206a1894311859f1dae19f281ac4dd206a42c2859c67502e205bc02180928ec71c6c3b150b189ba12aa857c047012d3dbe03e807b1edd3b3632e8ecca15b03ec22350ab80fa01e426784c4a15319643354f818b823e02398c3770c5318a43988444a14f01dc011801300f242960858172a14716f42df85c10c0142662659098a14301dc009807b004a422a84fc07700f60a74844509780ee01e484b509d8e0a1ac284dcd23029a32ba84cc07d00f213ac262509789a606ec0b85095876e12aa847c07d00f2133484750938caa045c23c80fd08de3ab42235091876e16923c1c0770046004c03c878302d9423e21b84c6a11b19d40b8508b83da094a844c5c504a1421e009802503d93e0603e807b1f010b06160879ea10b1374256508382a6052c66b50818ebe1e7a83fc27503b6080a83ec0470125078631f81e105f941ee726847d09b641e639f874f0a1d41de03982590d6141d60e98202a0e7147427f507181ae0d1c15145078a0e142c652506f808641b6066823f012541ae326867ea0d3035c833c18f0171419606b9063832202e2830c4050739417e1368229054e17042db47998f321e2282ec4330959416e29b8548a0b3412405c807905f9415e1e983d11975415678184aca0a70b943365051880a1a2a827c4a907754136024810a826b05fc0718134a09709c4151504980f609dc05c504784f60802822c04d03d9410e026802e839f073c11982148daf14f4330863e83f7098c0e882bf03f61b5c188504187e215341c846e98dd20a3a81fc0b7014a0184101503d8c160a4a81dc19301de049a807c3fd201d40e62d09037860e084c17b50358e8a1e8c3a187650b96167c310c6210cf940ce1788f7aa06309240668092855b19d40b7851d09850a9615680a3054940be18a82b505ed2b26564902d1336161c55d502d8b22160c4c94ac9959240ae4cc858b1571409e8138350a053396433e50279ee614c2812c43108e6111a80fc431203d408e23984df1dfe408628787550f45407e2398eff088e4076396879e821f134422d4109821e0054084501b84ee0cd280cc4e90791405e21b845aa02b126c80250138b8219da808c0cf0851403e1b1839ea01b18d4334500b8b8619da1c4c74b07b90dfe1bf8019071140260268388a00f1c641ee5005899a10dc22e5003886e1182800c14102e53ffe38b874e9ffb1d2c2d14ffb8e5a11127fcc7650b493fde11082fc8b47172c2d14ff58c6219da7f9c1bb06991d2e3a587149fe31d3c2864fef89ba12ba760c07100ea12c42198ec10e813fb6378871e9fd71e2c3324fe9899e3f9e0a084c29fcb06a42894fe3886e13027f0c63509813cbe14b8f2e9fbf18ac33b4fdd8bd617a405c8fd71fb710842964fd98bd602e27ebc1b9036602e27eac29d069d3f4e11085b89fa3088417b4fcf8e321d0a7e6c29d0c3507560ea82289f9701d403783da9f9301d40398fba87b7104c1ed4fc78d0e0be27e2cf111f871d047e0c78d0cc93efe18d868c9f7b0fe421080b89f7714dc2d244b1886612c2004c0550e1a1c2c36d86af001207e27dcc07507de1aaa7dbc077019602e27dac35b072d3ece02380909f6301240f64f398322036479c4faf8a7616da7d6c4d302e93eae01d80909f5309cc3098fa787f617f27d2c4bd1cad3e8e29d85fe9f43181c2a685d29ecb020c7b281ac9f3f034c0354f9d86b63d727cdc2a7016e109a7ccc5210ced3d4e2a18f529f2f190c33b4f9580ee05ca7c9c4d50ced3e46767816c85a30b1c1688f8f86ce0d9431f4f8d8bd21a2a7c5c3e70d553e261ad8e629f0f01140494f85802a39c27c1c5c11f0317742dd4f4980b63d227bfc6150ced3df605b84249ccf035c21284270c2a399a7bdc3351ef30ad417e4f77855617141294f75863202e27b9c271033a3cea7b8c19d1cf13dbe29d85bc9edb142c20b4f6b8bbe02e27b4c04d07013d9e090802b072d3d9635286ca9ec707e400683909cf309fc73c4f6188060e727afc53b0ad13d7620183969eb70f5c0424f59805a07b27abc50b03593cf61fb84249e3b00b41c14f1b8c8219da359c6ab0d651ad635a86949dcf092c33b4e8f9d0207ba743c35507211e6e344827f06691e5e07181770d461af409a4795819e024a3c9c0d903810d860b4867686bf0d841af863e8307060c355478f807a39c23c2c7550a191e0e085877f89aa05c216fc0d908490b6616c863705bd07c602a81f08efb) (ReplayFast.packedGroup 6 0x17c02c8c5700b6303c056809f1e9a06fc0e08c9d068e0d0c293818718de321c64c825b018e0afc1f387a50dd9116602c805f00b6303c09587ae842f116410b41078936306c08344598856016402f805b181e007407d8459186204a428b87b50f72126c3d6805f00b2008400887ab07020dc4646451780b2017c02d8c0f1936119c2408475193a1ee43d685170cd218d422e445980b2017c02d8c0f0a3e149c64e8467193510ae02c805f003a31e402c805f00b6303c056809f1916326c251833f21d232642158c31038e0b8c3d3442b825214243d8401d803a43a410bc7c9020f017c02c80518ad6041c646401d8f92116402f8059003a01446468c310a4e041e1d78c9880a301641d28c2f0a4e15aa00ec69b0f921164215805f00b2211c00e810700a23232057c84b17c5014602c805f075e32640be8677015e017c02c8051003e3c8430a85c10b8a183c3e08c6f0452327c64b825b18ce0fcc2a78216820f11643e4801d0856067c34d84d900be01745d5852d020e126c3e6855108d6213c42c85670b1e183c42a484b8162027c4348426820f1f2402c90eb074a2fda00ec01d0022148426884d3020e212a5d5c8470ced15ae1d4856a9097016487b8bfa908f016400e80110c86042c5d547cd80b601641d28c0c8d371f2402f805d00b2315c1d28c548a0f08dc04344658a4e43a220dc69b083511663e68021003a004422c84d309a20e04283810d08c920be32486648a0f0074008810d00be01645fc83a317ed1166874845888cb01645fe44598f9a10ac5f58bd51cce141c5ea8e6700b2212c41783a708ca0e8c42384591921399e056809f02ce07025eac01d0022134c26881068f9b10ac02f80591cce326c02d8c1508d6017462e8bd518e6083c3e64e678f92017c02c83ab87560ec46464bd580be01645ea8bf917fa0e8c3e48bf697d7017c02c8beb17f12f5602f805917aa31e463f83a30f9231da5eac42b17aa1364733852b21d2017c02c8e889097016c02c8c3519463054284846b1095141e26c805f00b601646188c9b0a0e303c233884a9ccf02c4056809f068e071c7338528a1f307440f841cf84c2073a774c2611dd13c86058809f084d10ae215805f00b221c41d583b10f9232325ffc38318a921c602c805f19361f241d28c9290d300443ca881f8b8a19da3d4c5ed0d1910ae21587a900be0164434851b193a0e9440f8c9490d31ea4438886897ab0074008864302152f4e65083d517cd21c602c83a9074a207c64848698f52017c02c8c99075e323440fc457183510ae5e98bd5067e21c4215857d10d110ae05880ad013e017c02c884b103e13fc380842b1d111ea63d4805900be2fe23d4c05917fe1ea419f8c8b09462ff23d4c05900b62fa47908bed21f22ff428d87a917f543e6096902988d21eba790c51d0a3e2fae5fe83a717f52f5602c850317aa2fac8748bfa97d7140c5ea805f00b22fac8748c988f6b16243da4beba1d22f5419f80591e422fac6514f2180b22f5419f8f210ad70e9464845678ad618cc2b34d89815a027c0e34d8382f232a2670c1791b05306e01080110709305e60b8d89029e338260bc1530296334a5eac33f17aa2fae24984950f712f5602f8bd500b22f4c64d47018cba1c025eac3a1074e01643e48c9317a70cfc25148318cee1f0605880210f81209e1ac83ba900b133433b47cf8f9e2fb45e8814d17d51f3e3e78bd5029e306a3e7c15302962f4a3e4c02100220e0a3e0c5c107911ea602f805907522fe219fc7df015a40a404f87a9038e0cfc058805f00ba016c4188c1709fe209c3e087cf022e20143e485690ad618ec34482e08f9f017c02d80590752303a3e4c0ad013e071c3e490f90f9e209a87cc0ad013e071c41381a90b0221a2413c05f00b20ea461847c98f92160441347a9867e43e43d450fb853a0d4287cc7b1081e1eaa87bc05f00b22fe41d08bf6a05340a487ac65b05c619aa814c33f0fbe0ea43d3c05f00ba0164008801f18ae1e9c71ac20d1c3707b462147a780b2017c02d87a7181d20c602f805907523272417c83108e6121c4174831906211d4425480b841631ca19fc80b067e305c3344d77981204ac5f94c8b991635dc4258495105d35de23f84831061322e3d887a908f61eba60bc0b1015a386a405c33f1016207e02f805b00b2329c60b84691939202e19f8d7700b2212c71a8ca71016207c3d780ad013e01640d481c7186d202e02d8059182e0b8c3d7880b025a322c1a18c369f4715a47d1856a9c6b017402c8c5e9aef0cfc814805b00be017471d8e351aee381c234866d0cb2196c427880b03ee1f32814c0b1015a19b470dc65709fd0cfe19f90291c35302e0948c0aa1db304c0948bfaa1d70074008810aa05302c405684fe9c3701648748ca49917016c02c8c17057e322a3e7c7cf03521f22709d0291c26153470d50298aa2153c7234867a0521d32412c6810f0b1e143d1480d8b8a1862402c80d0352201240bd0e71d3d1f0642581a9103d1c0602f805d0bc615aa19fc7c708e20cfc171870121d2016c02c87a718251c06008801f21d207b4875433f8f820cfc38088170f5216343da48178352219a19fc0ad013e071c05890ed0856219c19f8701902e1634412433fa1da14443ac8701067d219e418858d10cd0cfe02e80591852083c615833f0c260c1c75c50f39852))) (q (ReplayFast.packedGroup 6 0x453c5378a81157a189455d8f1b09962aa48ad8ab5221b196489490f508024324100910ca2b72adc10985cf0b4e19343b287a10cfa137c5484625957a2adc10983b50c8e296c24683710c4945662b89136a2470cac87bc65f0d1d3fee109914d076a43dc7fd8f1b099643a487e8fbb0ed21cb48ac9123220145668ad8303147a4564520515b926224d48acc3771d313fee1da914d042643dc89990e922b20c0c51e8a471ff629028acc931127224d47fdc3771f7610c423b8ffaa2af11240ab83dca2ab0ad436b51538b16244a8a8cab70b16265a8a7c36307fa0f228a6c4cf22170504885514b8c6e0bf23fdc7fb0d1d452615a832905ed15f62ca857d13b123fe0d281a111fd394603e8e5108b611741ae8101005d451e2c1858914c145164628e611471306e03e802f020a306a464c8c91295450e249849711b1450605a833496e7137c5b94ff180320d74230883581d20412008c011106923ce39f8ff088e7122c23988f281630084058513f8ca20c2433f4ff995762b2c7fc8ab0a27b00ac1e7c019021502c605883cea27703640b851398c8e12247e19124a26f24ec1818a48a26b0b740c9c19301de051a849c31b212544ce4a08303149944c619a82f8a25f04cc896c31521c13fe67fc9124a2570c1c09982f8a25343d41008566a24f19642b14eb5822e3ad2892c4332161448e86f912188ea2a3a88fc6571f1944760df852c8e7b10cc39e84b0a2372a8c5568ac5158e10cc24490b10e7b1cf422251199fbe3e3288bce591cf14456288874d8de61d32889c01903d93fe629b8ff90e854446200861aa21f02cc0e347998f3219922d3c5390b9e169a886c5691e8d442e261862f0ced44262d185cb0eca1e8433f4155955a24f45428ac7152a407c0aa9022a20f062c05c51059fbe1a3a881c0110fbd44064978303147518967f5872b0ece111431285a49193068c46450ff84f2187287eca47060624e287bc93321d70c0c51f50e9927a0c0c52550df890e11cc52a488b8352222a86dc2790c31424e348868f0cba1e9a83bc2eb069941ce32b868ea0d303a40864ffb9ff61da281ec2790bfd40a62c589849fdb122424588c29fcf01341c14f65817a3d9228bc4010a2d3eae063903c83f706140fd4fa187e23e823d7c0d70f5d1ae603b86b88a0f00d428346238b96188a7adc0c11eb53d3e13890689e4310c48494871832241ca3bec0c50ef91dee061877a8f63133c43846e5899a1b920eec1dd0f6115ae1f1856a88b3065c22c4ea1832e02ba083c033020d3a6e07790de9cf30c2475f479b833a1e6a032c0d300c939b60cb8fa48b6316c475048598122011c42c4e678b8a17046c48e67014a0254049886d00320f32733c5c50b8236241e583c910da006404b4d8990aa2f540494c8b87960f2421b8c1b86ba11825f5c3cb07920da47f34bd5802e00645d8c229016e0f225d5c6750d161a4431a82f3098521c60a084c490db19d4434c1410986217e31e82fc90b3006402190030799215605180a5045200b41e44853880e213e13c80b890970bcc1a7484780ea214c726885e8ff718dc17b47f7837642da372c1410d350a1e0e9820084771b943fd823b050e1f8403a806f0b861fbc3fb87e506e60e247e442878fb20a1c3e1476f9f863932372c07500de17043fb87e50fde3f243b6871b108e0f7211dc06f00e6212c3fd85c50b821f643fb87ef1f921dbc372823b03ca1f0a425c7c30b0e1fba423c3730fc120c619090ca8f9b09bc10347b9805200540f647b5802a00ac1c147b1858a08123d7c34703891eb60e982048f5708b47a747a7880209e42d985fc8f4b101c0ce868909f91c261bb905a8def0c1450146ed89a21172370c0db01ae14ba366c0d305551ae602c80c91cf11a860648faa8d3710dc26145fb8c7e0d7c2fcc53f005d15ae1ab83d10775145e2d983c88967076c74d446581a23cd21bec039075e151c1be445987fe12fc27e442b9226248c0f28938881b0a8c2e282aa8817035c0df81c705460aac1bdc4d3103d0c460e98208842f17e405b85fa842b0974063860d1cd9027e1d683d7006e03041f28355013e436c384870b0de21c841bd848b082d027e1d683d7006e030423c847f06f63fb420b405f88f211fc2428b6c803b3cd474880a500320e5a008c01d00221f243e6401d803a004404f87c900be04a402c856b08ca0e94617405f813e004410a805f094508563e4809f002201642b587af0a3611ac1d28c9480bf017c19f41ad8d4219f20c0c4a709f104760ba8146815f12fc0a340ad842a1b8483b409f803a21c4008812b2051017e23587ae80b70c04147401180be016400e805b176231e460780df042e116464d80ad186204a40bc811b0d6e1b3421580111932148404f80bd015d027e290850300b2017c02d8c0f02f204a45d881ad02a602ba008c50300b2017c02d8c0f02f2037c094811b0d6e1b3404f8011018a06b40a4815301222f8a083c153017a0212056c05f00b2116464d805b181e037c058809f020e02b42128c98815b362419b805900be016c6078343190e061402e8c57068e31bc12d82bf023a1ae437b83110cf2145c06380ad0dda06040378c2302ba2f8a056c05900be2ec405880ad07ce102c1f1840d193a325c43684fd096620c2083c05f00b2116464d852700b6303c08380df0a2e06ec176451780ba) (q (ReplayFast.packedGroup 6 0xf2c1e6840106d60d7458c91270b4e2b1c5518ab7157e2a5452f867f09c20e3471f45a780422eac2d38b1907960f341fa8e8b06d6100489385c5016e00b411483b50b8a19d429484710ed2399c88d87f722da45cc0a8830517aa24ea58cc021175619d42d383cb07ea1284294476994f22af45028aa706ee1da22d3c02107960f341b584011d162c6489385a72149339e382870c8b4f00845d583cd06d60f2c2008e8b1632449c2e280b7005a08a41fa83b519ce392c55085a7220a2972550caa10ae6295a88dc9f70b4e27f2733d1830b4e3906524830113f9339e1e6836b07961004745912715852c6601083b516322adc33f911a96330ed40108bab0b8a399c1e6835d003200b40f78ce71631379e100856c99cf39046738ab114ee280c5528ff909ba0ddc1188de699cf44e4898918914da0ddc0a88fbb046208d4673513993f246244fb4e41a2722aea58cc3b5159629e455e8ab3140a2a9c1bb84890ed310cc22281510e5e3eec3b082310e1119fe1bb8375163119362078e408b4f10cc29c85cf0c9a2f542d387690f3a1d7c8af867e9c972aa45378a9f14b62ad426e840f0b9e392a561cabd158615cc5324bb187ea0f2a2d3c53908661cfc3b3878109622ec42d351858f46463a522d1851489463e2e7864d0cf946362468477164d462e3c08feaa31310cc29b8647224a13743a087430e8a1d7c3b287a3055e3eec81b8ec8a2732a7c89c8aa8a30f0c045015185860227e28c1ca43060227da8bfcf7b1d5545de5028301149d457e18382af05ed44c62c5898e9db318dc8984bb184262ec25f5c62b0c5a158a5d5c02117552ec609982af05f92eae1e583f50802185a010c0210b8a45dc5d589f3060a24ca5d5ced9217a42940108ed922be2ec2436c67510da2fac2008baa976319d48b5917f063619c48be90bd0b8a0ed425b8bb1060229325d8d18117620c040a8892d1f76084c43651818602291a25bc4b7140545fe3e085c500fa1a443fd84010bd6215405c517d8cae41cc88f868b079243241b484c305e218fa8bdc2131f75457e0108ed9060a457a8b8c31b0ff5457e2e2915f140641cc18d871aa2bf171485e84b69db300842e291771db224f649e85c522bd444615a902f062a196c17184b305b53b6601085c522ee0ed476c917322da0ddc0a88fbb046a08c4888415186ee05428b6c3051261422e1808a3c9db300842e29177229e0ed44fd89f1140a45c4491853706ee0af48b6908b14063d5423888a901fa112439787190eca0f642cf84090b923b6430e85670a7e3c1a845c0210b8a422a8bcc4df0cf945de33a850510d945d6182893aa2e70c1449c51718b8a19c44f582b522da19848b7840121920f241b4863ea2df453c2e2856722de12cc817516f8cc2453c2e285630ace0dac0ff83c9014a0fd4151861ca2db17144fd89fd0aea25e28b5c143065e130c31a868ea2d307944c55167816606fa8b1c3011495457618089ee8e671ccc35d8130a20b16344ca410d8cae1a2a010c021021a45748b1910522cb248c180892ca2c7133c88c8bea8ec70f743b18548a2bb008408691050e35429655b8abf0ae6297a5d8ca710ae229ba25bc9fb0ae227f2086c10d10d200845d8892322a62504320914f06023c6c49684b7097240bc17e82fb0c6e18ec18b866b068242747fd86190ad2180a434c4cf10d12ec60108bb122bd0a261b482889a4311dc2448b7697ab14e42e7859e976304348a78021076a2f5469084b905f60bf4183863b056a27b429b83050dee28144f5865117623b662e485cf224e27f2690cbd500423c6c37b4bd5804245725d8ced90cfd27b618289fa8e370c0c4f6450597622f546c4871a821b0434282802117622f546c48933099e1c6e0a090a48a0b00840868157860a27ca086c02104260ed4086914d127a4534498892312720ddc7dd81518ed21db43ab871b0e1208e41ee410d80422ec45ea8213029204348ae915f076a0c1437b89fb13e23c6c7dd8377099612e43b4876d13f21cb438d83dd07b205440ab8d210a0a11228afc30513fd4576182908b93f63d662c58978888f0c044ff442f885e111a4f6c30513d92ec6014802b176105560228090804301f48a6815522be3c6c25c82fb05fa0ae415a908b1eb2447c1e4802100323cbc0f6824e9eb345747ac8334a117028405a83c9003202448455161949a291c2b88a48a2bf45348af91531281457e0aa8f590606455c526515d814602dc14b83c904a200640484f59853a3fec1278251079201147ac5153a2a624e28abd029148d4446384876307b94436498830314793fee1fa9110828b10fc0a284c282ab3fec0aa91058636441434784b90c4b18dc74941559ff60a7410983b50c4a05545428a8b1f761d943d0847315123c6c26584b914fe44b488691298b921862886ca270ca219f426f8a7a88e716245294155a29a443449e8ac714e60ddc8ab8ac51e36132c5568473155a29cc563893d053a0ed4894874f02aa0d3c0cf850f09be2a520aac30702a9456e1fa83c8a2af0ddc323915708ee2a528abc3b51fd644a638b872b22ad443614e8213076a3eec3b4876d0eae1c6c88683770e120f740f1807f04a944361da82131f761d943d0821d0436453c53c912914ee3c6c2658a6d22b64434538515b8b9e193433e84df14d144a62c48a508c4b0ed47fd821d0436) (ReplayFast.packedGroup 6 0x42c8cf518d93e62ec61808a3e89273fb42498a5296db3bfc75f8adc9673029c5d8401b80f2006c8ce405f96723fb48cb88ed00be2d9a59ccb6d231a2ce25b6cb6116da120458f4b7b80f200948af4b39967211d45bd51b588261054528474d876e1d328a9c657063640e475c840709f2029c8a948f3881e23ca8d9c3cb23630ffc200810ca34f2a5445f8a33234e46be21a8e9ea117422c4f851ad8c96192451451ab93de0c0451d474d8a1a1d3425751a993ea0c0452051a79546136c54a51a587fe13fa553d1a5154e136c54d51a589be137454640b1876e02c28d1c985060225e28d0d15f02de05cc00b81b70125467e8b182f9031e05ba816c26d019a0a9a815d02d2055467617c82fb00f645f28cdc07900f60bea8ccc4071ced465e24b847d092623523c1c09d014e071c3c15195a2fa00bc8c9c13d22bd463e53f813d231d46468c8848509322c9a8c8c8d7090223c28c7ca7f218604e4090517f814a13e28bec2b9057600ba7cac0791f29362675582fb014636240e38170a26f0bec17c807b0c6e44da8bac0b7014a0a9a312c625207145c6178868ea2df045c8b6c3b71af1459618d834ca2c705bc0b980cb038d45861db88f2a2b309b41145153832e2ec289cc657207144de18d8eab05f6446613c868ca1870ad4195865f22c20b82852c4f92127101c346506b85ee16c431f503986361a3a7ffc35d079123ce26d88f31c9914e629c85cf207241aa7f8c3d91ffe14327e0c1b7069d3b5e31a844d0cd13b2e18a82b52185331e2b48565183710141cb4bb1816606747554b738cb60ad4561c2f705f212cc09c813d21852aae2678d8902e52a8607d819f02dd29fe15a832b05f129c615a832b05ed1416267850510d127b626f8eca927b1d0439c8e9e88db11b442cc7390e811936849917082af191c3258aec8043020401083cd06d60f2c2008e8b02ae2b1489390a482af02048a840b19f8229fa010c021099a1b940408643127a19da040c02101620204268849b0a520fd45d883c9086e0d740874081810202c41e583cd06ba0fd4200836b1d16449c88f83b502ae2b0c4f68aa109ba38fc5388a5d06e619320a2c4dd16e5020605880210c8613348be8021099a1b94058843709863fc4321914f079202dc20086770102449c2b3916f0a7e0802040c021086e1334261814301621b947f883c9014a070432186770b8a21641da8ed7222210dc26684c30286051409086e502ae2b0c4f68081127615cc4974081955627f45388a31152622f404081a3022e331a555ce3f09be0c144fa49ed94b215cc5554157957a2aa455a8a9109be38fa058c0210c8601f44f680b102ae13445d8852d07960f3405b80b5005a00ac00c836906ba454c60d846102b619dc2e2822922be3aac7bd86371f19055e0ab89ed076a44648918aa5156228dc54c84db086a39343a0873922573a7c461511993da0f341b58369005a0f2c20080b702ae3a2c0108643076a2a945588acb09ba38fc56091551bce2aec51b8637153239343a187450eca1e8c7dd90371d7d44168c38a4ca0f7198476cc53f0c7d10b627084dd16f5055e4f6802107960f341fa8401005a0da41ae8157217a3e343488637063610b4268852d220a11840ad915f0b8a4462216c643085a456426a86770b8a39062b88e40885b0ed445d8aa9153e291c54881a920f5055e4f683cd06d20064015802d07960fd40588021085a454c89583cb016e0f34016840107ea399c114902f06d600ac05a8e8b00fa0ed40a38eab0ada0c1c76c815722ea27f276cca05060a250a216c9ed079a0d741b4802d07960fd405a80b70042190c03e913913da0f3400c802d01620084321842d1db244ae26a84a31ca13b661e6836b06d200ac01683cb080202d405b8e8b028e15c489b91551db2379a216c9ed079a006401683cb07ea02d405280b1004243f426a8e5108e2071c8b18a9f148e2aa445d84dd0352143c216912aa2c7293c53c8ab3118a06a4532840f05da36ea8b0c4b305ed15b68af86370ada379c259827b05f5457e17e82f904ee08a28a9c4d10fee306a89cc4d10a5a4414230815b0cee1714114917ea20b02d42689104a257191c8a18664a23b13845bb4f598c760bda4f6c0210c86133437286770b8a27b437bc6f7128127b601086e522a60c140108643099a19dc2e28f5913d9446e0f2899c9daf3b5c01086e50b4d441605283f522393f3633085fa9daf0084725c6430b8a2012716c4cd086e2f56026804908c129fe26e87410f3e3fbc25bd12b1d91008625b80211509055e2e78bd51dae41aa010c0210796055c88f83cd06d610047459127096e0ed453e8a8b150629ec2708e3e8e37190415a865b0c7d055e716871b096e00841da83cb07ea10047338a7d15122a2c323815712661fdc7258a7e9ccf17147e6440d8c2e103430e42ff856a0bfa3b7c47d0edd38b625b8a891c5a2a0425b90bd0ae22a0a716c4b7150212dc5458021151229f474583cb079a02dc05a840106d615c45418e671c5a138453d4e678cc2158a725ca7b14a612043b74e2d951628fc513833506120b9c7164e3f97aa3b5c8c74baba2c627fa58cc43116e91c6e010831b0d2210041e545a78e36459225bc5a7217a00841e58401223e1a4418d84b68ed3058c12944b7879645843b48301096d1da620083f50b8a185a2d3c0211d16)))) (q (q (ReplayFast.packedGroup 6 0xac61808a4c846b0edc53b42318bc642f430c8f730c2d05467e1905c82330ddc0a885a5046208d2056c2590159003e00780e101ff162c4c840e1879e2ac2007c4470f1a03fc244918f226e0504099831b235a003c54a8a8d0a6e10cc7f5873f0ece1e0425682af09b20bdc34882130b921682007c4891f8a2a8c51585370862122418d87eb0fda394c3c5872b0ece1e048128445055e0ac4070837706de0de417b800f04261c4c2d085a507de0eea07fc78d088e463c89b814102660f3c0a48a99154a20043fe8ac5146e3fb421884db1e2214dc32a8aad07b21c243a0836f06f20464396875f01fe40923c6c447226e05040998a4514fa29ec21a84db0c9211f478887090e8204443c690c3237929161e78a88888f111c5224b538caa18a2223d18d16a635e46f783cf088e2d2e5a58ac8888f111c8d68def060227dc4fa876f8ede0edc8454def8912050453f830113d627d472984310f161cac2228377211535e65a983cf230d2d4e8148a4d879e29325a5c32b0cbe29fc891868d027246da557ce9f0e6a1e22556c655022e2ab2536c65514d92ab626d870895570edc71c4a979af2416a536c1170e1127f62f58ea5134b3f0405c47098e1212b245cc65523dd22d64d2858d15e10f3e1e78aa9079e22d45564763860e28d211ac2350ec522d64fe83cf116a454c27b8a9d152e00848888a6d076e46bc45c4a97955e161c4c84a358c9e10d427090550d012896014919294032d2c2708b5289f341cc38b84f893fb050445a91371c7d27c617287c6916b0f3c522466d899e47121efc3df14ad0f3e4fe83cf116a2af43368145153e44445488ab7145e22ec21a8e9f0e6e1cfc85883b714dd19b64fe9111233a0f3c53586350c7a10dc21f814122be005c17c830705fa133c8fb91f10216067c3368aab08e21ec426c8a24916b27f488883cf204613dc81b8a97116a44448d784dd152a27fc51988bf022e07a44cb81e51ab922d68888a97222246bc26e88b51402008451a81e513ea27c44f5916f115128d64c4911b22d922d688891af09ba28d401081e91bde22d41db8a68944b408434048b59aba37bc1db8a25022e22d28d7d03b024600a415d915e952f2b1c54d8a79086a0edc8ee91f494032a5c2e58a0103ca266254bd0c509ba19f43ce879f0ece1ce47f8823113ea27ac8d788a8946b137488881e91aba446c2c38a97146a045c460511b913a260c08b898c940b446c50251f185f2457c1a1802923ed40de811898f94ae16344c75023879e38fe0a084cf14d618f421b8aa1a38a457a527ca95150a292e8118aa1203d188631085a093fb110c1e78a4b149e422c8f884dd06022eac8d483b71c7e39344fe87450e7e3d543d1874f08e23bfc19c850e949f293c51e8bab235214dc1db864f086a39343a087430e8a1d7c3b287a3055e169481b8efe9497292c8c1507988fe41e472651f186022812433c8670a1d4676327865115b543163278651145123be26e84df11dd3fc629b85a094970f3c52541e183c2457a525ca4b14d7133c0a08fe9098e2ce48d24a4b886e4672524c1e511391d661ba8f0c8d771aec3ac4a2d81a205d23aec2b905de28b23a9c2791d711c5e75c840720e51c2642c846e8d6b0ffc27c4487896243142cf447b805a11021e7c3cf226e05048a943df86ea121c4fb8a6b081e14343a7875d0e2e1c2411c83de87b3476482e43cf88862eac1e783d923561ad48458373081e0c048c189f30282133c21b86e52352131c26c847a8d6b28fc5218a3d09aa10dc3728141081e0dcc26384d9148211ee1da847b1fe10f6635a87532116103c1b983b707b21c5437983011c9a27d23a9d15d0d6b1ad451d46c3876e0f6235ac641147e28f426a840f06e60edc33b857307b2171c52487191eaa42f43a986b4888747e452343cf88860f3c8c18a4b21162eac361915c95ef0dd45284a4ba3e2292a4d5caf70b1a26aa8bdc3b706ee3c3439e872f02661d948bd82fc9603195c82943cf8282133c8ce91c51fd2131c8af84f309ea0aec1e483cf22c5285e5808301142d47e618089fa927b10d426d893d1e2135e6379875a945b3ae413c822891732acc5168a8f1172045c2708d78a38b005c01491c4a00f401c3a151f782de05c4021810aa3eb2a6c4628a39154e3a7a8f9c27d213947c651d86c3147947be2188628a343468458e847f11a544868908b2708f2235a8f6ce9f1151397672e8664a3d719247e251e9816a109235ac4710d69479e2e484d90219479605b827923c1478e09c840709f1478627c869095f303cc0914a0f941e0c0457c4817902e14328efc0d9038e10a605a8428a3bb216472651c987fe0f2a8d0c47b092a239a282c141099e14148e4915f2342005c014810aa393133c0a091c8a3b73af478651d98e821cb478651d7893a42fa8cec141099e46728ead1b923a7011c0b951d1886a136c74f51cf8b9644fa8e6c4b323970b2417b51c98c7a0aec26383ff238f0f2400c91c5821646e280dc2fd20360be28c2c7452309470e11983dca33b18f421f915f002e46728e0c0a509fd44de18d9136a37f0ffc1e445058282133c28284c48d6b136428640ff85621ad407f51bd9ca6289a361c433076e121c1b8840f088a0f6438c872e8d3f1a7c78646958d861a528ddcfcf07b146e60b781730196024a8dbc5e909f142162199084a33b) (q (ReplayFast.packedGroup 6 0xedc21a83730d3238843ad871507b111be54a8ac7146622fc2378aa2895b13ac7f4444583ca26f21ecd1c320b50f3e1e783d90e1212243af8b8116b22ea45c7843106ee138422287290de612b4099873a8ebf29dc8bd8aa488df13842374709879e2a241ecc3d922221cec0998141131e1b14219875f0cfe2b1c3848f0d0e521bcc25684e10b1a272a3afd17b14f229a421984e10b311b163628a7b0ec6138421a875f095a1d043ab905b22d227ca3b1cb230b1a270a3afca6706e6294a1ecc73b026605041ec8aa3142e2b1c3af8b05060228723afc43309c212b43a0872d1e1a0ddc50746c58d8a2dc21ecc73b0282460c1ec876315fa0c0450a43d98e7604cc1ec875f0ec745ec845475f8ebe1d8c5b9475f89c210d451f84ad0e8a1e8c73c8301140d0f661ec917b15f60c04509473b801e134c550473782722ce2237c4310caa045c536846f02661cdc0b7872b21591c4e327865115b91c265958ad30e12236a362cb6515ae1b14475470989c229b2362c4e10d6710d45364621814a14022d2c32f02720be22cec3751635166625687410e5a3c341ba8acd14da23421ddc377077515b619685eb0d190f3e0078a2509a60f3c0dd831b069e0bdc1368229002e41b40858174892f13bc34843cf879e125c4ff89f3096f45ec505858d12f9125e24b83011355125e5d8917b060222d2249cfd70a610f3e058918287770dd4589436f89a63f743454151886610d45b340e5865a446417b40b1801e134c27587b110da442a007c0b1155202c455b83bb001e18dc157863d06de02c425b86c522862a7c55e8a910c8e051433284350f161e2439f87670f023964726859d0b321882007c00f07761e341b780b122862a7c548864902a2136c21a80e51579003e058849306de003c1e78abd028a2a7c3238a81152210c407244938162003c0a084cf05f20c1c55e8a8114962a42223c30914690f3e690847d16c50eee058844286df02c41dd40ff863644dc34681390e2502c61b780b101fd0dbe1e78ab1016302c41e7915115890ac62c5897e816302c431e836f096e18dc3628aa7056a0ac48d683cf2262465c24b86b314710dbe22382b101620ad41b789f713ea11f42d2436f888e0ac405882b509260dba223c0b10c7a29ac05884470c7a05047f484cf098e13d484782b1056a0ae431d8d89229e1a242b68e408bf3183477842b1879e02c415782b50a6e0ac431e84b70bf11b1618d91372072478c34645f9946e2a6432a8aa509b610d43c08737225512de0a0913714d50f7e31c8439198d0c2e29e85f881c3050417c40b181c202c407f40e18162038208cc73b08dd03960728664816304648cb80b081cb1e2c3c4873f1cb212dc25640b182320f7c07280b1152a19243328a95094e1e2c3c4873f0e6a3c4489791a682a3192418540b187be04640a886470b1602c44c444978d8a19920a8c0e507be04640a8912d0266463c3af8a9a82a303941ef8119235a05445148a390617125c7494151823246b407283df06161acc749831b02a204cc7668fc50ae22a4a359ca9b118a451421a8aae82a3054426a850d8c860ee62e386768617129c26c84db154e22dc18d8e610d220bdc3c585c904261d9c7f8415181ca0f7c08c87090c8e13742c581510616260a0a8d12d02a2262a185c4dd0b06191c2c5898b0f861efc8c4917b077219943c587890f221cfc72c87550b124214764850f0a1a05dc18580c50d651b163c487911cb21d54764850f060e067c83b449782663f12072c11901ca125c454811901ca125c18088b081cb03945d5415182660542159c6470f3103961ef81190fd61ff415e8537094e2a9c8bb864723521dbc21a8149146a3bfc099879d0f3e457c3c087390396039423782b30d8a04d23fec4a7079e2d2a3f5c3df0232124c2d2476f860e0be4099875e8b4b27d44f584db086a394c3c4873523d9124e8d683010ede29021efc11907be1e3489843df801e124c5538aa307be29f2249c1190e12050417c82fd0282084c1e78493060e133c3238a4f0cca1e2c3c487671cb23eec76483b509b2131211ac6d720f6465208cc119079e28941588235231e40bc89684b3026604e47658661159613745628a9915824614788423582320f3c3f585a502662a6451a8f11060e1d0c17b8765042608d22d2c4dd05f20bf4183821316da1e743b38235958a14dc11a85a48fd70ac408c83cf0fd604cc51b8a99127a230a3f5ce931595046608c83cf154a1e360a082f90c8610dc3728a6b0d0e07823afc47d23d512be82d83b70eb61bcc2574759809a3a3a384c119001e19b62c5899c87b32c0c1808a1a82330eec1e78ab1079e280c522800f07b20ad4157863d079e2b2c1e78ac5146e14dc3288119154a10cc26e875f0e8208d42554119879e2b1429b8141099e131c1da811914ed0f661588a45079e003c2448ac5079e0f6481782130e122a921ecc3cf15960f3c51b8aa50cda04cc1ec830705ee084c384c2351ff119b626e82f9060e3afc3ce872b1fda1d645314489828219b48af42b1879e0ac45014447801e18f453543d989ba42147818ebe801f003c55483d9001e111c89b813302821c248c784888e2717a44fe448989121c4c57091eb15b51c4e3258a9f1f8a2a42384c00f1501111e00789fb001e46021ecc00f07770f3c55d43799e12105a1b7c3011485) (ReplayFast.packedGroup 6 0x11c3ca46ed87f21092362c6030c391a7e62f820f18e91a5613e82028d0f10941fd86188cff191c72e41ad8c8e06b2247c48f22c519b626f8b748c8b196c172459f91de23e427088f08b33437c8d0453991fa143626d88f68a0b2d1c2078b5c89d3134c78d44af81d603b431f44ad8b863c6a24cc6470e250b6e15b82da8927064427f445188a231aa247c19102dd123626784c088df03a40b84463887e130a228c20f18a5111653a840f14c10ee618b8f748563170c156c4d30ced07ae7f487b1016310f41e44039816200e424784791659055e246849911cd03fe09c850081632d9c4768483164100e646f847511e9004600881570c86003c26981eb0cee171c058902f03760c541a782990452005c07f82b5144a44b409c84b31d96191431a86650f161e243b38e5900724542058c0b101fe46b433686650f121cd48d69131055a162451142ad8b120ac2058c0ff001e134c3218677037610dc0a086e5055a06cc0b790b302e2136439b82b905761f0414281030192048472880b1060e46b43cc8a9b147223145328a79022e0dcc60642b191660f3c52a41eb801e134c0ab8643002219dc2e380ff0562126c0f58ac514062a645318a7715960ad48968373055a04cc55284e11336079425742b1801e425c0dd84d30a6214ac20f84211efe1cdc1a78317046b440c05c41eb8022003c26981570c8619dc2e380ff212e06ec24d91af158a280c3ff8a99118628dc5318a771596045c1b981ef154a10dc0a086e5046a0ab427481b3216605c439b845705723a9442a81eb1ab235ac1168d6883df195421a83b709c20f3c42c84aa810347240404011802216248d540398cda14e40f780390b121f7a0f7c58914b900460ab800f09a60ac4008863d0c6e0ae415a845d0206414c0f782e91bba1ffc2228e511c6e06cc56283b7154906ce0a084c680234414007801105620ee40ab84d303661bb476b84628367003c1568451217206ca228c00f09a614ac2988737083e14021dcc3b922090ab600784370282457c01682ac836706cc0ad901a8773003c26985c71e350d5e54b8e5e855b134c3729019098d08d60a082ac8163003c0a0908f0dca147400784d302e211bc755403996f608d2008c1570c86003c26986770562143400880390c7a18dc15c845d0ada1a34114860f0a0a0bea01cc00f09a6190c33b8011217e0be438480390c6a117422d815b05d214c47688c7e80730bdc5bd800f09a615b4347868d045213bc307801f09250046321800f09a619dc195832f1602004431e863705760bbc2568599024e13bc3cd83cb06ad0046197832d001e134c3218b7b002200e422e80b102b614ac29887c91f7902c6197832d001e134c8af81e1003e1a1c1dc85288073004400784d306560cbc51281270162190c58086770c6a10e42288599079a1e6c01c82f306af0ba46ba8e3d1c6e387c2cd8aeb1702045c4864039801e134c8af80172371004600784d306560cbc512812701622dec19686430cee116c231863508720f342cc905305d235d471b8e3100ea0d5c01c815b0a6200447de403980a6052474a915f1b3637740e5813501c600e434a45998a52183c345450d801e134c28681568a0b056c29844b78a5214c42778fd689130db48be4445888a28421ddc35b07350ee620f842120b10dbe29b859e8563003c0ab849b2209055e158873102ae0ad41dd415785621cc407f850507720dbc0ab8a85154619fc34f43cf89c20f3a07fc00f0376134c07f86310c6e11ce2cc86768773003c15881bb06de134c24482af0c6218dc15d82b50cee0ee42cc86c508e644c421985370eb610cc29b8a39096e29e21dcc00f09a6122431883b88eb7191c8c5448986de122423991310b1645ec4c443bb944a003c0dd84d3205e0c541a78299054208a400b810b012605d207fc00f212e06ec18d83bb05ee0d3c315829901fe007c1144731a28e0dba314c01702163eb21ddc00f212e06ec26985a506360bdc1a782991efe08a43fb801f1d6d0ac65d5918d05620ad4157836f077614dc398908b06ee0c044fb89eb0866192c31447319486288451e8433096f192c39842b197560ac4244875b096e27da3adc30120520dba158c36f147e0c04158473b84e20cd2384c65f06562b0a29ac6610ac90f3e21a8e9c86df003c26983cf055e18c431b82bb056a0dbc29a8677220a06ec2cc8a890d8a1c222cec3770b391c2653b8ac5146e2a9456583770a6e10cc32886288d8b06ec2698699828247da2ccc31b069e18443464535879e18c400784d3077111be051809287b30b94335436f801e134c78d85c706fe0ad415d8631055e0dbc29a81bb23ee04cc1788141131e0d3c3628f7f08de10cc3fb853707b213648628eb08a6b2eac00784d31e36171c1bf836f07760ad41578537231a460c21983d9218a18a4243c37715ed0f6653c8a9b14720ddc5a943bb857618f400784d302823fa426384e9238d0dbe15a82bb0c6e0abc31e800f09a61d7425691b3077629cc54a87f9150a1fd45198377086219543148535157e3d54766836f05e247da1ddc63d095a0ad4157853707b20eec85f9103086614dc31b84d3056a0aec34c836f23ee04cc1788eb920e6172426c8487076e1664534436f836614741b746998026042c7ca43bb951a28ac1dd88b887b314dc5338a7b144e27cc53e8a530caa))) (q (q (ReplayFast.packedGroup 6 0x2a40128209014e008c1c7812718090e3e0548025041219e41c7883718bd0e3e03c8c1d02fe01f462c835907d6009c009846b0952139c3a4870b071e0e945ff4843815602a403e807b21451f46627859b18c11f2e03d8079229601ec03c87bd233602a4012856916961ff23dec63b05f90e1e385839085472f6c61d823718c5073e3e581cf070e19d47b782a311050e1e3de87d10cba0e1c41bc68923351f463de87d111d602ac05385008fa301ec03c885e8f7b01e4611807d15b50e1e03d8c6700fa325c64f85630b3614ec44142a380fa325c43d8843070e20dc1b98c8c839f01dc054809d002601ec01281cf21ea07b462182a31eee0932151c07717c601ec633823305461ef41088c6e839f152c05480250402315c0098e1b00f6319c10681cf1dde3ba20e7c07b18ce01dc0e78be28f97302c3e885750ae61f2a3e8c0a9002600945d887d0870f009c0098843070e0edc847886295b7131456d886298171f4c0548013004a2ec61018e3518ad2eae2e28f1a9753197476c484b909609425d3c2f50c7d27e63208643094107964c88aa903ca27e25d2c1e513e52e3e0a0912c9717399c00749a5852a26925c0c0cf16f70fd42134b75837614aa5b9c221205d167e31887fc8a73167c29c890492d7031c4b54b718cc20b825b6c5c10bba185c340861896d306440c5862492ff0c6c38b907312fe3ae25b3c2f51cda41aa4bfc97f22c92d963218f9296c70c6c1a54431871610c25aec2d5024d2d6610e82fc96a7005c78e4b4b85a608025a3c27b0592427259cc0d1038125f6203897c965b101c1ff8fae8ff3065c3fc4b2b80a6015c60741af8a1206ba402c64310091a060868f731d71046632781190d01239e26584d3028d00ee01d88e6964701143ca4b1b8096116a218ce9908623aba58cc43521292c4e2e1822105f60bdc31d80f51d4216f23ffc53b0ffd03b607480ed09852c3626a8460960b176c7d74b0380f609e44de4217842e17f4203868e96030fdc1ce493d927a1a3a57ec52901b214aa57dc49b0cd12bde57b8e0d0a9a385257bc5510a9e390a575caeb029e052c66f4aeb99a2054c6c345918b2232f2570c5ff1ebe18024f4cd1b029a34922c8cd27029a34722bbc57715c227744f4856f13c5160e0f28aba8aef16442c189db0aee27624f5ca2f03ca27aa2c1c5710b0627822c8c57f0b1616445cf4ae195c22e942bd8ba095c315d42c38ba6859f081c10182cf03bd2b760138382833713447cb40e78336039c0904adb993a12a464b4ad7894e051a569c0a1016a109a563c3f51ffd2b16798902f05d52b0e0cd812491bf237c5f9497580e601c4667496b84be3b4c508494d807e07b244ac96b112a06a44a6495992b216144ba4ac1818a3d5a13ac1db04ea080255fd163155f06340b74aad807a042a552c0d1038d2546092812301423e12006c0db1ce100260048391001600340f848cf89be231e46381a9034a223a463c8c70346252244dc89b161a233c0d189509137226c4b781a11209226e0d481a511352a8e1d38f6c95430fcc2ec4a978b8a093a54ac4cb09d6130a546c0e702452a1613e820694fb06640924a758bc6158a20cc3e30831112607e844894e718e426184c706d646fa536d0810d0129ae2678f1a8e671ccc2244a699ff6177c2db4a4f85f60d3c0c589bc949b089410d800e9497062c03c80d91dc129160638f329487077c102437d87a20df251fc0d10a6128f603d8275017128e62ee8618946f17742dc469b899a1a6a519c53b14290b0632782c11dfd28ae31b863502823f1c7f44a29860e0aca512c81f001d288632f82ea943b0ad47e84a1b8b8a0a7430c4a17942a08847ac4a158b863f4a509c55f0d29284612f8faa81bf04a406f47ff8b821ffa0d9c4cf03651ae60ce86b88a0f02fc283413f899e04fa507c4cd202d037e0bc80de941700fc761429585360a5405c48f7899623da503c31b069e0a6c89b49ff8a7a0e5a4fbc6570d1609fc83949f58cba17dc34649cb80960e024e1c4f10a5926f606c8efa81cb1a3413c80e505f603d40a349ab8bd23f624bfc34b12fb09cc832493d864a0c8c05c490d86461a341398f0091f306f41a748f789d614b2477c4dd1d7d08f68178315047a0d3a476c0a3014a17fa475c07900fa131a3aec75d1925006e03c807b014e02a47bd801a91cf032404948df8252302246dc63b0c660b72462c55d0c7d22fe0dd8fac917319842b44735a2fa135439a802e916b028c887466d82ea05c4074904c885b10b43368b8a9163063c0b6486da3b2449242ccc2d18162fd242ac98b130e0dc44c447ff8bb616e23fec07900f60bf23cec07d0f391fe60ce82f88feb1fd470e8cfd046637623fac7f5045a08dc67a47f599d208bc6ea47eb898a1f7e1fc84fe8547027405482a288c739fc2b3413f827e118a3e4c4ff09891efe05b87be8f8702848f447c181663b6a3dfc0a505451e7e01b8f5a8f3b0d7401747918f222ff208dc5d50dfe1bf206fc0df02351e6614e82548f2330543c6c12918691e061b483c6891318f431d84888c430284310476f84f6080a3b1d1a5098d1d7e13f86028ebb0e9464d448d899e10fc09f848d237e131a246c4cf091a130c1e4813f1d051d6e0a88b1916d104ee09d84c28e6b040409e919e8d0f1a1c30f4731a32e4642079c0f30c7d1c4e1d48c788e13) (ReplayFast.packedGroup 6 0xebc58a4061804a0ff465f807508ca32b42018cc302fa0fdc66085090c0e2db41f080a50b920a0412f861d00c21f543b5841a80c302945a54025804a018465a820f042232c465781d31299018601280231426034c7938bdb196100960118a13004a32c40308cb501a63c9a030c025196201842328cad0d5e32e40bd833b1dee33041f4860905021724660861d0fae1f544b5402580462f742328cad004a330c0be80631972026465a8baf0c12069c3bd4099804a330c0318cb90cf61194656817d07e6008c5ee80591426034c7988cb31dd2175c36e8b6d0dfe3304550859b114632fa031c3f3004611946568a13052232d41388922804b008c5ee8465195a284c012809902f605dc65c8cab0d820852012c02317ba11946568063196a2ebc30481a70ef632e401281f0834f01540118059180e1bac3738ef51f7207e486c8cbf039632bc1b1803f005d018e0118bdd00b2284c0698f31124632cc1388cb900c60afc1be40639dd21b6437c830d06263ba436a8eed03a2119465682190ba2175c0d38062982311946568c070ef6304465c4c2384b60f941d485510e1a1c843858ef51ec530762008273124530662328cad180e142478c8cc2982f0f941d08e869107119465683e5080e330c44185090e190fbe05283ee86fb0df46544c119daa32da1becc0706f92ffe06d8bfe80b732f479b805b19691abe13d86af0401302e3448620980f2f44462c0151d211b8e509820f0dc632d22b0c0f105f115662ac85610c7d1bc62ab88c48dc7248c5e846db8d1618cc2db437d94260482032c405142609cc491801300c9026e12d80c3039a07e436a86db0de20df466183e70dc601d404d437d880a39fc7ce8397197e32ec1a9837c97ff09cc77d4be39df232ba031cf5d06c60d6c65d806319820f541d788d080c7018c7ae4bdd9426095c12f892319692f6e106820f195e3cfc65a4b6d818a2db25d8c6750c3d2ebe0618b6d995a11945e84b4b842226a2509c06917a10fbe79a8bd084cb1344230402587e20fbc04d8cbc803f076c659802d004a007c1328cc514263dc4661846b197a157c8694a1384b2284c65a4adb9dee330216bc17902f632a416b8cb894eb0b5c09380f381e203ca509c0d317a12846101802d014a0e7a1ccc063073126a67728cae9247016406980b8922b05ec12e86aa91d73e3c73148a386c6398a44fc35f2085221e06383a10e42183420c48838742435465d487f882e1dae035905680c30184052802d072d1c3e0c7840a8e1b031c306841c8e0b09e420085b30f4e0f241e5802d0972207c11446b1845a082c14746af859232da2ebc07321f10a46061817d03e108561798cb31dd21b7437f85d30b2e166c65f84bf1d1507c6304854f041e07c4039807119660bcc65541f184b601540f886b11de2072c0e88705045632cc2e982f30b2e0bbc8af409b9cfe32fa02dc25f018e0f9402b83a90bae016c508820f04222f4465b8cb1195e3d0c76f8cad197205ec148904106a6002c1ac809b042a32fc37f85091f42330c2cb91be8523175c02d8a11042232bc5e88cb71e8632b41078cb11dbe32e40bd860b018e097c148822b07ca015c386870b0e0a1abc7d080730b2e12cc659405b80b6083c1088bd1196e32c46578f431dbe32b419d8cb880b7175c12f860b018e016a2ebc54d0752097c30580c707ca1bac37386ef0e161c3c393904107263e842eb841d06a60d6426f8597197e46fc66140638032018a360c0230c0e18246608cb504e21dc209ac76b0d8204d243ec08d02e921ee64983a1194521de454892301fa27ca09dc4cf0275218e82b8d4087ab218c6a483d51981218e1eb83d1197d003673180190019217e2028a130abe00b41cf485180320e7a421c4ef1f1910661e88418906f0a7441b864105da2eba41bc29f1e691f2617e819505ed1ef65ee820f17b10cfe2e0833f0f7a190473287c890673bdc3e547f1841a31323e9c7f10fa52046613820d18511fc63f881a9034624523f8c9a9034224723e9c8a3113e069444345d989fa176405c47d197e6083c5f847cb8fa21f2c61e87d18422083462847cb841e30e23e4c3f90f8613fa3dec6410b8219dc30b87bd0cd218dc2ef833f0f92132c3fc85008f9317043de86690c6e185c2ef833f0ff213fa3dec5c10f7a1f1628a8f1a8f7b170419f84f7100a12723dbd01d1e190cfe2e090bf1f0217745b6810d0c2e136428d833e8eff171485047738c7218d453a460380ee01e43bf402380461f142c587f08bb302ac053807d00f21f22011c0230156009c1cb45918c6e18ec2b14547a1363462273ccd91b02053c691438f9f32187a17fcc170b210a8e15182ff17ae08b45ee42ff845e08cc61e4261995e151c65d40239dfa008a0e7c07b00f20cac17f4023804602a603d80791ef1008e3e581cf014e008c009802504c202a42a888110f6e049c3e981ed1066045c1068c02815302a4055807b00f20e3c30187bd10850e3e0548025041201f462c807900f61f44630854d10fa1ef42df426181520094104807d00f619e41c78261189e31643e88c6107d60d642a682650bb221dc43e87731f061c2c43f85850721098633c80a700fa008c03d855110ee2044419812709ce1edc08b8c071822306413083eb06b2166c2ec8ce7208120ce2a88850871f0e3c2a888771066139e2c687d2871f)) (q (ReplayFast.packedGroup 6 0x74a374c1050212012c50743ad86ba0e0a1d3c26b1db9007e0cb80e902c2007a05fc0bf0dd2020a0d3c1a710f60e9c1d18c90834f069c64683ad19311f5e319863b07311f56081810106151eae13d82068d631ac412a47a5899e28923cec4df10491dee2e28b648ed718f431a9039097a3a4a3afcf05105d1d462798f8c8e4b171414e86b10f311c861718ff28e2f134c8138ff28e170cb417d469d89a61a72383c04b0ddf08641c146eb89a62dd2322c66f0c8a19a2371c3fb00b515ee55b8a5f0b1a265a248c4371c5a3a3a242c4eb021912065308a5d0af6261a23bc47702af12040ab447788ee12142488b1c88ef234c23b88d48b3316648908b1f11d2120c5b046df80e61b7a36ec52705bd071e06b81c68db318dc13a86d5840e09ec17b43858096115c1c246d384f60822360c49b0cdd0d2e18d834b20711ad626a81748d6307a40f685c51e2d1a5e0168cc68d130674344869702e2101c357c1410a011a5e26784d30f491a5630886768bf3197427785f50d150d2e1a6834b12fa1a322f0cc9107a6323a1c2d13d0709175e7c783968ba3028c8b3456f94a20ddc529455d92762a0c07e88bc8aaf032c04a45118bba20c2231c0d12069106e32e868e87db0fb4827441982e2010c0b741c5813a029c0e243ef9e8e1d7c17b439381d2051a1c8c0e90316051a1beca9b14f21344266839106fa0e4c59983b71676238426d81a320f10e667c7839a87270e441be84cd09a20e4c482840f11fa14e4484837301310e4e2388393172e16344eb4393881e068c1c98b8d0b1a27321c9c3b709b64454726439186fa114c26684d108e22e6c5ad8b91168a243c27b8b83081e068c26d84350a221d3c3a8873f0e723c4474f813315da44b45d181c306e6370a1c3ca650b2a16244ef437d92ee25842668967076e13444b7847112b623cc4b2436b89ba219a1a9c42d17390c4e189856f0af226ba189c9b10b0a276216bc5730b02276a09dc4ed02750aa60ce8ecc8527170c110825285230dac1e6428f8fe23182143c31b0e2d09862ee868c81df44b4817831501de41fc170425b8b822c143ff8e6921c5095e2e2829d0c3d08b62f08f6a843300ac00c8104842b2a1c07e893e840701f41ff906280a7014c02b8d1483f3070406b834a83e313745bc41d3832e1ad20e8c6350c7a0b720e5c29d0695069e43d8c9a81733a6c16e409b8b8a109a04cc3b723762c62032c27508c5018e0ce84fe80c3170c11085bc80b709fc8334055832a22c201fc2730c260aa2012c0c51f15007e25a8146801300245e8400b83be080a004c05b0a96002400580611969002e56d800900b6152c02a8cbd004a3314011805914260f941d4860d00ca09f405c8401110632fc3908359070d002602d854b00aa32f40128cc5004601646038bb50146034c06a8cb519820f941d48009196215740058211195e32dc01f828703a60b1401786f1113e0d4c1b48cbb072232fc38588868017016c0128cc5001232c42ae855701a632d406a8cc10c1a015465e83a907ca11946568a13176a002c6548c190e1a1c9434b877b14ea32e2005c0091962034c65a80d51982183402a8cbd07520f9405d805b0a96015c2328cad00b2301c0bc80630e1a1c84392871d0e161a5c1c88c1707261dec0058359197632e43558cbf0082007c3ce406380b6009466280d51982034c65a80bb014a152c02a8cbd08ca32b450985030a12330c031825d19721a2427f406382f20ea41f2805700c61c1c355800b0721018e30686e7067a0a4a004c055197a035466083a907ca034c65a80bb014a028c02d854b0046119465686e304b60024611405b80aa32f40118465195a016c658855100c6028c05280bb01a603543718cb51982308c12d83e50752002660c8d830011018e02a8cbd00b632c42a88025198a008c2328cad00b2284c0318065196a2ffc1398c1d198202e465f83e50752101c1ac8cc3072239bc3be40659962008c02c8a1300ca0fbc05c4065841e015465e8551004a33142328cad04f209fc6598cb91dd21b4c3bd406380aa32f402d8cb10aa2018465a860d15b5018602a8cbd004a33140118465195a01645098bff04e6307466080b9197e2db41f283a9080e0d6466183910a121c2c390887e80b700946628465195a09f4542907f0d2a41d416b8cb3002e32bc738807300aa32f402b80bb01a6035465a8cc104b208b410883e50bf101560128cc520c200946628065196a015406a8cc10c1a2ebc0118059180e152c2af8cb104b6083c02d86eb0dde3bd439381f903960734657803f005e0d6c1b18cbb197e0ebc20c405b80b632cc0128cc500ca32d42af8cb1041e096c2a5805501aa33043068baf08ca32b4608828f195208ac030809b195d018601f8f1480b700946628065196a157c658820f04b6152c02a80d5198218345d78ee91dea1bac3588be280ab00946628065196a10140118465195a016450980b904ae09f413c827f196232cc65c820f03a201542a581f91dea1bac3d589a880ab11946568025198a09fc65c817b04f232cc0398065196a09f4658820f00aa095c5d78399198218343bd86e70d560f8c65f836321a50096012854d197a153c658854b00b6028c508405b804a152c2a68cbd0a9e32c4738903f10a1009656d805b004a02941fb83fd198232fc0308cb51e7e01ac65d905704c2) (ReplayFast.packedGroup 6 0x3bc5b191651d0a2c82077c31b05d6197c15a902f216a03bc83f8964896f0a845d744978fc62b2424b831b1d9a074c25b82ea892f0c6c8cd8b6322ca0a8414c81b51356125c11a44b78836197c89690b501de13c40a341d3863612dc5c5829d001e098436d86fb0c6e074c7494b8b8636466c1a78fc1171606c451589ab0d192e2e18d919b069e3f040d889ab17464784348863307f2209c5c544b78636466c0dd834f053212da5d7cb211356125a5d1c31b214a40e25d0c76b0c9a13025cec92f060a27ba5cdce6d028e0aec83544b789421bac25b84f11649106e275841a896f134c25b4a15819a02523f1ca530fc628ea506c00f0b4d1f8e56f87e30c8228345828a1514d617043d24a15960a28343f18a5b22ba28545288a57152e15ea4efd10313bd214e8818852939b440c4e649a9a20626a207cd10301f10d2e881834a932f440c4cb4961a20625823f8d1030fe125fe881897e8fab440c3ea43a7a2060e9a38bd1030e2d080e88182028617440c1854b97a2063a9a116d10304592e4e8818ee2913f440c44f4b91a2062ffa02dd10300b5269688189a48bb3440c2ec4ac5a2062b1249ed10312791a0688186809607440c5814295a2060a524ded1031379292e8818a4a9357440c4d54a4fa206293a244d10309111cd688187348773440c1dc49fda20627f25c1d10322f92dd68818fcc8bf7440c2fd4b6da20641225b0d10320b12d6e8818f4e9697440c7974b45a2063eda5a1d1031fad1c068818700967f440c7de4b3ba2063ce2599d1031ee12cbe8818f72965b440c7a54b25a2063cea590d1031d492c768818e7a805f440c017493fa20639523f1ca63160a296c8ae87e30b8a15c449f4a158bba2854110863b0c663e0c17e81d30d152b762e28230941b28ec5828add15be19045068b1908e242fa506c64106f60c045064add95ba28ea58cc4d306f6404c0084add95be2c1426990a715ba296c4d88a6295bb440c269865d217a15b42788fbd15b907ae27581ea962b03f44594b0594c2296c577c587130d2bb65348a148ebf136c3af4adf860624ba56ec4a1096f440c25b40b189d62a5405884c49163177437d868b0c6a18cc26182f311612b6e7f08a5e956f0b2c53e4aa7a2061fdc5ff8eea9543440c05a8ad3218d23660d488d895371c1454d8616953b170429d8887165a39a454e83c69363162c2b889b0953b00b46f346dba20617042ee86170e0a3e0436d85b71ee618cc1304a9ba206197c8658f730d152a5e1db8377086642fc2388f0d0e5e1ca43b286f306de479c255447b805211ea3d4c65d0f51025e1108f5900c1010e04b90af00861182547c63d03652a0e0a082fa94f33ae42d582fa8b3b2c842ce8b3e8b5f132c27586390c6613042d78a5e94eb132c2ee85c11fbe297a519c657099a126c5194a69a2063d4a519d10309d642644cb8a5e8bdb17b45194a5f89d61a2a51cc0d10f951c162e08a38883740e431586350636106c34887fb0c4a132c38284c0948b13ac295460ba20621a47f4821d0c1528f62f690ba946f062c0ad81be8e1f0b2413a4535868a1c3a0fec1fd0a6903ce07981208bc317845f04a25a026003a509c0fd1a2128462669002941730141058c0281c7038c253813693c711ac6b349df8c7a182c4eec22705f9012e02591d293b7170c7fa8ff693b345cc4fd49d7886e395a1a5c31b23360d2a4d9c9b313ae2e842c68b4293af16042ba8b3e936726cc4ee857313c5151e31d86370c7a15a48f9859089cf0cac130414f89ce151a0a5c14b029e0534694414b8012052c67249cd80f2441a273c4e702a6052c6664975954e25d454e478180de01d466a44bb89760ffc3c046478c92191a043c3e307a6105c7848086935318fc305c43f087a00ba07cc63901f11076346850087d30fa4305841c932f1a3c29583a70a5125f650a890f00c105fe210861a82ef25f40bb817f1aa525f66708d5092ef146c211478784421e1a429c07b10a5060e038818288530284214497595661384547496fa23a2e5a4b5c31b05ed259e7298e5b227d259678c82e0918300844514215842a23024b0c68d12fa1a3a4adc6370c7615924a6c2191915250632f84eb0d1d24fe1188a5c9277004c56e490f88020f1a484c12d17d123f603b824c919b032c0df48c39186250407e8a8881f303e418546078c0e36d43048dcc8c0f18343038db884cf1ed4230426384ce098c6fb4899920623340d2889891e74324260411f81e2047a169c63b0c6e1594169868c8c8f192c3238ade8cab126432a8aee88db10d42368b188133136c20780988dc710b45c943a781b21b8a0c4c189074d0b5e2bc82d686fb13541be40ef856e03ba474c64f22f1219e1f48a44904f1704534448d80521232118c2311d991f5e059886687d70fac41344638c5a1f5a02cc05908c5238611f902c807f036c01f48d580ee3caa469c29d152d22f61fa90109163170451b405d80ba28f200dc02700351e662e28798914713347f1439182b60e42443c5c11609220e037897490ff033c7d940e5865a039243dc05914151c062698fdc891b005424643cf8c9e0f3a118c7010461219e19191e48f1b04ac3c6401b8026006a01cc4770071214686f9120909f13d48b5457d8b1215f2417c35b06ca118236ec3f70db920965928b3309be2cba3f8c5b70b7a101442741d3897e))))) (q (q (q (ReplayFast.packedGroup 6 0x255a23ec5c50046286c12b81cb0b92179c33f847d1faa2cd40da89bc870f006c2ca899280370e1c38b8a2900ba16242c5899f0b8a191c33287891cb22a0c8ab89671cf2006c2e4869506f620dc30c4a838b124402514c7170396017478947178e2e26c452d49df801e277c375869d062e0c6459f47178b12162c0088716941f008c56e4a0780ba26842ca8ad093bf3c0400749d98376003a4e7c30b0ac926c62ca8589132523ce31c84eb11e6297a47cc29511f10116022804902e90cc619885eb219526be1d48bfa92f708a413690fe91b3028c04848b9912a06840d289008fc746fc010478b82aa094233fc307068244a433f43a789b62e620e5d0fb0046286c12b83a7039509be13782ce8ecf197c53884b30f1515fe75184ae8afb197c19987e2881717042ee8a9a863f0fe430b405d80ba02e212dc96f171102e62be89b10afa15fc4d7405d8172198481588b9056a0c54896902f04b6108420f831f00ba1d9a12dc8b9017240ac330840b0f86096c133c00f0e61096e01185c104ce176c590861880bb0174259814304b50c7e0118a1b0bce08d418f81b51fa9102e3e1840a917302e48158257064e0ad418a912d205e12cc74d8b708e6327642c4858b0e2d1b8605091c0881b011c0ba440b8046286c2f389bd062a3f52193c5c10bb6185a0e8c331046906b619383290469043e597861681730ad481581d10bc60e1c2e480b9021e136439881ac83a30ad40e842dd89fe065c26341d1817225ec3308663021e128c321866300460bb439888d903a22a0c2b141d189aa18e43ea845c821f40ac85e80b912f6190c331802305da128c398810f11b2273c26a813f086e283c4a68b74821f198c17684a30e6238ea05cc663021e0bb40e882b52056178c1c384710b9219fc1838661017107fe74d82f883a30ad4815810f03a2146c3308a070c2e17144bd864309a2404c25984d908e229c417b8a29070d07468158661140e07fc16e82b503a10b76052841f08190746815897b09a2190c3308a0703fe207c2eb85630a7612cc8a4840a821f25ec81582dd0dc2043c2f18386821f25ec81582dd021e1b842f2866303a2008c33c82b50c861bc421b86210a022ccc2b8410f8cc2331c08788b88dc3198450381ff0ac6277c087c43906b6043a16ec4d10c7214f44a68383021d07462688661004614ac3708529083e2afc2f383a716863d2417682dd03a20adc4a6810508b92afe2688529083e1b8429586610046281c0ff82351e92063c17682dd03a216447c4810e939f0e1c34a85950b1205144e74aa1856a02e251cc23511ce3f6a4ffc5670aca100c4ff49df9cc6277c1cb4a078ace256c2b2862d0a7a175c73180b713bf0294206497b8cc600e4250897a91b3070c6de91570fa6162c2ca88d91669102e011823508421874205852c92f70dfc33182ed1c6221542c5859514b5253658d845c8dc31b842108bb115f9251e33a8618922f42d4203883090d30ad418a9135225902e605c82f8904b0ad43b382f88f170ad453f832b0ecf3a6c17045f78bee17d411a475f863e08d223ec4df08fa06b238bc97b060a245a00dc7891cb21e2c3b38141099e006c73c84d91fd221a43d8863d04260ed4070901b1f76063c20c89df0af51a5641284dd09c22c9a160c117058117be0dd90970e2e1baa133c5ef219e0ff47d740ef84ce251c87a80ee892325348df40ef81de2c1413389470cae190c18d919b050e15b475c8ecd040e1d7c266884f1c9612442398695046a28e44c3475f8cae0a1c503831b04c240e45d18e77032e3f5489b4571856a065c17c44b78636197c85a84b71061099e1338a62896f2d9c8174267928e2c14077857104ce28945ce42678636466c32184d10836404c89b875f096e3c0472b81470726099a3afc31b09e22da43488695069d15c658280ef1c96295c0778b05128e0c6c7ea819f0b8a066c7668aa10ae21d7c52a45718ae22cda550cb0506363f540cf80ef0b8a066c59a875f165128963bd8a249507100c2eb4a258c861354512475f88fa1d7a2bfc57f1679251e51d8303128d230653a84eb118129e62ee8616928f251c0778b050ef646aa4a3cadf128d281e24d90be93fb085c34649ef8cea09524cbc9970d151ba607686e8934b0634092497f814a02d40df496582ea011c8184625863613540dd81b7036225940ad86251d260bec31b88530d19259622e863517451786878831b233617840b8885182720a523fac1b7036239dc4298a828bc30c6c124824721e2057417d4345868a25821e8c5e117a60f441eb8be48fc713c434747c58d1e466434645a5856a0cac2d280e109f1125e32b89970219120674d8abe83a702cc55040ef94a61f8c18d919b01de3ae483981d3092e0a1c32b8261090215b432087c503d244dc0cb8b6716420d3c5a28851093a1fd44f747c58636466c83986570ada3f5459d82568e6f15d452e449789e212dc47c89aa89030c6c8cd89fd03623f5439b41d383a6475c07741d38fc60c6c07790731d720a1c32b86412336106c27881d301ca08d40de834f052a2e6c5038a790f8a42fa0e9c7e3063603bc83984f10836466c4bf82e31d720a1c32b864109d206ec4868f01134a08d406688bf211a44f40748c1b088241ac2a3848081df1f8c564831b1d9a074c5b480ef22c9074e3f18ac9092e074c18d8ecd2336) (q (ReplayFast.packedGroup 6 0x164c16b858d173d2e3616b831313c12c5e06b82aa9623403422f4a3f9e6a035451f4b0f81463df2566c2711d7126b64fa8dd692cf1eac5428eb891bf237c3e890f3041e04a4602495387a22b344d68953161e2c5c4b38b10971707dc08b8d1097132d5c1cd4b759ec241843454b7187f6043215bc2b71d511de63bc835096df101c7a24b67880614b2465c8cb021925b636982ff0742052c6c6814b2106347a4aacb4504a91dbe83f876f05ed07e60fc834c882b255420a896c96c7137475e8eba96c3062c0e34a499d5a3aea4b1c1a112c521a626e89b685b30b643308868915329244544b57843220ba5a7c2890799012e26a810300962c321bac37514cd2d061c1845e967f0dfc028442d899a10dc2164b3d81b608d420f82a6967717247d74b37832e1f7a59ac5bb0b7a100402d4afd80f201ec03b908d04a523f603d88fc954f04f417e4a9d872e398c20187f692bb080c4ae40b981721e1a51cc02d222524de773866c83a7065c0e941578c8610dc0ab89368f530c6c3d446ef88ba2534377845a91f301e451c47f5880e1fd2248c3ff092122e62ed8a9c8f3b027447c45e18cea1782374c337117112de25b912c8a6b09c429a464fa12e2a9a192c64f0f390b8626686e9200909be13782e0842f1b6c38285dd0b820a64150861717260c9434686fb0c6e2cb474940a9922e42d4418865f06422dcc054902f056a44b42b8821b1cda0a5457e821704aa19c4598c6f1104929f61108b130ff51a66267869890a30bcc846466396ca0c5453e902e8173088404b82fb142e1004428406585d60d4202ec05d0172198c032801a95a317044028ad0965309fc1a74b2787860082551caa310a5139e32f84e696371a2c7d390b6810f030404349c1938214c216cd02f225a41fc0c982d8960f1284375443189a210c216dc2db1e320b624dcd0d501b9104e4e984131371243631b890c95fb0c6c1a78e8516d22d1257ac19704692bae83f91ca95bf45641a082f693db11fc4f6406580ca2b2256ecc4b041a317a568c5db0ffe221c13a8e690acd2afe046913a955f0144077417f82fe08d2199c47b03bd074619981d0954702848bf4a9b87f60fe43484a7d84823c024facc57041631ba2f8c5f30be208d2191c32313e903e631d80f8831b29f4092818d1fa9284e06d842493d3272c1a7496783ee045c50948cb93ee17f2159c2b301dd1676465859c92bb10043454415882a10444ae46d395d627a4004420984121b4c4b3435786ee0d5a541c18f0d1d237e46f8c2a91c704a460648d191c62342534c3ab01dd239647282f8925306a40d089288f9302cc11487c8949f40ec80d819905f1007e3fc801f20350cd617b87c9066924462318910948b02dc1044a2da0c22c0430b4539914614e2514cc85074a321a50fd03b15861a6a504c18f1549281e05b914093ab153c2a68e0a936318d4319836c920718f44d846018146029430048cb91962dbc1b8837516ad232e1b9837516911d8e45c88ca8dc73c3c5c6442d8ec6130a1a9c42d06a61b8c26d8b8690c7136c5a7452b8a6214ac06d8f7f07f2109a3aecf7f08450ec648183b1076632421d5c3ab0eb90f561ea88631a7d26ee5f7820b17e126064c0840f082a26ea4c0c9d5082226da481cc93075e328a46ec4d506fd235e4c0858d143d01962ed888700ca1ffa468c8dd11a2104c46b48e59d360b62471c8e51206104447149119cfe281a47dc271054d23d647a88fb09c22442472c40f082a2392503d0610b7d16ee2dc85bb00fa29a24efcf07208e0d3a405cc5d101631224e5c0a3016607022cdcc45189a166c61d49c7846631a24e0c3f90a5526ce06d8f9a8d7731e435d8c7c936318ec1b6499f9ec2418408640b1899602c235dc3a118ed144e87391d08263144c35d813092830cac4a0496981de29924b3c27d0d19255e2658a44929f133c0a08a72929701ec03b8252926f11f431f49158346282247fc1a10f111a66246869891e73cd476780671459232618189128ac3048c81d8a7d0ac117462e88b449117023411a478b824a40ec5468aae8f13253c0d4896c8cab1e2447f88c9160d15c619485708c1742ac30543e9817226ca063c0c707d119263248654818b03143c541af818a06ba23ec63708f907f629f81fc8f03133c800448d8056123216ac0710f01047e16a811e91030bcc5b34879a336293a072c0b301c9030e0618914804b05f4012478b87ca2a8a0d7c17d035d1e264a58893035225a2398c303111624da23ec63d08fa2a5238bc35f13951c4e197832d16c11b7e18d89fc88df06ec269846f117d1a561dc8f008cff22047e488788ccb033c133425b8c7a18dc84e895a828b051412d464b809205b2323c59b0dbd185601084c48a8f18c42a3459592260c144bc41578996055a133c78b049d006e00d80b882af18cc479401b8036055c13384d50c86198c40f8ac882af01744d882670cc62b240ab910084cf198c56489b12356099c00d84d10c86008c33b871708e21cc44ef86150d3911f6275917088631884296438789a217147cb42b38e2631f20abc2eb0395006e3318ac90036008c118867101de055c2c4859500ba281c4e0864b1d9a42f432e85e313fe09ec26c89c710aa427421887728037198c564847700ba1c5c2e2801b070e2d045948ad108fa2bd418482b309b213845988303229a) (ReplayFast.packedGroup 6 0x47c6af40eb819233ac00186370c7a02745e380350066374469880eb10f505de1de8daf000618ec31b80a1178e04b40798d5e815f054c057413783ae07b2083c003013a08dc6e8804d1705039e001863b0c6e18f45e3822f174e37da057c0af1a61031e1c98d8e8007031c0c18dff0dd233ac62980e71bfa177c70183d70c6603bc00140e7a1aa314a001c0d11b5e177c70183e50c6602ec05086e10c42140c25384170e3e1afc38886a5030e0fac08380031c0234c425f80af01ce363c0bb8136830f02ec0508107010a0fac32640c3860e0cec06183491031060e38180c70bbe380c5e380a50c660a043068f610bae29842ad861c818f177c7018e07018e142435c40c79c0e15ac6ff86e919d61ae403780570bbe380c1f386330176031c012871d082e314c1e983d71c0237f402083ac818f031c2ef8e0307ce314c0698df904ba09646fd8df703061c7c38886a5030e38041ac83d307da17520c3c5df1c0602ec05185b3030e141c6e881d504560bcc37f8088830f0f5c28b835d1bf9060e31985df0e1a380a063ce090e0601bc02b85df1c060f9c31980bb04be031c38e86ab0306061c2e9456b9c0e1bf42b58e0106c6314c0698df904be096470485171bed1bfe0a68d8e8ad7177c70183e70dfe1c7c388856b0e0737e40698c528ad7177c701825d04b237ec6fb856b0e0637f22b5c56b09521752381c0a51f691bfe31985df1c0602ec20b83d319d603343868df88dfb001c37ccceb0dd303246294007800e1ae66d783bd81a2314a003c06f0bbe380c70383e70c66028c35c8703004a00040038c5301a637e473f8e0107a6021c1de822b046e08bc2cb8dd103aa37da35cc6330bbe380c05d871d082e0f4c73f8e008ca73ed46ff464d9a6202bc70046338bbe380c0528633075e3ed46fe46338bbe380c6298dff074243546fe4601808218041e983ad1c0118062838ef91ba1177e06a8c52815f05240a68d8f01d202ba2eac2f31b1d174e6c78e9b1abd16d60a089da8a230bac0fc44fb8f12226220ec6e90ec5099e5b688530839025e2e18221142e025c589864d08021804735826689731edc4774469968a1e62022c1bb09a61e640228724850b13ec5bd842316a60dfc3da828520290ff649b81e887e301741f843f3925e2c5452943f187e214a426986750c3e44cc14e86f687e314a433a852f0c3e19a4337865b1e810c36234880a85b3120c329422d89be1e14474422798620ea461942258d721a220c9c4a709ed062608d800e82ff2e44203852c823701745018189205e089489683150b8208b42d982d9056a1ff459081430a2205fc2ef8b7303d2181411390f5066e160c0c9811b1bea0c340cd8352861b04244618d2e83272ef46ed86770972064c1a38da51bc20f1c10c889511e90b6630d8a4b069d046e2cb82bd02360b620bfc7fd0ff21164590817e823709ac1f98f230cf6046a16cc26b0b2e0af45e286770972064c6ae8185061a1bf437f82d907e239a46f642d984d60ad42e985d50a96403a0c4c5df205e08b42d985b516e6280c0f485110b821814113912d062a0ad487a8597066e0af405280b507c2209c1fe83ff0786017416c81470b060d1c00a8e7114fa0d4c6fa81891bc1177e817822d0b6616d45b98a0303d217043028225044e0ad43fe912d062a43d42cb8337057a04e42ef83e1104e0ff41ff83f500ba1fdc2c186330ede06246fa8df10df236aa3b7cda51bc2377c37cc5091561062613585d50eea1be4186818902f636a22eac26b0baa174c33d854b1bda1dbc2a98dd28c6741c40af8bbb0ced177e5cb8563836e08d2116ca03056a1ff48968315139a04e42b185df045a2c847e04563a05e089c15a8a03110e1dbc18a88e50b8216dc319856294fb07a40cd810900ba230c5f785838b06266a472c315056a2392501d0f51591160e2c18a02939b2dcc87a805d0ded25f63e585948b5712d427b4563856a2bac412427d947225f20e2c53b110e39fc89340a78c6a19a431a8afb0386135486880a7087218f431c8643089a331c2eb85631e3609f431a8afb21a218f432185d70386135433581730316273451289bd154a014407788ed0b560bdc1648334814f029c3c181c4814f029c04e84d11f2a06fa46dc2e50cb60bb2137c6330c7609bc46d46f198de083c62b44679c22119c6b1415581960552167c27d059e1bc4162854693c318242a7820f13c123fe0ba817101d22ab2366c67504a6095413686cc912b34ac0948d568dd3225437481a316111b167a886c48f131e240d188ff161527d63ea8b0c8dc731ec64084a9183d0516371814516fd26b661783a5186102e618d80b914f901867fb863b00c124260a090ef0c620bf23c8cb5320891b8e0a286e288d326b43c8820b13ea11a46024791988611a4601478d831e064483942ab81660aaa097c79112121e340978c00921324245f64bb5976a35b46b78ccb013e35aa5e8cdf31c56082c70c4bb5825a2ed24d6c9ad08d230225dacdb519ba36c404f8db29763231c47842ab81420aaa5b3c5d711d62d9a5a0c12315f200540158b40975f02dc7924b9b8752321a5ccc6130d0124862b9892085bf434416f4b618b8a3b3c79a829f04a92c5e0ba8b6102e5071e0e380b3162d2e363e88b8d025630241078c04971b31741078c728f9b09d43e6824c85130a241e342d7971a))) (q (q (ReplayFast.packedGroup 6 0x43b41d788e317ed0d6608b8c0c83830c6c36f90f10d1a028c14181c0869311fc40b42638cea1da2075c14101d50576131815d12fd060e291818285d3262c07e891285bb264c2b9899484c7062c13141078ffa041a16dc7ad0f990b1e1ff8b2683ab03c40ea405781b2015a159c5c114f10a0e0dd87f485030b14575426581421e72111c1bb171e0c54817912d0236198c7809159044604e43b38b3d08620a9a0f5c7b9028d06fe77c8b6082af1eb472788d28277114c1bf40ed94b226442c68aa8818b0cac15a906b1f4a29fa058d1cd104902b627580ad147a006c06280b1083644ca062c0ad0bf213ac51e81ea816302c43e340ad815a02c620d894105c902b63e380ac815f02bc4ac8970815f15cc2bc8972815b25040568a8501d902b605788f70162255c27580ad0142128434d88a31422065456386fb16f502b620d82e901da02bc47b80c50162255c84c8b91015a08d4250842101aa287c42c8451114e22842c788a4815b03b405880af11ee255c27584cb015a17cc31a84c1158e099425040ed89d604341f440c589d6132c1fa83fb15b502c606280b1086e0422058c0b10b5e11f407686410cae18fa076c4cb016213ac4588ac88163031426584eb01da02bc47b815714be0fec09d80b082af23dc27584cb0c6a130410c915a827702bc275868f015a297c0ca88f90bf9031651580af11ee132c27580ed015a297c1fd80c509822a5409d88f9163616a478d8576818b050431780af11ee297c1fd80ad09d6132c26280c5163616a415640c594ea02c2057d09909d6132c0df80c50372056c54a84c50c6a02b44ae80ae818b132c27581570c6a130454a82810a52292c1968691018a1e9c3fd4281899613ac0ab86350982403c0df894105063bcc20d85270501055e0df815702110a0e5198108837f13ac891909909d6132c0df8283092e28cc88f848520e6267c293805b01de034459f4283837e0a0c159818f083606fc53a801b213213ac38089ab01a20ba446088c317e90a0e53a84eb09960a0c52f42b3837e29d427584cb0d1e0a0e31a8021098106fe0df84eb20e615da140c2e9056509fe02e88c2837f06fc06c80d1159228cc4cf8b3f01dd06fe0c7841b213213ac13f805b08021ec40df427f89d60434564426382ba174212fc5f115d909668ee91d0845f100c82842259cea0d0c83941c58bb607120ebc89d1176163445941d5858e048a0e4c3f30aba0e3445b41af986206ae0948c0e830f08345ec41838a4a14641f8417986320d3a0bbc9eb1305054e5028abc829b160c5dd411f915222ea083c3b905ed03ce114915921b503862e28141099e207c53f8a2b0c6220dc3a8914d01c21c4c3cd8abf0c3503ae54782fc81cf0ebc5fb40e381fa289a019c1710832033c01940df833a1aba064cecf11fd031e5cd8c88818b1bec01040c3963e2dac2c689be817f133c2da40af968602b62758a5f04fe1a3a044c2070cba4272043c35111f60d32042ce170aa2391202bc51f0dd900ee1fb80331e7a0ab4048403381361e52012c2dd09ed001e350837b0075001611b821104be182405f4003880e08d2000cc531e6a1be40028e07077a36bc2ef8e030a120f9c31980bb00de001c20b871f0e3a1c8c35286cf000606bc0428001006a00946e88c531e7e37e41418088800700cc69883bd1b5e000c0508149029a031a003c5df1c060f5c0038dfc8067177c70180051c0e0ef46d7850907ce18cc05d803302a6015c6fe800706f20212003c0030bbe380c05283d3219a3802001c4a70df2000c003814918a603440568dae800f1ae43748ceb0bbe380c0028e0707ce000c31980bb014214240be80071bf6021c6af80571bfa02bc27187490d6e037c698806718a502be0028e07014a11ac329405787ae0de43cf4007800a381c2ef8e030dd233ac00381af06761c0a003c0051c0e05f42ef8e030a1201bc1f3863301761b2436881c90e4e13943be84170cf219ec30283d31c1223b470085b304c6001c35580571bfd021e0788b5c800b314c04383bd1b5e000c0648ceb000a02b60a98d31007a3a32002c0051bfa177c70180c919d60f5c0698df900060ef46d781790c661e7c35186a90d7a1c9c4338e09015a047c1788c0b1abe038c6c740ad8bbe380c0648ceb000a37f43cf86a70d9e034c6fc808700060ef46d781790c7618dc05d80a1178e37ec1a4833b129206ac07982db1abe045c4a24087800a37f41de8daf0c66177c701814918a6034c0648df919d60f5c3cf86a90e4e219c70482251bf60d2419d8af0800b000c1de8daf02f218cc2ef8e030176314c06980c9008237e4675806f000a38147ce8dff00ae0f9404380ad00ce34c40b6803301ce020c35180c30d5637ec12f86891c1102b61de8daf18a601040648ceb000a381404380d31bf2000c31985df1c0602b408f82f11abe363c3cb8600815b37e46d78dfb06923ca2043c149029a054c6c78d3108ae41a2002cc53019233ac0698df900060ef46d781790c66177c70180bb0142142c062814d015e363c70080e707c6021c17a8001000a02b46fb40c582ee314c0648ceb00060ef46d781790bbe380c56086d10e4e041c075835b06ba37fc70083d30189041e2ef8e0302ee0ef46d7800302f22b0436586a50a16314c0648ceb01a637e405d8f65010a041c1e9835d1c0105e60bd81791bf6) (ReplayFast.packedGroup 6 0x9640bb882b10822214530840f05b20c1c18490e110290b6626782d9011a023c038807500e6367c6c98d9d04ee182c1ff819d0bb105de047817685b322f421487ea82ef133c03680bf0c16123453984d901c610f438d82d9103620a40bb882c85b3200c03a807305b220fc40386510612442216ccfcb02ee1c5488b881284b3133c0b1808f00ea01cc411886f10ea096405f860b14e621ac25d85cb0b461c6c3b2880f0f4244fa12cc06d098e10fc21e80e2844b01c403a806f110a219442d83db1f9e3c42105c803043e082c415421f80ea01bc1ed81770e2a1bcc423420b80e2218440a844710ad0816320807500e6208c435886f10ea168c3b287a1239e203c0a0865b056a2d3a0fbc0751082211441f8623028220e20b1c16303eb190411d867683e72e0485b41d999da343c2a98d0682b3056440081c902b22004004847103b208ec0eb87bb1e3603f42658ec10fd907660ac88010012126c3f341c9847613a20acc1c902b220043f6807100ea075c3f487e1086a136c78882590e821f6c39c82e305b242a43f941c982b221cc42e884d001211c403890f503b2203c32b903909b207220ecc87521ea203c426800908e201c427081c98d661eca0acc80103ae0024238864100e201bc0e4823b21de03b43dd81a301fa0564363872d08921f841b887e483931f9c11d8804834f0ba40eb417780ea01bc0398ffd07b5055e2c58589130d055618b89e8825f0c743af412d86061eea095d0ed1865045678b8254822701748994053805a170c2a180528223170c0f681d900a7087c02940e3805e2e0c5ac40c1852a0d4204fcbd503d9014e2dc890f0b7900de07681d70e62068c49640038322000a019c4990c922e1a014c2eb00133d540718067077a038c088801d1dee43547628967005200cc0eb849712a23b3c228812b013e002468b8d4b1a66350c6a3805300de045408b811301820f5c01b83e506aa2b540f981f50d2504ae0718111005204ac23286571d9e43740b68197174504ae89c8111877a00a401981d7092e3b14071845112a23b3c86a8e9100ce3cd477c8f371dee119400e80170dc20de427282050222082c4f1846681c7038c019802908a20dfc21183b1023f296c2c38a6081c700cc1bf803300523b14095812d161e081c07187b9209a04bc0eb40e39d8a19bc1de8029025604b45808b0f040e00cc2cc845102ae0c341a382a1023e038c0eb412d8f860492095c45107621cdc52d4033806604ac0bb411f93d6079408f847f090904ae86a8ec508a200a4019812b0cd2196426a864116a604b410284310eba1f2a096cec50cde1144019812b0cd2196426a878b16a6075c10287cb068e20440968a5d03ee288a095c79102ee00ce0198791025504be228866f025e0d1c5c6412b80661ddc588403383ae04ac0aa803305c23b140e4845f15f2069a0e4cec5151a00cc1708155034f00a41de8ec501da25d423f8d7f022e24ac0d18dcf09c60892095cec5034e072486a870716821144337812b03ad07265a98f06834f069c7aa847c834f4354228880b00520ef4076847f03ad06360f2811f034610aa0aac033227104465e88d5b08d637aa019c0290066133473e866881c704446ad4033805200cc377863d086e3a4c27b40339cda253441a845c805300a42688033201a1bba014c0290067134c0dd89c10d3a1bac3208033055900a63378ec50212038c55b903b024604944d28ac312a200a400a802b1d2e028405a852f01220e5c213834f031a3c2c3e783ab08560fcc5f740e39eaa0ef47628155003a39fc1ce841707760e6c58080a5003202440eb810912a6069c75a80e282ab04241de8ec502aa15740eb8a5d0906345c08b8a30834f120c5fe415583ae19bc0aa8ef702121144762812f068e069c3d681c8834f19bc08481551dee1144762851682ab19bc08484511d8a12fc767837f034e075c1f9812f068e055416d8556897f0dfc337810908a23b140eb84bf0a1628fc28b44bf821211441de8ec51df21eb40d3809f17162b3c23c84be8a1719bc08481d708a23b14285851783ba04aa285c4651e6a3cdc265852f069e0c6c310409f81c615740fb81171ace358c6b08cc9013e35920c3c18717ad141e5f8820d17dd13ae0c88b38844b0ef40eb80ed08fe08944ba8ca689cb353c6bf81291b9d138e1de866f03ae03b423f84511d8a0d1c4e582251e861d1c4ba90e517a1072637887d1171a072225fc3f317f9125e23c847f0185121608b8c1488a33d5416ec2dd130d05de80690d68223045c08881771892369c3c7812903d2345c696811702ed0ef61de898c851709d414543bd9eaa1142096cc5d025a3012095c12f068e04aa16dc3bd040a081c16d801711b1038e45780e3125511f63378ec503b9114652a8581152504ae095880a806714ac019834f0636037a218ce8907760ec220dc25510a209320eece4f03ba1b5220cc7b92099105e1cd839d005a29121a4c4350691055e7628f55053a1e640ab8ecf10150c9623f832487e32d5c1cb43ed96b625821f5c8db15f50f9e32f8a7f065629c4891819715461a321f1c4f11506270a095c3bd1aee04ac50543bd93762fca185c0ab06162dba1d6c27315990de65da8db71ae204a469a41a586f206921c9c393041a08446d643939b46083c6d041a5911222ac0d288ac86f324a448a892486bb)) (q (ReplayFast.packedGroup 6 0x47c78d80ca841328ec4b480ed130e288c18483370382047c065910114b6161c5308f5514d628942388a5714a607d425c41c194ba261c2ba8a5a823f296c08f81c1235507e61f586c08383032c33a8bab037b2bbc530411f930e06f42bd85c1023d06f64c3811f0196165c00484710cea19045d58a5b04b2032c33a8bab1739061687a80cb8196298a0acc22501d9055e73f87f10a76118a065c15714b502ee4d78bf881630024320829d0b8a0e3a054c2b913b901c600786f680df0ccc10440038636466c03780ad037606f405f90390d1a0394001406f80ae02a40378217063640e4141868c80df01bc054864306362da402b8f2d03f202c476680bb0d1a2e8c160807081770c6c51081f881632da418d81f913963a1403780a900ae02c43b580bf0c861a344fe82eb056a2cc2058c31b02b21f12054c0a9017e40e2054c057093e0c6c5b4806f0176197c4188aa1056a29c441280b105062c0c140855f04ae02a4275900914d102ee02b831b01760a0c063c0bf0d1902ee18d8b690a21015e32b9039001243d41a5851d068e0c6c75c919b050e1e34320806f00ae11948eb8ba305061dac2668f4d13960fc424880bb0196022426380c70bc6099416c829b11020982063d1d70cae2e8c402903921ea2b0c18d8679066e07042b4853d155e03bc2e38fe7018e08ac3e5898118e2097414686e70dea0c3c0c28c1285b31f1c87a829b068e259c23287ca84c3093413a406f8f5201ba10bca2b09461892037c06f042e15da037c6570f1a43d418d919b12ce1a3413083450be201bc06881b703d225f2038c07105d50b56849868e85373d0c51c90d31fce2aba139c2731651058e18d887921e2058c5814295852a0a6c278893c8417082c14a42c182c602b42668e4b17421a0c0e041ab83ae06ac4c342a98c3e19941284085810a153c2a68e0e85270fbc30e407580ea065c58e410f8c321a34087868a85230bac3bc42898f861e4a13ecb7d14aa16344e4427195e6269c2c68afe844f089c11a89ab0c3209c434642278bd20c7c7c641ab8256089c1d481ab17f109d6151897884cf134c880426584ae26f450d405380a61ab212fc85903ad096658c800e84771ffc1f44225a36a111210fc4ef04cd082e8438afc840b281c03141f796be2d345a4901f16a107d62b7837306e907ae26e84e115b1076676690a903920b244f841cb855242f20cac195032e41ca0e4c657217a178c4ff418997221a020bbc49b0011058e5b490f082c317ac14b861882b318dc4b587d70cba0c6c2fe86910ff2478204bc1eb225901be18d806f0bda025a038c071031212da09fc1cb21520b5c5824119934627944e489d1022e0b0426f8627023104b61898998822309d417b40c389e613d459040bf8cae02e632e83e880eb0fe457a4073863204e40bc816f02e241bc17d40718afa20c419090b5122e40bc08d885304ca1d9a037c31b017208843fd8a17011a0bec0cb85f080db0d0c0e14061858a4732029c05d00a5015653f84b52245014e0ac87dd025a20040ac81c900a61f7418087d880a702fc030864100da014c32b91b123660a24110807505e2220a029c06d00a602fc030864100de01cc03880c300aa04444418cf705e204fc1e582890f0e196c39d413f80c201bc03983f521a233cc66d850901d90446179822102da43441e540c380c202fc03680711cd201bc029864100ea0a441e683cb06d2100486888030e3605b406182f5169e19643f98e4f12ea0762061c06f00e633e467b867b19dd01d61498a17219209f2038c07100de01cc8e484590442333a036c06100de014c05f807500e633c416a82f3027233fc27c806d21a205d46718803018616ac68540c380ea01bc33d8d0d07f634242848339104501b6030806f00ea0b540398cf105e633fc09c8221017e01b427e80c31a162eac5a5880302be33ec671833b1042137441140c380de01d40398cf1207a13f46868d0b0cf6087a029c05300c20b540b081f480a702fc03080c300a646c40888291079a0da438d813f02e2135489e413f817e05845d58205041607da088c29307820124088405387960a4c0298fb0818701c40378073072243446678221079502fe030807100de133c5d58141017e0b540b8914f19a643448ef8fff19ae04fc66880c3074203ba09fc06d0f02050416a823b227a46fc267814102e21e0409f84c3209a18f412a8b5b05f1030e26781710d360644216406180da19040b1806102ee030c3f74177811a023c267884f21de182c12384f305f60cb411a40c380da023c04681770c8201c403a8073236636441238b6506c2030a0bbcff704420aec17d832f04bd030e038807500e646cc6c88d8b047e365c19e881b1042207454b882880c3058c038807500c217143bd8a6b1006030c41e883b103620e47f784dd0e861d143b287a31f9239e441f8807056a3fda061c7ef00e201d4037817710ba030c2588377200d05de3f6807100ea01bc7f784dd0e861d1438c87650f460f747e48377103a212473c8ff7056a2022030c17700c2087e43a8225108901860b1817704b2023404780ed00da01c4039821f1fee170c03082210c760aec45e85bb1b260bec59a8b331b0a14246ca421f80ea087c41c8623107d0966038807510de20ac44288611fde13743a187450eca1e8c73c8815056a3fdc33f417782c6) (ReplayFast.packedGroup 6 0x25b443b83d5124d02c606e83af06f20ea405840dd81ba0e947128de5046e340a06ecd051c4e08dc6f440d7a17e126c1bf40d38212039c860858d034d02ee891865720720f6201fd0bf0026195c28d868f021a00fc4fb816322460f6201fc31b007d02c66f182371a0102be056819511ce0472009c013217d006e61084a9191d004e0098ef90936004c00d85270a42099c336837f0036146c24d80cb015e43042c28573042a42f42ae40af8036146c32b868f021a0fec01180af016210840e840af8cae006c28d868f015a004c24d85270a42099c3e38edf0212008c0658ad303121f443dc899910aa051c1c7401b802602bc4cf85f9003502be24d805b967e032a009d0bf093602ec00980db01ae034c14f80a500b63ed41cb913d015e134c43e40af8196126c07382150b0a430202dd0bf019602ec009849b01b6034c59f4013a17e02ec32b80130a2a1a3c02d8843050e2eba02dc67512960eb419782348027004c05584ef00b5004e065849b015e004c0138efd072e0e04028851b084e184c08640af875a195c11a83ed052a270c5cc82aa813702bc065405b93ee043432b868f044a037411a805b0136270a06ec10d0cae1a3c05a833302fd02ee32b88fd01ca09344f780bb01ba265c347810d0196126c0dc83fb080a14b481c82f312fe05cc1bf878f00a106e647e80e50cae093405d80dd0d1e0cbc11840dd815a13c410f40bba17e0dec24d80a501ca093432b80dd00ae149c28e81b90d1e1f1c08480cb0cae1c3c17287cb0586075c1748317017503761bd849b01ca27bc126865701ba146c210868f05e62afc1bf8109019609343e3870f0f96266442a838f8b0a1b4c48f437b815a3a4407289ef08ca019c050887d002a051c8788a7f13e10de61d48e2281cb039485f4231846a2db43a940e584621344269852101ca032c350865716ea2cfa072c2310a2a195c34785210a46134c35084d1015a17e41bf832f01c9039e0738bfa85a7032c00c8f5d00a108c685f80cb1d9e126c47e865705a602c442185c506fe08c45ba80510a36033c34781d183a20f62169c8fd217e0de4767849b015a195c1bd83e3071e14b4277837f01cb032c32b80511ece03940658051133e195c18b839105a6096a1c8c1090196217c3e5885503ae0ba41ae8d24871f015c466437b8a36033c5b8842686f33b3c24d8657042e0234158837f06f2146c293842713ee17e458d43798cae0f8c03785f90bee08d41968eb880df032c5ba8050801b00340374377801a1d621bac00d0afd031600680c4811300340444007801a001a01dc00d00750b3e00682ce86d300341fe426f801a09ba1b0c00d11d50d7e0068b66856f003415b400b801a002a1aac00d20150ac600682b08697003438b433d801a0e6212dc00d04b50cee00687a48667003429a4323801a11ca18fc00d16310c760068ba6863300344d442d1801a0b4218bc00d0bad0c4e0069012861f00342ac430d801a227a184c00d17510c0e0068b4685c3003452142db801a12ba0f0c00d03c10b66006881e858300348aa42ad801a3e6214dc00d0bf5077e00681de851b003484e4283801a3e3a140c00d0dad09b60068f7e84cf00347734265801a0d7a130c00d1d010976006863e845325ac191822884b30fdc1f84239936e0edc4e94225801a19da111c5dd0d15085e006837a8413289421141f58d76032a0edc58d019507062c280ca837b15e40654185892a032a0a6c00d0559014e3528052823f164c06540ef862a003c7f98f0113b20ad4817912d15be238409e82230c5103264c78a9e80731044065400d829a017401c800d0ce6190432186711df23b3c06482551186047c077414d88ca00e208fc643021100e63208643029a19043218038803728e41cb400d823e0034065864107d22b2441b85db0036235a08fc641023e0fa20a6c4a11765047e31686410ce22fac73f85b71e6e2b2400d883703d2160c5d6400d845607a4115811f001a190456481bd0476006c2c18bb71d9e2eb2006c22b0c8205340c28ac90476184c00d8beb0b0600345d641858c820fa20a6c64107d2036c13682a70c2618b43158beb0aca39fc0ed905e823f08ac320814d04da047c06d8185054e184c5f583e8823f27e4115814d04da19cc3208643023e41c4298805f04722f0a08fc11f0c8611dc5e741bd8c5a18ac3208ac907d20c9c8ac84b30d2d0616136859f1cc639fc3b88b01005a2b4c4438228829b190c1bf814d0c5a19c40de81851cfe16f43208643003616720dec0cb0746190432181bd046612845e141bd8c82190c2508bcc830b2f041198bca829b2efc1198bc8823f19040f4814c81df160c5dc40cb92d22954065811f14a5032e0658a2301de085c26584d314ae24bc2708f2103ad032e065822501de0cdc1338216823f03bc268821681df03bc08f8b65030903be07680ef14ca294c0e08a5b019607d40e281bc83eb082452b8a5b0af616640fa8a51076e21b2112d0f5147508261128149030b44040c28208844b047c065864121de24ba104ca5b03ae032c077811f14ca03b4511820914aa3c6c5b284cd125e295c28989ec8413082451180ed038203bc532865114a6032c0048471023e190411290ef14ae29440fa84dd1e1a21b439483b5076e39642bd8b3b0cf90896065800914a6075c238892f07e6068c0fa8732842f)))) (q (q (ReplayFast.packedGroup 6 0x2b40578027009102be3da830c8093012487e40ad82921f3c1ba8f1e813f00ec5928fa91732007c348409d8e0a1b6c06d8b9281330c6c00190f115362c82046c033141902060a38e5701ea020203dc03300f201ec7c080af0efe2832041c1e90e1209d2040cea304b90196419827480bf098404f40499242020c378403b9d9a0c6c2f18049101a00ea024c1cb217a012402f80c309e62d2c01d405f8092072c02f85c500ca2c8401dc03b02fd019685e805f0b820124065865d0bc600cc20189ff0ee6077c04081d9019215ec032817a810319747668321068a277a032c05d06e603b404c817c80bf3b3485e8049165e178c30b40498bc600cc04e80ab084a185c7c080331d9a171418d8a0c8067004c019817a807f02fc3474033802600cc01f80bf0026017405680c90af614dc1db819500921a2c26c84ab0e821d0c3ab872d0e321d9484880cb03660f74361905b07d20ecc1198a0f1e1a058a024c013009100fe009803f0093178c1f4403f8026066c2e2817f1f7e004c05c40338bba02b427380bf04461a3419688b907d1007e00f818300be2894089401f803e08ec01f805f0b8a007c024824f052e0a7c4a581830066019419a82050c7a0bc401084c880cb06b408982c701d500ce02f8113030600fc00f83070af6017429b803305fa012413182d880670abc15a8033028900fe2e2801f0092093c14f82531296060c032805f05b20cbc19580bf13560b9c5a5868b0ea2472420184d7007e098c047816b024e0bf412f8f9f091101fe20780ca8093007c11d805f0226007c2e2890903c615ec02e80c9009204cc0dc817b08660d5a024c05f0226007c03282fd026e023c325403f85762a9a019c0c9030e05440198a6c803f0fa40328049047e0bcc0bc816d044205c426a82ef00be0c1c0c1857b099e02042e2807b053e01fc046834b019209dc00f8329035a179430b8b2f0ee206cc2b3870f007d007e0328049047e0bcc0bc816d044205c426a82ef00be0c1c0c1857b099e02042e2807b053e01fc046834b01920b9c00f81b3007d023606480fb07d21984173801f030e2aac0e4407f865e02fc113404980be044c02480c905e60194267808d02e10126110805f0196087403285c5022601742bd8213004e095403f804902f5023611082ef043a0bcc13b807b0306017c4a780e1099e1234046808f144a1854071831906fe06742ec83ff080626c2024c537076e42441b98388804f090c0f68049004d060e2e2814d02f10196032805f05d90196032817980be044a032c06502f228940d9837f18ed05e6032818f00be2a9204bc5c50d6101960c182d880bf171402f8001213e0a7412b8a1b0552107c2108279046a06d40bc405f80ca129402f81bf012e09fc0848bfc812f1714032805f094a06fc11288dd0366324a032c77b00ca0e1c04b4065853a171430f829d03a6036403241d3853a0a4416c409785b240bc896831504363f5404b8e85031611a20e8c6e50191017602e8aba839b01744cd407180ba01c20e4c05d03ed00ce02e80328373017454441b380ba16720cac05d0eb5061e02e835282a301740a8417f80ba44120bec05d153105ee02e8a7682c7017450c414580ba2b2a08ec5730195015632f832b21ee15c476682b505f20b647368055056e051a085c437019103fe15a825c81cf17747c0810e812f44b4266823d0316025a072c3730195037650880c881af27d412e40d389820322060c69b019102f631c826e8177063c5ad895481070e9462a820f18d9014e73f8c1b114604340a2404580ae21c201dc6572152072476690bd0bc609ec164830304b61dcc201831680630dc4065402784a20bcc0b6400189a60004022802704923c6a013cf01008a00240dd84d311e6032c0bb837f004e146c000803105c6199c047808d0562425c78d82d90076109c12381f307f61a6424482fd027a014c4ef847b0605014e4e782d6808b134c16c8ac88063134c775824904490006022800102ee2b22000c1bb117e11bc0858017017600044ef83150e41000626988f3117e44f405d8009153a425c02281bb02e2074c237812116560ac4065837f004e456c28d8369044a08ac0188eeb187e2f7c060864f185a32046418001048202f41f0817d04d20734632864718f500c6069885509a623cc45f913d0176002454e9097008a06ec0b881d308de048459580cb06fe009c085803106d208ac0a489ad1066061c1058b91068202f41f0828f1452020c135817b00a5034e84b804509a606ec0b881d308de02ec00488bf227a2a7447980cb06fe009c085801706d231dc17189df01a6106c78040d39722159c16b40bb808a2b22058c475019502be18d82fa80a302fc16a403f9c6638bc2548d98804f009c85b849b01a5009e24d80130a2a014473f8f5d08060d9406981b3227a03fc0b74013819600fc06b80b100a2009c05880d7217e02ec28e84ef09e200fc24d80131eba3d9c016801906ca44f43e3865703ce02bc42f83031d7102be06587cb03ae21541ae8c2e804f02c406b80bb007e032c02880af004e3d72057c3ad017613c42778235019a02c406b90bf0a3a00fc065849b00a23d74015913d015e05b406940b1817613bc2788efd01620eb449140b1a17e3b3c06b80bb0a3a13bc01f80cb0936004c0568ef9003a02c47488067002a006405783c702da) (q (ReplayFast.packedGroup 6 0x43d422b844d09aa02a42e1853b23aa09742a38e7f06b6306c17a85be8153017400487b5039a135422681c90cce017c0e788f321ea171c05480b7051a1f2c04c89988153017400484d5089a0724333805f0286073c87a84571f2a3ed42a3829b011e0584126821b0151050e02e81770286072e0e684228287072c0a141cf80ba0724004845709aa0d1c4b241cd80ba05dc51241cb80ba00240e48667089a43d417083bb09aa23cc3c5845706820d0c0d587910f95050e02e80090392199c22690f507761354479878b05c2072c0a180ef18b6322415f8c128397303c62b8c87057e050a0e4c05d21520eec26a88f318f2008c09341bf81020be20dcd0a900b9046613e89d108fe04620dbc9011216137c13e41af835e143448241af89c206ba0dac27d15c6137c57441b38a8a45642aa82410c2d06c60ad81c282f305e48af41af89ba23c20d6c05d001219120d3ce7f01a5066e085807502b606dc06080b9032a080a069c10b01a506560598ec6832311e452483ce831f06740644187876e1b0c3a5836e8307060416a819282ff3a141f8417d84fa13841d3412781de31f204cc11f0382264a039c0730132030a078ca4f01e2049a0bdc081018505e63e48ad682db062c56b414d83220322097cca109523292083c0b7051a0c2a074cdcb1b8e12a46c640df8b8e0532054c1b10ac5027e526870a80971e0c26a8081021602e4054804b013e1cd206cc07711150336123908c81270bf417d819d2065022e20080c4810f020403d80be80ab03a456b4007800e05b4014c1a703b64302003c0fb000e00a400081bb09a622fc29680cf010e3b3c0498b23002e006402a82e31366109c73189df0f960fec2b3812c80ab00a40b68b06805303ec0dd84d302de22fc01480a5019a3f0402a801301bd01560dd80fb117e00a4066835105d60004003909700a900a607d81bb09a605bc00388bf011600a474d8ecf03ae2164000909700aa0baa014c1bb117e134c04384d30052146c47981bb02de3a6c84b8b33000222fc1a082e30cce3e1c06c89ff0f963d840d540d98f560c0c13d825b0c720d7c893408b81f6001c0dd84d302de000445f834f11c245d415381970102041c48680d8805306ec014834f117e1a740dd84d302de065c4e080cf0bde00245624029917e1a7406784d30376270484b812f005217ba003c0fb212e05e40038f010116108420f83b8811703ec45f81bb02f2001c1a88f01212e05ec0458b331d6505ee07d88bf000206ec269816f02f2024c052819700061aba003c2990376134c0b78b2d0542000445f800720fa0b4c049417989a606ec296826d0376134c296841f0842425c34a408786a208940668249010d05b60bb805c82d730cc0778c3082c703bc0d7416191ba05d2041cd73025236ea011c05d02a2196457d8209004501360a8805d0cb22bec21140239f12017402681510cb2008c041800921ea11342a387b50535020e02e81510cb22bec041842281f319540e084fa810701740a8865915f6000c33481c51dae114c563808301722cdc069408380ba054432c8afb01061f0c3da8ad6810701740a8865915f61f0c02e81510cb22bec00186691da207140e1845708e23b5c43f804d0812008c041812501f2097415d816081070b041c1404d80ba054432c8afb084619a40e28453009a43d416c8a0c809b01740a8865915f6108c7c490a9161e011c020804d0032005c10082e50ace331c3cc86130b6220cc041416195ae1f3c0b08897111e22448b0888c82c324c449a8943125607bc2bd40d380ea034a02ec05d03b607320a8c2dd028f03ac0ed8ab4828b076c5cf41438286047407589a08287268c0ed8ae4828304dc4d1811f15cd04de0de811b81d6266208ac17703f1044e0c88180821f0fe40c040cb8742032a077c3a9019503ae2c080ca81cf0ebc06540e3874a032a070c38d01950366253850081a3129c22040c9894e13f2062c4a70795030e26180c8817f131406440b9898e0322057c3c3019102b60a180c8813f0f14064409d877e032204cc4ed0191023627a80c8811313cc06440818282032203dc4cf019101d626680c880e7132c06440718f5208a202ac11b01dd00d60d88072800b00d400240498006232a01dc0130b4900ce00186c4804f3b3c79a806701a21ad200fc9ad0195002e40885070252300c1068c048007002c00185c50efe185c30f85e916960cbc00f84f5007d007e001800b007600cc1f3825713e20fa2006c4310195000e00180330016195c1598070800700ec006801f004e19d40018322804f0b9433583e8803f00cc00582b3141a002c30f856d05660c6c89b90390542466c03a400d8066002c159800f0cbe0cac89190cb0ae20312005c03b0066007c00680270cbe0cc40e7832b056a102c89182f9001e15c404084bd0015009e00f803b004e15b41034027803e00ec36c400d803e17140b0800d0c6a197c044400d801a17140b0877f003e00ec073810f00aa184c7278311049d003616c801f007600cc2678a25017e0f9c006401f803e00cc3e1401f80662c3c01d803300f6026404e808d0b8a0b6404f868701b2033c06a89ef003e0fa4065803b0cae19a48398f61004e04ec02480ad096a0202013c033067613e200fc2d90b8a00cc34380cf13de422408a861901aa0364065803b0d0a007c17982ef133e) (ReplayFast.packedGroup 6 0x5dc0244043802e008c02e804505c6158402e8033002e002402290d50cce0b8c229844d006a05dc0298347139605fc2a38377051a09742b387cb0b62010c13a405380ba019401980170012011486a866705c6115c226803502ee01bc0d58fb506b63e740f480531896063461b405380ba07a405b81ab080a096c73f80d300a607044cc83270c3a0a3412e81570a7e06cc0a9859b13cd01be02e90d508ae11340378fb506b63e7405b807103b6014a038c377051a2b72037d0d502d607a40c681d70256058c5f7406580ba00cc00b8009008a0b8c22680650a8e0c24038406580ba00240228667002e08bc7da403380ba05dc019806500930124211406580ba00cc0048017008a435433382e3089a095c170879100ca1f2c096406580ba002402282e30066005c86a83bb0f6a048c12b8457068e01bc0d5403380ba002400b83bb008a4354171845700ca024401983470f6a048c042403380ba002400b844d008a199c03290d505c602cc103809106ee02d43e58032812301740bb87c280cb005c011805d0012005c02282e3024a0eec86a8457006a05dc03287af010b051c0d5406580ba01140f482e303ba00d40bb815500ba01141718009024a005c1dd90d508ae00d40bb87cb03563a14019c0330259012602e8009002e114c16c4045802e008c00b90d500ba005c8548127077631e2016c71b00b900665c980d2802f017487a803502ee006476780671d223bdc79a8f3708ca007477c80dd002e005405180a1014a060456b8201008a118449f8033005a12b41a780c50bfa0124183806500df04dc04c814480cb075c4cc81190c0e384c57b80850a1208e2022c05d21ea006474880171e6a028c10080350142019c06e801515ae3be42328f371dee3b3c0bb867513de187c016c595072606340a7811f03b625ca00cc05d003219640a8401980ba19ac0bb8009006a43d40378675089601d400c834705123a144e589a5008a015c30f828d005a02a40be8142805b39fc1cb801b005605b200cc05d001201bc225867502ee43d40978091084601945808e6307ee3cf4568802d003228e450980cf012e20cc079827480cb017487a800900de05dc2258035025e02443e180750cea056c509842502820d3c0678ad705e6212c3dc806482b70fec0ad414180ba01bc03a800921ea112c0bb812f012205043e181250846000c2048a13084a251c06785c9031205440cb8cc70a760df20cbc05d0012115401a87cf032e076c46f8892832f017401a8177001211c448e822d12350626016801906da240c2a0809722bd050602e90f502ee108c1fa80c515a20542048c11100ba0504004845500ea19ac0bb80351cfe0e5c18b802d003207540f681890302065c0c980a1000602440cd812b03ad066e468800b07a21f3c48c418980ba05040048397005a006433a81ed0cd605dc18b81d506ce39fc22a80752072006c17a85bd06fa072c0abc1af09ba138400589c482830174004845500ea19d487a803502ee02ac05280b5024a044473f822f080a100c0ab801b06fa185c56b801501221ee409f88d100160f4443481ca827f04ac0d78ca480df017487a8035027e01bc0888e7f07e2100c06980b50282006c02a846082fb2b842b38085036e06d413e81171ade35944f08d7c80df017478d817d00ba00d41f890f502ee108c587860f00dd05f602e90f5016e0fdc1fd806f80de056e2b38150828301740048177006a3a1405a84390216113c4eb81411eba04420a0c05d003639fc8d880a9028604ac0d7413f951a2be4230406f80ba081c1468639224d00d626a803500dd044605481079922040e0718c988153039c0778c8c80df01740e484d511e643d43c580a902ee041c6488c0d144a04dc468806f0282045c13e406f80ba02a400490f509aa1e2c09f88f3022207240838c91185e30340bb86670c0603bc6468a2511a204a45fb81010206113c0ad802f025e2d940378395139e13fc13985ff0396170c2848a3903ca31020adc02d0572035c1cd412f83be277a083c05d001202a426a813f11e6072403781110c06199c87a878b02ee0cdc07180e71826326473f8a25026e04bc016802b00320a0c21c89df18b6056c7b081070049056e65280d300360bc417a8c8918d20afc0f581fa825f39fc7ae839b072e306c65280d3016e06bc12d812b089e035a037c05d0222180c037818921e101be02e8b650012135409f88f30cce02a40bb806f155e08bc2f087a9001d044602e805700ba04fc87a83432336002433380a902fa04bc2a380d70c7204442b4412f80ba05f40bb819b0326002426a88f3015239fc09786dd003504be02e8009027e199c87a80a909aa056c230882f0c7218f41458cc68037072c00d812f1849006e073801a839732940738c9482fb01740bb819b032604fc1a384d511e643d40e58b0120c2105c30e8141026e09f40be869f03ae26644e891b50691072e02e81770336072c0e6419b80ba02a40bb819b01b9073602e84d511e602a40bb8193028605860be8a25026d04fe02e81c909aa02a4335863508c2040c7ef90a902ee05841a683511ce640c40b882f3027e07d4488800e82c301740e484d5015219ac31a84610f8e05dc779819b032605820e4c05d02ee072a0b0c1f51cfe056c3714143992a32940658c9c8153017426a8f1b00ba050c00481c90cce))) (q (q (ReplayFast.packedGroup 6 0xc211806500261274088815b02a20e5c21c82c080cb030c009849d0076000c067846500ca3cd479b8ef9004e028401f82c90726054e08f814482a317d4201810c807f004c01f403b807601720a6c0c305920b3c063412d824a0532084c045018500fe0c1803e820f0fec0864031890e00c453740f7819605dc0968962817f006c05f40f580f60b62061c1b902a102ae05a8ad6812303dc07a825c810b105403f91b512bd00d60428ab28053136c2708ab2802b00540c680f1002a00a40228091031a00d40338457089e041c15a8e7f05020c5c12e8f5d015602d406987d500aa006a014c029093a030a081c2c5061d030e00a818d01e102460d68015006a02441cd836706ca00b4022409180ce040c1c28c90805306b401a80b30212134c0098067070a00a416c8419188e02440a94029835a00d4059801300ce030c0ce80291515067664884870062047c5aa40c3835a02cc42a803500ce324202ec8c90185004e009805c8003000420e419b80020b7a0ccc0011169065e0008b1682bb00040ae4195800206920c8c0010d99063e142805c814f017400080a6831b000446d4189838a01720c2c001038d05fe0008bae82fb0004155417b800243f20bbc001176105d6000848082db0004503415b933e01720abc001209505560008442829f000432a414b800225fa01dc03b00b9051e0008a36828b000427d4143867e01720a0c0010fa504de57d805c826b000446741318002226a097c001154904b600088c6825300043df412780ba00041ec412580024342091c001091d0466000919e822f00043c141159dae0172086c10d00b903f600090e881f342fc02e40f39eaa0172078c66900b90376333805c819f196c02e40cd8cb20172065c0011481032600081c2818700044c240b780020a92059c49b00b9025e00080f8811f05d4112808f2061024e0f88b8480872dfc26e8b76806f13744e24035806a35145fd80e321aa350201ac01d17f500a601a81d7030a000401a8037012600a404b81d704e206a402185030cf2372486882b505f204e404084dd0192392204bc00104e2010c238830113e60ad417c8a1d14ce04cc040857b09ba1d32014c001012e00d404981d7091600dc048850303523f943a7873f00520ad417c8133016d00a600081c3005101b6000901a806f000400a80370cf20b2c0cc80f0806f00dc0368081000200d4281809103ae02cc05290d11e6a04aa05bd085010101b60008091006a140c00a804303ae01b4061892d0e6200a60148d28806f02dc1838091006a140c00a81d700da0c9401b80928187068c07e8d28806f00040eb812b0a060af401b8ecf1b1a35540a58134816f000404880350a06075c05b80b300f6032c24780c28197000403d85030c7a467a059c5030cf213740c780b2816f00048688f91025502ce0008d4d1af604a46e58a09194902460eb8001006a02dc1838503064a061408480fb0cf2290453d8fe516c61d3c03d80b30e5610bc04840b7806a075c0c2800103ae03ec01a80b716c609c40d48130816f024c87080b381020422054c001036100d60768099006a262c0218a87150202a410b8ba503d2311a01ac04700020174051803509a623cc10b81e9188e02dc3df87c10166076c075820d13f62ad462d81c511aa12cc4e38be6816f31c4108837f10aa324201ac1d7021200d407e81a117f6119469440b38002085c8d140a989a623ca051c001012f26140ed8a468127000417280148087010c4994091818602e41ff8062810700048d1401583ae31f423280671d223cd469d8015014204840414085a36a1412039c00100ba135432c824b00be113c0538174803302d405280b707f20062038cf9d034d012e000804b001d01be00084d5021602040e880b9032a024c1ff84930199019686a806701b9015e00085a680a7045402e404980024432022c00105c9010e00090ea802f1b4c07182fe8023136426e800980f605ea003c4030301000600b837f00ba0044171801700020424004849d000e004c0eb8045131a262c4ce80431306064408b8d131d36049457c8072808b017400480170002042424e8007008a2fdc00e8ef71a7a03bc6a0404580ba075c004801105c6199c00b800102121274003804501c6039c5fc8bfb06c207540244045803a3bdc07180e71a89004602e801700020424004849d000e011469b8bf5003a3bdc69c80cb1a75000602e81d7002e002424e80010376134c47980111dd63fcc78d8053216e067402b81f5070a259202bc01708063d747b3913d10b1014e13689b280230264023805d002e002424e84d305c601143c588f30002075c2388313009200444c94049802e076c5378a91150228bc0188358808f00cc4cc4045802e0dfa021c01710a900d648981db127100ce0ed8ab8802f01740198009008a199c1718017089a00d40bb8043016e272c7da8273025e159a021c05d001201141718043002e1ed409184530cce113402f804904ae435422b828d00a6011c0d5800b023e076c483404780ba010c0048017089a01141718667051a014c22b8453006624ec5a987b500ae011c091805f0092095c86a80351cfe3ed47ce80b501a6026456b89990f9e002c0ed889280af0a6c017882f0a8d014e02e8009008a010c02482570066199c00b8453006a05dc742817f00ae3e8a024c05d0086) (ReplayFast.packedGroup 6 0x152008c001019a03c422a81370026005415d82db0a76078416c8423004602943c780108047004c00080cd002a0aec16d853b03c200240788455026e0b64211845707e2019c08840158002033407884550012115c09b8105007a00541f881110846089400080cd00260b6430785c10b22078200ac00900020334082803d043204dc00780b50022398c00c805b07f61644022806c8023000400480cd01e2086422b8137022239fc0a88f5d00360162004c00f09aa00440b781010011004609e80098012003615a81088013000406680f1026e045c26a800f0026035c22b840d0535000602980110012000406a8424800300340008011073a002400780151b8a038c86a8dc0802b003c07380ef21aa36fa008c05f001100360138009801e002400681ad0022005419e815b16020eec7b0839d056a05b403e81cb005200b401180930086039401c8dc0804700a419c80ca802b06b4004800f002a044422b803f032601440d7804f006200cc0ff401588460036512800d145a19d45c4400d80ae289400781ad0276007c000c001023a053a004c01501a6002403a8023001a00ee01d821907920c4c211403b802611845638313031d003600a80d3201e0304004800f022205ac00684571d3603dc000804f01c2326401d800311a100ee006801501a6403c007816b001204c40608e9b0222115c0278051026a01d444888d1060a0b640ca4023802a034c8078009001e006404e80af02d61f8c0a281bd00010056004800f0046100c00c8089080e05ac07b81310002038400a8c9e8047008c056803f09fd008e03a82250012004c05c802300c60bec2d68490804701d400980b9201e003c001803b01f22b0c4bb8aaf002f115c01181d6801301d4007801316ca0024025808100de05c404f808d01120362007c013000a119400b84d5001e02cc0928209073a044422b8061001202040914061807e005c00780b3041211940028125073a044c0b08050801f005c26a8013001d005e009801700c2003e22d800f08b9018605980c8802f134406440138c6a18f408a813701e2113c2258013000a032419e8119041204e40978110802718d4078844b002e004c12c8035808a0422009c0170026042c31a8137007e064c078844b0876045431e81111cfe0c5c05580be802f004c0858635026e00fc0c980f10896113c08a8a25041205d409f803503961374016802900722de2009c0691dee18d40788ecf089e1ad44eb863d002e0f7c0098108802f017c79b803f0c7a005c7a88292802f18d40788ecf089e1ad402f89d7022a112c1f880170135017e0528f3480b7043c083401380260be202bc2d900ad008e011804e808b033c09b8ef70046007c022814e80b3042c03a8e7f00b2034a028c051193901662018e7f0049013e027808f0255013e0b5816321d901160ed8140802b173c2bd8109009e152c2e485c10c320114009907f002a02f42dc4045809e050c2e4854b008a170430c861701b6042477b80eb019e03c4709867b13aa0ccc0ab80590b820ab430b4059893a1dec0a08023003d013e2e6811a808b170430b83f7201e0e7c1b385b6807f00ec084402d805a280201bc061018500ce0ea80c280632adc061402f85a2030a00ac2cd0185004e16480c280230374061400f80460014779800c800b03cc00285270335001606180450186004c002800f033241c406481e902be049415a82f905fa0b2402c803e801f030c00980c900220424066800f002a0b1414182650221005629e8109007603cc0098125019a15a42498fb506ca0d8c24e846100ca034a007c00f018600140f48013033241c4064803f00233b3c779812f031605ca007c0c302120b141648005002603240668011001e0bdc17c802f037e14ec18e813d014e0342008c0c3058a0b2400980a905f1001606180f300260324092819908e203340cf804500760ad400280fb02ce02a4779801506aa0b6411290e105fa06142ff82c9042609142b287cb0c7214cc4ce89990826172c2d0876d13221d54008850e800b030c00980c9008a0ad401d8117024a0664002867509aa01ec0af812d21c23fdc17e80bb018a016451c8f69003500160798013093a030c079801301920d540928045056a0464040803b025a06640c5812f05b217fc0178197044a05240668073062e001408f8032800b2674002805f006d00be0b2815d02d20462016c4dd10c5004e06180f3019a1474291805b1cfe1194029808706fe02fc0ae813300f2049c0098471056a0b641418317183602940a5817f03fa051c09e8081005e0344027802d0206078c2998825060e0244018811f150d02464ce8a3507a226d2018c7bd00623244786873d0e5e0f4c3b0854914dd021e04380cd00b6049c15a8283062e306c0a581290c3a037a043c0f3019a016c73f84650a46147409380530a760dfc05f8091056a03fc141831701a2021c0a5405b88ca014c02d408f81de2fe203ecc8501ce322203cc07900fa3bf405f406581523bcc00d405f8052001662580511a0e38a40028e4680a303bc652403f8f96020a01dc0f90026127402f806521aa00ec0098003089a115c229803f00e205343e580b7030a023c0a98810807f030c032844d00be435401d8003019e0cac02880c7007e3ed4167817d0f95017e03280cf02ee1134229805e82ef004c24e40658026)) (q (ReplayFast.packedGroup 5 0x1c02e8001000a262c07690df000626744c9848701ea13748ed807f1311001600380eb03b6028c55a800503ae002400580ed001e00340d0893909a60b640aa400f83b603ac55a800b01da001476780671f5a05ea006c00106fe007a005c00101d6076c55a80f30a061272004c00101d6076c55a80f3093a00242e281d7000a002c29082d88017000400e81090c2e217c60d913d147200bc005400983b60552003c099008d00060038001016a00241cb801305820422004c007002205f40068007016a002400080cd01e204dc0078013000606243e1811102d6114c7ff80f7004a034c01480508023004400a80010312003400380a10012033409b800f00261f0c04a811102d62d4c1bb819512f60a8a00ac0070142000406681370b8a1a1a008c00d000e002400080cd026e003c2148018801b01a4003c001019a004c008800708c200347da80a500d600247d980711f3a39fc00b8015026e003c3da8ad70036025c074401b8022002400080cd026e003c3e780848033025c0b5400d802600440038461002e005400787b51276003400c816a801b000406680130082003414d4007802e00540048001019a03c4009807508a6001c0888ecf1df20644006825d0a7e14ec46281788033002400080cd026e025a003c01d00ea001c0008e7f019a03c42298017002a004409b800f0032006c0868e9b02b204fa003c001019a04dc00340198002005406680f108a6044473f8075001204dc60d84050056060456b801a802f00540048001019a03c409b80030312005c33a80750276187c30b819301163cdc2f2801b02220c5c15d8ad6802f005400b80110002003c009846105b21ed45a9893b0032008430e85e50bce26e411a40218002062400486110042159c4ad817900e1008601b8f068033000406680150026004423087b5024206240018009026e003c30f86171e6e17941f884ff1ffe013c29c8050802f002400080cd01e2005c22982d9215d005e7678077002a0044004801308c2044433a861f0c2e28542028b4a802b00040668137002a03c4026800303120df433a87df0042034c204800908e2004c00b838b1cc60fdc1608a130c3217240118019029e46741b5896f16ee11b45ca40238012012200cc00901ca061c07e40178012003c01a401580020334008800901e2003c009846104b23b443da8121002d00460048001019a03c409b845508ae004441a803d002a044400c802300aa00fc3ef803b01a5008e0048001019a03c40088835007a115c00a8111026e1f0a00cc009000203340788011106a00f422b8015022202d402a8018802b004400482191cfe0e5c7ae80d3016a) (ReplayFast.packedGroup 0 0x380050006263402e8001000a262c4c980b1063d000e0028083000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25386 : (runProg 6 (evenMask 217) (s25386,get4 s25386 0) p25386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h76 h84 h90 h93 h100 h102 h107 h114 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4307 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z964 u84 84),(R (R Z5205 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6749 u4 4),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2876,(R Z7591 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z267,Z4711,Z267,Z267⟩,⟨Z1182,(R (R (R Z5376 u26 26) u90 90) u114 114),Z1182,Z1182⟩,⟨Z2250,(R (R Z6845 u4 4) u28 28),Z2250,Z2250⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z473,(R Z4884 u76 76),Z473,Z473⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5613,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2453 u107 107),Z7009,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3619⟩,⟨⟨(R u7 Z719 7),(R Z5071 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5812 u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u52 Z2676 52),Z7293,(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1058 93),(R (R Z5314 u26 26) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2076,(R Z6771 u4 4),Z2076,Z2076⟩,⟨(R u57 Z2939 57),Z7661,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,(R (R Z5392 u26 26) u90 90),Z1228,Z1228⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6869 u4 4),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3341⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4916 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1586,(R Z5670 u100 100),Z1586,Z1586⟩,⟨Z2491,Z7065,Z2491,Z2491⟩,Z3691⟩,⟨⟨Z770,(R (R Z5096 u84 84) u114 114),Z770,Z770⟩,⟨Z1819,(R Z5855 u114 114),Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),Z7398,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4543 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1106,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1106,Z1106⟩,⟨(R Z2131 u107 107),(R Z6798 u4 4),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7809,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),(R (R Z5410 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u125 125),Z6896,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3445⟩,⟨⟨(R u93 Z635 93),(R (R Z4950 u26 26) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1637,(R (R Z5697 u100 100) u114 114),Z1637,Z1637⟩,⟨(R u121 Z2550 121),Z7147,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3737⟩,⟨⟨(R Z806 u76 76),(R (R Z5151 u84 84) u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1909,Z6374,Z1909,Z1909⟩,⟨(R u126 Z2800 126),Z7463,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4639,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R Z6817 u4 4),Z2187,Z2187⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z4848 u76 76) u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1393,(R Z5482 u114 114),Z1393,Z1393⟩,⟨Z2413,Z6939,Z2413,Z2413⟩,Z3524⟩,⟨⟨Z685,(R Z5011 u102 102),Z685,Z685⟩,⟨(R u65 Z1695 65),(R Z5754 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z7219,Z2659,Z2659⟩,Z3780⟩,⟨⟨(R u65 Z856 65),(R Z5184 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,(R Z6723 u4 4),Z1977,Z1977⟩,⟨Z2855,Z7536,Z2855,Z2855⟩,(R (R (R Z4267 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4331,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,Z5240,Z969,Z969⟩,⟨Z2030,(R Z6753 u4 4),Z2030,Z2030⟩,⟨(R u52 Z2885 52),(R Z7596 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z271,(R Z4734 u76 76),Z271,Z271⟩,⟨Z1198,(R (R Z5380 u26 26) u90 90),Z1198,Z1198⟩,⟨Z2254,(R Z6851 u4 4),Z2254,Z2254⟩,Z3257⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4893 u76 76) u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1560,Z5633,Z1560,Z1560⟩,⟨Z2463,Z7022,Z2463,Z2463⟩,Z3644⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5817 u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R u52 Z2680 52),Z7300,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4455,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1072,Z1072⟩,⟨(R Z2080 u102 102),(R Z6780 u4 4),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7715,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1232,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1232,Z1232⟩,⟨Z2310,Z6884,Z2310,Z2310⟩,Z3380⟩,⟨⟨Z547,Z4930,Z547,Z547⟩,⟨(R u93 Z1591 93),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2501 u128 128),Z7077,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3707⟩,⟨⟨Z777,(R Z5120 u84 84),Z777,Z777⟩,⟨(R u52 Z1824 52),Z5871,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2748,Z7408,Z2748,Z2748⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,(R (R Z5347 u26 26) u90 90),Z1118,Z1118⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6802 u4 4),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z7843,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4832 u76 76) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5415 u26 26) u90 90),Z1372,Z1372⟩,⟨(R Z2347 u125 125),Z6904,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3469⟩,⟨⟨Z652,(R Z4982 u107 107),Z652,Z652⟩,⟨(R Z1653 u94 94),(R Z5715 u102 102),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7158,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3753⟩,⟨⟨(R Z810 u76 76),(R (R Z5160 u84 84) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1920 u102 102),Z6462,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2825,Z7479,Z2825,Z2825⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4654,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R Z6824 u4 4),Z2198,Z2198⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z4861 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5502,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2429,Z6955,Z2429,Z2429⟩,Z3546⟩,⟨⟨Z693,(R Z5036 u114 114),Z693,Z693⟩,⟨(R u65 Z1703 65),Z5766,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),Z7230,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3805⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5190 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1987 7),(R Z6731 u4 4),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2859,Z7547,Z2859,Z2859⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z983 52),(R Z5266 u102 102),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2042,(R Z6758 u4 4),Z2042,Z2042⟩,⟨Z2908,Z7614,Z2908,Z2908⟩⟩,⟨⟨(R Z295 u102 102),(R Z4744 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1206,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),Z1206,Z1206⟩,⟨Z2258,(R Z6858 u4 4),Z2258,Z2258⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z493,(R Z4903 u76 76),Z493,Z493⟩,⟨Z1578,(R (R (R Z5654 u100 100) u102 102) u107 107),Z1578,Z1578⟩,⟨(R Z2479 u64 64),Z7040,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3663⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,Z5834,Z1788,Z1788⟩,⟨(R u52 Z2684 52),Z7337,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3863⟩⟩,⟨⟨⟨Z35,(R Z4486 u100 100),Z35,Z35⟩,⟨(R u30 Z1081 30),(R (R Z5322 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2086 57),(R Z6786 u4 4),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),(R Z7744 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1250 57),(R (R Z5401 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6888,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3388⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R (R Z4941 u26 26) u90 90) u102 102),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1597,(R (R Z5681 u100 100) u114 114),Z1597,Z1597⟩,⟨(R Z2506 u128 128),(R Z7097 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3713⟩,⟨⟨Z787,(R (R Z5133 u84 84) u100 100),Z787,Z787⟩,⟨(R u52 Z1832 52),(R Z6002 u4 4),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2758,Z7436,Z2758,Z2758⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4604 u107 107),Z88,Z88⟩,⟨(R Z1126 u94 94),(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,(R Z6807 u4 4),Z2171,Z2171⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1377,(R (R Z5448 u100 100) u114 114),Z1377,Z1377⟩,⟨(R u126 Z2386 126),Z6924,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3475⟩,⟨⟨(R u30 Z660 30),Z4990,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5736 u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u52 Z2623 52),Z7175,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3760⟩,⟨⟨(R u1 Z823 1),(R Z5173 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z6713 u4 4),Z1925,Z1925⟩,⟨Z2839,(R Z7491 u28 28),Z2839,Z2839⟩,(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4666,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,(R Z6834 u4 4),Z2242,Z2242⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z4869 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1485 93),(R (R Z5587 u100 100) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2437,Z6976,Z2437,Z2437⟩,Z3560⟩,⟨⟨(R Z702 u94 94),(R Z5042 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1723,Z5785,Z1723,Z1723⟩,⟨(R u52 Z2668 52),Z7244,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3818⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5197 u26 26) u90 90) u102 102),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1996 7),(R Z6735 u4 4),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2865,Z7560,Z2865,Z2865⟩,(R (R (R Z4292 u26 26) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4423 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u29 29),Z5275,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2053,(R Z6763 u4 4),Z2053,Z2053⟩,⟨(R (R Z2926 u116 116) u128 128),Z7627,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4748 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1217,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1217,Z1217⟩,⟨Z2262,(R Z6864 u4 4),Z2262,Z2262⟩,Z3327⟩,⟨⟨Z509,(R (R Z4910 u84 84) u102 102),Z509,Z509⟩,⟨(R u93 Z1582 93),(R (R Z5659 u100 100) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2484,Z7054,Z2484,Z2484⟩,Z3675⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),Z5846,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2731,(R Z7354 u28 28),Z2731,Z2731⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4523 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1093 30),(R (R Z5326 u26 26) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2117 121),(R Z6793 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),(R Z7756 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5405 u26 26) u90 90) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2330,Z6892,Z2330,Z2330⟩,Z3428⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u30 Z1609 30),(R Z5691 u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2518 57),(R Z7130 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3719⟩,⟨⟨Z799,(R (R Z5144 u84 84) u102 102),Z799,Z799⟩,⟨Z1885,Z6114,Z1885,Z1885⟩,⟨(R Z2767 u125 125),Z7443,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4614 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,(R Z6812 u4 4),Z2180,Z2180⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1388,(R Z5474 u107 107),Z1388,Z1388⟩,⟨Z2401,Z6932,Z2401,Z2401⟩,Z3503⟩,⟨⟨(R Z674 u46 46),(R Z4997 u100 100),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1672 1),(R Z5748 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z7207,Z2655,Z2655⟩,Z3764⟩,⟨⟨(R u65 Z847 65),(R (R Z5178 u84 84) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6718 u4 4),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2851,Z7518,Z2851,Z2851⟩,(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4683 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5372 u26 26) u90 90) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,(R (R Z6841 u4 4) u28 28),Z2246,Z2246⟩,Z3211⟩,⟨⟨Z436,(R Z4876 u76 76),Z436,Z436⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5604 u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2449 u107 107),Z6981,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3610⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,(R Z5799 u107 107),Z1732,Z1732⟩,⟨(R u52 Z2672 52),Z7280,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3824⟩,⟨⟨Z940,(R (R Z5201 u26 26) u90 90),Z940,Z940⟩,⟨(R u71 Z2012 71),(R Z6741 u4 4),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2872,(R Z7578 u28 28),Z2872,Z2872⟩,(R (R Z4300 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4311 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R Z5206 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R Z6750 u4 4),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2877,(R Z7592 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z268,Z4716,Z268,Z268⟩,⟨Z1184,(R (R Z5377 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2251,(R (R Z6847 u4 4) u28 28),Z2251,Z2251⟩,Z3254⟩,⟨⟨Z484,(R Z4886 u76 76),Z484,Z484⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5616,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2454,Z7011,Z2454,Z2454⟩,Z3620⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5813 u107 107),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u52 Z2677 52),Z7294,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1060 93),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6772 u4 4),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u57 Z2940 57),Z7705,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4761 u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R (R Z5393 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6874 u4 4),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3372⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4921 u26 26) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1588,(R Z5671 u100 100),Z1588,Z1588⟩,⟨Z2493,Z7068,Z2493,Z2493⟩,Z3692⟩,⟨⟨Z771,(R Z5097 u84 84),Z771,Z771⟩,⟨Z1820,(R Z5859 u114 114),Z1820,Z1820⟩,⟨(R (R Z2743 u54 54) u61 61),Z7400,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4548 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5344 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2136,(R Z6799 u4 4),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7822,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,(R (R Z5411 u26 26) u90 90),Z1368,Z1368⟩,⟨(R Z2344 u125 125),Z6898,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3446⟩,⟨⟨(R u93 Z641 93),(R (R Z4951 u26 26) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1638,(R Z5700 u100 100),Z1638,Z1638⟩,⟨(R u121 Z2551 121),Z7148,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3738⟩,⟨⟨(R Z807 u76 76),(R Z5156 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1911,Z6386,Z1911,Z1911⟩,⟨(R u126 Z2807 126),Z7465,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4644,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1143 7),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,(R Z6818 u4 4),Z2188,Z2188⟩,Z3071⟩,⟨⟨(R u1 Z398 1),(R (R Z4852 u76 76) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,Z5489,Z1427,Z1427⟩,⟨Z2423,Z6940,Z2423,Z2423⟩,Z3525⟩,⟨⟨Z687,(R Z5022 u107 107),Z687,Z687⟩,⟨(R u65 Z1698 65),(R (R Z5755 u107 107) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),Z7220,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3782⟩,⟨⟨Z864,(R Z5185 u84 84),Z864,Z864⟩,⟨(R u7 Z1981 7),(R Z6724 u4 4),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2856,Z7539,Z2856,Z2856⟩,(R (R (R Z4268 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4334 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R (R Z5247 u100 100) u102 102),Z971,Z971⟩,⟨Z2035,(R (R Z6754 u4 4) u28 28),Z2035,Z2035⟩,⟨Z2888,Z7598,Z2888,Z2888⟩⟩,⟨⟨Z284,(R (R (R Z4735 u26 26) u76 76) u90 90),Z284,Z284⟩,⟨Z1201,(R (R Z5381 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2255,(R Z6853 u4 4),Z2255,Z2255⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4897 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1571,Z5635,Z1571,Z1571⟩,⟨Z2472,Z7024,Z2472,Z2472⟩,Z3645⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨(R u52 Z2681 52),Z7301,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4459,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z5319 u26 26) u90 90),Z1076,Z1076⟩,⟨(R Z2081 u100 100),(R Z6782 u4 4),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2949 121),Z7727,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4771 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1233 u84 84),(R (R Z5398 u26 26) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6885,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3382⟩,⟨⟨Z550,(R (R Z4937 u26 26) u90 90),Z550,Z550⟩,⟨(R u93 Z1592 93),(R (R Z5676 u100 100) u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2503 u128 128),Z7086,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3708⟩,⟨⟨Z779,(R Z5123 u84 84),Z779,Z779⟩,⟨(R u52 Z1826 52),(R Z5958 u4 4),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2749,Z7410,Z2749,Z2749⟩,(R (R Z4006 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4594 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,(R (R Z5348 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2163,(R Z6803 u4 4),Z2163,Z2163⟩,⟨(R u57 Z3022 57),Z7847,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4833 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1373,(R (R Z5417 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u126 Z2377 126),Z6906,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3470⟩,⟨⟨Z653,(R Z4985 u114 114),Z653,Z653⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5718 u102 102) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2613,Z7163,Z2613,Z2613⟩,Z3756⟩,⟨⟨Z811,(R (R Z5161 u84 84) u107 107),Z811,Z811⟩,⟨(R Z1921 u102 102),Z6466,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2827,Z7480,Z2827,Z2827⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4659,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1149 7),(R (R (R Z5365 u26 26) u90 90) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,(R (R Z6829 u4 4) u28 28),Z2207,Z2207⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z4864 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5504,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2430,(R Z6961 u28 28),Z2430,Z2430⟩,Z3547⟩,⟨⟨Z696,Z5037,Z696,Z696⟩,⟨(R u65 Z1704 65),(R Z5768 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),Z7240,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3806⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5193 u26 26) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u7 Z1990 7),(R Z6732 u4 4),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2860,Z7548,Z2860,Z2860⟩,(R (R Z4281 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4355,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5267 u102 102),Z1023,Z1023⟩,⟨Z2044,(R Z6759 u4 4),Z2044,Z2044⟩,⟨Z2914,Z7615,Z2914,Z2914⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4745 u76 76) u114 114),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1207,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1207,Z1207⟩,⟨Z2259,(R Z6859 u4 4),Z2259,Z2259⟩,Z3319⟩,⟨⟨Z497,(R (R (R Z4905 u26 26) u84 84) u90 90),Z497,Z497⟩,⟨(R Z1579 u29 29),(R (R Z5655 u100 100) u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7045,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3670⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,Z5837,Z1790,Z1790⟩,⟨(R u52 Z2685 52),Z7338,(R u52 Z2685 52),(R u52 Z2685 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4496 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5323 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z6788 u4 4),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),(R Z7745 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5402 u26 26) u90 90),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2323,Z6889,Z2323,Z2323⟩,Z3390⟩,⟨⟨Z599,(R (R Z4942 u26 26) u90 90),Z599,Z599⟩,⟨Z1598,(R Z5686 u100 100),Z1598,Z1598⟩,⟨Z2507,Z7103,Z2507,Z2507⟩,Z3715⟩,⟨⟨Z788,(R (R Z5136 u84 84) u100 100),Z788,Z788⟩,⟨(R u52 Z1835 52),(R Z6014 u4 4),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2761,Z7437,Z2761,Z2761⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4607 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5353 u26 26) u90 90) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2173,(R (R Z6808 u4 4) u28 28),Z2173,Z2173⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4839 u76 76) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,(R Z5450 u100 100),Z1378,Z1378⟩,⟨(R u126 Z2390 126),Z6925,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3498⟩,⟨⟨Z663,(R (R Z4991 u100 100) u102 102),Z663,Z663⟩,⟨Z1659,(R Z5737 u102 102),Z1659,Z1659⟩,⟨Z2632,Z7189,Z2632,Z2632⟩,Z3761⟩,⟨⟨(R u65 Z840 65),(R Z5174 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z6715 u4 4),Z1928,Z1928⟩,⟨Z2848,Z7498,Z2848,Z2848⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4667,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5369 u26 26) u90 90) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,(R Z6835 u4 4),Z2243,Z2243⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z4872 u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1487 93),(R Z5588 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2441,Z6977,Z2441,Z2441⟩,Z3575⟩,⟨⟨(R Z703 u94 94),(R Z5044 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1724,(R (R Z5790 u107 107) u114 114),Z1724,Z1724⟩,⟨(R u52 Z2669 52),(R Z7252 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3821⟩,⟨⟨Z921,(R (R Z5198 u26 26) u90 90),Z921,Z921⟩,⟨(R u7 Z1997 7),(R Z6737 u4 4),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2866,Z7561,Z2866,Z2866⟩,(R (R Z4295 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4427 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1051 93),Z5276,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2054,(R Z6764 u4 4),Z2054,Z2054⟩,⟨(R Z2928 u128 128),Z7631,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4750 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1222,Z1222⟩,⟨Z2280,(R Z6865 u4 4),Z2280,Z2280⟩,Z3328⟩,⟨⟨Z515,(R (R Z4912 u84 84) u107 107),Z515,Z515⟩,⟨(R u93 Z1583 93),(R (R Z5661 u100 100) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2485,Z7060,Z2485,Z2485⟩,Z3677⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5849,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2735,(R Z7358 u28 28),Z2735,Z2735⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4527 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1099 u54 54),(R (R (R Z5340 u26 26) u90 90) u100 100),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2119 121),(R Z6794 u4 4),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),(R Z7763 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),Z334,Z334⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5406 u26 26) u90 90) u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2332,Z6893,Z2332,Z2332⟩,Z3439⟩,⟨⟨Z629,(R (R Z4947 u26 26) u90 90),Z629,Z629⟩,⟨Z1614,(R Z5692 u100 100),Z1614,Z1614⟩,⟨(R u121 Z2544 121),(R Z7132 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3722⟩,⟨⟨Z800,(R (R Z5145 u84 84) u102 102),Z800,Z800⟩,⟨Z1893,(R Z6362 u28 28),Z1893,Z1893⟩,⟨(R Z2769 u125 125),(R Z7448 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4619 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,(R Z6813 u4 4),Z2183,Z2183⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z4845 u76 76) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1389,(R (R Z5475 u107 107) u114 114),Z1389,Z1389⟩,⟨Z2402,Z6934,Z2402,Z2402⟩,Z3505⟩,⟨⟨Z679,(R Z5001 u100 100),Z679,Z679⟩,⟨(R u65 Z1689 65),(R Z5749 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,Z7211,Z2656,Z2656⟩,Z3775⟩,⟨⟨(R u65 Z849 65),(R (R Z5180 u84 84) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6719 u4 4),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2852,(R Z7522 u28 28),Z2852,Z2852⟩,(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4688 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2247,(R (R Z6842 u4 4) u28 28),Z2247,Z2247⟩,Z3231⟩,⟨⟨Z440,(R Z4881 u76 76),Z440,Z440⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5607 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2450 u107 107),Z6986,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3611⟩,⟨⟨(R u7 Z713 7),(R (R Z5061 u84 84) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,(R Z5800 u107 107),Z1734,Z1734⟩,⟨(R u52 Z2673 52),Z7284,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3825⟩,⟨⟨Z943,(R (R (R Z5202 u26 26) u90 90) u114 114),Z943,Z943⟩,⟨(R u71 Z2013 71),(R Z6743 u4 4),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2873,(R Z7588 u28 28),Z2873,Z2873⟩,(R (R Z4303 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R (R Z5207 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),(R Z6751 u4 4),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2878,(R Z7593 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z269,Z4727,Z269,Z269⟩,⟨Z1194,(R (R Z5378 u26 26) u90 90),Z1194,Z1194⟩,⟨Z2252,(R Z6848 u4 4),Z2252,Z2252⟩,Z3255⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4888 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5621 u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2459,Z7017,Z2459,Z2459⟩,Z3633⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5815 u107 107),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u52 Z2678 52),Z7295,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4446 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z5316 u26 26) u90 90) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6774 u4 4),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z2945 57),Z7707,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4765 u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1230 u84 84),(R (R Z5395 u26 26) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6875 u4 4),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3373⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4924,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1589,(R (R Z5672 u100 100) u107 107),Z1589,Z1589⟩,⟨Z2495,Z7074,Z2495,Z2495⟩,Z3694⟩,⟨⟨Z774,(R (R Z5116 u84 84) u102 102),Z774,Z774⟩,⟨(R u52 Z1821 52),(R Z5860 u114 114),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7402,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4551 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R (R Z5345 u26 26) u90 90),Z1109,Z1109⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6800 u4 4),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3018,Z7826,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,(R (R Z5413 u26 26) u90 90),Z1369,Z1369⟩,⟨(R Z2345 u125 125),Z6900,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3447⟩,⟨⟨(R u93 Z644 93),Z4953,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1640,(R Z5704 u100 100),Z1640,Z1640⟩,⟨(R Z2556 u114 114),Z7153,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3739⟩,⟨⟨Z808,(R (R Z5158 u84 84) u107 107),Z808,Z808⟩,⟨Z1914,Z6390,Z1914,Z1914⟩,⟨(R u126 Z2813 126),Z7469,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4647,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R (R Z6819 u4 4) u28 28),Z2194,Z2194⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z404 1),(R (R Z4856 u76 76) u102 102),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5494 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2425,Z6941,Z2425,Z2425⟩,Z3534⟩,⟨⟨Z689,(R Z5028 u107 107),Z689,Z689⟩,⟨(R u65 Z1700 65),(R Z5757 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),Z7222,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3801⟩,⟨⟨Z877,(R Z5186 u84 84),Z877,Z877⟩,⟨(R u7 Z1984 7),(R Z6725 u4 4),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2857,Z7541,Z2857,Z2857⟩,(R (R (R Z4271 u26 26) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4342,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 Z974 52),(R (R Z5252 u100 100) u114 114),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2036,(R Z6756 u4 4),Z2036,Z2036⟩,⟨(R u52 Z2897 52),Z7612,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z287,(R (R Z4740 u76 76) u102 102),Z287,Z287⟩,⟨Z1203,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1203,Z1203⟩,⟨Z2256,(R Z6856 u4 4),Z2256,Z2256⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z491 u90 90),(R Z4899 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1574 u29 29),Z5637,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7026,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R Z5827 u114 114),Z1773,Z1773⟩,⟨(R u52 Z2682 52),Z7302,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4467,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5320 u26 26) u90 90),Z1077,Z1077⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z6783 u4 4) u28 28),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z2951 121),(R Z7738 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4777 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1234 u84 84),(R (R Z5399 u26 26) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6886,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3384⟩,⟨⟨Z553,(R (R Z4939 u26 26) u90 90),Z553,Z553⟩,⟨(R u93 Z1594 93),(R (R Z5678 u100 100) u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2504 u128 128),Z7091,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3710⟩,⟨⟨Z780,(R (R (R Z5127 u84 84) u100 100) u102 102),Z780,Z780⟩,⟨Z1829,(R Z5974 u4 4),Z1829,Z1829⟩,⟨Z2755,Z7412,Z2755,Z2755⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4595 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),(R (R Z5350 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,(R Z6805 u4 4),Z2164,Z2164⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z363 71),(R Z4835 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,(R (R Z5443 u100 100) u102 102),Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z6918,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3471⟩,⟨⟨Z654,Z4986,Z654,Z654⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5723 u102 102) u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u52 Z2619 52),Z7164,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3758⟩,⟨⟨(R u1 Z814 1),(R Z5171 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u102 102),Z6478,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2830,Z7482,Z2830,Z2830⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨Z194,Z4662,Z194,Z194⟩,⟨(R u71 Z1158 71),(R (R (R Z5366 u26 26) u90 90) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,(R Z6831 u4 4),Z2210,Z2210⟩,(R Z3120 u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4866 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5505,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2431,Z6968,Z2431,Z2431⟩,Z3550⟩,⟨⟨(R Z699 u94 94),Z5039,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,Z5772,Z1706,Z1706⟩,⟨Z2665,Z7241,Z2665,Z2665⟩,Z3808⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5195 u26 26) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1992 7),(R Z6733 u4 4),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2862,Z7549,Z2862,Z2862⟩,(R (R Z4283 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1044 u29 29),(R Z5268 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2047,(R Z6760 u4 4),Z2047,Z2047⟩,⟨Z2920,Z7622,Z2920,Z2920⟩⟩,⟨⟨(R Z297 u102 102),(R Z4746 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1210,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1210,Z1210⟩,⟨Z2260,(R Z6860 u4 4),Z2260,Z2260⟩,Z3323⟩,⟨⟨Z500,(R Z4908 u84 84),Z500,Z500⟩,⟨(R u93 Z1580 93),(R (R (R Z5657 u100 100) u102 102) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2481,Z7046,Z2481,Z2481⟩,Z3671⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1803,(R Z5839 u114 114),Z1803,Z1803⟩,⟨(R u52 Z2686 52),Z7340,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4506 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1084 30),(R (R Z5324 u26 26) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2095 57),(R Z6789 u4 4),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),(R Z7751 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2325,Z6890,Z2325,Z2325⟩,Z3417⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1604,(R (R Z5687 u100 100) u114 114),Z1604,Z1604⟩,⟨(R u57 Z2509 57),Z7124,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨Z794,(R (R (R Z5139 u84 84) u102 102) u107 107),Z794,Z794⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨Z2764,Z7439,Z2764,Z2764⟩,(R (R Z4026 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2175,(R Z6810 u4 4),Z2175,Z2175⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1379,(R Z5459 u102 102),Z1379,Z1379⟩,⟨(R u126 Z2393 126),Z6926,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3500⟩,⟨⟨(R u30 Z664 30),(R Z4995 u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1663 1),(R (R Z5740 u102 102) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z7197,Z2651,Z2651⟩,Z3762⟩,⟨⟨(R u65 Z843 65),(R Z5175 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R Z6716 u4 4),Z1931,Z1931⟩,⟨Z2849,Z7508,Z2849,Z2849⟩,(R Z4177 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4671,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5370 u26 26) u90 90) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2244,(R Z6836 u4 4),Z2244,Z2244⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z4874 u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1490 93),(R (R Z5592 u100 100) u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2443,Z6978,Z2443,Z2443⟩,Z3606⟩,⟨⟨(R Z704 u94 94),Z5048,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1726,(R Z5794 u107 107),Z1726,Z1726⟩,⟨(R u52 Z2670 52),(R Z7253 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3822⟩,⟨⟨Z924,(R (R (R Z5199 u26 26) u90 90) u107 107),Z924,Z924⟩,⟨(R u71 Z2007 71),(R (R Z6738 u4 4) u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2868,Z7565,Z2868,Z2868⟩,(R (R Z4298 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4431,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1054 93),(R Z5281 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2055,(R Z6766 u4 4),Z2055,Z2055⟩,⟨(R (R Z2929 u116 116) u128 128),Z7639,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R (R Z5390 u26 26) u90 90),Z1223,Z1223⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6866 u4 4),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3333⟩,⟨⟨Z519,(R Z4914 u84 84),Z519,Z519⟩,⟨Z1584,(R (R Z5663 u100 100) u107 107),Z1584,Z1584⟩,⟨Z2487,Z7061,Z2487,Z2487⟩,Z3689⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5852,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2738,Z7365,Z2738,Z2738⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4531 u102 102) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R (R (R Z5341 u26 26) u90 90) u102 102),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6795 u4 4),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),(R Z7765 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1341,Z1341⟩,⟨Z2334,Z6894,Z2334,Z2334⟩,Z3441⟩,⟨⟨(R u93 Z631 93),(R (R Z4948 u26 26) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u30 Z1620 30),(R (R Z5693 u100 100) u114 114),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2547 121),Z7145,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩,⟨⟨Z804,(R (R Z5146 u84 84) u102 102),Z804,Z804⟩,⟨Z1894,Z6366,Z1894,Z1894⟩,⟨(R Z2770 u125 125),(R Z7449 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4623,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,(R Z6814 u4 4),Z2185,Z2185⟩,(R u121 Z3055 121)⟩,⟨⟨Z386,(R (R Z4846 u76 76) u100 100),Z386,Z386⟩,⟨Z1390,(R Z5479 u107 107),Z1390,Z1390⟩,⟨Z2404,Z6935,Z2404,Z2404⟩,Z3506⟩,⟨⟨Z680,(R Z5005 u102 102),Z680,Z680⟩,⟨(R u65 Z1692 65),(R Z5751 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z7212,Z2657,Z2657⟩,Z3776⟩,⟨⟨(R u65 Z851 65),(R (R Z5181 u84 84) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6720 u4 4),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2853,(R Z7527 u28 28),Z2853,Z2853⟩,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4696,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5374 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2248,(R (R Z6843 u4 4) u28 28),Z2248,Z2248⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z453,(R Z4882 u76 76),Z453,Z453⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5608 u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2451,Z6988,Z2451,Z2451⟩,Z3612⟩,⟨⟨(R u7 Z714 7),(R (R Z5062 u84 84) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,(R (R Z5802 u107 107) u114 114),Z1735,Z1735⟩,⟨(R u52 Z2674 52),Z7286,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3830⟩,⟨⟨Z958,(R (R Z5203 u26 26) u90 90),Z958,Z958⟩,⟨(R u71 Z2016 71),(R Z6744 u4 4),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2874,(R Z7589 u28 28),Z2874,Z2874⟩,(R (R Z4305 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4327 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z968 u84 84),Z5212,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),(R Z6752 u4 4),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u52 Z2884 52),(R Z7594 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z270,(R (R Z4733 u76 76) u84 84),Z270,Z270⟩,⟨Z1195,(R (R Z5379 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2253,(R Z6849 u4 4),Z2253,Z2253⟩,Z3256⟩,⟨⟨(R Z488 u76 76),(R (R Z4891 u76 76) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1553,(R Z5632 u114 114),Z1553,Z1553⟩,⟨Z2461,Z7019,Z2461,Z2461⟩,Z3642⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5816 u107 107),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u52 Z2679 52),Z7299,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4450,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1067 93),(R (R Z5317 u26 26) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6779 u4 4),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z2947 57),Z7713,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4766 u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1231 u84 84),(R (R Z5396 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2295,(R Z6878 u4 4),Z2295,Z2295⟩,Z3376⟩,⟨⟨(R Z545 u107 107),(R Z4926 u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1590 93),(R (R Z5673 u100 100) u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2498,Z7075,Z2498,Z2498⟩,Z3696⟩,⟨⟨Z775,(R Z5117 u84 84),Z775,Z775⟩,⟨Z1823,Z5866,Z1823,Z1823⟩,⟨(R Z2745 u61 61),Z7407,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4554 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R (R (R Z5346 u26 26) u90 90) u114 114),Z1112,Z1112⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6801 u4 4),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z7831,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4829 u76 76) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1370,(R (R Z5414 u26 26) u90 90),Z1370,Z1370⟩,⟨(R Z2346 u125 125),Z6902,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3454⟩,⟨⟨Z647,(R Z4979 u100 100),Z647,Z647⟩,⟨Z1649,(R Z5706 u100 100),Z1649,Z1649⟩,⟨(R u52 Z2576 52),Z7154,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3750⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5159 u84 84) u107 107) u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1919 u102 102),(R Z6410 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2821 u102 102) u114 114),Z7474,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4650 u114 114),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R (R (R Z5363 u26 26) u90 90) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R Z6822 u4 4),Z2196,Z2196⟩,Z3107⟩,⟨⟨(R u65 Z415 65),(R (R Z4859 u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5500,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2427,Z6951,Z2427,Z2427⟩,Z3545⟩,⟨⟨Z691,Z5035,Z691,Z691⟩,⟨(R u65 Z1701 65),(R Z5759 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),Z7223,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3803⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5189 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z6726 u4 4),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2858,Z7543,Z2858,Z2858⟩,(R (R Z4275 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4343,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 Z977 52),(R Z5264 u102 102),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2041,(R Z6757 u4 4),Z2041,Z2041⟩,⟨Z2907,Z7613,Z2907,Z2907⟩⟩,⟨⟨Z290,(R (R Z4742 u76 76) u107 107),Z290,Z290⟩,⟨Z1205,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1205,Z1205⟩,⟨Z2257,(R Z6857 u4 4),Z2257,Z2257⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4900 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1577 u29 29),(R (R Z5653 u100 100) u102 102),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7035,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,Z5833,Z1787,Z1787⟩,⟨(R u52 Z2683 52),(R Z7322 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4478 u100 100) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R (R Z5321 u26 26) u90 90) u114 114),Z1079,Z1079⟩,⟨Z2083,(R Z6785 u4 4),Z2083,Z2083⟩,⟨(R u121 Z2952 121),(R Z7742 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5400 u26 26) u90 90),Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),Z6887,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3385⟩,⟨⟨Z559,(R (R (R Z4940 u26 26) u90 90) u100 100),Z559,Z559⟩,⟨(R u93 Z1595 93),(R Z5680 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2505 u128 128),Z7094,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3712⟩,⟨⟨Z782,(R (R (R Z5132 u84 84) u100 100) u114 114),Z782,Z782⟩,⟨(R u52 Z1830 52),(R (R Z5990 u4 4) u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2757,(R Z7413 u28 28),Z2757,Z2757⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z87,(R Z4602 u107 107),Z87,Z87⟩,⟨(R Z1124 u94 94),(R (R Z5351 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2166,(R Z6806 u4 4),Z2166,Z2166⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z364 71),(R Z4837 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1376,(R Z5444 u100 100),Z1376,Z1376⟩,⟨(R u126 Z2384 126),Z6920,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3472⟩,⟨⟨Z657,Z4988,Z657,Z657⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5724 u102 102) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u52 Z2620 52),Z7167,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3759⟩,⟨⟨(R u1 Z817 1),(R (R Z5172 u84 84) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,(R Z6554 u28 28),Z1923,Z1923⟩,⟨Z2836,Z7483,Z2836,Z2836⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4663,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,(R Z6832 u4 4),Z2212,Z2212⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z4868 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1484 93),Z5508,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6973,Z2435,Z2435⟩,Z3551⟩,⟨⟨(R Z701 u94 94),Z5041,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1720,(R Z5777 u114 114),Z1720,Z1720⟩,⟨(R u52 Z2667 52),Z7243,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3809⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5196 u26 26) u90 90) u100 100),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1993 7),(R Z6734 u4 4),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,Z7554,Z2863,Z2863⟩,(R (R (R Z4291 u26 26) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4422 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,Z5273,Z1046,Z1046⟩,⟨Z2052,(R Z6761 u4 4),Z2052,Z2052⟩,⟨(R (R Z2925 u116 116) u128 128),Z7626,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4747 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1212,(R (R (R Z5387 u26 26) u90 90) u107 107),Z1212,Z1212⟩,⟨Z2261,(R Z6863 u4 4),Z2261,Z2261⟩,Z3326⟩,⟨⟨Z503,(R (R Z4909 u84 84) u100 100),Z503,Z503⟩,⟨(R u93 Z1581 93),(R (R Z5658 u100 100) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2482,Z7049,Z2482,Z2482⟩,Z3672⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5842 u114 114),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2719,Z7347,Z2719,Z2719⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4508 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R (R Z5325 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R Z6790 u4 4),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),(R Z7755 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5404 u26 26) u90 90) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2326,(R Z6891 u28 28),Z2326,Z2326⟩,Z3425⟩,⟨⟨Z621,(R (R Z4945 u26 26) u90 90),Z621,Z621⟩,⟨Z1606,(R Z5688 u100 100),Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R Z7129 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3718⟩,⟨⟨Z798,(R (R Z5141 u84 84) u102 102),Z798,Z798⟩,⟨Z1879,Z6046,Z1879,Z1879⟩,⟨(R Z2766 u125 125),Z7440,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4611 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1129,Z1129⟩,⟨Z2177,(R Z6811 u4 4),Z2177,Z2177⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4842 u76 76) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,Z5469,Z1384,Z1384⟩,⟨(R Z2396 u102 102),Z6927,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3501⟩,⟨⟨(R u30 Z669 30),(R (R Z4996 u100 100) u114 114),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u1 Z1666 1),(R (R Z5741 u102 102) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,Z7206,Z2652,Z2652⟩,Z3763⟩,⟨⟨(R u65 Z845 65),(R Z5177 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z6717 u4 4),Z1937,Z1937⟩,⟨Z2850,Z7515,Z2850,Z2850⟩,(R Z4179 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4676 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,(R (R Z6840 u4 4) u28 28),Z2245,Z2245⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z4875 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5594 u100 100),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2448 u107 107),Z6979,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3609⟩,⟨⟨(R u7 Z707 7),Z5053,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R Z5796 u107 107) u114 114),Z1729,Z1729⟩,⟨(R u52 Z2671 52),(R Z7254 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3823⟩,⟨⟨Z926,(R (R Z5200 u26 26) u90 90),Z926,Z926⟩,⟨(R u71 Z2010 71),(R Z6740 u4 4),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2869,(R Z7568 u28 28),Z2869,Z2869⟩,(R (R Z4299 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4434 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1056,(R Z5301 u114 114),Z1056,Z1056⟩,⟨Z2064,(R (R Z6769 u4 4) u28 28),Z2064,Z2064⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7648 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4755 u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R (R (R Z5391 u26 26) u90 90) u114 114),Z1224,Z1224⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6868 u4 4),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3337⟩,⟨⟨(R Z540 u76 76),(R (R Z4915 u84 84) u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1585,(R Z5665 u100 100),Z1585,Z1585⟩,⟨Z2489,Z7063,Z2489,Z2489⟩,Z3690⟩,⟨⟨Z758,(R (R Z5090 u84 84) u100 100),Z758,Z758⟩,⟨(R Z1817 u107 107),(R Z5854 u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7383,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4539 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R (R Z5342 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R (R Z6796 u4 4) u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7800,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5408 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,Z3443⟩,⟨⟨Z632,(R (R Z4949 u26 26) u90 90),Z632,Z632⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5696 u100 100) u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),Z7146,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩,⟨⟨(R Z805 u76 76),(R Z5150 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1908,Z6370,Z1908,Z1908⟩,⟨(R Z2771 u125 125),Z7461,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R (R Z4125 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,(R Z6815 u4 4),Z2186,Z2186⟩,(R u121 Z3057 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4847 u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z5480 u107 107),Z1392,Z1392⟩,⟨Z2407,Z6938,Z2407,Z2407⟩,Z3519⟩,⟨⟨Z682,(R Z5009 u102 102),Z682,Z682⟩,⟨(R u65 Z1694 65),(R Z5752 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z7217 u28 28),Z2658,Z2658⟩,Z3778⟩,⟨⟨(R u65 Z853 65),(R (R Z5182 u84 84) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6721 u4 4) u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2854,Z7534,Z2854,Z2854⟩,(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨Z247,Z4700,Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R Z5375 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2249,(R (R Z6844 u4 4) u28 28),Z2249,Z2249⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z461 u26 26),(R (R Z4883 u76 76) u114 114),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5611 u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2452 u107 107),Z7003,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3613⟩,⟨⟨(R u7 Z716 7),(R Z5063 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5806 u107 107) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u52 Z2675 52),Z7287,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3833⟩,⟨⟨Z961,(R (R Z5204 u26 26) u90 90),Z961,Z961⟩,⟨(R u71 Z2018 71),(R Z6745 u4 4),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2875,(R Z7590 u28 28),Z2875,Z2875⟩,(R (R Z4306 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25386 ok25386)
