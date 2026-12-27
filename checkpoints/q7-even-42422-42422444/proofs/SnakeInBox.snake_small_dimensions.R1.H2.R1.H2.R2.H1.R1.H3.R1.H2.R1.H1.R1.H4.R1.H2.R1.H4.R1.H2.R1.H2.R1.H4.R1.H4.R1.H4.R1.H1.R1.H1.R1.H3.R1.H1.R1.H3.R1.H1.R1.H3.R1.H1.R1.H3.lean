import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s24690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150566944242804670516) (lf 57349) (lf 57349)) (node (lf 1515703) (lf 138001997692998) (lf 1515703) (lf 1515703)) (node (lf 53332622901280) (lf 792721498568917018) (lf 53332622901280) (lf 53332622901280)) (lf 3350935)) (node (node (lf 46731190542357) (lf 8634085142770878251080) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736546106338197510) (lf 891787497708011528) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642313) (lf 7010555471708161441828) (lf 66528037642313) (lf 66528037642313)) (lf 126455380754476)) (node (node (lf 53328528777233) (lf 138001058430984) (lf 53328528777233) (lf 53328528777233)) (node (lf 6375989323) (lf 738678302235164684) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 107764488405060) (lf 811059) (lf 811059)) (lf 131956025983066)) (node (node (lf 11812577444) (lf 1130525562998865952) (lf 11812577444) (lf 11812577444)) (node (lf 1108004269683425430) (lf 6125039689778361270292) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17249018081) (lf 8855464061865049227292))) (node (node (node (lf 4630814725) (lf 9150485880549023481910) (lf 4630814725) (lf 4630814725)) (node (lf 1564735) (lf 972852292208394248) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 104457765732378) (lf 7181492323) (lf 7181492323)) (lf 3277151)) (node (node (lf 10256632915856606773254) (lf 9150593979034708475980) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 44535120437257) (lf 7305793433487435923464) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726117) (lf 792724798848761894) (lf 15906726117) (lf 15906726117)) (lf 109963377180726)) (node (node (lf 29140078338083) (lf 16845832204) (lf 29140078338083) (lf 29140078338083)) (node (lf 101553901283135817486237712) (lf 91264431472652) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9224480056518695862450) (lf 130854232637544) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1080992560946429959)) (node (node (lf 62125695672337) (lf 1130522264866586662) (lf 62125695672337) (lf 62125695672337)) (node (lf 103972048137830297449857048) (lf 792714901499232276) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3293449) (lf 8043618180232095678508))) (node (node (node (lf 42334217805837) (lf 9150639002936354357302) (lf 42334217805837) (lf 42334217805837)) (node (lf 17248493729) (lf 7969669054559328321544) (lf 17248493729) (lf 17248493729)) (node (lf 1099008066820260036) (lf 118753161986074) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 13690830872)) (node (node (lf 50031738707987) (lf 9150621005030519259220) (lf 50031738707987) (lf 50031738707987)) (node (lf 936859236700815496) (lf 972852293282758664) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449960551) (lf 999895880608120874) (lf 7449960551) (lf 7449960551)) (lf 128655343566906)) (node (node (lf 11879637157) (lf 1130500273559961622) (lf 11879637157) (lf 11879637157)) (node (lf 1745107) (lf 107764488110092) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 1071965570347909190) (lf 2023607) (lf 2023607)) (lf 1117002666804314136)) (node (node (lf 12550840499) (lf 1130507971886301232) (lf 12550840499) (lf 12550840499)) (node (lf 51683154083866) (lf 82466190868502) (lf 51683154083866) (lf 51683154083866)) (lf 3293463) (lf 9150593961442522431532))) (node (node (node (lf 5435957261) (lf 9150666026733141884986) (lf 5435957261) (lf 5435957261)) (node (lf 55530505183301) (lf 7969714090555602108424) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 87967910150176) (lf 135805189808295) (lf 135805189808295)) (lf 119857237147676)) (node (node (lf 120957017759892) (lf 8855473108646722584676) (lf 120957017759892) (lf 120957017759892)) (node (lf 44535388872717) (lf 82465117093900) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129789796432) (lf 118753161986090) (lf 62129789796432) (lf 62129789796432)) (lf 126457528238156)) (node (node (lf 32438613270563) (lf 138001460477978) (lf 32438613270563) (lf 32438613270563)) (node (lf 9002984002601856041108) (lf 675621310784782356) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105589) (lf 1117019159478976536)) (node (node (lf 65425170161687) (lf 138004682702958) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832738461) (lf 792716002755739670) (lf 14832738461) (lf 14832738461)) (lf 3260711) (lf 9150404814656219037748)))) (node (node (node (node (lf 286739) (lf 8486529193584326639668) (lf 286739) (lf 286739)) (node (lf 16711622837) (lf 138003608223818) (lf 16711622837) (lf 16711622837)) (node (lf 123710025179345) (lf 936836688792256538) (lf 123710025179345) (lf 123710025179345)) (lf 3260743)) (node (node (lf 46732801187861) (lf 8855464086054305038408) (lf 46732801187861) (lf 46732801187861)) (node (lf 44535120453701) (lf 1071931485487185928) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 792723701350400036) (lf 61030076604459) (lf 61030076604459)) (lf 102266661453876)) (node (node (lf 10625756950164884619280) (lf 1130517864806744072) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7449862223) (lf 891800691847462924) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 108864000032838) (lf 2007267) (lf 2007267)) (lf 126458870415456)) (node (node (lf 129754184655012) (lf 137999715483684) (lf 129754184655012) (lf 129754184655012)) (node (lf 53332287332425) (lf 7305631310497920057364) (lf 53332287332425) (lf 53332287332425)) (lf 2105569) (lf 9150620974244193681436))) (node (node (node (lf 581639) (lf 8265096208204882935862) (lf 581639) (lf 581639)) (node (lf 4228341807) (lf 666607516607741960) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 96761989693466) (lf 15504023779) (lf 15504023779)) (lf 3285391)) (node (node (lf 48929945346069) (lf 9150666036628746534988) (lf 48929945346069) (lf 48929945346069)) (node (lf 57730333810761) (lf 882780300735184904) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177933) (lf 1071957877524906022) (lf 16175177933) (lf 16175177933)) (lf 123157516910646)) (node (node (lf 12148121765) (lf 138002668584972) (lf 12148121765) (lf 12148121765)) (node (lf 132506252353741) (lf 107756703268876) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007221) (lf 972881979022852158) (lf 2007221) (lf 2007221)) (lf 1116978477548142616)) (node (node (lf 1369155862660497424) (lf 138000520839210) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 15101272265) (lf 1071938082556952596) (lf 15101272265) (lf 15101272265)) (lf 3244301) (lf 8265042159511796252716))) (node (node (node (lf 9887797121271134814221) (lf 8265060181606887161914) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 140750240546976) (lf 747672307484540936) (lf 140750240546976) (lf 140750240546976)) (node (lf 1099008066820014244) (lf 738678304785334304) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 15301640216)) (node (node (lf 10404369013426501148690) (lf 8634085152666482901082) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 58829174317131) (lf 720657306387382284) (lf 58829174317131) (lf 58829174317131)) (node (lf 110620845065368920025317422) (lf 12348637226) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 116561655005256)) (node (node (lf 11879637129) (lf 137998776221718) (lf 11879637129) (lf 11879637129)) (node (lf 48933972254741) (lf 122058139484172) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121139288) (lf 972886378143219782) (lf 8121139288) (lf 8121139288)) (lf 1080980466318344216)) (node (node (lf 3557179412) (lf 1130517867491098672) (lf 3557179412) (lf 3557179412)) (node (lf 137453853442267) (lf 82470351618070) (lf 137453853442267) (lf 137453853442267)) (lf 3244315) (lf 8855473077860397006892))) (node (node (node (lf 3288604689) (lf 8486421118188385828936) (lf 3288604689) (lf 3288604689)) (node (lf 125908377215173) (lf 738665110645800968) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108012517094375590) (lf 747687700915863588) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 128653330300956)) (node (node (lf 2214846491) (lf 8855491124144743727206) (lf 2214846491) (lf 2214846491)) (node (lf 121510062301381) (lf 87963077918732) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057660081) (lf 122052770775082) (lf 132507057660081) (lf 132507057660081)) (lf 119860995244116)) (node (node (lf 10994736874783114616866) (lf 138003205521434) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 14564352151) (lf 720657306387431444) (lf 14564352151) (lf 14564352151)) (lf 2007261) (lf 7527082315773431414812)) (node (node (lf 105015777091735) (lf 138001460576318) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034719) (lf 972878684648833046) (lf 53332690034719) (lf 53332690034719)) (lf 3195179) (lf 8043681235024925491252)))) (node (node (node (node (lf 872488965) (lf 9150620987438333214772) (lf 872488965) (lf 872488965)) (node (lf 34638576050203) (lf 138002668781648) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345375905) (lf 792723697592205338) (lf 141302345375905) (lf 141302345375905)) (lf 3244363)) (node (node (lf 14228357269) (lf 8855491107652069310536) (lf 14228357269) (lf 14228357269)) (node (lf 48933703852103) (lf 101164197167112) (lf 48933703852103) (lf 48933703852103)) (node (lf 60480320782378) (lf 7674701308757696561188) (lf 60480320782378) (lf 60480320782378)) (lf 119858847760436)) (node (node (lf 2617548835) (lf 1130534357481406472) (lf 2617548835) (lf 2617548835)) (node (lf 62127843434569) (lf 999887084514967564) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023635) (lf 122058139484234) (lf 2023635) (lf 2023635)) (lf 136354475212896)) (node (node (lf 7449485359) (lf 1130525563267301412) (lf 7449485359) (lf 7449485359)) (node (lf 48933972287513) (lf 8191075026037589147668) (lf 48933972287513) (lf 48933972287513)) (lf 3227907) (lf 9150395803058917769260))) (node (node (node (lf 9740205138888510980100) (lf 8634058111277509328950) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819316918) (lf 6051207670890045292552) (lf 12819316918) (lf 12819316918)) (node (lf 1876069) (lf 122058139484186) (lf 1876069) (lf 1876069)) (lf 12214255623)) (node (node (lf 18143619751945) (lf 8486511196778003169364) (lf 18143619751945) (lf 18143619751945)) (node (lf 114912455614661) (lf 8191246156226359771144) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906480301) (lf 972868784883318822) (lf 15906480301) (lf 15906480301)) (lf 131953610063926)) (node (node (lf 125356406571173) (lf 134700106858516) (lf 125356406571173) (lf 125356406571173)) (node (lf 131955422757064) (lf 6979665932) (lf 131955422757064) (lf 131955422757064)) (node (lf 974951) (lf 7674737355146901635140) (lf 974951) (lf 974951)) (lf 900818886352863256)) (node (node (lf 1974449) (lf 16442277930) (lf 1974449) (lf 1974449)) (node (lf 136903762026697) (lf 882806691967041556) (lf 136903762026697) (lf 136903762026697)) (lf 3211535) (lf 8265096202707324796972))) (node (node (node (lf 647185) (lf 8486484160886587736122) (lf 647185) (lf 647185)) (node (lf 5033730115) (lf 891787497707880456) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 792721500313878560) (lf 57731273252903) (lf 57731273252903)) (lf 16643981336)) (node (node (lf 15944730714125) (lf 8855473103149164445786) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979607107) (lf 101165002031116) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436268774) (lf 130854232637482) (lf 131957436268774) (lf 131957436268774)) (lf 126457259802696)) (node (node (lf 12416491657) (lf 137998776467478) (lf 12416491657) (lf 12416491657)) (node (lf 48384216432660) (lf 107757106135052) (lf 48384216432660) (lf 48384216432660)) (node (lf 1121531563521802424) (lf 122052770775114) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1035951066443415576)) (node (node (lf 101716973625493) (lf 1130534360165761072) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853205) (lf 720658410730946582) (lf 14832853205) (lf 14832853205)) (lf 3211553) (lf 9150666019036560490540))) (node (node (node (lf 1812111379) (lf 8265096218100487585864) (lf 1812111379) (lf 1812111379)) (node (lf 125358554284229) (lf 7305658325498614562824) (lf 125358554284229) (lf 125358554284229)) (node (lf 66527500755045) (lf 855774093314965540) (lf 66527500755045) (lf 66527500755045)) (lf 100067101294636)) (node (node (lf 2080595991) (lf 137997836189704) (lf 2080595991) (lf 2080595991)) (node (lf 129756332400836) (lf 96760244682764) (lf 129756332400836) (lf 129756332400836)) (node (lf 1085498367919390896) (lf 7231979457584931782704) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 128657088397396)) (node (node (lf 26941055131685) (lf 1130494776672829472) (lf 26941055131685) (lf 26941055131685)) (node (lf 16577667223) (lf 792714901499101204) (lf 16577667223) (lf 16577667223)) (lf 7986864191) (lf 8633913981795782049820)) (node (node (lf 135802505322647) (lf 138001460822078) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321435) (lf 891795194558070806) (lf 15101321435) (lf 15101321435)) (lf 3178801) (lf 7822338320538517733428)))) (node (node (node (node (lf 1409392645) (lf 8043618185729653817398) (lf 1409392645) (lf 1409392645)) (node (lf 32438948806682) (lf 1130534363252768862) (lf 32438948806682) (lf 32438948806682)) (node (lf 9445746396616225063072) (lf 101166210138138) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3342673)) (node (node (lf 1237015) (lf 9150539935839179931724) (lf 1237015) (lf 1237015)) (node (lf 48933166964745) (lf 7305766411889671651336) (lf 48933166964745) (lf 48933166964745)) (node (lf 137454927315179) (lf 90166933405732) (lf 137454927315179) (lf 137454927315179)) (lf 128654940913716)) (node (node (lf 6644097059) (lf 137999715434508) (lf 6644097059) (lf 6644097059)) (node (lf 62127843418129) (lf 90164919828492) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056371) (lf 114361558171728) (lf 2056371) (lf 2056371)) (lf 136354743648356)) (node (node (lf 4228243495) (lf 1130507971215212582) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769369) (lf 6493992585651732906004) (lf 66526963769369) (lf 66526963769369)) (lf 3350935) (lf 8633895976193365557292))) (node (node (node (lf 42333143965709) (lf 9150593966940080570422) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819243169) (lf 828744803935240200) (lf 12819243169) (lf 12819243169)) (node (lf 55531914428452) (lf 107757106135066) (lf 55531914428452) (lf 55531914428452)) (lf 12080021528)) (node (node (lf 32437673631771) (lf 8486529211176512684116) (lf 32437673631771) (lf 32437673631771)) (node (lf 114912455614601) (lf 972852292208902152) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584211051) (lf 855780690384781354) (lf 7584211051) (lf 7584211051)) (lf 119859250413626)) (node (node (lf 10847144912193109417990) (lf 137998775828502) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107603027) (lf 96761989693452) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 936856481612562500) (lf 2040055) (lf 2040055)) (lf 954863182198259736)) (node (node (lf 3959873587) (lf 138003608223786) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 101165002719252) (lf 52232909905947) (lf 52232909905947)) (lf 3326223) (lf 8412697176895033917484))) (node (node (node (lf 9961593105864873607174) (lf 8634112156672061128762) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6644392003) (lf 1071931485487054856) (lf 6644392003) (lf 6644392003)) (node (lf 65427854647335) (lf 891800692116209696) (lf 65427854647335) (lf 65427854647335)) (lf 102265050841116)) (node (node (lf 15944663597068) (lf 8855473106447699329120) (lf 15944663597068) (lf 15944663597068)) (node (lf 1679437) (lf 936830091722391564) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 891820483057057834) (lf 1974385) (lf 1974385)) (lf 116561923440716)) (node (node (lf 101166211170440) (lf 137999849668634) (lf 101166211170440) (lf 101166211170440)) (node (lf 119311307415701) (lf 6979928076) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 999917871512141912) (lf 2056379) (lf 2056379)) (lf 1035953265466703896)) (node (node (lf 1098979476296204436) (lf 16845832266) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101305037) (lf 747680006481952790) (lf 15101305037) (lf 15101305037)) (lf 3227941) (lf 8043600170231632674868))) (node (node (node (lf 1220629) (lf 8634058121173113978952) (lf 1220629) (lf 1220629)) (node (lf 56630151028807) (lf 8781397851398063046664) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 999889283538305060) (lf 66527500755017) (lf 66527500755017)) (lf 112161729380396)) (node (node (lf 6375596055) (lf 1130493675550572552) (lf 6375596055) (lf 6375596055)) (node (lf 5436465223) (lf 108856348983308) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 104465953521726) (lf 974947) (lf 974947)) (lf 125358956118106)) (node (node (lf 26391299309604) (lf 1130507970812559392) (lf 26391299309604) (lf 26391299309604)) (node (lf 14966907031) (lf 936830091722440724) (lf 14966907031) (lf 14966907031)) (lf 7919747134) (lf 8486484144393913319452)) (node (node (lf 9076653868811560468630) (lf 138001997447238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018337) (lf 82470352011286) (lf 53332690018337) (lf 53332690018337)) (lf 3162431) (lf 8634031088580233429044))))) (node (node (node (node (node (lf 155653) (lf 8634085131775761973300) (lf 155653) (lf 155653)) (node (lf 16711622839) (lf 1130534361642156102) (lf 16711622839) (lf 16711622839)) (node (lf 53332622835744) (lf 101165807435802) (lf 53332622835744) (lf 53332622835744)) (lf 3162439)) (node (node (lf 46732801155093) (lf 8855446071655795523656) (lf 46732801155093) (lf 46732801155093)) (node (lf 15503794375) (lf 74771757088776) (lf 15503794375) (lf 15503794375)) (node (lf 13282196226605860044872) (lf 792723699337134116) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 128654404042796)) (node (node (lf 10625473221738958618640) (lf 1130507969201946632) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7449731147) (lf 87963749056524) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 108863999787078) (lf 679987) (lf 679987)) (lf 1117012562409111559)) (node (node (lf 129754184655012) (lf 137999447556128) (lf 129754184655012) (lf 129754184655012)) (node (lf 1108007568620961942) (lf 720657307058569236) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 2105593) (lf 9150611967044938924060))) (node (node (node (lf 73735) (lf 8043699250522946633782) (lf 73735) (lf 73735)) (node (lf 34638576148527) (lf 74773770108936) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024067) (lf 4966400026) (lf 6913024067) (lf 6913024067)) (lf 3318163)) (node (node (lf 1491095) (lf 9150611993433217990732) (lf 1491095) (lf 1491095)) (node (lf 57730333745221) (lf 882780298721918984) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726093) (lf 891813892429758502) (lf 15906726093) (lf 15906726093)) (lf 112162400469046)) (node (node (lf 55528894341157) (lf 138001460477964) (lf 55528894341157) (lf 55528894341157)) (node (lf 101553901350691461298454544) (lf 96760244813836) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040053) (lf 882809985535868990) (lf 2040053) (lf 2040053)) (lf 131957099724906)) (node (node (lf 1369121227842879504) (lf 1130525563401519142) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101272277) (lf 101165002211348) (lf 15101272277) (lf 15101272277)) (lf 3326217) (lf 8486340038001930223660))) (node (node (node (lf 9887652997286160605188) (lf 9150666024534118629430) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 17248428193) (lf 8191029983444245594120) (lf 17248428193) (lf 17248428193)) (node (lf 1099008066820260004) (lf 122052099522586) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 14227767320)) (node (node (lf 10404224882845128286226) (lf 9150639019429028773972) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 972888033719779464) (lf 8781623031379431981064) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076833839) (lf 96764002959402) (lf 61030076833839) (lf 61030076833839)) (lf 131953878499386)) (node (node (lf 12416508069) (lf 138001058545686) (lf 12416508069) (lf 12416508069)) (node (lf 14698586323) (lf 108863999754252) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 7969930297422576746566) (lf 2039929) (lf 2039929)) (lf 1026937269984591896)) (node (node (lf 12550856883) (lf 1130511270421233712) (lf 12550856883) (lf 12550856883)) (node (lf 50033282596890) (lf 101165136298006) (lf 50033282596890) (lf 50033282596890)) (lf 3326231) (lf 8634103141776224976940))) (node (node (node (lf 2214731785) (lf 7822338331533634011208) (lf 2214731785) (lf 2214731785)) (node (lf 55531042086981) (lf 720650714149552136) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 936836690403262496) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 123155772080156)) (node (node (lf 14765260957) (lf 9150621013826612281444) (lf 14765260957) (lf 14765260957)) (node (lf 43985633099844) (lf 101165136265228) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129789796400) (lf 122052099522602) (lf 62129789796400) (lf 62129789796400)) (lf 128656551526476)) (node (node (lf 58827831877675) (lf 138001997414426) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002017000365523092) (lf 7010438369321756573716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105581) (lf 1080992560946429976)) (node (node (lf 531454995955236886) (lf 1130511271360757822) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1826911) (lf 7969786155846221561878) (lf 1826911) (lf 1826911)) (lf 3309863) (lf 9150422829054728552500)))) (node (node (node (node (lf 548883) (lf 8855464075059188760628) (lf 548883) (lf 548883)) (node (lf 16711622837) (lf 16845176906) (lf 16711622837) (lf 16711622837)) (node (lf 123710025179297) (lf 972865486348091418) (lf 123710025179297) (lf 123710025179297)) (lf 3293511)) (node (node (lf 46732801122309) (lf 9150611991234194735176) (lf 46732801122309) (lf 46732801122309)) (node (lf 48933166964805) (lf 792708306174345224) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830516477995) (lf 101166076215332) (lf 58830516477995) (lf 58830516477995)) (lf 109963242962996)) (node (node (lf 10625756950164750401552) (lf 1130522262853320712) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1712209) (lf 87965896540172) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 1071965575314260038) (lf 2007219) (lf 2007219)) (lf 128657893703776)) (node (node (lf 3288719403) (lf 1130507971080994852) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 720657309206052884) (lf 66526963769429) (lf 66526963769429)) (lf 3162371) (lf 8855491083462813499420))) (node (node (node (lf 1122313) (lf 8634031089679745056822) (lf 1122313) (lf 1122313)) (node (lf 4228341791) (lf 7674512142180183867400) (lf 4228341791) (lf 4228341791)) (node (lf 15772459235) (lf 12348637210) (lf 15772459235) (lf 15772459235)) (lf 3252619)) (node (node (lf 18143619768329) (lf 8265123246295321624660) (lf 18143619768329) (lf 18143619768329)) (node (lf 48933703852041) (lf 891787497976676360) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177901) (lf 855775193632063526) (lf 16175177901) (lf 16175177901)) (lf 125356540198966)) (node (node (lf 15369347237) (lf 138003205521420) (lf 15369347237) (lf 15369347237)) (node (lf 132506252353737) (lf 4966400012) (lf 132506252353737) (lf 132506252353737)) (node (lf 991351) (lf 999903577189728318) (lf 991351) (lf 991351)) (lf 819749693805658136)) (node (node (lf 1450157) (lf 16845832234) (lf 1450157) (lf 1450157)) (node (lf 16711950553) (lf 828759098391920660) (lf 16711950553) (lf 16711950553)) (lf 3260685) (lf 8043699245025388494892))) (node (node (node (lf 139271) (lf 9150503897146556252218) (lf 139271) (lf 139271)) (node (lf 140750240481440) (lf 74769609474056) (lf 140750240481440) (lf 140750240481440)) (node (lf 1892455) (lf 747685504040091680) (lf 1892455) (lf 1892455)) (lf 15435874328)) (node (node (lf 1286173) (lf 9150593986731289870426) (lf 1286173) (lf 1286173)) (node (lf 50032947060803) (lf 738671705165299724) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192090855) (lf 114361557975082) (lf 132507192090855) (lf 132507192090855)) (lf 119860189937736)) (node (node (lf 12416508041) (lf 1130517865746268182) (lf 12416508041) (lf 12416508041)) (node (lf 48384216547396) (lf 12348882956) (lf 48384216547396) (lf 48384216547396)) (node (lf 1153058410315284696) (lf 972891874627551306) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1117009263874179096)) (node (node (lf 29140413874196) (lf 1130522265537675312) (lf 29140413874196) (lf 29140413874196)) (node (lf 137453719216338) (lf 720658406570197014) (lf 137453719216338) (lf 137453719216338)) (lf 3277083) (lf 9150620983040286703660))) (node (node (node (lf 5436088337) (lf 8855355999663247949896) (lf 5436088337) (lf 5436088337)) (node (lf 125908377247941) (lf 7969732104954111623176) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 747687703063347236) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 131951865233436)) (node (node (lf 2214846487) (lf 9150639029324633423974) (lf 2214846487) (lf 2214846487)) (node (lf 130306155323589) (lf 90162369609740) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419117745) (lf 891813893100847152) (lf 141303419117745) (lf 141303419117745)) (lf 123159530176596)) (node (node (lf 10994736881380318609451) (lf 138003608223770) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14967054535) (lf 738671705165348884) (lf 14967054535) (lf 14967054535)) (lf 1941725) (lf 9150395794262824747036)) (node (node (lf 105015642841255) (lf 1130517868430622782) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338079) (lf 1071957876451164182) (lf 6510338079) (lf 6510338079)) (lf 3244331) (lf 8265042163909842763828)))) (node (node (node (node (lf 1409359877) (lf 8855491096656953032756) (lf 1409359877) (lf 1409359877)) (node (lf 32439015923739) (lf 1130534362313244752) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746397716005191888) (lf 101166075904026) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178833)) (node (node (lf 14228553877) (lf 9150639012831959007304) (lf 14228553877) (lf 14228553877)) (node (lf 57729796874311) (lf 936849886690279432) (lf 57729796874311) (lf 57729796874311)) (node (lf 58830449360938) (lf 8191210142822503530532) (lf 58830449360938) (lf 58830449360938)) (lf 123157382692916)) (node (node (lf 2885984291) (lf 137998775795724) (lf 2885984291) (lf 2885984291)) (node (lf 53331750395977) (lf 90162772344844) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 12348883018) (lf 2023603) (lf 2023603)) (lf 126459138850916)) (node (node (lf 3154468903) (lf 137999849701414) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 720657311219318804) (lf 66526426865689) (lf 66526426865689)) (lf 3252619) (lf 7822239236948668891180))) (node (node (node (lf 9740205143287027277830) (lf 9150566945342316298294) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819308721) (lf 6124994647185017716744) (lf 12819308721) (lf 12819308721)) (node (lf 57731139018789) (lf 12348882970) (lf 57731139018789) (lf 57731139018789)) (lf 16643981319)) (node (node (lf 48930482233365) (lf 8634085149367948017748) (lf 48930482233365) (lf 48930482233365)) (node (lf 119310502125765) (lf 891787499989942280) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855504637150434525356) (lf 999890383050194982) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 136351656640566)) (node (node (lf 1368103) (lf 1130500273425743892) (lf 1368103) (lf 1368103)) (node (lf 131956429430988) (lf 130849266024460) (lf 131956429430988) (lf 131956429430988)) (node (lf 974903) (lf 7969885260326791331908) (lf 974903) (lf 974903)) (lf 1008905279020367896)) (node (node (lf 1466419) (lf 16844931114) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 101165002473492) (lf 136904298930377) (lf 136904298930377)) (lf 3244303) (lf 8634031084182186917932))) (node (node (node (lf 385055) (lf 8634058113476532584506) (lf 385055) (lf 385055)) (node (lf 5033746499) (lf 74771756957704) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 101165807779872) (lf 65428391780423) (lf 65428391780423)) (lf 94568469331996)) (node (node (lf 18143888187405) (lf 8855491117547673960538) (lf 18143888187405) (lf 18143888187405)) (node (lf 12175256455500821782594) (lf 855765297221763084) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 16108085482) (lf 882809985133166634) (lf 16108085482) (lf 16108085482)) (lf 128656283091016)) (node (node (lf 12416589961) (lf 1130534358420930582) (lf 12416589961) (lf 12416589961)) (node (lf 117112149942421) (lf 108856617779212) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410180837560) (lf 1071978764487606346) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 1053965465221333016)) (node (node (lf 1098979476296319140) (lf 138001461477438) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853197) (lf 738672805079711766) (lf 14832853197) (lf 14832853197)) (lf 3244321) (lf 7379517383576880857140))) (node (node (node (lf 1812127763) (lf 8634031099575349706824) (lf 1812127763) (lf 1812127763)) (node (lf 125358554316997) (lf 747672309900558344) (lf 125358554316997) (lf 125358554316997)) (node (lf 57731273498697) (lf 891802890870800420) (lf 57731273498697) (lf 57731273498697)) (lf 837764092583575559)) (node (node (lf 4228112411) (lf 1130485978969063432) (lf 4228112411) (lf 4228112411)) (node (lf 129757137731789) (lf 12348243980) (lf 129757137731789) (lf 129757137731789)) (node (lf 9445818464107209818288) (lf 855780691190202416) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 131955623329876)) (node (node (lf 26941055131661) (lf 137999447048224) (lf 26941055131661) (lf 26941055131661)) (node (lf 14967005335) (lf 101165002080276) (lf 14967005335) (lf 14967005335)) (lf 7986733119) (lf 9150422815860589019164)) (node (node (lf 9076653869361651925158) (lf 1130534361105285182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034212570) (lf 936831191234461718) (lf 15034212570) (lf 15034212570)) (lf 3211569) (lf 8855355988668131672116)))) (node (node (node (node (lf 2483134469) (lf 8633913996089433210934) (lf 2483134469) (lf 2483134469)) (node (lf 137451705688242) (lf 675614712372756488) (lf 137451705688242) (lf 137451705688242)) (node (lf 1859683) (lf 91264431472666) (lf 1859683) (lf 1859683)) (lf 3178841)) (node (node (lf 84022336846697872777953286) (lf 9150566957436944203852) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 57729259986953) (lf 855758700957646856) (lf 57729259986953) (lf 57729259986953)) (node (lf 137454793089250) (lf 882796790993469478) (lf 137454793089250) (lf 137454793089250)) (lf 131953475846196)) (node (node (lf 3422904355) (lf 137999849668620) (lf 3422904355) (lf 3422904355)) (node (lf 62128917192777) (lf 972867685371379724) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 1071971072872398928) (lf 1859795) (lf 1859795)) (lf 128658296356966)) (node (node (lf 7449468967) (lf 1130512369261789222) (lf 7449468967) (lf 7449468967)) (node (lf 66526426767385) (lf 828752501322055700) (lf 66526426767385) (lf 66526426767385)) (lf 3178761) (lf 9150404810258172526636))) (node (node (node (lf 42334217707533) (lf 8486529194683838267446) (lf 42334217707533) (lf 42334217707533)) (node (lf 17248542897) (lf 7231799291609604079624) (lf 17248542897) (lf 17248542897)) (node (lf 57181383196708) (lf 108856617779226) (lf 57181383196708) (lf 57181383196708)) (lf 12214255640)) (node (node (lf 50029859676187) (lf 8855464092651374805076) (lf 50029859676187) (lf 50029859676187)) (node (lf 114912455598217) (lf 7969930263337716285448) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929871) (lf 882802288551657514) (lf 62129856929871) (lf 62129856929871)) (lf 123157785346106)) (node (node (lf 88859811120685952352403462) (lf 1130491477466808342) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704933443) (lf 972874282441244684) (lf 5704933443) (lf 5704933443)) (node (lf 16712130743) (lf 972885278631592004) (lf 16712130743) (lf 16712130743)) (lf 1026920777309929496)) (node (node (lf 3959840803) (lf 16845176874) (lf 3959840803) (lf 3959840803)) (node (lf 52232909840411) (lf 1071957876316946452) (lf 52232909840411) (lf 52232909840411)) (lf 3162391) (lf 8486484153190006341676))) (node (node (node (lf 1140957193) (lf 8855473085556978401338) (lf 1140957193) (lf 1140957193)) (node (lf 1613893) (lf 720650709988802568) (lf 1613893) (lf 1613893)) (node (lf 4353927053985891008550) (lf 936836688792600608) (lf 4353927053985891008550) (lf 4353927053985891008550)) (lf 109961632350236)) (node (node (lf 17594132365324) (lf 9150621011627589025888) (lf 17594132365324) (lf 17594132365324)) (node (lf 44535388921925) (lf 972858889278226444) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 108856617779242) (lf 62129856913457) (lf 62129856913457)) (lf 119860458373196)) (node (node (lf 101166882275464) (lf 16844668954) (lf 101166882275464) (lf 101166882275464)) (node (lf 121510330671253) (lf 122052770775052) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105595) (lf 1071975465952804952) (lf 2105595) (lf 2105595)) (lf 1080989262411497496)) (node (node (lf 1499191) (lf 138002669437008) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 82468338483222) (lf 15101304989) (lf 15101304989)) (lf 3162407) (lf 8264961099116549947444))) (node (node (node (lf 46731190509587) (lf 8855419050058031251528) (lf 46731190509587) (lf 46731190509587)) (node (lf 12027628456416746422278) (lf 101164196904968) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66528037642341) (lf 90166933143588) (lf 66528037642341) (lf 66528037642341)) (lf 116559775957036)) (node (node (lf 6375858207) (lf 1130494775062216712) (lf 6375858207) (lf 6375858207)) (node (lf 6376005711) (lf 4966268940) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 107764488159300) (lf 974931) (lf 974931)) (lf 126458467762266)) (node (node (lf 26391299309580) (lf 1130512368859136032) (lf 26391299309580) (lf 26391299309580)) (node (lf 1108007568621060294) (lf 972858889278275604) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 7919616062) (lf 9150566931048665137180)) (node (node (lf 12416639157) (lf 1130517868967493702) (lf 12416639157) (lf 12416639157)) (node (lf 53332689952801) (lf 1071939182068842518) (lf 53332689952801) (lf 53332689952801)) (lf 3244351) (lf 9150539922645040398388))))) (node (node (node (node (node (lf 286725) (lf 8855446060660679245876) (lf 286725) (lf 286725)) (node (lf 16711622839) (lf 138002668585034) (lf 16711622839) (lf 16711622839)) (node (lf 53332220182560) (lf 891800691847462938) (lf 53332220182560) (lf 53332220182560)) (lf 3211591)) (node (node (lf 29139004465157) (lf 9150593976835685220424) (lf 29139004465157) (lf 29139004465157)) (node (lf 15436677319) (lf 972852292208640008) (lf 15436677319) (lf 15436677319)) (node (lf 1925227) (lf 7969786163542802956324) (lf 1925227) (lf 1925227)) (lf 136350985551916)) (node (node (lf 87046200935750735069642768) (lf 1130512367248523272) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6375989319) (lf 101165807435788) (lf 6375989319) (lf 6375989319)) (node (lf 64877763379250) (lf 936857586492899398) (lf 64877763379250) (lf 64877763379250)) (lf 136354072559706)) (node (node (lf 15839133869) (lf 1130534359092019232) (lf 15839133869) (lf 15839133869)) (node (lf 1108007568218308758) (lf 828750302298767380) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 17248952545) (lf 8634112140179386712092))) (node (node (node (lf 188423) (lf 8265060179407863906358) (lf 188423) (lf 188423)) (node (lf 34638576148511) (lf 5903624711100845686792) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181459523) (lf 130849266024474) (lf 7181459523) (lf 7181459523)) (lf 3342697)) (node (node (lf 18143619768341) (lf 9150621000632472748108) (lf 18143619768341) (lf 18143619768341)) (node (lf 48933166948361) (lf 7674728314962298044424) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 101166210433062) (lf 15906726061) (lf 15906726061)) (lf 116560447045686)) (node (node (lf 10773132750418740527108) (lf 138001997414412) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 123709085556937) (lf 12348375052) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007269) (lf 891817184790626366) (lf 2007269) (lf 2007269)) (lf 136355146301546)) (node (node (lf 11216124826914795126800) (lf 137999850209318) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564368585) (lf 855765297221943316) (lf 14564368585) (lf 14564368585)) (lf 3178765) (lf 8633913990591875072044))) (node (node (node (lf 9887797112474236461060) (lf 8043681238323460374586) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 104465954111648) (lf 675614717875765256) (lf 104465954111648) (lf 104465954111648)) (node (lf 1099004218327990436) (lf 6979928090) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 14630469656)) (node (node (lf 10404368998033204142098) (lf 9150666041026793046100) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 972891882211819656) (lf 675621309442588684) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7449960527) (lf 1071953475719790634) (lf 7449960527) (lf 7449960527)) (lf 136351925076026)) (node (node (lf 11208532105) (lf 1130507970141470742) (lf 11208532105) (lf 11208532105)) (node (lf 1794259) (lf 12348637196) (lf 1794259) (lf 1794259)) (node (lf 66528373178456) (lf 8191291226307494019142) (lf 66528373178456) (lf 66528373178456)) (lf 1035944469373550616)) (node (node (lf 1482805) (lf 1130512369932877872) (lf 1482805) (lf 1482805)) (node (lf 122610379350227) (lf 82468338352150) (lf 122610379350227) (lf 122610379350227)) (lf 3162395) (lf 9150611975841031946284))) (node (node (node (lf 3288473609) (lf 8265060189303468556360) (lf 3288473609) (lf 3288473609)) (node (lf 117111747322053) (lf 738665108498317320) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 972865487422292000) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 125354795368476)) (node (node (lf 14765236372) (lf 9150639028225121796196) (lf 14765236372) (lf 14765236372)) (node (lf 42336164282380) (lf 882787994900283404) (lf 42336164282380) (lf 42336164282380)) (node (lf 62129789599792) (lf 6979928106) (lf 62129789599792) (lf 62129789599792)) (lf 131955086458956)) (node (node (lf 58827831894059) (lf 16844931098) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002018649834291348) (lf 7674521155976508391444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105565) (lf 1117024657037197336)) (node (node (lf 101717107957911) (lf 1130512370872401982) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034767) (lf 101165136691222) (lf 53332690034767) (lf 53332690034767)) (lf 3326247) (lf 7527172400960118521908)))) (node (node (node (node (lf 548899) (lf 9150611980239078457396) (lf 548899) (lf 548899)) (node (lf 2039993) (lf 138004682096714) (lf 2039993) (lf 2039993)) (node (lf 123710025113761) (lf 999887084514967578) (lf 123710025113761) (lf 123710025113761)) (lf 3342663)) (node (node (lf 117110136348821) (lf 8855473093253559795784) (lf 117110136348821) (lf 117110136348821)) (node (lf 57729259987013) (lf 7969786148149640167432) (lf 57729259987013) (lf 57729259987013)) (node (lf 60480320979018) (lf 101166076461092) (lf 60480320979018) (lf 60480320979018)) (lf 112162266251316)) (node (node (lf 15100813469) (lf 1130525561388253192) (lf 15100813469) (lf 15100813469)) (node (lf 44535523156041) (lf 936836688792256524) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056439) (lf 114361557975114) (lf 2056439) (lf 2056439)) (lf 131956428636256)) (node (node (lf 3288719399) (lf 137999715745828) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332377) (lf 7674566191972782178324) (lf 53332287332377) (lf 53332287332377)) (lf 3187075) (lf 9150638988642703196188))) (node (node (node (lf 9739988966106397196292) (lf 9150539923744552026166) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11732412989545260630046) (lf 666607518621007880) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 114361557975066) (lf 15772475619) (lf 15772475619)) (lf 3187075)) (node (node (lf 48930482233367) (lf 9150566961834990714964) (lf 48930482233367) (lf 48930482233367)) (node (lf 57729796874249) (lf 7674737322161552801800) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 891803990651093030) (lf 15906676941) (lf 15906676941)) (lf 126456051843126)) (node (node (lf 15369412773) (lf 138003608223756) (lf 15369412773) (lf 15369412773)) (node (lf 1080987069898653896) (lf 118753161723916) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8121147495) (lf 104460584566846) (lf 8121147495) (lf 8121147495)) (lf 954857684640038936)) (node (node (lf 16174686381) (lf 138001460477994) (lf 16174686381) (lf 16174686381)) (node (lf 16711885001) (lf 7010555462912068419604) (lf 16711885001) (lf 16711885001)) (lf 3293453) (lf 8265060173910305767468))) (node (node (node (lf 253969) (lf 9150539925943575281722) (lf 253969) (lf 253969)) (node (lf 140749837828256) (lf 792708304429334536) (lf 140749837828256) (lf 140749837828256)) (node (lf 61029942616135) (lf 87965896622112) (lf 61029942616135) (lf 61029942616135)) (lf 15704342552)) (node (node (lf 18143888236565) (lf 9150612001129799385178) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979623499) (lf 747678904554258444) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436268774) (lf 118759604551722) (lf 131957436268774) (lf 131957436268774)) (lf 123158724870216)) (node (node (lf 12416589989) (lf 1130522263792844822) (lf 12416589989) (lf 12416589989)) (node (lf 48384216547348) (lf 882809985133166604) (lf 48384216547348) (lf 48384216547348)) (node (lf 1153058410315284664) (lf 114356189265994) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1026940568519524376)) (node (node (lf 3557064724) (lf 1130525564072607792) (lf 3557064724) (lf 3557064724)) (node (lf 137453853434066) (lf 720658408717680662) (lf 137453853434066) (lf 137453853434066)) (lf 3293467) (lf 8855491092258906521644))) (node (node (node (lf 5436219409) (lf 9150503904843137646664) (lf 5436219409) (lf 5436219409)) (node (lf 116561924391109) (lf 747672307753074696) (lf 116561924391109) (lf 116561924391109)) (node (lf 9076870067985174806694) (lf 792723697592254500) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 136349911810076)) (node (node (lf 4228128799) (lf 9150666050922397696102) (lf 4228128799) (lf 4228128799)) (node (lf 1062970472298815684) (lf 91262015455244) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1153054011731837136) (lf 101166881521712) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 125358553464916)) (node (node (lf 10994736881380318601250) (lf 16845176858) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14967054487) (lf 747678904554307604) (lf 14967054487) (lf 14967054487)) (lf 1153058959936815324) (lf 9150404801462079504412)) (node (node (lf 105015642841239) (lf 1130522266477199422) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087631) (lf 855766397539041302) (lf 6376087631) (lf 6376087631)) (lf 3260715) (lf 8633977045384704884788)))) (node (node (node (node (lf 2483101701) (lf 9150639001836842729524) (lf 2483101701) (lf 2483101701)) (node (lf 34088820293674) (lf 1130534362850115672) (lf 34088820293674) (lf 34088820293674)) (node (lf 9445746397716005191840) (lf 90164919828506) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211601)) (node (node (lf 116560313417877) (lf 9150666034429723279432) (lf 116560313417877) (lf 116560313417877)) (node (lf 44535120453641) (lf 972878683709308936) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407546245347) (lf 891802891139465252) (lf 131407546245347) (lf 131407546245347)) (lf 125356405981236)) (node (node (lf 2886000675) (lf 16844537868) (lf 2886000675) (lf 2886000675)) (node (lf 62127843418185) (lf 101166075904012) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056419) (lf 130854232637514) (lf 2056419) (lf 2056419)) (lf 128658162139236)) (node (node (lf 4228243499) (lf 1130500274633703462) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769417) (lf 8781370836397368541204) (lf 66526963769417) (lf 66526963769417)) (lf 3260675) (lf 8043600165833586163756))) (node (node (node (lf 1638537) (lf 8486511180285328752694) (lf 1638537) (lf 1638537)) (node (lf 12819308705) (lf 675614713715015688) (lf 12819308705) (lf 12819308705)) (node (lf 57181383442500) (lf 130854232637466) (lf 57181383442500) (lf 57181383442500)) (lf 10469212184)) (node (node (lf 48929945329673) (lf 8855446078252865290324) (lf 48929945329673) (lf 48929945329673)) (node (lf 110514274869385) (lf 8781541966586139164680) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 1071947978161864742) (lf 1957999) (lf 1957999)) (lf 112162668904506)) (node (node (lf 10846928735012479320070) (lf 134700107366420) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131956429430984) (lf 101166881308684) (lf 131956429430984) (lf 131956429430984)) (node (lf 7986798647) (lf 891820485338775620) (lf 7986798647) (lf 7986798647)) (lf 1080962874132037656)) (node (node (lf 3691421747) (lf 138002668585002) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454554312) (lf 936849887495585812) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3260687) (lf 9150539918246993887276))) (node (node (node (lf 647199) (lf 8855419042361449857082) (lf 647199) (lf 647199)) (node (lf 5570617411) (lf 936823494652674056) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780391) (lf 101165808025632) (lf 65428391780391) (lf 65428391780391)) (lf 98966515908636)) (node (node (lf 17594132414484) (lf 9150639022727563657306) (lf 17594132414484) (lf 17594132414484)) (node (lf 12175328513094859710530) (lf 891794094777597964) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 16108085478) (lf 104458571202602) (lf 16108085478) (lf 16108085478)) (lf 131954818023496)) (node (node (lf 101166882275492) (lf 137999446966298) (lf 101166882275492) (lf 101166882275492)) (node (lf 121510599237829) (lf 114354578604044) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056427) (lf 972891875701358672) (lf 2056427) (lf 2056427)) (lf 1080987063388209176)) (node (node (lf 1098979476296319124) (lf 138001998348358) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853149) (lf 738672807227195414) (lf 14832853149) (lf 14832853149)) (lf 3277089) (lf 7527091336166825705524))) (node (node (node (lf 3422773267) (lf 9150539933640156676168) (lf 3422773267) (lf 3422773267)) (node (lf 1630279) (lf 7969741112153366380552) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 90164919877668) (lf 66528037642343) (lf 66528037642343)) (lf 102266124582956)) (node (node (lf 6375596059) (lf 137997836304392) (lf 6375596059) (lf 6375596059)) (node (lf 129757137707204) (lf 104457765601292) (lf 129757137707204) (lf 129757137707204)) (node (lf 1153054011731607728) (lf 104465953275966) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 136353669906516)) (node (node (lf 24741897609229) (lf 1130500274231050272) (lf 24741897609229) (lf 24741897609229)) (node (lf 14161600663) (lf 891794094777647124) (lf 14161600663) (lf 14161600663)) (lf 7449862207) (lf 9150503880653881835548)) (node (node (lf 9076653869361651925142) (lf 138001863229508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 972859988790296598) (lf 1843297) (lf 1843297)) (lf 3244337) (lf 9150503893848021368884)))) (node (node (node (node (lf 4630618117) (lf 9150422830154240180278) (lf 4630618117) (lf 4630618117)) (node (lf 16778772667) (lf 747672307484426248) (lf 16778772667) (lf 16778772667)) (node (lf 6913040483) (lf 96760244813850) (lf 6913040483) (lf 6913040483)) (lf 3227993)) (node (node (lf 10256524826167014998022) (lf 8486511192379956658252) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 48933703852101) (lf 7969849198544423469064) (lf 48933703852101) (lf 48933703852101)) (node (lf 137454927306978) (lf 91264431505446) (lf 137454927306978) (lf 137454927306978)) (lf 136351522422836)) (node (node (lf 6644129827) (lf 16844668940) (lf 6644129827) (lf 6644129827)) (node (lf 101553901350691461298487368) (lf 999889283538255884) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1859763) (lf 118759604682840) (lf 1859763) (lf 1859763)) (lf 131956831289446)) (node (node (lf 7449600047) (lf 137999849963558) (lf 7449600047) (lf 7449600047)) (node (lf 12691900407449987481672) (lf 7010501419716539875348) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3227913) (lf 7379535393577343860780))) (node (node (node (lf 24740957888517) (lf 8634103147273783115830) (lf 24740957888517) (lf 24740957888517)) (node (lf 17248542881) (lf 675614715862499336) (lf 17248542881) (lf 17248542881)) (node (lf 125909316706469) (lf 936857579513495578) (lf 125909316706469) (lf 125909316706469)) (lf 12482723864)) (node (node (lf 50031738724379) (lf 9150611997831264501844) (lf 50031738724379) (lf 50031738724379)) (node (lf 119310502109321) (lf 8191291192222633558024) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929839) (lf 96761989693482) (lf 62129856929839) (lf 62129856929839)) (lf 125356808634426)) (node (node (lf 15503646887) (lf 1130494776001740822) (lf 15503646887) (lf 15503646887)) (node (lf 5704933395) (lf 96764002959372) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 936857579513528390) (lf 2023655) (lf 2023655)) (lf 954873077803057176)) (node (node (lf 3959840787) (lf 138004682096682) (lf 3959840787) (lf 3959840787)) (node (lf 50033349713947) (lf 7969930269934786052116) (lf 50033349713947) (lf 50033349713947)) (lf 3227927) (lf 9150566939844758159404))) (node (node (node (lf 2214731789) (lf 8855491099955487916090) (lf 2214731789) (lf 2214731789)) (node (lf 42336097181763) (lf 720650712136286216) (lf 42336097181763) (lf 42336097181763)) (node (lf 127008828350631) (lf 972865486348435488) (lf 127008828350631) (lf 127008828350631)) (lf 112160655638556)) (node (node (lf 121506840682645) (lf 9150639026026098540640) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535388921869) (lf 81370839941132) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 1071965570347876394) (lf 62129856716849) (lf 62129856716849)) (lf 123158993305676)) (node (node (lf 101166882259080) (lf 138000520839194) (lf 101166882259080) (lf 101166882259080)) (node (lf 9003002018649834406084) (lf 675621309711040532) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056429) (lf 1071978764487688286) (lf 2056429) (lf 2056429)) (lf 1117018059967332376)) (node (node (lf 34638307680279) (lf 138003608961118) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832804045) (lf 972859988790034454) (lf 14832804045) (lf 14832804045)) (lf 3211559) (lf 8633895980591412068404))) (node (node (node (lf 46732801122323) (lf 9150566955237920948296) (lf 46732801122323) (lf 46732801122323)) (node (lf 98531217785703672605851654) (lf 855758700152176648) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 1071946878649974820) (lf 62129454227529) (lf 62129454227529)) (lf 119858310889516)) (node (node (lf 1318945) (lf 137997836435464) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 114354578210828) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 936856486981271620) (lf 974899) (lf 974899)) (lf 1053962166686400519)) (node (node (lf 26391299260428) (lf 137999447310368) (lf 26391299260428) (lf 26391299260428)) (node (lf 999917878626533526) (lf 1071938082556821524) (lf 999917878626533526) (lf 999917878626533526)) (lf 7382745150) (lf 9150593952646429409308)) (node (node (lf 12416639157) (lf 1130522267014070342) (lf 12416639157) (lf 12416639157)) (node (lf 53332287299617) (lf 738678302235164698) (lf 53332287299617) (lf 53332287299617)) (lf 3277119) (lf 8265123228703135580212))))) (node (node (node (node (node (lf 548869) (lf 9150593965840568942644) (lf 548869) (lf 548869)) (node (lf 1515701) (lf 138003205521482) (lf 1515701) (lf 1515701)) (node (lf 123710025212065) (lf 87965896540186) (lf 123710025212065) (lf 123710025212065)) (lf 3227975)) (node (node (lf 46731190509573) (lf 8486529204579442917448) (lf 46731190509573) (lf 46731190509573)) (node (lf 1646665) (lf 999873890375516168) (lf 1646665) (lf 1646665)) (node (lf 61030076801099) (lf 8191147092427720228900) (lf 61030076801099) (lf 61030076801099)) (lf 100067638165556)) (node (node (lf 10625756950164884652048) (lf 137997836697608) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7449731143) (lf 855771894291628044) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 972886383511928902) (lf 2056437) (lf 2056437)) (lf 125359358771296)) (node (node (lf 15839109284) (lf 1130494776941264932) (lf 15839109284) (lf 15839109284)) (node (lf 1777753) (lf 7010483405318030360596) (lf 1777753) (lf 1777753)) (lf 2105585) (lf 8855473069064303984668))) (node (node (node (lf 319495) (lf 9150503894947532996662) (lf 319495) (lf 319495)) (node (lf 4228341815) (lf 828743704423596040) (lf 4228341815) (lf 4228341815)) (node (lf 7181459491) (lf 101166881308698) (lf 7181459491) (lf 7181459491)) (lf 3244399)) (node (node (lf 13745439023113) (lf 9150639015030982262860) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259970569) (lf 7969876220142187741192) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177957) (lf 101166210678822) (lf 16175177957) (lf 16175177957)) (lf 119858981978166)) (node (node (lf 10773348923200854310916) (lf 16844931084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 132505178579145) (lf 104457765732364) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007253) (lf 936853181467017278) (lf 2007253) (lf 2007253)) (lf 136355548954736)) (node (node (lf 11216124826914795126800) (lf 1130534359494672422) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711885013) (lf 81368826855444) (lf 16711885013) (lf 16711885013)) (lf 3195149) (lf 9150422824656682041388))) (node (node (node (lf 9887797121270329483268) (lf 8043699252721969889338) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 140750240546992) (lf 8781325793804024987656) (lf 140750240546992) (lf 140750240546992)) (node (lf 9003074083391570215076) (lf 114356189265946) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 15033171992)) (node (node (lf 10404369013426501156891) (lf 8486511200076538052698) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 50033081294923) (lf 81365605449740) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960495) (lf 108863999754282) (lf 7449960495) (lf 7449960495)) (lf 112163608428616)) (node (node (lf 12416589991) (lf 1130512368188047382) (lf 12416589991) (lf 12416589991)) (node (lf 1744981) (lf 114361557975052) (lf 1744981) (lf 1744981)) (node (lf 8121139304) (lf 936857581124190278) (lf 8121139304) (lf 8121139304)) (lf 1053958868151468056)) (node (node (lf 3557179428) (lf 138000521052208) (lf 3557179428) (lf 3557179428)) (node (lf 1126021967399051474) (lf 972859988789903382) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3195163) (lf 8634112148975479734316))) (node (node (node (lf 5435957257) (lf 8412634141893413404744) (lf 5435957257) (lf 5435957257)) (node (lf 125907840344261) (lf 7305649318299359805448) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071983720075411622) (lf 999887085186564128) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 126454307012636)) (node (node (lf 120957017759892) (lf 9150666049822886068324) (lf 120957017759892) (lf 120957017759892)) (node (lf 43985633050636) (lf 82468338319372) (lf 43985633050636) (lf 43985633050636)) (node (lf 132507191877809) (lf 130849266286634) (lf 132507191877809) (lf 132507191877809)) (lf 136353133035596)) (node (node (lf 10994520702001000833058) (lf 138002668584986) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14564352199) (lf 675621314945531924) (lf 14564352199) (lf 14564352199)) (lf 2007277) (lf 9150359765465805717532)) (node (node (lf 105015777091751) (lf 134702925692990) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338139) (lf 936849887629803542) (lf 6510338139) (lf 6510338139)) (lf 3162411) (lf 7822320306140008218676)))) (node (node (node (node (lf 9518817198302440767492) (lf 8855473082258443518004) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1531963) (lf 1130525566220091472) (lf 1531963) (lf 1531963)) (node (lf 123709622460577) (lf 90162772344858) (lf 123709622460577) (lf 123709622460577)) (lf 3195211)) (node (node (lf 12080873621) (lf 9150620998433449492552) (lf 12080873621) (lf 12080873621)) (node (lf 40136939708425) (lf 891813890416492552) (lf 40136939708425) (lf 40136939708425)) (node (lf 60480320978986) (lf 855774094120435748) (lf 60480320978986) (lf 60480320978986)) (lf 116560312827956)) (node (node (lf 15033704604) (lf 137997836943368) (lf 15033704604) (lf 15033704604)) (node (lf 62127843434573) (lf 972865486348091404) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023651) (lf 118759604551754) (lf 2023651) (lf 2023651)) (lf 1117015860944044039)) (node (node (lf 4228259887) (lf 1130517866685792292) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 7969714097152671875092) (lf 66526426865737) (lf 66526426865737)) (lf 3195139) (lf 9150666010240467468316))) (node (node (node (lf 79791760533807327459983364) (lf 8265123229802647207990) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819325111) (lf 675614712641273864) (lf 12819325111) (lf 12819325111)) (node (lf 128658297356515) (lf 118759604551706) (lf 128658297356515) (lf 128658297356515)) (lf 3219847)) (node (node (lf 48929945346057) (lf 8412724220483030745172) (lf 48929945346057) (lf 48929945346057)) (node (lf 57730333745161) (lf 7969885227341442498568) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 936839987327483942) (lf 15906676909) (lf 15906676909)) (lf 128655075131446)) (node (node (lf 125906229502117) (lf 16845176844) (lf 125906229502117) (lf 125906229502117)) (node (lf 123159329734856) (lf 122052099260428) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147447) (lf 972881980096708670) (lf 8121147447) (lf 8121147447)) (lf 1116987273641295896)) (node (node (lf 16174686381) (lf 138001997414442) (lf 16174686381) (lf 16174686381)) (node (lf 123709622493385) (lf 855785094202769428) (lf 123709622493385) (lf 123709622493385)) (lf 3162383) (lf 9150503889449974857772))) (node (node (node (lf 385041) (lf 8265123232001670463546) (lf 385041) (lf 385041)) (node (lf 4765294659) (lf 101164196773896) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 972865486348173344) (lf 61029942616103) (lf 61029942616103)) (lf 16107044888)) (node (node (lf 18143888236557) (lf 8634112174264247173210) (lf 18143888236557) (lf 18143888236557)) (node (lf 58829979639883) (lf 81366679191564) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436268774) (lf 12348882986) (lf 131957436268774) (lf 131957436268774)) (lf 125357748158536)) (node (node (lf 11879620745) (lf 1130525562327777302) (lf 11879620745) (lf 11879620745)) (node (lf 46734747664404) (lf 104458571202572) (lf 46734747664404) (lf 46734747664404)) (node (lf 9445854497302812229816) (lf 118754235842634) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1026943867054456856)) (node (node (lf 99517816152213) (lf 138000521297968) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305051) (lf 7674566193072293806102) (lf 15101305051) (lf 15101305051)) (lf 3178785) (lf 9150638997438796218412))) (node (node (node (lf 1543675923) (lf 8043735289215570313288) (lf 1543675923) (lf 1543675923)) (node (lf 125358017413317) (lf 7010510420318724866056) (lf 125358017413317) (lf 125358017413317)) (node (lf 62129454243941) (lf 101166075953188) (lf 62129454243941) (lf 62129454243941)) (lf 98967589650476)) (node (node (lf 6375612447) (lf 9150666053121420951658) (lf 6375612447) (lf 6375612447)) (node (lf 120960239378628) (lf 2818785292) (lf 120960239378628) (lf 120960239378628)) (node (lf 1153054011731837104) (lf 999900284157935664) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 126458065109076)) (node (node (lf 1417261) (lf 138004682096666) (lf 1417261) (lf 1417261)) (node (lf 14564253847) (lf 81366679240724) (lf 14564253847) (lf 14564253847)) (lf 7986864223) (lf 7527109337371195686940)) (node (node (lf 105015642742935) (lf 1130525565012131902) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913153249393756454942) (lf 7969849206241004863510) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309867) (lf 9150485879449511854132)))) (node (node (node (node (lf 4630585349) (lf 9150666023434607001652) (lf 4630585349) (lf 4630585349)) (node (lf 34088820293658) (lf 138003608305758) (lf 34088820293658) (lf 34088820293658)) (node (lf 9445746397716005126304) (lf 91262283989018) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244369)) (node (node (lf 116560313417877) (lf 8265096220299510841420) (lf 116560313417877) (lf 116560313417877)) (node (lf 57730333745223) (lf 101164197412872) (lf 57730333745223) (lf 57730333745223)) (node (lf 1126030764565946594) (lf 936838887815856164) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 126455917625396)) (node (node (lf 3422871587) (lf 137999446966284) (lf 3422871587) (lf 3422871587)) (node (lf 62128917192781) (lf 855774093314916364) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 972891881070067792) (lf 2056403) (lf 2056403)) (lf 131956697071716)) (node (node (lf 7449468971) (lf 138001058676774) (lf 7449468971) (lf 7449468971)) (node (lf 53332287234073) (lf 738671705568083988) (lf 53332287234073) (lf 53332287234073)) (lf 3318163) (lf 8264961094718503436332))) (node (node (node (lf 24740957921293) (lf 8634085132875273601078) (lf 24740957921293) (lf 24740957921293)) (node (lf 17248542905) (lf 6493929528659879837704) (lf 17248542905) (lf 17248542905)) (node (lf 57181383442468) (lf 104458571202586) (lf 57181383442468) (lf 57181383442468)) (lf 11543085080)) (node (node (lf 48930482233353) (lf 9150593983432754987092) (lf 48930482233353) (lf 48930482233353)) (node (lf 119311039013063) (lf 936823494653067272) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856929895) (lf 101166881308714) (lf 62129856929895) (lf 62129856929895)) (lf 116560715481146)) (node (node (lf 10847144907794593103878) (lf 137998642249748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 855780690384781324) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7969930296323065118788) (lf 16712130791) (lf 16712130791)) (lf 1116991671687872536)) (node (node (lf 3959857203) (lf 138003205521450) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 999900282278887444) (lf 1794139) (lf 1794139)) (lf 3293455) (lf 8265123224305089069100))) (node (node (node (lf 647215) (lf 9150611983537613340730) (lf 647215) (lf 647215)) (node (lf 5570650179) (lf 972852292208508936) (lf 5570650179) (lf 5570650179)) (node (lf 61029808136231) (lf 855771895097180192) (lf 61029808136231) (lf 61029808136231)) (lf 100066027552796)) (node (node (lf 17594132414476) (lf 9150612004428334268512) (lf 17594132414476) (lf 17594132414476)) (node (lf 12175328519692063694914) (lf 81368826675212) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040935654) (lf 1071961172301299754) (lf 16040935654) (lf 16040935654)) (lf 136352864600136)) (node (node (lf 96768164659336) (lf 137999715434522) (lf 96768164659336) (lf 96768164659336)) (node (lf 121510599237781) (lf 118753161986060) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056411) (lf 999913473465630800) (lf 2056411) (lf 2056411)) (lf 1117015860944044056)) (node (node (lf 1098977826827436180) (lf 16443179082) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305045) (lf 7969732112650693017622) (lf 15101305045) (lf 15101305045)) (lf 3293473) (lf 7822239241346715402292))) (node (node (node (lf 5570256915) (lf 8265123239698251857992) (lf 5570256915) (lf 5570256915)) (node (lf 43435608825923) (lf 8191102041038283653128) (lf 43435608825923) (lf 43435608825923)) (node (lf 62129454243913) (lf 972867685371428900) (lf 62129454243913) (lf 62129454243913)) (lf 109962706092076)) (node (node (lf 4228112407) (lf 1130491476527284232) (lf 4228112407) (lf 4228112407)) (node (lf 5436465227) (lf 107756703137804) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011597390000) (lf 972881985465417790) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 123159932829786)) (node (node (lf 26941055082509) (lf 138001058627616) (lf 26941055082509) (lf 26941055082509)) (node (lf 16577716423) (lf 81368826724372) (lf 16577716423) (lf 16577716423)) (lf 7919747166) (lf 9150539909450900865052)) (node (node (lf 9076626847213796245654) (lf 138001863475268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018385) (lf 999881586957172758) (lf 53332690018385) (lf 53332690018385)) (lf 3309873) (lf 8265096207105371308084)))) (node (node (node (node (lf 2483200005) (lf 8265042165009354391606) (lf 2483200005) (lf 2483200005)) (node (lf 16778748082) (lf 74771756843016) (lf 16778748082) (lf 16778748082)) (node (lf 7181475939) (lf 12348375066) (lf 7181475939) (lf 7181475939)) (lf 3342681)) (node (node (lf 10256632915856673923078) (lf 8855446073854818779212) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 57729796874309) (lf 8781505937789120135176) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177963) (lf 1071947978161602598) (lf 16175177963) (lf 16175177963)) (lf 102266795671606)) (node (node (lf 1351717) (lf 138000520839180) (lf 1351717) (lf 1351717)) (node (lf 101553310987325458780586000) (lf 90166933094412) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 1071978769453793374) (lf 1728691) (lf 1728691)) (lf 136354877866086)) (node (node (lf 1450033) (lf 1130517866820010022) (lf 1450033) (lf 1450033)) (node (lf 12691792317210304249880) (lf 747678904822841364) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3260681) (lf 7527109346167288709164))) (node (node (node (lf 42334217674757) (lf 9150611981338590085174) (lf 42334217674757) (lf 42334217674757)) (node (lf 12416589985) (lf 7674521149379438624776) (lf 12416589985) (lf 12416589985)) (node (lf 130307497435301) (lf 114354578604058) (lf 130307497435301) (lf 130307497435301)) (lf 13422362648)) (node (node (lf 50031738740763) (lf 8855473099850629562452) (lf 50031738740763) (lf 50031738740763)) (node (lf 119311039013001) (lf 936823496263729160) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584211047) (lf 972874282441244714) (lf 7584211047) (lf 7584211047)) (lf 126456320278586)) (node (node (lf 15436529831) (lf 137998775959574) (lf 15436529831) (lf 15436529831)) (node (lf 6107586627) (lf 104465953177612) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 972886377069363270) (lf 16577781943) (lf 16577781943)) (lf 1008916274136809496)) (node (node (lf 12282405043) (lf 138001058758704) (lf 12282405043) (lf 12282405043)) (node (lf 51683154083914) (lf 936830093333495828) (lf 51683154083914) (lf 51683154083914)) (lf 3277079) (lf 8634085127377715462188))) (node (node (node (lf 3288473613) (lf 9150639005135377612858) (lf 3288473613) (lf 3288473613)) (node (lf 46734412161093) (lf 7674566185375712411656) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 999887084515311648) (lf 131407143297191) (lf 131407143297191)) (lf 116558702215196)) (node (node (lf 10738704532) (lf 9150666047623862812768) (lf 10738704532) (lf 10738704532)) (node (lf 42336231399437) (lf 1071938082556772364) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 114354578604074) (lf 62129454063665) (lf 62129454063665)) (lf 125358016593996)) (node (node (lf 32438747504683) (lf 16845832218) (lf 32438747504683) (lf 32438747504683)) (node (lf 9003002018649834406036) (lf 5903633724897170210836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056413) (lf 1080990361923141656)) (node (node (lf 34638307581975) (lf 16845832296) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 7305703369191469744150) (lf 14832803997) (lf 14832803997)) (lf 3227943) (lf 8855256909476329340980))) (node (node (node (lf 29139004497941) (lf 8486511190180933402696) (lf 29139004497941) (lf 29139004497941)) (node (lf 12027736546106405347334) (lf 882780298319052808) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738633) (lf 828759099465662500) (lf 66527500738633) (lf 66527500738633)) (lf 123156845821996)) (node (node (lf 53328528777241) (lf 1130500272620437512) (lf 53328528777241) (lf 53328528777241)) (node (lf 5302214727) (lf 118753161592844) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 999906881764573252) (lf 811091) (lf 811091)) (lf 128657491050586)) (node (node (lf 130304007577765) (lf 1130522264463933472) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568621060246) (lf 6051252713483388846100) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 17249018097) (lf 8486529180390187106332)) (node (node (lf 136901614297269) (lf 1130525565549002822) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332622901328) (lf 87963749056538) (lf 53332622901328) (lf 53332622901328)) (lf 3309887) (lf 8855419039062914973748))))))
set_option maxRecDepth 524288 in
private def p24690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93c24487a312b2189c4d147a3804e0454703877982d217762ee86fd8c5e17a2313cdcf124235c40258051049e12242ab85550a2a14341dd8465119d093e1bc8965133a282407a83091bca017c49341a1857200d2028c379032205cc02881a1049e25944ce8a0901ea009c70383091b91165e6fa85de849f155c2aa8489125a165c013824f0df9165e181877889930434126405186f2064402883030912132431385930bbe165c4d18721804e381a2cbc55d0ab613bc2ab85550e42234c703824f87762562028c173124d012e12789211c16143428a846d1b9e35c40c88de100963814028817300be165a028c91b122a245c703806901d23722025c04b1ae2373c2ab87a300a20bf4184830713f635cc4ff47a380ca017c4fb40519bc2093c02589210a1a14542368d711b9e15742ad87a309e601443dd8173124a24a414a89f7806a23c23ddc5550f8e12e43e447a39c1606442ab8d730ef205cc2cb4779923624544968e131c0d165e0c885590aae15543dd87a30f8e12e44fb424f9242382c286851508da373c6b881910aae165c4c9895b135e23f41838065123a00441278295136a26cc3bc8d7313720eec37d4779923a256c2af85570aaa038c4b980cf1bda1e1416687789bdb03a40678059008a16bc31685a48b2f012c01a454b8ab2155425c885880972484705850d0a2a11b46e78d71032215742ad85590aae0a1c025891d132626bc02f8307049e23f42a584f3136a137446889f710b5152e2af855d0ab6145c286850705760afc27789bb0a9626dc1ae84db117e1d7c1c988ec849f00446f68031026e166c006858d0c0609f2025c2871242143428a846d1b9e35c470a804b049e165a70ac05100da017c49445978322155c2aa8e050b2e01a403288f711ea241c6c08489119d3816181830713f1165e70585590aae15542cb899b12c627e470384890bbe21644678593017e38422cbce151c0e178c6f68597120e182c7024e158ab2155c2aa8959133a12241298859119e09f405f85998c1a01642cc85b89bdb176c2f1858d0b2e166c3058dec9c27177c07a85931c2316cc02c4e0f80b216bc2d9858d0b26166c3038ded9bda00c2706c05904fa16cc704c62b0c0d27de2ac823103b606a42f8858d0b5e176c02c81391c11093e1438e0b0a1a145423681910abe15742ad85170a0e014415d82bf09de0d742a5824f09b61d7c70688bf11da17c41c9858d1342176c703424f9c1628044fb89a5060e093c703827d0bc6188c30540519c16143428a846d0aba156c27980509c1b15642aa88e910b6058c0d24e0b804e00a44cd4051832215642ab855500a20bf426e88e911a2216c0b181a50be216342d785db00b2381c704c0bf12b101464cf89fb1c0e0c1c2f185970c1609fa025c069009606440288e0712e208d44cb4e07822a04da028c06900a2012c2f185970c16381c4bd823513a9381e143827e9c0b094c13e4deb88ae37aa701c55b049937ae12982809ae3156411889211b9e145428684651bd627244ca89a9022a066c01381db026a177c2c985b3123e3814701805900ba35c44ba4e058606271a6b8c91f0aae145c2868d73139a0c2402c805b11fe361c6b8837a9c07155c4ae80f501d227346b989749bd726544d481150336009c0ed81350bbe164c2d9891f00c20bf402c8deb12ba03d407489cd12ea178c2cb860b05fa009c2ab83f308160de44e589c50522115c13f47c98aaa1f2426087cc9243373c7028de10ab2380c11a8231027a26fc49081730aaa1a0c26086809c07156c12685591c0538162ac89ab1c07079c1184e0180e6256a6ffc02d0006026a6fec0430346169c6fdc62f0be537de6fb80589bf318ac2de4df78b7a37d631585b29be7165c2fb4df19bde25ac07c89389bdf03c407a894e9bdb001c13e4deb92ba03c44a04de98c5a16ea6f3c6290b9537960c680271b8937466e885da9bc718b42ed4de18aba06126efc62d0c053776303827a9bb7171c6ecc62f0b61375e2af85590aaa038c33481630cb1375602c85b30b2616f404e4dd3813600b42dd8dd18c5a166a6e7c559046208044f04dcd8b2e178a6e5c41f091937262f180590b2e16da6e3c115026937160d18dc380b237062f8862d0b5d36fe1808a0c9b7b0d640494dbb8a5615e26dcc5310af136de29585469b6b15742ad8555036236ce26b84ee9b63149c13283dd06b9153e29383a70a9d36be07e824c9b5b03fc20040d5817a03526d5c52b0af536a629481bf03a9369e29d8d9a9b4b148c2bf854c9b47148c2bf854a9b430ce41e04d9f8a6615ea6cec0790391366e291854a9b33043420c45098a2a14246b54d978a4a11042b5835c9b2b073c0474d939b262aec1498aae9b27363c55f8297155936462ed862d0be1087e2ac821e8bf318b42fc4d8f85520a445594d8d8a7a0a126c5c6290b7d362629c854a9b0f0afc01a4d8587b20bca000c00700020a4c13d83830641154e2c185529b070f9c2014d81876e35cc6bd4d7f8766154a6bec5230aa50e0e301862d0c250df61c1851106f935ee48383bb121935e6294812d089135de0878589080e15b26bac37f06fa14f4158c2b1050935ce20683f29ae30ae41424d6f857600d26b6c52f073215226b5c3e10ad935a616683be9acf0f642b64d65859a0f0a6b1c52f0a9135862a484fd038d357e18a831b1141) (q (ReplayFast.packedGroup 6 0x112c12c4ea9877626ca753c55509a6398c4e284e713f53a964d484e713693a8e4a989f300e63a8610880c89d3f25144a48e9d9c1e3a2a730c5751cc1046e1088489077a046c0b64e9b929e0eec4a44e9992a60c0c4a44e97935e398c74a4dff9bfe06540cb89e51cc627ca6ffc9ad135e398c6ff4e9593660c0c4de4e8f9bfe3a3a749c9ef077627a2748c9b3077626e2747c9ad032e27ca746c023015602722b8c29b028e277a08dc571023538a63dd8e2912dd3a2e24482d69bff06546ff4e8987c609d428685170709047611989dc8237047408d85049cc715547314e0f832a0844005800d01920b440b645998536008c70741e18b3209fa0eec1e103ba1412743c2130a093a160558e489d0702ac7254e059c0a280c17f8a0c9d0316bc02c4e7f9cca063c4d64dc19b82016273ec95b1cf7045412c4e79860225926e0cdc1035139de14a8322909f08444274e75860227a2739ce73033606744cc4e73934e06644f9456f88ae381a12bc2130ade095a6e4c48910a509666e4813684af095c12c85049ce312244d64e6f896a012a736c44f13e117062f186230b820282734c0231cd139ae108822c8067008c0194e69802a00b2733c0ab00c606342d04e65832a062c4e04e6388be135a730c489141137fe0ce89bc9ba7156c2ae84d909de117c4d789c513ca065403281a89b7f0fec19145a18046168431185e3026a00240028dd28b43008c2d085c11bfd165e1848dbe8273165c09c45fd8c5217f272fc301129139764e081df1281376600780591bb2163a72dc5b702ce396631185ee9caf25bc10889bc8c1b180430645ff8bfe173631185cc9cab16c402c4ddb842201646ed80c29ca726a410889c09ca326340814e4f83ce092a4a6c97f1299393628a850d0aaa38da725c07301353926011806301d6040c04d8df90ba5391e31485ec9c8b05a402185ef0c4616b2721c23912b925fe4bf893b016e23ca4bfc0af015a23da4a6c94d12fe02ac4854e4189ce134a71fc33907260d3271ecdf90bd51f362db80588f8706dc0e447bb8f761f0c3e64e3b89ba217271cc1150ef31de46e347cd8aba15540c286828f871eec3e187c78466257a3e1c1ab12c238e428385190a2a14342ae8555044e1e640d882010f9a07cc0a0813d12da110c3e3846f0f8538e62aa855903561e9271bc4d308c938d60a081f28f771eec2aa85590d8138ce086824a907b06a426c84cc8f77257c3dd883d12c138c64f4830313e520f64ad8227107a257c0a6895d02e62452717c2a7002e00c241ec95712be141c28a855d0aaa110c100883d0246080410387dc9c5b1eec1264e2b8372089c10b4e2992b612244b24e27867214126bdcd7b11e938962ab855b0aba15546b98e2389ee134a6dac0730b2506863dd8db5033e012c2ad855d0aaa3884269815b034213da710c5150a1a155423484d69c3f062c0c689929b6b067c02585550ab208c409e8db5099d380601289b91c0203e40504e1d8602267270dc55903d208c23ddc5590f7538660f480a29c2b06dc0e34e039c0624e4074893a9ae301646ec85e88bcf18b42f349199ae2246448e4de5804e371c09c8457135d378602c85971b8d370e31585de9ae305dc0b98988931b174c4c3c62b0b39260e013898692a312244ce47c9860626722c9c0251c29012e4908593009626723b1c5f10351012e02589211b86164c0258dcf1ae224842ae855b0a2a14343b1815109de11944a489071416136c227875f015608d44be47638b2635c44908dcf0aba156c28a850d09de11943b1898c8f770804118476394161d8c26d8de10f911d8e0b889b28b2735c44908dcf0ec637943dd84890b2601a44c145939b9e1eec24489511bca1d8c1818d711242164c0758983846a260a70bc1690b1b179c2c685f10345260e2ae855b0aaa145428684ef08ca23a44c14593804e064402c85af0b6616342c985f10bbe014470347bb92a237943b180271b9e0c0c6b881910f76385c4b980eb00b216cc2c985df1c3223f40a889bb1312113c08881369c33009c07580590b66164c2ef85af0b1a166c055802d000a26ec22781369c2f08d46f24e1580b216cc709c5930b7a0282701c0eb01e225524a8c7631b9e012c6b88921127e12244a84ded8bd237ec0d249518aba156c2aa85150a1a13bc232895111d3136c22788e89bcb24840258dc39b86380a48cc17112311d8e4908763132d261e009802c8ec724843b1823512e11d8e6e789211ae2012c4c98489127a009418181910aba156c2aa806901d613bc4d284db13ee05c44c3815111f602ac3b14dc38ab21464286823503ee08c2229c99d08ae27e2025c92108a6012c4ce45a78c5e169a4fbcdc30349012e6e7804b08a6113c505445583b6371a229c04b1242373c2298959089e25b2229cdcf13ee012c490822108aa12246f289a306f2266c229857a88ab373c025822108aa37b42bd4e0b93f60de45074df5924a0de44964ded8096373c4fb84891bcb15742ad85570aaa0eec25f84ef11a527de0258dcf1ae20644490899312b6009c22b89af06f21eec4d989b9060603d402c85af0b1a17c4028c4bf0351012e6e78d7103222484025837900a2264c4dc895b0612189e1bc89b901ea009c31380590f77017c48e4627804e15642d985930bbe04e4127c1db0461014602583791b9e35c40c8892100a2) (ReplayFast.packedGroup 6 0xc1c2a5838384fe0e0c1914ef3860e09d42d9862b0c0e114c13f4ef1852a281c13a8e2113e60c1c286851508da155c08d83f307ea008c129827b0c06181c316862b0c2616cc1918eef132f02fc02c819b132d3bbe26c84bf10b53bb62d9862b0c0e0a54011825304f53bae22b8def1329216e2ac854b10b53b960c8819b13293976008825305ba01142d4862b0c0e3972503c11b140e245e031805b00ce245a768c1df0912206a48bc557125235cc48b4ec384ea155c28a850d0aaa1564710846d1d8635cc4be898512e212242db4ec3940a284c2448dd29d67155c4948d7312e5374e13a85150a1a15542ac8ec3133d281e768821101e6046c01185571ba639dc75989f906f20dac4a48a0700e602bc04e85bd0c5617240618ee51cc6283417e8a051ae63ba64be80cf124d3b964a481951dae2672759ced11ba608442aa8559059e1b0273bc21104ea0bfc17c8e051d6628126e9ced1032a03cc08d802300b216cc31585bd1cee374c76e89f906f22524039836b013a02bc5034dd39cee3b440ca80f3004601642d9862b0b7a16bc31686130be2088408d89531dca28062ab83f307ea155426984d71402374a4a9c0231406254c1b58073013a02bc50a4a01833e15547538e6309a6136419182ad14013b9608d8ed1032a03cc01180590b6618ac2de8211127a04547724e0b9c16252a773c0231d55254e501837912a53b160798ec49dcb088428c850d0ab23b84501837903f2254c0ef869e9dc3008c756c5551d5939de768819501e6008c02c85b30c56181c08d83e30aae39dc76e83f31dc63b8413d4ee385320a54503840914093b8612a83be9dbf008c00380309dbb08442aa855909121b0273bced1032a03cc01180590b5e18b430982110236155c2aa8edd141a134c75983f309b228141fa8e769dbb3b440ca80f3004601642d9862b0c0e16c431785e90b8e046c7078e5d1da93b6e14c8a149dab008c2ab855507e609ec14082990896135c5098409142939760118e5c9da3046c7658e951da20674079811b004601642d9862b0c0e16f44d989a11d9326bc1bc893f00e60dac04e80af136d268612989a09cbb0a5413d49a18046155c1f9827b05320a54764493d8046266c1bc893d00e60dac04e80af134125060118e5d13962504057809e9d9b2684204899e9bd70674079802300b216cc31586071366264c6f589af06f23b326f5c0231bd53b4608d89bd1d9703cc01185570aaa0fcc1fa8ed11cc6134c4d78ed509b23b2c4dd86030c0e0a6c316862b0c2616cc1918059031e3a92768c0f31d8e3b4c7688ed506f20dac4c989b7127e3b660578ed783be168276ac9af05fe26ca769c18f03322652768c0f3004601642d9862b0c0e3b2c4d78ecf81e60de44c98ecd9d8a24fa765c0230aaa26cc12982810896135a764c9b5081226da763c0f30a2a14342aa819f09a6135c23483791366264c752893f03320bdc762c07303be164a760ca191d82065c1838023022a115c12c4def8ab615742aa85590616137427984c110b9046e6f7811b00b624b2761c46d0b6f115c42c411b9bde282408d85b713dd3b064d1811d124116de2db8def023a012a08dc5b71bde2864181802301e6067402c85b10c5e17a408d89b89d7f05b400480c29d6f27ac11989da93ab08cc4ea4997933208cc4cb47858aaa12e425f854b017a1e124f9cdcf13e5386e00880469bdf16dc1dd8a0d0b2e03d401185591366065c2ba89e90462076c75b80590b6618ac2de85df1c3637ba75bc06300ca3adc4be4e85847e276270dc92103de08e474d8e8312f937be0cb8559133a15d44f4823103b6008c6e34609930e17aa2dbc6090b6e2824742802b0aaa156426984e7139a285c4dc8ebf01e637bc4f78e1b046207bc0ad4ebf831601942aa84d70896008c73d89ff1cc6268c08a8e0704b2177c167862b0bd605b273dc06505fe1662304c5b7141e019c01185550ab2134c26c89b90c12014c0798def01d227bc4c082310472076c0f789cd134636460d48d911b8d18262aa84d7089616dc50482f700ce008c2ac8ebd13de08c43048ea913fe398c4d181931cf53aa617b802304a63aa275ec55509ae112c17b80670046065402c85b10b6618bc31585c70bd2181c2ef8e0f1d7627fc7318e0713453aee0118ea9852a09f2304c1db14120bdc03380230c0e182431586290b6616fc02c818b032627344d1823903de26047418e9a8bef019402d891e8beb184c19045b7877603d401185551d52134c26b84d909ce112c4d989c700ca062c0d485f50bee18ac31185df0b6e381c02c899d060a3ae673189f89d5315542698e851d520eec2af855b0ab227a45028eb90472105c4be83fb0d753ae62ad855d09ed3ade11c89c69d67155426984e7138e15742ac8eb29d530eec742855d0aaa156475484d309ce26cc4e38eb3924e06140b986749d533aa40ca83bb01ea008c2aa8a0500ce0bec02c85b30c56181c2ef84d708963abc4fc8e631c0e2672757c2fb00460a5413f4e91801609ea742c0bd01823abc748894f0ab23acc4f7823103b63a144c0823513b93ad626c81a89d233a441dd8eaf018202f42ac8e9b13d208c40ed8e8512fa08d44ec4eaf9d5e3acc4f78e1b13b93ace10889b89d63145428685550ab208c426b81ef08d13abe1dd8e9113d2386c4ec4e9184223a42756c4d71d57))) (q (ReplayFast.packedGroup 6 0x9d414a892f08ae11b430188cf0c5a280e25c861306452786302899b8c5e183a4a3c00d000e251c17e82f7122e28324a3c0f3001a001c01189171ce601642d885b30c5e18ac2e385e90c1e181c2de892f128e254c49e83791d8a3a7c6f549478aae001c48b80f3004601642d9862b0c0e24bc2d7862d0c260fcc1fa899b1d8a251c1b689fd05560c7c4fc82dd124924be01182950321245e2ab85591d8e213e10886b888a73a44064400d800e008c427884508a627bc4cc89e501ea27a44978e7313e601642d785b10c5a18bc2cd860f1c4a003476f8287122d24be2aa84d7089627c44d682ad032639ba422c2fb05ee2822229c84f108a39cc4978453134615d44d3445381e6008c02c85b10c5e183c00384530556280c4d289e101e6001c2d8862f0b8e3a8c1b78a1494070a1c0798023001a245e755828488a716c4317860f000e245c4d2845313c33a2c503445388a608fc4f049a593f626f2497c9ff0aea280a422c0070aae15542ac8e2109a6135c26c844b1b7e24bc4d28993055a08441418844925f03cc0038023033201642d8862f0c1e39bc1568a0b05a60b744974e6f804601642d7862d0b3600c400282589b7f03cc011800b1cde268c4d282ad132636fc0ca80589b7f001c2d785b10c5a18bc30985c7064636fc06283f512e2032c0874e6f801a03cc011819904b1389674589ac940f15d450449fb8aea26e248bc5af0c5a166c76f484f804609d417c82951c4239cc48b89ef01ea213a48bc2751c4239cc14a82f9004603cc427c0590b6618ac303819088a70c2c2ad855f082e001c2ab8559143226144de83fb109d064613a827b04fe094c2298a0c823703cc003800b04a6032410889b2800f046c48b811b0ab615647378191000e248411881e71c4a0932003c1911cde001c50389e51382398c73f8e311d8506467378191000e155c08d83f3140e00ac2af85590ee23ac411881ef13f610244a6863d01c602f431a49fb8abe156c4fd836b08313ac60cf80071cde06447538a071c623bb2737ceb11dd63bcc7374ef78b9e0422779ceeb0322001c2ab811b07e6281c2af85190a1a15643b88ee5081208c411981f706f225ec4fe892501c602dc06786349dd73ac425a8a071c623baa758c1910aae046c1f98a0713e63ac4779854b1c5b155c2ad8d731c593bce08d8a070aae0fcc0c88eb1000e0fd4015899913ca27ac4e08dd30b720de46b98e1f12fe03a44f48945135a3b0c1678073022a3a342dd85bf0c5a18a42e785ed020a02f40b64eb18abe156c2aa8e210ee20dac26984e7083106460038a071d6227544f982fd1de624844e081911d853bce503811b0aae0fcc0038eb113aa27cc17e830b0abe156c2ac8ef3046208e40ed81ef1c0636d620c836b135e251c0cb8db49de7281c0038eb113aa27cc17e8eed9bfe3b0a4eac30b0ab615742aa8e6309a627944ea84f69d630c2c08d8a071d6227cc17e8eeb1dca012a775ce731d853b962ab83f30abe1464286855b0ab208e4118841904660db40fb4ec3800e046c50380231d6f27941bc836b128a27b403980f1015e3752758c11b140e02ec711c30b0a97156c2ae85551c4502ee185855707e6157c2ad855d0aaa38841b584d708320a0c11c892305e627c44f482dd055a1b1a003c11b0aae0fcc50380230176152c75b8eb113e6248418389c11ba616e40c8829901d202dc02c85af0b6618b4315859b0c0e00bc003827a9d6309d42ab811b07e6281c286855b0aba155428b84d309ae3bc422584f71c4a102470183811d62270473289f11cf627a275bc54b0176281c08d80230c3227cc1838ecd1dca181c31585b300b203a402585b98aae16e26f7c2531409374e4f5840913d9186613a8e208b7327ac6b989788a9702ec2ab811b07e60fd4503802305f20a542a5899713e624844d689c1032e137419186170c3218ac30086070b7209fc02c80bf1bdd152e14a82f90176155c08d83f307ea281c0118dd313e63b942a580bf00b23bb4779454b8a1a09d428a846d1dd6152a6e9c2950046265a2b8c5550c06182c31686230c26178c191813709b2112c26640bb84ea155c08d83f3140e008c28685590a2e02ec6e987711d6e27cc7028ef1032e380c02c857113d23b0c5024e038ab203a470189791deb07bc118457184a6008c2d9862b0c0e15c413d4ef18aae0fcc28685590a2e26d44d68ec3881208c40f783809d6f155426984e71d6d374e05d855702360fcc1fa8a070046156417c8295132e27cc6e989e9136608e4118819712fa076c0f780e91b6a25226e9ca070046046c2ab83f307ea0a544cb89f305f215542ac825304f6180c303862d0c56184c2d9831f05ba0b346e98059017e1b026e9c1971239265e17c855509a6135c26c838388960e0a05dc275140e046c0118e2113e60c1c4cb8ef11d9a181c31585b300b203a405d897d0ee3155c6b9823913d502ee50382751c4227cc18389971de2008c08d8ecd0c0e18ac2d98059017602fc07486030c5a16942af85570aaa15647618eb3002201141668dd30ee235cc0714ecd860e09d42ab83f300463b3412984531dc609fa778c1970336264a766c3070aae0fcc011827b05020a6422b8ecc932f281c13a8e2113e63bc477a80230236155c1f983f5140e09d471089f3052a3bc477983070a1a145423689970a953bd613a84528a97) (q (ReplayFast.packedGroup 6 0xbf44e289c7119226a4729807513990bf600589c101e6001c4d48e5308a603240638299051e01c406589cb138624cc12bc3590121046e005855b0aba0c2c08d84f705fa0bdc1c18a0c8237002c3e4804b0616002c2ad855d0f9213cc08d80070046155c2ac82571d1e170c07980590b6618ac2de831509ba15d442a89850422265a18ac7c91d1e008c003830b0016156c2ae84f304ae170c07980590b6218bc30785e90b8e16bc316859b0aae156418a45c38aae15544f989ad09ba183218aca0d137a395c70785c310aa0c5416942578616002c2ad855d0f9213cc003825691930de41b5894090f3002c2a543838aaa134a08dc30b0016001c2ab85150a1a156c2ae855504ea1f24279811b1242373c2368845001a265422b84b9119d046e185800b0ab615743e484f3052a001c011855704ae046c079819113e60fcc26e884507ea0e0a422c4dd00191f260058e2288a7008c0058e6500b216cc31586070b6218bc2e380071ca6114a306c9e90912234a2e1c0070046245a12bc5570aaa156472989d110a612e442a411d936624fc1298e010b86183413d400d8aae155446984c111a1002e00385570aaa067c006800b023a095c74b8ea70ee227cc26286fe8ee3001c28b4257823a09d417f8a050ae6381208ec2f905fa0bdc75c8a0c8017003408e800b01e6380c11c87710321002e08e800d033e001c2af85570aaa15640058257047208c40ed81ef1d4e373c3e486ff01c6122477486608f9325cc49f80ab00e63924067891c84af002c08e800d033e001c0118ea71bfe01642d9862b0b7a180c4d082570a2f155c2ac884e84af26f42ba89ac80170474006855904ea002c11082310466076c0f788c91b9e095c0398e89124a3bc40cb859284af002c0068559046207bc0038023127e065c4a480591276266c2d8400b823a001c011855704ae3a3c02c85b10b6618bc315860f0c0e25c428b800b13020fcc4228ee304a624ec76a4517823a254c12bc19f0046155426984d70ae63a9422589eb1bde28440ca829b1c19047600680070aae156408e80f301e2380c11c8191128a0de435c89e5124627a405c8e5c823b0c2c006855f0aae156c2ac8257044208e411881db03de145c3e489d51b9e04746da83f2823b008c4dc811d032e37da3e4c51704ae00342ac823103de076c119823904420c2c003855f0aae156c1f1893d082e27cc73187c912f5145e12b800d0ab208c40f780070046155c28685550a2e09d414a892f12ee27646e78ec1032e0fcc02c838107ea16bc1d4862d140621e24ecc23312fe27724bbc25704ea00342ac823103de143428b83e30709095e00680070046046c6ff80590b5e16cc316862b0be2184c2de825712ee180c4d0c0070aae15644c2884f132f008c76449858aae15542ac89b9143208446e48a0892ef398c50089fe84af008c006811b1bfe01642d8862f0c1e001c2ab85550ab225dc4a989ad13e6095c4f44977801a001c2ab85591cc6279442789ae8237001c0118295023625dc74780590b6218bc3078971001716cc31586070b6218bc30785c7000e008c4c0827b108a002c7504981800e28644dc893b141125de4bf897713dd25fe14a80230aae0fcc1fa899692ef26e475e8a088237001c011811b1d1e01642d8862f0c1e254c4b8c9ad13e624ec4f44953800e155c2ac86b90aea395a08dc30b000e157c2ab855d0236248c17989e9128f0b7436d411b8aaa135c22580070046155c2ac86b9023608a402c411d804604744c0493d804626ac0cb80590b6618ac2de89431c9602ac4bb493b84a63a2a497c2331355249676089b884af1224712825710a5245e0648003006121162d9862b0c0e26844d9419181e603d44f7411d9d06253a08dc5b30c56181c2d8862f0b8e3aa475d811b13d1003628c850d0ab20034118823303ee047442289171c420de40c849179b9e165c1818e0506f22822422c30b1dca211208ec00d000e047448b8dcf0466155c2aa89d90dfe12244d54917846623262b989da823b003411c80070abe155c2ad830b1dca105c08e897113461f261fd86f6823b08e43e482210aaa04744f9819b8362134a08ec8310616156411881db0472157c2ad841703360472418c233047225da0cdc0230336001c2ab855507f623242608139827201623e4c0f501d2260205dc1931b8d003600680bb13d6001c2b9860393e627a42ab85551ce21bfa2b9c5551c8102ee00680070aae1464286855501e602ec2b983f3122e0fd43018e0506f20dac0fc8e99124a1f240ef84c51061249601585571426254c50a8d730b7625fc4c2862d1ded180e13a8e048ae706442cb8a19060628220c8c55509a6139c5078301140902ee079800d000e008c05d89171ce601642d9862b0c0e16f40c88ecd127a02ec00680f30046001c48b8e7300b216cc31586070b7a064476685af0c5a173c2ab83f307ea0f8c0158ec51c1635cc204857306f224ec4a681088ae725ec4fe80b7020a033c49241918aae0fcc0118a1312a6102476d8190817703cc00680bb000e155c2aa85590ae627ec1088e6110a515ce00385570ab2213c4de40bb8aaa134c273899f136a066408a8ee080eb214c064848b0ae601dc03a8504801b00344a3860305fa0bdc05d8a0c8c07251c4cc800d000e008c2ab83f301760fd473989f31d6e155c28a850d0aaa) (ReplayFast.packedGroup 6 0x15742b981a90f7625844b289591272259c0ef819d023506a62b980570abe155c2ad855d0aaa06a471084d708aa0fcc1b5828305e6106407e84c513d216e44f8892313da0b7415486c6898b155c2aa855904221ae436086b5059a3a1222ac5730a3214340fc855f0aae1574179845513d23a4c4f58947124511562ab85550ab2084434f86b90d821ad474d82cd03be26721c1c15313a506a62b985190a1a07e42af85570aba15544d689b3132624fc0ef86af0d4e067617982cd0d45015e02b819d1c5206a428c850d02a607cc05143159dde21720d4c0070aae145428685550ab223ec48189071222084424488531af60de423685b71209067602b80070aaa388426b83790352067447a41a9850600d20cec0070aae15646bd884f12050476502806b12f901d600388f700d6242202bc00711fa054c4d5405180a206540c9899880a301d44d6404d9c9a133a003c0510706015c003895912ba001c18a804d00a601442aa8559023a256c11881db033a06a218ac051062a0e0e2ac823103ce001c4af4315862a01940318051000e390c4aa4315862a01440038959031a1f1c4ae431580ae0144003896512b20c5418082f712d638b44b34315800e0144011855900b216cc4ad862b0bbe1154118405780a2001c3e34051800e258408e80070706015c1c180510629114e19584f6862b3b4c003895d12c62564032831506f20dac49c896901ee3b6218ac00712b604544ae8065001625ac73c83148707014400385570aaa25744b2818f0a96135c225896d1cf603b40058d7312a90146028811d800e38a2028c573000e259c0288573000e046e2af85570aba2454179894712c901d60cc899280a3001c4b08573000e259c003807500a2015e731896280a315542b9805109ae112c02b8195000e1eec011855f0aba15644ac896505e60bdc16686b5045639f203ac5550ae6014426b844b00ae0654003802305f225fc00580590b6618ac3038eaf12d5019e6ef859a80af001c4ad400b81f625aa003c00b0bee001c00580631061001e005805b000e248a02ac99913e6155c28a850d0aaa11b44f28457119d001e2ab8559000e213c005805b1246002c02d806300ce3acc4d2800b00aa15cc2fb405580160146033805b1251002e005805500960154028811b001615542ac823109ae134c0ed84d900ea21e409e80571c5a04740d48e1d134506a60118d90823b271c18089cc80eb26d44d983011c5a26e202ac0510016001c2ab855b0aaa156403a80550b2e04741c1821110a613140d48a1887070144718805580ea014402a8e630ee2279417f89e880ab21e403a805100aa015c08d80230056155c1c184531cea26644f789e50b7235cc1bc836b128a25340398e8d0b7616fc31686290b3617840168e07002e112c2e1445390f2002c2ab855b0352145c2ac8557000e01d410889a308a620640ef80a3129d145e03a82110ab2001c2ab80511c3a114c40c81df0146397a229c5190a1a08040f9438380ea014417f89e91cee014217ec1730f4106a66b9824a80eb014403a8e94823b014408d8a130606281203ac051135a26cc1808ecb137101460058051009601442aa85590462135c09e855500a2002c08d8559046201d408e818b03520bf426984d9004638b44d180f51b810bf60ed899f03de252c03980f10b2506a603a811d031601442ac823103b6008c2aa8dc70bb618b42f881a9033b1364269411d80a2156411881db0442046c01189bb033a398c0f78ef1135e0a6c08e419d80ea002c08d8051136a155426b844b0ab208c40ed80230a2a14344c98e2d08d2387c09c86271be101460038051033a145c301419d80a2046c0ce802300ea002c73f80590b6618ac2de89ad05fa26f4003899708a50bf608d89b5135a01444de819d004601d40058e7f00b216c4317860f0aae156c1258d730aea2602028c11b033a01d400580511cfe155417e877109ae398c22589e50b3227c217ec55509ae398c22589af0b3226ea028c11b033a01d4003802305fa39cc02c85af0b6216cc316862f0c5617c42e3860f0bbe0e0c2b7805113d627944cc89f313d2381c745844b04a2170e15889e280a3001c73985570aaa1564108885300a225444d340518236067400380231b8e381c0ed805101463a8a2b7c9ad05fa001c4de8deb08a715d44c243838236067401182fd1ce601642d9862b0bbe0e0c2298211133215bc4f94453800e155c2ac86b8870726b44c9800702360bf4286851504ea11b40ce80231ce601642d9862b0bbe09d42ab8559137a379422b822710a10bf608d819d0016008c30c82fd1cca01642d7862d0b360e0c3b889e51332045477382b113c638bc4f84315804601642d7862d0be2155418a438382360674011800b05fa399402c85af0c5a17c403a8555133e045418acee710790bf64d6811b033a01d4011818f00b216bc31685f11d6a0e0a0cec0f301d216e40c84075801601d402580750236002c4e480230aaa156411884d71352076c225819d1d4e26547168193139a03d409c419d8aaa135c2ac82310a2a143413a846903ce26fa03ac00b000e008c4e080f300ea27440ce80590b6218bc2e385e90c1e271c74e89a880eb002c4e080f3023601d475389a908a60a6c4e740758016270407980070046155c2aa85591da6265402c85b10b6618bc31585c70b7a)))) (q (q (ReplayFast.packedGroup 6 0x33c0d78dd70ca50646119800a82730c9c17641378c5a171207bc05f02ee006c021409b8c5618bc2ec85df0be6049c09b807588de0692035c06f014a026a02bc2cf137101560038900809b1554026400b800e002c02a88f50296257a02ac00b000e01ac005855b00ea01540a5824680ab03dc108807500ae002c0038055027206440a189008323001c47f85570aba156447c818305f904e60038d810a95015600388ff120e155c2ad855d122201546b984f3063d03de005800711fa052c4d54075801605240038147120101ae481814b13a5015e2ad824b0016001c035800b000e015c03a800b029203da08ec283070103de00385550ab2244447e848904221b0203ac00b000e01ac005855509ae112c731857301e601d44d98a05023a27e4505819500520be414981e080eb03cc005855509ae112c73185730292001c47e807512122414487819505ee00a412980a185263832035c1491205015e0a4890680a335c40b6400b8aae156c2ae805100ae25844b2895d1da602840058d7312ce0bdc036806b09e6257c4b78959004e001c47a85150a1a05444ab846512da044422782590456216a035c95912c23b4c2ab83f3081625a41fa895d1ae6259c03682f7000e23d401389610ab6091c0a88957022201ac07b893906f2111c4b1400b80ae01444b0896b001615d44b7400b92c2257c4ac895d12d639e4005800711ea3b4c0a889570272017c48a413982220642035c30d1229015e02885570ab6157402b89e91332270403580fd064627cc71881391ae616e4279806d098a11544e944c593e6266428a850d01e225141bc846d13ca211422b80bf10b51156003890302a2262c088818d004e39b412c432381fa26644e080071206155c09c85b907e6102c4f68323131605444e943238aae0fcc1fa806d05ee06340138111064603c44a2837913ca111e12982910ae209ea191c11100da0bdc0c68191804e3ab209cc999032227bc18083bb13a6001c48185070a2a15740a881391ade278c223898b1382155c2ae89ad030605c43dc843313e104e64e08007120605440c6802713d62704036898b135a05c426789f680d7015c02889e912f201ac71889f3138201a40748999031a009c28a850d0ab615742aa84ef08ca27c4191844f11d20ef412c8139090e045c2998504864727cc4e085150a1a156c2ae84ef08ca27c426d800c80d727044bc8999004e1314035830b06460bfc4f2806901d2155c1f9837907ea374c4a28073015a02742dd862d0b9e04140678922864726b403480e9031a009c02c832300d206340138dc0864716cc31585df08a901ae4e0897900d203a44cc818d004e27ac17b806b0b5e18b430984cf13d6157c2ab855b07e60fd420c832306d6279414989f0899f137c4f844c592f203a44f78301138201a4013818d00b216cc31585df135a370422ac18d004e155426c84cd0896381a1c1c3bd0a090c7e00385550ab223f44848211091238ea02ac00700a90c360bb805f1b890bf60b887a0859f122450c41a9804e04da02bc0511da603cc02b899d1366009c08a8211035226cc4e38007120e157c2ab855d0ab20614493817300be1e840b385e90c5e16c402c83ed141235cc50282f305f21e7c4fc830d05c21e7415a89f480af01442ab8057014235cc18f83830422014476980f30aae15742aa8559030a0bf422a817300be1e8433987a507760b3c4d18059022a396a17ec0070aae15646bd82fd11e10e0e10885571ae615644e683bb0d710c7e2ab8d731da603cc4d489931372009c18083bb0706001c47e85571ae626e448e805f00b216bc2d885b50c5a18bc31485a50b8e188418f810f07ea0fba18fc05f019603140a880031232010a0d4c55b0495046e2da805880af014402b8993042226544c9899f0abe15742ac818505e6246c16e81730f3d015e02880570142046c2ab83f308160fd41f180271da6157c2ae85550ab2061417984c5042206a44e4892902e61e943d082cd0f3d06a601380f305ee0c7c48f892b00da016476285b3122618ac0d48df4863f0bdc01380f300c20b7402c85af0c5a184c18f82870069131676980f3135224744da89b700be0bdc02c8ecf0b6626bc31581a984a60a446ee411b8abe155c2ae8559030a0bcc08d821108aa06a44e48a0f02e60eec3d044558aba06142ab8559123e24b41dd87a1123205441c1c55b048d06a62ab855905ba1e7c42381730776273208dc55d030a155c28c850d0ab226a448e89b9136a0eec16e87ab108e2464113815103e6208a035c2f700b201b403589748143156c028824a80af3b4c079800711f6242447e88ff004e01b417b8211022a01642d8862f0bd2059c0b988f080ab15d448640518a2a14342aa855900a2015c71480f301e206444f48999135a27cc4a28379091211b44f2805508ae02fc42c40578142258407b800b00ae24e2050c0f301e206444a2805786f23882028c00700ae046c71480a10706146428681f900a215542ac8211035226744a48a0d004e045403981df103613042e0813a8353146428681f9042206a422a84c51dba269a262c1df02a6250a22ac2110ab21a7a1c1c383120506a600385550ab223ec4798ed11221028608d8e2900ae014400388fd135a264c49f802700e6077c05085bf0c5217840a78989033b044409a411b8a32143402b81f90abe) (q (ReplayFast.packedGroup 6 0x44c2c945b9805a16562cd8de9013903ee2b785ea808f002c02380fb0b2a30a465e8cf3022a065410885b783b6165a2dac08f0b67024c1ef80e28b63017c00d81771bf9165600580470b2a080466445af8672097c1a545a5877214122cac0fb022a0634005804703b6165457d817302d217ac6e180ba8b2b04540c6859502da05a41088173169d16762a081f28b33065410881150b2f05b42cac5eb1b8604d207dc00b008e076c60d8cab193a32841088195164205cc0b585ed0bfa08b202cc0fb00b1164e0c58e1680030be400041a5832a0692035c0eb00d516460758e8c8b1f064c3d1458d8556363a2c5c5231afd00c60118030805b008c016402f804600ba09ac027026909f6014827c84f700a413d428180520a0213fc02904fd04ee013813a813b009404e409f804a027a2b9c31705c50c4629183108a2f18ac28b45718c5618722b7c62b0bb1154e3168e808aa31804312454f8c02187a2a6c6290c41152e31485d48a1b18bc286400f8b2a003a28bc591001d14362c7800e8647018c0118322845b08440798195045902ee01380ba89e7074404744cf8a72153a262c5230aa5110e292844283af14a40eb435f8a4e0d7a24dc55509350f262ab83c88797155c1e543c78aae0f1a220c525088111262928448888b149422243658a4e0d921b0c52706c10d76293835c86c7149c1b144998aaa126224ec5550939125e2aa849683ab14a40ea41d98a5207620e9c52903a511b6291854c88ab148c2a8421d8ab2087210dc55904350f362ab83cc888f14dc6d14423800e242a20bc007120d102e0038904867f001c47f4315800e23d2062c007121d004e03480e9022a063401380710162033400989830b3618b42c585c50bb6003c18a80c51c0e371c211833f042614d428243ed895a15b2191ce5100590c5603880cd01850906120856d095a081c09840478146011a188c3ad1b11026e01385eb013617a217ec17316890bb617680cf019a2b5a176cb0b01a22e2a13bc151163109660b9817116310696079821104b2030a0cec5d50ba218a431785ed0b8e3afa0c7cdfb0bd1011e023818f195633cc66a8b4f033a323c0a88cf4833b063408a817302d217a431785f30bd618ac2ec805f00361e8c0d2812708de34b20c7c18f1852328465e8be101e608440398027033204540ef8310831f063c176819d031e045413b8bc515ce08440b685eb0bd218ac31785d90bbe17cc5f2817300be0454013815117aa006c70381a5024e11bc5fc427783be0454013818f04ee2bec0b9877884ef077c08a8027031e084413b42ed831e327460d8b210422017c0b9858d02d506766118bdb01e6077c0ce8cc8859f12c4176419d80e6009c2e0802702a2067463a425d81e6009c0ef8e4a845731ac0a88ca483c301cc078859b0c5a16ec746405987da164a023c04703c20edc12e822b194232745398c1b1642063c108802300ca03cc008817302d617a42f7862f0c4616c42f985ad00b2386c02180cf18960b3c659818f034e0c3c6b98cae859f0194011818f07da0162115c1df04562f1212ec047059e011c0f080f304ba328464e8a7317b22c840c78211004601cc0b982fd02d5097607980270332097465e8be104220454039831182da0bf670985ea84bb0664013825d0422045413bc16d0bd618ac2ef8dc684bb06640798bdb1506399c0328c4d0b4202bc0538ce1174e09742058ce284bb06641f68ec4808f32ac6798c3719aa2a6c5f68b4f004e063408a806501e201cc008817302d21e8c2f585e90bde112c315862f0c4616442ce85b10be616b4007803100b20694023825d04ee0c446918d250562349a0f0c2fd03c20b3e60d8c2915f6308c013819902e638e20f0c2fd03c203cc16780f303320c5465e8be10422045403980c98192096612c816c862b0664079832300ca064418a8e670b42313405780a719c22e9c20b840b88160c7c4d8856b01ba35da20bc21d082e206410387c30fb1105e1a283cc864703cc5418a3d042239ac03985ff01910c7e1f9834507950c560cc802717b62b9c1088dc702e617740b5430d894a061217ec2fd1836077c5e242fd81e608ac167cca1193a2f64590818f042201cc0b980c902d6096672385ca845703cc013819903be2f8451e8bdb15ce01941088115002205cc0b685eb0bd217bc315862f0c4616742d885f30b5a00c402c81a5008e0a1c26c831105b20cc45f941e1985633d402b81e1194906460cc802701e639ac0c88dc683c3066401380f319922f9410880731b8e03242e685e28337159412341918bbe18ac2fd4057994a077c5f2400d80161564118822b0016143428c819103ee08e42af851501c6015c3dd819b06f238842368dcf0362155c2aa800d03c2155405e87850f1507862aa85590629066e3dd85570a2a14342aa81b1029e01342328dcf03360eec006c00d097e233a0cdc9a3137224b44c88a17032605d422787a280af002c2868519032207dc11c855f0a2a038c02b83791c4211b46e78e290912264c4b9891d135e033c22b866680af157c00582390ab2156c2ae805712aa25ac4ad8e29122a15cc1798967082e0fec16e884902c606ac3d64057801608e42aa805712e612240cd8dce80af157c07185570ab2015c1dd86610d72033c48e8163035619f202bc5551372015c0f0892c8457064402a41e189a6) (ReplayFast.packedGroup 6 0x5d407d8d27086635bc6914075822a013c0a98a9b00ea08442db80a280eb045454d8a3d0422097471e816c805b004c0168075017633246118e1917b601cc078814d0b2a31d205dc02d199200b400180750026308c66a80f303323b5c5ed814d18ea0c8c0888e691ba204d203bc1bf03a501d60168013150600ce0a98cc8805b000c0098077006601d457d801103260454016859b0bce05a203ac07501d2064c08a823916160044016859b1bc6179c05d816d03b6083c1184075847208cc5a2807518a500ce03b8003024a30dc01985a904f2166a2d4c25915f500ce03b81250026000c57d8193022a00cc0b4c16902ea30540a68c2a84f3064c08a8de30bce02ec112816c833b0bb4065827909e606745a242799632033c624412580ee000c00981250b5203cc13c45a98026000c03b812503260454019816d042209e65a78011005a166c6f1809a8067064c01385eb0dfa261c6e18e55005a00cc3908011050e09e4225828516a516860c8832383b6028a092c193022a04945f6821102da17ac4c3802d00222b9a092c193064616840ef8cf500e616540a68c8e80ef000c0098077018e04942b745919c322a422b7c233152113ae0678069029a29a2092c5910472064c0a9819d02490f962ef8c5a834b10ac220419d819e314a092c069029e322a03bc01300ee031e0638a52820b08fc61540c782a630aa03bc0030326045401380130b5213ac18781250ade2a6c52e8211034a06740b68077020a17b437e8de71caa0f94063456f832601a40a78153191504960c981150196033c1768a5d18ae08440b685eb0ade053c0478c49038a006c0ba81248b730454108816d0bd6370c2dc809b8136028a275c193022a13ac2ddc22b153513ae2758193022a08ae108816d0bda17f411545b982a6015c05d45a98026287c2c8c153168913ae0a98cf4864703cc0788bec861f03cc0748c568007004c001823319490bf627584e90ad909de20e843884b300440164003802e29cc590805b193a306c65580031836327400b8a731642016c0088013005a033c6258cab0b3617e4115c23f045a076c0518056800b0f742b64003826e166c0168003000a069209bc211032a04dc2f3822b001205b2115c21101e6030a0f0c1c3043d049e2558186802f005c65240fb822605a407d812683531354269818d885a126a081c3a5068236c200bc1530027004c00b8cec8137076c05d40178026005c66440758022033c19140498856126a010c42d08d1007624f849a802f004c615822b022a063403a817302d239642d6805f004e004c01080e9019e17c43e68017009200745488cfb1ade343418785ca80eb004c5a240478176170c6814013808e004c6148cbd167208d462880e900ba01d454585e3002238642dc8be080eb2ce4650819318523144067805d00d20544641406982ea16fa00bc01100b63912009c047045606342f780690026308c57d811502e605a42f589871c322f1400b8a53002202ac016401780d2308c08a818d15f605cc0b48151182a006c04d8c44802701d40098b2b002e02ac2f440178022033c07483228027063408a8013002217c2009c01315ae386457380ab05fa2c640e8806915ce01cc081801716a2004c56b80ab16b2078401982af1b7a2d5a081c0ab0b2101d6034810316562a0c067815100ea006c63a4075831a05446728c75022205dc02185a90b5a15bc6e18df3024e01d40d4410381d201a40c68027022a040c2dd85bd04ee09622dec5bb00d2063405280ad0b7a287c5148ab902e6033c2df801d14d2176455145bd822a03a4034818d004e09de13b8173019e00740b486fd1caa01a40b98115031a05a472c85ad0092172c18782e28b7704540c685f1143e063408a85f104ef09dc03485ba84b3386451e4103822a01a40c681030bc2054401a82590b7a0ae42c780cf16a611445ac410380d2287c0b980cf020605a22f0c11500d206340a882590b9617cc06785bf0bc2137c64c45f396aa2c640b885cb09be2d622f8c069019e05cc72245ef808e17bc11a8c068bdf011c0108235189917a670c8bda8457306c1158c9c8b7301cc2dc45e3815638645f045db9b16003a2cac5951cd108de11b856c8bb307446de45d588a2163a2e2c5530be9040e07485ed0a96040a010c22b022a008403285d9004208ac02381150b8a08d45a245c580ca17522e1cdcd0b89164e6e880ba85fb01940c581710b8500861158115008e0084585817300be164a010c2fd00da017c50f8b551ade2d445a281150316054412c8b1902d200842f5856f024e10cc5ac42fd822a0bf42ea8a1e85fb08d401a85e31a1a0ae417e85db0b1d178e17e81150b96137c68945bd8b7a00d22f0cb550b7e325a2efc2f918b117766a784511a7d176e68984511a05060e25281828bb32c2c2eac1730b2516f608a82590b96062c0b4858f0b7a16fc5ac809b09be00845aa8d6f16a1173619384f68b97062c6f681688b8f128c2b645c5860a1f322decc9909be114464b82b9192908ae2de8c4b00d2011c1158a73164205cc0678011008616a46528987005a02ac70c8bd88b2300b42cd8de90b21170e089801502d2182401643e587ca0efa115c5bd189601a40c58b2102e6033c2df822a8b8305cc0c58dfd000a164a2dfc01b0226391204ecdf9013916ee0b885ba8b7b011c11a8ca48b77))) (q (q (ReplayFast.packedGroup 6 0x2ddc5b8803905923712303c2070d39180e0d581808bf7160c2fd46018dce0ccc1668317187d17fe25581848bfb058c10c45fb844e1aca2fcc0410db517de5778bff01a62dba2fac2dd0dc517ce11386a68be30044016c2ff005917be0b486648bdb058c24745eb817a1bfa2f4c67d002619fa2f3c1ab0309178e19c83e71ad1168e2d18b8701a22c1a2f0c5290ad9177e19a82f28bbb0f9c1e045d9868a0f2a2eac6dd07161b622e5c6e907161bda2e4c6f107161c2a2e1c6a507161aa22dfc3e3044e36aa2decc2f199a084467b45bb8716358a2dcc0d3019a2bf22dbc5630ab615942c385890d860c7c0d486bb0792126435c86c107ce12e468f45ad833e13922d4c3390699169619c834a8b4703340678ad28b430344587459b883614122ccc4c11b71165e0b182148b2b0f4c1e4458f976a0a845d8456f88fe11ec446454f88ea11e4238888880a30d04028454d883e10e20c7c539031d13ae2a785a28347117c09f418f8756063a037c06f00e62b1a078c0251ba90276078809d0b92030a0c7c5811b35059e0c581a3031e059a262c1630972335a248c1c30435116616d83fe87e3107421b43ef835609321f2c20d09890f0e09481d286470f5c2b6430f87ae0d72184c53b1b490c1e25c857886070d7417dc51b08810be624f856c856f15fc2b642b5894e13da13fcd9b0a1e110a13ec1b5038d09e61f3840084bb0f441a1835e84ab140421a422d8382087a115c26b06c5084e2c381b109dd07c6134819d86820d820ccc26906c906562c2856c83230d041af416d87c636aa0b4c47b0a8d049625c8490823716240868248820b088410d40fb84d2365a077c52b0a9103262c381b1049902ee2c3856c81370d3427d854880d30d0c1e340678a4e15b2031c1b7043101661d88da280af06ac1234051811a0d7a024c3390785011e181855280670f4c1e5402d84a60a6c13e80670061008e2168496802f0f6c0734015885a134a009c345079e0fc41e3400989420122001c0130006002464e80331506008c62680b7015633246708bdb06da338c70c8cd50332018c61180e9004e0dbc66d83050aa6166c0168031002a005a016c29b19c9008e11f8cc8802f053463a40098026008c004806300b62c2c11f8b448013005c0118013005a011c54880230012004c0a780350572049402b404782a602ea016c023002600b46868061168900b60a98ab700c2287a011c0090006014407d8023180e02dc0558c2b18822f1470c8c3701da0db46218193004e0dbc61d83050f9a373404d402381f601440048193004e000c0098023005a01a470c80a31a22314c0c881db06de03bc023402d832a01a2011c0130006002402880fb00b203241878193004e008c05181db020a02dc6f085991a5234ac1b783051a49008e1878193022a009c0b48211005a05b472c85ad004602dc0558bf517ee0c241828bfb17e2139c15b833115ce0b6400880cf0089008e1088193022a2f340118c5e819303ec00980030012014406480588043135401084d28193064c08a80c901460db40ed8379020a02dc694821102da17ac6e185dd027504160c98115020a315a064c30f000e04540138169005a032405b80ab17ea10241f9831f06d60f4c5f88333060e139c5fd40c9822a064c1088bcd00e602bc0648c5d076e10241f9405980b2001c0c98115004e046c0348e19014634446298d0d13ae06440f681f106d203bc17d836f0a421f347088d0308363964704829504fe116413d816d04aa3a1a08dc0590236065670c836d0323314c05b8d0e82370164034c069015608cc5f240698466314a02cc30f000e064c08a802700b2028c0ed854100d216646938c5713ce34ac05b82fb07f633d469487cd023607941b4836f1b9a39642a685211a4a04ec0b683ef0836116410985a4820b08442cb4069861e0db41bc8069005a315c05b8d2880d30f9405b8d4b05f234fa02cc30f032604540138169042200b4082806900e602ac0ef80c900b2317a082c169061e04120b4cc5701562fb2082c193022a009c108802d02da17b42fe822d03be2f345f980b705f22fd41b58bf081f7004c08280130012064c08a823901f50446217852081f708fc1158cf480d32fcc17d8bf680a30024009801700a229740348a5280eb0f7c2b640699522064c2758a1e80af2c2c6248c6118b205d42ea40518026054c61580130012054c0a78193168a314c64580cf00d1008e03981df00b2032200bc0130012064c08a801714a608e42dd40178012064c009814f006a005c60a8c4515f6006c0ba80fb0b1e10cc2288c39056a30ea00bc013001200d40a9814f002e08e40c98b4f191e34b400d817501f6163c21984511a460ad469240178b42015c0c840098006306c00b8a73004601446258063016e02ac6528cb117b238641b68cab19660024182836f1959002662580e9005a0024089819d009d0146652823f0025013e0ca8dda805b06541088050800700b4001804f1506016c595404f802600cc001c02d00ea016c57d802d00ea016c031804f0006004c585811104722d3a088c115042205b42f58df91b86097404d8ae6818f090c2b640758026031c016801300ea15bc0a98239022104d61a0835c824b01745a24111968a017462940bb943e017452e40758026000c01680751522013c0a785b9169e323c69680610036) (ReplayFast.packedGroup 6 0x17241e986f7067202f433b870b0b37166c24d4677837217f22e4c0390cc61b7402086eb164a2bcc0b185c900121c1c2e1c27304c62d02080c1010b85189e0b185cb859a33222e1c62b0dd6191c1c985bb9ac61aa2080c62b07be039403c808d0f861a4a057c039020202bc2dd85c31ada18d22e1c3df01ca01e40468d6d0f8618e22ddc039015e0fd42dd86268447158c2c38231035219ac1138499098a19a2057c3f50cae088c2e186a50c7602bc07e80e301be0f542e540af880a10041f1867707c20f5435186a7067202bc1a5467781ca0f242e5c0790c421a9a111c3df01ca02341114101807219dc2e586a50c1a1a9c05e80cb07ea040431d45cb87ea1dc46b187790b9602f47154779868a16fc1e647719ada06e43068227042e02f432247638936127424f84d482f7066c020819f02f51aae0208af28d130f9c61846778716358c31480810c7519c6307871d085a127425a82270af1183e01c8587036204761188246808f19c4023867b0c1e047432945e9970a2dcc0678ad0823b14bc33d811d1c5602f42f4460f8a5e18ac33f811d87161522057c2e105b62d12023c6710072028c306867d0c6e011c32980bd15e630ac5e18341023a0e8c1878c2f073602bc33b8a4f1b620aec33c82dd1859047632986370cfe040608780ff1805011e3158d6d0cfd00e6051820d0072011c307811d020219c230fc08303910406080862b0c3e19fa080c2070cde18dc0dc81010ca519ce25486728d0f0bd4179832504e1188e29382650ada161c19a461f9ada18da08ec1ab035e06140c084af023e04741038e150d3518661d7835c823b047c103811d0a5e3854343411d8a92151c1c3847b08ea120432487130d9e0e4c08e86ec8c1f011c10680390d3e19d429781af0d86151c23d81ab0d7a168e0958180835f06bc2ff44db836a040222fc1b5039101be2b58184808f083401c804700de1a7a120c07901c904761a0853d023908fe1668ad680df081c31e8689036a01bc32c810180fe0722054c3d707460642037c63d0b6604346b686ba808f083401c862d0146081c03785b3047e08d40548223008e0402111c6870c76187c3e14047840e16cc11f82350152011c1138cb902ee2c9a023c2070b6608fc11a80a9048231c43118bd3162631d463680f3044604fc0a5802500be31ec2258a651cf631cc22f8c7d09b6011c3b14241848238546b68638848305bc09880090a4a050c2d9810d046a168c12080e50dba024c30686188b470f841ea86190db902a60b781630b4608443c580a90ee1168e0b1816f0ef2183c054c1310012385434c406f840e05bc31680a3011e01bc11f8235021e02a42d181630d561e743d087790c3a183c29383d7028604c4120879f00120104371479d811e02f4108860715a605cc5d646ab82c605bc343863b0d5e01fc00487a102621aac10881230ee1168e0878235047e023c0b785a30d0e18ec03f893116de2b3c5d080bd008205dc35386a3172e0f3c12045a3811e040405e879d0c0e2b3c0bb85a28c0f1874306864500fe1a422d1c607174a2e5c0ef8143173d04065778bc1183a30840ef8177182e050c60740a98cae06e411380a90012165c33440a98caa05bc098866502461dc4638406f840e028c03786550152058c33480090cca02ce0918e14815319543e186350c3a02cc5e580a70152296c0808c4e8167029405880b3146a2f74080c3a5006901be103808f02de028c2fb816300de1e843d18ae115d202943268639001204c4324812315d501be103806f017a176434880bd011e17dc0b1816f0bd61914004807f02621be4091808596fe033c565406f811e17dc0b0815f014601bc10882310b4501be04785f70f4218741eb83dd0f462bec5708ae900de009407580a50c8e190431c8101010a0b1c3068644858f0b1c1658dd88f4705cc0ba80d3180205345fe47a1958e05cc0ba8b71029a2daa3cfcae115da077c57a45c98d5e17ac29783d1079e17242a4479d964603445d0478b82ea05c459b47858cba02f436d477982ea05c45784771962e05cc640467386520bca317c41f086d17de2fb862f019e03445c1462f8bee2b3c0668b028c5b08c400545eb8bd619a2315c3db021a038a30cc6a90dee186438546298716026a313c6430d4a35b43754625859a1232311cc7117a6077c6344621871a16a230fc079010603941ef86a48c1b0f4430146078c0e183411a8b628c3b187430f86390112190a30fc08100fe1a3a30ec6350caa020c32f460d96ba2b140678b5e8c0f2d841088b5c80731b1435980390c1a19b405e87050c3a0f4437a8607037202240e4461d8d8a00e4306866d017a1764382461982c60b3430c8cd48c1b1acc0dc860c8c332f6c0ef8c9c8c1b081c328869d0b660434388860d1b3a0392309c41f02c60b34249460d87be0f5437a870505930ce41c68083069900e601c866d040e1a7430682c90d0a184c11f85b38b66037a309c60f02461c64004872502c62bbc0bb8c1c8c1f2bac607817318211836103869d0c13047c70a460386860f2a164c181030e08fc112c56b01c500e601c82250196081c328808f0d3a01fc5638b6b02ea2dba112c0cb029a081c328808f0d3a01fc5638b7102e62dba01cc6b30372085c11182250d0a180c3288685019618cc0a68129030a023c34e84a5096201fc39286e7158e)) (q (ReplayFast.packedGroup 6 0xf741a08362822f046408b85048bf30a3455245f38852110a2f7c51b0a1e0e022e4c587063111ae2e4828088cf11ac28784668bd717ac60280d1161117ae06980cd15f108ae1a083dd0455176e29585768b970d641da45c993c20b4a2e1c51f070916fe25384408b7b107421a420387a61782024c53b040601222dbc4af0ad9166e29c81dc8a8b020c1a8401588d20054235450d8a6212fc2bb44f5952a02b451c44f1947e029451544e987aa0382262c0ab01622d9225ec3e1021d122e21484688783024c04783df06b90efe216849c8277064c09d43b984de09cc1ac82c4875713c42b184f48647010406d43198ab215b2168c3410597150429042c78b1215b212ac41f0869088e23d8219886e13e42a3421782c213fc24642158a5615120eec20d009107662148440837b010417341b98a820dea0b4c255039105861f383be82bf12c40c2412f80f2072a08ec0d7006d03e6257812f030d035e0d581290301019e1418468806f00dc06b86c500ce00e434f80a30d8614bc2a3847b0d7a002436084d309722fac6688d15186a15e42bb848b03ba0f8c1dc8337079a1ae2060c3950a91019e0d88039006e16dc08e4037807203042c4803d006d011e28785370ec500de060862b008e00dc01c862d0d0a19b407c817b07b21c9c03387050c1a166c11884d3098a1c92033c6850c5619b40dc80bd00ce17f4392406787b2162425180670b3503e63738041164a058c392800901f206f438240f98e321b9c30686f504e608c413182271699030602381b9006e00e431680d70d0a03e4306870502d21b9c06086270e49030601b80d70c5a00e402381b901f205a4373860d0e0a1a1431980090e32076433683df01ca023434e81310246304c58a8c8b18de02fc060803f0076057c0b082c683b31b9c02081bd817a2bca0b4c3dd02d21c9425182f50c460bca0b4c1690d0906ee04680e482d3058c1ee860d0e0a149c2cb8219044217ec05e866d01ca15b4123808d095a067c34e8719024605e207cc03701ae1a1402381b90dea03e40b481bb077a1c920ddc4a30936106c21685050a6a1c7a0b4c337067200cc38240f9806e035c342804701f20ccc0dd872502c606e401c8169037a067c0bc41bd8b0e091c110821483771b9c37a8009093e1c6413982310932098c11384e719a62d340b98cf082d300dc37386f50d0a011c0b487250012127c38c827304621264131822709ce1e2c6694169806e1b9c37a86850072058c0b48213094e13a438c827304c632ec0bb8b2882d3139c65b810182ee2c9207cc039006e011c06b86850e2206e408087270362161c01c84f7093e091c07c872482031b9c37a831702021c94004871904e6098c67e410182c6332a07cc2210b2d035e01c80b38b0602be29c846c810f146c1c2407b87aa0f22035c53708d901262c1846c808f00dc01c86b3008e01243538583007217641ea8231021e0922024c583099e012432b86a50d52160c6be863b075a1a8403583e10d460cbc136831304be33f2035c0e500f21882024c6a90b06032c05e84cf0d4a18ec087809101fe02045b44047806e1acc2c18039007b0eac6be4037807218b40518047015e040405986570d5205a401b80130d4d00de3528631017a0ce402483c1006e1a8c02082cb15de2b8406c80d702c2021c03d85db00d500de18080bd0c6205ec1ec86b10b361abc0b182d115de2f0410c8037007a03e428081bd0376123c28684bd1ca905ee1ec867282d31624293860d07ae1a9c05e8c1f15e6058c02086af0b8e1a8a05cc589064502ce02380af014600e408080b3017206e40b480bd04322bcc5e1817302ea085c6138c1303be050460c41698072011c05780b3020202e430686f70c8a0e8c30682310b7a0e6c36583410be636c42fc8b3e817318343168663044619841eb80b90a5e00e40b4865d0a8e05ec33280090c4e19a20bdc52f08f6184c23886710cd105a633984ad0bde19aa05cc3d700cd02ce02380af007204040bd81d90166058c0dc8219164a03440488ba28167011c057862d007204040bd81d901721c2c004870701661a4c29481690dba128c24c849b0ada10b42c384d482d31bac38580090e0e0b6402085c28173011c0578039020205ec0ec80b90de2166c36c804115e602f437485bf079102e605c852f0a9203c61c9864c8173011c0578039020205ec0ec852f0012166c2e4849f01721b940b486de817300242cd82730b1200e40208af3017a02e41e582310a3e092407e80db0122075430340b98082002405187010df2098c6b18b2915ca0b9c5a88af70726057c03982f7063202e407845c9837214bc24c849b096a146c20d83cb0cee010457980bd0be615e20ecc0390c5a198c111865f03b219741de86690b3700242518686898b089c26243bd83720ef20ecc1b903b219a41dec2270b2d0766004866504c602cc32a85290ada127c335847b087610d408f84ff03b201e41a7417b8072011c05781010b920f3c1ec83bd02c605ec33085cb0cb905ee0dc81630b2e0864110817b0f090ef602380af007204042e483d9079e15ac0dc852f0b36183c1de459b8cbe198433483390b350ef60dc83bd0dc617ac35543bd8a5e002424d841b085a04fc00186770082141457983bd0dd21c0437c847b04c610d233bc6d90a0a0ce436d45c98ad606e429786630dd6) (ReplayFast.packedGroup 6 0x12b424641bb9aaa31941fd8d5881c30f7c0dd860304d609a42ac83df0e620adc196834301c20e9c349869b0d321a3431c868b0d221f7c1cb82cd1a951cc61ef81bb06860384301826904d6227c428873303c21cd41cc83950e611cce39987e88fbf0c5c18d87e48e671ccc1cd87ea8c070f7c30187de8fdb134c23147e9900e201410a47df904603841ef834106ba0d8c1c383a5011a227c44e885103c21cd610a87ed100a1cd424087e506061fa239ac7351ada1f7a3f9c7f30ffe1d4c40947ed902612043f648058fd612044024851902a20043fa82cd10a121e61f384c1059a354a070c0e106870d0c1ef83ca8ea70b3427d4303859a085a092c14308d9038607081250606227c3a9887904d21b2c1cb864490f322441348879062e0c4c43d487987be21e4202489184d61b6a3a9c3e709f60b3448b826b0dc90c0e0708125113e1bfc13483df07ce0c0c3a9887908051d4e18b831311210c0e13586e281c3038418183df0ea61c12070c303024a227c1f383df113a038427d82cd11ee245e25c890b0af923de3a988a881c3245c1ef80e1062e2462070c3e707be100c1ff80fd070e03841ae80790a3e072410d84fd11ed24663a988a6922f0f7c3a988ee913f0f7c2928559094e02ea232cd1119fe0b7c5a443658a7e04f42148464856f129c15b430387be246a092c6f706ca09ac38581250606227c46386dc91b310a4142489f84d6227c46f82cd11a21e9446c43658e160494181889d07be0d9446387531141231e166893a913b12b41ef82f4891b23ec22043658ea6237a092c30306ca096c1358269113a231c166848d024a36dc0d98481038e0b940ba87a8918f21942408db6913b227c44182cd12851236166821b04421232411c3df0ea70d04496436587be03bc48c83870a360d94222807910450c0e1ef8559094e0adc3a988cb060609a443b8945118e17cc48b811f04fa20ba181c559094e0adc465852b06051d4e49f83df0ea6156425382b712460b34450893d04d221944a2889d0be6245c08f827d1049251623c8db6927b14ac25383038a920e1c18149238ab2129c15b8947124620e413e88e31219248e253893d04b609a44a285f3023e248c07749478ab2129c15b8947122e24324a3c93d04b609a448b894591a2251248bc429122d251644e887f128703bc6db894185520b8a49ec4a7127924fe1ef84a7110309ac17a47538ab20f7c25382b711ba03bc49e826911020e6c3a9493d85f62462429c4ad10a513ee1f3816109f6242c2bd493b9216123249cc501038d123625c848d09f215e2499c241039524c608f8444925f10a4222492d874e0d72495c26b125312b4220438581460e12492c12304fa20da491c1cd070e01e40c8492189ae0eaa48bc559122d24560918914923f1ef447488328b93149c25483dd0b91246e1a0891986ba0d8c1c380791225245e0e182d0922b072c48784389227181c2a449118a7a1482487c25b00f20d8a486c8d111b5242e110821c8ef3107c3bc8796921315646b549078a5a1522482c5310aed240e12f83890b4924060918d608137020c04d48ff84c60d3a060c52b018123f60d882468b9b161c2e648fb8a3a087a47cc5391b452326214853f119123de110857a8b9b06c42e648f58afe23c2479c1cd0392140c27e834f0866151a478c53b040a11b2474c12304f91f2613187c905ca05d439048e3823e17ca469c1230399234621084c10919233e19584ec919304f423448a596fa2e540678ade911f0c2c27b47cd8f9a0d3a446c38b01dd1eae0d6818486fb1eac1be488b81fe1012444c3e71b55221e0da81ca90f303f4071485d810638fa428c81710a2201a42dc13d08cd21661c5838f11012156110857890a7099c0ec45fb8bf62352428c2171001213e2148848886b10742378434903706ac40d48498a6e118a423cbbb09ba2ed22c7c58f144d17ee19c81608b1b022422f45238bf6163215bc523056d211625c85da831306ac0c4483d8f1e02244624831897e36e2411c11f0399206e095818890330d343e6c50303911f2620f84928d0f0e241c587ee81e70e2c1c68736809f03cc027405f80be37f22e0c05f0b8119de18586768bf30a6c2fc46138d0e184a10bc4b9042d0b4629382d08adf11c42b7409d80e60272229c58508a5173625485cc8c330f5c30c406987a201a2167c3e1059d0fc623783f08b1716042c5403d8b0200f209ac3a502691f1e2b585630f591ee621084928f5b0ebc20947ab8372028a3d2c53703b91e8e28e8468827710ac2508442822b045409d472184c615322d0c7210b42302a3d0c3d706bd11de23e84770902238a33bc2950d4d17ee2fd8d928b1b17ec55f858d158117ee33b85fa8f3f230413188a48f3b11bc23e847b111d153e445854f110d1e2e10f82308f0b14f42314779836a14123b8c07901511c8606980cd15fd1ac6054826c8d4f1a9c15082a71a8d1aae0a684428bf30a4c2fc46a985122aa2353cd31055a34d2351c4a703b11a8614b82a315411a7e11a800a8c27184c69982af1a69184e15286128d0f0a3c14d82991a7519de14c829b052a3552339c1930e4119c6559828b1551195e70482808c630b7c16946238c462aba316c0ad01d60422313c00d082d188e553828d1581184e1538d488c0f13f40e445fb8bf60aac1568d488bf7350c1578d468233))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0e2ac8194820332dc0808c6e8d0f1a1c65f8b3b02ea3212343c68702e205dc5964687963605cc63b4603863e0f222fdc4cb092d15d62ba87908bc710ac253849a859706fc16545bf865e13da2bac7e302c620521b8c4430a3a074a1b4c37106d214821c8cd5b1a5e15d46ac434386861cf41cc887086870e4c1c5873e81c30e441a180e1116d06561ed819484bf0c4c12f83891a6d16ee252849a8b070f6c16345498a660c1a295c0a30701133e238847b101d131e03c81cc891b0bac20c43fb806a056a1d9c47311d9005e086801686bf081c064434987b60b9604980e484fb1f440918816849318ac00741c78a6e16041d98d9a80fb081c124406787be0d7a007c067001e1c1c03e8067001e071c1cc8648838f03bc03ec00f0a92019e033821f038201f440187bf0386249203ec067043e147c03e83df038e0e1c1ae825b04fa180c33f427d843e019c0e08692838f09f40e3807d07be107c033821f0366147c2f1858284fb087c0e08067038e070c26341c78b36019c10f81c1100e147c03e83df0f8206cc2df407d85ca071c13e8067043e070c03e83490f621e5c3db852f06721de21a4c34909190b9613e841f00ce087c0e181c103661f6c3fb852f00fa389c3fe41c784fa019c10f81c30b75019e2cd8067038e1c941cc864c838f087c03382e507f6070c0d981c7024614aa1fdc2e500ce166c3e784cf07be087c28f83fa85cb019c10f81c10b360b9440a44cf80ce087c0e181c104fa17ec1c584ce8bf703bc13e42e58386358c3ee4067843e147c03385fb05ca0f7c077838707320d7412d86370c07048c2a642e58bf6019c10f81c305ca0e641c5872d11d21ce2172c5fb00fa019c10f81c303660b946b187950f26217439545fb80ce087c0e085fb073218e22fdc0ef00cd178e1ef89148bbb06cc0e440678bba019c13e821f038606cc28f859b0bc61e6c3de83e70a6617ec3a987ae8bf717243e884b90aed178e1ef85be8bbb087c0e0859b0d39019e13e83df00cd16fe20f89148b070d042c187a9074a36740c8458388fe095448781c8827312a413281388693048c1a4452b9ac61e6228bc58711f913ee1a083fb824607340e380790a020fec1b14487870e06421f5c3a5032109f62c1859b0d0a01f42cd827d045a087c0d981c30a2e14ac19c841f090e14141f0853307d61f82243c52b090e13ea2d7c345006509f62cd822d0ff61ed4091827d03c220b22c1c00f0a93166c38c450b8a16087a295c91f1001145e40a88e9108113ee3fa88e9104d13e62a484f9086d133e41587b311d21a3a263cd630fb50d262a683490399123647488288697160c1a54487859a1f2222cc28310b5101618b8404884f0eb422a4425810607321fdc25b08710fae0918932871f181c2bd434b841a133a19ec31b07fd0cee20f848e86030b346e542e58246071a15bc2630b49078e1f9837e801f01f4007411787aa1762070c39710e9003e2cd822d001d03062c18310813b242c2bc409b840a115203ec3d500cf087c28f83ca801f003c348800f00ce1a72038c25b0b49019e15b800f01c21a4c03380710716087c28e83e70b4a096c2df88450fe501c63a987f080cf22343fc40198a7a019a007c2b70032003c382807101361c941c3833900fa22841668d69121a0f8c172409b80e2169412d809b013a01f62ee821f0386178c03e409d91420b34463890d0d46237a04dc5a511ba229c2fd83e708b101c607087e4801f003c37b888d01c21ba2013c3930135003e15b801900e2003c1c585a504b60e2c47d89311ac1007e1418784801f03040f086dd06723594065820f0b760e1c1c9809d1ad20f8c16680cb041e14ac18081b503c6071c0e48027022e007c007430191a220d4172c2830a7a087c28f837a824314fc03340c3894e17ca060c3390a56078441b81b50a0a071c0e4841b023e01e4221808b8ad60392038c071011603840f087531056358c1cc874680e3038436c400f9ad214146b280f5084a01c4007408b81c21baa00cc2b700320384246808b0fea1fbc3fd85af1001022e00c82b701c20784246808b0182358c3ec40c1818216bc6b187d28183358c3ea408b803203840f0848d1ac61f5a00cc1e1056e03840608019111a030c43e883311aa1c0c3de889b0712097c18981b506960d4417383ff05c613fc19d833d011600ec18083eb038e04840ba8517091e131c70840c38bba01f448185e3112501f6453882709f614cc1f381b50706121c2bb401981c20304065820f071e20e445088850e1e1a1c46588dd0fce06d412f85331ad2141416682e50c0603d42138425003201f4007c0c31bce003a1c7c757071e21641fd886510ee0b3446381b511a2220c0e3887f094e238a3abcd63104a207c2d7882e81831fa43ab886f018222b23abc7570fbd1fa644b88b7105221c445588b3059a14bc2a48db7054625023f3c8a10d0e232c6b288dc8fcb22dc3efc8c30ea622623abc0ef072a218c437875310e5177619c85dc87230e441a1473587160e3c1c9873e87230e341c888848e6320e41c48820856f0f8407082b7043e147c0e185d904ce0f8439880e3076a35cc399c0a31ae91cc61f084ad05e51a1e4658339116d180e1a788b6891b12343f7880707121fea246c48d0d0e0e543f3448d8fd60e3c3fb43fb90520e3c40f43438eae1d041c4874a856f) (q (ReplayFast.packedGroup 6 0x2a04555840b008e11b42b185650b0215fc0d4831f07922ad424c807d09121bfa023c0470a76135c09f8379956a113c53843538e3e083454743158e2e111c38c425984b21fea184c5690a0e0c7a178c4cf101211d4405425984c61fd2127c2211b71082623a875a83ff22c41cc874483a30e2c1c98750834f1ddc041876a832701e42b485270a52039430e417f87160e4c3aa416f917a231423788c082db11d423d88b882d722ec23888be82cf1e24237878e826f07fc184410b840e145a084c4b5067501d62938074820f04ac257844281ef0f74135835c81db09cc1d7826e81d711ec3bf405b8a4e155c1e8856c808b10b4178404380b6010c02240e9895a112202dc0d3008900c602d8030815b080409e8154813f027c656844d1969027e228844f1a81017602e8ad480a7014c566405f95b62dec0678b8e80bb2e240678b7480a72db40678b80808b2c140668af280870344601403f8e321a14091869c803703f41eb80e300350096008805e80371ecc0548359005e00fc04f802507ea01140b7801b09e6042200dc05d0036010c2d5854b020e03a41cf40458f6602a41ac802f007e027c02280530211027e27a80b701562fa2022c3f500ba1ecc01280a906b200bc01f809f0036194c0ba804501d602ac0568a8481d728d405b8be9046600c45f7859f01da05aa04fc03f005e02a41ac80250f660fd4085817f01fa1624126805389e602a2022c0fd00ba1ecc0548359005e00fc4a6858907ae10641a9802507ea149c143809f008a3634085805301d6041c6d785d1026e169c07b810880a70fd41438d8d00a603f44a68a41073628e409b810902ee063c3b3405381fa253405b80ab17d2014c09b81088217042c05b80ab17c5042e0858a36826f07446ca81670a41027e14380fd129a05b2022c09f050e162407e841907ea04dc175804502ff014c084c109016e1d4a029c05d01ee16c42d5805302d7152c083413781fa25342b6409f813e02ac085c0ad1519042653580ad1461027e5f18a3705322f7a022c43f04dd00fe012862b0c6900be1eb80fd01520d64012805d0f660fd4293803f0216174c4c3802f014607ec071808e805f1624022858907ae0d6420c85270ada093417583a105fa18ac335828704d2162c01786650cda11ec54b40458ab2002c77a8e190c4e093201fc58901fa105420c83f5013e02dc01f80551c32002a01fc0a306f2017407e80e3011e07ec2f08077149e2a3c548824d05d605fc074865d020e194c01f8044813f03f42c48419082a028c1bc805d07ea108c04f801101c6023c0fd8d07049a343c0228c2f01d2041a022c5d30ba238242d3804505b20e84143827a813f0fd45578ab90052094c17f8a5701d2027c08384850ba6173c70485530502112c26184d71585027e1fa80e903c2041c2e78553150a04dc0c98a9d1dea29d203ecab107762aaa012c0a904121ecc067831500fa0a1c21e80fd0b120f5c293835902da027c107824d1c3201741fa84eb073e009407581090ba617442eb85cf130e1bf46f98259149a292c0b9818b02d6154c0d38485097613642698a58813f0f5c2c480fd06b2149c21e807d050e01743d980cf062a08240b683f5049a38641cf84eb01d604242e98df9049e027a275cbc7145e0abc5e4439f8f6e295c0558bc68413162407e852707ae10f403e82870f66033c18a824b02db15b417583a080fb03f42c4862d00fa02a4316843d0ae20bac2ae83d70b1203f41ac80cf0f660fd4293839f02da0e84104824c87430bf41984209841238643de8740873f0f5c05483590c5a10f42b882eb0f660d1c07e80cf00ba0fd40b687bf0e8e0e7c51780b7005e13ac1d047bf8b123864051858b049a01dc0bf86e700821a120b6c58901fa1054110816c873f0174056839e8c5b1efc054457187ae162406787b30a4e0c542b6439f8c5a174c2b8839e8f7f032c04747bd8f6e1d1a017c011005d1ede05b80ad145d1d1e02e8a57178e004407580ab0e8e042221ec0fd0b120f5c1d1841882cf10f40984113822605c40b347b387ae162407e8d6f006a0af420c409b8a76026a109c4a704251ec624f821286430bdc19044278a72109a3d4c20b025a074c3ccc5130a3a11b42b1844289f311ec27c4797811a36a23cac51b07951e4e09e853f1c6d1e160d581828ef304b403b442b8362161c06184ef0856110a3abc1fb1b5101de0fd80768407155c101445788ae113c684427b85fe094c13d423d847a15b23a9c0ab17ad055e09881568e8f2634017473f851e34e239ec23902b51c0e05380a514c5188e28e850f03ed125e25284968bf709a40ec42f1893e17ea09cc3dd02710bbe178856b05dd172e381800e86e30ce4040834c84db0f9c6cf41958a4a129c1368d79025a0dc422181fd0a36145428e850f032a075c2e588d90a550f86309862284db0f84136473982a6148a284c51303c50f861f084a70b0e1424220826b05c91a7e08680c88bc7053c0a0862684db129c292826d07be178c01a869e8be3016c2f8469f832a038c34f80548bc7129c0d88738885710ac26b45bf8b7e0e541cc863e8b7f191c1cd86cc84db129c2f1826d0d4606c439e84a7036216fc2b282e48e7b16146d947398b0e16fa396c53f08d11cae26b84ec80c7058c031417982c605e2387cc8d169605d4667433f859a23420d0c1a1067d) (ReplayFast.packedGroup 6 0x2ccc0bb8c7c8213129c2c384491ade13da04cc02f013e168c34280090e4a00a40f086c502c6014c04c80f589ae084a04cc0530e3e00bc004872509a21c9c25b809919b9027e0298029005e002402481e1036206ac392871f0d8a1344393868502c612dc5448cdd029202662288c9e80fb1244110859880a700a4464802e805300bc029802900fa10a4004821d0f16144c0d887ec80fb10a40838036805300bc029809900fa00dc014821e8133021c017407d80fa021e257881a80fb053c0a982c1036200dc110821f0f32017638f88310e4d014e017800900a6088403e878b0a26077439285990e3d00ee2f5805c805300a4289803a80fb014c01780090a4a10a42d180370f1601f428986850fda129c35185870632172c12d84f70cda0c2c17481bd0dcd014e029802e805300bc00484d7027e00a41bc407d8012213c26984a70afe01ca014c451005101ce214853708d204942f94053843a168c01b403380720b02017c02f0066166c38c803500e61c7c09f846f0e4e01f41a987270c1e1c9c11680530bfe04c2029c22d0d3a0a1c3288155046a16cc336808f00fe014a03ec59b0e3201cc38f846f03621c9a039c59b00e601f40a982c080fb166c039807d043a0604362811f0252385434e407d843a00da039c78b046201cc116814b029205140c08685007e31bc63f8173162901ce28987a280a717dc029805d08a219cc24185510bc9013e2668072806700bc01988f50a7623c410285630ab615942c0845503520c7c24c83c9008e013c039c07300fa1b7c23786e480fb01f4386872310f21c0203ec46f0e0e1c5418186f880e71c74384871b0df60c0c370404f85e60afc2ef40338e3200cc393846f0e3e14fc023c13d002900ce01787190066155424f804509361c7c28d84730dae011c32881b1035e161c2298685026213dc38882bf05760f043438361071a1bd2023c1b10b0e0d7c3ab84530bc2037408740338e4a07840d881af0d8a1a140b18033007e04c4056871f09ae130463e403383c21b140d7868502c600bc38c8077028a00d42e686e700661c7c08484668067011c1cf8032808f336c2288c9c80670b6438c86f504e6098c66c8451193500be019802f008e012438f40478066011c226804f08de01243938201049e145a027c0490e3100ce0178047006600a4228803b83ba1c7a014c02909aa135c3b1851d0f160d4a014c13f14e60bfc50e8a4914da00a403e8a79089a1c6c24c849d094a128c28e86810dc21e2c03980410076013c5374073949201cc0518a3280b30e9c13840338a1e144c09f878b043600cc3b186af0e361b04228822714dd00ce051813f090a135c019805900fa114435682270d7d01f6536848914f1016653e8489153d00ce09f8a9b147a29cc04f81df0d5900be0e0802f0a2614fc3c5402f806603d40178099010e00cc07a802f0132170c2348059038100ce0e08033022a0f32019c1c1028e00cc3068557008e0c7c184856b0aca0f141e9853d031a065c03e8333035217e423384630dae14740f3846c832f065c28e878b043e01240d787190dea1b9c39286c50d0a098c0b18a7e832f11a429081eb046206bc11687a5007e1c6437a86e70e421c920a3c3cf07960456288851b0a3e11a402cc13d0f1500ce30685af04e500be225804700b200bc07a860d076e28f412982ff14360d1414080330c0a09cc4cd8631147503d6017804707e610f429e80ed01ea0ea420482710bf21b5a07ac719028e0452076c34107460e02017c1c1008e14f41b9836d01ea0fcc21e83f50e321c140768147022a0d1c1ae819104de38641dc82871ae6065c510802f14c1065e1ce861b1bbe09ec548414782f61c9c23e86d7064a0b1208ac6f50e32011c13986e70586098c36b8297154d03b62b583d907ae0634076872481eb18342ec8013006615941398d9b05861bd438886e70dae0cbc12f4059838201645258a83146a2a1c1dd811480b301640e085910382011c07a8115814614fc0f481ef08ce1cb4010851b079a369438240f584a60bfc22582810c16373405181db03de045452483bb14ed01662258047145e290c51e83bb060a094c07a81970316291c51b846b148628f451783bb14360b6416e82df147e28ec273805904de051c38240f5947a094c51780f5060a0eec50d844b014228fc0e382d705a60b6416f8059081628ea0e3c3050cae184202cc537147a286c16c82df147609bc13981c700b20cca050c02900c2028221ec18f07e510562b185650b0215fc0d4831f1092028c04341c1807207021a9c21d0c1d0706160853f03810b0610e80370356015c2b18184838304f4234851d03e500e6100821d0071051e03e83c881db1bd438c86e704e6098c1668aa280fb0f3c30683d3066609cc1604047808e1e94547807d0ad60634076872480fb0d4c1e5870514a201f429e8415043e14740e084690286051c5338181007d0d4e288851b0a3e11a40f38a5115022a6410d835283cf079c3c544158d8a02f4315866c86a7084436240ed95022aac2448ab50e3201f40d4817b01da1b9c20586d704c22a82023c353082a083402344158e3211cc23786d70e4e03b403e440b8dce09cc1cfc2cd0c1a1c12076c32b02f60b1407682c080fb1c64205807d063e0fcc1e9860d0dce09cc37a8263154101f6528807d0e0a0d141e6404794a2))) (q (ReplayFast.packedGroup 6 0xdc0c5849f015a08040ae804f0069062e0d8804d02f206bc0988453006a08040ae4179809a043404781b1094e00242c2817b08a613bc26b86b10d45045e1c985a4817f0ce447f407d80061af423d86c2809b04740df811d00ee035c08f875703f600e400180bf021e023402683f300fa127c2548273022e062c0bc86e90dfe1c8436d418b8dd61c2c39086dc82f3000c1f380ef08ca175208bc6490e0e031e1cc80ee80fb04743ab80bf021e023406b80790072000c08b847b0c9e1c0438686210de5013608e8757017e043c046807701ae01f403c81fb0a5200e400180c7009a178411e85870b3a04f408b812f88e211ec38e41178c921be438386210dd901362ad800b0342012c01a81451c42013415c84f6818f178c06340d78ef2047205fc11d0eae01f403b807903f608b40868091017e045c3bc811f01ad045e11c81410b39035e2c4810d007203f4123822101ae127c08b83fb027a04bc38a85990e2504be001847f08e21b4208bc4a9093e157419583ab05a204d425a841b04b610e437c87150c4a1b7a06bc00301ae11ec37c86bd01aa199206bc6c30e02035433540bf8b1217840058239034200d40a2804b08a6013203ec0dd021e0f5c0484039822e004c087402f846200ca003c2350071000e003800300fa1c440178705017e035c08b810e81af194430686f5071a018c06f80d701fe19b2031c60d00c6024206bc0df171e020433640bf86ce0dac1e6406387aa038a017c02f00fa000c3888063035e1c9c0d5830d02be1804392406380fa062c336802f076e19440018711017e16cc031821d046a0fcc344406380fa000c3888651031619b405f869d0d8a06dc16486f507be039403c81cb00fa1b1400187110ca2062c336802f017e1a74342803f0012018c39240bf845a02fa017c07d031619b432880030e22063401780d7017f00dc3ab8079011a188437a402f80fa062c33685b300fa000c0c5818d0d8a1a7433687110ca2070405f819f03561a140b18179059200fc37a83df036200bc39386e706660b3418b8cde817f01f40c5866d00060634362869d036e02fc037818101ca047c09740bf838201f400180fd0d3a0edc1f9807d00060634362868502c606dc05f87110ca218cc1f38597080610046718b2f198208a403082dd05ee137c1cb85c4838301f40c58003031a0edc388872500120fcc1f381c7061a070401f81311639071e3628239035600fc0988c790422324a0e0c72500120c3401f813118f21704643418d8e22078410e86b3044209b20c5c3b700fa19440018711019603fc08783f307ce2c4460680d1017a2e44362822d011d05f60d6813082b309a409a413384ce0bba07ac0c1079a15ac28d849a8183155c301407d800e1e940608284802b05d40b98b988007063c001801501ea1a140bd86e7008a1c94315866d008204cc362816315de02f403e413382f61b9c315866d00820114392822d00261c14166813302af023c05441338d3a19b437a809501122b5a07ac1af002b000c07a8685002a179c39381330e4a12e42b584af09621c643738dcb0f260b343ca8704826712940c640f5802a078436287270006001c07a862b0cda1c9c24281630972134c6128b33017a03443828ba90c1a024207ac72500121c6423e82830dad01f60098704802b000c00a83bf096a1acc29988550065005639287270d6600cc110854880071c7c00186b30a6a0054393846f0e3200243928033005308841834015800e00541424025893e06c42294003804a001c38f828504ea00a40bd86e7035e1a1403e848500121d8c24f84990e3200fc20d8453096a14c40cf845b02fa10e409982df000501f60d7868500261c140bd86e70e3e1c94166807d0d8a058c3dc404f86562482014c02500261c1438f872708de1c64004872509a212dc2988029010e1a12014c4210d3a00a403e86c4805306dc0b185fd0706339a012c71f000e0a143bc871908de1c9c00ac1b10656114c1d5849f09ad001e0148007004a005407a804f004a03d40fe80150e3e1de438c846f0e4e145c11085990e4a1ec425a8db8809f07f43d488f111ea158c2b2858109aa0c7c24c83c9009e109c2ef40f5823a0092015c57f015d00560128029000e00ac1058537002a11b409e8414805700a4015802501ea0476116811c81eb08b436281fd037e04f41e1872d02b60564342842d033e047c0bc8724804b00a40158025031603d429f813d02ae119c0d8802081eb00a40c58025040200ac0e081b102ba04c400480f48383166c38f818b0d0a00940f086c50e4e11bc38c80090e4a065e21084b70bd9062e01280290b36080401581ab035e168c0ad87270e3204f4237871e82af14fc09e848b02ad051e007812583521262012c59b0d3a1acc328802509b619b2012c0cb0052166c35980a3005600cc2d982350472056c09f844b024a331c6758b43031605cc0124125805200ac0ae811f0b3604945f285f115c5049634e8651036a029c0e5411585361a9a084c3a7013502160428b6a813f2c045fe80d116fd005629b8da5002900be256809e805300a4024802e813f177c13382f481331ae40b186fe80a7058c35c82cd0d6900be017809f0b461a1400487250052078410086c502c629ec017809f0b461a14004872500520784362816300a61c7c04c81450212134439384b7198a) (q (ReplayFast.packedGroup 6 0x19fa029c22d0072014c02f804100c218f436082cd1616249c07f804d0d75018601c80bd02c61eec574864d01fe01340ef405f8d6a058c3714053845a014c35a8641017a256c5ff80ff009a1b72029c04116562bbc16680bd0d81013e11686450cc21b6c33e804101322c0c48e80ff0dee01362c283d70bc100ee0048001002600e4048802d045a03e401d86610cfa02642fb403b8072004c0008091005a08b401d86350cb219743348653059a058c5d38c4d014a2f6c66481fd014500ee11680390bee082c0f5803b0de21b8c36086830102010405e8ac6807708b40298178805b1a4432a868d0d320b341054001802600e4001854302f612a400086390caa023c349839900be00b434a8117076a0c9c099402d82f6004c349800308fe1a2c09c868f0c3a18a2000c4a902f6000c02682f305de0f7412d80910332099c00081e7000611c4102804501e2153408f81d7037e0472000c04d05de05ec25482f307ba0664133809105b2136401c8003009e191433086f70dd21be407f808100be082c2388b8d15920acc15e806100762894000802c809f0bbc133828709520bcc1ee809104b608b40bd82d900721364027805f0bee082c159803b05fe094c13d86051c12266c30b82d50142191c375831d01020762050c0390006169432186b70dda36b407f888b017a059423883e901422ba20ccc09104b600e400185430b7e0ed402f8661009f169432f404d800605ec193804f0b7e0c2c026863f1116196a026c00302f60c9c02785bf061600e42a1847908fe0134332888b0c910136254817b022e02441da805f009a199a02fc5a100bd013e00186cd08f211fc3848707009b04b406140138026071401c8003009e183402680cb011e082c0cc81eb0952045c09c864908fe18fa0ccc04d00fe000c009804f038a032c04780390416066448941df80061c2c00480450e0e11c438441998c1a000c0cc81eb073202a437b81df059a1b720efc003041e077c238870b008a1c22107c009090e0f5c38541eb8006191432082cd0c9a00240f5420b85da009c60380d315f506661ee8486809b013c0e28039000601342d9808f0c6a0e640548662809b004c01c80030332013406f8d61120e047c06186668333004c01c819901be013603c804c8333000c33289011ac2194c08f8126809f071404981990072037c30e8003009e079c0e481b7036a23cc35b81e10d49081632583930ddd07ae324804508e2192a0eccb8d16f2033c56c4199809e000c01c8013038a024c00480df0c3a03c40cc86350726197a078c0f10de1066601385f70012122445281cd023e030c26b404f800600e4027402785da2dda009c0390006004c013804f838a024c06f861d1225009e01c8003004e120423a80130332013c48981d900fe16841d2863e83b3196c333826903b215ac09a41e984d20bec30c41998026000c013847b00721924489807900fe037c33240138006009c23a848108f6071401c81990126037c30e81e7002618fc32584290a7a0a0c0e48469036a04f431d401380120e4c1cc86ef0d92197c37886eb0852214c00981070db21ba433d8041047d079e32483930dd90666001802708f60714027808f033219241cc81df81521c1a0ccc387090e0f5c0f885be822f0f74440404f838a00e42d94027838a00e4001864f004e013c1cc870d018f16d4054404f8072013403c80df03bd01364898002804f193c01386f28073000c026804f018e040408b864f0072066436a847907361c74214892904b609ac2a286f2807300e402781170e02193c02680c70202000c38b847f0daa040c42e86f2822f013402780c7020200e4001847b090211d408b86490d9e079c08186ec83cf009c0014117833218fc36886cb085224a412d826b022e1b220ccc4ad0266099c19284bd05e90406001869b08f6120423a86950d16214c34b40c7809e013401c8003018e040434d86910d1a11ec24084750d2a1a2c34b800908521a6408382cd0cde043404786550332010430e8ad68383000c380847b0df10406063810d02020704026808f009e000c30e819903be120431f807f0cb5077e327807f0cd506661eb83af0331070602680c7021a023c01c8009000e2dcc5d18bb3038208e410e8baf0422071e35c86b5059a1b020e0cad117662e8c0048bab0b4605cc341867d02f30b3433c4101809a031c086808f009e00e4080864f0e021b94335807f000e2dcc5d98ad107760b745db8d7317690406063810d007203f4001847b0c92199437c807f039203540d9821f0d79031e07e800302f2031c23d86490e0e040436f40c7809e000c32780c70e1905e60438003021e05e410f821d001e1474110849d096a36ea0bcc039009e000c07e803702f21c3423d848108ea1c1c3668709031b0a0c4644179818e193c3228641062e360a080c3990809013e026803901fa000c027810f0226040434986390d220e6413c4113835e087c007851d00390406089819f009e06bc01b85870072000c1008247044205e435d867f1c2a047c0b8810082f3222406386448227013c0d78037007206c410083f3196e33b46138cef166a0eec33e86b902ea3852027c179009a06bc0868131011e06c4027820f043e087428f823502ba00d419581130c3a062e1d787a082272ed45cd8bab174601b4089404f836205e402681af0262) (ReplayFast.packedGroup 6 0x219a156c4d50931045669d8d37055a2a9a03ec11500f90b66309867085af357467484891aa1006e531801b14450b5625c84e085a709ac19642cb82c61ed2164c3131151075604881d480c312ac0308184858b047c0cf420f8852083a0f3c58903cd0b062af80e2857b15740c3406385ee018a15dc33505dd0ad61c380ee8567134c22c42b18002151a14ac3df05290a6629e82830a55077e1d281de81d70a6423a80ea85331e1c2388780852f0e940ce428f8a5e14b441d409381260a3a14ac08d07d50a4e29e8283074a0d0429540bb894e149405d400589620012148c4291255045608a85f915420a7c55640a5812e02920bfc17f116a0e643a44287888a112428d828683c704d41d283d103c50a3e3a7838b0e850a361e7856c85170e941a0813505620df20d3c3a304de069a144c3df07d5048609e8120850f15ac1ae42818972054a026c42d009909b6113826c84f70e8c0d3417987ae0d041d1817880a30f7c02842798dae09d60008db684e716247194267840e04a40d5803502b9097e12f826705ba0b6c5a0426799f60b845a2425f968e343416f8cfc82ef142c0bb42538a5204e2127c12302e9067e258818682bf067c0af40bd817a0104575423f894a15b211ec585119d03e62c382b481a712a400240d18b121322067c4a901f1027e1eb87ac80fb01f455f873f1a8d01f633b807d1565021604f8084819b033406880cf1719033605280cd1619027e04f80d3019a2baa11acc6707fa355a10bc8d711ce239410b88cc800b149c00241bb846a318c1fb81ba846b0fe40dd42319a42115c6534015802a0292114c7cb0fa211bc3e24225867202f46d0834d07f20352107c2850bdd069e1a0830e8103083c0d3808100fe1fea107c74b0e52022439b420b836e187a0ffcb930e062f420fec8df071a23120bbc17703f901f6149807c809b149c0264113894e10aa018c62b02250046008803083e30e940f841a58942069207dc5290595028607d80a105320a441458aa481f703ec0ff82a5053a2ab20ffcd3105562a8207dc0fb1a6507f600781fb896224220f5c58703620ad20f4c3df0269050e29b85f30286122a0f3c3db1b31077e141853d06820dea0ecc4bf09c1075e29285b682f305e418740fb81f6350a02cc0590e5507460e888ed098223ba0e8c4b9097e23aa0e0c5890bc10666207832e82f31ccc2094177894624220bac939086d05c626a817109ad03a613380e882e7162418c41718b0a04e206cc0d908ee05c423f847911c105c623b88e7086211dc1d94153862e138209cc55505f104ce67c8ccf042230ca097c1bf00ee07ec71a8246822f07440ff40df81be2cf458f81711661041e2b1824682032f9c5da80a7152503ee05082a1155d03de1a080f681f3161c2f040f18a1e144407d40e1894612c400740df81be330c0ba8c8881bf05dc0b98c7a81b3153c2b7879d1129035e22e84610a4103061eb8362814b000456e40a181422a9c14a8d3681430a241478aba809f03841a18735009d02660488da881270e4c1cc88ae8087010c2f440718a820dfa031c2db00c6122430a899b05a9018e16d832080c305f40c3405f81820fca02cc49f00b215fc27684cb096a0f8c48286d080b3127c2bf84f700c2018c02c857f00c2017c03885f900fa34e41478abe80fb0a5435440718afe127c27b806100be054c0388d1905123402038c28d052633f2031c7391af901861b583771b35017e000805f0a462acc35380598012016202fc001093e15fc27b81531a11013e1ca86ea809b0d044884039827a056a016c0770239009e098817d0bfd004e020808901b5000e0d685a28003000c01c80130002013c004802d004e0134348869b0d32018c23a80df0d2e195421485f7020e058c337404d805a013c0008039000600ec031807d0e02120423a86cb0df617cc497822504d20242013c02d0072009c116804d0d71009e016804f0012000400980390d221a64306806309d2187432a80270bee122426988a4805b0edc02f803b0072037c02780090002004c080802c80bf00040098039000601e402f80610d3619ac071808d07b61bcc314870c80c3017c02780130072000c240847500c20244049822501c60f6c03e85f308921bbc0e8807080fb04b4027406180c2195434b868b044a17ea030c08d0cb6199c0968269125d017e02780cb01ae023a029c4ad022d013e0008003009e017c029847f08f61b5408e80478a7e0a0c0234053800201840e0805f0072000c03e866501be01e4046805303ce16a203ec05f00fa01e401d407d8132000c000805f045a01f438b8061038202f424086cf0c92036406a80ff0e0e0f5c00d81348133000c00080610382192402981e706e1018602f80390099017e000801300061a6c23d869480a7000c379847b0dd9013e001804f0e2e11d4389404f825e000a000c03906be00e42d98001009e004c31c80030c1a1a3c1c980ee809f00e4000804d80c600ee3ab811c800300e41af803b0002004c01c8003011e1a540168471008a1a5a01dc001002600e4004803b011e00b201dc03b094e00240008039045a03e4027804d0cb21974334865302c60b340298663092613fc0b0405381f2194c0048669045a19640b184a703d200d432d8a83055a0a9c171404d845a00e402986790d0618dc33a82cd017a259460380ff009a)))) (q (q (ReplayFast.packedGroup 6 0x9d428d80c10cda1b1430e801480c700f431580090036023c08d8001040204c4092856b094609d40d483bf093a146c031858b031600fc094871880c712740478009006a09bc19880ab0c3a018a0d4c0ad09a9046e0008201003606ac11c813100861c3c329403d803608042c48057001204c401e811b022a18740478b9b034309d401f414386d6050a02cc4a70afe0162094c219025105fe10f851d0b7505ae091816a82e3048c13b415f8b1214940af416b80361f820afc4ad1acd029e5c68a5f014e2f3a09cc8471755018e2c7806280a3014439240b38166085a066c0cd181203342dc8b78826f1084247412f87ce0ffa096c00109720a04271815f0dcd04a621d8437083a1e7a08ec7b501121d9a042c2f50659005601f8685026202145cb8b6b002a084411c8b9c822f1d9c03f872e822b006c31581568217205c2378810809b013446f82c9112901b62aa823e80cb0bac160858280c72ec45d58ba3176a2ecc5dd806509ba018a032c06d00ca2a4a07dc28f056103e602082cd16b103d60d880ac81db0d040f1406384a2018a071c1df05150376047825c8173149c2aa84a50171034e1198180819f161c09c40bf8036055a016c585005902de25384528167228c46682cd11c9026e1d8809a816309a414340ab8a3609bc1b140a1898a13c204fc0350189026621782d0812709d4328407d81560b84516405d80ba126203bc8c30596213202ec4cd092a0ab202dc4b9118901560b588c480a31a140b186c4809b357c171404788de1d9201dc5550b8d00b62ab828c8037081c028801b0d3e047404c8051040e006c00681b106560eac25a84530ad6162414f858b01f2173426c8529075e18340b88275062a1c9438283010dcd006e01d80510c560474103809900a200b400d812d025200341eb8047000201340e084b304ca0c94177404d8122002a00dc11d040e026402a8051005a081c2c4800d023a01240e7812d0036091c110804700ba0f5c6d583e30516027a023c11d008e003200dc001023e05040a7859d0472347413d804d0036016c324864f07e2192a02dc0b718a9015602883a900190146016812900a21d5c1164051805a01e408e800d009201442e682070192043c04680dd025a09d42ec86f50e0a1c6405f86e680a30004006802d023a011c096807d085e01f40168077001a047402d80470442023402480930142014402a87250a620c1a050c17f1062045a049c00d008e0244046804900f2028203ec02d001a047402d8047011a0124096811f055a15ac251809300fa02c402880550dce0c5c0ec40b187320e2c321409380be024a050c0fb066e08541a686f4812703d415684a3042a1bd43738705056e1c62048c555099a012c0a780c480ef04742a0805b011a0034024802d039e01e4096820703ea07cc0488141028a04f406e8247020e156c03b84d500be126421780fb066e0dd4161825b0142024c1a786f4812708140bf843501250286000839080ef081c016811d0a82073c0f98141048e156c083813d03ea04b42948369055a10ba02dc11d040e026408e802d021e00341a081cf025a081c02d824d0ac6156c2b280fb063e06a40ef8499085d016e1038541012204b4094800d02060e9408f823b00ee0284259805b0162000419983f309a6354416b8d570bea2d6a058c103074a0f8c0ef800100fa0ccc0dd40a1801a040c1d28555009a0ab42b58001063e0ccc03e81bb046901f6384870707e21c3203bc2070002347202ac76111820e3446d405183fa1d92027c5650486038a006c035001a18ac03e800d040e1e5c027804900a1013e03e800d009e015409b819480ab081c006807d0eae013c2c38077023e15043cb827103ba0d7c0dc83b501ba0a140678253065e028436386cf0d921c84369404f80fa1de403e800d040e1e5c03b8049066a047c02783b500aa1b5c36a84f90d9d01461da805080fb099c116405584e20452006c20700aa146400681d280ab04742a08207037e015403e80b103ee04f404c828501d902c62c4824703de0fea03ec11d0a8201542c4807d047204ba03ec11d00aa1624103852901320e8c1eb827b00fa12342b6407d87460f5c0584055840e015403e400d8016105c0d08141001901f610380b3023a01f40ea877904ae161c254810b01a6080c1da822104e207fc14282a084af047403e877904ae09c415d425783aa04743bc81bf00fa0f74168842f0946177a0eac11d0a82081c0ea81b9837e0d7c09e81b883ab047403e877900ee047c000833505de096c13a843b0e3101f608e8049023a081c0ea807c83ff1b5c36688890d9507560ea8284812307cc0a0824480fb04743bc81ff040e075406c875700fa02420dcc73d03e501f608e875706821de40ff832d00fa01dc08f82070c1a0b6c12b83f30371095e1ac82dc83ab1de403b811f037e00040ea804d04ea1c94317871880fb01f412b852283ff06c42c38207021e0932028c051009e108a058c3a1083102ae0ff80b101562d9a08ac29d022a0abc15182a915490a861f086130d420b6214fc49f09ed01362aa804c853b045414f82a5053a2afa14fcaa9055634e208ac115054e0a7c1508ac0854f2aec1538d5485c72254436831711090b863818a44845b08b401b42df85be113c2288d0a85bf328c2268ca885bb346468082e116950b6e435886907e2) (q (ReplayFast.packedGroup 6 0x18c067403b80c600ea060c063046d02fe03185828173018c0fd40b380c605ca057c063058d02b6031856c8157073422f80b6814f0f4c04a407b80f60252050c3e307ce165404a409f872e01c204dc123013324e421c4023896a12fc011409584ea166c382409184c610e2045c46f039d016e02d88c2810b218425c885e80c715a42b085270ace14a4000819305ca02540314073865a346a038c59b04f101ae0db81c91c2a01e408f81970e3e022c2f9405981561a4a02ac0730aae01ac2bf85250622015402c406b80e215fc2538447028601aa039c07100060fca02cc07100b2000c197407180e215fc25388f500e60eb429c80af029a1aac061851b050a0e12039c27f029a35f2038c57f094e13dc47c8d8711ea129c2bf84ef00e2068c106815a80e3129c2bf80730012129c2bf8db280df229c3d781631095008e011871e80c30f7417a405d86de341202ac3d307d9005e03c801680730414183402b8fea1dac0208790804f15640af401f803e009c0648031021d009e34f80550d3e055a00fc02b0b0e00240d88039053e009c6c3801f02a900e601581b10012009c0ae402b835e00ac01c805d0c1e04c407a405d83d635bc3514039805606c401c860e805706bc0d8802b02ba135c1098130805706c401a802b02aa007c15f8920805700ac01a8047028a06bc02e81eb0261017615c84d70351011e13a871e805f0f7c0728005005e0d0402383df000a0f2c051862b0a12087a023c08d06960064023819500c1011e1ac83a307be0064008805d0962011a02ec3a30696006415a804d00021c9416a8726808f0214167403f8142029a010c08f06c5006600282930032008401f82750e3e096c00085bc807f149c023803f07be033c008403f80360e9406e804702fe011c05c801904d2001401f874f0e7618f4136874c807f0064134801b008e02e401083a5000a0d0407d88d70f0603fc4068783119a215c01f80d4808f06bc08a8021003209a4081860d01660064134800501f500fe03c807f00ce1e0a010c3a507c9006600d8018802312940924005810e008400280110016011c00d802700020242008c00500ba004404380210a820d042938111007e0a5401382b2807f149c02e8011010e00142a08341022218340ef80bf07e500f64ef81510189001601e803f000a12c41ee852705e6061417e85df0152104400d85b4807f021c08481a704de0cbc038403d8002027a010c087002201742a083410a4e008421782bd0a41008601e8283007e0a54043854100c2116409e8020807f00f4060803e808f1454090403f87d615ac0c3403d810e004402e81870aba0b44217813d030e12ac01f803d08ce1504010403f80ba021c00881870aba026201ec527068201740088087030e1574168803d01ae10ba01ec3410a82004404381870aba12c4168856b04de0d741b7862301a607e200cc29703d2023a008c03f037e16cc00881bf011d0046008803f06820d8c2b2803c802300fc0df80c7010e026c0df8019008e00fc000826f066616cc04783eb0ad601bc0c3814f029a0504008409b824e04ac0df8060808f040c1ee84b100a602b40c34019807e06fc02e83a5074e0d641aa80e70c1a011c04d8019045602b62ef817d0309006604d87ab007e0d641aa80e70c1a0e1c1d283a700ba011c08f825b065a070c0df80ef009a033400c8128813700fc2b1803c808f096c0c381270962011c13a804d019a1dd400cc77d0f1e00642b9403f810e14640568005013606bc199810900ba00fc1378071835e06ac100818104be047c37286e704461b7a01fc3a50c1a070c1a083f300e207b40f2803e8137146405680050a4e09ec1eb825b0ada075c255826f01c60f8c02e84d30c1a000404d845901be03640e040e387ae038c3e340df8e461b94380833f0e3903662ed850d09721c6a056c5630486061202ec4a5030e017428e801b0012062a02ec55505a20c3425281ad00b9025e1d385651b4d00fe0008133038e344a00fc1490b0e00fc1d5829f028a007c05684d6807f00fc0a283e5012e04340a581af0002037c68e86850cfe0e6431b4097807e043c195803480ab025c000861d177100fe2c3801f1c9e093200fc3e5003e05140a481af0002015200fc1450292052c00d813f03020f9401f8429027600d4269801e807f09d4000803f1919015606f81ba808f0bac196401d808e006c00e808300aa01fc06c807902ce0a24075416781b20a240b3878280ab01540b6816e808f011c3af8759039f11ec38f41c18e3e16f445188cd067e23920ddc2750d0905ae1f3857c81db09ec076405d885a017207cc20100ad020613a8080816f05ac3cd40ab80fe1df2016c58700e9000e25380030a4a00b200cc78d0ef60b343ba40038012129c001823d016e135c061842902820062001c0090156063c0ca800304ea03e20dcc0250fc102ae19484a71b0900460ed8d19152e34745a58ccf01560aac00840f980021a1433687250dce03e438241a985be08c20b5c16b107d029604080a4831716ec098401d85e20072008c593002104a63b48e150edd011e02382090eb9011e238804682370edc1f9410b801a023a060c01b011d02ae0008ca680c724dc49a856c807b08041f740258eda0224416401d8216203200ac03d003607843158009011e046c186806311ea00940bd801d04de) (ReplayFast.packedGroup 6 0x332a00ec01b0682015401081e1011609ec05780d5010a0f74021818d0039010e1ee820100860d940b78072815f00240424055810a002410081e9010a015413d800503c2010c1b2816f00a23342021c201099a0cd41488042814b07740af4099803607240af40858036021204bc1cd013201e403b4085810a0f740e083df000a07840988097037603ac0b381a1017a057204bc097010b0424042409b8376234c0af408b8402007a042c15f000a06ec27d819280ef096c14b81b680db01b4023403180921284018406f838e04ba036c0d502de04da02fc103001a03da024c62b00be006c0f08049032601b4037825b03d206dc0a888e9029901be03781d480db006c049862b03c201b403b803100ae04cc2b5824106a101de0f0801b012601bc036c049032605cc036808311d204a2037c19301360122036c0490326234c0b9405f81c200c202bc69301e604ca027c13b0325012600881ba806300442ac80bf0062051a021c25f02cd004631580490022010c10f821d0a3a08840d78497022a12d40b54043835e03540218011022a013c0f080e4809f052c16680870326107c29980570a060582021c0110086055a008c011096205dc02781848023021c0c9801101aa12e402f83010291017e1f384d9043a087c11081c30af614cc063401189b2004202bc505067200bc06b4049812a017c03d40438b0e02e200ec049090a002c0b78201099a348400d804302be021c0c9801d011603ea021c093090a05bc2668d21008e006c668806f03020cfc02081c102b204d40c9818b04b605c2020c4850302076c03b816301061aec1c688188017005c2c4818f0086012c3158085002a0764005822100ae092c07e804101b5015e00b820103c2091407e810e801707640c7800b0c5602140258093002e015c0f084db0392073427e80b70006034c2bc405783b2063c005801700da007c013c20103c500560c7801b02be063c025802700ae0052013c18f03c2005c0ee4015802e009a005c589019e162400580a5002a05e2052c04b0c56063c04280150036005c052815f0083117c073804102a102160c7801b02be005c3e1845f01c6078406c404b831e1624025801501f208bc110801b02be06bc036c0170f86072404284fd0af1012e0c780430036057c0d780170077117c0e481cd03c603940d984fd023e00e40c1400b831e006c0af818f0086002c01d820100ae06bc1f180170b12012c06a806d080e092c110838e8097005c24280d30c0e15da005c01b031e00ec10083e3001608840258107001702bc00d818f0016010c00b858904e6092c07e81df0bba086a057c18f0076080400d8017015e078c059c13d044e04fa057c18f00360f8c01d8201002e0e3c025cd9f0279002e0bd818f0076080402180b3003604f400b800b004f07340e480b7004e03d2005c0af0096002a059c01b031e057c02bc01708bd012e1ec8589015e01b4269804a8077015c1ec818f0086034400f801b002e1624126803b081a02ca02bc18f0036057c0c7804300ae041e11083e3002e0e3a059c4d302ae023c09c405781a2006c00b858900ae09140cd810701fa02cc0ef810f8f860414087832301c5077e06e802b01b5068e08f801b0f9a096c497819304c6068a021c62b03be08cc11c801b031e0574047804283bf006c0c781de83c703d40e441df802e057c10e81dd8f8603aa0edc12701be082c08241d9831e075200bc18f0036005c0af41d58036057a00bc1d5002e02240ae41d7897e0efc02341d58ee2056a03fc14d00fe05120d4c2010279045e06f8117035103261f180c883a709a416940fb8f8603ea0a7c14d049e053a022c045008d01c614d807083a30c6c03841cf855e01c20e3c38900e102561ea809483830f4404a41bf868a0252086c5570129018e086806280ab01540ca401f8036007a07bc6930142040c038869b0d2606fc07b8387067906fe34d8693020601c418d819308fa128c01184e08373117c0a641b784c201c20d6c15b0b1a057207ac1b7036a03d20d4c0df034f117c07341a3829a048c0a74183830603520cbc24f0325031e13a80c680b709d402d419384ea1c62055c2750155008e13a8022810b09d4042418b84ea08a2035c27500d5016613a805880df09d4037402b84ea00aa0c3c275037102de13a80b6814b09d4052402584ea0092028c27500a1060613a8574825b09d4096417f84ea09f208bc275022d047613a811c82fb09d441e417384ea0962026c275009901de13a807682df09d40e8416d84ea1cc20b3c2750dcd057e13a869c82bb09d4336415b84ea1bd20abc2750e4d055613a889882a309d4413414f84ea1eba0a6c2750fe9052e13a88a8829309d4450414584ea1dd20a1c2750ef9050613a8766827f09d43f1413d84ea1f82099c2750ff504a613a882c824f09d43da412584ea1f42090c2750f81045613a88de822309d441c410f84ea212a082c2750f4d03ee13a886081eb09d440e40ef84ea2132075c2750d89039e13a879a81cb09d442140e384ea1dca06fc2750f21037613a876a81b309d43b640d784ea231206ac2750e49034e13a88410972210a039c275009a01ca067c3d9007503361ec80b281930f1c04a406980d20252063c84310820c0c41340ad8952161c05640af89620f640574065858a3852031c06300c901b6031806c8187))) (q (q (ReplayFast.packedGroup 5 0x48200ac00700360d2c00c80050012002c0cb869303a21a6a004c01b0b0e001418581b1004212a427b400580360074004801509620bac0028118802b007400a8119031200161a5800700f20014055815e802b007400a8019005a096c003834b000a06240c98033087500b600e8009003200b401a8063066900d6030801905d609ec19a402d895200d4062802c80430d2c00381af0326006401081b7029d00761a580070032002400e832d035e064c0a781b70696001c010c19304aa03542de8044803b0d2c0af800704f6096c0548079069605a40c940098012006c1a58007000a346400a801d0042067c1a580070326006400280338126045c091869301ba027c445402f82be06ac01d4021802a064c010802f0c5e0352017c5c9032605d402f4021931e0f7431780d509460304648817501650076003834b009200ba004c00700320d2c0c980091a7206dc0b34009800e00641374007803200d400c834b001a024c01980a904560024026832d0682001c033801d00b2027c0008d54803b28ac5de81cf177d001e1a58021003200cc054822b00120134049832d003a001c01f401d8696006401980a904560024026832d06da0dbc034801d1aae311c1dd8d4c803b01a401b8071003a295201bcd45187a0eec69e40218696024c00c8033015208ac004804d065a34645da802102022a4c05a807100ba345a010c0190069002600c834b006608ac0048093008e07ac0008035033201f2004c033015206440e080090a7a046c1a080050041002600c80330152129c0c8822b00121594197872a806700641a5803700660654279801e8067014c1a5803304f60154046805100f2069400780a48067015401b8043000a0d6421f80730066074c0008589007a01d2019c001007a3464060803280e70d2c00c830b03ce013202ac01902150146095803780320034047813b00a200be0178005006d014601782488087010c023c0050145010e1ab835b0ad600641078440803300141d2801904d203c405180ec80330d2c02380190036010c0c98103074a001400585870362024c08b8051029a1a4c06e802b01fe036c03c819100ee15ac44781bc80a30d2c08181930246014404b807e80a3234c0c9404786820e94033834b0326006400d80790135010e1d2800506820a641d2834b0036011c058811f02be131c021404780360d2c00c8193008e010c03c800500a206841f84051832605fc34d888701c9010e1a58019074a07c40ce819304b6006c0218047083a10e421a817e80870014149402181460dfa00ecab707762af2002c109010a00741358269015e00140058201011607840e9804d00a2) (ReplayFast.packedGroup 4 0x2b40b981928013006c04080090036055c0d7800b0006008409f813301ba1a4c11280a7037e024c02b80c91b59002600d808102ae06bc00d800b0042037401586930012036a010c157035e000c013801f803e055a00ec0830125005e18b833b02a613940b284330b620b9a00ac00f024d004e0ad800f8416024a006c00301d5001e0188011001d000e0ea8005000600c400781c50691000e003800d000612a40664003800e00340f081d5038a005c00181b902a1000e001800500260504093858d01cd004e0c980050246004c28081b5012204a2009c1930246005c0e5400d83aa00142ac81e1000e06b40e2818701b204a4088800d02a202b40538339069a17340b6400d81ce004c004c0ff0125001e00381e101ca00140ea817d08bd001e0ea81c5001a00240ea81cd000e00540ea4009801207540e280d5001a072427e8029092100360028080801306ec00681d5003a002406a401d839a005608f8123009d00360ea800d01aa00140e281870a66005404e401982aa02240a24015896a075a006c1d5000a07140c384b90a660272004c099036613f401c400783aa001408e81e1034d0016000834b003200340af8005023e001c0ba8192800b002c1a5801900120014026830b07ba005425882f2802b0d2c00c80050012002c00a812503a2)) (q (ReplayFast.packedGroup 3 0x40328609000218ac04380cb000e03540c9800909b2024c1058e150dd6016c00b8154800f1e14000c00b02b6003c0008009000e03bc35d81c703a20ffc03783e300f5000600381c5001213640008015023e04ec07480d50126076c020806b00da03bc04181a2802b001c00d4001802a000200dc093084a38540774001832600040ba40158092064c0918015020900260ab81af00160024003801b003a049c0778e15023e048c0898192803b006c00e80208037007c00d81a900160024003801b027e1a4c0ab81af01be0ef413680d5012a030a010c01b02ae002c00480210d2604cc04980570c420d4408680950176) (ReplayFast.packedGroup 2 0x166c00281d50002004c075400183c2001c00080030dd6050c2c681108007000400181e10012002c252800d004a008c29985770142006418b85ad0619003600181e1038a002426c802e8017000c004812d01a9001e025801300190006000801101d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24690 : (runProg 6 (evenMask 217) (s24690,get4 s24690 0) p24690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h94 h96 h107 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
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
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5395,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z6648 u116 116),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7296 u77 77),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3613⟩,⟨⟨Z453,Z5689,Z453,Z453⟩,⟨(R Z1791 u43 43),(R Z6822 u85 85),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2683,Z7513,Z2683,Z2683⟩,(R u69 Z4236 69)⟩,⟨⟨Z773,(R Z5992 u28 28),Z773,Z773⟩,⟨(R u7 Z1992 7),(R Z6932 u70 70),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R (R Z7746 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R u69 Z4640 69)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z6340,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨(R u107 Z2239 107),Z7069,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z3302 126),Z5044⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5452,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1553,(R Z6727 u70 70),Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R (R Z7334 u77 77) u85 85),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3754⟩,⟨⟨(R Z519 u43 43),Z5736,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1831,Z6856,Z1831,Z1831⟩,⟨(R u126 Z2803 126),(R Z7582 u101 101),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R u69 Z4324 69)⟩,⟨⟨Z869,(R (R Z6064 u28 28) u70 70),Z869,Z869⟩,⟨Z2053,(R (R Z6965 u70 70) u101 101),Z2053,Z2053⟩,⟨(R u121 Z2964 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4709⟩,⟨⟨Z1198,Z6436,Z1198,Z1198⟩,⟨Z2268,(R Z7107 u85 85),Z2268,Z2268⟩,Z3357,Z5227⟩⟩,⟨⟨⟨Z267,Z5504,Z267,Z267⟩,⟨(R u96 Z1651 96),Z6760,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2607 u116 116),(R (R Z7384 u77 77) u101 101),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R u69 Z4008 69) u76 76)⟩,⟨⟨Z618,Z5781,Z618,Z618⟩,⟨(R Z1867 u116 116),(R Z6879 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u63 Z2836 63),(R Z7640 u85 85),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R u69 Z4408 69)⟩,⟨⟨(R u84 Z997 84),Z6192,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6993 u28 28) u70 70),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7822 u101 101),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4847 u76 76)⟩,⟨⟨(R u121 Z1268 121),Z6500,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7176 u77 77) u85 85),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3428,Z5296⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5584,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1724,Z6789,Z1724,Z1724⟩,⟨Z2659,(R (R Z7477 u101 101) u116 116),Z2659,Z2659⟩,(R u69 Z4092 69)⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z5854,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z1937,(R (R Z6901 u70 70) u77 77),Z1937,Z1937⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7674 u85 85) u101 101),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R u69 Z4536 69)⟩,⟨⟨Z1028,(R Z6260 u77 77),Z1028,Z1028⟩,⟨Z2186,(R Z7041 u85 85),Z2186,Z2186⟩,(R u126 Z3200 126),(R Z4896 u76 76)⟩,⟨⟨Z1360,(R Z6568 u28 28),Z1360,Z1360⟩,⟨(R u126 Z2394 126),(R Z7242 u101 101),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3503,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5403,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z1433 96),(R Z6664 u101 101),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2485,(R Z7302 u77 77),Z2485,Z2485⟩,Z3647⟩,⟨⟨Z459,Z5695,Z459,Z459⟩,⟨Z1819,(R Z6828 u85 85),Z1819,Z1819⟩,⟨Z2735,(R Z7520 u116 116),Z2735,Z2735⟩,(R u69 Z4260 69)⟩,⟨⟨(R Z783 u32 32),Z6012,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1997 7),(R Z6939 u70 70),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R u69 Z4656 69)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R Z6356 u85 85),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2253,Z7075,Z2253,Z2253⟩,(R u126 (R u96 Z3306 96) 126),Z5049⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5466,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u63 Z1568 63),(R Z6742 u101 101),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2535 121),(R (R Z7347 u77 77) u101 101),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3823⟩,⟨⟨Z550,Z5750,Z550,Z550⟩,⟨Z1835,(R Z6861 u116 116),Z1835,Z1835⟩,⟨(R u126 Z2812 126),(R Z7596 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R u69 Z4344 69)⟩,⟨⟨(R u84 Z901 84),(R Z6084 u70 70),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2070,(R (R Z6974 u70 70) u85 85),Z2070,Z2070⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7783 u101 101),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4749 u76 76)⟩,⟨⟨(R (R Z1207 u20 20) u32 32),(R Z6452 u85 85),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u107 Z2273 107),(R Z7117 u85 85),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3375,Z5251⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5535,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6766 u77 77),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R Z2612 u116 116),(R Z7405 u101 101),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R u69 Z4028 69) u76 76)⟩,⟨⟨(R Z625 u5 5),Z5819,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1874,(R Z6886 u70 70),Z1874,Z1874⟩,⟨Z2848,(R (R (R Z7646 u28 28) u85 85) u101 101),Z2848,Z2848⟩,(R u69 Z4476 69)⟩,⟨⟨(R u84 Z1002 84),(R Z6212 u101 101),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2151,(R (R Z6998 u28 28) u70 70),Z2151,Z2151⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7828 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4865 u76 76)⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6516,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z7186 u77 77) u116 116),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3445,Z5304⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5658,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1752,(R Z6800 u101 101),Z1752,Z1752⟩,⟨(R Z2663 u116 116),(R Z7489 u85 85),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R u69 Z4108 69)⟩,⟨⟨(R u7 Z707 7),Z5863,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1961,(R (R Z6917 u70 70) u77 77),Z1961,Z1961⟩,⟨Z2920,(R (R Z7685 u85 85) u116 116),Z2920,Z2920⟩,(R u69 Z4560 69)⟩,⟨⟨(R Z1046 u5 5),(R Z6280 u77 77),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u107 Z2219 107),(R Z7053 u77 77),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u126 Z3205 126),Z4941⟩,⟨⟨Z1373,(R Z6580 u101 101),Z1373,Z1373⟩,⟨Z2405,(R Z7253 u28 28),Z2405,Z2405⟩,Z3519,Z5355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5410,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1461,(R Z6684 u116 116),Z1461,Z1461⟩,⟨Z2500,(R Z7309 u77 77),Z2500,Z2500⟩,Z3665⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z5702,(R (R (R Z488 u66 66) u73 73) u76 76),(R (R (R Z488 u66 66) u73 73) u76 76)⟩,⟨Z1823,(R (R Z6842 u28 28) u101 101),Z1823,Z1823⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7534,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R u69 Z4284 69)⟩,⟨⟨(R u1 Z814 1),Z6028,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2036,(R Z6943 u70 70),Z2036,Z2036⟩,⟨(R u121 Z2956 121),(R (R Z7756 u28 28) u101 101),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 Z4668 69)⟩,⟨⟨(R u7 Z1139 7),Z6392,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2257,Z7079,Z2257,Z2257⟩,Z3321,Z5206⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5484,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6750,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2560,(R (R Z7359 u28 28) u77 77),Z2560,Z2560⟩,(R u69 Z3914 69)⟩,⟨⟨Z557,Z5769,Z557,Z557⟩,⟨Z1845,Z6866,Z1845,Z1845⟩,⟨(R u126 Z2818 126),(R Z7619 u101 101),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R u69 Z4360 69)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z6122 u85 85),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R (R Z6980 u70 70) u85 85) u116 116),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7798,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4787 u76 76)⟩,⟨⟨(R u96 (R u84 Z1226 84) 96),(R (R Z6470 u85 85) u101 101),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2282,(R Z7129 u28 28),Z2282,Z2282⟩,Z3384,Z5270⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5561,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u1 Z1666 1),(R Z6772 u77 77),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z7438 u101 101),Z2623,Z2623⟩,(R (R u69 Z4044 69) u76 76)⟩,⟨⟨Z657,Z5829,Z657,Z657⟩,⟨Z1888,(R (R Z6891 u28 28) u70 70),Z1888,Z1888⟩,⟨(R (R Z2874 u87 87) u103 103),(R (R Z7651 u28 28) u85 85),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R u69 Z4496 69)⟩,⟨⟨(R u84 Z1010 84),(R Z6228 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7010 u70 70) u101 101),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R Z3121 u116 116),(R (R Z7840 u101 101) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4884 u76 76)⟩,⟨⟨Z1328,Z6532,Z1328,Z1328⟩,⟨(R u126 Z2380 126),(R Z7200 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3470,Z5310⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5665,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6811,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2668,(R Z7503 u85 85),Z2668,Z2668⟩,(R u69 Z4196 69)⟩,⟨⟨(R u7 Z716 7),(R Z5956 u70 70),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1973 u70 70) u101 101),(R (R Z6921 u70 70) u77 77),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R Z2927 u116 116),Z7697,(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R u69 Z4576 69)⟩,⟨⟨Z1077,Z6300,Z1077,Z1077⟩,⟨(R u107 Z2225 107),(R Z7057 u77 77),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u63 Z3229 63),Z4975⟩,⟨⟨Z1386,(R Z6596 u116 116),Z1386,Z1386⟩,⟨(R u107 Z2428 107),(R Z7272 u101 101),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3545,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5423,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6708,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2506,(R (R Z7322 u28 28) u77 77),Z2506,Z2506⟩,Z3696⟩,⟨⟨Z493,Z5715,Z493,Z493⟩,⟨Z1827,Z6849,Z1827,Z1827⟩,⟨(R (R Z2769 u85 85) u101 101),(R (R Z7555 u101 101) u116 116),(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,(R u69 Z4300 69)⟩,⟨⟨(R u1 Z827 1),(R Z6048 u70 70),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2046,(R (R Z6953 u70 70) u101 101),Z2046,Z2046⟩,⟨(R u121 Z2960 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R u69 Z4688 69)⟩,⟨⟨(R u7 Z1146 7),Z6416,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2261,Z7084,Z2261,Z2261⟩,Z3328,Z5218⟩⟩,⟨⟨⟨Z262,Z5492,Z262,Z262⟩,⟨(R u96 Z1640 96),(R Z6754 u28 28),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7371 u77 77) u101 101),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R u69 Z3988 69) u76 76)⟩,⟨⟨Z602,Z5774,Z602,Z602⟩,⟨Z1851,(R Z6870 u101 101),Z1851,Z1851⟩,⟨(R u63 Z2827 63),(R Z7634 u85 85),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R u69 Z4392 69)⟩,⟨⟨(R Z942 u20 20),(R Z6172 u77 77),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2089 57),(R (R Z6986 u70 70) u101 101),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7810 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4803 u76 76)⟩,⟨⟨(R u57 Z1248 57),(R Z6484 u85 85),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,(R (R Z7135 u28 28) u116 116),Z2308,Z2308⟩,Z3390,Z5286⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z5577,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u1 Z1678 1),(R Z6778 u77 77),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2633,(R Z7468 u101 101),Z2633,Z2633⟩,(R u69 Z4068 69)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5844,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1924,(R Z6896 u70 70),Z1924,Z1924⟩,⟨Z2878,(R Z7660 u85 85),Z2878,Z2878⟩,(R u69 Z4516 69)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6244 u77 77),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2177,(R (R (R Z7025 u70 70) u101 101) u116 116),Z2177,Z2177⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7849 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4889 u76 76)⟩,⟨⟨(R Z1340 u94 94),(R (R Z6548 u28 28) u101 101),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2388 126),(R Z7221 u101 101),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3491,Z5319⟩⟩,⟨⟨⟨Z440,Z5683,Z440,Z440⟩,⟨Z1771,Z6817,Z1771,Z1771⟩,⟨Z2674,(R Z7509 u85 85),Z2674,Z2674⟩,(R u69 Z4212 69)⟩,⟨⟨(R u7 Z723 7),Z5976,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1984 7),(R (R Z6925 u70 70) u77 77),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R u69 Z4628 69)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6316,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2233 107),(R Z7063 u77 77),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5031⟩,⟨⟨Z1393,(R Z6632 u101 101),Z1393,Z1393⟩,⟨Z2461,(R (R Z7281 u101 101) u116 116),Z2461,Z2461⟩,Z3606,Z5378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5399,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1427 96),Z6652,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z7297 u28 28) u77 77),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3642⟩,⟨⟨Z456,Z5690,Z456,Z456⟩,⟨(R u107 Z1799 107),(R (R Z6823 u85 85) u101 101),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2691 u20 20),(R Z7516 u101 101),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R u69 Z4240 69)⟩,⟨⟨(R Z779 u32 32),Z5996,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1993 7),(R (R Z6934 u70 70) u85 85),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R (R Z7748 u28 28) u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4641⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R Z6344 u116 116),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u107 Z2240 107),(R Z7070 u85 85),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R u96 Z3303 96) 126),Z5045⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5456,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1564,(R (R Z6729 u70 70) u116 116),Z1564,Z1564⟩,⟨(R u57 Z2521 57),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3756⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),Z5741,(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨Z1832,(R Z6857 u101 101),Z1832,Z1832⟩,⟨(R u126 Z2806 126),(R Z7590 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R u69 Z4328 69)⟩,⟨⟨Z882,(R Z6068 u70 70),Z882,Z882⟩,⟨Z2055,(R (R Z6971 u70 70) u85 85),Z2055,Z2055⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7770 u101 101),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 Z4712 69)⟩,⟨⟨(R (R Z1203 u20 20) u32 32),Z6440,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u107 Z2269 107),(R (R Z7108 u28 28) u85 85),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3359,Z5230⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5506,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1652 96),Z6761,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2608 u116 116),(R (R Z7385 u77 77) u101 101),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R u69 Z4012 69) u76 76)⟩,⟨⟨(R Z620 u5 5),Z5784,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1868 u116 116),Z6880,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2838,(R (R Z7641 u85 85) u116 116),Z2838,Z2838⟩,(R u69 Z4412 69)⟩,⟨⟨(R u84 Z998 84),(R Z6196 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2115 121),(R (R Z6994 u28 28) u70 70),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z7823,Z3071,Z3071⟩,(R Z4862 u76 76)⟩,⟨⟨(R u121 Z1274 121),Z6504,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7178 u28 28) u77 77),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3430,Z5299⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5653,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1729,(R Z6791 u116 116),Z1729,Z1729⟩,⟨(R Z2660 u116 116),(R Z7481 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R u69 Z4096 69)⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z5855,(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z6907 u28 28) u70 70),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7675 u85 85) u101 101),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R u69 Z4540 69)⟩,⟨⟨Z1032,(R Z6268 u77 77),Z1032,Z1032⟩,⟨Z2187,Z7044,Z2187,Z2187⟩,(R u126 Z3201 126),(R Z4898 u76 76)⟩,⟨⟨(R (R Z1365 u28 28) u155 155),Z6572,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2401,Z7244,Z2401,Z2401⟩,Z3505,Z5338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5405,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1435 84),(R (R Z6668 u101 101) u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2487,(R Z7303 u77 77),Z2487,Z2487⟩,Z3649⟩,⟨⟨Z460,Z5696,Z460,Z460⟩,⟨Z1820,(R Z6833 u101 101),Z1820,Z1820⟩,⟨Z2738,(R (R Z7525 u28 28) u101 101),Z2738,Z2738⟩,(R u69 Z4268 69)⟩,⟨⟨(R Z784 u32 32),Z6016,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2030,(R (R Z6940 u70 70) u101 101),Z2030,Z2030⟩,⟨(R u121 Z2953 121),(R Z7753 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R u69 Z4660 69)⟩,⟨⟨(R u7 Z1132 7),Z6368,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,(R Z7076 u101 101),Z2254,Z2254⟩,Z3317,Z5051⟩⟩,⟨⟨⟨Z141,Z5469,Z141,Z141⟩,⟨(R u63 Z1569 63),Z6743,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2538 121),(R (R (R Z7356 u28 28) u77 77) u101 101),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3854⟩,⟨⟨Z551,Z5761,Z551,Z551⟩,⟨Z1836,(R Z6863 u101 101),Z1836,Z1836⟩,⟨(R u126 Z2813 126),(R Z7599 u101 101),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R u69 Z4348 69)⟩,⟨⟨(R u84 Z903 84),(R Z6088 u70 70),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2073,(R (R (R Z6976 u70 70) u85 85) u101 101),Z2073,Z2073⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7784 u101 101),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4769 u76 76)⟩,⟨⟨(R u96 (R u84 Z1219 84) 96),(R (R Z6456 u28 28) u85 85),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u107 Z2274 107),(R Z7118 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3376,Z5260⟩⟩,⟨⟨⟨(R u7 Z303 7),Z5540,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R Z6767 u77 77) u85 85),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2613,(R Z7417 u101 101),Z2613,Z2613⟩,(R (R u69 Z4032 69) u76 76)⟩,⟨⟨Z652,Z5821,Z652,Z652⟩,⟨Z1876,(R Z6887 u70 70),Z1876,Z1876⟩,⟨Z2852,(R (R Z7647 u28 28) u85 85),Z2852,Z2852⟩,(R u69 Z4484 69)⟩,⟨⟨(R u84 Z1004 84),Z6216,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z6999 u28 28) u70 70) u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R Z3118 u116 116),(R Z7833 u101 101),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4866 u76 76)⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6520,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7190 u85 85),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3446,Z5305⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5660,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1755,Z6802,Z1755,Z1755⟩,⟨(R Z2664 u116 116),(R Z7495 u101 101),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R u69 Z4112 69)⟩,⟨⟨(R u7 Z710 7),Z5864,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1962,(R (R Z6918 u70 70) u77 77),Z1962,Z1962⟩,⟨Z2924,(R Z7690 u28 28),Z2924,Z2924⟩,(R u69 Z4564 69)⟩,⟨⟨(R Z1047 u5 5),(R Z6284 u77 77),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u107 Z2220 107),(R Z7054 u77 77),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u126 Z3207 126),Z4950⟩,⟨⟨Z1378,Z6584,Z1378,Z1378⟩,⟨(R u63 Z2411 63),(R Z7256 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3521,Z5356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5412,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1464,Z6688,Z1464,Z1464⟩,⟨Z2501,(R (R Z7310 u28 28) u77 77),Z2501,Z2501⟩,Z3689⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u76 76),Z5703,(R (R (R Z490 u66 66) u73 73) u76 76),(R (R (R Z490 u66 66) u73 73) u76 76)⟩,⟨Z1824,(R Z6843 u28 28),Z1824,Z1824⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7536,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R u69 Z4288 69)⟩,⟨⟨(R u1 Z817 1),(R Z6036 u70 70),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2041,(R (R Z6947 u70 70) u85 85),Z2041,Z2041⟩,⟨(R u121 Z2957 121),(R (R (R Z7757 u28 28) u101 101) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 Z4676 69)⟩,⟨⟨(R u7 Z1141 7),(R Z6404 u85 85),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,(R Z7080 u116 116),Z2258,Z2258⟩,Z3322,Z5212⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5486,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u96 Z1637 96),Z6751,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2576,(R (R (R Z7360 u28 28) u77 77) u116 116),Z2576,Z2576⟩,(R u69 Z3966 69)⟩,⟨⟨Z559,Z5770,Z559,Z559⟩,⟨Z1846,(R Z6867 u116 116),Z1846,Z1846⟩,⟨Z2821,(R Z7620 u101 101),Z2821,Z2821⟩,(R u69 Z4364 69)⟩,⟨⟨Z917,Z6128,Z917,Z917⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6981 u70 70) u85 85),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7799,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4792 u76 76)⟩,⟨⟨Z1235,(R (R Z6472 u85 85) u101 101),Z1235,Z1235⟩,⟨Z2285,(R (R Z7131 u28 28) u101 101),Z2285,Z2285⟩,Z3385,Z5273⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5562,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u1 Z1672 1),(R (R Z6773 u77 77) u101 101),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,(R (R Z7447 u28 28) u101 101),Z2630,Z2630⟩,(R u69 Z4056 69)⟩,⟨⟨Z663,Z5832,Z663,Z663⟩,⟨(R Z1893 u5 5),(R Z6892 u70 70),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z7652 u85 85),(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,(R u69 Z4500 69)⟩,⟨⟨(R u84 Z1013 84),Z6232,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2171,(R (R Z7016 u70 70) u101 101),Z2171,Z2171⟩,⟨(R Z3123 u116 116),(R Z7841 u101 101),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4885 u76 76)⟩,⟨⟨(R Z1336 u94 94),(R Z6536 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2382 126),(R Z7203 u85 85),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3471,Z5315⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5668,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6812 u101 101),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2669,(R Z7505 u85 85),Z2669,Z2669⟩,Z4197⟩,⟨⟨(R u7 Z719 7),Z5964,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1974 u70 70) u101 101),(R (R (R Z6922 u28 28) u70 70) u77 77),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2928,(R Z7699 u101 101),Z2928,Z2928⟩,(R u69 Z4580 69)⟩,⟨⟨Z1079,(R Z6304 u85 85),Z1079,Z1079⟩,⟨(R u107 Z2228 107),(R (R Z7058 u28 28) u77 77),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u63 Z3230 63),Z4977⟩,⟨⟨Z1389,Z6600,Z1389,Z1389⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z7278 u101 101),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3546,Z5370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5427,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6714 u70 70),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2507,(R (R Z7326 u77 77) u101 101),Z2507,Z2507⟩,Z3725⟩,⟨⟨Z514,Z5730,Z514,Z514⟩,⟨Z1828,(R Z6850 u101 101),Z1828,Z1828⟩,⟨(R (R Z2770 u85 85) u101 101),(R Z7570 u85 85),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,(R u69 Z4304 69)⟩,⟨⟨(R u1 Z828 1),(R Z6052 u70 70),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2047,(R Z6955 u70 70),Z2047,Z2047⟩,⟨(R u121 Z2961 121),(R Z7762 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 Z4696 69)⟩,⟨⟨(R u7 Z1148 7),Z6424,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2262,(R Z7085 u28 28),Z2262,Z2262⟩,Z3351,Z5220⟩⟩,⟨⟨⟨Z263,Z5494,Z263,Z263⟩,⟨(R u96 Z1641 96),Z6756,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7377 u77 77) u101 101),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R (R u69 Z3992 69) u76 76)⟩,⟨⟨Z603,Z5776,Z603,Z603⟩,⟨Z1857,Z6874,Z1857,Z1857⟩,⟨Z2828,(R Z7635 u85 85),Z2828,Z2828⟩,(R u69 Z4396 69)⟩,⟨⟨Z943,Z6176,Z943,Z943⟩,⟨(R u57 Z2091 57),(R Z6988 u70 70),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3048 121),(R Z7813 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4807 u76 76)⟩,⟨⟨(R u57 Z1253 57),(R (R Z6488 u85 85) u116 116),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2310,(R Z7136 u28 28),Z2310,Z2310⟩,Z3422,Z5287⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5578,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1712,(R Z6781 u85 85),Z1712,Z1712⟩,⟨(R Z2639 u179 179),(R Z7474 u101 101),(R Z2639 u179 179),(R Z2639 u179 179)⟩,(R u69 Z4076 69)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5845,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1925,(R Z6897 u70 70),Z1925,Z1925⟩,⟨Z2885,(R (R Z7667 u85 85) u101 101),Z2885,Z2885⟩,(R u69 Z4524 69)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z6248 u77 77) u85 85),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2180,(R (R Z7034 u70 70) u116 116),Z2180,Z2180⟩,⟨(R u126 Z3195 126),(R Z7851 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4891 u76 76)⟩,⟨⟨Z1341,(R Z6552 u28 28),Z1341,Z1341⟩,⟨(R u126 Z2390 126),(R (R Z7232 u85 85) u101 101),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3498,Z5320⟩⟩,⟨⟨⟨Z447,Z5684,Z447,Z447⟩,⟨(R Z1787 u43 43),(R (R Z6819 u28 28) u85 85),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2677,(R (R Z7510 u85 85) u116 116),Z2677,Z2677⟩,(R u69 Z4216 69)⟩,⟨⟨(R u7 Z725 7),Z5980,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1986 7),(R (R (R Z6926 u70 70) u77 77) u101 101),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R (R Z7742 u28 28) u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R u69 Z4632 69)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6324,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2236 107),(R Z7064 u77 77),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z5034⟩,⟨⟨(R u96 Z1421 96),Z6636,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2463,(R Z7282 u101 101),Z2463,Z2463⟩,Z3609,Z5380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5400,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1429 84),(R Z6656 u101 101),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7300 u77 77),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3644⟩,⟨⟨Z457,Z5691,Z457,Z457⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z6825 u85 85),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2719,Z7518,Z2719,Z2719⟩,(R u69 Z4248 69)⟩,⟨⟨Z780,Z6004,Z780,Z780⟩,⟨(R u7 Z1995 7),(R (R Z6936 u28 28) u70 70),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7749 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R u69 Z4644 69)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z6348,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨(R u107 Z2241 107),(R Z7072 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3304 126),Z5047⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5457,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1565,Z6733,Z1565,Z1565⟩,⟨(R u57 Z2524 57),(R (R Z7342 u77 77) u85 85),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3800⟩,⟨⟨Z547,Z5745,Z547,Z547⟩,⟨Z1833,Z6858,Z1833,Z1833⟩,⟨(R u126 Z2807 126),(R (R Z7591 u28 28) u101 101),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R u69 Z4332 69)⟩,⟨⟨(R Z885 u20 20),(R Z6076 u70 70),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2067,(R (R (R Z6972 u28 28) u70 70) u85 85),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7776 u101 101),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 Z4716 69)⟩,⟨⟨(R Z1205 u20 20),(R Z6444 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2270 107),(R Z7109 u85 85),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3372,Z5231⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5524,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6762 u116 116),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2610 u116 116),(R (R (R Z7386 u77 77) u101 101) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R u69 Z4020 69) u76 76)⟩,⟨⟨(R Z621 u5 5),Z5786,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1869 u116 116),(R Z6884 u70 70),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u63 Z2839 63),(R Z7642 u85 85),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R u69 Z4416 69)⟩,⟨⟨(R u84 Z999 84),Z6200,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R Z6995 u28 28) u70 70) u101 101),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7824,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R Z4863 u76 76)⟩,⟨⟨Z1288,Z6508,Z1288,Z1288⟩,⟨Z2322,(R (R Z7182 u77 77) u101 101),Z2322,Z2322⟩,Z3441,Z5301⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5656,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1749,(R Z6794 u85 85),Z1749,Z1749⟩,⟨(R Z2661 u116 116),(R Z7484 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R u69 Z4100 69)⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z5858,(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6909 u70 70),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z7676 u85 85) u101 101) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R u69 Z4544 69)⟩,⟨⟨Z1038,(R (R Z6272 u77 77) u101 101),Z1038,Z1038⟩,⟨Z2188,Z7048,Z2188,Z2188⟩,(R u126 Z3202 126),(R Z4901 u76 76)⟩,⟨⟨Z1370,Z6576,Z1370,Z1370⟩,⟨Z2403,(R (R Z7251 u28 28) u101 101),Z2403,Z2403⟩,Z3506,Z5352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5406,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z6672 u101 101),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2489,(R Z7304 u77 77),Z2489,Z2489⟩,Z3651⟩,⟨⟨Z485,Z5699,Z485,Z485⟩,⟨Z1821,Z6835,Z1821,Z1821⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7529 u28 28) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R u69 Z4272 69)⟩,⟨⟨(R u96 Z800 96),Z6020,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z2031,(R Z6941 u70 70),Z2031,Z2031⟩,⟨(R u121 Z2954 121),(R (R Z7754 u28 28) u101 101),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R u69 Z4664 69)⟩,⟨⟨(R u7 Z1135 7),(R Z6380 u101 101),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2255,Z7077,Z2255,Z2255⟩,Z3318,Z5052⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5471,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1574 u32 32),(R Z6746 u116 116),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2544 121),(R (R Z7357 u28 28) u77 77),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3866⟩,⟨⟨Z553,Z5766,Z553,Z553⟩,⟨Z1837,Z6864,Z1837,Z1837⟩,⟨(R u126 Z2815 126),(R Z7612 u101 101),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R u69 Z4352 69)⟩,⟨⟨(R u84 Z905 84),(R Z6092 u70 70),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z2077 u103 103),(R (R Z6978 u70 70) u85 85),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z3020 57),(R (R Z7785 u101 101) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4774 u76 76)⟩,⟨⟨(R u84 Z1221 84),(R Z6460 u85 85),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2276 107),Z7119,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3378,Z5261⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5549,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6768 u77 77),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2619,(R (R Z7428 u85 85) u101 101),Z2619,Z2619⟩,(R (R u69 Z4036 69) u76 76)⟩,⟨⟨Z653,Z5826,Z653,Z653⟩,⟨Z1879,(R Z6888 u70 70),Z1879,Z1879⟩,⟨(R (R Z2872 u103 103) u127 127),(R (R Z7648 u28 28) u85 85),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R u69 Z4488 69)⟩,⟨⟨(R u84 Z1007 84),Z6220,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7001 u70 70),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R Z3119 u116 116),(R (R Z7835 u101 101) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4877 u76 76)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6524,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7196 u101 101),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3447,Z5307⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5661,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6806 u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2665,(R Z7501 u85 85),Z2665,Z2665⟩,(R u69 Z4116 69)⟩,⟨⟨(R u7 Z713 7),Z5866,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1971 u101 101),(R (R Z6919 u70 70) u77 77),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R Z2925 u116 116),(R (R Z7691 u28 28) u101 101),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R u69 Z4568 69)⟩,⟨⟨(R Z1049 u5 5),(R (R Z6288 u77 77) u116 116),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u107 Z2222 107),(R Z7055 u77 77),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 (R Z3210 u94 94) 126),Z4964⟩,⟨⟨Z1379,Z6588,Z1379,Z1379⟩,⟨(R u63 Z2415 63),(R Z7259 u101 101),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3522,Z5359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5413,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6700,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2503,(R (R Z7314 u77 77) u101 101),Z2503,Z2503⟩,Z3690⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z5705,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1825,(R Z6844 u28 28),Z1825,Z1825⟩,⟨Z2746,(R Z7546 u101 101),Z2746,Z2746⟩,(R u69 Z4292 69)⟩,⟨⟨(R u1 Z823 1),(R (R Z6040 u70 70) u77 77),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2042,(R (R Z6949 u28 28) u70 70),Z2042,Z2042⟩,⟨(R u121 Z2958 121),(R (R Z7758 u28 28) u101 101),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R u69 Z4680 69)⟩,⟨⟨(R u7 Z1143 7),Z6408,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2259,Z7081,Z2259,Z2259⟩,Z3323,Z5214⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z5489,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u96 Z1638 96),(R Z6752 u85 85),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7361 u28 28) u77 77),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R u69 Z3976 69) u76 76)⟩,⟨⟨Z561,Z5771,Z561,Z561⟩,⟨Z1848,Z6868,Z1848,Z1848⟩,⟨Z2825,(R Z7622 u101 101),Z2825,Z2825⟩,(R u69 Z4380 69)⟩,⟨⟨(R Z938 u20 20),(R Z6162 u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z6982 u28 28) u70 70),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u57 Z3033 57),(R Z7801 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4796 u76 76)⟩,⟨⟨(R u57 Z1239 57),(R Z6476 u85 85),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2294 u76 76),(R Z7132 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3386,Z5275⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5563,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u1 Z1674 1),(R Z6774 u77 77),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2631,(R (R Z7451 u28 28) u116 116),Z2631,Z2631⟩,(R u69 Z4060 69)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5833,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1894 u5 5),(R Z6894 u70 70),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z7654 u85 85) u101 101),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R u69 Z4504 69)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6236 u77 77),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2173,(R (R Z7022 u70 70) u101 101),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7844 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4886 u76 76)⟩,⟨⟨(R Z1337 u94 94),(R Z6544 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2384 126),(R Z7209 u101 101),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3472,Z5316⟩⟩,⟨⟨⟨(R u1 Z404 1),Z5670,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1765,Z6814,Z1765,Z1765⟩,⟨Z2671,(R (R Z7506 u85 85) u101 101),Z2671,Z2671⟩,(R u69 Z4200 69)⟩,⟨⟨(R u7 Z720 7),(R Z5968 u77 77),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1975 u70 70) u101 101),(R (R Z6923 u70 70) u77 77),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R Z2929 u116 116),(R (R Z7735 u28 28) u101 101),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R u69 Z4584 69)⟩,⟨⟨Z1082,Z6308,Z1082,Z1082⟩,⟨(R u107 Z2230 107),(R Z7061 u77 77),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u63 Z3231 63),Z5010⟩,⟨⟨Z1390,(R Z6608 u101 101),Z1390,Z1390⟩,⟨Z2454,(R Z7279 u101 101),Z2454,Z2454⟩,Z3547,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5429,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R Z6718 u70 70),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R u57 Z2509 57),(R (R Z7332 u77 77) u85 85),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3727⟩,⟨⟨(R Z515 u43 43),Z5733,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1829,Z6852,Z1829,Z1829⟩,⟨(R (R Z2771 u85 85) u101 101),(R (R Z7572 u85 85) u101 101),(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,(R u69 Z4308 69)⟩,⟨⟨(R u1 Z830 1),(R (R Z6056 u70 70) u85 85),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2051,(R Z6956 u70 70),Z2051,Z2051⟩,⟨(R u121 Z2962 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 Z4700 69)⟩,⟨⟨(R u7 Z1149 7),(R Z6428 u101 101),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2263 u43 43),Z7086,(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3353,Z5223⟩⟩,⟨⟨⟨Z264,Z5495,Z264,Z264⟩,⟨(R u96 Z1642 96),(R Z6758 u101 101),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2596,(R Z7378 u77 77),Z2596,Z2596⟩,(R (R u69 Z3996 69) u76 76)⟩,⟨⟨Z609,Z5777,Z609,Z609⟩,⟨Z1859,Z6875,Z1859,Z1859⟩,⟨Z2829,(R (R Z7637 u85 85) u101 101),Z2829,Z2829⟩,(R u69 Z4400 69)⟩,⟨⟨(R u84 Z952 84),Z6184,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2093 57),(R (R Z6990 u70 70) u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7818 u101 101),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4839 u76 76)⟩,⟨⟨(R u57 Z1254 57),(R Z6492 u85 85),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2313,Z7163,Z2313,Z2313⟩,Z3425,Z5290⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5581,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1713,(R Z6787 u101 101),Z1713,Z1713⟩,⟨Z2655,(R Z7475 u101 101),Z2655,Z2655⟩,(R u69 Z4080 69)⟩,⟨⟨Z691,Z5848,Z691,Z691⟩,⟨Z1928,(R (R Z6899 u70 70) u116 116),Z1928,Z1928⟩,⟨Z2888,(R Z7672 u85 85),Z2888,Z2888⟩,(R u69 Z4528 69)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z6252 u77 77),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2183,(R Z7037 u77 77),Z2183,Z2183⟩,⟨(R u126 Z3197 126),(R Z7852 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4892 u76 76)⟩,⟨⟨Z1353,(R Z6560 u28 28),Z1353,Z1353⟩,⟨(R u126 Z2391 126),(R Z7234 u85 85),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3500,Z5323⟩⟩,⟨⟨⟨Z450,Z5685,Z450,Z450⟩,⟨Z1788,(R Z6820 u85 85),Z1788,Z1788⟩,⟨Z2678,(R Z7511 u85 85),Z2678,Z2678⟩,(R u69 Z4224 69)⟩,⟨⟨Z758,(R Z5984 u85 85),Z758,Z758⟩,⟨(R u7 Z1987 7),(R (R Z6927 u70 70) u77 77),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z7743 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4633⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6328 u101 101),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2237 107),(R Z7067 u77 77),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z5040⟩,⟨⟨(R u84 Z1422 84),Z6640,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2472,(R Z7293 u77 77),Z2472,Z2472⟩,Z3610,Z5390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5401,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z6660 u101 101),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2484,(R (R Z7301 u77 77) u101 101),Z2484,Z2484⟩,Z3645⟩,⟨⟨Z458,Z5693,Z458,Z458⟩,⟨Z1818,(R Z6826 u85 85),Z1818,Z1818⟩,⟨Z2731,Z7519,Z2731,Z2731⟩,(R u69 Z4256 69)⟩,⟨⟨(R Z782 u32 32),(R Z6008 u101 101),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u7 Z1996 7),(R Z6937 u70 70),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R Z7750 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R u69 Z4652 69)⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),Z6352,(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨Z2242,Z7073,Z2242,Z2242⟩,(R u126 (R u96 Z3305 96) 126),Z5048⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5462,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u63 Z1566 63),(R Z6738 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2525 57),(R (R Z7343 u28 28) u77 77),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3821⟩,⟨⟨Z548,Z5748,Z548,Z548⟩,⟨Z1834,Z6859,Z1834,Z1834⟩,⟨(R u126 Z2809 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R u69 Z4340 69)⟩,⟨⟨(R Z887 u20 20),(R (R Z6080 u70 70) u101 101),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2068,(R (R Z6973 u70 70) u85 85),Z2068,Z2068⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7782 u101 101),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R u69 Z4724 69)⟩,⟨⟨(R Z1206 u32 32),Z6448,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u107 Z2271 107),(R (R Z7112 u85 85) u101 101),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3373,Z5233⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5534,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6763,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2611,(R (R Z7390 u77 77) u116 116),Z2611,Z2611⟩,(R (R u69 Z4024 69) u76 76)⟩,⟨⟨(R Z623 u5 5),Z5818,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1873,(R (R Z6885 u70 70) u77 77),Z1873,Z1873⟩,⟨(R u63 Z2840 63),(R (R Z7645 u28 28) u85 85),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R u69 Z4472 69)⟩,⟨⟨(R u84 Z1001 84),Z6208,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2136,(R (R Z6996 u28 28) u70 70),Z2136,Z2136⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7825 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4864 u76 76)⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6512 u101 101),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2342 u101 101),(R Z7184 u77 77),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3443,Z5303⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5657,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1750,Z6799,Z1750,Z1750⟩,⟨(R Z2662 u116 116),(R Z7486 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R u69 Z4104 69)⟩,⟨⟨(R (R Z704 u70 70) u94 94),Z5860,(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z6911 u70 70) u101 101),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2914,(R (R Z7677 u85 85) u101 101),Z2914,Z2914⟩,(R u69 Z4548 69)⟩,⟨⟨(R Z1044 u5 5),(R Z6276 u77 77),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u107 Z2217 107),(R Z7051 u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u126 Z3204 126),Z4935⟩,⟨⟨Z1372,(R Z6578 u101 101),Z1372,Z1372⟩,⟨(R u63 Z2404 63),(R Z7252 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3517,Z5353⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5409,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1447,Z6680,Z1447,Z1447⟩,⟨Z2498,(R (R Z7308 u77 77) u85 85),Z2498,Z2498⟩,Z3663⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u76 76),Z5700,(R (R (R Z487 u66 66) u73 73) u76 76),(R (R (R Z487 u66 66) u73 73) u76 76)⟩,⟨Z1822,(R Z6841 u28 28),Z1822,Z1822⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7533 u101 101),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R u69 Z4276 69)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z6024 u116 116),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z2033,(R Z6942 u70 70),Z2033,Z2033⟩,⟨(R u121 Z2955 121),(R (R Z7755 u28 28) u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4665⟩,⟨⟨(R u7 Z1137 7),Z6384,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,Z7078,Z2256,Z2256⟩,Z3319,Z5054⟩⟩,⟨⟨⟨Z163,Z5481,Z163,Z163⟩,⟨(R u96 Z1580 96),(R Z6748 u77 77),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2556 u81 81) u97 97),(R (R Z7358 u28 28) u77 77),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,Z3868⟩,⟨⟨Z555,Z5768,Z555,Z555⟩,⟨Z1838,Z6865,Z1838,Z1838⟩,⟨(R u126 Z2816 126),(R Z7618 u101 101),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R u69 Z4356 69)⟩,⟨⟨Z908,(R (R Z6096 u70 70) u116 116),Z908,Z908⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6979 u70 70) u85 85),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z3022 57),(R Z7792 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4782 u76 76)⟩,⟨⟨(R u96 Z1223 96),(R Z6468 u85 85),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2279,(R Z7128 u28 28),Z2279,Z2279⟩,Z3382,Z5266⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5559,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u1 Z1663 1),(R (R Z6769 u28 28) u77 77),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,(R Z7430 u85 85),Z2620,Z2620⟩,(R (R u69 Z4040 69) u76 76)⟩,⟨⟨Z654,Z5828,Z654,Z654⟩,⟨Z1885,(R (R Z6889 u70 70) u85 85),Z1885,Z1885⟩,⟨(R (R Z2873 u87 87) u127 127),(R (R (R Z7650 u28 28) u85 85) u116 116),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R u69 Z4492 69)⟩,⟨⟨(R u84 Z1008 84),Z6224,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7003 u70 70) u101 101),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3120,(R (R Z7838 u101 101) u116 116),Z3120,Z3120⟩,(R Z4883 u76 76)⟩,⟨⟨Z1322,(R Z6528 u116 116),Z1322,Z1322⟩,⟨(R u126 Z2377 126),Z7197,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3469,Z5308⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5664,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6809,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2667,(R (R Z7502 u28 28) u85 85),Z2667,Z2667⟩,(R u69 Z4192 69)⟩,⟨⟨(R u7 Z714 7),Z5869,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R (R Z6920 u70 70) u77 77) u85 85),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R Z2926 u116 116),(R Z7694 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R u69 Z4572 69)⟩,⟨⟨Z1076,(R Z6292 u77 77),Z1076,Z1076⟩,⟨(R u107 Z2224 107),(R (R Z7056 u77 77) u85 85),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u63 Z3228 63),Z4968⟩,⟨⟨Z1384,Z6592,Z1384,Z1384⟩,⟨(R Z2423 u43 43),Z7261,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3524,Z5361⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5415,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6704 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2504,(R (R Z7320 u77 77) u85 85),Z2504,Z2504⟩,Z3691⟩,⟨⟨(R (R Z492 u66 66) u76 76),Z5710,(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1826,(R (R Z6846 u28 28) u116 116),Z1826,Z1826⟩,⟨(R Z2766 u101 101),(R Z7552 u101 101),(R Z2766 u101 101),(R Z2766 u101 101)⟩,(R u69 Z4296 69)⟩,⟨⟨(R u1 Z825 1),(R Z6044 u70 70),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2044,(R Z6950 u70 70),Z2044,Z2044⟩,⟨(R u121 Z2959 121),(R Z7759 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R u69 Z4684 69)⟩,⟨⟨(R u7 Z1145 7),(R Z6412 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2260,(R Z7083 u85 85),Z2260,Z2260⟩,Z3326,Z5215⟩⟩,⟨⟨⟨Z261,Z5490,Z261,Z261⟩,⟨(R u96 Z1639 96),Z6753,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7364 u77 77) u101 101),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R u69 Z3984 69) u76 76)⟩,⟨⟨Z564,Z5772,Z564,Z564⟩,⟨Z1849,(R Z6869 u101 101),Z1849,Z1849⟩,⟨Z2826,(R (R Z7633 u28 28) u85 85),Z2826,Z2826⟩,(R u69 Z4384 69)⟩,⟨⟨(R Z940 u20 20),(R Z6164 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,(R Z6983 u70 70),Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7808,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4797 u76 76)⟩,⟨⟨(R u57 Z1242 57),(R Z6480 u85 85),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z7134 u28 28),Z2295,Z2295⟩,Z3388,Z5285⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5575,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u1 Z1677 1),(R Z6775 u77 77),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2632,(R Z7455 u101 101),Z2632,Z2632⟩,(R u69 Z4064 69)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5841,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1897 u5 5),(R (R Z6895 u70 70) u101 101),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z7659 u85 85),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,(R u69 Z4508 69)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6240 u77 77),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2175,(R (R Z7023 u70 70) u101 101),Z2175,Z2175⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7846 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4887 u76 76)⟩,⟨⟨(R Z1339 u94 94),(R (R Z6546 u28 28) u101 101),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2386 126),Z7211,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3473,Z5317⟩⟩,⟨⟨⟨(R u1 Z405 1),Z5680,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1766,Z6815,Z1766,Z1766⟩,⟨Z2672,(R Z7508 u85 85),Z2672,Z2672⟩,(R u69 Z4208 69)⟩,⟨⟨(R u7 Z722 7),Z5972,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1981 7),(R (R Z6924 u70 70) u77 77),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2930 u116 116),(R Z7737 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R u69 Z4624 69)⟩,⟨⟨Z1088,(R Z6312 u28 28),Z1088,Z1088⟩,⟨(R u107 Z2232 107),(R (R Z7062 u77 77) u101 101),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z5019⟩,⟨⟨Z1391,(R Z6624 u116 116),Z1391,Z1391⟩,⟨Z2459,(R Z7280 u101 101),Z2459,Z2459⟩,Z3550,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5447,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R Z6725 u70 70) u101 101),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨(R u57 Z2512 57),(R (R (R Z7333 u28 28) u77 77) u85 85),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3732⟩,⟨⟨(R Z518 u43 43),Z5735,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1830,Z6855,Z1830,Z1830⟩,⟨(R u126 Z2800 126),(R Z7577 u85 85),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R u69 Z4316 69)⟩,⟨⟨Z864,(R Z6060 u70 70),Z864,Z864⟩,⟨Z2052,(R (R Z6957 u70 70) u116 116),Z2052,Z2052⟩,⟨(R u121 Z2963 121),(R Z7767 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R u69 Z4704 69)⟩,⟨⟨Z1182,Z6432,Z1182,Z1182⟩,⟨(R Z2264 u43 43),(R Z7095 u85 85),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3355,Z5224⟩⟩,⟨⟨⟨Z266,Z5497,Z266,Z266⟩,⟨(R u96 Z1649 96),Z6759,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2605,(R (R Z7383 u77 77) u101 101),Z2605,Z2605⟩,(R (R u69 Z4004 69) u76 76)⟩,⟨⟨Z615,Z5780,Z615,Z615⟩,⟨Z1862,(R Z6876 u116 116),Z1862,Z1862⟩,⟨(R u63 Z2830 63),(R Z7639 u85 85),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R u69 Z4404 69)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z6188 u85 85),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u57 Z2100 57),(R (R Z6992 u28 28) u70 70),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),(R Z7819 u101 101),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4842 u76 76)⟩,⟨⟨(R u121 Z1265 121),(R Z6496 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7165 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3427,Z5294⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5582,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1723,Z6788,Z1723,Z1723⟩,⟨Z2658,(R Z7476 u101 101),Z2658,Z2658⟩,(R u69 Z4084 69)⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5850,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z1931,(R Z6900 u70 70),Z1931,Z1931⟩,⟨Z2897,(R (R Z7673 u85 85) u101 101),Z2897,Z2897⟩,(R u69 Z4532 69)⟩,⟨⟨Z1025,(R (R Z6256 u28 28) u77 77),Z1025,Z1025⟩,⟨Z2185,Z7038,Z2185,Z2185⟩,(R u126 Z3198 126),(R Z4895 u76 76)⟩,⟨⟨Z1358,(R (R Z6564 u28 28) u116 116),Z1358,Z1358⟩,⟨(R u126 Z2393 126),Z7241,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3501,Z5324⟩⟩,⟨⟨⟨Z452,Z5688,Z452,Z452⟩,⟨(R Z1790 u43 43),(R Z6821 u85 85),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2680,(R Z7512 u28 28),Z2680,Z2680⟩,(R u69 Z4228 69)⟩,⟨⟨Z771,Z5988,Z771,Z771⟩,⟨(R u7 Z1990 7),(R (R Z6928 u70 70) u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z7745 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R u69 Z4636 69)⟩,⟨⟨Z1115,Z6336,Z1115,Z1115⟩,⟨(R u107 Z2238 107),Z7068,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3301 126),Z5042⟩,⟨⟨Z1424,Z6644,Z1424,Z1424⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z7295 u77 77) u85 85),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3611,Z5394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24690 ok24690)
