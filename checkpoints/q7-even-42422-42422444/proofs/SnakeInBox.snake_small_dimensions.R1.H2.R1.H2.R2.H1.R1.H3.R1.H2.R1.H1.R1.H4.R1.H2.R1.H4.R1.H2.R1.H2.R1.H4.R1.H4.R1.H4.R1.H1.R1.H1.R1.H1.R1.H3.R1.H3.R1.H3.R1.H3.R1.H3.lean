import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s40562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 8191102048734865047574) (lf 57349)) (node (lf 2885984291) (lf 128649974415367) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 1144008871808237612) (lf 125908377215173) (lf 125908377215173)) (node (lf 121510733439179) (lf 1103492968507588616) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 9731907717) (lf 3547567) (lf 7674737337554715590692) (lf 9731907717)) (node (lf 1333091880732491784) (lf 1117012563684425818) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 972891882211819656) (lf 1053954470104891444) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15504007331) (lf 16443228222) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940557) (lf 3506539) (lf 972886383511928902) (lf 14026940557)) (node (lf 16174686383) (lf 1035927976698888220) (lf 16174686383) (lf 16174686383)) (node (lf 16040714439) (lf 8412697182392592056374) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332299202606) (lf 6494019600652427411464) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805747849) (lf 125353386082332) (lf 10805747849) (lf 10805747849)) (node (lf 11732696719070564040734) (lf 963864884028997672) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9003002017000365523092) (lf 9150611997831264501844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 91268860657676) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335429) (lf 3277079) (lf 122055857782806) (lf 1335429)) (node (lf 29139809902627) (lf 963870381587218443) (lf 29139809902627) (lf 29139809902627)) (node (lf 47834058006599) (lf 8634031084182186917932) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826911) (lf 1103503963892465676) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3244363) (lf 104464745218086) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1144050653854679160) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 1080981565829988404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 56631493189671) (lf 5903588682303826657288) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14161191059) (lf 3424633) (lf 114361960628286) (lf 14161191059)) (node (lf 3557072917) (lf 963882476215304220) (lf 3557072917) (lf 3557072917)) (node (lf 114912858317001) (lf 8412670170690432434248) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773452463) (lf 1071957875511640072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 139646432673803) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 131948911951912) (lf 140200551833759) (lf 140200551833759)) (node (lf 135804250415303) (lf 8486529212276024311894) (lf 135804250415303) (lf 135804250415303)) (node (lf 25233924214) (lf 8191246158425383026700) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 6493992592248802672672) (lf 4630585349)) (node (lf 125355869642914) (lf 1026930675263766600) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 9371981911925203976236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140202699579599) (lf 1103472078994309146) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 385055) (lf 3359063) (lf 130853024677926) (lf 385055)) (node (lf 96768634421388) (lf 139646432772124) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082829) (lf 1117019159478976564) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108016365720617126) (lf 5903651732698609958920) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14295408787) (lf 9060122635) (lf 8781587036667273412678) (lf 14295408787)) (node (lf 105015642841255) (lf 981902372551442460) (lf 105015642841255) (lf 105015642841255)) (node (lf 5704933443) (lf 9150611991234194735176) (lf 5704933443) (lf 5704933443)) (node (lf 132507124760752) (lf 8781541966586139164680) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214830093) (lf 136348770959400) (lf 2214830093) (lf 2214830093)) (node (lf 14161584323) (lf 1144026463994478632) (lf 14161584323) (lf 14161584323)) (node (lf 1777753) (lf 8634112174264247173210) (lf 1777753) (lf 1777753)) (node (lf 1720444884563509310) (lf 8191075026037589147668) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1105927) (lf 3309873) (lf 118757993938976) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1117009264881107028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101460473106039095304) (lf 1144014369366392884) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 193519952724000) (lf 1103475378334548006) (lf 193519952724000) (lf 193519952724000))) (node (node (lf 1695919) (lf 3490145) (lf 108863462883376) (lf 1695919)) (node (lf 11745452199) (lf 112155286732828) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 8486421108292781178934) (lf 6376005711) (lf 6376005711)) (node (lf 130857655943338) (lf 6125057697579801018376) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14429905047) (lf 100064618266652) (lf 14429905047) (lf 14429905047)) (node (lf 12819194011) (lf 1117018059967332380) (lf 12819194011) (lf 12819194011)) (node (lf 1744981) (lf 8486529206778466173004) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 828747003226963980) (lf 2023603) (lf 2023603))) (node (node (lf 14966595743) (lf 112155286732807) (lf 14966595743) (lf 14966595743)) (node (lf 46734143692805) (lf 1080992560946429992) (lf 46734143692805) (lf 46734143692805)) (node (lf 16711885015) (lf 9372026979807314968678) (lf 16711885015) (lf 16711885015)) (node (lf 3285391) (lf 8191237155624174780436) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548869) (lf 3211535) (lf 999900282413105174) (lf 548869)) (node (lf 3422904355) (lf 131948911951879) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289221) (lf 9150404810258172526636) (lf 117111747289221) (lf 117111747289221)) (node (lf 122610245066907) (lf 1103463281961631756) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 106507) (lf 3293509) (lf 114360215797796) (lf 106507)) (node (lf 11745468587) (lf 1144039658134208519) (lf 11745468587) (lf 11745468587)) (node (lf 99739700883462732043010058) (lf 963886874261880884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876069) (lf 16443277380) (lf 1876069) (lf 1876069))) (node (node (lf 11879587985) (lf 3408241) (lf 13557497930) (lf 11879587985)) (node (lf 16174686353) (lf 1144014369366392860) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 8855473083357955145782) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090799) (lf 7010555456314998652936) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14563844233) (lf 126450682527755) (lf 14563844233) (lf 14563844233)) (node (lf 2089151) (lf 1080958476085461032) (lf 2089151) (lf 2089151)) (node (lf 52232775720983) (lf 9150621005030519259220) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 7674638245168773726220) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597575) (lf 3195163) (lf 7305631313796454940698) (lf 1597575)) (node (lf 29140078370853) (lf 1035927979182309430) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 8043744281021662281772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6376054863) (lf 1103478675661520916) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552868493) (lf 3440973) (lf 7969885243834116915238) (lf 112711552868493)) (node (lf 3288703013) (lf 3489988636) (lf 3288703013) (lf 3288703013)) (node (lf 8634058124478159274122) (lf 1035947767908483124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13208400238163494748198) (lf 7305541231908302716936) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 12013756563) (lf 3539321) (lf 7969885260326791331908) (lf 12013756563)) (node (lf 30239992635415) (lf 1053954470104891420) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912724066449) (lf 9371900862525073948744) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372026984762365821102) (lf 8191210127429340741640) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 120407194820755) (lf 3489988619) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416589985) (lf 963870381587218472) (lf 12416589985) (lf 12416589985)) (node (lf 122609976631447) (lf 8634112172065223917654) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905708437720) (lf 7969930265536739541004) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 8191102054232423186464) (lf 4630683653)) (node (lf 1368103) (lf 1053954470104891403) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9372026947921477763116) (lf 1646665) (lf 1646665)) (node (lf 1144036915530088606) (lf 1103496268653133856) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1187975) (lf 3359067) (lf 108863060230186) (lf 1187975)) (node (lf 4228259887) (lf 918828887084204060) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301381) (lf 1144042956669141044) (lf 121510062301381) (lf 121510062301381)) (node (lf 58830516477995) (lf 84671522357256) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 30238650327059) (lf 136348502523915) (lf 130855172161606) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 1080981565829988380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839151123) (lf 8855491107652069310536) (lf 5839151123) (lf 5839151123)) (node (lf 974931) (lf 114358336749576) (lf 974931) (lf 974931))) (node (node (lf 2214846487) (lf 94567060111404) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 1117009263874179112) (lf 15235342531) (lf 15235342531)) (node (lf 5973401673) (lf 9371999951612480929882) (lf 5973401673) (lf 5973401673)) (node (lf 140204310257855) (lf 91269397528596) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 581639) (lf 3506485) (lf 7453232293481722200100) (lf 581639)) (node (lf 819750800901554310) (lf 981902372551442443) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 981894675969933364) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778806339) (lf 1103500667102363686) (lf 6778806339) (lf 6778806339))) (node (node (lf 2214731789) (lf 3424613) (lf 118759067680816) (lf 2214731789)) (node (lf 16040452263) (lf 125351036878876) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 8412670160794827784246) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574827) (lf 7969732104954111623176) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782210711) (lf 112159246352412) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752076954) (lf 1117019159478976540) (lf 12752076954) (lf 12752076954)) (node (lf 1531272257522515988) (lf 9150666036628746534988) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1108019663920054450) (lf 7674539165976971395084) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12819095703) (lf 116557292929076) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 1144050653250650152) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711885001) (lf 9372063010803357253738) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 8191246162823429537812) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3326223) (lf 107762206408726) (lf 548875)) (node (lf 15235063971) (lf 136347495333899) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 9150485875051465343020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 999920078253867162) (lf 1103472078054785036) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1155211) (lf 3227975) (lf 828759099599880230) (lf 1155211)) (node (lf 15772000427) (lf 1144040758250029158) (lf 15772000427) (lf 15772000427)) (node (lf 129206509478091) (lf 1053958868151468084) (lf 129206509478091) (lf 129206509478091)) (node (lf 195719848296484) (lf 16443326538) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1543675923) (lf 3506545) (lf 999917876880851032) (lf 1543675923)) (node (lf 3691405347) (lf 981894675969933340) (lf 3691405347) (lf 3691405347)) (node (lf 62127843418185) (lf 9150666024534118629430) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735759) (lf 96766150443016) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14564139169) (lf 131948911755275) (lf 14564139169) (lf 14564139169)) (node (lf 17114325167) (lf 109955995041832) (lf 17114325167) (lf 17114325167)) (node (lf 52232641372183) (lf 9371999948313946046548) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 936849886958714892) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335443) (lf 3211553) (lf 12349292570) (lf 1335443)) (node (lf 55528894341157) (lf 1116992772475125814) (lf 55528894341157) (lf 55528894341157)) (node (lf 118210990497987) (lf 9371909854331165917228) (lf 118210990497987) (lf 118210990497987)) (node (lf 8523603999) (lf 1103490770289606676) (lf 8523603999) (lf 8523603999))) (node (node (lf 7527046280383705464964) (lf 3211601) (lf 7969930279830390702118) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 116553870016540) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1144034160575987764) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941383) (lf 828743704423596040) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 46731190509587) (lf 3359103) (lf 8191291225207982391364) (lf 46731190509587)) (node (lf 11437512784544503578646) (lf 963886874261880860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 941365585509941392) (lf 9371909869724328706120) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129856716849) (lf 7674728314962298044424) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888236565) (lf 116553870016519) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752126112) (lf 1144014369366392872) (lf 12752126112) (lf 12752126112)) (node (lf 135804653068439) (lf 9371999949413457674326) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905573990584) (lf 82473304375316) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 891813892027105312) (lf 11074084997)) (node (lf 30239724216359) (lf 963886874261880843) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852103) (lf 954863182198259764) (lf 48933703852103) (lf 48933703852103)) (node (lf 6376071249) (lf 134702523777060) (lf 6376071249) (lf 6376071249))) (node (node (lf 1302667) (lf 3490139) (lf 936849889374634032) (lf 1302667)) (node (lf 7449468971) (lf 1026915279751708700) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989769924) (lf 7527172402059630149686) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1630361895557480490) (lf 6493974564656153624584) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10256777031044682629126) (lf 94560953008135) (lf 118761215164496) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 1035947767908483100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916739) (lf 9372026963314640552008) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 130851011411976) (lf 679987) (lf 679987))) (node (node (lf 4228112411) (lf 1035922481624170540) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1035947767908483112) (lf 1613893) (lf 1613893)) (node (lf 8120901717) (lf 9371981942711529554020) (lf 8120901717) (lf 8120901717)) (node (lf 140204243140798) (lf 96766955749396) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1630343) (lf 3522871) (lf 828759099465662500) (lf 1630343)) (node (lf 8486322024707295297670) (lf 1053959967663112203) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013061) (lf 1080973869248479284) (lf 119311039013061) (lf 119311039013061)) (node (lf 6913024035) (lf 1103489672657010736) (lf 6913024035) (lf 6913024035))) (node (node (lf 3288473609) (lf 3359079) (lf 891820490707484740) (lf 3288473609)) (node (lf 62125695672361) (lf 136347495333916) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448523) (lf 9150539923744552026166) (lf 14027448523) (lf 14027448523)) (node (lf 62129856897103) (lf 7010510420318724866056) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12416376981) (lf 116553869918219) (lf 12416376981) (lf 12416376981)) (node (lf 434205) (lf 1144042956669141020) (lf 434205) (lf 434205)) (node (lf 121510330785989) (lf 9150548947436481200212) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 8781343810401557757964) (lf 2023543) (lf 2023543))) (node (node (lf 1318945) (lf 117657073008692) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 954857684640104492) (lf 117111478853827) (lf 117111478853827)) (node (lf 52232909840411) (lf 1103464381204840456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 114359142055956) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 111060741341206) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 139646432870411) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 7896161321232462676012) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 14832853205) (lf 1103489670241091596) (lf 14832853205) (lf 14832853205))) (node (node (lf 1155085) (lf 3457353) (lf 891813892429758502) (lf 1155085)) (node (lf 15771984035) (lf 1144042956669141003) (lf 15771984035) (lf 15771984035)) (node (lf 120410416439491) (lf 981902372551442484) (lf 120410416439491) (lf 120410416439491)) (node (lf 1099004218327990436) (lf 16443441240) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 82814444134824463330082835) (lf 3506547) (lf 7969876249829001691198) (lf 82814444134824463330082835)) (node (lf 12282388627) (lf 1080973869248479260) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 7896125307828606435400) (lf 7583965257) (lf 7583965257)) (node (lf 131407411994799) (lf 936849886690279432) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 972878685320429716) (lf 136347495137291) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 17114325175) (lf 119852807651368) (lf 17114325175) (lf 17114325175)) (node (lf 119311441748167) (lf 8412697199984778100822) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7969876222341210996748) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3195173) (lf 108861986488346) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 954873081225707592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 9150566939844758159404) (lf 127008023060679) (lf 127008023060679)) (node (lf 140202699612375) (lf 1103489670912180246) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 253969) (lf 3391829) (lf 118758396592166) (lf 253969)) (node (lf 792728653582860428) (lf 126450682626076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495237412451287052) (lf 1117018059967332404) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1108016365720846534) (lf 81372987424776) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10182836931262867980292) (lf 3473791) (lf 130855037943876) (lf 10182836931262867980292)) (node (lf 105015777091751) (lf 1053958868151468060) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080978823225868432) (lf 9371927884122838220872) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 202317723467824) (lf 7674737322161552801800) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1946378261) (lf 126452897726504) (lf 1946378261) (lf 1946378261)) (node (lf 5033746499) (lf 954875276826345512) (lf 5033746499) (lf 5033746499)) (node (lf 9076798002144061571222) (lf 8634103167064992415834) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975227999) (lf 828747003763834900) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 13221601413) (lf 3326251) (lf 7674737335355692335136) (lf 13221601413)) (node (lf 56628540137507) (lf 1035944471588290644) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120437257) (lf 1035927976698888244) (lf 44535120437257) (lf 44535120437257)) (node (lf 193520355442768) (lf 1103496268921569316) (lf 193520355442768) (lf 193520355442768))) (node (node (lf 1433735) (lf 3375457) (lf 7305766433879904206896) (lf 1433735)) (node (lf 11879702699) (lf 1116987273641295900) (lf 11879702699) (lf 11879702699)) (node (lf 990906280989720716) (lf 9371846809433940754486) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131407411765419) (lf 7305631303900850290696) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12282159251) (lf 3489890311) (lf 8781650096957661364312) (lf 12282159251)) (node (lf 16711622839) (lf 1144034160575987740) (lf 16711622839) (lf 16711622839)) (node (lf 14430134419) (lf 9371900864724097204300) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 5682272791614206427148) (lf 2007251) (lf 2007251))) (node (node (lf 6375858207) (lf 100064618266676) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021443) (lf 1117018059967332392) (lf 55531042021443) (lf 55531042021443)) (node (lf 136903762043093) (lf 9372026978707803340900) (lf 136903762043093) (lf 136903762043093)) (node (lf 3187075) (lf 12349243412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205138888510980100) (lf 3244351) (lf 96768029491236) (lf 9740205138888510980100)) (node (lf 26940786647049) (lf 1035947770123173978) (lf 26940786647049) (lf 26940786647049)) (node (lf 972891882211819716) (lf 963882476215304244) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15369789635) (lf 16443113520) (lf 15369789635) (lf 15369789635))) (node (node (lf 5436219409) (lf 3359083) (lf 999906881764573252) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 954863182198259740) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13893198023) (lf 8486466144289054965814) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 7969741112153366380552) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14563942551) (lf 119852807454727) (lf 14563942551) (lf 14563942551)) (node (lf 69823216672815) (lf 94561490010152) (lf 69823216672815) (lf 69823216672815)) (node (lf 121510330671253) (lf 9150566961834990714964) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 828752500785184780) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319071) (lf 125351036878859) (lf 1319071) (lf 1319071)) (node (lf 125908377182403) (lf 1035922479140732972) (lf 125908377182403) (lf 125908377182403)) (node (lf 1558295504352788506) (lf 1103478674856214536) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 87970996813846) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 91269531746326) (lf 90117)) (node (lf 2886000675) (lf 128651921014836) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 7822239236948668891180) (lf 117111478853765) (lf 117111478853765)) (node (lf 121510733439131) (lf 1103500665089097736) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 13490069641) (lf 3178821) (lf 108862657576996) (lf 13490069641)) (node (lf 1400875) (lf 1144034160575987723) (lf 1400875) (lf 1400875)) (node (lf 972891882211803272) (lf 1080976068271767604) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15772442819) (lf 1103490773510832196) (lf 15772442819) (lf 15772442819))) (node (node (lf 10805715081) (lf 3285391) (lf 999907981276201030) (lf 10805715081)) (node (lf 11879686289) (lf 1053942375476805660) (lf 11879686289) (lf 11879686289)) (node (lf 16040845519) (lf 9150566945342316298294) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 7305676339897124077576) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12416458901) (lf 125351036682251) (lf 12416458901) (lf 12416458901)) (node (lf 1564855) (lf 1026915279751708712) (lf 1564855) (lf 1564855)) (node (lf 9003002018649834291348) (lf 9371972926716181774420) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798647) (lf 8781397853597086302220) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597573) (lf 3293463) (lf 130851950936086) (lf 1597573)) (node (lf 55528088969251) (lf 981884783385329718) (lf 55528088969251) (lf 55528088969251)) (node (lf 56630687899719) (lf 8855392013067104190508) (lf 56630687899719) (lf 56630687899719)) (node (lf 6376087639) (lf 16442818572) (lf 6376087639) (lf 6376087639))) (node (node (lf 81000834017453136398098442) (lf 3342667) (lf 7969876236634862157862) (lf 81000834017453136398098442)) (node (lf 3020251173) (lf 1144050653250650123) (lf 3020251173) (lf 3020251173)) (node (lf 8634004080183119200394) (lf 1117010363385823284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61029808136231) (lf 6124949611188743929864) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403111059) (lf 3449251) (lf 8191327250706466537534) (lf 10403111059)) (node (lf 1387137825643986964) (lf 981896874993221660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 132505178595533) (lf 8486457146985404858440) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017742) (lf 7231979435594699227144) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10404098780955983101962) (lf 139647305891868) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819308721) (lf 136347495333928) (lf 12819308721) (lf 12819308721)) (node (lf 119311441649815) (lf 8634103164865969160278) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716307161176) (lf 108861046964236) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 90170691190816) (lf 1409392645)) (node (lf 125355399856260) (lf 1035937874518523976) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486466154191170060422) (lf 8855491092258906521644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140202699579551) (lf 1103490770692259866) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 647215) (lf 3408215) (lf 7305703380186586021930) (lf 647215)) (node (lf 1433647) (lf 94561490010140) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 1144040757645852724) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076870067985174806694) (lf 828747002958528520) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14295408773) (lf 117656804573195) (lf 8191327255104513048646) (lf 14295408773)) (node (lf 100617327796375) (lf 1026938369496236060) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704933395) (lf 8634112164368642523208) (lf 5704933395) (lf 5704933395)) (node (lf 132507124760752) (lf 111059801817096) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1946329101) (lf 139647037456424) (lf 1946329101) (lf 1946329101)) (node (lf 15235326147) (lf 963886874261880872) (lf 15235326147) (lf 15235326147)) (node (lf 5973401685) (lf 9150621008329054142554) (lf 5973401685) (lf 5973401685)) (node (lf 1720444884026638398) (lf 90169885884436) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 73735) (lf 3375413) (lf 122056528871456) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1144030862645379156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039078920) (lf 918844280247222324) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1859683) (lf 1103489671985922086) (lf 1859683) (lf 1859683))) (node (node (lf 7600842271574581133446) (lf 3514795) (lf 111062486171696) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 116553870114844) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 9371864823832450269238) (lf 7449747535) (lf 7449747535)) (node (lf 129207784521898) (lf 6493992579054663139336) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 100615985488019) (lf 109960223064092) (lf 100615985488019) (lf 100615985488019)) (node (lf 12013887643) (lf 1144039658134208540) (lf 12013887643) (lf 12013887643)) (node (lf 46734814781461) (lf 9150611993433217990732) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 7231817308207136849932) (lf 1859795) (lf 1859795))) (node (node (lf 10671579287) (lf 112159246352436) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1117021358502264872) (lf 55531042086981) (lf 55531042086981)) (node (lf 136903762026697) (lf 9372063008604333998182) (lf 136903762026697) (lf 136903762026697)) (node (lf 3318163) (lf 107762072190996) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3244303) (lf 12349259798) (lf 286727)) (node (lf 11208532131) (lf 131948911951883) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 9371765739143089799212) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610245001371) (lf 1103464381473275916) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 221195) (lf 3342661) (lf 118758262374436) (lf 221195)) (node (lf 129204361732267) (lf 1144039658134208523) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 981901273039798324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 195719848542276) (lf 1103496271203270726) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 14027071633) (lf 3441009) (lf 972891881070067792) (lf 14027071633)) (node (lf 1080961229026328720) (lf 918844280247222300) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843434569) (lf 9371981917422762115126) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735783) (lf 7231916385199915925512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14564139157) (lf 128649974218759) (lf 14564139157) (lf 14564139157)) (node (lf 12819292335) (lf 1116987273641295912) (lf 12819292335) (lf 12819292335)) (node (lf 48934106488855) (lf 9371981933915436531796) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 96766418878476) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204363) (lf 3244315) (lf 93468823470106) (lf 1204363)) (node (lf 55528357437477) (lf 1053942375476805639) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821732469624815622) (lf 8486466138791496826924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523604055) (lf 134702523645972) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552835717) (lf 3457357) (lf 8191246172719034187814) (lf 112711552835717)) (node (lf 26941055082509) (lf 100059182333980) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1053962166686400564) (lf 1679437) (lf 1679437)) (node (lf 13208400242012120989734) (lf 7674476113383164837896) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 14161240211) (lf 3187075) (lf 8191246189211708604484) (lf 14161240211)) (node (lf 34638307581975) (lf 1080976068271767580) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178579089) (lf 8043744296414825070664) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762097385646) (lf 104462731952136) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14698143899) (lf 9328558120) (lf 14698143899) (lf 14698143899)) (node (lf 104465954111648) (lf 1026920777309929512) (lf 104465954111648) (lf 104465954111648)) (node (lf 118211661586583) (lf 9371981935014948159574) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708437688) (lf 114358605185036) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 91270202834976) (lf 4630814725)) (node (lf 25841275035683) (lf 1117004866834595916) (lf 25841275035683) (lf 25841275035683)) (node (lf 44535120453701) (lf 9372062976718496792620) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144036915530023070) (lf 1103500666699710496) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1302673) (lf 3391835) (lf 111062083518506) (lf 1302673)) (node (lf 7449485359) (lf 954857684640038940) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 1117024657037197364) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098570) (lf 6051252706886319079432) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 47832446984211) (lf 2684583943) (lf 114362765934666) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 1117010363385823260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586579) (lf 9150639012831959007304) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 118756383326216) (lf 974899) (lf 974899))) (node (node (lf 4228128799) (lf 94561490010123) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1144030862041055272) (lf 14161633475) (lf 14161633475)) (node (lf 8120901719) (lf 9150666044325327929434) (lf 8120901719) (lf 8120901719)) (node (lf 140203773386943) (lf 8781397857995132813332) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1122439) (lf 3359031) (lf 7674593222366639472676) (lf 1122439)) (node (lf 1035923583015338118) (lf 1026938371845161046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013063) (lf 1026930672914726964) (lf 119311039013063) (lf 119311039013063)) (node (lf 6778806307) (lf 16443031590) (lf 6778806307) (lf 6778806307))) (node (node (lf 3288473613) (lf 3457381) (lf 130853695766576) (lf 3288473613)) (node (lf 16040583343) (lf 126450682724380) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 8486457137089800208438) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929871) (lf 90169080578056) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7896026205551422750854) (lf 112155286536203) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11946770586) (lf 1144040757645852700) (lf 11946770586) (lf 11946770586)) (node (lf 1531270608053633044) (lf 9372062994310682837068) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040053) (lf 7969687071156861091852) (lf 2040053) (lf 2040053))) (node (node (lf 14966579351) (lf 116553870114827) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 819749693805723692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117012018962530504) (lf 9372063014101892137072) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3514795) (lf 108861583835156) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3391763) (lf 7674737329858134196246) (lf 286739)) (node (lf 11476983971) (lf 136348770959412) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 9371846803936382615596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 999920078253801626) (lf 1103473177566429196) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1269899) (lf 3260743) (lf 7453277330577507614758) (lf 1269899)) (node (lf 11745452195) (lf 1144040758518464614) (lf 11745452195) (lf 11745452195)) (node (lf 120410282221763) (lf 1080980466318344244) (lf 120410282221763) (lf 120410282221763)) (node (lf 125909316706469) (lf 1103503968455868496) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1812111379) (lf 3359091) (lf 14497022040) (lf 1812111379)) (node (lf 3691405331) (lf 1026930672914726940) (lf 3691405331) (lf 3691405331)) (node (lf 44535388905489) (lf 9372026953419035902006) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 882806691161735176) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14564139145) (lf 131950724382748) (lf 14564139145) (lf 14564139145)) (node (lf 17114325151) (lf 112155286732840) (lf 17114325151) (lf 17114325151)) (node (lf 103367511432038939215151174) (lf 9150666041026793046100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783927) (lf 12349177868) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597587) (lf 3244321) (lf 7305793443383040573466) (lf 1597587)) (node (lf 55528894275589) (lf 1144014369366392839) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007083520195) (lf 8412697176895033917484) (lf 127007083520195) (lf 127007083520195)) (node (lf 69825364451415) (lf 1103500665894404116) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 918828891648401546) (lf 3244369) (lf 8191291208715307974694) (lf 918828891648401546)) (node (lf 97318390292621) (lf 117653515862044) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1035953265466703924) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726941351) (lf 7305577260705321746440) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 46732801122323) (lf 3383707) (lf 114362363281476) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 981901273039798300) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8855378520966094717072) (lf 8412697192288196706376) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 202317723713616) (lf 7969876220142187741192) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 18143888236557) (lf 116557292929064) (lf 18143888236557) (lf 18143888236557)) (node (lf 12349472928) (lf 918844280247222312) (lf 12349472928) (lf 12349472928)) (node (lf 135804116066455) (lf 9150666042126304673878) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007261) (lf 6051225691885624573972) (lf 2007261) (lf 2007261)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 12349341728) (lf 13221568645)) (node (lf 56628003282983) (lf 963886877818667092) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453641) (lf 963870381587218484) (lf 44535120453641) (lf 44535120453641)) (node (lf 6376071201) (lf 1103486373316771876) (lf 6376071201) (lf 6376071201))) (node (node (lf 1433739) (lf 3277151) (lf 972878686393663536) (lf 1433739)) (node (lf 4228243495) (lf 1035922479140667420) (lf 4228243495) (lf 4228243495)) (node (lf 936861435992506508) (lf 7822320307239519846454) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13355938164155175485482) (lf 828750301493461000) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10256777044238822162438) (lf 94567060045852) (lf 122059750096976) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 1053962166686400540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916691) (lf 9372062992111659581512) (lf 14295916691) (lf 14295916691)) (node (lf 1666396739890462770) (lf 6124985642184786214924) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6375596059) (lf 1053936880133685292) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692867) (lf 1053962166686400552) (lf 46734143692867) (lf 46734143692867)) (node (lf 66526426865737) (lf 8855491123045232099428) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203706269886) (lf 891813891221798932) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1122313) (lf 3178813) (lf 7231916400593078714404) (lf 1122313)) (node (lf 26940786663461) (lf 1080981567373705302) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 1117002666804314164) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181459491) (lf 1103490772168654896) (lf 7181459491) (lf 7181459491))) (node (node (lf 5435957257) (lf 3408231) (lf 909834889216999492) (lf 5435957257)) (node (lf 62125695639569) (lf 139646432870428) (lf 62125695639569) (lf 62125695639569)) (node (lf 14027448519) (lf 9371900852629469298742) (lf 14027448519) (lf 14027448519)) (node (lf 62129856897071) (lf 7231871349203642138632) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14563860629) (lf 117656804573212) (lf 14563860629) (lf 14563860629)) (node (lf 368669) (lf 1117024657037197340) (lf 368669) (lf 368669)) (node (lf 121510599237829) (lf 9371909876321398472788) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523817079) (lf 6125039685380314759180) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846493) (lf 119852807651339) (lf 2214846493) (lf 2214846493)) (node (lf 125907571876035) (lf 963864884029063212) (lf 125907571876035) (lf 125907571876035)) (node (lf 1558297154224275530) (lf 1103469878763061256) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 118757188632596) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3162391) (lf 114359276273686) (lf 1106053)) (node (lf 15235113123) (lf 139647305891892) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 8043735273822407524396) (lf 1630279) (lf 1630279)) (node (lf 14832853197) (lf 1103490769752735756) (lf 14832853197) (lf 14832853197))) (node (node (lf 42334217805837) (lf 3490121) (lf 972878685722574886) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 1117024658043895920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 1026938369496236084) (lf 129206509461699) (lf 129206509461699)) (node (lf 134155788124324) (lf 16443490398) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 10134659219) (lf 3252619) (lf 7674737351848366751806) (lf 10134659219)) (node (lf 1466531) (lf 1117002666804314140) (lf 1466531) (lf 1466531)) (node (lf 5436416017) (lf 8412634141893413404744) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485263) (lf 972878683709308936) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 972878684649324680) (lf 136348770959388) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 17114325167) (lf 125351036878888) (lf 17114325167) (lf 17114325167)) (node (lf 119311441748119) (lf 8486484176279750525014) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372063017957162926262) (lf 107761535320076) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 872488965) (lf 3227941) (lf 114359544709146) (lf 872488965)) (node (lf 125905692565667) (lf 963880280480464968) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 9371927868729675431980) (lf 127008023044291) (lf 127008023044291)) (node (lf 122610245099679) (lf 1103490770423824406) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 385041) (lf 3424597) (lf 8781623047872106397734) (lf 385041)) (node (lf 96768634470564) (lf 128649974317084) (lf 96768634470564) (lf 96768634470564)) (node (lf 1495239061920055308) (lf 1144039658134208564) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1108016365720846502) (lf 7305586267904576503816) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 111063962566726) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 1080980466318344220) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 7969885227341442498568) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1946378253) (lf 128649974317063) (lf 1946378253) (lf 1946378253)) (node (lf 6644359235) (lf 1026932871938015272) (lf 6644359235) (lf 6644359235)) (node (lf 9076770979996205891734) (lf 8855464095949909688410) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826438225983) (lf 84672327663636) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 8191246169420499304480) (lf 11074183301)) (node (lf 56628540203047) (lf 1053958868151468043) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 1053942375476805684) (lf 48933166948361) (lf 48933166948361)) (node (lf 193520355442720) (lf 1103500666968145956) (lf 193520355442720) (lf 193520355442720))) (node (node (lf 1695879) (lf 3408225) (lf 104465416306736) (lf 1695879)) (node (lf 11879702695) (lf 1144008871808172060) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 7822338321638029361206) (lf 1695823) (lf 1695823)) (node (lf 129207851638955) (lf 7453205256490795139080) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14429642899) (lf 9060122652) (lf 130856380121176) (lf 14429642899)) (node (lf 2039993) (lf 1035953265466703900) (lf 2039993) (lf 2039993)) (node (lf 14698569923) (lf 8412679180088710447180) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 82472767504396) (lf 2007219) (lf 2007219))) (node (node (lf 10805829787) (lf 109960223064116) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 1144039658134208552) (lf 46734412161093) (lf 46734412161093)) (node (lf 14564384981) (lf 9372063007504822370404) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 1071957876316946452) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605864921497911300) (lf 3277119) (lf 999900283352629284) (lf 79791760605864921497911300)) (node (lf 1333091880732508196) (lf 1053962166686400523) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7969930299079227113608) (lf 981896874993221684) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369789603) (lf 134703463465030) (lf 15369789603) (lf 15369789603))) (node (node (lf 9731940489) (lf 3391851) (lf 13154844740) (lf 9731940489)) (node (lf 11216124826914795094032) (lf 963870381587218460) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14966972619) (lf 8634040096878999814198) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324271) (lf 8191102041038283653128) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12416376969) (lf 119852807454731) (lf 12416376969) (lf 12416376969)) (node (lf 69823216672799) (lf 819749693805658152) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003002018649834406084) (lf 8486529211176512684116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 8191093036038052151308) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319057) (lf 125353654517812) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 1053936877918650412) (lf 117111747322053) (lf 117111747322053)) (node (lf 12765570287405265141786) (lf 1103486371437723656) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 90170020102166) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 93468555034646) (lf 155653)) (node (lf 3422871587) (lf 128649974415371) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 7896026213243641315372) (lf 125907571875973) (lf 125907571875973)) (node (lf 121510733373595) (lf 1103503963624030216) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 900799099506311300) (lf 3195205) (lf 111061680865316) (lf 900799099506311300)) (node (lf 10994466657705893576714) (lf 1053967664244621323) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 1117004865827602484) (lf 1663051) (lf 1663051)) (node (lf 15772442787) (lf 1103496271069052996) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879456905) (lf 3342703) (lf 13289062470) (lf 11879456905)) (node (lf 16174686381) (lf 1080963973643681820) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 8855464076158700388406) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 7453250292487068925960) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14563942549) (lf 125353654517788) (lf 14563942549) (lf 14563942549)) (node (lf 1564847) (lf 1035922479140667432) (lf 1564847) (lf 1564847)) (node (lf 1761367) (lf 8634112170965712289876) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 828759097855049740) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204359) (lf 3326231) (lf 6125039693076896153626) (lf 1204359)) (node (lf 55528357404707) (lf 981884780365135883) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687883331) (lf 9150539918246993887276) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523604059) (lf 1103472078591655956) (lf 8523604059) (lf 8523604059))) (node (node (lf 95117487743109) (lf 3375437) (lf 107763280150566) (lf 95117487743109)) (node (lf 24741897609229) (lf 1144050654123114616) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 1144031961552699444) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13208400242012121219142) (lf 6493884492663606050824) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 12013723795) (lf 3473785) (lf 118760007204926) (lf 12013723795)) (node (lf 1499191) (lf 1026932871938015260) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 8634031099575349706824) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017710) (lf 7305766411889671651336) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85232590831888008332066826) (lf 3489988615) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819308705) (lf 139646432870440) (lf 12819308705) (lf 12819308705)) (node (lf 135804250415255) (lf 9150611998930776129622) (lf 135804250415255) (lf 135804250415255)) (node (lf 25233924184) (lf 8191264172823892541452) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 6494001599448057430048) (lf 2483134469)) (node (lf 1026915284114751620) (lf 1117002667811340360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489772093574) (lf 9150638997438796218412) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1144036915530088654) (lf 16442933274) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 81605370723245044590002182) (lf 3424599) (lf 12349423658) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 819749693805658140) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 1080992560946430004) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 7305604282303086018568) (lf 1925227) (lf 1925227))) (node (node (lf 116558232961156) (lf 126452897726475) (lf 118760544075846) (lf 116558232961156)) (node (lf 105015642742935) (lf 1035945568885194780) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107619411) (lf 8855473093253559795784) (lf 6107619411) (lf 6107619411)) (node (lf 16174940336) (lf 7969930263337716285448) (lf 16174940336) (lf 16174940336))) (node (node (lf 1302559) (lf 139646432772107) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1026937269984591912) (lf 13624729795) (lf 13624729795)) (node (lf 48934106603593) (lf 9371981937213971415130) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388959) (lf 7305658332095684329492) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 188423) (lf 3391797) (lf 130852622024736) (lf 188423)) (node (lf 127005875298467) (lf 1144030862041055243) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614661) (lf 954873077803057204) (lf 114912455614661) (lf 114912455614661)) (node (lf 6913040483) (lf 1103492970520854566) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187857) (lf 3375461) (lf 7969930285327948841008) (lf 1187857)) (node (lf 16040452267) (lf 117653515960348) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 7896161326730020814902) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 828752500516749320) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 109955994845195) (lf 118208171532435) (lf 118208171532435)) (node (lf 12752142506) (lf 1053968763756265500) (lf 12752142506) (lf 12752142506)) (node (lf 48933972254741) (lf 9371972922318135263308) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 7305604284502109274124) (lf 1859763) (lf 1859763))) (node (node (lf 12819095707) (lf 112155286732811) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150469) (lf 1117024657037197352) (lf 55530505150469) (lf 55530505150469)) (node (lf 14564368585) (lf 9150666053121420951658) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 7674737328758622568468) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3260687) (lf 104463671476246) (lf 155659)) (node (lf 11476967587) (lf 131950724382772) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 7822320301741961707564) (lf 125908377182341) (lf 125908377182341)) (node (lf 120410684874907) (lf 1103466580496564236) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 352267) (lf 3162439) (lf 122056797306916) (lf 352267)) (node (lf 11611234467) (lf 1080990363466727526) (lf 11611234467) (lf 11611234467)) (node (lf 99740291233317385788735498) (lf 1026937269984591924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 195719848542244) (lf 1103500669249847366) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 14027202705) (lf 3457393) (lf 999913478834339920) (lf 14027202705)) (node (lf 1466419) (lf 954873077803057180) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 9150639002936354357302) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 7453277314084833198088) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12416458889) (lf 128649974218763) (lf 12416458889) (lf 12416458889)) (node (lf 12819292319) (lf 1144008871808172072) (lf 12819292319) (lf 12819292319)) (node (lf 52232641470535) (lf 8855491114249139077204) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130743) (lf 882806691430170636) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335435) (lf 3277083) (lf 891813891624452122) (lf 1335435)) (node (lf 29139809902597) (lf 1053942375476805643) (lf 29139809902597) (lf 29139809902597)) (node (lf 98531217821735768226848774) (lf 8855401020266358947884) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6376054815) (lf 1103486372243030036) (lf 6376054815) (lf 6376054815))) (node (node (lf 774698310208405636) (lf 3490125) (lf 108862791794726) (lf 774698310208405636)) (node (lf 3288702989) (lf 109955994943516) (lf 3288702989) (lf 3288702989)) (node (lf 44535388921925) (lf 1080983764853276724) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526567) (lf 7969624018563054534664) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 108864805060676) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 1117004865827602460) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132505178546321) (lf 8412679177889687191624) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372022478413690945710) (lf 7305793433487435923464) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14698111123) (lf 109960223064104) (lf 14698111123) (lf 14698111123)) (node (lf 12752191664) (lf 1035927976698888232) (lf 12752191664) (lf 12752191664)) (node (lf 135804653068487) (lf 8855491115348650704982) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531563521802424) (lf 118756651761676) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 9463472261) (lf 3522857) (lf 8781397864592202580000) (lf 9463472261)) (node (lf 30239321546787) (lf 1117004867103031372) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933166964805) (lf 900819985864507444) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144036915261587614) (lf 1103503965234642976) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 1433745) (lf 3440987) (lf 114360618450986) (lf 1433745)) (node (lf 3154468903) (lf 963864884028997660) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301325) (lf 1144046255204073524) (lf 121510062301325) (lf 121510062301325)) (node (lf 1630363545429098538) (lf 6125039683181291503624) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 47832447049751) (lf 9060024348) (lf 118760812511306) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 1144031961552699420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150867) (lf 9371999941716876279880) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 122054918258696) (lf 811091) (lf 811091))) (node (node (lf 6375612447) (lf 94567328546860) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 1053959967663112232) (lf 15235375299) (lf 15235375299)) (node (lf 66526426882121) (lf 9372063002007264231514) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243271902) (lf 8191120062033862934548) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1237127) (lf 3408183) (lf 7969741127546529169444) (lf 1237127)) (node (lf 1035927981061849222) (lf 1026938369496236043) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 1035937872303685684) (lf 114912455614601) (lf 114912455614601)) (node (lf 7181492323) (lf 1103512761730449446) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957261) (lf 3506533) (lf 999903583229689918) (lf 5435957261)) (node (lf 1450033) (lf 128649974415388) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 8634031089679745056822) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929839) (lf 6494001586253917896712) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805764245) (lf 112159514787868) (lf 10805764245) (lf 10805764245)) (node (lf 104465551409306) (lf 1080992560946429980) (lf 104465551409306) (lf 104465551409306)) (node (lf 1531272257522401300) (lf 8412679184486756958292) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007269) (lf 8191048000041778364428) (lf 2007269) (lf 2007269))) (node (node (lf 14966841503) (lf 117656804573236) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115941660810297348) (lf 900814488306352172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1794139) (lf 1103458883646619656) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 7969930269934786052116) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 8191246163922941165590) (lf 548883)) (node (lf 12013854883) (lf 139646432870407) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 8855355984270085161004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 990912328639266970) (lf 1103478675124649996) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1400971) (lf 3293511) (lf 7969786164642314584102) (lf 1400971)) (node (lf 129204361715875) (lf 1117021358502264843) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206375243971) (lf 1117009263874179124) (lf 129206375243971) (lf 129206375243971)) (node (lf 134155788370116) (lf 16443375696) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1812127763) (lf 3391859) (lf 14899675230) (lf 1812127763)) (node (lf 1499315) (lf 1035937872303685660) (lf 1499315) (lf 1499315)) (node (lf 7583965261) (lf 9372062982216054931510) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485287) (lf 891813890416492552) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 828750302433935496) (lf 136347495137287) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819292335) (lf 116553870114856) (lf 12819292335) (lf 12819292335)) (node (lf 103367511432038939215151126) (lf 9372026969911710318676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 104463000387596) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597603) (lf 3277089) (lf 7674737332057157451802) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1144014369970962486) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393167559) (lf 8486484153190006341676) (lf 118211393167559) (lf 118211393167559)) (node (lf 105785658223678075989245982) (lf 1103503964429336596) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 918828891447050372) (lf 3342673) (lf 114360350015526) (lf 918828891447050372)) (node (lf 95119232770189) (lf 119852807553052) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104516) (lf 1053967664244621364) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407143297191) (lf 7674512142180183867400) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801187861) (lf 3408255) (lf 118760409858116) (lf 46732801187861)) (node (lf 11437512784544503480342) (lf 1026937269984591900) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1080978823360118928) (lf 8634058121173113978952) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 202317723713584) (lf 107761266884616) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214830107) (lf 117656804573224) (lf 2214830107) (lf 2214830107)) (node (lf 4765294659) (lf 954873077803057192) (lf 4765294659) (lf 4765294659)) (node (lf 9076798002144061571270) (lf 9372062999808240975958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1999068) (lf 6125012668180596998164) (lf 1999068) (lf 1999068)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 104464342564896) (lf 10000375941)) (node (lf 56628540153895) (lf 981901273039798283) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 981884780365135924) (lf 48933166964745) (lf 48933166964745)) (node (lf 6376005665) (lf 1103489671851704356) (lf 6376005665) (lf 6376005665))) (node (node (lf 1695883) (lf 3318163) (lf 12349472816) (lf 1695883)) (node (lf 7449468967) (lf 1053936877918584860) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989769868) (lf 8043681236124437119030) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407411962059) (lf 7010483398720960593928) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10256777044239291965446) (lf 94560953008139) (lf 130855843250256) (lf 10256777044239291965446)) (node (lf 1515703) (lf 1080983764853276700) (lf 1515703) (lf 1515703)) (node (lf 14698602707) (lf 7896161338824648720460) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 828743704692031500) (lf 2023669) (lf 2023669))) (node (node (lf 4228112407) (lf 1116987274916986924) (lf 4228112407) (lf 4228112407)) (node (lf 55530236715075) (lf 1117012562409111592) (lf 55530236715075) (lf 55530236715075)) (node (lf 8120901705) (lf 9150639028225121796196) (lf 8120901705) (lf 8120901705)) (node (lf 1148553160883421374) (lf 936849887495585812) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 40134925950981) (lf 3162431) (lf 7453277329477995986980) (lf 40134925950981)) (node (lf 22542605918217) (lf 1117010364392734806) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 1144024264971190324) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504023779) (lf 1103496269726875696) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288604689) (lf 3424615) (lf 936856486981271620) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 900819985864507420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966989007) (lf 8043744286519220420662) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574799) (lf 7305658325498614562824) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805764233) (lf 117653515763723) (lf 10805764233) (lf 10805764233)) (node (lf 173726327210012) (lf 1144046255204073500) (lf 173726327210012) (lf 173726327210012)) (node (lf 121510599237781) (lf 8634058127770183745620) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147495) (lf 828750301761896460) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214830097) (lf 119856096297012) (lf 2214830097) (lf 2214830097)) (node (lf 117111747289283) (lf 981879282806980652) (lf 117111747289283) (lf 117111747289283)) (node (lf 1558297154224275482) (lf 1103472077786349576) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 84672461881366) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 8191327228716233981974) (lf 1138821)) (node (lf 8338730055520019054755) (lf 954863185621057590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 8412670155297269645356) (lf 47833655337027) (lf 47833655337027)) (node (lf 14832804045) (lf 1103496267310956556) (lf 14832804045) (lf 14832804045))) (node (node (lf 80999653353768227677749252) (lf 3162443) (lf 999900283486847014) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1117024658312331376) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 1035945568885194804) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892455) (lf 16443621486) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3375481) (lf 108864402407486) (lf 10403094675)) (node (lf 1466515) (lf 1144024264971190300) (lf 1466515) (lf 1466515)) (node (lf 7583965201) (lf 9150503904843137646664) (lf 7583965201) (lf 7583965201)) (node (lf 140203773485231) (lf 999900281473581064) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 972878685320429704) (lf 139646432673799) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 17114325151) (lf 126450682724392) (lf 17114325151) (lf 17114325151)) (node (lf 122610110881991) (lf 8634058128869695373398) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 7674737324360576057356) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 118757591285786) (lf 1409359877)) (node (lf 125905692565637) (lf 981894675969933323) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023109831) (lf 9150611975841031946284) (lf 127008023109831) (lf 127008023109831)) (node (lf 140202699612367) (lf 16442900502) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 647185) (lf 3473749) (lf 122056931524646) (lf 647185)) (node (lf 96768634470540) (lf 131948911853596) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912724082885) (lf 1053968763756265524) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071983720075411622) (lf 8191029983444245594120) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10182981059645083369476) (lf 9059926027) (lf 7969930297422576746566) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 1117009263874179100) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 8634103157169387765832) (lf 5839167571) (lf 5839167571)) (node (lf 16175186128) (lf 8191246156226359771144) (lf 16175186128) (lf 16175186128))) (node (node (lf 18143888187405) (lf 128649974317067) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 1053954470104891432) (lf 13356277955) (lf 13356277955)) (node (lf 9076798002144061472918) (lf 9150612001129799385178) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884563640414) (lf 6125039689778361270292) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 108862389141536) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 1080980467862077524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 1080963973643681844) (lf 48933703852041) (lf 48933703852041)) (node (lf 193520355377184) (lf 1103503965503078436) (lf 193520355377184) (lf 193520355377184))) (node (node (lf 1433759) (lf 3440993) (lf 7453367408067613327408) (lf 1433759)) (node (lf 12819243183) (lf 100059182432284) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 7896125297933001785398) (lf 5436465227) (lf 5436465227)) (node (lf 130857656139978) (lf 8191075019440519381000) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 12282224791) (lf 3489890315) (lf 130856782774366) (lf 12282224791)) (node (lf 12819259563) (lf 1053967664244621340) (lf 12819259563) (lf 12819259563)) (node (lf 14698569875) (lf 9150548943038434689100) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651))) (node (node (lf 10805829783) (lf 109955995041803) (lf 10805829783) (lf 10805829783)) (node (lf 55530505183301) (lf 1053968763756265512) (lf 55530505183301) (lf 55530505183301)) (node (lf 136903762043081) (lf 9150639029324633423974) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227907) (lf 104463537258516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205152082650513412) (lf 3309887) (lf 12349374500) (lf 9740205152082650513412)) (node (lf 1333088032240467976) (lf 1080983766396960858) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 936859236700815496) (lf 1026932871938015284) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15772475619) (lf 134704671424600) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715085) (lf 3441003) (lf 909835988728627270) (lf 10805715085)) (node (lf 11879702701) (lf 981884780365135900) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 9150548930943806783542) (lf 16040714443) (lf 16040714443)) (node (lf 69826438291535) (lf 91268592222216) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14563860617) (lf 119856096296988) (lf 14563860617) (lf 14563860617)) (node (lf 1432179319744348190) (lf 918828887084204072) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 9003002018649834406036) (lf 8634103163766457532500) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800663) (lf 90169349013516) (lf 8523800663) (lf 8523800663))) (node (node (lf 1335331) (lf 126452897726516) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 1080958476085526572) (lf 125907840344261) (lf 125907840344261)) (node (lf 122610379350219) (lf 1103489669972656136) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 7305658333195195957270) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 96767089967126) (lf 286725)) (node (lf 6644097059) (lf 128652189450292) (lf 6644097059) (lf 6644097059)) (node (lf 125908377247941) (lf 8412535047308448284716) (lf 125908377247941) (lf 125908377247941)) (node (lf 122610245066955) (lf 16442785800) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1138699) (lf 3227973) (lf 8191291207615796346916) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1117018061242564708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 1144026463994478644) (lf 58829979623499) (lf 58829979623499)) (node (lf 8634112179769926238370) (lf 1103500669115629636) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14026940553) (lf 3375473) (lf 936859785516154954) (lf 14026940553)) (node (lf 132503030833297) (lf 1116992771199516700) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434573) (lf 9371972910223507357750) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 828759097586614280) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12416360585) (lf 126452897726492) (lf 12416360585) (lf 12416360585)) (node (lf 1564831) (lf 1053936877918584872) (lf 1564831) (lf 1564831)) (node (lf 52232775721031) (lf 8855473099850629562452) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114800375) (lf 7231916387398939181068) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335431) (lf 3162395) (lf 828750302701420570) (lf 1335431)) (node (lf 55528894275619) (lf 1035927978913873974) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 9371900847131911159852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376087583) (lf 1103473178103300116) (lf 6376087583) (lf 6376087583))) (node (node (lf 112709673787525) (lf 3391821) (lf 7674737338654227218470) (lf 112709673787525)) (node (lf 3020251149) (lf 94560953106460) (lf 3020251149) (lf 3020251149)) (node (lf 8634058123378647646346) (lf 1026940568519524404) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13208400242012121219110) (lf 7231754255613330292744) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14161207443) (lf 3506553) (lf 7674737355146901635140) (lf 14161207443)) (node (lf 34638307680279) (lf 1035940071326973980) (lf 34638307680279) (lf 34638307680279)) (node (lf 132505178579145) (lf 9150539933640156676168) (lf 132505178579145) (lf 132505178579145)) (node (lf 8855513644349823500462) (lf 7969849198544423469064) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671579283) (lf 9060122664) (lf 10671579283) (lf 10671579283)) (node (lf 12819243169) (lf 954863182198259752) (lf 12819243169) (lf 12819243169)) (node (lf 122609976631495) (lf 9371972927815693402198) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775325369) (lf 111060070252556) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 7305658338692754096160) (lf 4630618117)) (node (lf 125355869642884) (lf 1144024265575612488) (lf 125355869642884) (lf 125355869642884)) (node (lf 8486466157489704943750) (lf 9150666019036560490540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1004422578034032798) (lf 1103472079396962336) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1187979) (lf 3490135) (lf 7674737340853250474026) (lf 1187979)) (node (lf 3288719399) (lf 900814488306286620) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 1117021358502264884) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076604459) (lf 7453178234893030866952) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1237015) (lf 131950455947275) (lf 122059079008326) (lf 1237015)) (node (lf 135801968320663) (lf 1053959967663112220) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839151171) (lf 9371981927318366765128) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 8191291192222633558024) (lf 974947) (lf 974947))) (node (node (lf 2214846491) (lf 94561490010119) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1053958868151468072) (lf 14161600707) (lf 14161600707)) (node (lf 66526426882133) (lf 8855491117547673960538) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310388927) (lf 8191102047635353419796) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 319495) (lf 3473717) (lf 828753601907441700) (lf 319495)) (node (lf 127005875364007) (lf 981902375571374166) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125765) (lf 963880277192015924) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181475939) (lf 1103496269055787046) (lf 7181475939) (lf 7181475939))) (node (node (lf 1140957193) (lf 3391845) (lf 114361021104176) (lf 1140957193)) (node (lf 12819226791) (lf 119852807651356) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 8043735279319965663286) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 7453223270889304653832) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 118209782145171) (lf 109960491499548) (lf 118209782145171) (lf 118209782145171)) (node (lf 12752142490) (lf 1080990361923141660) (lf 12752142490) (lf 12752142490)) (node (lf 1531272257522516036) (lf 9371999943915899535436) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1728691) (lf 7453178237092054122508) (lf 1728691) (lf 1728691))) (node (node (lf 14966579355) (lf 112159514787892) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 1144046255204073512) (lf 55531042021381) (lf 55531042021381)) (node (lf 16711885013) (lf 9372026982006338224234) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 7969885233938512265236) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 3293455) (lf 7305793441184017317910) (lf 286731)) (node (lf 12013838499) (lf 136348502523956) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 8043681230626878980140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 999920078253867210) (lf 1103469879031496716) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 614411) (lf 3211591) (lf 130852890460196) (lf 614411)) (node (lf 129204227498147) (lf 1117019160485757030) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416455883) (lf 1035944469373550644) (lf 120410416455883) (lf 120410416455883)) (node (lf 1603336999258325028) (lf 16443293766) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1204243) (lf 3482023) (lf 13960151120) (lf 1204243)) (node (lf 3691421747) (lf 963880277192015900) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 9371999931821271629878) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058031) (lf 7969786148149640167432) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14563942537) (lf 128652189450268) (lf 14563942537) (lf 14563942537)) (node (lf 17114325175) (lf 100059182432296) (lf 17114325175) (lf 17114325175)) (node (lf 47834326425623) (lf 9150639019429028773972) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 909828289194442764) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597579) (lf 3178785) (lf 936849887898239002) (lf 1597579)) (node (lf 55528894308389) (lf 1116992772206690358) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 9150548925446248644652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523604047) (lf 1103489670777962516) (lf 8523604047) (lf 8523604047))) (node (node (lf 918813498284261508) (lf 3178833) (lf 111061815083046) (lf 918813498284261508)) (node (lf 3020201997) (lf 112155286634524) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921869) (lf 1117012562409111604) (lf 44535388921869) (lf 44535388921869)) (node (lf 127008828350631) (lf 76974940848136) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 3416479) (lf 7969930296323065118788) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1144026463994478620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1080978823360118984) (lf 9150548940839411433544) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1974385) (lf 7453367386077380771848) (lf 1974385) (lf 1974385))) (node (node (lf 981871590588432522) (lf 112155286634503) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12752191648) (lf 1116992771199516712) (lf 12752191648) (lf 12752191648)) (node (lf 122609976533143) (lf 9150639020528540401750) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521802424) (lf 8781650055176219508748) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 96767761055776) (lf 10000343173)) (node (lf 56627600613411) (lf 963886877550231636) (lf 56627600613411) (lf 56627600613411)) (node (lf 40136939708425) (lf 918834384642424884) (lf 40136939708425) (lf 40136939708425)) (node (lf 9371950412022486253726) (lf 16442982432) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1695889) (lf 3473755) (lf 118758665027626) (lf 1695889)) (node (lf 4228243499) (lf 981879282806915100) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 1144050653250650164) (lf 121509793800333) (lf 121509793800333)) (node (lf 1630363545428901930) (lf 6272613635771236352008) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10256632915856606773254) (lf 2684583947) (lf 130855440597066) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 1026940568519524380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698586323) (lf 9150666034429723279432) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 8781650052977196253192) (lf 811059) (lf 811059))) (node (node (lf 2080595991) (lf 900814488306286599) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1117010363385823272) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 5973385289) (lf 8855473108646722584676) (lf 5973385289) (lf 5973385289)) (node (lf 140204243271870) (lf 93468420816916) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1368199) (lf 3424567) (lf 91270471270436) (lf 1368199)) (node (lf 1035927981531652230) (lf 1035945571099918422) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 1053952271081603124) (lf 119310502125705) (lf 119310502125705)) (node (lf 6913024067) (lf 16443064362) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731785) (lf 3539301) (lf 12752191550) (lf 2214731785)) (node (lf 62125695688745) (lf 131948911951900) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449862223) (lf 8855392018564662329398) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 828753600028393480) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659209) (lf 116557292929052) (lf 10134659209) (lf 10134659209)) (node (lf 434221) (lf 1117021358502264860) (lf 434221) (lf 434221)) (node (lf 119311307530437) (lf 8855401042256591503444) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007253) (lf 84671790792716) (lf 2007253) (lf 2007253))) (node (node (lf 8191210140627843104918) (lf 117653515960331) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342723) (lf 918828887084269612) (lf 112713432342723) (lf 112713432342723)) (node (lf 52232909905995) (lf 1103463281693196296) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 8191291198819703324692) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3195157) (lf 108861718052886) (lf 548899)) (node (lf 15235080355) (lf 139647037456436) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 9371864818334892130348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 999919527894007962) (lf 1103486371706159116) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1663115) (lf 3342663) (lf 96768163708966) (lf 1663115)) (node (lf 15772016811) (lf 1117021359777448042) (lf 15772016811) (lf 15772016811)) (node (lf 129207314784459) (lf 1144030862041055284) (lf 129207314784459) (lf 129207314784459)) (node (lf 134155788370084) (lf 1103503968992739416) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 5570224147) (lf 3424627) (lf 15973417070) (lf 5570224147)) (node (lf 12282388643) (lf 1053952271081603100) (lf 12282388643) (lf 12282388643)) (node (lf 5436448785) (lf 7822338331533634011208) (lf 5436448785) (lf 5436448785)) (node (lf 131407411994831) (lf 909828288926007304) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 972865490509791368) (lf 136348502523932) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819292319) (lf 117653515960360) (lf 12819292319) (lf 12819292319)) (node (lf 103367511405016791359471638) (lf 9372062998708729348180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781943) (lf 7305793435686459179020) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3293473) (lf 8191246166121964421146) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 1144014369366392843) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 8855419034664868462636) (lf 127007486189767) (lf 127007486189767)) (node (lf 122610245099727) (lf 16442884116) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 139275) (lf 3375445) (lf 8191327237512327004198) (lf 139275)) (node (lf 97318390243469) (lf 125351036780572) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920104460) (lf 1080989262411497524) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 135805189808295) (lf 7969660047360073564168) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46732801122309) (lf 3441023) (lf 122058944790596) (lf 46732801122309)) (node (lf 101717107957927) (lf 1035944469373550620) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080978823360086160) (lf 9150566955237920948296) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1657386792661942320) (lf 7453376393276635529224) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 15944730714125) (lf 119855827861544) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1026930672914726952) (lf 5033730115) (lf 5033730115)) (node (lf 8191327264458147414166) (lf 8486529214475047567450) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 6493947549655459119124) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 107762877497376) (lf 11074117765)) (node (lf 30239724199971) (lf 1026937272333533268) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852101) (lf 1026920777309929524) (lf 48933703852101) (lf 48933703852101)) (node (lf 5973352481) (lf 1103490771363348516) (lf 5973352481) (lf 5973352481))) (node (node (lf 1302663) (lf 3342687) (lf 1071957878195994672) (lf 1302663)) (node (lf 7449600047) (lf 1080958476085461020) (lf 7449600047) (lf 7449600047)) (node (lf 990904631520952460) (lf 9150485880549023481910) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407411962027) (lf 7231844327605877866504) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84023517546408279781031942) (lf 94567328481308) (lf 122060286967896) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 1117012562409111580) (lf 16711622839) (lf 16711622839)) (node (lf 14430134467) (lf 9150539935839179931724) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 81373255860236) (lf 2007267) (lf 2007267))) (node (node (lf 6375596055) (lf 1144008872681259052) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 1080989262411497512) (lf 55530505150531) (lf 55530505150531)) (node (lf 119311441764553) (lf 9150666049822886068324) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162371) (lf 972878684514615316) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061023700435124228) (lf 3211583) (lf 7969786163542802956324) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 1144031962157006934) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013001) (lf 954875276826345524) (lf 119311039013001) (lf 119311039013001)) (node (lf 15772459235) (lf 1103500667773452336) (lf 15772459235) (lf 15772459235))) (node (node (lf 5436088337) (lf 3457383) (lf 972885284000301124) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 918834384642424860) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040730831) (lf 8412679167994082541622) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574767) (lf 7453232278088559411208) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12416458903) (lf 117657073008668) (lf 12416458903) (lf 12416458903)) (node (lf 1564735) (lf 1144050653250650140) (lf 1564735) (lf 1564735)) (node (lf 119311307415701) (lf 8855419056655101018196) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 7305631306099873546252) (lf 8121147479) (lf 8121147479))) (node (node (lf 1297054836638056464) (lf 125353386082356) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125907840311491) (lf 1026915279751774252) (lf 125907840311491) (lf 125907840311491)) (node (lf 1558297154224209946) (lf 1103473177297993736) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 8191075027137100775446) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 118757322850326) (lf 1204357)) (node (lf 1351717) (lf 963870384875814966) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 8486457131592242069548) (lf 56629748359235) (lf 56629748359235)) (node (lf 121510666338508) (lf 1103500665357533196) (lf 121510666338508) (lf 121510666338508))) (node (node (lf 81000833945388945089052676) (lf 3195211) (lf 12349390886) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 1144046255204073483) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 1053959967663112244) (lf 129207314768067) (lf 129207314768067)) (node (lf 61029808365639) (lf 5682227753418909384712) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 12013707411) (lf 3408249) (lf 111063425695806) (lf 12013707411)) (node (lf 3557187605) (lf 954875276826345500) (lf 3557187605) (lf 3557187605)) (node (lf 101553901283135817486237712) (lf 7896161336625625464904) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773452495) (lf 12349145096) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972878685320413320) (lf 139647037456412) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 140200551833775) (lf 128649974415400) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610110881943) (lf 9150566962934502342742) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716307161176) (lf 7969885229540465754124) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 6125057710773940551712) (lf 2483101701)) (node (lf 94569074278532) (lf 981894679258415176) (lf 94569074278532) (lf 94569074278532)) (node (lf 7896134315035445444742) (lf 9371972904725949218860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140202699612319) (lf 1103469879971020826) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 647179) (lf 3490133) (lf 8781650069469870669862) (lf 647179)) (node (lf 95119165653132) (lf 136347495235612) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510062301387) (lf 1080990361923141684) (lf 121510062301387) (lf 121510062301387)) (node (lf 1108012517094375590) (lf 82472499068936) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 83418980840616371454885892) (lf 9060024331) (lf 114362497499206) (lf 83418980840616371454885892)) (node (lf 135802102669463) (lf 1144030862041055260) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107603027) (lf 8855464086054305038408) (lf 6107603027) (lf 6107603027)) (node (lf 16175186096) (lf 108860778528776) (lf 16175186096) (lf 16175186096))) (node (node (lf 2214830101) (lf 136348502523944) (lf 2214830101) (lf 2214830101)) (node (lf 13624713411) (lf 1117004865827602472) (lf 13624713411) (lf 13624713411)) (node (lf 9076798001593970114710) (lf 9371972930014716657754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640382) (lf 828750302298767380) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 114359947362336) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 1080980466318344203) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101460473106039095364) (lf 1116992771199516724) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1585318751787155488) (lf 16443015204) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 1695903) (lf 3473761) (lf 7674737344151785357360) (lf 1695903)) (node (lf 16040468655) (lf 109955995041820) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 8043699250522946633782) (lf 5436465223) (lf 5436465223)) (node (lf 130857656139946) (lf 87970057289736) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14429708439) (lf 9328558108) (lf 14429708439) (lf 14429708439)) (node (lf 12819259547) (lf 1080989262411497500) (lf 12819259547) (lf 12819259547)) (node (lf 8043744303020015894674) (lf 9371909871923351961676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 12819112095) (lf 109960491499572) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 1080990361923141672) (lf 55531042054213) (lf 55531042054213)) (node (lf 14564384969) (lf 9150666050922397696102) (lf 14564384969) (lf 14564384969)) (node (lf 3260675) (lf 7969876226739257507860) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205152083120300038) (lf 3350935) (lf 8191237164420267802660) (lf 9740205152083120300038)) (node (lf 1333091880732508168) (lf 1080983764853276683) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 972888033719779464) (lf 1035940071326974004) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15504007363) (lf 2007224) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456909) (lf 3457387) (lf 936857586492899398) (lf 11879456909)) (node (lf 132503030849709) (lf 1026920777309929500) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972615) (lf 9371909859828724056118) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332567638062) (lf 8781397851398063046664) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14564139159) (lf 125351036682247) (lf 14564139159) (lf 14564139159)) (node (lf 1432213954964602910) (lf 954857684640038952) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 9002984002601856041108) (lf 8855464092651374805076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 7969741114352389636108) (lf 8523800631) (lf 8523800631))) (node (node (lf 2617548835) (lf 126450682724363) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 1116987273641361452) (lf 112713432342661) (lf 112713432342661)) (node (lf 122610379350171) (lf 1103490769484300296) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 7969741119849947774998) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p40562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c4428526d83a2019c195926c888f01c422352bd8c96193495dc5550c29235638287d290fb235443e4c298c5630a2451c87f11454ae63fe88279256209a95bc111029d4ad61179172a567077407152b18416090a957c15f0b754ab621c85baa5570b9439652a980d6014404252a789fe1b0a406c82f03ed031640680c4a54b043427980e2a5470434950c4f501c5225644a80a0a53f0754002529d86561f8294dc88d0fe148261669208a53304345f3522b911e227e496889e97cf025416c80e2894b025c2524be1860e038a448c7bb0c69202e062922b02a1201e0628807101624ac48d87f1112201e400484268953025c2544bdf97be2f8437c8be6a52f01bc16d80e2a52b07440459294800b0cac0025295822a0cac920529380760282948c7f510a54a3e26e80630772114c2145287a50e0312457c8af0a3d4a3607f8744a51714ac071528985ca1afc396528790161fd403d481190220312942c06302a1485e40380c4922b24bc48a8752908b018c13a803f00ed004e3fa885e800b018c00288d5108a09740098007242d001603187f910460012941c7bb070121ee481887aa503207c415521b8032031490d87da90af235442b527f85be1cb2443c91b110d49f610682bc912f21fc44b4895912a031293dc057056a49e6106823e90132024062527785be1cf293ad24303ed49ce1059222a4e3018c073809d00f249be3fa8800a4db04540a7526b8a8a188c2fa520380de480a934c53f0acd0a160468284a4cf09ec4258924a4cb018c07781c903ee053c40f8832a4c70d541a65261860a08fa92fc8b510fe2012401c85711aa200a91dc09101fe0adc91d525d85b609a2425c90f1095496e0c183b0a4b305c492bc16d075d1fae3f588bea4070b6c90152558a72196a929c7730f41494649a88cb925e232a927c65b0a721e8a490c9231241203e40780c4a49b231c471893a917324bc45c524b8efa18ac3e04931926624c48f74817902e24b43f9524989ee038a923c5030c954916105823e909f24ac427484192362102921c8330feb246c3fa523f80ce09dc91f524180ca03149158156a47f00f403b47ff925a1ffa91ed16b11c9483e3a9920f11c948ee02b80aca45324b44284895900e24ac3fe42f781d60aac17b483d95a62bac1188b5a8fc71ba45b547d9907a21143ec87e30fe22254914523990160312914d22900f548de48d8890800b01dc002814e85f30be40625235813a0bd4919c7ff246324b442e522f812e48b627880e28fc31f84062481f9236207a915c81f1236202a3f0c7e110190be640782f910c31f8c4305229801210a2913c6f917f1206e495881aa44b01dc903c0c5240e1fc2911c2e700de0ce4134482d920620b2410c88d105d1f863f08821029d484e909883ca443073c0a7521f85ce0d3a90ec92b107920a64968828911b24ac446521b925a202290cc0f503ee0314903882e908720844818842a42f053c03b92159036484e49587f0827307dc09c8831242324b440b520f9266244a8c9c097232548363f18844a4171b2c47dc935048f24bc47d42418482008412352098406097242dc2f5018a216c903c92b100d481603782e72407082c134490d92721cd43f4c7e9121948063b987ef0f7d47fe01191fd806a08fa8bec05322f945b63b9916ca3f71c2c3e751f98f320d540b08317069921c62ea8519236d0fee3b783fb0c3a15ea3f6c7ed10e147de10a82170ed147d62b488bf0f461fae3f589268fdf1fbc49851f382c20d3a8f8c7750f3d47be3b987c090cb24bc43247ef8fde24743d151ed8a3219628f5c7810846164a8f4c7730f45479e8cb8036a3cb196c29e88dd23c722ec2b451e18efe1f02435c93310d5477e282873ca3bb17443d151db8a7e15a28ecc61b0f69450637784232281475e568837117ed47563c585e12395474e1878255065d245e48b87529177248c45d51d18f0e1f3a8e7c8b7119324cc46451cd919224cc48e51cb8ed61ea23f3c7e710de0cc28e4c593116e230649988c0a38f0d9c1b4831b05354716184830101c5470e01880330d0d470610d82e5053546fe170829aa37b187420384d0a377186c24b84d0a3731ef439989311266241a8dbc79f236b196429cc92112462372297c52f019e14e234ac76d0d2946ce2e291b18a7a159a8d7c01f006610428d6c20f041a0daa8d5c36706d6025410682e3053546a61c48366a2ff0f148bf51a7812e13e41e284a8a34b13fc0f585af0c8d21d64958874a347114479f519ba30e466c2dd51a180e211043ca843ea33f224c8cec9031041466e0f091870f22192a8ccc0d501b600da8cbc20f04221da22dbc7950b6e01c427c8440a32b01c427c843ea32713ec25451918f0e1e2c322518f8e7a1d1416f918d8a06038a8c5c75d0ec616e28c4c4f5230f078432347af8f121eba3d8c76b0f61461627a8536a30701ac0828084a3030b7c395517f812e13e425045bd8b7a1d7c2db5179812e0efc8bc464989e601c423283bd0881191632480df0c8945f6035810708e602128bdc06b09e611b42205179897a13c4250517789e611b421f5175890e1b3a8b9c7a10d1a45c648f88e7925e239a8b7c4870bf145b63d087bf123a45ae4998930a2d304ac0d74d6f8b9617446b751678baa1e928b2c7790f45458e2a88553006d458610982e104e1457e31185450be5) (ReplayFast.packedGroup 6 0x10429e6c78b23954f2e312865aa79318642a7857ca78f247c8f453c59172239c345874d0acd4f0e29e88b90acd4f062a78580a77f101c2c053bd914e236a9ddc7990b7d4ee63cc834ca76f10049dac54d0afd4ece31087bca76322ec2b353af91ee1b429d6c54d0af94eae2038698a7531e640b0834ca74f0a441b553a58dd21b3a9d1c6770db94e863ad87b4a73f186c24b860ea73b17448f4539b8cf21a529ccc8b90c564e5e46d8658a72b1e640b085db0b714e4e2008694a72319ec01b538f8c4a17da9c6c9270f454e2e045808f269614fc8f1d1e3119922c61f5883911614e2648f87a2a70f186c9c2c76d0f694e0e33d8679006d4e062a7860ea6ff023c04686ce97c30bfc5f0537d8e26038a9bdc3890fa54de63e893778eaa1ed29bac3d109a14dce3ac87b4a6e30c141d8536f85221b7a9b6c62126d70e243e85369860a1d129b3c6770d2d27fe1488364931326241b889fea6cb0c143a05363841a0a6a9b0c6e5269d4d7e047808d26994d763cf935b924223f29acc515096d4d5e0f883b0a6ab49ac9a9c8cd26a324843d1534f87121f3a9a6c6670da14d2e29f85f8801f48e4007825ea693023c274889ca68f024407e80e2a68b007c11f53438c3618529a0c3bd08ce10fa418c1f71062027299fc059015d4cf602d82429f1303cc07380f11f114cee2149339a53601ea950c1e102164a8299bc04300ca03a49998913266b206c3fe5333837a0272998c76d04854cbe33e86dca65b203c43e837ca6570104227842926534a6c03c5327809a02ba992c2df0e7613dc39353238c6e155430753218c1245a298fc7910f9d4c760ea832b029d08de07680470966028209fc81910761f7411b813ea63700fc03d523f8d0a48fa98cc6870ed14c5e30e83c98ede1ed21e3c3c9078e1da2904c32b02224824421814ea62b0f04208531389e61102988c46b08894c3e38887cca61b0a74120530ba4260972984c06d03d2038a983c6770d294c1638286e0a56701b4959530381c214c2980c31506d54bfe1c380e2a5fb0b740f692a2a5f707b48c652f98e561ca497bc67d0dc54bd62eb854d07f54bce1da8426a5e31c1c07148318ffe20c296ac50325a94636175918ca5df19dc371423787b208da976c81910014bae27f843ea5ab1f2c96a43c381ea06f402183c2a5d312cc04f52e78c3a15f21e1c2a107854b9601d8076a5c700d412152e189e610fa3efd19d0fbd4b7e2798530a5bb040426680aea5b70ef420852d9806a104a96bc76b0f6922be44e88aea5ab0bac39552d38aca04ea940c15125020692968c3bd088d24b6420892ca59f484c90452b78a020ef422052a5876a10a294ac4f3088d4a4e3c887cca50b19948b952718a4e1d1291ac8c70ea5485e26687b4838f04540e391a38ffa209c0d14933838e06c401e92c2925f040426580b090070ef420a43c3813a200c14343c187860f043b4492d83a6138491c492b91c2196248dc0eb008a0aac48d4923821614c243bc53f07b6159a1a8d22910ed0d261a4876106a1215642a887b06f9246e0449234912b022444a47d980d21f622dbc5b70b712246277889092330b4c94a4917811249c2489c1c9256d243e03892a4920b0724942490381124a4a47fc45d234501ee031807a80ef018c03b407d80c601f203cc06300f101fe031807e8347022c0d1425d80ce0972050c08901410a1e0468286834b022c0d2442b80d210aa214c06908510276044809c8917023c245442780d2109a217c069085d10b6034842c84c3019c130426380ce098a12fc06704bd055e032815682a301940a8415380ca054a0aac06502a9053e032814e8913023c244409f8112027a051c089014523e628a84b4891b023c24647a98ed61ea247ac923122d23a649188f4918b248c462486f924621ba424c9231091238e49188e8823324bc08c48a7925e229a3eec91b0fb920ee48d883a9033246c40c489d9256485a3ebc92b0fad2206495889c909b220442648e191c62382468c8e311a1231e47188c6917f238c45f48ad91c622b244dc8e3113523de48788fe91e3243c47b48ab921e22aa44cc90f113123ae48788ea8fcb24cc3f248d7926623e2469c93311e121fe43f8904916b21fc46b488b90fe22d2442c87f111521ce48188d2906b240c41a47db925a1f6a41cc92d1109204e49688388ea724643a947e592261d4a1bac87306e90466409811880331f9400c47df8fbe00623eec7dd00311f6e3ed80188faf1f5c00c52c381de018c961520980ce4822966c1152443019491052bf838e4afa92ec06f24b9470604a91c0a37f02548df47af8ed61eba8bbc07122ed4b2e08591848943025c25040b5812202d2058c09101611a5e3b6869684d301bc13444a3812e128a253c097094d09c6037827084db01bc136426b80de09aa137c06f04dd0a6e04a829a8afb1dbc2be444180e211020b5c06d02d502be04880ae815b024405640b3812202ca34dc76d0d351a663b686988b071dbc2c1457f8ede15fa2bdc76f0af516063b78580810b01ac04247ab8ed61eaa3d6c76b0f5945a60499168835f024c0d7444380e2110a222c071088910fe038843ea5931e248e55195878a4652963c051230545860379160a58b20cc0fb52c3a4ea01da960c29d047d4afe04581130362068a91fc683006d48c6078923e8f5317743c587a890a3)) (q (ReplayFast.packedGroup 6 0x1ed2a9ec7cb1e552516229806b08a23d2c0c58eb91d7e54644a281912a5525160e485ed02224a040a88ec9103a182c44f95391e85250e035806f08a63bf475f84511e96141422480db01ae19342f5818b03223ae4a958111039254044a18f2b0f961cf24a1c06106560b4c3f0894308462512a80c78f2a0154ee3db806b00de3bf403087e110220cac43f8f2b0e021f2c7a8553987721222a1ec1cf287954de06b8025035d54d629f8567116e232495f85f49d8318643da4ea1aa6a3a840db8ec0aa6b06f40d88e9eaa67027c976d2ed0275250e40585db128554c6a8d8f14aa5f01ac78f552d80d63ae299dc017000e4cea75fc06d00d63afaa95c06b1dbd54a63c387aaaa1b0d6c3d5950d2229549e02080792a4b0fac41c87f2aa470ddc9f055218cca1a2aa8fc53d23d5547618283b2947328e409a8962aa27544c4d9551b88a6116487843578f1a0d5c3d5551980e201ac8a384531e99483e187920ea6570ed49954ee1845e3b82a8bc5c30b9e28ea4dac5c90b9e26d4a8a89b29e1f09cc13a8f0eaa1f036c06b807100da1934a87864aa41f19949f68783241d5456038806d0a9a16eaa89ca5904aa2872a86c0db01ae1e2ca8655118f0e472a537ca6f143e09544da550f8aaa16eaa86c7870c99542e06d80c923b214c2794c06d00d63af41958f28a2bb451c351915ca7e34fc446c5509aa0a1f02a83c7bd2a0b24ac49d550384e63c42a80c07100de1c2c36054ff89921ed2a6ed4dd1dbd53f61c483b0a9f70c541a9507184ee09d483854f984ea3d22a7bc07100de53d633a86bea9e7009c12154f1a94e4e5a91ac781246a47aaa77c65911822362a76c06f00da0e3c1a454eb8c0a128236dc6d90db61ae2a74c799078d1f663ec825ea5730c541b341a581da074c0db85f125d24ae40d254e7876a113421354e58b962d0aa71c2d504bd53860118029005e00d48b1857ea9bf140422054dda09e09dc82554db8e2e19f435c54d9898a535e1df84a0834b044c0db81a4a9ab1e4c3e754d3a3ee09a2941c1d905ae4a0aa68c1cf022a055aa67c3a506c953361668262a997017420984170aee1202a64c61b091e4c8a940c1cf022a06c494054c781f6021236ac4fd0daa0f342515175a2ea531647b88cea9870d541d754c180de09ac01680e2a97f247c473868aa97b1c2ca5dc78f0f9952e62a694b78f321da294ac47f252a120aa5ac74f064552ce1ef94b18cce1a2aa57c793071e1f42a56c3dd0d1552ae0ef9414a7f318949fc874d0e921b2ca54c8fb0f794fe63128869a7f2526a433c22f0646219c43488eb117e1a343a68568a94f173ca52c3df27891a3e3a685630d1d528e24b84d6a94319d434a549f915a23b29e7c6970d2a017c9e7549d8cee0a2c36f53d18dd2199c9e886caa93718942f954998dce19b4365549787e6101401b549580b202d297bc097012a4bdaa49c2ed0e695246471890aa91f095484f548d90ca0c8aa45c66322e55226310865ca90f43147c982a121a952164608594a3f71e3c8fd548384561a42a40c5110e6551fe3c487aaa8fb0354068809701261d7c3c3864d0c2d51ee8b587be9f7f22fc2b34fb98dca1efa7dbc5df0b713d567df8fb903663d527d9cfb704e63ecaa3cc6e50f9d51de048801d012a00b412182bea8eb024404a82bca8e71de48b954718122025418282bca8df1e54956546d845651ae333868ca8d3121c2f954678bb24f32a32c097012618642a78614a8c70074a30c02d047d517e3f48732a8bb0074a2dc02d04851fb63f687a0a8b3025c04a930492531de449447e78fce24da494c3310f461fb63f68928a8af4b1c1d954558c4a17d295dc09701264aeaa29c03b00f249bc481545181a6031c185544f8f1617843d6544d85c2084c135544b85b651125dcc05901612ed65e28bb907ba2ed2a24c21904361da2a23c08d058a203aa22c20b04d5510e27283b9085e48ac2465441821a14d2a1fc06703fe1f5aa1ec115101550ee25184a90c364f7aa1cc0eb01ea3a827a3c6530cae3d1aa1bc77b0f7d50d6084943383be038aa18c109285f078407144458a021112a16c2d90dba0a6aa15cf9300863f62498c931123950a63339172a84f14fc2fa52858d22348e8b887a09a43349c69192851a415076036941ca84b199c3475423a6b61b32a10c735283f1fa44925329a652109a451d2510be900664518018a83b01c42de474b8a021f3219ac4df08a64ce4216432d865a1d2c19a541b80765066257809e8347073c08a81a2a82f137440552d380924b4aa0ac09505c6038aa09c2771f0150461738268902f116c2b28079102e04eaa07c7db0fe5202e032880aa5234a44142540d84060a12a05c05f006d502633f94078f2e1da2a02c30301520af2428c2c505ea2144142540383c6048c0b554018b3a13fc22253d389f24f4a9ffc2db06154ff636693fb86ee0a0c1b253f991a224ec46788f70dd21b2c3a387bca7ef03fc05853f587060c541b253f38a0646029f8d16b0f794fbe1ad85e70f6147962e191e4a7db199434653eb8a7a170c2b453e98d4e234c47253e18a7a4f829f3c5c327cb18ac925865b27c7238449d53e18b86492c2b488bb126d4f7e2aa8610a7bb1ba43df53db8ec61a529ecc54f07f54f5e2a7857aa7ab040429a53d3878a11029e8c68b0833238c47e440f881e008c20c53cf877e) (q (ReplayFast.packedGroup 6 0x1b403890169c7729cc2a380ef007a112406d80d7019201c40128531095643dc8808e3b0f6a187430d84c9035e297449e896f1f2e0f4c885880120a23e8a885c0ef007a01c403680610fea01dc80b900f903e0444489824d0fb93e5e038806d1f2e403c81981c720a138ee224807100da1db47bb8e3b1d06386c08881bd14fa0f7c4c0510181b60324224853100e2133494050f780e201bc85643298caa0ca2828c1bd20a143c604682030fb5420e021905181d2027a81bc79906a53fb62ea8a609fcf010c0db813a834b01240d24fe3808603a453e4f418ec61602539c06b00e23cfa2a3ca730a8e3f8c0358f409fc7151ca974fd380e201ac79f8f3508963d227a0c18b1d711b06a0f87328a8f3f4c2a38f410d81151e2a3807112313f5e15580a09fab24943d24fd3889e151c53980711232062c7f1454794e6112406d80c90052006c7e98547082215dc7ea84530a623fc27eac06b089200a400d84110aee3ae22a3c54714e6062c7ea84491fad3f7e26787b49faf3ddca7f8ff09fab3f4c03584531d713f4e36085471e83062c5394ed98dde1a92769c4491da5226e44d845e9da7036c064853109923ac22a3c4490a8e3ac67bb87b48a8f1124539854700e200a400d8573082213247588ed91fa643fc0c2865520a13ac60358029003615cc20884c91e323ac40c286551da53b662248029003629cc2b984110992009422981451fa93ade3b085be94e7112406d80c9206e29cc75b8ed91e8213242984f4180e201ac7a08f1508b643c27a0c455089a3c4a76cceb714e640dc224807100d63f5c78d91011e82113c87b4ec58eee1e8a3f5c7eb0acd3ade53990370a8e1884a0e844901b6032429884c90c3a3b1475b835b1db13ade038806b1d6e3f9c2278fde9d8b40dc2248a7301b6032476285309db31124a8b9235149d29ce2a38071210629cc0c18f251db13acea0f925294e701c45398eb31fce11747f24eb388aa114c7f64a7380e201ac5398eb2a10701c4841950308aa114c8855503a202117487f4f2580d63d1c79284511e9153de1b88972a77f44b422d9144a06f112403887b51eee40dc9628e8d08b63a0a962c44f08aa44d2745ce8b08b23a0a7a3c45525893b66103862100e201ac76c8f471e754b1622991509d0f3ddc74352819d1e1ed291ac5cd0b8a2982895c93124a5420e038806b1e2a3c6c2288f18a05340a479f503780e201ac7018dff089a37f2814c44d1e693e8638a87ce9eef00a400d876f0eda10527a0c029003613242bc8410840f44fc22e9144840b081c10287e49e6f1e7c75ac7e5123929ce75b84511d69151e2a38a732a5900364499237233a48e400681509e5709544df4a73aa1a29cc2a3806b1e3e062c2a38f2580d63d2a781c371141d3b2633a86969d8b009400d861d02893aee3b1875d0b753aa6a818efc9137226c4934a738baa292e50786ff86e2265a2a3ca4b0dfe29cca8680711d1e151c2ea85cf08b629848968a9b8af21ed2539ca4b0dfe113c22a8a73031644d2539c45508921bfc525818b01b6032419491510a62132474c87b494970ca422480db01921b042278a731fe2292c7f146c180e23faa35ec6c10eba1af2546c61d275929ce014801b0ede1db420a8e2e949753fc2984919a1f6113c88247f7889e43d237fc3290dfe443c227844901b6032429890fb1cfe53fa37fc07122090ca60388919065244122b7c5850bd50ca648c807100da0ca453990148653246437f807106523faa28dc0890076027c40087fd0fea207c44e807704a2053a194c7f70892543428d850f12320ca452585eb0ac2064422c80d7019201c4012801b007a0444539905b225607242b7857314fa3e8454681b1015e40dc262860f035d2a3601e813b10324b1253ec1bd2a6529ce19487f70892543448c8a4b0bd61dbc06d80d71d82191a52eca5d205206dc7bb4a5d837a06c47b24a4b88ba01c48a249478f4a1fac8d947f786522464287851b0dfe161422e807100de01b400d8027215a405c8a28feb0322044482e8905103a46743ff87f7108a48c484190e1047e0a7415b89031f4525162a6861d277d250e3ca94f690ff1dcc3de4701892e1b7237fc32908ba24642a3c07103164512194c9190a1e5434038806b065217042ea85cf0cae17245258a7514c23b6430e818327590ca628c850f123201ac0388f3d128601bc77a806d1d76142428d84492a1a036c06b806100523cec0c581911d663b6408881c9128a16142f586470c9a17b42a786190f6e16044a387e12472202440883290656227c43f8f250f963d0437f87010d8a19b412c92350a8e1f7424480431e6e3aa426284a2928f01bc038806b1dea0b541698f410f963c924a2c06b00e201b475d81c9022201bc77a80db01ae202c16a82cd05a63d047818f250f96192c2f6836125023b124a1c06b00e2023c0458f371d8a182ca9b4919aa1a146448c8a9b08a21e9448f88b908a6142428d806b2a323c7c7a58ebf03163ae4088894300d601bc2298efd1d7e11447a5894701b6035c03885db032229cc326952b08460724546953b0f1e1b04169953c928701ac22884531e96112c284850f0a321124a8685eb14ba16142b389450a7e29f248cc4530a12143c28d85052a1a036c06b806f00d6546478f8ebf1dfa250c2c289450c961cf4a9b87cb1d922464795553f9c0e) (ReplayFast.packedGroup 6 0x13941dc82591de63b5c7858f23058e072407a929c84b30444037806b00c2012412c8ecd1da23b5416381d5263a0cac3f0881d28721f6c87881ff1d9e49ec765425980920444037806b00c2072412c8f091dda4c7419582d3103a1f843ed90f101d207fc7808ea524f63b8a12cc049089201bc0358efd01ea072408880db01ae032403082c724721f84418900f0fba09642c285911e52193429b91fb1371158e0358f42834700144da800f0842146c04e80a10322151c088806f00d601842b18edb1dee3cbc78681c9076a012407a82c7083a20a48788f0506c23b1c0d881a29063072407a880a904f08fc34c4563800a0ee427280a1136a003c210851b0322151c22480db019201ac41385310956135c418861b0c3a0124a9b8ea112de158c1ef89812a5621142f0950d0b2225ca422c1c9001e26d42e0854702221124037806b00c217ac4cb858512861e940a88987123a20743ba87ff0fb641441028ea2906301bc03580611de63b5c12b8ea6904f112406d80c90a621334060456f81ea3c4228dc51b011e01ac2b784cd098238043da456f8892036c06485308a3702240358eae883b207420e88088843003c7e9441f850a215ca23441d8842054204ec00f136a02840028547013a3f4a125c1bd01b303a4418409d8322112406d80c900e201bc0358e07013a1cec35e8f510182542c2989537099a3a844c386a31df90306035953e813b112406d80c90a6d003e00780d9000a113c4da80a103223b4c82b400f81b2001422785470222112406d80c900c203bc0e4809d0a6214dc25584c9099a12fc20f800f104e3e1c86e81bd09ca146a04ec0d9000a113c2a38449083a02741258e890f69027622480db019214c4255853700c2003c077844f007a04442b788271f0e02740609072904f072407781110e763e6c89c81bd09da146a2b7c4491d61107606c8005089e151c4da844901de00f42e0811101b6032403785310956107420f84bd1f0242bc8288a7d09ca0ee440087fd103e209c4408a5d2a6a122220fc06f2149107606d80c90a6201bc26590a481b3001406c8449089e114c53987b4801f07240778111246209dc16387f10fea206c90e890508461084007409d837a0224077803d00c2006c013841f00ee107440e87ff2582027220ec1c901de00f40888913120a0944126841d0842486a20fc1bd039203bc93a40c1811207fc0608845083a503a060c1ff04ea022407388450fe2206c90e943f02a2107c060825e81b3001405089b508a6064482f800508a626d42a3811108923b842b980d91d0e2974482950d0add3a1e014801b082212ac01e8e8710393b8600284531d17113c8994e878ffe41447d54e4393da108c4fe4e3b93662a364a68135134d29ce7bb8e8494d7157c3b449b5800a028453589b50c421644a0e835b14e926d60028a6b136a151c050812f00da01ac0cb8f252a1a112422a844f1d0e036c06485310f6a01bc26483a506aa428c88c832b145d29ae00289b508aa1e9449388e10a8e114c097806d00d6065c0f88660943b238433049b5800a3c942a38a1d000a162c050812f0892036c064806f00d6006c013853114e6545c52785d50c3a15f453a85830ebe0d64964840713da090c4da8a6f1dc229aa539c07100da16f454686212a1a173c7f64a1d8a8e04bc036806b032e0014792806b1c0601bc77c80a10a8e112406d80c90a620e9479387b506560d5430e8a1d12c204d44ec49198ebe1d9c1a940a180d6028478f42578086022408881c920a203a440087fd103e1f7444e8257029d092e06d80c904950286002844901b6032403884530142039c48c910f1f26092e265853081b300a400d84cf206502860028453221e01c448c844901b603240509109097a14c2050c0050142151c037909f24624354036900b022200f403b8061011e13941dc80d9103a4c7487783a720a6244c0e4900f04a248e206cc06d201601bc84f80610fb6093412587e10392075482983a721dd028600284530a8e00f422480db01b20324038806f00da018401387f10fe622043ff8919213e402c88781110a6212ac25e84cb22123e4c27283b90916028487886c5053a0a6c8624a5d83ae16440a8400580e20014882493f8ae61ed2002c00500e20ea487080050a8e29cc7cb811100e201bc85692310fe2206c98e83a52239213e13b82c7253d04ee8968459227d0016002807120b9001671d8005109e29cc2a3844900e201bc0368329214e404c86f8111246209dc16387f1103624142e4913d127e04ea427d10b074629cc87b85471f2e0444002807124ca0cac88e47eb8a7a1ddc3f5879e8277072408880ef007a01843f887f3103622749088905027616142b086292a1a17aa002ce3b14e6151c07780c900e201bc036801b037a06c452e90a720263e7481a81c9015a0a74002923b05664204863884503fe0b34948400580da01c4809806f214e437c721923104ee00143f8911b109e0d84a0690c694bb151c539845914ba06f40388e8b1f4540ce2b984109fbf186c26a4e8b9c7629cc7ef80c9003602bc06b8025035e186c03884c51d161ed27efc0c9003602bc06b8025035e186c2248eb109a1390e03882c705a60b3486c8361218529760d880710192006c7218a5d20663f7c05752358b26231c9c6510b8a8e04bc036806b032944063ff809c9f2f)))) (q (q (ReplayFast.packedGroup 6 0x13643ad852b25fe0d9aa96c3052a32025c05484c701c61ed41c3875b06cd54ae1b081af03b60ec2a8cc5232a2f13f43a04ee188723b82a85c5d10ad9540e20c86d0a9ff4efc36954e38dce362a498c9310f45533621186a48da719b437c86d2a98f18ac32d54bf841a1a62a5cc13527d5528e1ef91b2947328e4a1d547d917e249c8f44ec79d8e3522a23c3fd0d3150ee30d93730c2150e63749200a86b23dc49c87bea7cf2bb46488cc9193e4f840df93e6a81f102ca06c23d0d314ffe29383fd08f94fe64909252a7d32dcc09a8d92a77f23d447e53b18dde50da9c6c2e50e814d4e0ed80e2a6770bb4160533389b2017c160532986aa0d22993c00513b54c869ad91f0a5d30dc459c52e18b9e174458d52dd8b9e17446a04f779172091c2b3874d0da138d60cc8475032938b63bb93509c4f0b9439f4e218fa61f443c78ef29c3b1e1c3e84e17823a0512704c5cf0ba2170c6974def841a090a51cca390c1a186c24784930506025c255829d035a0d8c1b0828d0f6a1d543e88def1d2e00dc07280391c12043408581070a564b047278e811d36388c73c8e071d3a073416480631c1713bc44a4e0989b2017c16081091bef393c74d86551d2937be3b687550ed61214255801b00da01bc038814506a616fc6fb8505097a38746f78df186e225ba6f7c07100de01ac0308e091bde04d40028df09bdf38d47168e2f1c4e38c46f781d9008e0b4c27580e711293826037806d1c2e38247058e13026a0cac4b04e1d93d227dc50b9291140627b433386d10c5624ac4804df780e201bc036806b09b20f447bb844925ba38741b88df180de01b4035891712c237ec6fb832b1be1387670b8ded1c12386c70e8e211c16384c0ec80f309d604442c882d310154b763b6876b13d227dc9488a0313da199c368853d276223f251cc61b091e124c26284c1015602a451c4e97851206ac0714a3994724b72726ce970ca2195c72652dd812e06b41468037258b25bc940c37113d128e61599281035a051430680970f6a1d5451c52c185ca1ca251cc36107620eb40ed8191031a05dc2dc828901c601c4002847b1472545c7f9529f86e2258a94ec7730ef23182940c2b325014a462e885c319454a061b080972522076c1d682892502038a948c36107613a5e72586551d2d4a06038806b0322001423d89daa4eb173c2e88c72827b012409e49b589fa26d276cc77b1db10cd60798334a413075490443c3858a0f0a09dc50502753a9e0488ea69fcf044c7f34fd7808a3f5a932d2c5277d491637493f8a42b186ca5151c18ede52e28dfc0ed25d1463616e9434a273010c999511b859e0a12448c1d91121245e01d89169e4f0854793490583ce241205ec1e7017941460219050a2331e2ca3e510b820a4ffa489c0651225240e0738902a1ef0134a6350f183ce4c8286fc05525b91b5e36b91c0a1bb008401190d98536431e07084a2a0eb19b436847d98d461f62786c50305ca038a773cf0d1dce09dc83a4f0d84e609d478650c38a2a1962853c76106c9429617683b0a1070dc484150a386e22632841c36f12a9420647e907392421e8282bc28901c540d61058268a0670c541a55013845e1a32808c777201f4d4c8af4fed8bae15ea7e9c8ad12213e763c7934e9f371b947cbc38f29a93e1e12389090e693d1e2ef85bc9e8708ac9f64f2f85b609ba09ec56502793ca6018801f0485201e403800300224ca2793c33704d93c96105826c9e471d9435f4f118e72507c3d24f0b8ece0d3a32fc1f10cbd3c2690a80789e0b01449224f01876a10aa779c4fd05ca1b6439347d9a6761f62776c50303da1f2c3254ee384065332770c7910aaa18e42da4edb80b6051276bd109222e1b1c8624ed587c65092769c37106e62ffa09dc45302753b3e7638d470dce3532763c6ef0dd2350a75fc7971d6b19d435c48ff86d60ac48d54207840e3d2447f8f4a840f3d1c1034eb1826a4f825d9c3e307be2eca753c06b01f64632752c1ff05a60972750c0fb264d3a1e5648ad107c62b2a71cc0ed09c62252539c7690782293e340803681431dcc05049b9877a4b824dac6d92875250e10991be920b13ec305864a90df1a0c24a86dc8e4b1c944378ac3045e2b42437c22904562ba2392caa7156e08c455443478d7a1ae41a3879502d51c8e39180e10e49215e14882ba908b1bbc3df893710de23a4197874f0d4d1fbe33293ed0dde4fa22b1c2db04d5151e02c80ac827f012409f451b8eea1994a5f87a0884317442e58a4e883b3ad43d0400f8d46538a002c00f000a112420e844f08a6108428d87b500da151c26490108a8f01b480d451b8892114c03680db019214c480d442180da3ddc71c441d801e3afa194c61d0b01068e3ac87550b7d02863f787bc813b50843cf400f813a26d40508191001e54aa04ec00f013a0ca476981a284af17b432341a380d63d2205ec60b035d027600789b5014206442a38111000a112406d80c900de01ac030809d0842146c0d1952b039214c425584c1017a3bcc7858ea7058e03d40de90830ffe107205ec44901b6032429884c109560724088806b00c20ed40248257018602f420e87ff20a23aba12bc0db019214c4260806b1d5e036c0648531095601bc035806104ae3bf212cc5bf0bd5068e00289b5001e108428d809d014206442a3811100de01ac03081a30ac6) (q (ReplayFast.packedGroup 6 0x55b205fc93d179a12fca9692d72875000e05b8011017e022c04484ab098e130c7b28f691eda3d8c225851f116648dc3fa84270b0e16447b58f59016e000c045808902fa01e474f543b927a55d2999c4a923c713f439e4a9594f62a644c68a5b152a04d48f14da9819655825e6c93d090a0a0ca96954f1b520a24ab38bcc927b50ec1e9933306c2123c04b893d1d2e042c08683b0a66750ec0d6861b091e124c14683d3012e24f401b8e9701560c0c999493d92820dc449e55878f221da2abbc7950d8555be25484f109b155b634c82b509b155860d780cf006612a26ccc62b1b31509620c9424aab3007c01181af01be12a2aabc8fd11c652c2a9ec5190cc153fe0028a44a72f232c9cb53af8b82472a8eec8fd124247729cec30f0645374e29480e2805300a46e9532182c23d1a7bbc7790f413ad665c93af199d379e3a3879e9ba7036c2544dc7aa961894468893b0f7936ee3ca85b4883b19b43ba841c9b3b19b43bd94fe947322fc4764673879a55ea1f0c21b041a1a5a1e9ca39234e0a0c24282892a7a3674abb954f2ace0f4c1f083712ab22ce21f0cc8b2aae32421e9cdc71ba636ec6f3837107a64e94374877311fa23dc49089390f7a49142e8862b23e22d045a887951d690f4e1b88b59133a174429f932116d6562458e85190f4a247c49289271172232c1238f770fd223842b4934b0be61b441f083d30e72198409981d30ce61f5c07a880c9bcf0dc45b891cd16a536ee6e98dbb1bce4e9447e935192424e726f3ccb115e614fc2e8956f0da21d1c6f34dd39ba60dc4ab08b6e9ba755b46634dc7ab1e561c1b88dc716ea2d543b98dd316ce562458c85d326a22334aa5558faaca332aac6cd7527f34fe449b558b8ec61d742da54a98a7e19b43bd86d311fa240447a88d1061a52a49a5558987fa5282ac3cccd239a32b2ac2c92123d1560e1a6958183c6473e09181ae9b7736ec8e7957f87a25282abec87118dd55ee1df8694aaf31d442b4556f8a7e23f448088bb11a255baabbcd9d2a7a28e4abac4852a9e0a0c6d4557386e22ceaab8c3832571559e27e8728aacb0dc45b9556386e22dba6f3c79f123e22e4465956e9b5355946f38da906e255626d4cda906e255842e89567248a558c5b1556796b24e943b9935caac32d5c9228b769b530dc45ba8da916bd379e974837116a62dc48e68b6e9b8f379c6e395611bca478eaa5853f0ba2478aab2d5672aca322caabd557192d55ae9d2877321015596ab5956d0ba255ccab8956515e555ce6539245197555c633386d111fa240449088bb11a247a43cf8cb10e9255be9a581b90ad155b66579245199d55ae6568ccd196e4ebe9d7954aaacf33246638cab239a3242ab1c6670da223f449087a4aabb247c3d2554f87123882990d3212931548e1fe9562a9570ddca54c1a106cd4efe33a8fe0a4a30dc45af4d9d8ed61ed4261954f09fa13c451c953d1b3a2f326bbcd77248a0dc45994d77aaaa361c6bb877b0da61894a54514186e22daa6e0c9090e65367634a875d1a930d6c3d54d438a321cca69acd350c4a552c29f88cd11a222ec49d8d491aea2d946a181352a4535266a495612a4534d66e38d351b8214648a091d51b3936ee6628cc9192232ac65e86252a9649446bac77b0dde1ef25e6c76b0f6a130c26394ab051a0a248d38283090a2f341ab8da31aea36ec1b88b3f16c62dd45b58b591612199ca4c853f061e1e0c9df4da386ae55aa6bacd751b46322caabd2451925368eab18da2aa9b0dc45b155238b9e15a299dc371163936ee6dd83712aae2cca8aec667202536ee6dd93a5248a23f41b888e3169e2ad45a890b3845e4fb26ddcda91b76373c6e9d54b298a1b4a6d4c6670da20dc4480954d16a9368e6d19245194e540c6344da398e2540c65b4d85a7da1cd413986a69aeb333465d8cc30dce526447e824711c624249f68735043e4cea5e6c76b0f6a130ca55828d0512469c24283572ad60d5cab682712ac6556c5e68d8d1aea34946c286250a3245748594bcd86ae556c6d1812f23aa0d6c3d887ab030a1dc41d795231799368eaad8dd306e22d4c5ae8b170c4a14641ef913099f7559c6c64bcd9b5a2f346d18da919f608bcaae556d998a33246488cab0a7e1894a4d88d112760d5c62d877f0f7a1bbc65e956b84d21af2ab4c3970699553e51c954e9fc31e2435c4dd39ba635246c68dc72ac23f82ab3c6ef1b0955865b681351b19553e25480292a9e0c0cab08be69a8b1ba437c8d44aacb2b9c9228aeeaac717a423c5561870e557e1ad81f9075d557612a87eeaab70dc45b8555996662cfcaabd2451675555637486f91b0d554e1b88b3eaaa31ba437c8cbeaa9f12a40148289012e553c1c3835b0759553e07181fb06b60ecaa55c76b0f0e1f3427e84a907960f34a554d1f8b96175468f554d91a2552e29f949aa39b14fca4d8773239955262b3859308961962aa3c037063a55162ac8768aa8713f4291873caa07199ca8194b2a39f32ac6638cc90a7e1744a4d91cf0acd550633395030d1554fe9e2891eaa7b28e4a9654ab8f0e1da41ae87d09d6f0a2407194ab03ba3adc1b3553b8ec20d9aa9bc0f9115d54d633392b4aa67232446c4fe18c4a0f7c7f0552f8046090a8e6d1cd0f414ebe33393af119d54b61448097060a5464254802900660efca95952d2a5e12fc3a2552f8f6a) (ReplayFast.packedGroup 6 0x23dc49c943706ee471c30287b4854f12145768ae115d20f8c3338e210d160a9c7ac4fa987a63ea4a79c3711f5d52a676486bd0e863afc9014fa986e20f4c7d4943b904e4f9e2518e9789fa3a5a413c0350046209a905c66d0df21b2a7d4cda9152a0f4c2428fa927ce18141b4836b06ee1d9418a938b0cce0dcc7698c0117d61dfc90586e50df23f845fc53e79f520f4c9d7d2d71da53ea66d483d3090a4ebc3028fa906d14ebe6d483d3090a1ed43ad83651f534e2c33383771f520f8c1b98c010ee64ebc25a8505278e482e90587bea78f1b9439e53af9152238c345538b86e62fda7d4c37317dd36a61e98da91f524de69a88ae2a6bb0dbc610535186de2b2a7d4c37107a636a47ccc37317e136a61e98fa91f320a0c2428da925124d4486c934d11fa0dbc4718ac91dab1c9476a535195c22b0c57483e3269a23f448088e3115a3b5415784b8a5132bb48eec36f15a9437686c934d06de23f49a88adaa1b30dbc5684da987a63ea47cc8283090a0dc46d48faf86e62fea6d4c37317ee36a45f74fa9806200cc86c4f99a1ba3e6401a8827879a0efc4134f9989460f848cc460180ae02ba1e9c3d30c020c1415d82bd00ae02bc08087449ed7561449b4f6385da0af27acd49f09711b4e9e293c68c0334d4300828d07a61b4a75bd2e919211b566478371166d1b4e3698f5905621a5c1e686d509463a5e278873c963f025ca4b86950d360f3411e80368da71b4c764803305621a3c25146d38cea1a5c34a823d077e466425146cf8ce6128a347c4f12a2d1806146828907a60c1469a86d307a61a3c96286cf1a6a18049748d35060a0a241418a95012e1214333934d06e223f447b8b1f167e2cf44718939295a1dcc58687450e7e13c429686e50946038c74b87bd07960e1c31583b11d6e2cc2347cd35060a0a3414483d30d1e1b4e96b86052ae21b4c7ac468f8d9e34d4300830505060f4c54a84851ec63da41f18f6b16de2dc43b9851b16ca3e643d1891f117215b4190868e9f3317042e38dbb168d1a3e3d1891f11ce22e434785669ed734d41b886009ed30dc45944f63a69a0dc447e890111c622b47b58921165a494c5974da386aa0eb2367cd350c021b3c1b88b5c8d9f34d430086cf1b3b0dc459a46cf9a6a1804146828905060f4c24286cf25ae1814ab886d306e22d8c57f8b5b061e367429e91d516851b4e54a8da28d9f34d4300830505060f4c54a848506e22d845b187730da62d6c36785c10b8e36ec5a146cf8f46247c1238f6d0d9d1b4e3b991dd0da534d61c493790fa218144f1c76123511806182828307a62a542428f6313c6324464b934d11ee24e469a8c9525ae180430295711ed23db6372873e9ed331443bf87bf0f7a0ddc31583b1075a0d9c7b48c889a6b12141418c91269a23dc49c88fd11c6199c4f48c77060a0a2454a80970ee652b463287450e7e13c429686e50946038c74b87bd07960e1c31583b11d6e32224f1c3d3152a278c5768cc919020f8c7cc8cc725ae18043028fa91a69368e3c48f6d1b453ea69d785c30f16327a69acc8119922bb41828a95090a34d446d8fa907620eb41b381f10ec2196c0bb862b0b7e327a7d4c37723aa4f9a7cfc4f109453e661f187730a3632f47cc85c10b8e327c6ddc5551b753e6624293891a6b229c45c8d3493c70c141418485269a23f448088e3115a278c7b5c3e31daa12e410f80990581278e2428283269a23dc49c8305051a0a2454a8c8713c6321496b86010c0a3dac7cc8c7e9ed71be43bd94370f7a0ddc31583b1075a0d9c7b48c7893c712149a6890111c2278ca818c6293c7278c04b87450a0a13c429685d101c619841c393569ec712141e98305051a0a2454a8c8d19763d8c65c92d70c0218147b58cb31f331e246d183571edb13f436a826925113dae65a82830df21b4c3bd88f7127250dc3de83770c560ec41d6836719363da63b081770b7d3d8e65d8cb5060a0a0c3b984850e7e1b942e8935d0d9d3d663a2873f09e24aaa756c5c31b493a7e1f191b09c432b845748da987c6550269ac56d038612e2551c7950d712a7e18a9408952b0f1427c84a294ff13f4396400380060f4c52d4a65a14e1f4252fd3a106d5296e18282bd2a32131c3da84a90eb600cc1b5893d86ca07940d743d38c364e1400183d2916702ac15e43d38c36123c04b87b5060a50143ac875b05760af43088365015606ac1c294f301c502fe8518a04800702fc3b68003016f12fc3da4003817e1db449e91a705120f4c0458089090a02dc459954f1d3e297cab38f7114fe2a543da80030dd2299455185d114b529fe044808b1ee23d949df85b694bf02fc3b684c70f6916de04580890b6e262252dca83134204d49c545b7a89a1a8c7ae40b7890a0f4c49e88b306c23d647108e9f0512559c26184c71b52556405f91a7051a0a0c52d8a9514be0d847108689050612142558a7f131219d4ac48699010a0ac4a9583b1075a00cc0958123032216dc70480b7002202247cc8f9f1f523ab4225952694ff022453f4a5b9d3e02246d195231312296c54f8a7f94fe1b9c1b88faf12f618944d04a5b9d3e2a6469a8a5a9eb34e1405f4a5f94be29549228a649d3f27cc5028a0b248a28626bbd34b12f52a7e6bb8a6494ff2a7ca548a7e9167478c45984c3127a02fc2548bcd879a1a52459c0bf127a550c25483cd077e))) (q (ReplayFast.packedGroup 6 0x568616d873eab331e5c3408768ab2b08c41178b8aaaeb0dc45b4552da6f22fe2a55cc01278f0dcc579535d86d60d9c171829aa66708bc5c2520b8a1e1962843c315238142063b28364a0ff0f340014ed39da62bc26d4c3711b513efe1158ba49d6b0dbc5694a5ba2e21e7a468c7950ed11b4e18a839506c90f363b78ec0854f18642a780b780be016c2c04029a95647ba001c6d3000632449e3935c80074f1c05b8003054e00a48d380971f7e4b5c25f88d10e7a386427e84a9006a0f3484048d1a5ae12fc39e84fd0e5a12a4019920a816f0a9c74b4003854e000c46880b714b6209c9994cdb9d6a0a6a468c4a5094e13c427e9365104d000e36982a711a2000c52d8c1b054e296c7df8029234e025c66d84fd095200d401983cd2416421c29584bf274241fa905c0dd070a0b940d78368a10f1cb4840c29b27ea1d14184925d20fe1d8435f4cdb854e296c7df86d30052469c04b84850e7a13c429584bf09521ed401a83cd0eb61d5483f838506ca250c66d507f81c63dee14d8ce7870e0d9266dc6c32101296ea968a5a800723447df86d3054e12146458c95192e3234333800317e21894aba86e5287631942ea959891a33efc36982a7234e121425284a701c213c427e803500460f341df936505364fd490588d126ca306e1b78c2491a3121407084f109fa4fd490580cf26ca02c41228cdb0ef20c3c27884fd26ca4fd4070848519ce23443b0879506ca0dac1bb81a11ef6232c60d85f906de151460c4f7b90da0cbc12486bc98370dbc60d4ce7a6ca420266dcce919e6336c6738c0304621894843907f09663dea840c36f184e420460f520b9916325464b87730c4a2c7c64788d10f2a403c64440b78eda02da840c7732102482a8dad1b523d155d636588fb10fd0db618a836c9a47348ca58500f8b96403a58fd20b11f62c7a369c6d31f7f0a9c1c495750fa6000caca48ed87be52cc7df88ecab3f06bc1b5559d8a7a367aacac4fd094943661b890d8aaeb0e243e98a6509fa1c4caba84a8aa870dbca5fc37115a9234613486c28da7234436993c725113ad633d94be91a323441538e971d6a12fc96b4eb58ed6469c39e8e1909fa1cb42548789006a0f2c1e68a9f04d21afa61cd0d915d129fe02f841491a30a9c4688a7f104e30ce2549543094d303e1b78ace963f1be43bd87bc94ff234415380290006129c01a8033079a2c7c9e748d18da60a9c24293c72b2a3ad46078c33187214fc468836f14fd234633388cf11a223dc9a6836f05064fd4604830f0efe1d4a61cc36f187130ce1b78c3c981f1214619959d181d566e1878f36981f12142e88e9706de199c3b987a3123e239c12394b30d96564c60754f387c64f12619d1cd06de30ca75ad595090a566c65c8caf1d6a199c29f954b0c4a0a0c46688d127ea24ec62f91e10efe0ddca7988f4ab371214574959b2b3b14fc33387732a96189446688cf11a223d447b893b061a4d349fd91eeab372fd42e895998cce47a448f88e7048e1a34151934cab2f08ac8b95595ab2a2bca625c36f189556561b78adaab271b94a1d54f3861a0d92369d3c70da653caabac03505354f1e1538003094a13c427e93648da70dc436953af80620a6a53fd54b18711b4e15384850da63a5c0018a7f0cce0dcc9d78c01097e55d49e3558f8eaa1d5c35c4a7f854e1b4c74b800306e64ebc5fb84bf09861cf4a508e1914fd1b4e15384851d2e000cac7866706e63004aba86cb0dca50ec5f683df0ba61b4aabac37312022344aba559183420c341b5558f854e3a5c001837317ee1db441387b5095212fc8f14e979d2e1292abad54b17e955b61148bc4aac32fc41b98ae2aab30d7c3b4554987122992aa0c22f171954ae010925caa470dcc56e55198f1235229c8c62b0f794de61b98aeaa4ff0dcc574527783560e74308875f0fa134d6469891c854f34d415351dd8cca1dd48b94f99861e1e0c3f243d38eea3162153cf99054e0f4c9bc50dd8d361a5c20593909f330dc41e982a71f31386693b8744988b49fc3a248c791c2231c45f877d0a7a18acaa442ad862a1e5c1a742a7854e186c9c282ac939318343b442ad855a272415383d30c3631141b792d715b1311696b8af092a731141b78cc6855b27241e982ad23ba0ab44e482a707a6186c2478097090a0dbc4a987b50eb21d6c30881ab238a43741418365070a4a2c3a242ad93920a9c1e98ae90c36123c04b8ac312b61ed43ac8611035647143a284bd0982149c56f83df1c320ab473853c7a78e1b2aa8bc94320654e2e3cc81610b7127261e982a706e23ebc9c586670c36123c04b848506e61ed44e487590c2206ac8e295170d9623f447194b324e22fb2a8bc097139247147b655038f2a52a621c85b4a877149c39e5227a44e30027d4c5550b693d663c387cc854f34d41534ed58972527ca584ad18eea1e82153c3d3054e4de415383d315a1388628286e50e8136ee02b80b495a30dc47cc42a787a63ea415391dd07a650ec5684da986de2b62568c3d31b523ea41538a951b760a9c54a836f15922b4456c8adb25ae18149fa8e2106d60da456289350eca0ddc3bf87bf0dca1be47f08ad29b770dbc5648ad115b63a1c3b9851b15a6388448f87a30b82171c6dd8acc9c43239c76a42a7952a025c2428af315862bb4153876d104e128c07084f109fa52a457586f92416) (q (ReplayFast.packedGroup 6 0x1da2b7ec7992a893c1e33b86e324f21a5a608c3172df924be02c892e8b4b30442e78c248b3716942cd876898770334067872c986330ec3118c309ddf3bbc78356fd863200dab7dc4f50a615be6174826aadef14c427b873eadeb143c3304d9f8c56367ab79c4110cf21a5a777c27904e63bbab78d17d0e895bbe78f90d504ee427ab76c7990ab20c643b450918c424fe2694d0910ba234a28f9c79923e55bae0b08348add31d9c1a5560dac1a33c2848cd530b9e365a783d09120e23c1a403c069100d5b9e77681eb06914eee0b493ba823f047c0908768ad931dccb6456e583c21932b71c5eb032d049609285baadc3144425b56038f42494cb0156df8d421f92abdc2912af55b76641850f18e15236a4687bea7f34fe443f52ff870a4bfab6dc6772af71b8c36f84fd2af61282b66d6cd27b95b6627f8480adaf17049e656d58f2a1aeab69c66729595b461de8442ad9f199c36556cda7f65a52a10c6e9284247a2b63c3e32d8d533637394cc9b83239c6e056cb86de321a926c77d249a1ef2b64c77d0efe33f2451c77d0c66151445187bcad8f0f7c68e56c587361c4c3e756c38a7e15146b855d9873657641b256c18ba2172c6b656bf8f2a1da4527c67f149d5af63198028ad771de4acb56b98c421f4ab5bc3f50b0149369268594ad6b14fc014c91f123a232c8b580290be9565e3339596915f03dc45749318ee624c27eacfd50d195ace16480f910b53dae7b5924a9833172c2e88c18a90b521448e4c4b9896333a9aac5cb26a933d63bb877919e92e365d2836f17195ac661396af86de325a47ac30f0efe23d247dc6e92c8a23ec366536d8f224db4a1354bd8e1652f439f92fd0e795ab64649426ad5722043fe4fd591d63f52b54c29f2d2951ce3339472ad4f0a8cb4a5557aaae5a528b8d1710f49107e162841eab371de4acd56a58f3e45c68b8946aad471e141878752ad430a0c36855498a8a55242fa547ba8f6241ab4fc4390d7953c62e794f0ad3b30fc1b78cbaad370c749ae5541a47a51aa7dfd54106de3efaaa0d541180157c62e18e9e985330a41b795f0ad331d242fa5697996249ac65253f1a7e2196a614c625185150d6a1a96958cce1b32aa8d5512d271b9c66154f18a3253c2b48d4d30d795a3e33687830dce5a3612a86a6ad1747442818e1caa9355242ca568989f6191a6e9c5211ba55316a6286caad0f00d42af5685886a1c9ab41d3bd09695a061e38446acff0b9414d567d8b7216ec27f864aacf7144425a567985d2534ab3bc6952ceb017c11f55118bd25442b39c0cf0c9959c628c8f10a6ab1ddc9aa566f81be14c2467c8cd119e248447b87a10e8e1b32b36c0e105ca59ae98f86470fa559a63c787ceaccf12142ab8431079d4e5e9cb85f2accb13ec252566385e21cd2b30c5570ed1597e27884a4acbb1ba4ada5375890a4dd29ccc5cf273246cab2dc35b2a5159662f495c2acaf18ac6ba56558dd214648dc565391c22442b28c3d124d1593ea4b8694ac9b017c8fed1fd0821592e19c8364a91b523449a564986ee4ec2b23c2d906c95916374877f0f7941ce3b995cb20e624da8e3c389238d590e27d84a2ac8356cca0f91f0ac7f249447886a6ac7b14143108658ac4f19d4b13563b8dca1f32b1cc7110a4a1cf2b11c7952c4558de551963585d209a2b19c439090158c610087dd10a60a12b17c20d2bb558b63eb888307d558ae33a8698ac530d549d4562788722a8aa61c383298558961878330ac4710e435f56218c42575aaf5c5f32bd617e2b0ec53f090e173c1ed850f2c39587e0e680d8abf3121cafc916eac3b159c25a88ab117940de0b09036ac3714fc8b756198a2a585e3748732ac2b008401a8410a80f1db433a9406a8ab14fca2a5423a8461e82b09c7790eea33aab08c6e91a8534a62ea8d28ac1f0bc4ada48458efe2112b06c5cf19ad582e1878779065d580e3ba8cc2a4eb49d463985cf192949d693a85d518c9382627d864c9a3f382468f9602ac134544830865522ad581eaf18364ac0b10fc35e56039ae217246934d0b8ee61de43ba8d0aac03179ca8855ff8a2a146463155fd8b96319aafdc50f2b8157e62f995eb834257aaafbc66d0dce1b32afac7790eee314aaf9d5f11962188c65255f18c56189464c46c18a221b02434c48710d157be16c80ff061557b61b38369012a578aaf5c62113c557a6049809506d1579e2819186abcb033c32355e386360c7401b51c786d20d9c04a91c6abc30384067830a93c7278c9b555df87120ebaaeec4872b8155beab784d6abb70b6414d51c78ec20e248e383692bb30b943e755d78f224daaaeac6472ba7140c3e755d181c2191a36bc3650dae1da2ae7c4072b9b0efc25155cb8dd221faae4c36f188d571e3b6831b0cf61da2ae2c4872489570e1ad87b0ab83188c9cb915eab7f1b048f453fd8cda1be49fe9436ab7b18ac2e5950510fd56ee36087a2ab731dcc37791b8ab6f0e0c1aa9032ab6b508492955b38dde1ccaad8c6bf0d76140421f55af8a321b0492955ad880e1a52ad5c62b0b960282434c5450c6621a2ad4d197047d569e18a839906cd569618a839906c9568e2f487ae94e700dc18d8a72aa2f4fd41c19516aa9f0efc2535549918a233283fd54f2a91343e3b987791a1d3ebeaa18e979f5e2bb2001c00320fe4c5c74b4c3586de30d26ccc6251b31) (ReplayFast.packedGroup 6 0x179485b864727ae0f444fb50998b96247c48e8927117223848d8865b008203bc03c87f10fae0c4433887e4a08f1e4c4ec878f13fa3f1612a89a695231f1c4b189ed0b96036c06b864d142e18ac548806f00e242ac03690151262440c195835513b12a464b189ed142e18ac06d80d70c9a1f1c2e5806f217a1dc454789fd0f2e276453b853d0b1e2a444f44f2b8dca0282548c06d203a17949934a8f8d46028253bc93106562916a428ec4938701b419590088f8f258c3e38a0f13da54343c3862b142d1f1e4b189c314ee29d45228f2b0f8e1f1485f878f151e1e4c517830f0ee2298429e806f004a006c54893eb028a22dc7e5869f0fc93cae4b189c314ee29143c98a2f0f1e2a3c53a978b14c201c4037806d1e5642a47fe85eb029a112484c8ef580e201ac0378ef5031606447e2904722b304d409b912381de07dc92180788f8f29dc4b18a750f8e2914037806d0b22400c85fc78f151e1e4c7958a2e8f8f270c53b8a450f2628bc3c78a8f12c629d4530853d2f161dc40378fff118616542c990bf216e0cac35191230f8e456285fc963138629dc53a978b148a17ac2248793145e298429e87710f1e2a3c7ff88c30b2a05342c988db061e196432d80f703e25e4445b97ab2dbe1dc40378fc703161f941d7869f0f8e42fabd5c06f00d604d409b81f7106626fc3fa825500f23beabc8c0f70a7a01bc035856727d604d40fb8833137e1fd412a941daf0a3bea7ffc8b927d62a4609a8996948b258c4e18a7714ea298429e978b01b6035c3268aa12f722a4429e807100de01b403590b7203a450c7ff8935127622e447088c70ace196452283d10a0a11ea7ffc7710f821ef419586a3145e1e5c5474a918bd601c40358a91126a24ec45c88e10ace5e4432c4a918ee201c4037806d0f821ef41bb86e50d7a4ca43cd4a7792c654343c3965914cf001451d49c392c601c4037806d000a1bfca8687870f1a1e24a0e8a3b0bc6299c31597bd1522270c12a97ab1ffd299e3aa8a770c4a3b0453357bd80e201bc31585910b122a444e18255215128ee51d862b148d5ee6550862b14e9507650f862b1469258e3c589632f72283a4b1c9630f221e54bde941d2f7f0dc44c3541d92c61e543c897bd283a4a7e002929ea83b1e4406d80d70bae507432593d707a2100428d837113015ef606d80d713fa176ca0e864b27ae0f4499389f78802146c4fb49638f16258ca0e86212f7a283c4f4877100da01ac012801b2f7d5ef64b197bd2f715efebdd81f12f7d5ef6bde806d00d6009400d97bf828a065abded41d03e218843b88df12f77174492757b98f161bfa4b1c9630bbe4c9a4b1c00506e2177c4b157b7828a066abdac79100e201b42aa97b4aa2b175ca8a57b58c7216fabd9c735283f507c3d057b180e201bc84c859121395e4e2f29792af5f1d943ae834eaf5b186430757ab8b0e3ff2bd4c31513fd5e9e473824727da5e96b4a821f05060aeabd1c3050e7d5e868f493c3123d5e7e1c48e1caf3b0bb41d64d858cca24d449b893911ce23a43f48d84af3717f436e5799a6de0a4484057978dde1dd4a4c866d0d9a56ccada84e70d4e080c07c841eaf2b1e5c361579388024f5abc8c3d12f1f141423e578d88025282bc5c5850842170c53057898d6a5be23f7c77b0fdd3a9e0f68ea69faf03ac7eb513981d244e29ebc61927ad1f8603287e0801b01940064a7d808629f2bc3c1c92e255e1622c804100f15e0e03b800704bd50f6045943caf0301448f3577f88725df62ef8480aef70c0c17e80e2aef30e241d88303238d5dde4738690aeeb1e3c39087ceaee752f48fd57718dca1cca924c10b24915dbe1448368aedb1f3c17295d906d204a40d7537d8e224df2bb5d7650f9e1f441d79769875a5d9e16f9430aecb0e4c1c880e2988b311439e4d258ba2175469257638c4a4782bb0c2b107460da2bafd3f507060ac41d8575d819a033c394575b81ba037c39457598122025c26b57578126025c30a5755a4ca3d2aba9c1670b765c0c2dc575182ce0d3ab7ecc112df95d3e21e870d15455d363af876102595d2e07d80b0ae9319e41fc8694ade75bcc34d57478eca1d741a657458d661da2ba1c6f9191d58363cb86be99a7334cb0650678f2e458c83357418cf608ec34b4d9f8c4a367a6c7cd890df2363ab9fc67b0d2d5cf62ab83ceae7717ac68f9112acc31e64b305739a1163d2c13a90b8ae6f41f47c982a521895cd62ea8b90ae67108c6da5731880e1362b97c3f90aa21602b96c7030dbd55163ca9544ae57024c04a836a987730ec3a15715812e5c52b94c1ed06cd5c9e60894b6ae4b0ddc1b257238d7a5b548ca54b78aaa52dab02d6d52c095c8695e8612ae3f209c251571d85b20b7c36f566f819659bab8dcc3b0e7d5c661bb916c9e0f19dc34b97171e0d46fe02391beacef1d941079676a91b0c3ca46534580624d12b8bc05f0d295c561df8036ae2704440a85711860a0b02b87c0ef03ed5c3602c96f2a1a70f2c2504cd38baa334a84dc50f07b612ea78dcf1b21a609dc84d570b83d6065ab84c16123e64ee4b83c2e704d538267048614ae0b0bac396570389fe1102b80c49309a15b0e0ad812cab3b056c0cb4d79ad8656746bc44a58d1e1292669ccd30ba2335ab7bd6f70e8941c63cb906798221da2777c03d00f13b967778ee520e2419ab7fc34f024e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa435280692f2d0d461a882848413082442a8284945f03e4270885a944f199c47588f72f4a1a32511c6e92e320ec417695b4942f017cb8a49fd89824f524fbc5c72f4127a603695ed024600da4edc6a32209270e47388b90d220c842b547e78efe1f9c8f049bfa54213cc2da49b783b6024c085922c9367018c94349ad9e4e111cb408035067a09b24cfc1d70b125c4a4a4c4eb29cd208627283b9084d205e09180bc8f8f00f440b469fa0a24cd4489462d88ee041cb7d46298db24b022cbc6770dbd163e382873e87771c1436f42518396448a126c0f100f5053606d80d70c9a18b40a6879b049a285c2e08ec5123a45ac925862b01420b5c9938941124e2384460891f11721ddc037806b00c217944f4853d27d646c4bdd86590b2a164c2a481c901ee137c91c87e10fea29dca0e424d84a20c9c316814d0f3609342c785970b823b14002862b01421b941dd458f84a20c9c316814d0f3609342e080db01ae19340c581910c5218ac795858e8c5309342cbc3551469163e002806f00da01ac31580a10b1e40048248efb0b1a3f1a2c7c07100da1a8c2cb905b202a3fa42c6c0ef122600f47844251864e18b40a6879b0b823b1448e916b000a1ddc06d80d70c9a01c4036830f04a218ac92580a10dca0eec2c6832b0d4640522c6c07100de01b485590010d3e163c3f243bb8c561ddc2e0807100de20841dd89ad14861b0c33a8663256a29021ddc07100de17944d98a590d8619d433192b514ad0946316814d0f3617040028a470bca3b1448f88b90c5109362e08ec5123a45ac48f88b9000a036c06b864d04a2093452385e50c5109462e080db01ae193403782512b6e28d2128cec5123a45ac038806f00da18ac92580a1220642741bb86e5151e0d2435e8a26849b01bc31587c72495081633e936e829b05344db8a74829b18b406d80d70c9a0c9c037806d029a062c102950d141e09344ed8a2e849b062c09785c10b1a2a844e193e104a20cacbd842058c5a267cbdc414d8c5a036c06b864d13ee00140a6950d0bd228ea0a6c1910b8201c4037806d00d6018455097b91292283ca7f85e514c208141288949000a01c4037806b00c20d5451789bf029a09341958efb22b23f1a126c14b061e14f475893e1026e0932128c53d0efa01c4037806d00d616549268ebd2002405446184ed0d4603bc45c932b236109360a691231e7a3bec0a6877d06560944126924b2a1224d407b84df122a0eec90d42059dba3f04824905b1fee00f4099820493ef18b42e0806d00d606540f889b72f72283c4e1858d8b1a29824edc315069d270e32d8fff11b526de316950d133f17a453348d989da10b408881d5112646740a846ff8b961e6a102c58f0efa18ac32d88db11b222e48b582052362492c1da87df263918b637f862d142d258e07788068f8f270c84e46ff81b6035c326807100de01b43e3950d0f361df437f8a0f0b96450c85b901d0b1e29dc4cf89d88dff543419386ff0efa01c4037806d0b96450c85b901d0b1e29dc1b8806f00da258418a89b706a51f1e315879ba9ee27b22c6c5e529fd152608885490b290cb624286dc864f0c9c3e38963065a172ca7b432d8b1a0c9c31689630b1a0cb43e3879d133e1e6c050806f00e21b9435e49b786ee24c24cfc383133d208629e891f123a249c45c916b1182238446393eb236247bc43f85930cb2196c09a83b5039613b407b81f7104210a24cfc06f00da4ca22c6c9630eaa1d8406d80d70b1a191c8d486a18bfe1ed22cbc07100d63cf43518f4e8b1b035c01289e3035e278c19683270f8e258c3b893770c32186c30284210f46247c49388b911c219646f894f70036032405793eb236204d44b484b3095a3e92196c3270f8e258c196858d29ee165c3c797be8b2f1dc43c985cb0f462494478891f0b22075c310859701ae00944f181af07121f4c37287930f1e1dc49bb86192a261aaa2cbc8b90b964fac09a89610ac20014038806f0b2e2a3412a8ef52151165ebd882551c75045e08b81110ad116364b1858d0c5618b4193432d864e0cb42cb862b0c5b0dc44cf462994c64fac09a899e8b2f258c2c6d4f7064d0cb619387c712c61dc43c78793065a287c1878a6f0fda0cca196c7930f1e1edc19387c70ee2172c31686230c5216345138a79061e3b14494891d10d60ccc2cb853d065a29622cbc2d3118200142cb87e5077610a4449887b06fd16363e385cb064e1dc42c687a3123a21ac4608597136e0c3c19986a12b3526de3c9837112c1163631187930f1e01c4037806d0a7a16347fe89b7065a544a4dbc07100da01bc7fe8793144609544db432d8eaa3b02193c96313da0c9c54887c70c42172c3b887a3124a2474478886b13b6411c3c989d90f1e27f43b88333065a1d3c1bb87d30dca1a9a4edc7710f1e27f43c989d90c4216447e285cb0f46249447883890fa61b94355432795221f1c4b189ed0b961dc4038806f208e0c9c85493271d8a179448e89e911821f2629e8592864f258c3e38a91208e1e4c4ec878f13fa27b42e5877100de01ac3d1891d10d623044fb859513b63bec3e287c91dfe3bc434f83270fc927de3a8858f0665276e3b887c712c627b42e58a910f1e27f43c989d91c86276c3d1891d118210944a080610b2a052c4fb909913d127de4b189ed0f8e172c548878f13fa411c06d80d700de) (q (ReplayFast.packedGroup 6 0x34862e0812f027a065c3b5842b0ede34846b887590eaa17042da86210ed61dbc5e4876d1b0208bc0af830f2fbe01b40a38d8906ee1f9c1c48d969b131d643aa85c10b6a1dac3b78bc9064a1d5c3ad83b11c821f3c1b38365120a3dac36e95771b1e362412a8e6c9c831db428182df2ef64a8c1208e590cae391a690c30f0b8204bc09e81970856051c2ea87790f422474435833306620ddc19087550ede1d641b88d210b6a2cc2690c3b10492065cbef806d03d63904c0a84f50eda1dac3b784811a4160563b6977b3027090472f4e418eae1d5435f442b8856393c3298e9a88571704097813d032e067c3b6876f03d616bc2158355280605ac7948b311c8e06c47204a7d81de01e209ec13d0aca393c744917d0cae3a5209ece4f027a29f4c08c17b1cfd29f632b842b0b821d543ac85bb0b72604487b8e231d2a38f407481072df604442558a7cb02311b474a442b8eda1dbc5e18d6d045e322209ece4f1cbe17043aa8759301e112473f817b1c7a0444bc3881d104a20e490888970cae3a548be846d1d123a3c2dd83b5027a10aac07c76d00a2090c106824121ee4b1c15e580d84562fc2c05c6e526dd602694d8820b00f130408084f10a65601607c82f4b0070c848ee580185224fd20b4c7550eb218ec0b485b8afff3a2402f97e8affb07fc12fc2c704bd3a4e05482c09c9b4a6c03e4e498b82393472486530cae3a4abfdc4c5082d0fb623f848107da5fe6265933eafef119474457e38eda1dacbf18b60afeb0754b89578581e65e12bf8c76b2fe15fce3b697d9afb2326abf8cca30ed61dbc6b8813516955f76320930e937f5f94bee87550eb226fc0714421884229d2bf7c76b0ede49d43b685a504624b746c052bb8f661db43ab876f012a00740178091012e031c06a92bb0dc61054ab78530afdb1cf470c97dd0eaa1d648c780e30a0216d2bf5c05310055fa63b6876f10055f9e06f84f5231d5f963aa875903c207742dc57e38eda1dbc2e88b34afc31d543ac84350b6a13d424057df8eb65caabeec7550eb201b403885baafb7149439e850109015f6609a8b42afaf5ca439e57d58a5a1d12be9c5030b695f46387924887db040407d8480827b1dac3b7856500920ed41f6813d1ae22f0c33287752569208e3d9875901aa5d5c323438190460cac43e8380af9f10f42de57cd8f2e0d4aaa0d54127b95f2e33e86dead1b1e0cb4657198e0a1cf4b8c873eaf933bd4797873eaf8f427c805832b21dd508e33686e728455da60f081db13c55a2e1c4968b1c3a4744bb495de94cf1b9c5339498af8b19f438a86deaf870bb451343cb8796181c25457c1823e00dabdfc38907595ef69e29388af631da436191f72f615ee638a86b8a5b3008496c57b185ce0d0413457ab80aa02d2bd2c7151f2d5d9e30e84070af55bf6b7e8036ae53140cbb350978f22190c3e8507983ce5ca2810c78f0e2a1aea775c61b0c1d3aa68108ea91dd54086810827704ea41e2810d06f04f2425a0e9c1cf03a6408248dc2c912355e86105933caf3b411c13c9048af2f291c1c794d507565e460fd937cae971534b96c79902c216eab8ccf5925fa4742b74c62510fd5b7e3bb8623236d0136026974aa96705c49d653958a9a4e5252dd4b30ba6296ab59c05d0af55a668d891c98a7a4722a34c54528d15a0637486cc939327241b554f785220da41b28765025202f437151598a064562813c67d2e593d86a7b90271ec13fb62a68fecaa4b1bbc3bd91b8aa271c0c99754ff812a0b9492454f7837a3d827aec1bd03623d72a73c493079d52163af96e8a0570234045902aa8fb082c1a294108fb313b43ec541f8b165e1aa0ec041076e12c4a9293e181ce01ea9eac1cb01ee204299ac7230e4e140c3e84d8f8dca363c3e78d969eeb18948b588c92d321ef271fd7650fa1383e857913b0d46453a706ce0f1c7e06f47064e0f836e06c47074f539eea3d4a7dec02301093dd67da81b31f793d867ba81b11ec14ca622685651619409e0db9026a50f2f645d182311715490e114822b197148f6a0f8738980f48f462b8229180d48f6117822b17d548b602895a8950f2a1c4ea82311425411e01f9046a2b30bac39450bf84de09ac19e91f6a16f00bc20950ab8cee42aa14ac719052a1b7a855d71d254542a627d94d6a1330724891505b8bda06ba824c01305e9411e13c8076a03b0b4c44e501588ca26e2800c3b909ca10a27ffc03b00f13ff627895cc9f8b007c7e24ff780be00dc1fc82449fd302340458f5e9f8f080414f88509f8b00cc2094805910a20127e0c0510d2a090a7d2cb1d0c4a2c427b5c21305c209a27a7c4f9078a111a79ec3bf2c853cae27784e30cb13c26032806706651f7e199815100ca1f7a77fc49726853bee37a862f0f793bd6174826e9de30bb439c4edd82c2067275ec6230cb53ac626e851e848b017c1224e4384ca08fa71dc5cb1ed537c633f843b0d7d2a8629e85c728fa15a20a8c32f066607540a84a9189f61282547c7670ec216e2546c6e91b8251aa53cc51107ba29de39994910d1529be8b68a632b69299e256873294c70ddcbce4a598d1e1c1c36e4a5789c20764b594a4783f20e341d54a4391e224e244dc89b0f3d29062ac85ba94770da41d881db249128d69d8923d27d9215635a847e8d4b1ba43b9866d24a645b49fc960f123e24940ec824711e2) (ReplayFast.packedGroup 6 0x9aa421c107108500461659238801b137c0e484510b1600340089412801b1144006587f89fa0b7cc29400d8392162c00652a589be112c952587d8cee1a62c3dc129025661cac3cc27700fa001c12e58778bfa1ed2c3ac4a90946186c30858738d5e1adc3b4415782ae467c41058718632048c1a28366ae8b1ab4ba2586f8f9a1d7436e586d8f2e099435d484789c60b5c91c407d84ee0932004c847243a225c3f88429001201f2006c00d084d61ae22592f2b0d31cec29b504781e2411ac33c1e72571619641288970859618e2c8842cb0c30ac418544478a02111ac2fc1e902d561760ea9850a5670424959585b80de0d0c3b483c1024e458c2af585989ba0edc245585785d214043935855868a0eba7dec3b90851210e2368fbd22f5098e131884329a154de3989536a427484c03d585380d604140715851811a0b3c91c584f89ee1f2c326540b8782502ac26c0f300f554aea958084879713ec1e54ffd897a3ff27b0c60b234d3cce7b08f3308a644ba7b0c44b089e3d127aacf611ea916862d085990ed1612e33286a8a77330449dc58498f3216e2c23c5450be561163b692b082ab07242c58154b0270234c0958438b160012c20c05f082d514e0739452aff701643b6876f2ff560fe02e8144aff70efcbfd4eb1895a3ac2c1ec1db032d1e0e3b5876f0f06170c2e58c948f071db43b5876f0b86172c3c1583b8b12001292fc15f20f23eda28fd25f0a3d60e6a26944b057d60c60c98e7eafd33a24aafc0592fd1504e405800d1f1700542134f59a0fa427c13a8f1e9d5f3e2ca098eae8bc33d643b5955f0f6a60c42f091cab04b59dc12045e189ea60942f0861b2cde1932c1bc21f10ad3f26325972101c53ae67e88eb904ee3f22c1ac5450b2560ceb8e87090e7d60c63c5875f09ea4644326966f03ce3bfaaafd55f23961e2c3b0873d0e0e3d64c17d0790c9960b645e88eb0d15557e39e87071eb2178432681ed2abd468e08a91a2b057114c2258f34b0530414c13c053010960962f08644ae334f3c20750a9898617f48544245882a00d41224f59a8b21c14b8c8f590c425432a62c01d005a5312bf8c01d005a5fc4b9557618a9a23424e6c4650d29257e049976092af257c1b8895692bf27344af4a538ba2172c5294e2d9c5a2372c11c5150cc1608629e85c70ad127361b989ccb03f149cc0a495786de255ac0ec61d080e5d62c0dc4011fd960661b88984b02f03e47e354c5847e3b222f9c487298a17cac0ac09701220ff4269572181aa034404b80932e41604e16787e0b01b1d843b286b8afff026c25d57f3a5f21b827b9c1b71ee55fc611f97e58eca1a5a791c7611e450db604a809307320db2980c09501264c02bf1c0ed095e147abe9c097012a1b8abe8c89727a95ee63b2972aae871e3c33e97b8ac1f155430b55778dd2583aa06c14102b6176c0cd4f418c3a101c7a093aa83cb0acc16e836b03ca038a971d2e1051a581a970c037035a57b295dc67700660a4418e936f25de0dac27e81ad09414a8e04a809725dd4a5e206940ca39f0a4442b8e6d857e396607f80ae9ca719ec11d93aa9c930d8c3b44e418c724a4a690ce071a423a52706d26f120504f609e8c949b13114c22c8d889b1f124436e4d89affe3a3a690c4531d1d33a61059788827b0f8c64240059cfe04f41d4800499cb10d42dd425181e603c473a4005827a063400282511c0e38f473c803d01e201e43f8881b2fea0e94740400584a204f42e087570eaa1dac3b787590892001468f97e50b7616e427f8e7f031a381c22e845b1d2a3a2408592bb0a6e1924be8873f252e1aea5b4c11102a509860ff827504c11e0e6c0822f1791173e5b1822f158110ae27d85030db9094609e81771cfd04f621582510f062da43b5876f24ea087c2b285c1025e04f40cb806d0eaa1d64bef85cf2fee4a440af85b509ea5dec1d882bb05820404a0a45cf8b9e170409e876b04a21dbc240927496d31db43b585d119722e8c1158bfe8f071db43c1981290db017c97184148f0704f43b5825108561dbc93a85cf0f06170409781972fbe1dac03687550eb24a440af85b510da38348e786372ef60ec4482c361057921b62e083ec8f071dac2e88af08b9f09442e0812f027a065c21585650ed61dbc93a97f70ed639242d7929084a33394482813d085633a412881350ed61744bf18331845e2afa128c5c1025e065c0af830f2fbe1dac09b81350aca01b40a3875b0b9e174497097e32eee21b4128877f0f062ddc5b48ee12b0246a2128c76b157e1db43ab87550eb20cc41998377049209541d8825116d2090421c95772fa65dea674cce5120a10ac09a856515665fc4bf98779045e4a12672c12f0b8204f41aa819e920b241421542519bea391c1288e52920b1dac09a85d1160d10ae2e0812f027a065c036819f0eaa1dac3b787590856241469083552fbe3394678815f0b6a1884674837722560e246794ce98ede2e9c3b68ce9045e1dac67887550eb60ec472087cf19e6494c1b7891f18060d94473829128d633b2690c76f1912058462849058b8204bc09e8197085601b43ab87550eb61dac3b78759064a5f7c6908c89192a057c2da86211b12363c64b93f90dca0d9c1b289051ed61b74abb97431921363e1d8876f0eda32345ca87550c821f3cbbd980d1c8136263b7876b192a0ddc8958389192d))) (q (ReplayFast.packedGroup 6 0x1d7c2f293c927ae0fec1f896430c2a079c326852509fe12040c387b1198e290e2e59112846b332464f823523aa331c9fc86e52f463a5a353c143080615fa32fd7a326d21b9428295068bbb4d949b885050cbd09fe18a8365289a40da11acc9f046a32d42ee8cc7198a33245018a0704fe32f437780a10b8217542e88c6f19224edc200814102864e0c34a427f8bba331c3ca86a70cea53d413f86b88d4f331421c957c8bbb331466486a7197a35d449d88e1279a17042ee91ed18dd1a9e3c586a70b3a472a353c67529ea3f8413fc2e931d108d664f8cc5046a32f43ca8b9f04fe32443538c6f10e2331c2ec91ca8d4f332497a8c810a2a46e437286a69027099410e46a788721e542a685d70b7607ac3b78a03140e1a9c325958101c255c4b4846a78ede4f249eb811b08060fc4539427f998a1a246648a03140e53c463786a70a2a320413f975b22b2140cc74924725820b7c74b82bd057602ac121803525c509fe6628cc929e231bc353850d0a3a14145008a0510261ea46638931014247a437b8731123e249449388b9278a212c47083d907ce196c0e58aed247206fc3fa856900f2150c13f828103fe486a409c4390b82174466395a31fc25dfc0bd8eba8d4f1e5435385c10ba2472c66346a7a36a1ea46634235999235d437798ef0cca54945218935126e24e428688e711d21fa49f6868b0d4e1cd4025986b03fe223c40982a9046963c63a7832eb1df1bbc6c28d74b1db0fc42bd58ebab020d9ac74c5030e51639e377916cb1cb10e43ca854d0b693bc677883b2b1c74f5c7fe9380b1c30e0c1d748778ba621dac6fc6652d19631e1e883df0d2a32d2a19c4f7286560b68f48cc89d3f0f8cc168e9ea6e74dcc307513d880e528279dcf3b2279377ec63916106c9091602f82449bbb37746ef86f91bc9377637486ef1bb963766f18deb0dce37a2c34c4f730d1636e3ca85bab1b319b437c86a6b1af07340e58930b1ab0ff434a4a438cca35d45218ed89b831ba46e094b0b1a71b8c36e98d185ca1caaa3dd47b0e6529de3778a76afaf5f5c3a258cf8c3a15eac66d3451db5234633a88d0b19709bc1738364b1930d6c83e58c785ce09c2c62c8cb11b606fc32d58c3862a4ea2c60c6e5317f0e2498f58bd87122eee5dd936aa91318e49b547d58dca1cc4a4487d4900b242c474968c808f011c1f48805013d3ee633187471f721b7ac5dd8890ec63bfab52c5cb2d4962e6c4386baa10b172c7624ffb848249f41214fc3a47e1b8a7becfc320863df47fd9085211212bc34f47c3921a1f0ac5bc53d0eee47d2c5ac76506320c5cb275299881608f4055968303560afc94c82c08a131754284862f236962cebb2909726f962c638f87ccb15f0ff434d4bbb875e0eb4b9487ce97672ecc5da8bbab15b00c401a961521ba1052c55cc6b176f318c1f18c64976b2ed45d983db176d2ece5d98bb4ad07136430d84a909a557ee3749694abbb1c147cb442f89d6164421755c18f1e1f42a99c4f1094153662279339a67220828fbc06304ee0b1c912516fa5565c141b2501188621e642a6876f080611a4608940d23e647dc01b4ecd823a06ba6e4c1db035d287607e8055015d22964528a1d1b92176c6da4dc9943a3b342ec8db186e2329250ec8a50c3a28742f38d6a943b229450e85e70bca354a6b3c3c70885287650e88a50c3217042f3850f2bba373250ec8a50bce37a2452c8a50c32372430e8d670b8217942ed8d4d1b62143cb6f48a59d9a22948b784871439229630c8ecd114a17042f28d390bb6404469853f186e231d2452c8a522df18741b88c86914b229450ec61911bf0dc465848a58b82143c45284b711be1d243cf89270382287246fc1c103761984a99916e914b22a445288ab1242232446f879f0cc206d43a4916e9d9b2dc49f88b770c3a2cbc30c8b59090e536458e85d71d9a2d32a6cc61d165e18645ac84870b82143cae085db16994fc630e8b2f0c322d6424385c10bc6176458e95fb16994ab62ef92aca60b1c1498f50458c4a4fc2820c6e3057e13f4a6c503f8a1e5a0cb7a4ed1892e4c12766c5cb20213b2e342988884e73b2c1398ed104ea4112139c27904e63b32765d0411d9609dc81f58a985220afaa7cc5150e6552d64738865296a1a32846d0c1211e09d47a84edf9dbe410c846865521113b7ea7c8edf04ea412c32a90bc9dbf3b7c32a8f4ca9f353e485a58a7994e2e645fa8f431951629638287ceb14755c49fa8383024651341a947ad8bd21e343d6556982ba0c54ab458a18e060812978c70925e1627e1f1868a86531024194589d8cea421aa2fc51128bd626e21c94f4b133250cbe6542f812e13eca174d9b8c56366a170c34d05c2084c3cb826aad13079cb4458978ebe1d9c1a65895860a0eb279dcf3308b23cea53bc66514ed46160869184b127176c9d658918dce1cca9edc40127b615fab5ec5452d79623e2e38e9eb11b5f2c15d86e52925622e14886e2b113125c37158878eca1d741a5588589c2076444e543385d650ca008c0f50021246e0de891aaceb082ca2582412cea52828d3c4d3234e186c26c52638e461cac27e86e297733dac18a8bb90f2e498a5dcc2130ac51246248932e898b13145dc5883819a09a2c40c3bd087d61360208459309914ce25e8532b0c30b64c3052139ed6480c15f426184c200fc9095413a3ee) (q (ReplayFast.packedGroup 6 0x19621fdc3fb046a327c3bb85cb0bea33143cf8925124e1fa447086590c4215246409771117515262fa8cc5046a327c2e587770f3e249c47086590c4224943f494f90dca4dea1fdc3fb046a327c3bb85cb0bea331428a8c810f3e186c49388e10a92196c31089f7a0fe183a2a4c235193e172c2fa8cc50eee1e7c48f88b90a3231bc2f28c91236214f48fa8049123a230428e86550b2a15240e481bf02711c8633286712c590fee3908235193e1ddc2e585f5198a0fec64085150f3e249c47086590c424dea1fdc721046a327c3bb85cb0f3e247c49388cb11c227dc63783fb192214f48fa8bfb19563af493581b115d92fee390861b0f6a1d549a749f78bea331411a8c9f0b961ddc28c88712dbe188465588bb97f61f32390c235193e1ddc2e585f5198a1b943908c6f0a3256ea390c6e5046a327c2e585f5198a1c8445d871f0a0213dc65e91f1123e249445c87e929f232041fd8c9123620f4423c47218dca08d464f85cb0bea33141c8872105be32f48f889250fd253e464083fb192208d464f89f70c42188c3e88cab17f71d548ec49f7846a327c3bb93572f7522ee37285f50e4e1e3c11a8c9f0eee172c2fa8cc526d60e24bd9862124aa42923dcc3b105da5eca11ac5f51406281c3dc85c11fca31bc45d8c910a9a27dc6638bfb046a1e4465a86430c7219047769057255a1c84ac080e303f65de282bd76d0e4d32d63c887d12a0616d41c89684846b08d4a81872297f71ee44fb8cc7117632442a685c117f6316c7cb823527152fee45d8c910f7217042a68fe518de27dc66386a70bea331497a8c810a2a280c5038779317e332411a9503197a1bbcadc947b0c4a0ddc74b8cab0c324e0497183bf27ad27deb6b87b891771ee42e888ba8f731ee457648a98dca53e23dcc7b919921e445018a071d2e0e249b590970c721904bbd976d076207ec07147b98bea33145018a07261e1bbc65e8795115232048a18cab0aaa186ca64950723aa27dc9ef860f198e1ee4249879f123e239c1b98bfb0356415cbbd821f253232d4346866311661da43b78c91294e52a2459c3631166578a94cc76d0cea556494c51438c4a541c4fbc5f5198a4c3c3778cbd0dea1bdc2c28a01140a47546638773258221c432c865b18de24c49ea85df0872225c2169142915317d4662930f0dde32f43db9507115232ac31289f71175541e3db823511754c3e3db85f5198a47546638235261e320428a89f72c82189465e88a9195552a663785df29514c3e3b987b7046a1e7c492891d0fd245ac1b996e90f7e2fec65583770aaa186ca64860f09264c3a94cd29925c54c3e6628a03140e1ccc282851925c631bc1ff80ab2d054b06ac288dca54b0c24bea525583e2197a385c70b1f2d197e92a8ec48beb3a5c32f93710bea327c5018a07254a18843158cc913c61f4c0ed9790a54b3a5c32f989526e207c42fa8c9f115e196c46e89211d8a4a9232fc5f5193e22bc74b83830712316c66487850c56197a81fc63d261d17d681f8c6f0bea324498b8c810a1e3a5c1e68cab1fca4b04a67d371279b5e8c9b484f712454b061bb83830712316c664877f20b31894a84503f9d2e280c50387a9198e40fc2e085d119224bd42a686a720b147b61828ffb2e21416618297a326d213dc29680af25fe0af49b881f929fd40fe3d48cc71d2e280c50397a326d213dc29698b3199208d43b9865f0c4a32ac2aa92ff00064dc4c4a960f03b653fc0bb94cf0ec23eda2fac8bb1fca280c50385f5123e47c465e9773305917d67f2903f0bea320281fc8b9114e143c1ed84bb0ada070c57645f5919622e47f293171922529465a876d207e33243c887b50c362bb4655936b0a7e476c31081b90be940fe3b68aed0f6a186c65594550372476a7f2c5d51177475466348a98f2a15548f685b50bbe1e549b58cc90aaa47b42df85b50d3a17b463788a907b64162454cc6f0b82145425585851fca510c47c903f115206fc45d856d20b3176c6484fe58e5e14bc63785c1224e3f9464885d9198e1dcc44d4fe58ac246bcc1f8fe5037e05e482c51ed89561e5474b8a03140e10f454a960f03564dacbbd8cc923da0ecc1d6838506c24d1c15e51ed895647b4952c35b198d47b664085150aaa494c49288990fd256cc65e879523da106c21c8a9518de183c2ea845f07b6186464851ed8b6a05fc2df5057a9925dec16082bb0152415a8efc789277e53d47648fe185d240d26a4d26b036a3af211ac62119921dcc11a4a7389064b4424049f7998a332428a91b4915f172c2e48b9f198d08d611a85850c8a33245008a05115e33145398c6f1a92331c2e58e3b1d8a028448e89270dea1bbc37b88c111c2472c2f28c910a7a27dcbdd8fe10cb1472e2e58ec5124e238432c85cb1d8a247446080a10dee1bbc37a8e3b1402281428a8c8127b2324429e89f72f763f862c993d5112e4a926a4ca73173f59646374a73915e331411a8cc910e2331c495c51906b624ac49d965728fe32f2495c5c9125522be11a8cc9115e352466385cb173d22be11a8cc90eba29cc64885c3115e331c3c48cbd2cb231bc21198c72d3122be2e1872f1402281471d89f71d8a0284bdd83d1123e249c16b81cb0d2a22e447088c7196a623c32c8f2b115d29ce6648a7318de17245cf93ef198d2e7e76280a1124e1b9447091df0cb129ce2c286450c32) (ReplayFast.packedGroup 6 0x447489d84dd302502ee26f80ba867b11248be846908ea071c17c832501ee07240f88147001a014403582e705b65dcc0518657022245348a290cf224a1394c0942f981ee0724032820b1ed6480c13492051e4a033416182e90d3a5e0432b9145219e44948ad84df011a1cc442382f9246e0a7415080bb098a3eb20e3c1c9001a11d4234917d04163fc48a8913f0222162c0e38f6b240609a486690e705860ba404680f5101613b48aa41c7a2fa1124234913f08ea45442c5800d1fe2507c41288971042452c0f8814700a201ac051c20b2e2a0c641df98450486066434983fd067a1b6cb7f87690b2e1574aa7400da2fa00340c3910e801b0034bbf97ad2f2211d423480a30243195c8a240a3821e072407b811d0632014410584df024251348158a06801b01ac1058a172f5a5e44192977f08ea11a48be844900a25de404980d3288a1a74006913f229613940e3400d8146021c04981872f5a5e44192977f08ea11a407b800d2209028e06994450d3a024404997ad2f220c94bbf847508d245f422480c3038e44fc051829d1e09071e05d8893233a0554966903c817710b47de858b2299028e05d8fa3227640e425781b3038e028a006c1c909be00343f0811520795e06bc090e082430484a038242af5b05bc0c3900aaf2306049019205030e0eaabc0d0e7001a43a2bbfc181030e414abbcd49704855dc6bb892b082af162c0ab57739fba3fcc7f88feb1fa20b2400652b180a24ac2bb8cebf08d25282bb6c20b00a201acaf4960706ca090c0198679062a4e2cb4453b7a76e634a14fc7a1123e091cbd9829f0d995d9e267933ea8471dd4a115761b11613f49b7575b80ae090aba5c2ed306d5ca66b78db30b86364a143c203059a0a1ab87c29105795c06037803704d609a42ae9406adff13f4b7c94d70aba5d1236dc0971ed651343cb8c110db6129cc3896d7835a15740964f0d812a3c32698c6250c4634c2b5bc6830d0a49dab1ec4ad0d954ee68dd963d273d4d6e1c48364a3e347c49ad95f6a3174ee48c5566d839a075c7fc5609acda582482f569180ca019c80156098ca25822b44d8830109422e117908aad0b01ac02797c0acdb194cb045063a2ae418c32b9152ac9f08ac1178c00ac8315542dc49dba22e276c84f562d994a171c64b55f186e22b32a9bc4e32a6d57be3e797290fa156ee1f78c9080ef00f40778076ab7302341629238ab47043429b4ddd9bba6372915d057245620829c8d3912e82525aaccc2910b2d151e26a854709a1561627e94d6aafb1994a565559aece1d8c9d553d98bca4f62a9fc77b0c4a1f02a9cc2cb1e56216a956c791077a4ab4220543b8a2a1ce2919c70328750bde7eb923305ed54c62e891daaa571c549975525b0fa08d2a84c1032551541e2ef8196aa035354b7c9036a16f007485b54c98ba22cfa9abc0ed26ad52f61e88698a95319b4b46543389fa1282663ccc705814f7e9ef8196a7c3024415c5391a7221a529efc033004605129eac01b004a01acbdb53b9ae063aea9dbc719265d4e469c1823d0d354e2eba0964ea43f034c608921ea70346bcc1f521f8f32487c9dc52e581ce4b929bdc4e924814d5e25784dd11294cb63b283192c9d4c3e23886491d754b061b88b6ca55b19043a54cff8ef21dcc67f4d15ad921e1468a52358eee15143119234a533367c6e652778282050c01b52558c32638a8fac10b2865479e3bd98d8918f171446351cb8f2a4ab28c9c319314545660f6984ea28713acc31400d81ee0032894c77d2721449e3b79760a1ff1dd4c2550a583925c3a655ccab23f5327e06e8c9ea0af1394a9c5021895a6162353c5e50d4d24ae3ab892a8f5b0434c34435986b21eb27f4c2b32bdd3f9635a98569e770414a954f39812e61fa799c61d2d6d3cc63e591589e5b19f481042958d020a52785c0e71ffd3a5e18282ba904703444114e2d80764f826f8c5db2e95379e3ca8df093fb13c44fe462989fa18a24a4c5871291291e1aa8a469acf175c9db4d398c324e02695c7912fb933260448fe8998f0404bfc4cc587365db265ec06b2f0132d618c96fe99575404a5e4c9f872259b2648c61b2e01320631f927698df0c5cacc4c5b9a5618ac69c49b9a32a26e426a4bfb81fa4cfa5cfc54d2f5a06ba576c0fd015d166627c93d3232a1664c3996049543182cb444a3980b6479a503c26d04d60c9416187e08a6713c42994a058c16464a501c75f1e1528065008f3308aa11442268f3094032804501845b08ae3ce2501d12708ba3cb2500cf3b225124c6a9890fe92571d743b28d66915f0b9c13746f587c61744bde45f58baa482c46d88dd11ce24846f394ac8a9354fc3d243fb8cca57c451c989e86eb1e14211866504aa1aa211ac235193e22bc11a8c9f07f633243158549198e17d4498892b18b60dec66280a10efa1e7c49388e10dea1bdc5768a01140a46d4438865b0a3a31bc44e8e97053a472c1ba81bf0bca2a84648492b8bea33141fd8cc90a92331c11a8c9f0c5602843be879f124e238437a86f7126228045028325236a196c28e98d72659152611a8c9f07f6332431585f5198a24ac5cf43fb87f6331c5018a0706b65a2a1fdcaed07f61d642a491d9190115262fa8cc50a2a1522304c7670ebe4dac30491a895db08d464f87770b9632ac3cf891f124e232c470926b1d7a06d457648bb9c5a)))) (q (q (ReplayFast.packedGroup 6 0xd0419286af0b3243547c98fd92016414c15593368b33397c2cc8f7c904b20947c880f91f09209607580ed21a11ace1a18825087e13fc8bb86b30d6e084c445817d0d59222eb049062904b084cc6183428db73e4c0de90528d8f013cb4280c701091ace109834302ea1adc356c31506990d0e1098f3b075a084c79d82e704d2008404281030765084e0c682130042488c1aa83428c9f2c4c1b88c6a8b4b17442d243439e760ec2109c19302f6061c35b86b500d6021406380cb019e10fc10980310ab25a2491185b9182204b4a6a8215835a192a109c193030e0214067843f0b0a032c063806b006e085410998731c6e001474c42138426085421f855522d20daa0aacb9f06d502ee7648414801b01ac028820b308a00340429689018e0334067944501761abc0aa83bd18220cf421f4121a26a4514225915081770034028820b2d120d5c0358051041661140069689010a031c066944501761ab412181550c9e1e5c0908315262904860358051041661140069689010a031c066944501761ab412181550c9e1e5c1a1950907ee304401b968520e20cf409581210bd60662327c3f920cd0d0e1a18161038e616a05dc20b00a20034b448085019a02eca2244dd8112023c7b3414f8f3216ec75d876706790036006814e898b207441c83ea885b1ddc67f4359a2c6160219ed6612df90be66ed8dd71baa49146de42c59d763f02150d2770afd074e3bb96a4838f1da40abc55d0ab600da006c00d0416055602882430cea3f020a9c43330f600da0a7c20b2e0e5134028976d047d048693983668177082c75f82428147073c0ab400da2fa028c006901b22fa05ec887400d80a2082c121815305d240d410596f90d5a1a743598121029e1124234800d014602ec26f8051308a01ac1f983fd038e025499694972dda5c040aa985b1f6240648038ff51f7a03e444787ff03a63d6c15a804c83a7010c0db9418838f10041f9820b02a65be434e8121029e1124234800d014602ec26f81c7012602440e98fb12032401c8028ff51eb63ef407c8043054206dc880888e83a7014401582e9206a082cb7c869d308a05d4a3e817b02c20d0cba2855f0bda4314162904f21c6436c07b82cf03a50b1607c82c52212074e04880870126137c0348fbd111e48dc44f923920ae12bc7ca81d11edd071e1f9815305d240d410596f90d5a04840a78469014602ec028984500d64cb4a4b81c7024e41c20e3d49707e65be4356869d05d2137c03484492032401c80296ed2e0205540478fbd01f20b147fa9237247207140e981d10a06193c3e5900c82a704840a780a308ea45f40289845041601ac3a181532ee2513413580d304860d6434984010b2e525cb768159203e40648039023200a1b1c3988de51b5a171c6c641538242053c2248469014602ec1058f2502a611d43d7846922fa1d0c02882430d26100455190d5222e444c398972882a73c9434e820b04d20b0c90284df00d206340bd8ff92032403404797d11f79053e1058051029e071c7b5826901c2090c1df8152838f0efc10580512ee2513413580e10486054e1fe85970945053e1df805100d6082cb8a8097308a0ba481a8c112dfe0ff4958412184160144035944b24060b6c121977107e60ff417c805108ea028c0a7815324060034105824308020ff41f9967528965dc43568359056e11a4c22806b02420ea41d38175312e3d6c80c907131b612bc5298a4c82a741840ba901e829f00340f88121a4060d5471a947d075d02ee80b817b2209028e006847508d245f4224820b014602ec7b5920304d2481479282e9024241740c6910482431a74032814f09be054c0e3858b085a48dc19e8fcf1fa204847ee433dafea41540c690ee838f41840c6911282a7137c412881f112e071c2c5842c829f3fc48a8912122aa162c46c40bb801a11d4234917d08920144c22820b00d60c9405d8ff122a244fc2c58b69048620941f983fd112e20848a580972e2a4cb436d96ff1d7e165c863826a81770c9423a84690892082c028806b0176158ca26826b2e0e5be406980e104860fcc1fe8597292e128c087814f22924384864911d09c603e40ea9812829f0cf40a9814f0b160754892433d89be0194412881f112e071c2c588212196438c090911e838f019487490cf224a048607c985c8177028c23a844900d61a74133812109be071c41288970176450c216858b20c2455c081942e838f5dc43568325001a11d40289845041601ac9668243038e2da42c581552079071e0aa8fba82435dc435682670d3a0c94051800d08ea11a42248051308a082c035905d228a3fac081818d04860fcc1fe812102aa40e417c81cf259a20944458897227613740e342f9812e13f4250932d2e01071e088914500d61b8c89d8651228e140c0e381e1268e13140768fa2838f3a9c7988fa30e5e5f8a0aac3f30126525c095907082431e5c0a38095265a0d3497d8651228d028e006847508d245f42248051308a01ac0e382f9064a028ca26869d2ee21ab40aa8913104a225c090869d012a137c05d9143085a0efc36c858b20e20f2c8ab41559fe63fac26f81550b166192051c47503e2051c00680a32cea0664939976c814711248be846908ea071c17c833d288a1a7419280f7039207c40a3800d00a201ac0cc92732ee604444898825112e028c262c0bb2192) (q (ReplayFast.packedGroup 6 0x6c78646ad80361ab20a7c01b029d471600d976a838f006c0e341538036054a0abc01b02ad2e7e00d8b9e867b006c19e42a180360a828c7c01b2d6d236600d88d89473006c51c518d803657ba8b4c01b24ed458e00d9390a2af006c90f514980364e2a8a1c01b2d1544ee00d91f49777006c5dd511f80365f5a459c01b11653f0e00d8fc2a023006c808511d803662d2880c01b285d438e00d98ac949f006c52750dd80365afa86dc01b25e11ace00d86b2a1a3006c91750cd8036502a50bc01b142d079600d81e4a193006c9715071803641c2863c01b25c142ae00d93829f93006c7e450998036551a840c01b2fcd419e00d97969c7f006c71f5063803642aa7fbc01b1fed417600d94fea0ab006cb03504f80365dea81cc01b2ec940ae00d9248936f006c4db501980364df251dc01b1475405e00d9714a01b006cb934ff980364bfa608c01b1821374e00d8dd29feb006caf14feb803657b27d8c01b21b93e8600d949697cf006c5f34f37803650c2782c01b28293c0e00d918c97c3006c5f04eff80364d1a77cc01b25413a8e00d92fa9a5f006c97e4d278036471268cc01b231d038e00d80e2806f006c01b4d178036458a53acb1b06e231ca479c8f32d19298612388f28cbf188c32f49a78a5e103c6a78d1d0d82269a52ccd2f12c23462525cc6d06e22c5250fd49129f1283e3cf924f124a07c43f489eda9260ec24ecc74d313d269e28a912e932f53cc9c44973845e483a1ddc01b28e20c1438283bb0e821ed42958523097e5d944b986dc8777006ca2c87050eaa1d5c18298a50f9a0eec52c874103da0b8c94549878c46261c8ed91e5116e06d4b56498783726314a1349818fd25f0c39a49738eba62924b7c621297525a6018968692c353ccaae495b8f1e3e824a6c01b1dfe06b49cf849706c23f0c37092fb0a56029c7ef494185224204c4540b5816a525402b987c91770c740ad96d68f371e6c1b08efe8f37125cc4486e10cfa4b5237fd39f0ec6186c24b988906c2184a360cd272d8e3502338c7690843006c91f43c998ce0dc458743278bb64f220a6c7150409036e55086dc81af318c68b813516150326b2994f8818318e42dc40718e2a52ea037c3f5319d01b6360879e80d723d449b401b80364754a8686212f3e0532030c66d2999006e00d89a700360dc44a6401b80364a7c99340278a0a46da012d0c329f21884b1d401b804e009430c8f372f6a108403083551496287c3d1891f11721e6c30d801b07a23ec4962401b943e1e6c3d1892711c201ac96287a3123e22e429e93eb0036159a035c07100d65e3c330401b80921e8c48e886b00360324057844900de01ac036837112c225a4187836f07c62604a50898704aa582c19981cb21320364751406d837e256a012cf37064e036c06b936b004a191a030c32700c2545403685df27a90186525814d29da0c9c037806b143e1bfc3d1892711c201840f8865b2dde18841d387d080c3577c0a6403d8b965b7a013c3c90ce2009c1d283550079009e013867100de01b477c83a7069200f67fc867103e203042108449064e05343e88621117600f40308a75143e493a338c0c11fd63fe4193814d004e3fd41aa8421089222ec01e89ed00c33c0c94087a5123a2304435892511e2247c45c8777249e07cc07980610a7a0dc479893eb0b2625044ec8041076a5e1409884df0fe21fd499587d704aa19c4188832f108e5a3201ec99712de25cc3bb87a50a7a3c1448f891d117223049f58595007a426245dca0f132e22ec4b94a0f8cb2236c46e88b912421e945308a752972283a7fac06f00d618847fa87d0a00f4e1412049ed86e227b2210d78b084140160fa87e09ff33cdc012c0d7004a5ed40d7879100e201b48d487670bbe16ea422c25510893fd61d18ea89fd7577c79b40278036009c99887b49fbb1de491e4fd187124dc27e7c5ff23513ef62ff8a649f77187c3da4fb1af1646c27d1c61927813e56a6e81bd1d5d3e162f684a09ecf1dd47b34f7d8dce08d27b3c6e72f653d6e2e5865e9e6f0c9c038806d029a177ca878f46817302e403c4f318b8e1faa782ca1f2f753be6037806b1dc93a9e332963e8e4314f479b466f8cde1c82745c2791df138d614c836a9baf087ca124bf7a1b249fc5fb4dad8a9e45a267fd5b7280531ae56b837117f92e7e1c495e93179287e3bb8779143d04ee09d8f491d1644fa5b4c7750ef22eb2589c7650ec21d9c35f96793019294e242915e827704ecc158f3e8a171bac2858732940f58f439949038eba4e4a46cc76d2b8e551a412c5e527b51b1e12a960a8d6f19ec105869687430e8484b46b3b1665d9498f46af8ba22fc21a0c4af1205084e1a086b504263cec39f421386821abc21e82130d66041c042801d00d6099c07186b72ad11ace35b86b50e863cec0358105087a0b6c042801d2ad2038a357c34122ee1ad439e46ad81264d4a1a1d8ab191a0f6c63e434184260d0c1a08105010a013c356818f31c11ab610986b70d5a61540cc46ad82ea0e9c35643418686099c19290f704261ad403586b3068a0d040818181031e077c042801d01c6136c27984ff222e43547c98fd92226402c41291150596022408881d70b1249022ccc76f1a3e3a621a0c34304ca084c35786b7068239fc363434186861acc87b8213001a0d0408384f30a6d0d061a281990d6a) (ReplayFast.packedGroup 6 0x1802b29c5db0a9a187403791693125571e1b88aaa98d731acae3837315dd58fe39e90150d7958f608586acac772e0c1b78b9aac132e6c1b88ab6ac0f0eb41d781f91a4d58060c2818b075d574606e95d08ae315c49c255ef87ee1a52a4ad44d29294eee9dd94f4abdb02a426a455fa68a47fc11f855f232d579e3c983550695578e33a94f5077a56c2aefc1010579575601b90ab2cc154063b2867b2a0153561b88b66a85f1564a17439f873e1c4ca6a54ff87f253faae3c36f18d5568618a93fcab070dbc1b88ad2aaf3320c11a8487195955761b78c22aa9f1e8c48f88b910ca55e4191554788021a6aa8ac0dd01960c2aa4ad49504d5543e1b88abcaa1b03340708534978717445e154ff8cea103499d4cc7998e1a6a3a1d30f0e8553b63b686772dd9536e38394d6a99b31041b78cc2a92f09acb7c95a099cb177c672549585b60aea1c6c355071a05741a4547d8f2e1c3c13386baa89711a400694f4a863172c6b953ff823e066a61dc0ad247630ea7a7d3ff00ae3d3c269542f8f325d4aa12cb9d06e22ae2a0fc601057950663b68fbaa7831d949e053db8eca4f6a9e0c75d27815056b41940ba3c6134a9edd6770d2d44eebd19369227662529e0c34f27820d329eac679231542fe16d90bea78714ac29180e2a7831adcb8353bb801a11fa966c5e527924b349eb5397a89a511415d539189ee1cec29686ad07614e2e0b68348a713155431d93baa707032c067864aa6fb032cb395353862a0e0cab893f52b0262628d5cac106e22e926d6cdad23554d1e3b7854f0ed14cee3b78d1720e14cde292852d01c54cb69e18934a6570f448d852778c1e1ecc3b44bc38b962f0a1cac39524ed160e697873c87eb18742c1857d0af60fd48b445838c3a154468b91690812160a993c64d03ce1852982c2bb2eb60af235cc7630b4e1ae297fd6b30af94bf63b98625236d4bee3b185ab2c194be62428d38a5e307b407152e3a95e140c7cb52e1862a0e0cac19570829f059c0a752ddb1d60d4a966c3f122d14b163cb82dd05be62e2958c2652c194a861bb8e3aa53f1c7c071511f871e447a93bc38d01c5490621c8df0a1bb155c86e4cd9a3ca43d4920864f03663364492927724464a2e58b928186e208d293bc64f0366490466c89250fd249dc9408a4b0522501410292f70dca1c5c38c92f90e6a3fe424a82ed06ca22cc1b452818366490466c89250fd24a04920864f0366336493b8a4aa5030a44102988d0dca1cd48b682ed06ee5c3c1d8927f80ae2bb293bc9250fd2247c47386ef27da5d2c39a52499ff24152920c1b3247f4cec63a522f9ed65c8a911c6e9130133663d092530ef23362833c7170e32038a81ec71729b613e49974d2d871262949b589f7230e079c9b891c6961f34b455641b3961e58040d94d2d86e22e4206dc705260a629446a87610eba036c1b34b0f961e29d2632d3710e0a4c1446a918926c92c3e8f281b3079a2c3c634837120cd2c3e81e838926e25da40f8830523f657a46968b0f0cbe0dc46328c67043e1e4469582c12d8a3bfa587c1f1060a2c5432f91dd161e087c1ac80fd058134b681e838926e207c4af4865f1a5a07ec1ac5067879a2c4281fc793295e0d5481f863f1a4e419a90fc0fd0761197e2e5865ea3eb1c1439e518d8f2218e43e8503d8366580481e518595ea0dc4626503d8c9e29d487a903d06e247d44ef8389223e31343bc87a1124a23c45c8918518da1e3c0a687cf046a1b944c051858cca5a3cb4682350dca53dc3e9511f8f260d545dd503d92ce2b7c1b78389158e40f458a878f029a2eec58b83550cce2ab457a8779256943d658c837118e143ce99a87cea087239446b9694a07b19943ba92b515593e4617688569f1f153486e4f8d836e245a6a0c64101c534fe1d3918c9a7b34f469f84af095a3e3269fd0f309663e3a69ecf91220e12c487a4d3b8082448a68dc7910c8262c266ac7d12bce1f3a632cc7323ba31b20d9c389036657a452cc35b2285283e1b88af4934f0dc455641b383662c341b88c648d6734acaeb909706b2349c1d8810b071257a488f41b383660e2435981f926e20ec412089a720f2079c3b098a5238d269e06580dd071257a49b588d50fa6278c53280030eaa1eb43da81ab0536187c01090e3015a134a359c3892bd21acc18483051a4e40643e787d30ec21d7431e84fb06ca46a40d7803128591ace1d881fb0b4b406439f43599a561aca0d9c3892bd206cc96e8d1f0f22575c84b86410c7249d466280e303f60ec48c2904f0b4a090411890430cae42220d9c3892bd206cc3c895d7212e190431c8cc501c607ec1d8904f23c906ce53a85eb222617ac1ac83551d3247641c48a0f26d61f3c4fb86210dca07840f389a7076241841b4903d1fd206cc7d64a0f871244943b087710f1e0d948d4879f22c20684a01891f2172407c465832b079249ac66a49f7871257549b549a796322bd43bc8a0e8c1318244fb4359871257a44d387912bae425c31086390c82331468d835901c607ec1d8904f23e9269e2f58a59134d34ce1b88b0a94b329643274d1b9a8234fc68d8d330a2a14fc9cb91b7090e1dd469e895b1a75483e3e7876126b547968f291f586e20dcc5f651e595be0dbc56346d7a1e206bc18e86d694b30d6452c8f3106e262aa1accb1b12c22c2a059c0ff0165006e00d83589e1b))) (q (ReplayFast.packedGroup 6 0x1b7ac63c3db07be2c92c62c02f012e031cbac85470a4e1052babd7572fa5630e01b849f1f8562fe28198d2aeaf1d8cbab56d78eea1de4b6b58bd9e5618bc0504f7b81ba3deac3acd4b1a3a121c69b5817b02e1cd2aaac5c5167936560d4812c99f73654aaa8cfaa9c71d7c3ae83cea2670334067872aa25b0034a8d4d959b2a538c6c84121824261d48998451225961d622b844d227d39b673682baa3c7478c6c083db07be358a8f1c3dd07be355a84ac519212912fe3088617097e478cc3a58b9afa6436c2104dbf8c4636fa9c5d38b07555dce24a86e2a5331b9cbb94e099c1218426e2d53322fe11e26d5c7351afd366e6cd8dc50c4636aa6cfcd9f2532188c6da58b59a161e821e3c3c70b7562ce95b8206b1631254977578388762c4abaac795149e1b0ab17c4af2455551616d94d2a53f081c96d845c9e333c64baa513b8cfa43727cacf951d7116862d086bea1bb551486e80369e6b19f4893445da276117422d84571e91117679a845d226549760198414a45f5dd494f87cea27744d48a884591e9542566a785151a3941de3819513245e409a804c67b0d310f0e10183c29d8f4024a8e4d459a8a3b1a836d10f21f612cc7c94f0fa4c61b7a210c6df0dc2025c2104ee9a4ba50441d84e8b9d163c3c774827720ed3a2e84a8e8b20d943b602e8414a13b103c5005009a8e244ea25fc4bf1f3d316e62d832ba1da4024195909ca8f7180c3b44c2da36230b2932c0f1058e0bd442f87f510825e0a814c20728a53b3e158962e9a6313ccad14c5b9a62316a6a2cecf1a893c6693290289e27443c78f845921f524c6374947a8fef24c478987f71e3162b68ad90e90e624542a8dcf1f221e114c8824d5191a622da6a2cd451aa135a62878d688fc71b9c3f14f13aa36112c78958ab85be1c9aab7c1c1097546f60c094569d8f3b1c6a64805900a53e27a0d0ab1822470200dcf41303a101c30e972f2ade015c00d8e53015a033c08084a923794dd6473824729624dd4b6758a3a812293c838589b836631d2c4cc279244914e62ea96f50a72459ac47d81d1e824eacc41c141028642aac3fcc5112c2313a610cad5026a3082060c5550f220302c3dd0f7058161e634c87630afd27662e88660938727644e152198a2a53e4c1190c30e723cac16581cd243161c67a084071ca608f400d4e939d265c5604a8091057d3a4e3c88d2b2e2a5b145f08e9301c561b62ed854d319d61ae33686f92d19606e30c981aac63152c168d35f2d9e4d3416896309aab172c6aa58698ba2172c64451f1850647c2c33d72b30ae45a2c32c4071f45618e6e984d0b0bb18649c2585b837e608ac2cc51d1011615e18d828d06d6339c76658559f421a62648c3f7192150e633a912694af1ba4a1094392b96295c39951c3a386561ac27c5193121216644b8858b0971b9ca7c4d418c863502c1bc78f18b160b61b88c7ea46b108c91a582b8df21b32940d28116b9069e01581a6a7ab19d49ea52c585b64b121cbc39730cd1ae63ca86b892c317444b04d158eee3452956d2ad2da148d62e59234b0271decc7750e3805a438a6c4c4491b113ec6af78fb0a59b5194966579d8d0261b2840c0cf210157be33c95ee89bb022c26e4f338aa23cca820d0410dbd48960319224947757a451d51f781e247daa9bc2cb2a6d079604881e4a34707448d14cc581ba3312a6cc04129b12ed62558bb4a1c7008487150c7858e61e2130c27504c13326af490c6937f03c4bce47d985aa1f62167c10b137d0826167820893d357a44f445b78b6e3322864d5e92191420606a9080a0c74a8c8315055abd24152030c78100c160361ea86690d1550a6a148234aff317442e58b30afeb2ce4c108b46a28f44dc8a3844f1e995f9e02e8416afc7494c91189248023635c00857dd873a41e4ae057d7a63e190481c57d5871243caa73d1db27964afca2a467f8dd244a21f7c67f08660fbc2ad94e6af875a24b1a9626a7ef026425d42b7856e4fdabe0c5d731c95ede30d84d909a202ac054848f2f6d5ef62e88b94af6f3fe486457b587125702bd6c53b2f095e7e8d88b488d5f1abc1b985d115c55e5e2e88c50af230dc4558535186e24d42bc7c37317f15a1e1b8968715895e2e1b88b04af0b177ca81578198ae5dfe1b88afeaef7174464957798eee1de467b57738dd23742b1bc4392e8219d4b1b9688aee313dc394576d8bae4ed2bb5c5e50afa1794c769168aecb174464654318ba250c2ba9c1ab2e8a184c3b39078ae8b06ac30a41a78066007c82a8feb0512069c0714b138eb62c4ab93cf6b19cd4abe21c85df255e1d9c0af90791e8d4c262438e0ea04b1e4407193090c8616e27b9c4670b7d3d7634a87630b7d3d4e7a98f5d1ee64092b91d09720324c7ab41c527315e0ff4c6a9271247619e4b415715873a425a1e9c77907a533e63ba8cf89b3718946cd57019f421a52b7fc5d11b155bf61b8836f154d5b7e2e88c8eadaf1744675569b835a5a6ab63c31d2dad5afeb5f8aa706de2aa2b5fc3712d655ade55496b386e62de261dc05718755ab60af91caad4b07b40f485bca55f1e5421c92aead1717949eb56898f2a626ab43c36f2a4533e63bb877919f15a160ad93d4a83f507c15d5679a0725c12b3bd5832a5959d607e82bcabbf577cb7b56738dca5ba297cc62125f11b5e0f386d69f1f1dbc7c756618202) (q (ReplayFast.packedGroup 6 0x1e8466f81f32f36249c47089250fd20dcc0fa89a907a258ac63f85d12186586434c862119861d749b549a9846a5e6c798895117de31fcb1b8c7892a3249c470891f11721744c2d950a83eb1e849b3806d06e607cc3ce927512a219d4a5e892711c2247c45c856d037e57fc33041f3846a249c47089250fd226944d48aa917260dcc2e894f92876608c37586ed03ea07cc42d4c6d8dca2b945798e4115cd25466368c7f12a22fe266fc06d26ce08d45ca979b1d92323a66ed78b18b933461b88af896d30dcc5f54b198ba2486257ad1e50ba64d4250ecbf506e62b9a4d3c3711575226e5c98ba1046a612c5ce40b3aa462faa036d547016601b444d89a71d925c441828af50b8228741d8837716321de43d0891d10d6582c12a85d5149528765fd8a1d30f12bd605989a71d2e3dacb8890f700da0c1477283cd1d92226c74585db03220ec45b48af519a2338466f923519b92bd61b88af515f63ecc57e4b6986ee1e9448e886b1d92582c12a8b6918c70dc45934b698f4a247443583772c160954764892711c2292c90583891b35269e44d8b69134e2c662ea8a0e934f2da444d89a70baa34ca4d3c77916d202cc44d806d0baa0dc458c8515134d2da65b487a5124a2264059869b081a39b47b583d10a5e226c0368f1118c634ca788c3711655318e28c84631e2209e413b906a96d302cc34d83d1113601b414e807506e22c6428a8b6880eb1e9449388e1124a226448f88a70a72143c90584630976073403a837101b125464a882ed0a2248f244dc06d0166226c6278c4d0baa143c63197111d2e0c141e690f71ed63154745803d0bb6314a631cb6918b9226e03680b30ef21e8448f824711361704c8c95fd18c63b24b8894711d2e0f34c8a90f70506644c9c28fb5046a121c83a4fb58cee61f4147929707f22fec2bc959d006d318ec8d95ff134f269c91e489b80da02cc44d8ec92e223a5c18283cd21ee3dac7458ee50bb6062c0c8827326e20d847da8c6318fe31ec91a8c789f6b3dfc56f8ae715ca3ece287803c9eff06d40df8fb31f69226e3bc87a1124e238449287e911362bbc570895d12b2486244dc0b30d3610347368f6b07a214bc3bc87a1124e2384492889900da3dfc64189e518c657fc438889b0cc2118c0e684eb00ea3c448fb827920d53dfe34d83d10ef21e8449388e1123e229c7bf8c712bfe55bcc114f7f8d360f443d0891f114e14e4287956e96d33c444d3c2ed12a30b0415d90f70d8f3dac754406d80da269c2ea806d0d8e3b245b487a1124e23841e68951155a2ad4287920b25fa00f43108ac12bae2aca4a8c37100d91b1e1b88aae80db02cc14e9735134a26a45c88aa9171e2e4c3d287790a1e249c8db88e10c425bd40f881f303ea01b45d08e97079a4dc45cc836125fa278c5d2406d8f4a249c470850f1e2254e403640b3b22e3dfc05986c723ca2544c9383090a1e255c1b883cd31de2b3c1ac92fd15b525464a880b29eff0dbc05942af8e0a165a059c6c701665afc1578bed15862fac5f785391d922fe4797825503823e02157d5230d8e5afc3d28925109602cc17691e51d92647c797850f06e62bac1e6825515ce09ec01e82af15ca176c7bf46c7b22e648c8f286c7324f643c56446c7b2465afcc9387a5123a21ac764853903e20dc41d88ac515a60ddc363592797da2fbc287853903e20f341d88bf507124bf4600592386de4794c91991eb24b0e2406d59238f4a249c470850f2dea07c41b983cd07622b9c1c492fd15e525461b78c6b0f4a249c47089250fd20dc44a8895524322b22c90caeb013631faab0d7691dfd4d469a89560a9131dc4a4495f4b23f643c570591d846a1b9437387cf0f1e54b2c8dc5d518e164662ea8c62b22f17548f259158baa31b2c89c5d518d13da67b48234b2232b841b78ac8b21f0dcc1b88beeb21b1e44a4455fd8baa57f2c85c1f903f663dac84c50f1655641e24b988aa0830a448204e0d9c1a4b92092c5590249561e8e78059315104963c881252b0d64160f380e2a1331e5484c4199b04e040c0cc5903892e1c04c69913309ee151a12cc17f04b1302ebcd8c0aac975134b255901abb60e8c1b258ff8ba649a235ec703204e544c7b5917f0d7963f609d847d036529163bb8a44b1f7085c85580d304d563e6016802f0d0d63de95198eaabcb032caf258f58bb64ed2c79c4f709ea1f4a6eacaa120fd2bb67508aed032d358e6b18dbd090e3752821d04328d563be567803d159963b61fb869aa633465c98c40198772006482b58eb8e3a1c6c07157a79a8238fa15bc057056d5dd61c89774a9332ac459b968f15f10e4e55b8ab112c22aba171c0cd05fe0b8ca0f82bd099a1d02038c78f0e2a54ac03887cf09f60e4c3234ef183e23bc2a3cd47929f12986a4c8a612d1d5e6e7bb8d352d1d23ce33397a711e53ab638298a511aa1d74bcd4cf1b1d633c26c0cead1b0163ae2e18cfcb0cb145401e4c6598ca1c141c88393266e4d9200dd865003563960b5863f0c2d638e1b98abead7307c41d296b90cb52f0e5e18bcf0b862f22c70c10d0a615c0685597009abb170c6ae58dd967a170c5a558db85e25ecab99cacd22be2b3a064c0c93045354eb998d52b1b3102c34c56d9adb229ca360d1e30d81470e2ac91c295232a443e6449b893629ae38d86dc80ab473c02a98a887830f0453558cfa1b6) (ReplayFast.packedGroup 6 0x3cc618d976a9a3701b468d4f11820e5bda772c1930765346e5078d0b0f3e247c4738d1b17ee4d441f1990f0e4a4fb45934eb396c60dc465d4e8b8c763d1a720c26f05ce0eb26d8ce5f1cd609d47034da3893a000a6c5cd271ff20eb26afc1c10e4934ce0d5817f03dd184e04980970c25346e3cf891f17ee33fe47395210d221c94670c37306e22fe2507c5d126a1251e2e9894692df19d434c83f9252e283c4b74cdf8eda51942a793d718de53fa636d4650a9e41c2633c315280d3146af28f0c865b1b941964bbb9ab246c46af49a98bb626a2150c54d0bb60a825c8c6770dc6536c2cb427f9b622d320f9c39904fd05160b9818b2e8d01b6036838303e6551c0a24aada7ea55c4a268aac828b3b240a2806d06aa4fd4a26834902f20eba0a2cec900da07cc1aa8b9126ce05145dd419f8dde2dc20a2c35526024fd4a26838d310e0d240ac8145051a61520a2c2d92bc2576cc2992b3004205140cf4bbb9b4601b25c8c6972e7e525cc434b19a282330a563c35531292a9e20683f91e8126a69ca8df102c25c0c9ea83f90d3125be40994fe8a270d54c4341f383e601b44b7867513520c0c34c933f0a260afc04a86750d324a5c553451392de19d403687970eda1ed4289861e935325bc33a936700da1db44d4496f83e601b44b78ac706061a6c99f840d0d2e0afc3ae8095232642aa563c06d26ce25bc1aa838327ea55c41e68943155b56041a4496f83e601b4556896f30721a5c3ae95b695631e4c8794aad83e64d9c03693f52bb658548044aa787f2283e146933a90270c5c40949a98f2e0c541c193f52ae24d4c4a194b719fe5f320f9c1f312a201b24b7d70d0d3525461c183ac908f4f0434b47518c7252ba289c31528f655c20fac38f0f262eea0f9c35500d90546759961881831d7434b40b38a324bf203acd1b2f4d01b6036807512de05443a8807500da5e440f981f52e22144c7508305016605443a880751d9201b4b9f826d0eda1e7477280c11a52494c492837111e22ce4c358b36818317043da8fd102ee347c060861e8ea307cc036879d03ea5c44289927482a307cc03680752e7e02cc0a881f52e223a844238ec92c261e7c48e886b124a23c45588b39166e61ac3a8484786e205423a8c30504da3a2c772819126e20ddc1c4960b065f09546c541f580da01d49a8415183e601b403a973f172a2b8c0a89350816701b403a987d2b0e4d4203ac1f300ea02cc19785d303ea5c445078513a54a4cfc34d432fa6ce02cc03a81f31d925cfc13681f5060a5c4474b8ea105060dc45818aab160219b47728e8b0eea06443cf9371123e0e24123982b161107d605980752d0d02ce2e8807503e62b745c7973f01660546b888ea1065d01d69b387791d9201d42e8879f124a23c448f88b9046a07d40a88aeb15c22aa456f866d30d65a34b0e83db236631b20a8c1f50ef207cc764973f00ea17443cf891f114e0544b8880991d420cbc5c9909b17210cbe74b83051d9209b4139cee51d16062c0c8827326e20d847bf4151ad6608d4bc788470ef21e7c48e886b124a23c448f88b9114e0954336968d0d521b9403485130dca46c42b38751065e0ddc98f815117e5211e11a87790f3e249447883732a5a61ac60041f580ea08d43bc81f31d9217443cf891d22d62494478891f11721a5c952869b0eca1d7499f83d12e2246c40fa884715d62aa4c358af283eb0e24af487cf2e461b940fa4847846a091c1b9952d27fa3002289c3d10d321d749a74151a362159c63c8c6713de1d442a197ff06660cbc0a8851303aa207c42341f5993a52a45cb4075a6ce1de40f98ec92e7e09b40fa85d10f3e247c49388a7117223841b8895100ea2abc55683db0a1e15b4b7a920b09760dbc09b961e80eb01d4182971121ee3b94745819129f901d61b78371158e2b241ed807492a31a5c952869b0eba0f4499f92692e22303c1c495e90f9e1f4431f901883eb01b43bc81f32e7e3b243b6879d0ba21e7c48f8925123a229c478916b06e225440fa836f13522abc5568aa707b6143c9fb9710935309b44d483052e223a5c87b8ee51d1606442f593710f6a0ddc1b0861f23c21884001960e93533ebcc35958283eb0dc458e8ac1165e0dbc0fa49518ef21e7c1b8892511e23b24952869b267e5c441b78faf2dfa560cc358ada83e707cc66e806d03e62544ab98c9292a307cc9b3806d0eda25441b88235174217448b2892511e23b2465f94a930d61b9466683890f6a1f3c3e9861f0ec23f3a4a8c77903e64d9c5b68aef157a1e841878925123a23c44358ec916ce0954a54986b083a0cbc3728b750a7a0ddc98f8b4883e707cc036895112df3344628495192de07cc9b38371046a313c2e887a5124a1fa448f824712a2299c7648c5892df07cc9b38b0315ee174428a87a5124a1fa4c488ec9160107ce3bc81f312de0dc403693670f4224944788b391d9252624b7c1f30ef21e841b8892511e24d9c4b78aaf16525a3c7648b2692df07cc3bc87a106e20c3c48e886b1e12249c47089250fd225bc4a78b1892df07cc3bc87a106e20c3c48e886b1e12249c47089250fd223c49b389a92d1e3b244b7407586de01d48f249a9931a2c624b7c989163107d61ed807483e71de43d089250fd24d9c11a8cdf03e65e6c0fa8ae115d61454a7c96190ba246dc372896f15e507d69b382350ef2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b561b89253124e238449287e9123e239c117915d0d2252d44c5898d07a204bc90c98f50b962d1a710c06d3002473cac3805500463e8c67f87630cc61a9ca568cd899ff622cbb084a08727494c49287e9123e239c0368371072608bca3591dd0d2233fc1f18b2b0d8f2ca43638b2699ff2ce459d8b370d8f0a44c4644a5a4a624943f4806d06e22c945af84a51f2250ea1ebc2172e223a8474b8283060a494c48f88e70232215c5638f6b0d8e0f3467f837107ae2ca48ae8aae87af494c48f82470ee63884333934d256a0f5a710cea9157533fe10b8119060a3a5cb888ea1158e3dac03683711d522ada60bcef726e11b1e03683710d8e0e4a4e1c773157a54d45b6492191ce270a37dcb3915760f8c2a5c22f2eed0f5e2438ab484e71de4679411984e601b465d8c87174a085c08c8af282934d943728a268233258464b829d0df608d44908ccd02324fd41aa8315070655c414193a90342508c6528cc30eee4d543cb8d2319620d341e893d702e63e8a08cc5150cce258464b8a15253a31843d08d2322e648f448f892507a20f5c1ee83e504460bcc45382470fd231d4a7c968b0dd632c4243934d26b20b4420f81c30376152c1898149023124864b08c971d2e5c441e68283013232c4243934d1daa23f41ee892118ea42143d09603194a490494e46fbb002215c94e82ed060a333428a923c84e709cc37d8216972b0a449b78ce720ce3c3a504d6e91c424bf237dd253123a45ac49287e9123e091c4738773053a305c37d823528d62e545048b9313c2320c11190732bf6597477d8f6c9413239c11a94b128d6012c1e88667048e5b4c1eb8cff14123eceb458c709413282411a8247119655e4656963129352e569298ee712491bee60b86fb172a60047d94b95a4a624943f487731906215c14882ed17293ece929891d22d624943f488572b0e01541768fa32876317465697632dd20ddc37297989def07e499b4c17a4a6249c47089250fd2247c12388e7053a305c11a946b1dce3bdc5c989e118ee320c11185d1317a41ccafd965d1edb18c4179841e9def58646af4ee7860a3db45134c178df6494c49287e90ee6215c14882ed182e215c1769253124a1fa4a1d8d5f92c2324a67fc6e9140d305e6418b95b11a5ecc3778c7e8df70c1442b4273842e1bec1394ac786aa3b1a521c3551cfd1bee0368c7d24a624943f4838327ea0a4411a9619158e32da139c06d04e631f2252cb5f2c322d72139c21704e601b492989250fd2290c0368b9b24a624748b5829d060a3a5cb8883cd10ae3dac7508ca7094a08d4b7484871dce1bec8498ef7137e41a2139c06d042e5d940369253124a1fa41398a43996e5864a1d8f91046909ce0368ae917360c1474b97111ed63a841394217842e12d410b94aa8deb0dc459744b586de12d222fcc9712c2321a10bcf7f042e1bd422f96bf045e0dbc929891f11ce1dcc8b994b50d22198c1b88315210e04bc1e88acd1f465af4567445f8dea085c7bf845f24a6247c47387732d7e0dcc115946d1e8645cc11a8aeb062a55c43318797268e3cd40d08ae726aa2b9222fd253123e239c45389251132249c4708bef08be2fb418a838306aa1794b148a4317e5117eabe845e8deb3dfc03686f4971b31fc1f18c8e8deb494c48f88e70dea5afa5bfcbef12c22fc25bec6ef2901085eb5f82170beb17d41b793c68beb300425ac37115b5085e03685f516fa085c1b784b506e62b8225ac77317ee494c1b79597046a24943f48d1b18d60f3435e4217842e649a22fc5d52416143c1ee96d30c4a18ac25a944308bd085e03685f516fa085c5fb4347845e2ff210bc95724a624748b5891f042e1704c8b85cb171a0d1c11794b52eee0dc409783d1276a2b321a3cbeb17ea2fccb7497630a9a472c21c86e506ee1a9c0ad95812eaa3dac1b44217a4a6249c470891d22d6247c46588a711ce2dfc8f285e5171a422c5618bf52dd235249e586e517e607c42a691cb255e10e4b4f815b068e085c7744b8d8bca255c929891f11ce153c9eb92cd0d4e0f44018831b29621a447c78faf045e0a645f992a106c92dfe28796f507ba1a446af84ba96fb01b45bf8b8d24a658ec48f8b7d06de2e4c4b08b9496ff01b45bf969d182e5abc4b096ca982f305c4b08c2696ff01b467f8b7e9a370bc4a1d4cffa4a6247c47386f58ee6346c9a88cff0dea643a5bfcd1b23ad2df64738b7d16f22dfc4e1c3e313853d061f192849d0f0f8c3484d1ba4a6247c4738bf706de520c1b9935107c62b8267fc7251d0e1a4257ad253123e2bd49a894a523c917d6b5f806d0bea5a74b2791dd299917d668d876f0f6a346c929891f1efe17d448e916b124a23c4473806d0c3233fc1e88fb3025e5eac7a08fb5045e52d27dac1430282255c30c98a717f22faca9f86252dd261ac37783770dca3ebc63583ad075e4964210918f1e5e5c741848299285a44041954fb3b1ea191461491148beb346c3b7806d0bea1ed27bfc06d17ed17d6929891f11ce342c30c8bf719fe17d41b78f4326f117d62fa822f06e2477456945f587a2494c49388e1123a45ac49288f1123e232c47398a715862fe45f589cb138e2fbca9f86252dd2199412a85f507ae0b5c37e86a923ca106c2f28f7f0b962fccc7a818708fd3dfe6a492fd27965f442134f798baa482a7a0c8e704560dbc7a199211ef1) (ReplayFast.packedGroup 6 0x4a746668c0122e61e843318667124a08d43f4870288bf036c10f91dd08be2dfc28b88a92f2e1de48b992850cce0f8c3a78234924351c465548a9a2e2053411a474f971a325c0a6935080e300f406d821f00e21dcc1b894288df7199c11a451792c2323a038c773007a036c10f837124a647748b9891f124a24741b9866311ce1fa48b5869107a20f8c1ee80710a2e1bec3a7824129f21b94102474faa5a1c0ec0594f88df72ff4638968b26de59cc6564517879a1af40a5cca92a5a602cb744071a4a624943f49351191e62849b788a9192500f601e814b01b6087c381877923ba01c43d09173124a199c3f48b7116ca1e3c1c491fb0f9e22a45b6407181b6087c0a5803d0df61c0c8ee87790f42247c4928927296a5ddc3f488e1025e0f441ee8fa30a2e5db43a7892100e22d9c5a2986516a12486a2c8c6504811d3e5b58b4d0d7a172c4ce470381b6087c58491dd16025a1c3c78389029a47ec3e78b03160a1b9450f946a8df7036c10f87030e9e1de43d09173123e199c37d470381b6087c381874f92c22be2381c77923ba1c0c3d0891f1242256c59b47039e822cfa0a5c03d15e62b743bc80db043e50a406d821f23ba256c575403d8ee6036c10f814b24a645cc48f874d0cce239c43288cb046a2c0c348939d12420f441ee812f16722c5c7d1976d16a62d1c01e84ad29350f9638197a30481052e06d821f23ba1dcc9299173123e249448e86630e9a1d3c473886511961fa48b5869107a20f8c1ee814b06de0c8c09783e51f46145cbb68a450d7a494c48f88cb15ae622c9b784850dca526cad58b40948b2b4c5a8988b090a526a28bd1e5162a628466c43e586de198c5658b3705224dbcc508fb90dca2cec1bb873506ca0bb410793048297087c929891f11ce1a441ee83e307ca0f4449388e10ee645cc33586690e9a477456e895d12b22bac5718adf1b5a2b942e58e3b0c5646dc52298bd06f60de428b814b243536b679a976d041e4cf26afc02319fd352631998468ad70f8c2b54d158b824ed256bd8ef0a2a2b5a62cc67d20e12fce37798de96bb0ddcbcc451ba4a624943f488f10cca146cad9844b1db12bd65cb8bf31e86327255ec63d093a61ba4cecb75133a268490c4aaf9d424cfc23d4a6797e60dcc572495b8712256a503c0f1209127860af8e8a929f00cca1748138d02204a24dc683093525362c28d1491671a0cbb9406f8aa201ba44dc7671b59054e04981528fab40446f8479b8ede61ca37fc38f2bcd166633a96848a1b25343cd86fe894b1dac2cc4393812622ca0f2c0ff03c9046657a8bf681b7046467c8f7f01b60464252850d0712571c3bc830f0f42249448e87e910d63c241b88abd155e253c1c994f90b961b9498f8ab28a1b2e845c78b930a2a1de41c4923d0f423e441768925124e0ec43f488e103e2226c28694f8894b3dfc08c80db07123e445ae84a5045e47741b887d513c22c0c5808af722ba1e3c4738fce93c30dc43bc8f77256a249433387e916ca3f4459447d596da51cc58244a580da3dfc08c80db07123e445ae82350cce357c6a484a5189e1f543a4877129124dac3e78c550c421b942f947d58a2a1e84691923d123e249449382ed048e1fa447083b114ce53e40f88c590a1b1e3c3ea44a58cce0e2414e87791eee5e6c6919173123e24941e88223048e1fa425289e118fe1e3cbda87cf0c421b9438f88712f661cccb4a81b305e6143420f8ed52d16071432344a59eee249c47089250fd2247c12383d12f36199c1c483dd03663b5450386e50f9e1f4c3c78621094a32726a4c3891f2208d462e8c8315de1de43d08d23123e249c1e883dd119623840d98ed51942172c6a48fb319593b561c495e90f22575c2a69097263e175c5cf85030afe413c92d4d5f9abe61fc1c487791eee5e6c691891f171a091c3c797752f6a1f3c28186e52f665a5417682830762558415c4d5f9abe320a5aec06d07123e447da838906e22d745928aff16be3ddcbcd89251daa2d6a7e8c78f28f13f3e4849478804b17440124fb5996e315c63e85150ef23ddc91e8925124e0bb43f488e129f20e24bdf86e5263e0ec464d85cb2d713e4614894f714c93dfe08c80db1def3a5cb88838905124dc4bb48eff0e2263cc9b240db8232036c67cd301223d036e7bf811901b633e4b7e8389045e0dbc8ee968706e231ac7bb8ac915a6249476ac78f0fd251e267cd6b719f231ac1b982f115c23b5456e4cf987122fac5fe8bef0ef23ddc28a8925124e48f43f488e105da53e4bdf83b10dca5ae498f85cb17e5036e7bf811901b65bf41c491fb045e4774ac140dbad6e0e2406d8235238e06848fd86b319f23bdc1e695971edb2fcc9aa8bf49def565c5bf4ed58a2a3f72359c3892bd21aca390c5c70e4138867fc86f583560da21c9c7a5124a249c3f488e12431085e1c183152c51046610b839302321b1c03686f52a9a08bc1b891dd16e22dac0e98667169a3f548b985d50ef22c749208b088deb1bd4710954c8d8f0dc4560421787261b1c08c821707ae1bd4710c37112c22cfa363c393023201b4aa644a58b96430a1ebc291239e561c02a801f00463e8c67f8765127a4e9a1c9c3d724a624943f4891f11ce046410b84a507260dc45578b2b045e45748ee86c68727046410b83d7094a494c48f8393124a1fa447383711c42270c76a96191575)) (q (ReplayFast.packedGroup 6 0x1b940f889ec87cf0044aad83892bd200f48fd83e7123e22e41b88b6523ba600c10f8e932fe90f9e3d287a119565b5a1f2c201002200f4189829f0ef21e8448f88b911960dc459f8b592992529c29f9531163a566cc01866316d6622c242915f13464dbc148940520ce4abc13f43138c365c84286429f86e22c22112c61b092e47643ac87570c1e4d0c38081e70e12436c9e195ec8297046411a814b04030e247c8414b8296004401e868915e64a7464b8a1b0f420a4428685d1123e501465894a51172232ca988cd90372261ca13934b194a188424285df31162504ac584351ff1052e01e801128e20c141dd929d192e1e8448f88b905221434b8788b3280a32c405583e5249231d438385250e81046608c813fa62e00f208cc011007a046409f85f51f5e0dbc1b893510ba21e942a4891f07a222e4465814b0e0614fca9895eb30061214a958ad2827f0464008803d046a04fc5618c0117e217443d28549123e0f4445c88cb02962fd4a9881b9284e58847b6413f8d5e004408c82350bea00f43d2891f124a239c45c88cb0fd20dcc635935112ba2b744ac93c50ef20f440a58ae70a7e54c4af584852a5654b433291dd1e86245411282a906261ce409f88a12041052e1c495e90c36320430491bb242a476431e81010eb61d54aec80e28233004408c95430022649425a4119846a64942fa4011807a4c5c01e9253124a0464008891f1dce052c3b98d2307a2488c49388e111e2232c45c868919ba0dc45068c930d7a296c2e88cd9174261ac65f83ef2f6e14143308659037e188431585692f5a32820a5c01124a60464492922302963b9c4e18aee82670a240714011829608d41b8814b046a494c49388e1123a247c46588b9007a1a24581898b131a263c187820116da0a7c66c801116a604cc59c861d25ea2d1cb5e87671e6104ce3b985d10a7e5154a98954b29ce49a43f28113026e0edc415866b0fb9004601e93d924a624748b5877302963bec581830f131e26344c58119124e238449287e911e200f459c85d10a920f441f383d915762fcc95a886716ca19ac09983ef0fba5edc28287390e660044330429f861e26344c59253124a1fa448f88e7301a56bc28d85190e721bdc2ea851924a624748b587731df6249c4708925113221c433086310f7603d444e8811125220bc44b90a5085e1182100c14b131e00f408c9253123a45ac48f8305262e2ce42e88a090a9252945a983d1162e149cadd97b682330464929891d22d624943f4891f048e239c3b9829f0a2e199ca358c6b0dd241ccb2e93dd2d021ccc07c81d9040213847e3841f22ba271a28bc14b1f5d0a7e0a5811924a6247c473877306de08d4333946b2b2e2e843b986e9053d0466929892711c2247c45c803d0232145c98b874f06e24d4435787ed2a61046601e814b24a6247c344861b262e3ebc08c85272b264dd228bc14b24a6247c47386890e4a51ac944414b807a494c48e916b0ee6145c0a5883d11520dc43e09253123a45ac65689f511061d9433e89ff2c9232a2454c83d0296145c01e9253123a45ac3b987c124a624748b5897d16aa220c3b2867d13fe59245a84883852222cc37d936f1fea1b940558f632b6920f60a58517007a51c41829317107a149c9b286e522da0ddc9b881f903f6436a41ed253123a45ac48f877311060dc441e87c1add218943728b5d0f81220e929891d22d6247c3ce9275141231a4a528c8a907b2c4459985d52949052e28b803d24a624748b5891f1196255c3a7814b18d6220c41e83712dd21b943778ce10cfa0cb436f85450a7e0a64533965326a120f63a79253123a45ac48f88e70d125ba437788a90cc619f441e868c9153494c48e916b0e9e5ba4372891f11960cb42a2853f0dba4d4424292f52e660dbc533432dadd20cb4a4d488398d61a2466c99170165052e28b874f24a6249c470891f11721dcc01e8689262e04649a892330a7e283c2b487ed0e4a522c0a547ed837e4f2a0a5d253123a45ac344872523ba2b4c1b7814a8a2f145c01e450d892e622c4a087630a191d3e50e83710e07303c50e46fb852227fcbb094051ff11af65778cad19261744334d5310cd25152038c79d24ea5ef4b6f852700e1145e8ec87590eae145a334c1b12795145e380939f0dca424201ec6890079117e3158b4087cb0f7cc7f43d3806606ba01ec3d3007a036c10f83e508be1de48ee8c630f4245cc48f86690cd65ddc1b8991116561af406d821f0ef21e8448f8865061e0dc44b58323009224748b589250fd21fb47848205029a0a443728b2f1f724fe4ad787331df618c41bc851d310a486c441813307d10f961e9803d01b6087c37d877923ba318c1f285168df70f4c01e845e8d7b117c3bc851781b6087c8b983710cce2ca222fc37115ed0f4e01e8c4f0ef22b8406d821f0f42247c48e88e711960dcc8b5946b17de08d41e9867d22e61d34c508291311605341028c83090a321c372949b1f7256d463d837705da127cb87805721910f4e01e80db043e477463f4071a6ca1b94c6f403d807a0dc4038803d01b6087c1b9845f0e06626c12086bd0a2e0f4c0a682350cce51ac8b8917311ca17043a487792bea232477095f918a91af606d821f079a1af449083d28d7b477494e8cc322e61af437d470387ba1a44475892522cd0f4e1e991730712199c7c882348a2f) (q (ReplayFast.packedGroup 6 0x2f3498383bf19ba500c98393671a2f017c7f54ce1957e2b04ade8ab299bb32c45e6930719b24d9c46a84f129ae14b433b939319ba3384b638a1699c34d9c33b80970eda465c106860d319e07e40f74cdd8cee1db408f983e99b32f3498384f129ae54ec668c605270932c65e684f1260e535c33b985d2e31321ea6e8f951d723abc02192ed227131de8708f3f04ee42b25e6cf9f1ffa2f3246ad30721524e12382cc7711aa1c1427d93070e7a1cfca6b863f20c531de3398c7699032b5c9b84c778946590c27e87d298e331bc34a86790cee3e7c23e4c6fa60e2a52458c4ad1d620edc4584c6580d2023c272923898c7512ca504c4f983a55b464645cfa602173a607c091012e1352604cf171e3a17c47614c019b3e00445bf4bfd9b86340c12a8bd496ff2dfc6cc8da697f314941194bf3a9be4c4c39e4bf188ba4c4c78c498186e22c1a489c61b0d23641cc81465b87ba5204a4886908b630f8c6e044c58dce2602212c53d0ef618ac2e191290fda493449a8937127622e446288e127d6164c32d80491226109426245ad98120dbc62f45a98b5216c48cb45a78b5a169c8cb4bef85620902196c91f123a232c8b5832c971b3dacb024b87903622342c884eb1f1629725bfcd991b7d2de60ef81e11c392da612a8ad296bb007c92e4b3f9ef606bc9ae40cd819a4c0a59cc8af1dea474259bc06300d23c52599c4f70e552cbe28192a696575b447894b17812a3b5c54b42f99ac60be2409c28d10252b8e20283f315c63e8258ac6470f992be6066941e95ef5134b8383648af715ec1fc916888bf189422f4aebae8200dc11e8fb095c7059c450915704d52b8633d823b0d312b663b192971a2d2b5eb3a941e959f186c96b4acb9be210c48b448a18f322282561c4f731a517ce31185f2955b125c78340ad815a007c02b8fb095531db4293958907fa62bcc6a95ef268a1d8c3ae90ab197a3d3a412d3933106209254fc6771e1d298e3cb94a11d92578c02f8e4294b7623c0364a458a9e1dbc15395a8944f189450e4a1f8c562872495c92b2da21a5250ec65927c635d250dd651260d283e34a869700be0cf24b4c96904d5271e5b189c7197525a64b4941293db0fdc2058c10938f04d46c149c3a02e13524dcc7231bba43aa4d1d257069126761c1898f955a1e5c970498b826a2f224accc25026a2b624abc2472bf524a648489219de21982486d33317f10d1e11a822f121908ae1158347171108ae11582311741243611a8231170d23b6486943691534fb43778a350fde239447382d322d624246ba87330e6a18c451748a186325d42441d2e30c8e52ba41ec3df18ed104e97384130afd20ae29e85c511d91c0e297840f0bd61c0a3f6d32d2251135e8ca89b909ad1f6e341918a8f83143c9cc4721a5223252381c6c11a3e44bc368d0951ad2353a35cc315073227fa359cd531bc51abe9cf849707cd19ae2e88d548c4f06c4935460982c23e5c1c791f92dd6625cbc4972c86531dbc2a78329153e31bc8b443298ede153c19485cf862a628a294d0f7010a014c26c451ba1ee4aa408384d8833306640cd451782c210e48e593210aaa625c77686b8896b3ca476d43ff87fe5eda24ac01d005e1054bac446181ba037c396442f812a4f8220fc67d20ed0f9ec5f86dc87cb125401b43d9a32e00da188c4ff0a021f4a168c63d0e3e52ea142c227147108ce86d873c844f00d4a97414bb1d65e620a4c4ad0da104fe12080da823363ac6c740c3a3d224748b5877327ba298ca104071af8a3dac796401986e2173a008c13f0232006400880710cce33443bc92b52f2101c614e8667007a12ac0388779061e1e848b98d23123e2474119822707b2091c48a886b26be14fc2a18f090fba0b4442988a10912030c27482850d9901c633383710ba2052c7ea4011807a00640088389023205243bc80710f420c444928c9313021b9c3729669191d01c63bc838923f63bdc10f946b11ca23ac469892500e21e7a188c3890f42247c49288b911963b9c18883e50dca1f3c98f87d30ec21d5431091a90f6a5eec0d0861b037e509c9f58c9887cb1e8448f8247124a0e24af4866713021b34513828306060bf49ad8a651a820c343908ca086231e8449287e915de260420f86e715d505261c497970f4a24947738c5d13021b9437398370f9d0066008811900324d4433396870ef20c3c1b8836f0e422b342e895d72b3618e429f8ace80334d4408c814916d21de400883890cce1b148b987a11a46012c48f89250d5e0f6447388b9048e23c43f4801918d6647420f87330e6a1b34a96851d2f363f1a00cc3731396271c1c4803d095647ec5bc86b32a5a2bd4111825527d6261c87f813100320b420a4c11915ba2b0cb5d8aa8802304641f2803d002204642fa8667192e2bcc94e8c61142a286450d91730f42348c52d821f0096247c492892707a20f6463a88b911961fa40a488e1199a260437586ed0dce330c1f38cb10a7e54c448a81b9026206fc18894270fb62764313985887cf0fbcbdb85050a52148439c8ff905da432405582c087cb00441b88b090cce1de434485cf22e5052618285270291052e1178aaa823300f498b811902960f94008955b07ce0dc459c8b0316da17443bc87a5123e249448e88b90fd2107c5b286651f32600c29f97f5321a2d4a20fc3892f6a1e3c31087cf2f76) (ReplayFast.packedGroup 6 0x45f4bdc8694828f0034b4480510bbe020c0a78469042a034406980d5254651846cc947512be051cb9681611405051e4db972b2bd21d9c186876106ee16ec2da81470c42276c51487e7152526de06987912fa908560a783f3023a0034b448fa103ba08544db4bcbafae4a4a4dbc5df010611a40069677136e16f40bd89da936f083402882c50c6e4922162c20d041e24f48d64215829e04747d0820d041e1a4c0069689042a0bac9ad9262842b053c08e8fa1041a083c1b2414f842a053a145c50109ee11e210ac02d2f723f020a7c11d00a226da08ec76d058a2f2c349840107fa0034b4487a9023904960158031029d047623a8469024a11cc015800d02b6020c7a38a410ec208540c38181023a6334145872313b62f74660428b87ce13eca6b863b209e038c145941e97bb188447f872307560ddc5ee98ad22565bfa5eed12b1bc10856234847502b629043b08f470ab2049409682150c6e3eea10ac1e704292f2e162847326d24d12162c08302b600cc018802b0542177c00682c5260e1564b448585268a3f04763875d1d76339423691c50e46427c88b9113221e402c87d82d519f6138c2b28fd903020474829903101ee50f24dcc6ef0dd22f72162c5df058910a69848dcc858b00cc015800d00a20b1421a84290f32059c608835301060e52214c15b058a10d40c6855900563b542dc84290c864d14827808320720ec2214c2c508da10d4983800d2d1231142ac8ed50b721884162846d086a0634983810f006600ac018800d2d1201443d4858508921c8c9a28fc10542020c0c384291da6038c502904f058626e4b488ee10ba233ec9fc90c1065f2f2c1978cf29dc3456c80f914d226a418487491510392023c25695369373377439189b9229e408c832915501ea023c0e494169dab00c43ae8fc0858b00c40ad82c49da703440f38429006d02e628187cb2e09012602492f31126225c8ce87fb01725c4a761c7f518c929f6031845b01de481c53e4819a64e1912094c3c509f246548d08129017a59040d74129878a13e48d093d3232a025c018801f025604a42dc913b1ec1011e4cf919f129100568df8801103203b42b292d3002a011a758c0f503ed29760888a5c9d5f1d14963869694fb010453e4721b0d21c82753c50301c53a5e25592de9d271cf42f095290a0651fc6224e8b85563832726d8091e150a16a2e82848a3f03b428f809e808f12cc0234e43a4de08da71bc7f11e15387635b96349bc738dc3da4dc3a7863f7a6dfc723222d36b65d18da786e22afa6d1c5c52a3d366639598f70e4d3656b8e941e9b1f153c30c806f25fe4322660d5751981362e1c4830526d25e8c27b8ff92e0a0404b874d7585120af2459c1a701c606bcbb7439393fe0a44bcc894129ee22cc3b08369280a13f471f9181072535a61489799128253dc83f84fd22664604a0f4931a7ba24e43f494352a82605c4984d63835a630a6aed33726d102b629383fd2d0602b4a0546cfab121b3a588c3711621355e84e81b29aab42c487282771e89354ec59845c99bb0dc45ab4b6186e22d82668c62b2a0a44a257bd6ab013d17ce27a92f088531d8c3b2812c801f15142f940098eea3a9c568400789da1a8c004800f002e001c7268428936f42ac34a49598bda1912383c4af1f25144e4ac8bfe852f55c49fa82970706345c28986d90e0e26dc18486ad298526de3a089b707611c1e2898383093a3342289d3f505320c5468b951315ee0e0c28993f5062a345cc00898f04820a5cb95957107060d5c36e870719b206ac69380e30762042c77f8fdf19b9263e1aa8d170cee4fd414b8299062a5cacc00957107060eb41d7830903b6436c6c5942d2202368c4c74d4f8482397c5eccbd9250d345e9fa829730020d541c18d4e99c31e5c670835525c12f665ec92432b2a2ffa670d3f5052e0c54b9595710356345c24e8ce101c5353e1d68ce10615345eab881ab062a5cac997906719c307eca614cdd81b62f3266cc38319a30d544c74cb19d525afa5eccbd9248630f25e6cda91da524667ef938291ab63b4036402f805e5e0c86e478d8eda575237dd253123e091c4658625090e44aca4d938f06ee1d340d096a106d119ce33b940f052262c47fa86fa8b1f19dc148987d20826224ac344bf8cea1e24ad8903501c20ba421f93be867f3e4487942338712163c3a2873f0762471cc7987132c7907be14883051d2e5c3c9828f29044e015c108831b235a3f0cbb086fb29d5058e11e90c882bb025c0ae867302c6129c25080cf01be08ca0eec23d047600da0b1ccd103ba1a5c0ee816283c75fe4c6e41dd8ce61d8c33b9643097d058e3398d170d2905765e6930726ce13c4a6b88d50cee025c6588cd902ba1e5c0ee8a1702c6046c08e9833266e07bc0c19497069106a66ae8d5682c71d7c33b911d02c64cdcb8e81a882c7058c6ca41a98a5a06a4ba6816321b61cfa0d4c52d0cee4c1c9b3805f03524cdc86d98cf293a49e20eeccd9179a13c498394d719624d9c296860102ba017c3b68097077e19dc806939308e211cc28287050062082c1068597319e1b9439d983f03ba60f45e69307196213c4a6b8cd92a7605720eec78d067e078c0ee8f552dde33820aed30726ce017c3b680970cee44742968769038e082c106891902ba633a66ccbcd260e32c4238846509e2535c46a8cd91f52)))) (q (q (ReplayFast.packedGroup 6 0x23c48b588e10972328429e982123620f44a508cbf0cda165420e8ccd061a2bbc0df935b0cc20a0c0a444b98972643466644b9807a324c2e885390f4a24748b5892511e2247c1238ba1046a165465f81310cea00f464985d107de01b463587a5124e238448f88b9114e320c5068aef0a9243d4a5083d1097116569fe986b062a317225cc23b2a1604bc0e188bb097207747d096668a930f6c287956f2de914e6506813107de01b463584298cee622c11d823d2576127c01b43ef8c364e1409841f585120e141b441d38aaa501a098ccb703a6328401e8c930b8e3b1448f88b927d60044192892711c2247446087770a7a282c577813106aa07d4666862b2b5638eca6387c90b2a0b5c27681d5200907d665b8011141a07d20e9c1d3197e0fbc65b801115a224748b5891f048e08d418a8cf927fa33321f7c345196d074e01e8c930ba232dc506801112c21e94641891f124e22e446588e103a60f441ef90f5087231ac67c93f5199a0a2435e83ef2712374cbdb432d8a7e0cb20e9c03d192617442a48cb6807b28343b7931701b6087c2148cb7007a477465f8ce10f2e0c549fa82271e5208d410680370cce074c866805b1faa34546504429885243d429c9793195914e629c931718d610a487a978d0b56166c66645ab885243d429c8c6b2f1a32fc568891d22d65ba42d2c6e52b31166e1c48d688a734c5c21490f52f1a32fc568891f048e1dd464182350cda5e4c6569579201e1bec3658ca131823332214d3171906175463587a5124e23847bc8621123e229c29c850f15de070425b84851a7255e414892ee869f348c11a4345852e004218bd2790b2d0c1e37495be85c319d434a934123bd09b658286ef160109764dc8bde839f0eac9c5816d05c10596790827721ad053ea508ec923be017c96d414788ce477a091c30526e207ec0fc85a4822b09bc3c794d2802f04540a3909f064a04742248f1f029e005c7c981652189045608e81470246045445087990eda015c855914923fe08fc6089197069e166c2d58481125e11fa00bc14f023a3c7c0a396890246045484f83250d121124106927b15c63e4c98390fb007638b4767941d0fe21fcc86a9109243a20e4163825d002e0fac2558c70829f05840a3811d2dde048c08a88a10f325ebc1a7834922920c5c11f83a700b6065208ac147213e0c9408e8585012602540438091012e3e4c78f90c5221240c407382cd02c2053c8059117039e04549bd4165a59e38b20a7d2a301aa034c0a3968906da1cb20a3c123023a1614224820b028e1a7421c97c3064a2cdc0a78093012a024404b8f931e3e431488491052062039c80084e5112648dc8ce94d120160d1487781d130a1053e3b681470cea048c10597c32dda3e84a50414782463c94a22944d0da5048e08e869b0d2e3b24202812304da051c7ac884702ce63ea0a3c26d0246051c34b867b1d921a6c08e814f1d525be419d8742829f05940a781230f5262bc0368ec919821a5c3b19367023a1db485f830701a6035454b872d0df24232183cec90d2e1d8c3b690bf04da1a6c202875d0eca42ac0b383a306a509b609181470d2e19ec3b28ec926ce04741368f591d520c14c804165828e04749b398af0d363b2420283f3029e01b43d481230d2e19ec5528d6b215605941368ea9060e128c18084290eba1d8c0ad8fb6885309b46f48cc10e5a10a42328c4488532a9470784871b9a18ec99b977c860f149421a977c82cb1a6c2028697315e01b43d4814f154a42ac6b593671bd23b24660867b0eba1d8c0b3816501c210d413585bf1e7a140c31b842882cb051c34d8ec90d2e1014c57806d0f52053c55290ab02ce4c3c9b38c44829f051c34b8765254a5cac1ac4123828e1a5c3ae87630d36101476498af00da1ea44e090ab029e2e2c0918be902ca056c98741659a5638643a2830717c25c8c6a081651ee64092091d8af00da1ea40a78b8b028e1a6c091847126d1048e3d498af00da051c08e93670d363b2420287b7029e2e2c34b89c121561f9c3248ffd0a5a4c3c292958b02ca048c5f092bd2ece0b023f3c7b7090210d4622414fb15e01b43d498e2828f1ea4c57806d029e051c239d8e317150b6645688f8829f3b240a74215a0e2534a0a7d8af00da4d9c08e87a9042a1b946ee82d9029e4c7a16cd3670f5262bc03682151bba1e44372811d1d521f3c1c788ae842b4d9c08e82d91d52085477a8fe505d21c9c281932085b34d9c0a3811d2bc262ac846894327ea3cba10ad0eb1ea209e4847414f85ba3e5c1d1826f1eb1051e3d498af00da4d9c08e97410d361a5c1e884050cea3304a4a81471cda026414182b31d522f8c5f28bbf2bee240445685150975051eba086970cea5254036875d0cc64d9c16082bf05da0a0c16c814717ca2f8c66086e71f0e1b320a3c1472faa37720a3d08d2faa1c8a08ec11d0d361a5c234840508ea3aec0a3815b2155051e08e869b08ea1a5c2348ebb315e01b43d4809501220afc4ea817b2e6d04760288147023a51c4a30411d829e051c08e800d2d1201443b6844921564524b80869531aa4e4c106847308d211d4952874506b208543f398b913c22e423f3c359009a16142308f390f6a187c2f6910f22124414b178f92842b1d140bd83a30b7a05742818fc31889053e0a3811d00a2053c855869508e61cf20a7c1470e7a) (q (ReplayFast.packedGroup 6 0xce4157874486a719e4b9e433984d6511480442af8f1a40dc0b0812506da0ce41a982af0f2632ac57080b91eb92b861b68d0d021a1cfa3c6c7650d290d4e6868101021a32ac1cf944d260e336c3c982c115c208f418a839920661e341a9817f129d0ce61b68cab1a560494956939b088107ce1b6839f07424f0c6958d270e8904961b68339024a58ac0f94125873204922abd1971595049609286752a0104962ab85df02c204943c994fb00425be43e74557979610c42ab85df2e5903ee07d861f0bae11ea5e5c76d2dda304401b820b206d297e20283f318221db421c86750d02437219cc40507e630441cc9628824b1e643b6843914be5a2433a95892c4e04941f984050d02047400b91991f4258cc19b83390676031c06894b70b7a14d48fd92468e3b34543c88e3f17961c746a04db583c23a9a4a6d6c9129a36d26d7c20b2eb535a63158d689b333fe41b349ad84de03844d64d959ed63cbc15d474d8f021e145d6456bb13e1d342b5441380be104a6c5c41500b20b026bac52726d135ae033901c964f60b45934c51a2c23c9cc654b45840e5b4422e484586ee211257dc22730824a52559c2c100a23fea533c371156527c61b88afa93470eb4158836492ef0dc45a2494398ae04d457f489b9d460ec2412c371007901be3ce806f0e4215fe1b897f880df172c2ea83c900de15fc1b889f1104915fe4bb88248aa7299c1b795f0839f53842bf87670aa65cac0ee8b3f11360834673406f80de004464d837129c901be2e0806f27923362037c35527ea0e0c0378943134501be03780db06aa4fd418a82b1039d01be2e0806f07060c546c7986698631e4cad383992b4a52bc0f38c510f9d30a66148c3106e62d346b4c62316b12aa6c0f8aa8949f03545278b2e99c317246704a9f8cee1b7c54f91331b29358ea3582349a473e2407c80eb1d55345606780d50e362f2a313c6271d79170e2e187ec9a1b34ac1d0839f01c5338e7a194912cc5053e764802f029d1e9eaac806c8f131e243d3892b2a35338628c8a1e999714f48d8866d117e5a8a4afd4a1028e257a5d0d50f174133263bc962493734a8c4dc46cb8d964f9a641c1cb1d61049600f812498e302547fa4c6398c63b22636c0ed28351f061ed87c08fb719f43ed4c5d852e545a61fc10b2df51a0634092b092c360744b04c33807a332a248c7170921301e01f989885c70bac1714be58b8e62da1e3c557078d2f7e0c391bc97bb112494f4bab8ede31b24b7d30112dd2e3e19b964a971709dc9324b7b852e4d4a52fd3bb2c5512fe1aa9112805f19d43b697410a8e426486e8315005d053e25f95ef2e92053a4afca5f2942257c1fc814e966f0c141488b3706364c1259bd8a11b1627fa580cf29035d069e27b81a695d75e8c9b484f728e2248c6c5937095c75f2477e4aa5a3aa57ca1c9c3931ad12a5e2c7988b0ce610a4ac294a094bf3b24af784be94530ddcbd445a58b4a08d2506d5291b7d28161f994a094070a9c12149e1abc61a5217fc2ff1ae927668ba946893ab43c472449b98852163a4dbd5ef15d5258630e987092bf12fc76449318c3a4e1248cc3052bbe4da247cc255213e23467978e4091771bbcada48adaaa21cd2423ce070fcf3a3c2278e888e971444abe83dd293e12ea3a1c6e919a116ae65785ab19451c267be8cca8b5716ac64246fba75601b2369c4ab01b51b2e0538c328d7b1004983464d89fe1d2a31bc519037e2762309c711203218fc71f45aba8d208d22cdcf6b240a0aea2afc6751d92151c2af45959a96108c6d7454984aa34322a3d7170d2d14e618a92dc89ab19e434c44b981a6035439643cb870e0ec2054c0312d35029e054861b200e029a10dc76d11a1086610684b8814f186c9c2861b0432029c10d84930006281452f4231980e2e3c5bd8231175508a67df8bdb187e08a465d421b81520f2c30d821a8797186c9d08219079614ac2918ff906c9123e5ec907c8797186c26a80a9251a151a1b5c7b505271d6c1b240a78c36125cbab98bb1d963b4437186e11ac606ac3b1870921b64f0c30780a71231086e00e9465318908661b584970432182c001421981520dac24b84b90526086404a8003043618fc9e1873d0f960d9a10dc0a906d6125c30d849300060f2c25c821b0432250c24785390e8a31142a4962320f238222a4c21b0432008430d907917ce193407f91270176136229cc0a906d6125c00184b90526086404a9079278512e614d95db1c4d0dae30d87b50c361d64ba2860f06d612e47ef436b8eb2186c307974506d612e6291852b17ce3c3439f436b8eb24d0c05483610c36151c07f921e8153186c29c836b2ea64e14a3b830509720b0415d80a905123c349e1874089730dac30d87b5270a51dcba9853909720a2415a8dc289730c143ad9477057a0d940548ea30e82148c7fc436b8a72186c305848f0a921ed43ad830520f20d9c1b58f05015214ac25c45498a72124c247860b012e00c400f831d199241e41b58f0517c202a4160861b270a3ca229cc61b0c261434001861b26e512e615e82c109b20a3450b441d8dd224c21f7d067040906e667185151a2505261008234807b04c4656803d19265dec3d2891f117254c449388e111962bbc35e8987037233349b68ca082630fbc29c8235007a324c64181310ba22e843d2891f124a247449388b9048e) (ReplayFast.packedGroup 6 0xa3c4f991432b86179c52a85e9147a4754534835b011a2a0c322862b118e24ec925837706ae0eb41d79601144a25ec0bc832b026a2ee47e6428fab86179c2f4835b23aa0b14147837112e90a3e311854506b64754ae185e90bce0a3c46688c50b820dc4a3f898923d62592162c28f119a23144f789dd13d6188c6d1947f13110a3e045808f2696457c5284285850a09c4ae1828f25ae186c16289a112d647542f489750f822592162c61912e10a3e96b83cd0c360dc4ae18a1913d627948ea85e913de1f044ee4285acb609c64cc83711421090e3228d9b22290876a38809683d300440f48373053a1a241b78af324a6247c47382970e4a358a0f4c37300220dbc0f490850f4a17041aa860915c907a63ce801106de07a46198f970dca247c49288e7048e1fa4b318735043a5e9412191dd1739090e0088f970dca0dbc3ce81e9186624943f482a90e69087611a96a91ac507a6008836f1f2e1b94aee82350cce07a43d28fd5123e091cb5341e9abba170403780d586aa182204bc095012e034c06a97f282ab0554121416d803a05b20efc7912bae0e2431c86430c8257a4662904f1a8207eca7e419da0aa0f4c1b4412da4fa0b0207dd14d1f5a12bc8a840558bae4bd40968fed2eda5a2c02a819d03be51d4142843106a6089c16090df01f62aba0efc1e903be10e421a84310a9a1a9c97a8e590bae04b4bb6968b00aa067402c92132b860c0c10e827101b60ac49248d3d12da0dc44f3427180b233041388285b0ae0a82138c9c1291e28c210ec5d703d204b4bb68187090507a60ef8439086a015497a9441264a5e8a0efc5d7025a5db40ef816f08fd077e2a692f5025a175cbb6968b00aa06742dd876129c6619a0ced65f22fe599423d816f1e8d01562a6812d2d165db435392f502aa1af4121805482ab00d40aa416d805a4a8c1c541558d0a0552096c76f0f6a4bd409683f10802153435386192b0e090c1088155851e0c62096c5d72b864bd40aa80db025a0fc420083d10a9a1a9c02c876f2bd23fac82a8ff521925604141828d30ce51bc6ef803715da33048e1971105f21c8c6ee9557218215245f14155825a0fc4200854d0d4e37bc82a4141860a3202096c38907e204b40aa819d080251dc0a085790bae5a941f884010a9a1a9c97a805922d23fd414698571f1e077ca59816d02de0e141d981e906064c8c86894ca83d3413c1d941df9d7622bc10e419d8a9a1a9c97a97151cda0d841ae828d2d8600da0aac5d7025a5a941f8854d0d4e1dbc0aa879523965f048cb815b259a46643254181ae560b1401b415588020554193854d0d4e090c79482c482ab175c0aa812d2d4a0fc4200854d25ea1dbc2bc8141050a1d84a2e819d0302020c0b785bd2c86077c16e83b283bf038c9919866833b10042a685d7025a0504a2e876f050a1d840aa92f50902077c2de819d01723be4bd1950c83bf10042a686a70486175c1f8876f0b524954c334155825a05542eb84010a9a1a9c97a832703d23d1c0bd83ed03bd07a69c1933f03bf0e8c7fd4155880215342eb812d0d4e061c0b8848128b60fb42de8d2f1ff504b61f885d725ea2a5423481df03d211a421a840125ea15343538a9507e21dbca2d812d0062083c2d3820d02a904b62a686a70bae4bd49669169006e192c0ad940d151e065c096927f075224120f4c46908724bd402c80db03d200b4069842f04e2519c1d18f59138107a697a83f10a9a1a9c7fa81e922d200dc0ad812d06c239b20f4d2f50a9a1a9c1468e6c83bf077c0f681e91a722a3cc338196864703bc2b740bb816e090a02cc05906460c5405d83c71be210ec3cc854d0ede465ca2e8f29219a0a821e3d3951be213fc3b794e9088102ee6f8816100b20c8c18a81670f3215343b791cb08624c6202cc167017615340b0805923961dbc3cc831506460f941aa87d4817702ec2ed8161062a1e642a6876f276a050cb8a8e6d078e51248b4405981764e546f884ff0bb6058419183150a9a4b647e290b7077a45a401b97030f360164029903705823c0c0cb40bb8bb605842a692f530da4b9c20480ba87cb63e43b443a1a26e454c22c8f4c81775c5418a87990a9a15dc2dd9849077a5c0c2a6876f0176628a191c31523820c8c0b085db27a90c8e1918315238219ec2a687991ace175c092981b02e259f40688aca86470c548e0867b0a9a0e82098c7a5123e21941918235026257fc183438b84865c5219cc09707c9059e18a816686331b7ca1986e2854f007c15381ae82cf0c648e086770d0a1e642a6876f02c263d42ed87db02ce100c12197150ce10c668e086830d0a5cac8b441678bbe15640b3946f06320e2c018826b06aa228218cc3192c5102ee019802b006245a419c91af16ba1e344a7818b0175253e2ac831900620e823c6c01f005600c4157433986721e343b686932dd91e36018801f04860ce62ef8355067102ee019801f0176253a1d0c21b2e110ce618c81670066007c018802b22d21e645209709087202ea157c76d13da1a4c19e41f38ea207cc092836d055e343419c810d02021e341d0805f23fe4d1455384108f1b1db4160823b0d260c54507433986da04940f982af06720e8665589a928310ce61d08d2b0eda017c34987452dda2f8455391fc855f1a6c1cf836d19560ce41d08d2b07320abc5f09825206d0abe1b6839f1956))) (q (ReplayFast.packedGroup 6 0x1e3c3c380d70212476444586e503e206341d4828b140211ec87a80c91a390a2e5fd82c100be43247fd83f30da22d146aa8b0e82671d5420c91d906561e3caf4828b07622b5c0fd81f9026510be539870285170bf4181872701c618fc3e9416382c61e1c3aa8ec10e41058e3c387550f6a18641b881e281af4ddc30c80d70afe61a206bd37708320cac084828b0eaa476406d823d047618643c795e90eba1d843af836713fe0d940d68163035618142ff8e1705120ac493d87d307621c9c82e818d03220c441e78fa101f62f7406b8ff285170cac20c875523b2036c9bb861902121e3c3b0822730820d9c4ff8365219206ac2ff8289056201443e983b10e4e111c82e81910516355a20cc32b18d60fc420c806f08321e3c3b0967706ca47c47d744198eaa476406d84190481102620487d288331d543da87710ec20d9c30293a30dca642c3dc4409b0ee4e8a201c6e712a50fc63c38bcc86570424af4832b07620c2420187d3203234cc19593710f0e0fc45e644038c7a18fc69343f18eaa4764195937101b60fc4c2e824087e30cac1d8878f0eaa04243af90bf05da4dc43b880db043e09049a293850e0a3ab4c66806f1d9e1e7c492884b07e2065c0398281224a42e47f9901f2412433a1f8c7930ebe500cc72432b865654ea1a9c98b17450cae0fd81f92bd240643e987550d410426af487550ebe0ebc1d6810905f20cac1f883010f6a186c38283530fa6185c38886ac87e30cac1d783ad02121d841f8964706150cae17c878f0f2623441d7875506561ed41e6861b0f0e1e3cb9d97c702f205d48898afb1eb22f0a1a9c63d1e6d0cae3c9878706561e4c00897808657260462f42f986a61e4c3c7878711a2427c17c832b002218843e983af075a04240f895e903f263ac03783f1080605e48894403af8e340432f8cf686a70be41d686210fa60b7c1d781092bd20c2c3889606865733045fe862306550be63c7879311a20ebc1d6878705f21024239878f0f261e1c468909f08120ebc0f883ad05f20d4c20182550b5910261d781f1075a1e3c3c988d105f23d6c1a944038f0e1e3c66084030cbe32a2201c78f0f0e330432f8c3486a723441a98c2b06de32721a9d09f06a62e041b78b9686a70954602836f18a50cae67e948f179d0be608487930f1e0bf41a9801108060be41958da085f307c43b882f9249e1f4cc85806e88070d4c0f88f5a87e31d743b089a30d2d0f4ea23806c86a71e1c3c78cc106570cac88a8311230d0cae88a87c513b50b46bba82d101c50be60f886212202461c28193a3058b01bc9274285a6d641e44fb427189ea64120e9d5e9116502fe0d7801f033902d65b98b6f0dd22dda047d6cf25f21ef2046c765223a2782045c22f1741000e13880030f4209c43ba89890ee61ddc3bc8749016a022c047808d017e28945108a372f6a0e24310931f0bf61b9438a88cf145902fe13880030f4a085c138829700dd02d613880bf016a1de43bb87731442643451b40bf84e2000c3d28285017e2b444c783151312074c037428584e20d14138800324a60b141428a18858b1d4403787a4850b271454c822f065502d600180b4817f09c40019253016a2a2c3bb875114d902d63d082708007247c1428003048e0be49af8271068a02fa044cf291b925d7a043c6770d7a635430f4003923e0d4c05a82c5010e029c138806d00060ad448c40038eda1ed405389b90006022426e40038bfa000a044c76d0f6a023c04486051f4d021e13880a700da021c0458089254a458c30081ad1edd0f1e1c38d5c858b247c46580b507a60b1498b83c687a7022c04789f30bf217dc31285450c422864aeb89ee878f232c453808b011e02241b8896b12f612dc2fc85450a1e25d402a8964858b247c465808b011e0b141b88d7712e102d646583c7016a029c98b9083058902d633b876d0f6a022c044808d016a3c1c41383d3063218147af43d39e0e09c405a806d05321b649a28a17294231bc1e9836102b90f4e04580891eca16dc7b843c784e20e2c1e383d3043201b21e9c76d0f6a0e2c1e3808f01123e9c26684cf19b60c049c643c7811e0234865438b904e1b2a1a9ca0b06e22642162c08b011e0e2a142c91f04e20d4c0088285078e0b141e993850402232c453808f01120fc453d861b08050fc6045808f0bf215140ef8a7087a7080454242c584e2004416282f993060dc44fc42c5850a247c1e3872f114e021c1e982c5046a0fb4339858f257627940ee82f9140a2772162c3d3058a0a1448f83c707e1100e9ac8a4887e31cbc04383ed2146021c54b43ed8e460f961488673153d0f4e142891f078e0f4c1f242c5923e0f1c49288f10cc619dc33a8a2d13120b14b4689bc87cb566411a43d386e256644c643c7848e023c04693a52bee4dfc4c486e51f3a0f1a142c3d3050a272a1e9c37306de25721c5c9eb269627ca1a9c91f06a6091c9af8297017d0d4e48f8353123e0e2c1e982971196229c045808f01124d649c78a49270e29ea1e9c76d0e5e0c549fa957107060a5c54c8f970f2652bcaec93350cea27521a9c24706a64dfc3728f97078f28641b889a08717091c14b8a8506a64dfc7cd8a8a86a709c4047808d2ad50caea35841926bd0be604780892dc10b1637786e715310a3e24e862923020af20f6c1ed1f910a161b8895484e30a14138808706b6) (q (ReplayFast.packedGroup 6 0xc149cb85388183061465340bd995a0dc45aa4025813e1d3c05e802516221cbc1c495e9029204943b0935b02e663cc18880c12f7e53f40c8818d090103063c980110f1e0bb415880c1022636dc680979b1b7105ce3b0935b193e1e3c1c487270fa641e4b3541258e5e0e24af48149198a43cc0b9936b07121f3c2818cc529fa5da466a8eff058206940929636834b06945809570834b00440c2c371169d05ce1c495e9198a4dac3e785030dca0bb4181904f1a820e5c67a97b2817b027c01280bd19b9053646d89090cba07c439b82ed29f905261c4814d072504a633b930731aa535a089cbd31ece2f42012c0bd18d22e640128caf13ea1d3c88f8c550022329cac48ca92f360522012ccaf004a31ec5cc89f50bca447c62a80111eee329c06d892508021fa4a7c943b1a361b941768bf52b3253f4bdf8183039d00964fa8caf1916009488f8c54804b31ec7bb8925124e1fa447080251932171ca1d982305da07c4a7e40258f22249c47089250fd2009205ed511147e296204fc8df16b102060028e2a809f43a413b90b8808f07340de8043258500760de880c802b0054083910f0206414c00e86572225007600a80810206414c08290f702fa402c0e4822d21aa3e4c14e82ab290e49e483e4015a1ee3e4c0429827009e43ec7ec8015222a007488281851066011c889817d031e59b482986db01d207da023c0470ca6402c0ba9052803b005488a8085009e007cc1390f7013e43ec7ec91130aca3e4c73f801d02ea402c4cf881d113e48447f3903103b606bc09485ed221212c41db84e70911007600e9112813f005488a8085009e3f64c1390fb004643dc7c9817d031e402c82986db013e10fc8ca917702e6442488781a52061027e2c29787103a19543ff910f1d2e414200ec65320a50056042804f304e008c00f801d21ee00547ec90fb1f261b6c0db818f02ea07848189113201606bc05e85ed1f464424258809f220a11342c5922a813f07840c787b102ea13fcb8180e304260ab41c297c719a500560018085009e3f64c1390fb255241f401c8023003a00841118015220a10fc2d7859d2e060a8480591132c56084c03281110aca4b4c59a909f161a20540ff83d50fad0056042804f1fb2609c87d8039003e007401090f71f260ed400a910f0486414c074809f2062079c0d780bd0bda442427284b115ee122204fc00321ee3e4c0428021003a609c87d804f1fb20054887824320a603a41da92a920fa00e4089825b222605f4316900b09561a7c04f83250ffa468ca1f90ef2822427a12dc5c10aca11343d88fe30da62c6a121c18f187e444c1fa9328844713fc27a9105002a443a0c2d237103e2524889817d14ba402a00ac003304e43ec1da8069010a013c7ec92a920fa00e487b8f93096646fc2258801161e0054443911307d605f4805822302221f720b9c00309b643ec7c984f90a0213fc2799109222e4454887906d076e03b48df87fd10ea22042458ed706c243bc0ec92831ad60c947b5909e82c71e54a7a402b8f561d743b0878b06ae570ca3f95291d8e058c0bc8173280605f41d99053075e3f648188f1f1e5e0c0c17e985f126600ac7ac8b9511fd058eb2c93ef0f561d743b0878b2b8651fca948ec7053a402c0b183b320a60c0c17e81c9045a06540c2972b172a090c5068acf1a8a14bc9c08f12845b43dc0c48f932856092c7ec418582c60ecc17e830328fe0d5c79796590f561d743b0878b2a523b1c0c2816d17290616a948723141a276c6a28d311655058e001900b00ca59641ab95c328fe3b1c0fc8185031e3f6478f811111a2427c1168163074e43bcaf482d3263a0754827881f09b648e4079910f1a621eb44ed422dab86063c80581851fb2044478f81f92cb21eac3c5947f2a523b1c1218acf223214bc11680f3221d08b6001900b06ae51fc468822d213e0e9c82790ef2f8e136c16981d50fc108b678f947f06ae234484f829d171643520b1d6ef1d8e2e8414e8163213e0cacae183572cb20ecc5878185045a3f6486a8f1f04b6281c918432b82c65bbc6d6422d975e54a4a278bb119c22ea2009d6ef213e4354163801282c71dd4b778ec717420a7484f90d51e3e1e8407882c705ea26fc492801310be217483e87e90fea48a49728f9324f64314c2782868027435478f80f105ea004c03f41338f2203240d741158f1e1e1c660872f04aa04543c880c902121d841b389ff06ca08b43e2907902c604cc76683a905662bc4384904d1f0606f47e5422d8ec20d9414487930f220d9ca0189ff021204543c787d30e4e63cc188822d076206340c882072172120480190ad0b160f22116c3a9217a412c32a90b4826704543c987870f2203243c795e919820954099829d0ec21f4cae8816306060a2c85382b306ce41e4a018dd504e2413c18890a1200641bc70790c12d2242d47c081d5045a1bcc9ab428bb0c20d920b1c79101921e1c08487d32ba204543c78cc10eba0ec40c6819103f607e48c4966b22020c4453590c1215a12043738594822b1e4c3c8810901921e3c3aa875f1e5e045477a89ad076203843e981770322466a099c7872ac903263c795e9065610641c980d70f0e36b43c9813331e61d7c31e81090192064c0c883b10eaa038408a876106ca3b3c76f40c98f261d7c099863d0fa61d540708115062263cc195841902c6) (ReplayFast.packedGroup 6 0xdb606e80e107221c4cb3541c7b1b201b2098c76d0cea1e5c18a87690262071c980830d82a62b620e3c797025504c63cb800d02570d5462e400d8f2e19d424493010eda0c540a981c702620034095811e82a708ec409412b8f3a17ac18a80d5186204ac239837116622d0422f96b4825719140958355222104ae1b88d68823f047c006c3550019047e0958675023e00f453197412e92151ca38933a8263263c037411f82a619d409586fb0f2e035449388e12bfa047caff8131148a57cc32c4131823e57fcafe80d5124e238432c867502561bec11d92970e5e047c29795fd02a6087c3cb86212be6519466f86190a9e2eac9a3860f29fe16041869195093e0d540c4812f02621fdc63a411f8cea04ac3b68797303a0db494b8e5312c22b6408f85ce86db04ac33a86fb0f2e29145bd41538256035449287e91f2e1c2c372803d0e6624c4aff412b825656243ce85eb1a3e12fa095c15300da1db43cb831506da5694ad39407041a04ac86694a088f719fcb0c8c7882a70354c34891f117211eca5083d10cea151c3b68797123a45ac256924b2b560ddc3728ebf2f3a1aec96d8153257112b63b680d5123e22e464485670a760c543b4447b994a58b464b957f236109fe18a9301219200d40e340d588f61e843bb80d50f4a01bc13f87752f4a327223dc27f0f4a035403797a506de09fc3d280d500de1e843ba87770d7230aa13fc7a124a61ddc06a827e88e70dc45a640d5895a035423d80590f4a494c2ea84b1248211ca258c4ad313a11ea256c0d508f601642a6876f0f4a17043d087750ee2494c5498c4103d217546e88d470f4e155c6b340d58f4a170406a4489847a503c036448394be528223dc3550f4a17043d0877524a61e7406a8d290a2e5bfa239c64f03d2304a223d36920565e8a05fc7912bae471c1c4990d198a190c0d793af017d10d6c1f96e2886708bc6264003800629f2218c003115110660018c0687eb000c52b43eb800648621e0c0030cdd0ece00191f6872f000c912438f800654da1a5c0030fbd099e00189b284c3000c5174215800620c2093c003101503ce0018810818b000c06240a38006202204dc00311390236001880e8103000c42d4017810239f2006c6750d2e026c33a808d2c1a4414051958908921a740068f1f002e13dca5095cd2212400444b87fb01e602447858f9281e7023488284490d3a028c00b84f701365624a5095cd22124004449919d080a0fcc33a86810eda3e841d99070802f19d4046960d001a026c88286810146120400b847c813702341c79366811b000c05186750eda1e5c34e8325086610e435a909f196a019c04692a326ce1af44e6854718c607748389279221e3c7c2af8f07218a03cc303860d059a3b8c88a892d20610236ac48a952212049c88784490d120234233846f21f63c7c1db84ad01e6549a046c09b0146562454a9109024e443c3cb86750eda1ad465a87af011a4524048870714990236a50869d08d23c7c22480a30d6a427c1928127221e03cc130907d0802444c3d78439086e19d4046947d17864d8cb7790c524763b8c7c9921d1c6d023688987af011a5bbc5e1408d8f2e5144962808d0dfe1ca2093c6751399028e04d86750f2e1aec75f979d04ce049c4e680a2824f10cc33a86bb2b121db495193a30a8e08540ab917e814710ccac48a952942119c23486750d761db43d78483080a2c5c10a8fa1024e4ffa04dc09b2c4e0e5a04dc34b0cea0f4c340960d220a028c889838f0d2a005e0068f1f08e2443c00b910909fa1b3a00bc4df002e112434e90010772223c449889f0ffe467418a84010cea1db43cb940707663e841e080910bda3e4c2448341013631b21d9c325021e049c095900b244240c21c7c6752c1a003478f82670d025624224876d0f2e4a8c983903d0a8e281488e82151f42071c095811f09420c648188fd91e0e49ec14e8f8d1f25028e33a960d002e0f4c0068267220a1a04ac484490eda1e5c19285c100de11fc24092a307e6101488e82151f42071c0878127025654cc8059031014644221a5c017072e1b94ac48797086e10cc35a838f213e443c1d9806f25463cb435e911d06960ddc1ead16d28610ece2248689064a444c233846f260e43ec78f84a3008203cc88488b1076e12b43d283eb124a222444287e9241a1fec8638734872f19d41e995890f2e1aec75f979d001a0e3c1cb911308ce1a521cbc76d0b8201bc24192a32746101488e81c722fd0e3e235846522264c1c0374375a2661c8c59984f70a664eda195d5ff2db90ab67928d9484b72b642bd857c8487140cb72422daf963302111c2e705b60eaa0edd82506c906de1ba8d512945069e5db83dd107906963d58ec70eba1a5c34a854723fe029c20841259ffa3112089c3d10b85021e0439384818343dc55940bd99520dc45a84025813e009405e80c12cb6372a060c09f004a02f406081b32c7254445408dbd1956330408987450e7e14b43729019195e2f5485988e511a6637c0928d02830b5da4a7e411385da044c6608caf17aa08bc85988ef109a09ec5fe8125872e52ba089ca811a4d03060608113015b58e495283890eda64943da95e9015a0d6430f89031a590306b2d8d36817b02f45888c68817b02f4060874f022758e495294712f464da481c81a722c5030606080110f260e3c1cf870b0e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x92030c79100de1e3c3b8875d004a1e7c49288f118d659dc1e3806d288e47942a980611f5d0f1e06b876126b6327c9b141198e3a63ac08c8b1487231e441d481088467574c3e84133a0324d92090cf2901b500961c881df071257a406b802519561e3c4fb87cf1862061437280112ef20bb4bd98434804b0e247c8812101ae009406d82330266111c3b0935b08be46a2099c389060a4d949b881850e2204ca119c38931e608cc182852d030a074a119c38931e63e44119402587123e4409080d7004a149c290823382e6111a012c3891f2201bc0124133a30e27dc794813313c5009698b83891f22035c3db8121089200949b484470ec21dc43c9935b235200440b9879f05064584ac08311123e22e4123823324d2476c1e8894331fa11e40c997c6846735fc6bd95f71af9048606b879d036608cc1c883c707123e4422387610f2246a4230931702e617ac06f98f3062206bc5ae812088c3035c1198391078e0e247c884470ec246a49ad80db08bf3b3c0c28b00888f3314bea4435904a2d7a1f0ca7f1b150f1e0918390873f0e2451d94fd030a41721c8ccf900222fda162c0152a3508ce1c482330f1e33e400880d717ee2c4c0ef828484671e3c67c801117ee570406b91a50f3a077c66a95e525d6008c113808501b64c5c11941a5a0721f3a0a0c63f0356278a06bc141071257a488f801117ee64340a083892bd2447c008977901ae4dac31f863d0c42413c1d88f9103e20b120a0d90d028219dc2a381a507224bbc24f84b0872319dc2a384ac834b05040cac76d23b226e20a0c76d032a05049c291d900da06941c4836504860da20d2c2b1012a0e2414481850762035cbea81fb245d06563b683890f6a471c2ff8a650fa60f84b3f4125acb20d6c0ca85e1003e013c3d5947f1d261d7c3ae878b232213d434a81a50c3204920cad5c3032a05e41ab91d528064fbc00f965906b61eac3ae8697268a1a54c1f83c72476013c0d28f55080a44520cad3ef003e59641ad87ab0eba1a5c9a286950a8e0e44208983f28c6013c0d2835723aa0e7cbe483c7099a570c1808195074e07e49e1878918b64612202cd6908be2d321e3c01f009e1cfc1ab91d5073e1d1427b93db22de007c39f874509ee013c1ab91d5073e0f1c9778677260e45e424b95c30bce17a49e743c7a5561b64783439f92be4b221c8c02323fe5d24af796f2824b049440c433d86e257ca171c27103ce346214fc73f0f9e160c3e6424386be0d8c7de42338bd64f7a0f9c0d53169043e62f8255174500ce0f183710e41007e5638ec706b600ccbd182e526d2048ca38876d0f6a007c26493c329424c1c230401f8eda00ccbd1830526d2048c00f8cc7056a1ed427b8e1d0dca14140a09471053a2bac30f89230a6219d4a5085612e9215e49b88107005e56c40ee83770ee2043c6438b0f235607cc8b68da683e72e8c5cc85d520b1021e14f8c608067007c18282bd0eda4da490b8918803f51c48b192a526d25e8c00f803309ee492409197a326d213dc0a0830505ca49c43b687b5010e187cbc6872c828351c43b687b502820b8c1e3876d23b22464763835502820e94bd183cd06b608cc764971103e643dc3b185550aba1a64c2f84348467048c0a083612f461db48ec83cd28e208f411d815703e619d438693cf06ba00bcc17861683e7048c0a083610eda476418281f30c2e1a3c36c970483e726e405c41418eda47640a081f304660b940669364846707cc3b691d926e251c49b4966f088d07ce0f9876d23b205049b89471254a05749b497a305ca4e446da960e83e71db48ec814126e2048ca3881f322c605749b497a30aba0b949c882430c2d07ce3b691d9299d048ea3883890245047633b92bb05224bbc8a493ce816325dc64e400d82a619d418a93010eda0034244833c811b03e4270808c815b091c8b595a0809f596c29983912c724a941c495e9009e11c470c80e3324a02b40d591c6809f0e449529639071214cc2028539155202c4c92971f0a2e4b440f9823307a204749ed839f06da013c5e184b700da08641b244b799822f3c5d78bc917c6332c5d1404f8712013c03784b715c642bc7c0909f215a39342c59003280605c40bb8f5303c512de660825519e1013eaf491451e9642e4892914d1f5a013c169803b01ce349c03c81c51d850e461b685391a3e17ac1198b0f023a4f6c1cf9925096e5ce2119d65b0a2e14e4224892b0a6604741cf836d324a1db422485eb040e347c11993250a92451485c839122b5152622497390f6a47fc02f84c9082115160278f4a8a73649405f45338d36649410c93db26b5147e0e582c9190620d4062411d823a1a543ae851e823b4f6cc92811d0eba12dc34b411da2fa1d1439e8105071257a408e93db0c260a1208ec791023a147cc1496f08a3f1db434d86950ec648b21cfc6b70a2e525a0f9c51706da07cc28f876d073e1e4c81f94af1f2e0d544b496e71105147e28b802d28c6525c34b87650dfd145ea628caa89bb1b6c257851e899b4b1cc14869a897f1a5c9638f111d5d0db61b6875d0d2e64943b084b784324d6a1b6d925017e0f341c4836d0ae20fe4206876d0f9e1f44388864703d656a434b867b15363b4a258c38920a90db63b68ec1324a0db466d84b10e2202fc9ad87611a5912c6c92836d19b60e2490744ada4f24d9a1c8c6a32849) (q (ReplayFast.packedGroup 6 0x3c3c17687b311ce067414e82b30562388c72f8045289a39ac03382d50d463a3c27c808b0dde48f4a9085051c720f440e284d930a636c45e0408b8ed6022c619419d91ce1d5c01287b30ed60674619836f189230549298691065a30da0cec0250eda1bbc11493ec82df008401287231d3a0bb40b7819d046a0dc45b2419d804a1db40ce92991b9d0676012876b0022035449287e9033a22b4619419da9aa0dc43f1416f804a1db40b786f90dce3764666801101aa247c47390b3174105be012823506e202460cf8b6c80431db43ab83050042025404897d328ba067472f8e6f1c46009415284b913a6275c4e886f91d39008601081050f6606bc0b781a930a62f9c16e836a8353038484081a9034505be010817d035e008408287550eb25fb442185b52102349a00bc16f02f6005a0d7c021020a06bc06f8ff92c0d06be010815f0eaa1d6c3ac819320f216e20d4c90f0a021cf2016ce951c0e06a408b402180420c143b6876b0ede00b418497df06b209040d781171c0e36c472f803f17b208a40088e7f178a2e6c1d485d31c9e0dc4c6b92c2835f177cbef87550eb61d64bed925f1a4d06a669092b708b23a220cec3050eda1daca2e8a871cbd00b63ad802106aa47ca010c02d033a0b6c1358021006a177c3b6876f022e10547448e0717e6113c747402d85b61d543ac8563020a0084016808504de05848fc8ce50729067616d826f171e1d6c76e83a72751063e28783db031215b445e88b91156236c25d81c10cc1062628781bf03865bd49de84ba826706240c790f71ea9045e0999519149606bc9458b0f036e1be40998357230a045c0d781a90d3a0ab412a819d0c9e049439190c0833b06dc37c813306ae461408b88f3033a0c1487a421d8d3a23e20dbc1a9247d06be0d781a9163a06bc0d493f0835f045c0d481af012e1a740db8377072506de0d790f5276224d447386ef022e06a434e81b30c9e4fb4ba588ec8367025c1f241af822e06a4099812525ae08740f74117822e2fb41b98ade822f04cc58793ef035e0dbc6068133024a43d40d48c130dde273c34495c30b8247541e4853d0c56595c50f87ed249a24d449b8515117210949f5811711ea04dc1e041af8c9e090411798c9026506a6b2d8132833b05cc362872f0f6e1a7439186e90266338cc0981d9141a31448608255049e094c219837d06a2410a0b9c77b0dd210746c29436826729d40998025247d04ce0b98a750ee604cc8f289df05220d14327801f0cee56642c790f50ce61224372842922da5ecc1bb82ed033a032ca0f417394ea1edc099837123ca259c1a2864f2b32163c33986e508523e949fc4133a51629d409991e502e600449fa828301aa247c12395fb158e43d2099ca7502e6004406a891f11ce1a240d9989b1a9a04cca354173a51629d4012923f0c9e29d48f2801f21ea0094929965d0dd22494176916d27f21fa4a3a83772c2e14140d48371065618940b98c688353007c87a8fa52c322c2c0b9cc912f6e102c864416d8dd223f449b96cc826708bc587410f80662e7a084c399062a576419f40c9863638d2019c0250065013e07d94fc806700cc3c3804f192a032461983f10212007c65c41098f0e2e8c3c9878f19821e446518c5f0cca06dc74f8c73190a149c1dd830526ca08d437288f281931e1c3c9878f1982013c0878ba3192a1e446518c5f00661d740648bff05e204246428133119a242c39a86e508061c0436e8a53195d04ce5d182f11982238c42488e91e8609ecb478cb9043e4d9c11a410985e20fec68d8cb91212242c45c884911d246c413d968f07a2087ca9240c9809e1e1c5d187930212317a027c7871b52013c3c98787130204246d3404f81921e1c0278d930f0e007c60d404f8f0e1e3c66080330f261e443b8804f1a2236cc187853d026637943368753117e4fa42b441338f0e2a740a495c8809f013c064410987120452064c0c90f0e2d82064c13302121e1c3c78cc10f220322099c7870f262602084c7871b4d00ce3c88787006503264b98d7907120322027c01f009d040e33581a881f7596c01283892ed257a40fd80fb231a0b440818b9f26d61f3c1198191031a060c78690190a6a4f241b4935b085e090c9c24103871203ec8c680c881f70e24af4911f03f65da4b2d80fb004a040c3b087910f1e4d6c8d48cc1193e06bc0718031062263cc14d8133021206440c682070902352c87a8b0f30ea298466b4103871257a49b587cf198a36d207dc95b01f6040c0b98389004a0eb4142839102da34fa142c241091d05ce1d280fb02e61f3c98f87d3019206340c891892db22d140d94173874a07e40fd95e931d5040e07d878716f20d5c1c495e916721f3cc528d3f31d605240818241196103ee0fd80fb2ed263da07dc76d01f60e2420440fbb24a4e8c2cb8c9f220241fa06bc71b09362a445354061808607241254025804a018400f829d01ae0e24af48149088e01bc14287610eba05cc17c935b235263cc1888dd50d2e0ac415a94fd031a06447d680fb20523d2a142c447004a018400f838901ae4dac66a89f7050a57941d881e70eca0da42448c7130c22352223c1df00c10f1e11a967729522faa030c02500c21db406b838926d61f3c36b93db2351058e33a816325b61a5210ac111042901860128061324a1e443b091a91baa3c1a030c061009e) (ReplayFast.packedGroup 6 0x103c5ae90e300a6270a00bd7df002d02fe02d984481175b046c040278eda1dac3b7872117861e0c11796c11b49005e013810d002d00863d98e071c9e388c73f8917031606f46f140178116009c0b780030eae1d54521812701be02fc74d8021002e046406b412781da0c143ab971d0eb6413c5ca81c50eaa1edc81c97430fa23a0413781e703d605a2045c02702de11243ab875501da3a3c521829d060a0bf4045904f024e07e434e86bf2b1e3ba47b58729006a07f473790390fa218fc74084a91d22446c42c90008117009c07682fd148605bc00187b30ed61d64045826f2b1e1c7c27e85030c1e367c74d408b804e03b417e830502de1d5c3aa86bf2faa022a013ca4302de000c0ce83d10eda004401381a5033e326c1b88b42833f000c3b78025085a1db400896c10f46247c45c819f3041069623e983108f1067e001876f004a10b43b680112d8214148db862b138d009e3b7876d00225b04012842d004d06763b78025085a1db400896c1033e009e6b68d83033a18ac013419f8ede1db400896c1004a10b43d1891f11721facbec856c833b1dbc012876d00221d6c6b68d83191a56ac71d836f0dca0ddc60e958f0e7a27fc67d416f833a05bc076875b1cfe0e8c4ff419d8eda1124001876f033a39fc1d183a906aa3a04727801103965b0474c846f08ce381c69d8e88833b1dbc01280030f661db43ac8e7f07520d5472780112d823a64235818b1bee378c27f88190c8a182c0bec1b11c8905be22480030f661d640b7802500de39fc74c819108de11ac233818b02fe393c7038e891bc638f402081c9224606c46fb8e4509fe3d8440c416f8ed605bc1828bcc82df05bc3aa84370c9a022a0b7c10d01da0bf43ad80e3024e5f7409380ed05fa038c0fc87570eaa1d6c39486bb1ff20ebc1aa972682d338f47228e6b24da0b4c1c041278eaa62ac0d2808a821b0c0c07640bf8eae10aa03ac0df019e2fe2010c7570eaa1d6c3ac849d24ed005e3b6876b1801000e521810d00061d5cbef80172a2a5784010910b30a60b7cb6a40218eda005c1208075021a000c2c2876b0ede1d640108e5f17b208c4008877324a6313c48e80bf22d6112421c95030c42478443f85d12f7646d41bc837b09c63a344b18e02817f045c2e98e98804357842ef95a3022e39fc69083a9024d005e0018021017e16143ac91cb0bbe005a05fc021017e177cbf040bf80425f7c00187592d5a413a010c0bf06060bf403a87b72fbe0434001876b1cfe0ea40b4904f02be14dc74a86d102de10ec0be80211bed05f63d9852882df045c3ab875502de1afa0b4c11700061d5c3aa817c817f0bf403a87b72fbe043400187570eaa02fc08b8169209e05f621e903d0d7e2a8cbb8816f9e7634820b4ce7f0752045c18180df0a6e175474c81931a42049e2ce8df6817f000c3ac96ad060602fc06d97df209e000c248810d002201d43b687590bbe540c31093f925021ba421a40bf80ea043400187570eb6618490196d50dca5c948b64075afbe02fc00182fd060601d409380110eda3aca03ac75500e9049e73f876b021a1db46ed8ccf17d208bc05f83030eb60e8c1458e5e817f1db43b58241024e2f6472883a31896000c98f8715017d049e3b6802500225a72086ce7f060a0c24bef83010eae000cba780e302be07141ac876d048216143d9875907460ea4b568117021a175472f8e3d1d32393c7408231045258040c983790a12378c703811101de049a086c30501d9008608b8003087a1db43b78f370b3a11748768196800739fc1d48e4f07463a040e5876b00063304010875701da0a7417e810d01be425c04591811e1e634c74e944d1fd206a47358e231cbe019c351804501d23a3c1e281690de21bf46f5416985ae037c2c2889501e612ac45a84a10bda18ec4488e9a821b000c0768e7f07460084bef87550eb6413c11989ff011503b63b6876b1a9d022e3b587231bba3a72001c00314860042001c02102de000c3b7802505da1db43ab87591ba235ec6e781f3124a1fa4196943b1b6e1abc6b0400381161d5c012802102de5c7478797df0eda05f43148e9d033a513473582d50d463a3c9e983c501da043486897f708d645ec16781c51d32381c72780030de21bf46ec40ed804a18a474e86a31d1e0b543b680ed02d209543b6819f0dde2f5a0cfc76d17b505a668386ef1a0903b674a8449078a1ecc1928fe91c4603b40d48e5f033e381cc29846f08d205a426c8dc483531db45f7419f83fe09d4985931a833b13e427d81a31d1e1a8c7359161067639fa0bec76d0ede0094010808b0eea1d5c0b7971d0d8a161417687550eb20f9cc698e910dba136c3728b330a023a540d18e8f0b6a0ee42e0817d0f3e223c48f8925113e22e43f4848d204249a46d5408b8eae0094010816f2e3a3c3c36285850eaa1d640458e9d16661cac9f9850109fa3a5426d81a31d1e16d474883b902fa223c44f848b095e3fa4711417d9d1e20840be8d20811719943ba87570ede0094010816f2e3a3c3cbef858505da1ecc0ce8ad1123e239c0cf808b0dde48f4a908c971ab214141e8836f09b20acc613408b8ede1dac619836f18460ac40458e5e833f45cc10f86d2833b1d5c37286dd0eea1ecc3b6876f033a12ac4cb83e3000a3a246f183bf2fcd0676012819d123e07ca0cec7570dca1b743ba80252e3a))) (q (ReplayFast.packedGroup 6 0x381c0258e8e80bb12cc0ea838e8097011434e800700063a54690811708fa00ec1608e5f2ff600fc0758e9125364a3a022c0031cf100ee02f9844804f1d6c83c402184e20d9a003c007000600ec0228449004e11ac238804b1d12381c73c8e5f1d1e03ac3f8888d0042161478092f30d3a13ac2768e9b25aa3a72010c0450892009c703800708e2012c0018e791cbe03ac3f8888d04f203c42358e8f007601748ac88231d3a1f6473582e71df217cc08080210556388a02ec46b1d1e11c474483b508923a6c27584270b2238f40bf8e7e804f001c3ab87550eb61dac3ac805d09e613c427b84f524ee1b742da87cd1d3201bc6cf80271cb9017602e8e9881d709e4126405d808a1124003805d08ca012c7038e5f000639e413c80f100f61fcc3ff803b2fbe02fc0808ff8817f397c0018e790eda1dac1608e2317b204fc2558fd680bb381c0228449000e000c3d98e791cbe11fc747827901e200fc05f8585000a4ce46f18e9100ba041205fc00700d3009c72f4045800e01147038e5f1d32035c0c14045822e00ec00380030f661db43b780451c0e018c73c8e5f04f203c401f80690fce3a245d98bb5017e1254823869d09e6000c73c87f10fe648743ff97fd1fae39ac71182e70d6a0404c038e9d01c63a4416581c5269102fe27980031cf24c44a00844127a6168c74d80351d2259b4b8384e7076639aa034c0031cf209e43b6876f081e132c2558e8b1c4501160bc8044807700ec73f800303220ec2022c76b0ede042c96585370bd613cc0d1403b800e397c70381271d1e00fc01d8127008a3a64224869d00061d5c3aa80bf1cf23a0435f958f04f203c4164811905d201ec034810b0fe23a6c446910120023a4205fc12708fe0112034c1d9017d01160938007022e05f474c811700061db43b781831bf237ec6ff82c900d211346fe840f097a132c2558e011bda139402280eb055622540e581d91be64b2c7024183822e000c3b6876f08b611547418e73081e132c13c84ab1d16386a0becdf51cae115472d41278076001c0934169822e1754bf741279c0e397c74c80d70872009a06bc4f30f66045c0b7988101ae161402e80051bc502fe22a84eb04cd00ee3aa81690fa2001c01d852f2a1a1124599817c80771d540b487d1000e000c01d82c10202132c4fe80bf024e045c29b84f3108d049e3aa81690fa21c8c0038182807712ac3aa81690fa2001c3d9803b06d663440938183889205f60018e071cf2397c7408e9b1d3a03c413c803f059207642778266824f05a400380030a6e03940808e071cf2397c7408e9b1c463a74031803f059207641558e0a81cf000c07880e71c2900ee2558169000e000c26d84f30a42045c0938e071cf2397c7408e9b007603ac15580630592076444a41698eb65cac27a8621000e000c0be804b1d12381c73c8e5f1d0203c413c82c902d2042c9658535089212ac03d87f10fe61fd444688810ffe20e47eb8e2313fa3a441db83e9030617042358e8f18ca5364800905703aa07443c095488307000c3d98e990aca378c0c183ac82d3000c1d8404b82d237f40258df482fb192400380031c0e39e472f8e811d1e03c413c803f02324b2c77c84492a1a01ec25584cb0fe6388c3ff8fd68233381c01f80031cf209e416487b30eda1dbc72781cb0232139474897fb077e12f471197e71236378a08cce07000639e40788396800f01cc00340bf8eae2b0c36e4007817e112400187b30eda001cbfb8e071cf2010408c8de32f4239ac03e87f910c2000c73c876d2f4239ac163827701e24c3417a41198eda090405f800708d63a6400285851cfe1db408c822725290466001947508d63a6400285852fee04bc7038e7901e213cc34e81190f8e05f471e81970b12042c74d81e123120b44b72417d86aa05dca01817d1c9d046608881191c79001e05f84491cfe1ecc703847f0316378c003817f1c79067e001876d04160cec7b5819da60a0902003c007064a16340c88e4e800f3a3c0ce80071e4a39aa003c0031cf203c477787f1170e3a6c40d811104ee001c98e8e9d25aa3a020cec7570eaa563c7f086be82331db4794824102ee0d5414e800302320ec42c2859b000a39a45c58e768233000cc2f83b0817f045c423811700061db43aa84f31c0e39e4031816f01e23a641208227053a110421f85850b3a168c74d8e3d03ae02fc35a8e6b04ee04642738e91300e0af431489b506c21f4208cc2c7010102fe0eb80031cf203c403187b30eae1d5474e86bb059613bc05f80c51bc64674b8941058eda1dbc1df84bd082d035e3b6876f08ca200a039c05f00061db43b78241044e4cc420b84cb0259005e5e483e3177d000e00b800300e6381c5218f3a800701cc00b80030eae1d5406b95b11c0e008c8c140d7820a01cc00b8003088a3a3c70390f7258e1eb406b410580e6005c08b80030232381c0829829010a3a2401184431d1e1134c188e98823301cc00b87570eaa1aecac78e07020a0214011821280e71dbc00180170ed6045c0cf8073202a05bc0ce40738006005c0cf91950f6601cc08c84d680e7000c00b8073022e1db43b5876f081e17ac22e419f802e045c001876b0ede3a3c22a819d8bd63a620b7c45b1d1105a6020803f1ca9049e711892f108d0466aaf84d0821b39bc1518e5e81af045c3d9876d0ede3a54703844b1d12) (q (ReplayFast.packedGroup 6 0x91c3ce8371194e00941a293f5013e08d414196952bf61b94bd18c3280431d3c06a891d22d6247c123831526024ff401080bd12de0032010c0030e9e08ec11e802106e22d4433a90dd026100860018ca90cea437408f401d8d0a00c414c831b0192622449e40098cfa12444378b8d0dbd001ea508ec9003e5932002cf6b2f95000e0038e7f030e002401080030e8200743d9876b0ede3a7473c8e951bc61cc400285852e5100260138009003a001c3d9846d1d1e38f4c218de2804f60440034009800e00248be8e7f000e061c08b801d0f661db43b5876f1d12378c226802d000a3a3c8f1858521ee135a004c117003a009c0048e8908ae3a52013c117003a3a3c2288e94804300840038e7f030e064c0bd87b31bc63a6471e983b1d3500860038e7f031a00e40038003004e61ec0104027b01e001a010c00721ee001c73f818702f6064c013811700421dac3b7803b007e01047238e111cb606f4aaa8004808300843b6876b17b100fe0018e251c520aac7ab403b822e001c3b687550ed61dbc3ac8c3d184a144c1ef8e331c5e171402988030b7630ba013ce7f031a001a010ce7f000e063401380210073001c04180032fbe226a016c5cd0009009e73f80070042009c6fb847708da00b474d8e991d1e161c002402d8f66378a013c187000d008608b85d5003b39fc00381931d310026003876d0ede5faa003c009005a007400380030f661d1439f90810a5a00e2004c75b06ce008400e8aa10011008600e80090eaa009c3ac8021102e16ea004c009012600b400e800700061d1439f852d05ca09c2004c75b004e1d5c3aa80090d7e0074371803b01720d92010c5df0059002600380030e7e001c01680090a5a007427a87b30eb60ba401c803f012a008201fc7b3003a002427a8007005a14b401c8292804f381c01680092fee000c73c8041000e00b4001873f089203c401f802700f500e63e582eb03d9009e3fc80090072001c001802d0e7e0ba4232846b10aa14b400e84ff2982009c00e40399cd62184003872f01e20b1c17d402d800e000c3a28755007217043b7876b1a3e1d6400e81171c0e115401680d70b7500b6016876f0ed6347c2d78e3102e239ea01cce070072007474c876b0ede16742f540398072045c3b6876f081e1f9a01cc1170fce12ac001876d0ede00e473980090996386c0228e0d053a0aac1228e56808b000c739827900e6395a01cc0090ed61dbc3b687b3092a3a6400e85eb0b3e001c001852b097a132c073873f1cf238f47488ea309ca3a0416481d5083201cc72f401d8eaa1d6401c801d008a16d42524045803a00e408b8e07008a05bc74c4045808a007474d80391c0e0024003872f00061ecc3b6876f081e132c1de9015095612548768a7f07c2012402581691c3e38cc17b804705860b3c725404b9cb600b4712404984f2397a01fc27704f239ac6748e5e803b00e470380091cfe3a6c0c887550ed61dbc3ac82590bd605fc2c2818b1c9e00fc96f8101039a03bc3d98de31c7a0074711403f9cfe062c3d98de31d36073401c876b0ede17ac2c28e7f02fe381c01f80770fe2206cb898e3c807f39fc0bf8e3d095600e43b5876f0bd61614bc3881d103e1ffc8288e230012000c2608e791d36073470380ef00c609dc13c8e5f0eda49ec6d78e611cca139cadc401daf0e206c00e40399cfe381c00480391d3611c4235844902fe062c3d98e8f1d1238f46f184eb0b22012201cc0090eb21d5401c85b51d3211fc03980688077000c39f800680730024003803900765fdc1bb87550eb216e4001873f0dca149c3b6876b0ede3a6474d8e3d0116040c2c483e31ae200941ea403b9d020024bfb80070012381c01c8e9b03b21d543e887590b72149c224806300061db43b5876f00823a6471e8e790b12022c08180f105920f8c03c8d730fe218bc04d40399d3600e473f81771c9d00e63298e98805b1dac3b78d1f0b0a0012004c00700061d12003c0031cf200fc01c802d0012001c01d8e071d2a000c1288d8900061db4120930503fa1a7403f87f1243a097c735403f8012011470382771cd500e600380030eda00fc120820d24f60a74998805f007239d46fc8e15009639c201cc039007e0834998805f0eda090414e927b0012001c70382771cce384c731804b89661164a294039807e49ec003820d2662017c01c876d04820a7400480030096348c70387b309b21db43b7805d1cce3a141638bb30892412403d405d9d1261343f987ff046e388a025c0031cea37e470a8e711c86613201fc0031cf200ee70380091cd600b40048db11cbe00fc34e80072ffa20fc90e87ff0fe201f422480eb1d2a02fcc2697e8805b002400380031c0e39e474a8e6b04a20b1c13b8ba10e623a74016844900763bcc748804b1cbe4c6c3fc886105520bd2025c76d048249ec14e8e231c5a49bc1a0403b800639e413b82511cde012c101800310a239e2004c00700061db43b58249007651347038e791d2a012c02e8e5f057609e45ec8b89170a2e0c398800880bb000c3b6820b0339012e3b6829d0482043201dce070076012c022800700b903ae0038d2080bb1db4120869d2b1e1b9474a8e8f01da397c0128279007e08a4ad5833480770114003876d0d6a381c74a8e9d00c61cc45d082791cfe397c6c4803b1b5e49cc0cf8e891c463a0402e8e3c8097) (ReplayFast.packedGroup 6 0x494c2a9891f213222e44898078803700fc036988f004a00fc0368007022e1a6c46a83d10816006c041809f0ba61e9448f8925124e22e43f488e124d2008430d80b92362159c2b697210a76174c05980bd2c222c2205cc03f00da045c04f85d3000e1a6c1e8802511aa102c00d87a5123e22e493480210c36249c47097212362159c2b6853b016602e405ec1bf2a7902e608b803f0cea02e43ca88d881732b942398321008102ce3ce8c3306e23fd410d8b48813f045c2ea80070f3a027cab98c32813f00fc08b8007004a1a6c1e88083013e554c64b409f8a320c1a041c23525d2009468787a1123a21ac4928899123e22e42e9837116da2c0c5b88abb061e46c42b3856d0a3201042a18541026e118c11082750695006e012803f000e342c34b8663003608d43d08925123a23c4435837116da2c0c5b88abb16ca5a348e987bb2b19006e0128d0b0f4234d4003879d007e01b434d86970eca009468581170036023404f82ed01060b0204fc519247902365d08c3306e22c145ba986b16cd020e26793848037009468587a1123a45ac48f8247003501ee30d8020803717d47d793fd2ced001e01f801f0036045c2ea807b2942001c1e880a701061e9203dc03f00f6007c01281170baa342c3cf892511e2023411a96772d6e027c1b99227078d027e579986b15b90236b5f85d5004a342c3cf892511e20dbca5f837115b62b4cc358ac48107247c45c85d5010501ee01f801f00f5020e010926926a101fe03f802080f7107c01f807b0036045c2ea80830dca0094685930707a24e1c3d18021123e247445c916b00fd020e33b8547062e4d9a03fc02524d25ba4b58407b807e006c036807b00be10448ff807da546047203dd307007d006e01f807b06da4f6c00d8675083e3b24a50913d0a8e518c9a28ff724f2082c25f94392bc658fc358870d2b9e01f4065937d1a72567a03ec003022e14c449f82068037000c01f974900f60db408b8a5b28c64d1403e8bf300fe020c95487630eba1a4c09d8a4514723c6400d96fb0bb630a48a34083807e01ec1b68a5b00fa01fc10c95ad0d2a5bdc0ed800307461ed40258573222501fe184971a80fb000c33b93072b5a151c93c8ec1172101ee00f803e80f349a401040738cee244c50d802080a70ddcc73403f80222fdc029811700e6175401280112a9a004414e837123d2249c470891f114e219406d821f15fe2c949ce850f1ef25bd409792fd0c6218ac0108b43064e2cd4c638137007d01ce08b807300a501de1e6802080e7175401280112a9a47a449388e1123a45ac1b88aff00d200849e59763016607c41bb937116bd01a600191d880bb18940104053822e014c0088003004a32ec929891d22d617545748bf7060a282401083cd0f6a323430d818f18f9014e08b85d5022e004465b8c570ef2009465d8ae900a604bc02e8c8d016621c4010862b064e326a02ec0251976494c49388e10c6d014e0088cb7004a32ec08b9253124e238448f88b900a632348ed80210ada15a41e883db0a7631f428c93b9060e4a02029c011196e014c08b851922a24c5c29740538022315c3bc80251976045c0298cb70bb6326c315887080a74c5c0128011197647a448e916b027e0c141e68a090041012e2ea8116802b43dc00a804382f6061c0c68ff320c2407c7d68043037a03a40e4811101b20dbc09c40059c3a0012024c11702c614bc96d912c808f1ba411a404586fa21f404640418ee61e8448e916b1df6249c470886b124a1fa448f88650a3217549ce8d43247a21c433086f70f7618ac10a8cc8807f092c25d403b8dca1bbc116403987be045a016d8af0a4e6354ac483fd2bde19dc61d9414804f1aac35487bb31e10086010837113ea1d3c0138ca7003e32b40168caf004a027c3b987a1124a1fa401c82352b3206cc33986770dca31ec67f87330a22281408b4039807200841b8874f004e329c0168caf004a027c3b9801f195a2e643d0891d22d61ba43528a232b9629bc65483a50c4207e40bb81fb03a65f3caf9403980420dc43a78027194e007c656802d195e009404f85c1007608d401c80c2807727d414886732db500e601083710e9e009c653801f195a00b46578025013e0644511402d803e32b44fa8357007200ec62a965b173208d43918ca9055a027c374803e804f00841b88027195e570cb2d85c1005a32b4b2c811700824c5c2ec8c7b0a3214bc32295f307ba062489885771fdd01060108371004e32bc016965b2cb2045c6568c8b154a53c2016c00300420dc40138caf2b861d3c3da802d022e35d42f1861e805b0dc401693ef1915009e3448027002100b600187b50d1227d40f782351056475464c4021805a2d5c1ad8021005a2d5c020947f16a1010657e8ab506b6087201fc255218100eeae194a1028e053a01cc1252b86596cacc81b30e2e053c3d482e0805b008457e897d0e9e1de40128011169e007c5aa802d16a656640d986730cee1b945918cff0f422814492945f022d00b63a7802112fa00445a7801f16aa009404f8afd0ef225e414e965d0dd24fe48b687a103b20ddc1bc89250fd2585c13086a516a219d4244802d1fea28146a18116805b000c012897d06ca0a3486e840480430a5c1ab8b5316ae009c0128021013d009e0138ae7169e00941a2809f16a61dcc33392b51569009e3a780d5123e)))) (q (q (ReplayFast.packedGroup 6 0x249448e87e922d6046407b94f90242585c32883f5135e4c5c4d84121978e4c5c5de40f7ad7e00b405b8195003e2e8402587b704ba1ba407b4119805a5afc05b819524a624748b5801f1742012c3db93f92b96097407bcbc72f1a047c01a40b7809600b4b5f87730f6e00843128083003e4fe45d0825d0dd221c45e3978d022d020e01086250cee5664bb0988b0dca02842ea8129022d012e01696bf0ba247a40418677032a012a041c0b7005a020c2e891e9124e238449287e92d7e007c5d080f713760fac5de40f78ee617448f4891d22d65afc016801f17423bec04189250fd20a74b0c95cb2c2e4f74b2e89af0c6214741648080816f00b4041806d0ba247a449287e92d7e0dc404489ab17260084214801f046a58645d040838ba247a448e916b124a1fa4b5f829d0f6e020c1b889a501120084053831317420fd411a40898ba247a449388e1123e232c45c8668810717448f4892711c224748b5891f119622e44a58083004218948e694e728aa4bf4b7493cb23de13a441681d105ae03dc0624083ad7e252c2e891e9123a45ac49287e9053a1edc053831317420fd455d4059804a1b1a016c0032c1100a6016800680231bbca7c991e8007000c02c80890a9e15443b1816f19fe009400880d5123e239c00180db043e51ac02c80890a9e00842a687670a76358c1b8808300522dc2044c0110006036c02c816f0d12048411393f5062a022408c80b703010226ab8861901110166008805901aa247c45c88e7068a049c2b583e3313e3a1c3a38321069d049e00180db0006035448f88e7068a087ca358f6880b3000c06a891f11ce036c10f946b068a4ba46b14019804a2dc2001c345024e05bc0bb80ab00220d540b7805901aa247c473817b0032457480990b306e2198c5b28383133a1e5c0014019804a016400880d5123e239c0b78689134e51acbf1801882ef049c008835501aa24943f481770a0a0d144a882ed0e7205ea0bbc127068a0094008835502de016406a89250fd2212c48f895105da0bf40bb817b0e6a05f41b88abb0dd22b020bec8e722ba152c809822f21660f441b8866304f62d948d382492f2905ee02c801101aa247c4738ba1045e51ac96041778dca559c39a84d317420f442a5412782de2b1c0084059868a004406a892502de08d47738011046a05bc01e97e3004a0354492823502de13146618797123e239ca5883d1048e05dc4658689070655c49fa828d05120a0c9a6848500b2325ca53811719b2186cba9986280b3068402c81272d2d05de0b7868928ed05be0f4816f0022035448f8689027e0d1411a8347296a4c5c610416f8022035448f88e7004a1a24a35822903d205bc00880d5123e239ca35891d22d6091c18a93fd16f624320b7c16f0022035448f88e728d6087c05380da82df004406a891d22d6247c12388e7064a00940f4816f02ee199ca35821f01b63efc3b986e920e657ec9ee96cf0c42076410484850fca14ec2f78eeb004105de0088355002205dc68b834682ef1a240b8c24120f905be0f4801101aa247c473822b28d6345c62141698c1e00820a8c4b501b5053e10b8147828e00fc02a9317027d051e01f85df002207c401281fb028e323462b8cbb0ba21de43d197bb124a2474310862511e221ac01085552a0632cc2aa86210ef2009465d89fb17360954c3580272502106c9cf958b01b6180409f988b26de2cdc147414780225dfc008803f0bbe07c46ce9819004a55343b985d12f760dc43d186210c4a2adc492891d004223c443585551872540c5ad91d330d60ddc9408b37072505161988af0802f087c06d813b027a08bc00b413b96c232e207ac38906d1028e2c28025007e04ec6838a891aca1de40a2879f123e249449388b911961fa447094f92876430cc1192990dd61bb431081cd01ea5f0405180c51b0620a4439863523b64afcb0d41458ba2360c02a85f482770544592837118f904e637495ab00de356c28a8306826f01a40104127a6020c546c781ad268e05141948f330d0d047e9808315061a501a08ecb69158904661068a028007000c13f411180061682086c0030b9d041e00185a8820b000c62c410380065512078c003139103be00197b081db000c65e40eb80064c52074c003296d039e001900c81b3000ca6940d780065022067c003232d027e0018768810b4a8ca2e404b865a0082021c3db2cf500d600d809f00a2009401a9509010a041c9c180430326222a021d50928ad00d601a809f003600fc30c9465258e014411f95091dca096a01ac01b013e014401f8117006200d433d820d041e43dc04280cb019e041c02180252b3e18649a397312342128c69c937d0bb64eb40c382c48087006c106803f0cf600d404f80430632101c30e851a8087027c00d8051007e021408380cf21ee045c107867b006a4d1c8d0804b058a064c021409fa62e045c2ea809e8187000c0ad85b307b102fe90180be8173000c3da409f8006027c003852f017224fc8a840bf8d6e3dac1348af9047d02e6003811706560dc428c9908816707ec0fc8ff903a5027e003852f022e027c2ed845c813f001c012852f013e045c9eb8fa303163c4a04fc0070a5e045c32283a101070cf42024079804a494c13987a0803700fc00381170036000c33b86fb004a01b4c3e83f707a2071c9518673003a4d442fa85d3128e) (q (ReplayFast.packedGroup 6 0x406d800500334bdc33e822719fe0a44c459761001a4c140648605017100361818e21209d002e000867d000a003401f879508720064589800a8033000433e8005001a00fc00e96230cfa3dac13487190dbd00560008071001b0a5c000400b813e5d84c4590d331160a44078400580024a8c00281310906045c06a891f119653b42c28797064a002c33e869d26ce4c1c2a38aa70baa0034af789b7055e27b408280e71e0e49e40fe8265022214ec97d8021090a407c86790b90bf20b34131400d8f2e0124075833702c50026297910e800b003408b80350baa0004002800b0cfa1e742a380090a5e058c2f5801517b90026000930707a2003408b80350baa1e9448e916b123e22e400486e500322ab403f40198002004e9518672801b0004ac492a30cfa003495d9148801b0004bc6802500163b2405b842d29420f4433e85472b121124002802d24f208fc2cb82950dca00643d1892510961fa400d98db001a119c23a80410e6a0bb40094041885a1e8c49287e90e6606440bf818b2d22524c63b94dd1d720c8c04e81bf09be147c90085f4801b087c00086c5005a444c85c90cf050e214c3fa800d05da0adc18582811f5a03947ff400d8a8a01340c3818d0019006e012842d0f46247c45c803d2aba0dbc61640199ade636c60c400da1d242e47d690cf20c20f0c7f9400b800219f476490270a8e628493c4001801a002c0008025005a00d498b80190036007c02a804b06e2018c022804080c72dc45b5808716e9010620281f3123e219401a931700da087c20093f904da4e7409785e5039d006e000800b006a4c5c03684010d2a4f6c03140198002002cbc68034801701041b8802d004a000400680190016006c0329253124a24743f4916b00de1ba4b0c867f1a86045cb1b9589164101be01680250002003400c800b00820194929891f11720dc400f80792c6e528403783d12f3e2cea03cc02d004a00040068019001601040329253124e0dc400f81171676264c463802f169101961b8801b003e2dd41b880652c6e5624a50806f085a0f443d2891f124a247449388b90fd221ac4708bbb16120dc41878f0907d501963ce81171a521464b38916705e60bbc492891d124e1fa443588e10a16196433081cd03ee20dc417887d01360dfc0328cc91465010601680250002003400c800b00361e7400f8c33008217443d2891f124a247449388b90fd245ac4708079142a31843bc808d022e21c428c8d432ce2142c33086ed05e60734079809b116a20bc0fb80bd17ca54c431a408dac6e52849958ca480f31ba46a181172c6e562423d40418002002c3ce801f186600b4012800d0032006c764823b192e01e437489252b561fa46448d432f86045a00dc01b00de58dc692401b846a0dc400f8d0f0f42249c470891d10d624943f4808d022e006c10f80412a9e0c7c05488710a32350cb38866105963cac17981cd03ee20bc04d8f09145502a600f8b6c8083006c10f81171b1a36440208cec811b08d41b88d0f0f42247c45c8eb729420f44b1b91b1168d002e7d780a9011a494c49287e90016045cb088c6a80170234929891d22d624943f480a90002006433a800d005a56241e980b718d6002c1b8847a816f5f0c1059688811b00942fa404b8f3a07cc49287e9186608d40518c7f0d4a5e6c0dc9890803300943ce80010096007c0f989250fd223c4006802d016e006404680871632586459340b7804a1e74000804b003e07cc48e916b124a1fa4478800d005a006404680871632572c37496170a0a02463128d430042045cc0a8c9107fa5eda043c6a52f36021a00cc0250002012c00f81f3123a45ac391800d055a02dc016823506e22c0c5b68b65003202442e8965704aa56bc5a390bb0bbe045a025c00d004a00b40548d0b2cee3ebc635804b0d4a302a054c00d000200943978007005202e422492a500da36ec30f97f1043202a40ed8edb070a3fe41c3838b266e136c3a283a3074e3e4c7ec942b2212137488740b7a6a2000400f802d004a00340628cfb03e6249447880b6818b33cc6758ced0d4a33ba05bceb729521b52006c001016e0c5433a8131001a03a45bd40b7a7ea51341c18001005a0d5410b9887069201bc34b8ecf075605e40ba8f1a814753e4b0c969280c74d143ae867b148a2cfa02ccbf1022d012e37398da801b047c00640458c324e14000400ba4a624748b589250fd2002cabb82f128762ca2005cacd0cfe2b52000c00100062fda000c001004a000c75940018002000c94040018002002c5639253123a45ac01f8045014e149c010967326c90116a38803f01b6011437293650a4a14b4b308ff905fe305a022c00322da56ac1bb9371028e0dc464d400b8002494c49288f1005a000c4c2800b007e2bfcc358b5b26d25e8c28286e50e1e56f46ae92af1685002e5638001a4a624748b589250fd21dcc14e8003005a012c19280591df6572cb2e961727ba18c417982ef000225fc0224001a4a62494425800306e20df443c887b1076031403380630002002c11c827c80b3000c21a404ba4a624748b5879d00960084b7486e900b1012e3ce804b00b330cc0019250809700fc929891d22d624943f487732c2e4f74025850506ee186cadd8c0f07fe4322025c003014604e2016c02d004a01645d2402d805a5afc14e804b016e065400f92531742) (ReplayFast.packedGroup 6 0x1443bf802f008e14543158cd12caa1c849c98116815b02dc022872f0366001400a80750cda00943778805014600d448480ad120d03062419636817b00bc03a40b7803e30cc01280b7270e0082054c0a9004e0012054c0b7015200b429f86250116199c05e80350efe591447d89350506232c48a959128a902f63748315070655c4b1481a11146011a05bc01b004e001439787b7000617b405b8cd9006902de054802d0c4a0c943bf9645126a24dc46588e928aa06d400a90452d1e49d4390963700e902a6ae293170089009e013809b803e30ca013c0510e5e0a5c0a48035004a005401380998e5e01d44228392804f0a4439780510292009401d8297006a1dfc01380210cfa622c2428099126a18943de40998e5e014404c81490049026646588a700a2009c010829100364e3c0d081bb274e0da40fa93590eca0e1c0229761280a038a013c50d004d015e288802514f20f746e080050cb6087c33184ab00a2003614888572ec200346af8e6c804f0a44054885731525c5407f802700ae052cc75839b157a038a02bc39d0de9009e05498a92e2a215c14880b7013603fc02b809905da065404582910eca19f44ff807506ee07943a5849d022e1b8437284f70a021cd45578909120e1704a79916b2762009a054c0bd079a02a205ec72f017a5f4c0a440bd85221d949ad40a981521cbc04b821f032a022c148809b26de622c372849f0cb6610408b80bd283e0af4052913302023a847fa80f10d6211f2054c21f032a022c3b2867d13fe01d41bb8a35015102f604b8291016f5d8400640b5ad024fec9ee409b81360112047d16b11ae023a053c6670d164f44472848522d64ecc69c4095824602543c3806e812b02543a296c523ea0e248e3936b061257a4171409d9aa6045a04ac095073a032c06e80d1013a1cec14f87d30ec209c48d4409d830a025604a80d301c21c4cb62839b0f221f4c32380a70139025604a93c3013902ce821808a813b0e2407d94fd31e6349a04ac093012a03d2031c25506e2002a02bc60107ad007e182874500be007c02b809d00c6022c18280b7000a199cbd189192dee1b9414181010d9a375cb88409d860a1d1405c861b0a4614aca388ff901664dc202fcac7060a1d1404e8377079a008402b9471060a007c28280b7071202e41c380c1017a04040859711025a47b41138f29267a017c150807f02d602d40cb40bd860a015c98b96f6816b170405a40b7a8e2007c59b40b5a0b2229204ed31726e24f3402bc09d000a0a4402b40a9804a02861b8801c80af4a9404e8005017251c4182801f057a0aeca0f8057098e3ca47e1409d860a49c404e97a2802f022c82180172aad027e1b88000813b0c14362809d0e8a51c418285250a5a59e49b88ad705120e7c955409da54a5e8c387947126d21494071830503f20f2a04dc371007d02361b88040800300040a2408b800204ea01dc001007502260008114810f00046d64085800202d2041c00106a501fe000894c80f300042d5407580023302039c00117b101c600086b280df00045e6406d800204f2032c0010da1018e00086c080bb00046ee405380022932028c001142501360008994809700044cd4049800236ca023c001194501160008c848083000455f403f80022cb201ec00116e500d60008c5e805b000464a40298002311a013c0011b2d00960008cce803b00045bb401b80022bc200ac001174500460008b4a80170004583400780022cf2002c0012ac608d2001c001199e011c61940018002000c0128007000a0052001c00700060094a3b800b000a00041b88b3707262d8c5ad805316bd002e00380010006002c012801115d227ec00d803d003a036c63e8f29044e009c64d81670f3232340a8802d0aaa03b42e88029031e045a016c001000e002c012801100062ba400d803d003a009c64d816702a2323463e80db01aa247c45c802102aa21dc0288117005305840a79506804f000c0088007003600f400580251976035449388e10c5656ac71d85cb0dca0ddc2ee401d800632ec4fd801d1936009c2868020804f18cc514912a803b000c65d89fb02ce089464680890041006e0018025002232ec0028cb30016001c0008a2931cd002e001800b0022009465d4011800219dc0088007137255ea005c0050002001c3db800b002b007c0d9400b8f6e000400880db010a087c0038005005a000c6598c571e52002c176970f05222cdc300805722661082008c0070002000c008801513f6143200ac001000e19dcc834011800a0004003802100224c5c01280151986325c56885d1123e22e400f8072802b001c04180008023000c5749317004a32340448cba800f000c5fb801118d6005400092a3052e001c95280751e0e3fe40ae4015804a000400a8297005100566358011804a005400885f50e5e001400080032a5a2fdcac686771226017200ac0110bea1cbc0028001000643641b783710cee2b4c489805d2b19004600880db043e04fc2fa8773005a00140f9891d10d624943f488f1109600041b78371131e2b4c5648ac5023a639cac68b7d117656cc1bc837b061e09f401382f30a0e005419940118bea00140f989250fd20044a9640158b22201a005c25524ce2b42002c00b000600145fb400b800a000c000879d25ee005410286e50016006c98b850d01162dfc0508eb28037))) (q (ReplayFast.packedGroup 6 0xfcc06d4015801e4fd400f83ed1c3a28141b88de700610006000838700da0da400f80cb01be36641488283001e1d940438697000a022c062800da0860dc4042400180020bf414482ba8003003c00f80010eca04dc00697e5002a01740104015801e000418a8015026e1d9400680a1003e5f940118ff50ec21d9c06c801705820aec052836301c62cbc03c4023800a1d843b3801f209e040c07386e900421d943b086bb0a023c8a010c08b0e46009200bc08b2ace2a543618052802b00043b28015209e5d8400b4015804600043b3800f0142015409b802101c602bc02b80150571008642b801f2eba00143b287610ece003cbf2808b00520ae407e83b106be023c0108485152a188458f80ef00e900a63b3801f05060d8c0478021090a4df49a6801b06e2240401e803f00520b6202ac07b058239b4057835d243d005e011801f0002003c18a80a12fca04dc002831d0ec21d9c827805700aa00b473680e705061ba400b4055811605a4c7480e100a70174012c09f211d00561b1808e8003007c00780e7001e014c00a8005004a3b2404583710dd20104000915d2086238c141816d27ea1dfc0054031802202dc0534025800a1ba414e80750cda1dec01880250116624439a850505da0aec14195f706e223dc49c96190f7a024401f402580ea19b43bd80310dd205b447188e902e6479ca3598910e6a404c76c8067058e601407c84df10be0204420837b1d49005600f8297052227fc15d98a906ee0bb418183a30172009403d88d100ea3a847ac80151741014e050800e806f0a441b2831b063a5e644a084fd06d2025c01b805300da0154055833880ab02bc0118f8480a70a441b2831d2f32250427e8369004a416c8c08077283d00de1488365063a0da44a080cb014a416c0348ff480632424483824722d602d2014c00707c600fa00dc0550bb600a400d854d044e00c420998f4806300a400d8055044e5174a3380e5003e077c00185db0116085c0a191690422083c106912717be01641e8805b000a1b7c1ba809c8053519c01b94670052000c029803100aa02dc073405ba9620dc44718ff50016007401e877f02d900a6a3380550062014c02d80b70051016e1b780b7186500c698b803080a7519c06840318062519c02a852f00be01ba018c03128ce00de0ef806e8063519c00d808b211201cc01b800080370154a33805b128a006c29780650bb6624cc7a802d081a0fe401893670d2e001404d8599229642ac24380528063028c02d98f507f21034c49802d0bb6519c02a894500360194297821700620a740ef823b00c2057c0ad905b01d6405c81d91530be2452a030c199203602fc85a80611d4249fc0cb40619f56030c030905e818754241d483a51e92439c8908f89109d00c602d98f5081a624c0168031047d028e02d946700aa251400d80650a5e3fc201bc3710005006e02d98f50bb61034ba4809500b6251402a93ad005a03a434984bf00361e54ba7803701460784b85403780aa016cba493ad005a03a42a680cf128a16e42da80c3018e4984b7b401b80b64eb402a89452e92103401680e90d2612fc5f9801b032e066c2de8c3f07521d1200dc05500b65d2420693ad005a2514074869302b6057c076801b254600da00dc09500360334c70872d0e7d03b6016905b2e9210348d6919881d7041c8cc80a281d30254764869717e619ec2cc93d52b1646640af80a280b7016c05c40e786e200f202dc57900b61a6426a87650cf65cac150405b81ce046c2bc805b0d2a1d94b9590aa81cf15d42bc805527aa1a52018c031063646b41068ce720b50396a33806e80ab519c02a806e81c3038406c8a4e81bb02b4b4c4037806e0a6421086e309fa3e1206dc52f00ca4552064c0c9220d0356bf280d3870e079c1e58ecf06d1020e041804081a3007c03740c9a21a17c481740c5811608bc0018072814f029c66840c188a6045a05bc519022d02b62118116814f172408b40a38bda192a04dc5ed094d00863088020811f185401040798c2e008203bc497004101b60d5802080d3127c010405789320082028c4930041011e3028020808b180c01040438c7e008201ac1ad004100be2ad8020805b186401040278aaa0082012d2f707dd006e04a8c44802b1bbc476400f801e01a4010801503be000a00ac015005a011c39089870035005698b800f8006003c03a878f26c2000c00780750f1e011401380951866014428a80fb07124dacbba94fd04661884181904f029a35040a088cb00f1003e02280150006003c01980951866009c00286e70cda00944028034804b1a7404a8108801f000c04a8c33004e0014373866d03be011c00780768007026c001802101520092001c00300d20112001c4ab0086009403a802f01160114001806d0a2a29da001c045004a1cbc017808b004e0014001866700ae045c02a80470efa35240108043011e241c0514043808a02dc017808b0e5e010c02b811700aa011c01280a707a24f5c2e080ac814f0094017808b0e5e010c02b811700aa011c3be8027014e001205bc025005e022c022802d004e001428a85b0815b145466840438dca0814001402f804a014405b8045003e30cc0568675004e0014001802f006a319c08f8153005a010c010854702ad010e028848710d2011c060811729023f4c021402f804e001433a8c33008a) (q (ReplayFast.packedGroup 6 0x2caa9400f8002001c00695c30b82002c45f88e127d61964330862b03e20cbc007909e801300040028019002e049400388d100360004b2c91d5000e003400195c30b824fac29e88b7118200746898d09001218ac012401d86e2007200cc0010056006200ed48f16cd006e003800b1b0e087467740198006001400c813506de001c0058c1f043a300a00cc001002e59648ea800d0006570c2e0801900360dbc566801115b5006e000812518d500660038eb50005005e0008003002e00ac86c4017800608bc000802b02e1005605b8ba0802746c4a5c8039156d003e111826e801b54a400040098ef61df4058400586ae0002001c0012cb200041ad8005000604941958008800b00140058003081e00041ad90fa800b000c00581a70685000e00096590006546400040038002003cae185c1001a005400d801300064b5c03d8017194a00140584017800202dcae185c1002e330c3a185a519a1000e00080130036000c00795c30b82326c65980111975004e00d800d0006003c0098c9b196e32ec000835b0031004e000801b002a003cae185c1024a32845778cbf199a4b5c3c0862b00f6004c46188c51172232c46e862727d5006eb2d8000802f02dc3118781015a53bc3e440158002000c00795c30b82002c6448c8d191e0494649801106b6043c64b400d8002002c006835b021d00360008003001a04945fb4011816e287a006c00f0aa654b42fa80012b861704315800d18d5000e05c800106b6005400d803900220254007807b12b2005c00190f8802f000400d95c30b82005401c807b24d222dc46488bd11d6004404a800f12b20d6ca3f8689001621b426484c3099e5b44b888af50c4649ac0d0801720f604cc392401b802200040058095192e003c644835b26a2006600095c30b825474c4a81f106ee4f9200ad6590001004600096590002003cae185c100160d6c00880b7002a3224a94947f192e287c6474015800202dcae185c100724f1446d8928802300041ad800b192600e4000800b1926003c65095c30b8254a4a3f87ab199a32fc3b8862b01b9003e8ea8000801b02dc50e400ba7de0002003d47f0001001605b8a268007188c3128ca4800300040078001262e01bc00180010036001c03f80d1000a002c10286e5004e0dc4008801d007e145431591b8801700540374007800a1e5c006812a800b01bc00f800b000200140038401260e005600f8003004e0dc400a400780ea000400d892b000e14bc032913f00e202b402486ef01b606cc3914013815a60d2007d31700450016002800b8046001e98b8000800b01bc00180a100ea01bc0018029001a023404580c500c61fba000c06f001e01bc0148371000a0054000801300f90006000806f00520dc40028015003a0a4401d800d00161dfc016804b000e020c04c867d3116121400c8dc700ed0006037802906e2001400a801d052200ec025872f0002215cc54862505da00dc1bb87c2800b00b4190806f004600cc100934f0712077c09b936b000a1b9401081e72ed241e407a80d305065f94059402d80de00341b8800b061e001c0168023006608041c481df026e4dac02081e30042219cbb4907901aa022a016c06f001a0dc4005804b00521cbc00a801d052200ec0168303008202641029067070e00dc1b482bf034201b410f8f7510c64e72016c06f0052005400e829100760034005877f0e5e0af442b8037043e0ddca46402981a2009e0738c32804b02b42c9402380de0804002800f06e200340ef804f05fa0c0c1c495e9012a00f401f800b00220104044936b269e08cc31086e501c6079c021836905062762010c2570466256200bc0c918120304881902d0be243f2006d30106ae0a5c00b8021223e0032010c0170f2e0d5c9808cf900020e0cab8831506aa55a41a6815920b5005e1ab829727ea0a2414683832ae2007c9808ab106aa513400b838d290a0d240ac905b000200b476782a701764e2cb9789e8802f0d541ab801f07064fd41448297156201743919571260251341c68349213e056482d80011d9e3b6c1d58fdb02ea0594041400d8f2e4fd4767821f001e0a3414183832ae20c54002801f148e0d541a6815920b6005c11e800d0115005e4f4802f02190056002801f009600740428015002e085c0084017a7ea0a0c8948017126a255c0454015803e021400e8005001600540188011225224d447382470042022cafd80232b8a00a401f9317000d008e0258001043e51aa010d129126e23a4020968f00ea5e34a508113000d005600e800b0efe007c042804b000a006c0038021050600940148001004e08f401187bd0f7e18841bb836906ca415400a806d0ec205a402b83c500a2413c2df85b515ae05fc1d54023926e23a40114029a48a189429f86c900510096002801b000e002c00e808b0cce0094312853f0053591403580a8804b022c002801f010a002c00e804d00960a74000821f004a01d43f782550861009610f80270116199c005877f0d1a2a3447280b722d61ef4310978480430074005877f0096008447e88f711d224e43de86250002087c059802380960104c3580bc804357ecafb80bd0115005e9fa82832ae2068418a88a32252000401a893503ba091c01780d72bee01d200ac07b003e024c01a8045008e00040ee8679001e028400a8017077a1a5200bc679079e) (ReplayFast.packedGroup 3 0x20d6c000800323aa002453380090016000cbc8800100125964003800d0006570c2e08005002252e4092801515822ae450f8ba0800b0004002878500125964003800d0006570c2e088b711820dc45608ab90c5602b43e440058002003c0049659000e003400195c30b82002c0028ba717622eb4555874d0c5602b48e494b88023000400195c30b82004a007c001001247541ab8ba8801300048ea8007001202c4002821d0002000c8ea89f08013000400280192cb2570c2e08009016e003c488801127d622e446d8920802300040059659000e570c2e0801700221b5200bc00d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40562 : (runProg 6 (evenMask 217) (s40562,get4 s40562 0) p40562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h76 h78 h84 h90 h93 h96 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z7224,(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R Z4297 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R Z5207 u90 90),Z1752,Z1752⟩,⟨Z2326,Z6006,Z2326,Z2326⟩⟩,⟨⟨(R u76 Z178 76),Z3620,Z7547,(R u76 Z178 76)⟩,⟨(R (R Z996 u28 28) u52 52),Z4644,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1869 u116 116),(R Z5369 u90 90),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2548 121),(R (R Z6594 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3808,(R Z7750 u28 28),(R u71 Z364 71)⟩,⟨(R u96 Z1217 96),(R Z4961 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u71 Z2022 71),Z5482,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2850,Z6818,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z583 76),(R Z4098 u78 78),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1578 u32 32),(R Z5064 u84 84),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2187,Z5777,Z2187,Z2187⟩,⟨(R u57 Z3032 57),(R (R Z6969 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3427,(R (R Z7290 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z866,Z4335,Z866,Z866⟩,⟨Z1770,Z5273,Z1770,Z1770⟩,⟨Z2401,Z6090,Z2401,Z2401⟩⟩,⟨⟨Z270,Z3665,(R (R Z7603 u52 52) u116 116),Z270⟩,⟨Z1079,Z4730,Z1079,Z1079⟩,⟨Z1919,(R Z5387 u90 90),Z1919,Z1919⟩,⟨Z2629,Z6716,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z422 65),Z3860,(R (R Z7789 u52 52) u116 116),(R u65 Z422 65)⟩,⟨(R u30 Z1305 30),(R Z5003 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2057,Z5666,Z2057,Z2057⟩,⟨Z2869,(R Z6847 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z599,(R Z4119 u78 78),Z599,Z599⟩,⟨Z1598,(R (R Z5085 u84 84) u90 90),Z1598,Z1598⟩,⟨Z2223,Z5802,Z2223,Z2223⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7019,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,Z7400,(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4490,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,Z5306,Z1814,Z1814⟩,⟨Z2444,Z6238,Z2444,Z2444⟩⟩,⟨⟨(R u7 Z314 7),Z3716,(R (R Z7632 u52 52) u116 116),(R u7 Z314 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4920 u78 78) u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1954,(R Z5410 u90 90),Z1954,Z1954⟩,⟨(R Z2664 u116 116),Z6764,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u76 Z470 76),(R Z3911 u90 90),Z7826,(R u76 Z470 76)⟩,⟨Z1378,(R Z5021 u78 78),Z1378,Z1378⟩,⟨(R u57 Z2091 57),Z5696,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6868,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4184 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1694 65),(R Z5147 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2242,Z5828,Z2242,Z2242⟩,⟨(R (R Z3234 u61 61) u64 64),Z7079,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3550,(R (R Z7484 u52 52) u116 116),Z88⟩,⟨Z941,Z4582,Z941,Z941⟩,⟨(R Z1843 u52 52),(R Z5326 u90 90),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6402,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3762,(R (R Z7716 u52 52) u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z4941 u78 78) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z5459,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6793,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4062 u78 78),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1487 93),(R Z5045 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2136,Z5738,Z2136,Z2136⟩,⟨(R u121 Z2957 121),(R Z6922 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4269 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1727,(R Z5187 u84 84),Z1727,Z1727⟩,⟨(R u76 Z2278 76),Z5867,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3324,Z7149,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R Z7254 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z828 1),(R Z4301 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1756,Z5220,Z1756,Z1756⟩,⟨Z2334,Z6030,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3639,(R (R Z7559 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1051 93),Z4689,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1893,(R Z5373 u90 90),Z1893,Z1893⟩,⟨Z2560,(R (R Z6622 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z368 71),Z3827,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u71 Z368 71)⟩,⟨(R u96 Z1228 96),(R Z4965 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u48 Z2035 48),Z5500,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2855,Z6830,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z587 76),(R Z4103 u78 78),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5070 u84 84),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2196,Z5781,Z2196,Z2196⟩,⟨(R u121 Z3046 121),Z6987,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3443,Z7300,(R u65 Z27 65)⟩,⟨Z875,Z4352,Z875,Z875⟩,⟨Z1788,Z5277,Z1788,Z1788⟩,⟨(R u48 Z2406 48),Z6126,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z289,Z3674,Z7614,Z289⟩,⟨(R u30 Z1087 30),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1923,(R Z5392 u90 90),Z1923,Z1923⟩,⟨(R Z2637 u52 52),Z6724,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u65 Z430 65),Z3864,Z7799,(R u65 Z430 65)⟩,⟨Z1355,(R Z5008 u78 78),Z1355,Z1355⟩,⟨Z2069,Z5671,Z2069,Z2069⟩,⟨Z2875,Z6853,Z2875,Z2875⟩⟩,⟨⟨Z638,(R (R Z4127 u84 84) u90 90),Z638,Z638⟩,⟨(R u96 Z1649 96),(R Z5093 u84 84),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2228,Z5807,Z2228,Z2228⟩,⟨(R (R Z3118 u116 116) u128 128),Z7027,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z7420,(R u1 Z44 1)⟩,⟨Z917,Z4539,Z917,Z917⟩,⟨Z1818,Z5311,Z1818,Z1818⟩,⟨(R Z2450 u112 112),Z6330,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u71 Z319 71),Z3733,(R (R Z7671 u52 52) u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z4926 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1961,(R Z5414 u90 90),Z1961,Z1961⟩,⟨Z2738,(R (R Z6777 u52 52) u116 116),Z2738,Z2738⟩⟩,⟨⟨Z505,Z3967,(R (R Z7832 u52 52) u116 116),Z505⟩,⟨Z1388,(R Z5026 u78 78),Z1388,Z1388⟩,⟨(R u57 Z2099 57),Z5702,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2940 57),(R (R Z6876 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4190 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5155 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 Z2247 48),Z5834,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3256,(R (R Z7105 u52 52) u116 116),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,Z7495,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),Z4591,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,(R Z5355 u90 90),Z1848,Z1848⟩,⟨(R u57 Z2515 57),Z6434,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3778,(R (R Z7728 u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z4946 u78 78) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z5467,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2827,Z6802,Z2827,Z2827⟩⟩,⟨⟨Z538,(R Z4078 u78 78),Z538,Z538⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5049 u78 78),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5750,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6927,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4274 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,(R Z5192 u84 84),Z1734,Z1734⟩,⟨(R u76 Z2288 76),Z5871,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3335,Z7155,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3390,(R (R Z7270 u52 52) u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z4307 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z5256,Z1760,Z1760⟩,⟨(R Z2344 u125 125),Z6046,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3645,(R Z7578 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1058 93),Z4706,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1900,(R Z5378 u90 90),Z1900,Z1900⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6666 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z3831,(R Z7763 u28 28),(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),(R Z4994 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2042,Z5506,Z2042,Z2042⟩,⟨Z2859,(R (R Z6837 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z591 76),(R Z4111 u78 78),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u96 Z1588 96),(R (R Z5076 u84 84) u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2207,Z5785,Z2207,Z2207⟩,⟨(R u121 Z3056 121),(R Z6996 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3470,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z882,Z4364,Z882,Z882⟩,⟨Z1793,Z5284,Z1793,Z1793⟩,⟨(R u48 Z2411 48),Z6142,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z296,Z3690,Z7623,Z296⟩,⟨Z1103,(R (R Z4911 u78 78) u84 84),Z1103,Z1103⟩,⟨Z1931,(R Z5396 u90 90),Z1931,Z1931⟩,⟨Z2656,(R Z6738 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z447,Z3880,Z7809,Z447⟩,⟨(R Z1364 u28 28),(R Z5012 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2078 u112 112),Z5679,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2888,Z6858,Z2888,Z2888⟩⟩,⟨⟨Z653,(R Z4149 u84 84),Z653,Z653⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5101 u84 84),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2234,Z5813,Z2234,Z2234⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7051 u52 52) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R Z7446 u28 28),(R u65 Z64 65)⟩,⟨Z922,Z4555,Z922,Z922⟩,⟨Z1823,(R Z5317 u90 90),Z1823,Z1823⟩,⟨(R u48 Z2459 48),(R Z6362 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u71 Z324 71),Z3739,(R Z7692 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z4931 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1971 u118 118),Z5443,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6782,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4053 u78 78),(R (R Z7844 u52 52) u116 116),(R Z515 u12 12)⟩,⟨Z1392,(R Z5031 u78 78),Z1392,Z1392⟩,⟨(R u121 Z2117 121),Z5706,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),(R (R Z6883 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4236,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5167 u84 84),Z1712,Z1712⟩,⟨(R u48 Z2254 48),Z5856,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7126 u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3579,(R Z7512 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,Z4607,Z969,Z969⟩,⟨Z1855,(R Z5360 u90 90),Z1855,Z1855⟩,⟨(R u57 Z2522 57),Z6502,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3784,(R Z7741 u28 28),(R u7 Z340 7)⟩,⟨Z1195,(R (R Z4950 u78 78) u90 90),Z1195,Z1195⟩,⟨(R u71 Z2007 71),Z5471,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2831,Z6809,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z575 76),(R Z4083 u78 78),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5053 u78 78),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2167,Z5759,Z2167,Z2167⟩,⟨Z3018,Z6931,Z3018,Z3018⟩⟩,⟨⟨Z758,(R Z4280 u90 90),Z758,Z758⟩,⟨Z1740,(R Z5198 u90 90),Z1740,Z1740⟩,⟨Z2310,Z5962,Z2310,Z2310⟩,⟨Z3351,(R (R Z7165 u52 52) u116 116),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R (R Z7281 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4311 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,Z5268,Z1764,Z1764⟩,⟨(R u126 Z2380 126),Z6070,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z247,Z3656,(R Z7590 u28 28),Z247⟩,⟨(R u93 Z1067 93),Z4719,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1908,(R Z5382 u90 90),Z1908,Z1908⟩,⟨(R Z2611 u118 118),(R (R Z6694 u52 52) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z410,Z3840,Z7772,Z410⟩,⟨(R u121 Z1277 121),(R Z4999 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2047 48),Z5654,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2864,(R Z6843 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z595 76),(R Z4115 u78 78),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1592 93),(R (R Z5080 u84 84) u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2217,Z5790,Z2217,Z2217⟩,⟨(R u121 Z3060 121),Z7012,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R (R Z7381 u52 52) u116 116),Z35⟩,⟨Z889,Z4474,Z889,Z889⟩,⟨Z1799,Z5290,Z1799,Z1799⟩,⟨Z2439,Z6202,Z2439,Z2439⟩⟩,⟨⟨(R u7 Z304 7),Z3708,(R (R Z7628 u52 52) u116 116),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),(R (R Z4916 u78 78) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5406 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2660 u116 116),(R (R Z6746 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z461 u12 12),Z3884,(R (R Z7817 u52 52) u116 116),(R Z461 u12 12)⟩,⟨Z1372,(R Z5017 u78 78),Z1372,Z1372⟩,⟨(R Z2082 u112 112),Z5686,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6864,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4170 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1672 1),(R Z5138 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2238,Z5824,Z2238,Z2238⟩,⟨Z3228,(R Z7058 u28 28),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,Z7469,(R u65 Z68 65)⟩,⟨Z932,Z4570,Z932,Z932⟩,⟨Z1831,(R Z5322 u90 90),Z1831,Z1831⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6382,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3758,Z7698,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z4935 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1976 u118 118),Z5453,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2761,Z6786,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4057 u78 78) u90 90),Z7850,(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),(R Z5035 u78 78),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2125 121),Z5716,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2952 121),Z6901,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4254 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1720,(R Z5181 u84 84),Z1720,Z1720⟩,⟨Z2271,Z5861,Z2271,Z2271⟩,⟨Z3318,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3609,(R (R Z7520 u52 52) u116 116),(R Z163 u12 12)⟩,⟨Z982,Z4630,Z982,Z982⟩,⟨(R Z1865 u116 116),(R Z5364 u90 90),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2541 121),(R (R Z6526 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3801,(R Z7745 u28 28),(R u7 Z344 7)⟩,⟨(R Z1206 u32 32),(R Z4956 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u71 Z2016 71),Z5476,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,Z6814,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z579 76),(R Z4089 u78 78),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1571,(R (R Z5057 u84 84) u90 90),Z1571,Z1571⟩,⟨Z2180,Z5766,Z2180,Z2180⟩,⟨(R u57 Z3022 57),(R Z6949 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z4291 u90 90),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1746,(R Z5203 u90 90),Z1746,Z1746⟩,⟨(R (R Z2320 u46 46) u61 61),Z5986,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R (R Z7200 u52 52) u116 116),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R (R Z7225 u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4298 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,Z5212,Z1753,Z1753⟩,⟨Z2328,Z6014,Z2328,Z2328⟩⟩,⟨⟨(R u76 Z185 76),Z3632,(R (R Z7550 u52 52) u116 116),(R u76 Z185 76)⟩,⟨Z1023,Z4647,Z1023,Z1023⟩,⟨(R Z1870 u116 116),(R Z5370 u90 90),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2550 121),Z6602,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3823,(R Z7751 u28 28),(R u71 Z365 71)⟩,⟨(R u96 Z1222 96),(R Z4962 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2023 71),Z5486,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2852,Z6822,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z584 76),(R Z4099 u78 78),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5067 u84 84),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2188,Z5778,Z2188,Z2188⟩,⟨(R u57 Z3033 57),Z6970,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3428,(R (R Z7292 u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z868,Z4338,Z868,Z868⟩,⟨Z1773,Z5274,Z1773,Z1773⟩,⟨(R u48 Z2402 48),(R (R Z6094 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z271,Z3670,Z7608,Z271⟩,⟨(R u30 Z1081 30),Z4731,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1920,(R Z5388 u90 90),Z1920,Z1920⟩,⟨Z2632,Z6718,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z424 65),Z3861,Z7791,(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5004 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2059,Z5667,Z2059,Z2059⟩,⟨Z2872,Z6848,Z2872,Z2872⟩⟩,⟨⟨(R Z620 u29 29),(R Z4120 u78 78),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u96 Z1637 96),(R (R Z5086 u84 84) u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2224,Z5803,Z2224,Z2224⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7020 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,(R (R Z7409 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4494,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1815,Z5307,Z1815,Z1815⟩,⟨Z2446,Z6266,Z2446,Z2446⟩⟩,⟨⟨(R u7 Z316 7),Z3718,Z7636,(R u7 Z316 7)⟩,⟨Z1129,(R (R Z4921 u78 78) u90 90),Z1129,Z1129⟩,⟨Z1955,(R Z5411 u90 90),Z1955,Z1955⟩,⟨Z2665,(R Z6769 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z481 76),Z3939,Z7827,(R u76 Z481 76)⟩,⟨Z1381,(R Z5023 u78 78),Z1381,Z1381⟩,⟨(R u57 Z2093 57),Z5698,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z6872 u52 52) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4186 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1695 65),(R Z5148 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u48 Z2243 48),Z5830,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7093 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3563,(R (R Z7486 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z4586,Z943,Z943⟩,⟨(R Z1844 u52 52),(R Z5352 u90 90),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2507,Z6418,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z333 71),Z3763,(R (R Z7721 u52 52) u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z4942 u78 78) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z5463,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6795,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z531,(R Z4074 u78 78),Z531,Z531⟩,⟨(R u93 Z1490 93),(R Z5046 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2145,Z5741,Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z6924,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4270 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z5188 u84 84),Z1729,Z1729⟩,⟨Z2282,Z5868,Z2282,Z2282⟩,⟨Z3326,(R (R Z7150 u52 52) u116 116),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3385,(R (R (R Z7255 u28 28) u52 52) u116 116),(R u1 Z10 1)⟩,⟨(R u65 Z840 65),(R Z4303 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z5221,Z1757,Z1757⟩,⟨Z2336,Z6034,Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3641,(R (R Z7562 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z4691,Z1053,Z1053⟩,⟨Z1894,(R Z5374 u90 90),Z1894,Z1894⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6634,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z3828,(R Z7759 u28 28),(R u71 Z369 71)⟩,⟨(R Z1231 u84 84),(R Z4991 u78 78),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2036,Z5502,Z2036,Z2036⟩,⟨Z2856,Z6831,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z588 76),(R Z4105 u78 78),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u96 Z1584 96),(R Z5071 u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2198,Z5782,Z2198,Z2198⟩,⟨(R u121 Z3047 121),(R (R Z6990 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3445,(R (R Z7341 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z877,Z4353,Z877,Z877⟩,⟨Z1789,Z5280,Z1789,Z1789⟩,⟨(R u48 Z2407 48),(R Z6130 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z292,Z3675,Z7615,Z292⟩,⟨Z1088,(R (R Z4906 u78 78) u84 84),Z1088,Z1088⟩,⟨Z1924,(R Z5393 u90 90),Z1924,Z1924⟩,⟨(R Z2638 u52 52),Z6726,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u65 Z431 65),Z3866,Z7800,(R u65 Z431 65)⟩,⟨Z1358,(R Z5009 u78 78),Z1358,Z1358⟩,⟨Z2072,Z5672,Z2072,Z2072⟩,⟨Z2876,(R (R Z6854 u52 52) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4128 u84 84) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5096 u84 84),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2230,Z5810,Z2230,Z2230⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7029 u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,(R (R Z7421 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z918,Z4546,Z918,Z918⟩,⟨Z1819,Z5312,Z1819,Z1819⟩,⟨(R Z2451 u112 112),Z6334,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u71 Z320 71),Z3735,(R (R Z7676 u52 52) u116 116),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z4927 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,(R Z5415 u90 90),Z1963,Z1963⟩,⟨(R (R Z2740 u54 54) u61 61),Z6779,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z509,(R (R Z4049 u78 78) u84 84),(R (R Z7835 u52 52) u116 116),Z509⟩,⟨Z1389,(R Z5027 u78 78),Z1389,Z1389⟩,⟨(R u57 Z2102 57),Z5703,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2941 57),(R (R Z6879 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4191 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5156 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2248 48),Z5835,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3257,Z7106,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3572,Z7496,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),Z4598,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1849,(R Z5357 u90 90),Z1849,Z1849⟩,⟨(R u57 Z2516 57),(R (R Z6442 u52 52) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3780,(R (R Z7732 u52 52) u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z4947 u78 78) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z5468,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2828,(R (R Z6804 u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨Z545,(R Z4079 u78 78),Z545,Z545⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5050 u78 78),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5752,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6928,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4275 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R Z5193 u90 90),Z1735,Z1735⟩,⟨(R Z2289 u112 112),Z5872,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3337,(R (R Z7156 u52 52) u116 116),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3403,Z7273,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4308 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z5257,Z1761,Z1761⟩,⟨(R Z2345 u125 125),Z6050,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3647,Z7582,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1060 93),Z4708,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1902,(R Z5379 u90 90),Z1902,Z1902⟩,⟨Z2596,Z6678,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z392 1),Z3833,(R (R (R Z7764 u28 28) u52 52) u116 116),(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R Z4996 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2043,Z5507,Z2043,Z2043⟩,⟨Z2860,(R Z6840 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z592 76),(R Z4112 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 Z1589 96),(R (R Z5077 u84 84) u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2210,Z5786,Z2210,Z2210⟩,⟨(R u121 Z3057 121),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,Z7370,(R u65 Z32 65)⟩,⟨Z884,Z4365,Z884,Z884⟩,⟨Z1794,Z5286,Z1794,Z1794⟩,⟨Z2413,Z6154,Z2413,Z2413⟩⟩,⟨⟨(R Z297 u78 78),Z3691,Z7624,(R Z297 u78 78)⟩,⟨Z1105,(R (R Z4912 u78 78) u84 84),Z1105,Z1105⟩,⟨Z1937,(R Z5403 u90 90),Z1937,Z1937⟩,⟨Z2657,Z6741,Z2657,Z2657⟩⟩,⟨⟨Z450,Z3881,(R (R Z7810 u52 52) u116 116),Z450⟩,⟨(R Z1365 u28 28),(R Z5013 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2079,Z5681,Z2079,Z2079⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6859,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z654,(R Z4150 u84 84),Z654,Z654⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5127 u84 84),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2235,Z5814,Z2235,Z2235⟩,⟨(R u126 Z3205 126),Z7054,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z924,Z4556,Z924,Z924⟩,⟨Z1825,(R Z5318 u90 90),Z1825,Z1825⟩,⟨(R u48 Z2461 48),Z6366,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u71 Z325 71),Z3754,(R Z7693 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z4932 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1973 u118 118),Z5444,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2745 u61 61),(R Z6783 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4054 u78 78),(R (R Z7846 u52 52) u116 116),(R Z517 u12 12)⟩,⟨Z1393,(R Z5032 u78 78),Z1393,Z1393⟩,⟨(R u121 Z2119 121),Z5707,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6888,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z720 7),Z4240,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1714,(R Z5168 u84 84),Z1714,Z1714⟩,⟨Z2256,Z5857,Z2256,Z2256⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7130 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3598,Z7514,Z141⟩,⟨Z971,Z4610,Z971,Z971⟩,⟨Z1857,(R Z5361 u90 90),Z1857,Z1857⟩,⟨(R u57 Z2525 57),Z6506,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3786,(R Z7742 u28 28),(R u7 Z341 7)⟩,⟨Z1201,(R (R Z4951 u78 78) u90 90),Z1201,Z1201⟩,⟨(R u71 Z2010 71),Z5472,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2832,Z6810,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z576 76),(R Z4086 u78 78),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5054 u78 78),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2173,Z5760,Z2173,Z2173⟩,⟨(R u57 Z3019 57),Z6933,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u48 Z762 48),(R Z4283 u90 90),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1741,(R Z5199 u90 90),Z1741,Z1741⟩,⟨(R (R Z2316 u46 46) u61 61),Z5970,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,(R (R Z7168 u52 52) u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3422,(R (R Z7285 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4312 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5269,Z1765,Z1765⟩,⟨(R u126 Z2382 126),Z6074,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z267,Z3658,(R Z7593 u28 28),Z267⟩,⟨Z1072,Z4722,Z1072,Z1072⟩,⟨Z1909,(R Z5384 u90 90),Z1909,Z1909⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6702 u52 52) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z415 65),Z3854,Z7777,(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5000 u78 78),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u48 Z2048 48),Z5657,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2865,(R Z6844 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u76 Z596 76),(R Z4116 u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1594 93),(R (R Z5082 u84 84) u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2219,Z5791,Z2219,Z2219⟩,⟨Z3069,(R (R Z7014 u52 52) u116 116),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R (R Z7390 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z897,Z4478,Z897,Z897⟩,⟨Z1805,Z5291,Z1805,Z1805⟩,⟨Z2440,Z6206,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z305 7),Z3710,Z7629,(R u7 Z305 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z4917 u78 78) u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5407 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2661 u116 116),Z6757,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z462 u12 12),Z3885,(R (R Z7821 u52 52) u116 116),(R Z462 u12 12)⟩,⟨Z1375,(R Z5018 u78 78),Z1375,Z1375⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨Z2914,Z6865,Z2914,Z2914⟩⟩,⟨⟨(R u30 Z660 30),(R Z4173 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u1 Z1675 1),(R Z5142 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2239,Z5825,Z2239,Z2239⟩,⟨Z3231,(R (R Z7066 u52 52) u116 116),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,Z7471,(R u65 Z69 65)⟩,⟨Z935,Z4575,Z935,Z935⟩,⟨Z1833,(R Z5323 u90 90),Z1833,Z1833⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6386,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3759,(R (R Z7703 u52 52) u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z4936 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z5454,Z1977,Z1977⟩,⟨Z2764,Z6787,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4058 u78 78) u90 90),(R (R Z7851 u52 52) u116 116),(R u76 Z523 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5042 u78 78),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u121 Z2126 121),Z5719,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),(R (R Z6915 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4266 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,(R Z5182 u84 84),Z1723,Z1723⟩,⟨(R u76 Z2272 76),Z5862,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3319,(R Z7136 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,Z3610,(R Z7528 u28 28),Z164⟩,⟨(R (R Z992 u28 28) u52 52),Z4635,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1866,(R Z5365 u90 90),Z1866,Z1866⟩,⟨(R u121 Z2542 121),(R Z6542 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3803,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 Z361 71)⟩,⟨(R Z1207 u32 32),(R Z4957 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u71 Z2018 71),Z5477,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2840,Z6815,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z580 76),(R Z4091 u78 78),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1572,(R Z5058 u84 84),Z1572,Z1572⟩,⟨Z2183,Z5774,Z2183,Z2183⟩,⟨(R u57 Z3029 57),Z6956,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z4292 u90 90),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1749,(R Z5204 u90 90),Z1749,Z1749⟩,⟨(R Z2321 u61 61),Z5994,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,(R (R Z7213 u52 52) u116 116),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R (R Z7236 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R Z4299 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,Z5213,Z1754,Z1754⟩,⟨Z2330,Z6018,Z2330,Z2330⟩⟩,⟨⟨(R Z190 u84 84),Z3633,(R (R Z7555 u52 52) u116 116),(R Z190 u84 84)⟩,⟨(R Z1044 u29 29),Z4679,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1871,(R Z5371 u90 90),Z1871,Z1871⟩,⟨(R u121 Z2551 121),Z6610,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3825,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u71 Z366 71)⟩,⟨(R u96 Z1223 96),(R Z4963 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2030,Z5496,Z2030,Z2030⟩,⟨Z2853,Z6823,Z2853,Z2853⟩⟩,⟨⟨(R u76 Z585 76),(R Z4100 u78 78),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5068 u84 84),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2189,Z5779,Z2189,Z2189⟩,⟨(R u57 Z3034 57),(R Z6982 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3430,Z7294,(R u65 Z25 65)⟩,⟨Z871,Z4339,Z871,Z871⟩,⟨Z1779,Z5275,Z1779,Z1779⟩,⟨(R u48 Z2404 48),Z6114,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z285,Z3671,(R (R Z7610 u52 52) u116 116),Z285⟩,⟨Z1082,Z4732,Z1082,Z1082⟩,⟨Z1921,(R Z5389 u90 90),Z1921,Z1921⟩,⟨(R Z2634 u52 52),Z6720,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z427 65),Z3862,(R (R Z7792 u52 52) u116 116),(R u65 Z427 65)⟩,⟨Z1341,(R Z5006 u78 78),Z1341,Z1341⟩,⟨Z2062,Z5668,Z2062,Z2062⟩,⟨Z2873,Z6849,Z2873,Z2873⟩⟩,⟨⟨Z621,(R (R Z4125 u84 84) u90 90),Z621,Z621⟩,⟨(R u96 Z1638 96),(R (R Z5087 u84 84) u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2225,Z5805,Z2225,Z2225⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7024,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,Z7412,(R u1 Z41 1)⟩,⟨(R Z915 u90 90),Z4506,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1816,Z5308,Z1816,Z1816⟩,⟨(R Z2448 u112 112),(R (R Z6286 u52 52) u116 116),(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u7 Z317 7),Z3719,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z4922 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,(R Z5412 u90 90),Z1957,Z1957⟩,⟨Z2719,Z6772,Z2719,Z2719⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z3955,(R (R Z7828 u52 52) u116 116),(R (R Z491 u78 78) u90 90)⟩,⟨Z1384,(R Z5024 u78 78),Z1384,Z1384⟩,⟨(R u57 Z2095 57),Z5699,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6874,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z705,(R Z4187 u84 84),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z5151 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2244,Z5831,Z2244,Z2244⟩,⟨Z3254,Z7100,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3564,(R (R Z7488 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z4587,Z958,Z958⟩,⟨Z1845,(R Z5353 u90 90),Z1845,Z1845⟩,⟨(R u57 Z2509 57),Z6426,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z334,Z3775,Z7723,Z334⟩,⟨(R u71 Z1171 71),(R (R Z4943 u78 78) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z5464,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,(R Z6796 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z532,(R Z4075 u78 78),Z532,Z532⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5047 u78 78),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2151,Z5742,Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z6925,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4271 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1731,(R Z5190 u84 84),Z1731,Z1731⟩,⟨(R u76 Z2283 76),Z5869,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3327,Z7153,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3386,(R (R Z7263 u52 52) u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4304 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z5248,Z1758,Z1758⟩,⟨Z2339,Z6038,Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3642,(R (R Z7564 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1054 93),Z4698,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1897,(R Z5376 u90 90),Z1897,Z1897⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6638,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z3829,(R Z7760 u28 28),(R u71 Z370 71)⟩,⟨Z1235,(R Z4992 u78 78),Z1235,Z1235⟩,⟨(R u48 Z2038 48),Z5504,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2857,Z6833,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z589 76),(R Z4107 u78 78),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u96 Z1585 96),(R Z5072 u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2200,Z5783,Z2200,Z2200⟩,⟨(R u121 Z3048 121),(R Z6993 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3446,(R Z7355 u28 28),(R u65 Z29 65)⟩,⟨Z878,Z4355,Z878,Z878⟩,⟨Z1790,Z5282,Z1790,Z1790⟩,⟨(R u48 Z2408 48),Z6134,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z294 u78 78),Z3677,(R (R Z7616 u52 52) u116 116),(R Z294 u78 78)⟩,⟨(R u30 Z1090 30),(R (R Z4909 u78 78) u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1925,(R Z5394 u90 90),Z1925,Z1925⟩,⟨Z2652,Z6727,Z2652,Z2652⟩⟩,⟨⟨Z436,Z3868,(R (R Z7801 u52 52) u116 116),Z436⟩,⟨(R Z1362 u28 28),(R Z5010 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2075,Z5674,Z2075,Z2075⟩,⟨Z2877,Z6856,Z2877,Z2877⟩⟩,⟨⟨(R u93 Z644 93),(R Z4142 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5097 u84 84),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2232,Z5811,Z2232,Z2232⟩,⟨(R Z3120 u128 128),(R (R Z7032 u52 52) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,Z7422,(R u65 Z62 65)⟩,⟨Z919,Z4548,Z919,Z919⟩,⟨Z1820,(R Z5315 u90 90),Z1820,Z1820⟩,⟨(R Z2452 u112 112),Z6338,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u71 Z321 71),Z3737,(R (R Z7680 u52 52) u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z4928 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1965,(R Z5416 u90 90),Z1965,Z1965⟩,⟨(R (R Z2741 u54 54) u61 61),Z6780,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z512,(R (R Z4050 u78 78) u84 84),(R (R Z7838 u52 52) u116 116),Z512⟩,⟨Z1390,(R Z5028 u78 78),Z1390,Z1390⟩,⟨(R u121 Z2112 121),Z5704,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),(R (R Z6881 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4192 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z5161 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2250,Z5837,Z2250,Z2250⟩,⟨(R (R Z3258 u125 125) u128 128),Z7115,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3574,Z7497,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),Z4599,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1851,(R Z5358 u90 90),Z1851,Z1851⟩,⟨(R u57 Z2518 57),Z6446,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3782,(R Z7738 u28 28),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z4948 u78 78) u90 90),Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z5469,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2829,Z6807,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z573 76),(R Z4080 u78 78),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5051 u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5755,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6929,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4278 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1736,(R Z5196 u90 90),Z1736,Z1736⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨Z3339,Z7163,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,Z7275,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z4309 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,Z5265,Z1762,Z1762⟩,⟨(R Z2346 u125 125),Z6058,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3649,Z7584,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1062,Z4715,Z1062,Z1062⟩,⟨Z1903,(R Z5380 u90 90),Z1903,Z1903⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6682 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z398 1),Z3835,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4997 u78 78),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u48 Z2044 48),Z5508,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2862,(R Z6841 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u76 Z593 76),(R Z4113 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1590 93),(R (R Z5078 u84 84) u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2212,Z5787,Z2212,Z2212⟩,⟨(R u121 Z3058 121),(R (R Z7007 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,Z7378,(R u65 Z33 65)⟩,⟨Z885,Z4366,Z885,Z885⟩,⟨Z1796,Z5287,Z1796,Z1796⟩,⟨Z2427,Z6158,Z2427,Z2427⟩⟩,⟨⟨(R Z298 u78 78),Z3696,(R (R Z7625 u52 52) u116 116),(R Z298 u78 78)⟩,⟨Z1108,(R (R Z4913 u78 78) u84 84),Z1108,Z1108⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5404 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2658,Z6743,Z2658,Z2658⟩⟩,⟨⟨Z459,Z3882,(R (R Z7813 u52 52) u116 116),Z459⟩,⟨(R Z1366 u28 28),(R Z5015 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2080 u112 112),Z5683,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6861 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4154 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1663 1),(R Z5128 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2236,Z5816,Z2236,Z2236⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z7055,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R (R Z7459 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z926,Z4559,Z926,Z926⟩,⟨Z1827,(R Z5319 u90 90),Z1827,Z1827⟩,⟨(R u48 Z2463 48),Z6370,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u71 Z326 71),Z3756,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z4933 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1974 u118 118),Z5446,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2757,Z6784,Z2757,Z2757⟩⟩,⟨⟨(R Z518 u12 12),(R Z4055 u78 78),(R (R Z7848 u52 52) u116 116),(R Z518 u12 12)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5033 u78 78),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u121 Z2121 121),Z5708,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2949 121),(R Z6891 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4248,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1715,(R Z5170 u84 84),Z1715,Z1715⟩,⟨(R u48 Z2259 48),Z5858,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3263 u125 125),(R Z7132 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨Z157,Z3606,Z7516,Z157⟩,⟨Z973,Z4614,Z973,Z973⟩,⟨Z1859,(R Z5362 u90 90),Z1859,Z1859⟩,⟨(R u121 Z2535 121),Z6514,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3787,(R Z7743 u28 28),(R u7 Z342 7)⟩,⟨(R Z1203 u32 32),(R Z4954 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u71 Z2012 71),Z5473,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2833,Z6811,Z2833,Z2833⟩⟩,⟨⟨(R u76 Z577 76),(R Z4087 u78 78),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R u30 (R Z1521 u29 29) 30) u32 32),(R Z5055 u78 78),(R (R u30 (R Z1521 u29 29) 30) u32 32),(R (R u30 (R Z1521 u29 29) 30) u32 32)⟩,⟨Z2175,Z5764,Z2175,Z2175⟩,⟨(R u57 Z3020 57),(R Z6936 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u48 Z773 48),(R Z4284 u90 90),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1743,(R Z5200 u90 90),Z1743,Z1743⟩,⟨(R (R Z2318 u46 46) u61 61),Z5974,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,(R (R Z7186 u52 52) u116 116),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,Z7287,(R u65 Z20 65)⟩,⟨Z859,Z4330,Z859,Z859⟩,⟨Z1767,Z5271,Z1767,Z1767⟩,⟨(R u126 Z2391 126),Z6082,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z268,Z3661,(R Z7594 u28 28),Z268⟩,⟨Z1076,Z4724,Z1076,Z1076⟩,⟨Z1911,(R Z5385 u90 90),Z1911,Z1911⟩,⟨Z2613,(R (R Z6710 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z418 65),Z3858,(R (R Z7780 u52 52) u116 116),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5001 u78 78),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u48 Z2050 48),Z5661,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2866,(R Z6845 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u76 Z597 76),(R Z4117 u78 78),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1595 93),(R (R Z5083 u84 84) u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2220,Z5792,Z2220,Z2220⟩,⟨Z3071,Z7017,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R Z7393 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z909,Z4483,Z909,Z909⟩,⟨Z1808,Z5301,Z1808,Z1808⟩,⟨Z2441,(R (R Z6226 u52 52) u116 116),Z2441,Z2441⟩⟩,⟨⟨(R u7 Z306 7),Z3712,(R (R Z7630 u52 52) u116 116),(R u7 Z306 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z4918 u78 78) u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1951,(R Z5408 u90 90),Z1951,Z1951⟩,⟨(R Z2662 u116 116),Z6761,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z464 u12 12),(R Z3899 u78 78),Z7823,(R Z464 u12 12)⟩,⟨Z1376,(R Z5019 u78 78),Z1376,Z1376⟩,⟨(R u57 Z2086 57),Z5694,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6866,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z663,(R Z4175 u84 84),Z663,Z663⟩,⟨(R u65 Z1689 65),(R Z5144 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2240,Z5826,Z2240,Z2240⟩,⟨(R (R Z3232 u61 61) u64 64),Z7069,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R (R Z7472 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z938,Z4578,Z938,Z938⟩,⟨Z1836,(R Z5324 u90 90),Z1836,Z1836⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6390,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3760,Z7706,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z4937 u78 78) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z5455,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6790,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4059 u78 78) u90 90),(R (R Z7852 u52 52) u116 116),(R u76 Z525 76)⟩,⟨(R u93 Z1484 93),(R Z5043 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2128 121),Z5723,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4267 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1724,(R Z5183 u84 84),Z1724,Z1724⟩,⟨Z2276,Z5864,Z2276,Z2276⟩,⟨Z3321,(R (R Z7143 u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3611,(R (R (R Z7529 u28 28) u52 52) u116 116),(R Z165 u12 12)⟩,⟨(R (R Z994 u28 28) u52 52),Z4638,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1867 u116 116),(R Z5367 u90 90),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2544 121),(R Z6554 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3805,(R Z7748 u28 28),(R u71 Z362 71)⟩,⟨(R u96 Z1210 96),(R Z4958 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u71 Z2019 71),Z5479,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2842,(R (R Z6816 u52 52) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u76 Z581 76),(R Z4092 u78 78),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5062 u84 84),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2185,Z5775,Z2185,Z2185⟩,⟨(R u57 Z3030 57),(R (R Z6957 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z811,(R Z4294 u90 90),Z811,Z811⟩,⟨Z1750,(R Z5205 u90 90),Z1750,Z1750⟩,⟨Z2323,Z5998,Z2323,Z2323⟩,⟨Z3372,Z7220,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,(R (R Z7246 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R Z4300 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1755,Z5216,Z1755,Z1755⟩,⟨Z2332,(R (R Z6022 u52 52) u116 116),Z2332,Z2332⟩⟩,⟨⟨Z194,Z3635,Z7558,Z194⟩,⟨Z1046,Z4688,Z1046,Z1046⟩,⟨Z1879,(R Z5372 u90 90),Z1879,Z1879⟩,⟨Z2556,Z6614,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z367 71),Z3826,(R Z7754 u28 28),(R u71 Z367 71)⟩,⟨Z1224,(R Z4964 u78 78),Z1224,Z1224⟩,⟨Z2033,Z5498,Z2033,Z2033⟩,⟨Z2854,(R Z6829 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z586 76),(R Z4102 u78 78),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5069 u84 84),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2194,Z5780,Z2194,Z2194⟩,⟨(R u121 Z3045 121),Z6984,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3441,(R Z7297 u28 28),(R u65 Z26 65)⟩,⟨Z873,Z4350,Z873,Z873⟩,⟨Z1787,Z5276,Z1787,Z1787⟩,⟨(R u48 Z2405 48),Z6118,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z286,Z3672,Z7613,Z286⟩,⟨(R u30 Z1084 30),(R (R Z4904 u78 78) u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1922,(R Z5391 u90 90),Z1922,Z1922⟩,⟨(R Z2635 u52 52),Z6723,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z428 65),Z3863,Z7798,(R u65 Z428 65)⟩,⟨Z1353,(R Z5007 u78 78),Z1353,Z1353⟩,⟨Z2068,Z5670,Z2068,Z2068⟩,⟨Z2874,Z6852,Z2874,Z2874⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4126 u84 84) u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u96 Z1640 96),(R Z5092 u84 84),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2226,Z5806,Z2226,Z2226⟩,⟨Z3107,(R (R Z7025 u52 52) u116 116),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z7416,(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4510,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1817,Z5310,Z1817,Z1817⟩,⟨(R Z2449 u112 112),Z6294,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 Z318 71),Z3722,Z7668,(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z4925 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1959,(R Z5413 u90 90),Z1959,Z1959⟩,⟨Z2735,Z6773,Z2735,Z2735⟩⟩,⟨⟨Z493,Z3963,(R (R Z7830 u52 52) u116 116),Z493⟩,⟨Z1387,(R Z5025 u78 78),Z1387,Z1387⟩,⟨(R u57 Z2097 57),Z5701,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2939 57),Z6875,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4189 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5153 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2245,Z5832,Z2245,Z2245⟩,⟨Z3255,Z7104,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3568,(R Z7491 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z4590,Z961,Z961⟩,⟨Z1846,(R Z5354 u90 90),Z1846,Z1846⟩,⟨(R u57 Z2512 57),Z6430,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3776,(R (R Z7725 u52 52) u116 116),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z4944 u78 78) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z5465,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z6800,Z2826,Z2826⟩⟩,⟨⟨Z535,(R Z4076 u78 78),Z535,Z535⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5048 u78 78),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5749,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6926,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4272 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,(R Z5191 u84 84),Z1732,Z1732⟩,⟨(R u76 Z2284 76),Z5870,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3333,Z7154,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3388,Z7265,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4306 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,Z5250,Z1759,Z1759⟩,⟨(R Z2342 u125 125),Z6042,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3644,(R (R Z7566 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z4702,Z1056,Z1056⟩,⟨Z1899,(R Z5377 u90 90),Z1899,Z1899⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6646 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z387,Z3830,(R (R (R Z7761 u28 28) u52 52) u116 116),Z387⟩,⟨(R u57 Z1239 57),(R Z4993 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2041 48),Z5505,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2858,Z6835,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z590 76),(R Z4108 u78 78),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u96 Z1586 96),(R (R Z5073 u84 84) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2204,Z5784,Z2204,Z2204⟩,⟨(R u121 Z3055 121),(R Z6995 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3469,(R Z7357 u28 28),(R u65 Z30 65)⟩,⟨Z879,Z4362,Z879,Z879⟩,⟨Z1791,Z5283,Z1791,Z1791⟩,⟨(R u48 Z2409 48),Z6138,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z295 u78 78),Z3689,(R (R Z7621 u52 52) u116 116),(R Z295 u78 78)⟩,⟨(R u30 Z1093 30),(R (R Z4910 u78 78) u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1928,(R Z5395 u90 90),Z1928,Z1928⟩,⟨Z2655,(R (R Z6729 u52 52) u116 116),Z2655,Z2655⟩⟩,⟨⟨Z440,Z3875,Z7808,Z440⟩,⟨(R Z1363 u28 28),(R Z5011 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2077 u112 112),Z5678,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2878,Z6857,Z2878,Z2878⟩⟩,⟨⟨(R Z647 u78 78),(R Z4145 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5100 u84 84),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2233,Z5812,Z2233,Z2233⟩,⟨(R Z3121 u116 116),Z7035,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R (R Z7442 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z921,Z4554,Z921,Z921⟩,⟨Z1822,(R Z5316 u90 90),Z1822,Z1822⟩,⟨Z2453,(R (R Z6342 u52 52) u116 116),Z2453,Z2453⟩⟩,⟨⟨(R u71 Z322 71),Z3738,(R (R Z7683 u52 52) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z4929 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,(R Z5417 u90 90),Z1968,Z1968⟩,⟨(R (R Z2743 u54 54) u61 61),Z6781,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4051 u78 78) u84 84),(R (R Z7842 u52 52) u116 116),(R Z514 u12 12)⟩,⟨Z1391,(R Z5030 u78 78),Z1391,Z1391⟩,⟨(R u121 Z2115 121),Z5705,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z6882,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4205,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z5163 u84 84),Z1706,Z1706⟩,⟨(R u48 Z2253 48),Z5854,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7116 u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3575,(R (R Z7499 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),Z4602,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1853,(R Z5359 u90 90),Z1853,Z1853⟩,⟨(R u57 Z2521 57),(R (R Z6486 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3783,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u7 Z339 7)⟩,⟨Z1189,(R (R Z4949 u78 78) u90 90),Z1189,Z1189⟩,⟨(R u7 Z1997 7),Z5470,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2830,(R Z6808 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u76 Z574 76),(R Z4082 u78 78),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5052 u78 78),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2164,Z5758,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6930 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z754,(R Z4279 u90 90),Z754,Z754⟩,⟨Z1739,(R Z5197 u90 90),Z1739,Z1739⟩,⟨Z2306,Z5958,Z2306,Z2306⟩,⟨Z3341,Z7164,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3413,(R (R Z7276 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z4310 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z5267,Z1763,Z1763⟩,⟨(R Z2347 u125 125),Z6066,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3651,(R (R Z7586 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1064 93),Z4716,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1905,(R Z5381 u90 90),Z1905,Z1905⟩,⟨(R (R Z2608 u116 116) u118 118),Z6690,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z402 1),Z3837,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),(R Z4998 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2045 48),Z5653,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2863,(R Z6842 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z594 76),(R Z4114 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1591 93),(R (R Z5079 u84 84) u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2213,Z5788,Z2213,Z2213⟩,⟨(R u121 Z3059 121),Z7009,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3473,Z7380,(R u65 Z34 65)⟩,⟨Z888,Z4367,Z888,Z888⟩,⟨Z1797,Z5289,Z1797,Z1797⟩,⟨Z2438,(R (R Z6162 u52 52) u116 116),Z2438,Z2438⟩⟩,⟨⟨(R u7 Z302 7),Z3707,Z7627,(R u7 Z302 7)⟩,⟨Z1114,(R (R Z4915 u78 78) u84 84),Z1114,Z1114⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5405 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2659,Z6744,Z2659,Z2659⟩⟩,⟨⟨Z460,Z3883,(R (R Z7815 u52 52) u116 116),Z460⟩,⟨Z1369,(R Z5016 u78 78),Z1369,Z1369⟩,⟨(R Z2081 u112 112),Z5685,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6863,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z657,(R Z4158 u84 84),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5132 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2237,Z5823,Z2237,Z2237⟩,⟨Z3211,Z7057,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R (R Z7466 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z928,Z4566,Z928,Z928⟩,⟨Z1829,(R Z5321 u90 90),Z1829,Z1829⟩,⟨(R u48 Z2472 48),Z6374,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u71 Z327 71),Z3757,(R Z7696 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z4934 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1975 u118 118),Z5452,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2758,Z6785,Z2758,Z2758⟩⟩,⟨⟨Z519,(R Z4056 u78 78),(R (R Z7849 u52 52) u116 116),Z519⟩,⟨(R u96 Z1427 96),(R Z5034 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2123 121),Z5715,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2951 121),(R (R Z6899 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4252,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,(R Z5180 u84 84),Z1718,Z1718⟩,⟨Z2270,Z5860,Z2270,Z2270⟩,⟨Z3317,(R Z7133 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3608,Z7518,(R Z162 u12 12)⟩,⟨Z976,Z4618,Z976,Z976⟩,⟨Z1862,(R Z5363 u90 90),Z1862,Z1862⟩,⟨(R u121 Z2538 121),Z6518,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3789,(R Z7744 u28 28),(R u7 Z343 7)⟩,⟨Z1205,(R Z4955 u78 78),Z1205,Z1205⟩,⟨(R u71 Z2013 71),Z5475,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2834,Z6812,Z2834,Z2834⟩⟩,⟨⟨(R u76 Z578 76),(R Z4088 u78 78),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1553,(R Z5056 u78 78),Z1553,Z1553⟩,⟨Z2177,Z5765,Z2177,Z2177⟩,⟨(R u57 Z3021 57),Z6939,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4290 u90 90),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1744,(R Z5202 u90 90),Z1744,Z1744⟩,⟨(R (R Z2319 u46 46) u61 61),Z5978,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,Z7199,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R (R Z7288 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z864,Z4334,Z864,Z864⟩,⟨Z1768,Z5272,Z1768,Z1768⟩,⟨(R (R Z2396 u78 78) u112 112),Z6086,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩⟩,⟨⟨Z269,Z3663,(R (R (R Z7595 u28 28) u52 52) u116 116),Z269⟩,⟨Z1077,Z4727,Z1077,Z1077⟩,⟨Z1914,(R Z5386 u90 90),Z1914,Z1914⟩,⟨Z2625,Z6715,Z2625,Z2625⟩⟩,⟨⟨(R u65 Z421 65),Z3859,(R (R Z7785 u52 52) u116 116),(R u65 Z421 65)⟩,⟨(R u30 Z1294 30),(R Z5002 u78 78),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2053,Z5663,Z2053,Z2053⟩,⟨Z2868,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z598 76),(R Z4118 u78 78),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1597,(R (R Z5084 u84 84) u90 90),Z1597,Z1597⟩,⟨Z2222,Z5794,Z2222,Z2222⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7018,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z7398,(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4484,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1813,Z5302,Z1813,Z1813⟩,⟨Z2443,Z6234,Z2443,Z2443⟩⟩,⟨⟨(R u7 Z310 7),Z3713,Z7631,(R u7 Z310 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4919 u78 78) u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1952,(R Z5409 u90 90),Z1952,Z1952⟩,⟨(R Z2663 u116 116),(R (R Z6762 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z465,(R Z3903 u84 84),(R (R Z7825 u52 52) u116 116),Z465⟩,⟨Z1377,(R Z5020 u78 78),Z1377,Z1377⟩,⟨(R u57 Z2089 57),Z5695,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z6867 u52 52) u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4182 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1692 65),(R Z5146 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2241,Z5827,Z2241,Z2241⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7072 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,(R (R Z7481 u52 52) u116 116),(R u65 Z71 65)⟩,⟨Z940,Z4579,Z940,Z940⟩,⟨(R Z1839 u52 52),(R Z5325 u90 90),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R u48 Z2479 48) u64 64),(R (R Z6394 u52 52) u116 116),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3761,Z7713,(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z4940 u78 78) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z5456,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6791 u52 52) u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4060 u78 78) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1485 93),(R Z5044 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2131,Z5724,Z2131,Z2131⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4268 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,(R Z5184 u84 84),Z1726,Z1726⟩,⟨(R u76 Z2277 76),Z5866,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3323,Z7148,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3613,Z7543,(R Z166 u12 12)⟩,⟨(R (R Z995 u28 28) u52 52),Z4639,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1868 u116 116),(R Z5368 u90 90),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2547 121),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3806,(R Z7749 u28 28),(R u71 Z363 71)⟩,⟨Z1212,(R Z4960 u78 78),Z1212,Z1212⟩,⟨(R u71 Z2021 71),Z5480,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2849,Z6817,Z2849,Z2849⟩⟩,⟨⟨(R u76 Z582 76),(R Z4097 u78 78),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5063 u84 84),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2186,Z5776,Z2186,Z2186⟩,⟨(R u57 Z3031 57),Z6967,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4295 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,(R Z5206 u90 90),Z1751,Z1751⟩,⟨Z2325,Z6002,Z2325,Z2325⟩,⟨Z3373,Z7223,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40562 ok40562)
