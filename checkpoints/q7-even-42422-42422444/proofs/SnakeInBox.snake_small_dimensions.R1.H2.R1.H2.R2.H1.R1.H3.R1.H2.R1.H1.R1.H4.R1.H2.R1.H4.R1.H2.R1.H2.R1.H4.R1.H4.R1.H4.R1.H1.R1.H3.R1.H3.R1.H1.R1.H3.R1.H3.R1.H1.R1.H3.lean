import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s22039 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 8486511179185817124916) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7010591510958326464662) (lf 9150639026026098540640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047274535) (lf 1035922481624170540)) (node (node (lf 10182981046450943836164) (lf 9150620988537844842550) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55531042086981) (lf 1130494776270176282) (lf 55531042086981) (lf 55531042086981)) (lf 131407411994831) (lf 8412526031313100505116)) (node (node (lf 103914654638221) (lf 116556688949312) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728595) (lf 96766956470292) (lf 1728595) (lf 1728595)) (lf 2056379) (lf 837769590141796392)) (node (node (lf 1342104577746755618) (lf 963882478899740748) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14832853205) (lf 107761535320106) (lf 14832853205) (lf 14832853205)) (lf 3260743) (lf 810742499382820908))) (node (node (node (lf 7158066364012550996100) (lf 7527109351664846848054) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 66524816023593) (lf 1117021358905032810) (lf 66524816023593) (lf 66524816023593)) (lf 66528037642343) (lf 1035930178205564986)) (node (node (lf 152835740327954) (lf 1080966172667019322) (lf 152835740327954) (lf 152835740327954)) (node (lf 8412670172895966150788) (lf 138003608764510) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 679987) (lf 1053928081825726492)) (node (node (lf 14966579351) (lf 1035953265466703936) (lf 14966579351) (lf 14966579351)) (node (lf 1531270608053633044) (lf 747687707224096804) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 991345) (lf 117653516058664)) (node (node (lf 1466419) (lf 9150548947436481200212) (lf 1466419) (lf 1466419)) (node (lf 123710025195735) (lf 828759098526203926) (lf 123710025195735) (lf 123710025195735)) (lf 3473755) (lf 9150503889449974857772))) (node (node (node (lf 1155211) (lf 1035927976698970166) (lf 1155211) (lf 1155211)) (node (lf 1126004373065261210) (lf 138001058431032) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 136904835916005) (lf 981902375839809622)) (node (node (lf 12416360585) (lf 1008908579568877626) (lf 12416360585) (lf 12416360585)) (node (lf 58829979623499) (lf 138002265882666) (lf 58829979623499) (lf 58829979623499)) (lf 1728691) (lf 8486511165991677591580)) (node (node (lf 1017911383462019235) (lf 9150503904843137646664) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15101255881) (lf 101166882029624) (lf 15101255881) (lf 15101255881)) (lf 3293463) (lf 1117004865827602472)) (node (node (lf 1387139475112869908) (lf 8412724221582542372950) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6913040483) (lf 8560289140584953397286) (lf 6913040483) (lf 6913040483)) (lf 3391851) (lf 8264961099116549947444))) (node (node (node (lf 113260301992070) (lf 8265105215404137693238) (lf 113260301992070) (lf 113260301992070)) (node (lf 105015911309471) (lf 134705744805992) (lf 105015911309471) (lf 105015911309471)) (lf 1630363545428901930) (lf 1117024658312331376)) (node (node (lf 120407194820755) (lf 1117002666804314176) (lf 120407194820755) (lf 120407194820755)) (node (lf 182524098199620) (lf 1103503967650562116) (lf 182524098199620) (lf 182524098199620)) (lf 7986667575) (lf 1116987273641295912)) (node (node (lf 8412526040113556504708) (lf 8855464086054305038408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1117015867253227720) (lf 999910177078231114) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3424565) (lf 123153758814248)) (node (node (lf 34638441930775) (lf 8634112174264247173210) (lf 34638441930775) (lf 34638441930775)) (lf 1603338648727339076) (lf 3539321) (lf 8265042163909842763828)))) (node (node (node (node (lf 1335429) (lf 1008905281033994292) (lf 1335429) (lf 1335429)) (node (lf 9076653869361651826838) (lf 1117015861346893920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131407277777063) (lf 1035926879670681652)) (node (node (lf 99516339626131) (lf 9150666024534118629430) (lf 99516339626131) (lf 99516339626131)) (node (lf 125908377182403) (lf 1130507970409906202) (lf 125908377182403) (lf 125908377182403)) (lf 131407344877774) (lf 8264961085922410414108)) (node (node (lf 8117414157133615939732) (lf 1035945568885194816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14698586323) (lf 738675010411200538) (lf 14698586323) (lf 14698586323)) (lf 2007229) (lf 1008906378532012072)) (node (node (lf 20133027876) (lf 8486511192379956658252) (lf 20133027876) (lf 20133027876)) (node (lf 15101305037) (lf 882806691430170680) (lf 15101305037) (lf 15101305037)) (lf 3457357) (lf 819749698637578284))) (node (node (node (lf 11074084997) (lf 8264979114614571089974) (lf 11074084997) (lf 11074084997)) (node (lf 16711622837) (lf 134700241846294) (lf 16711622837) (lf 16711622837)) (lf 57731273269289) (lf 123154362794048)) (node (node (lf 12282224791) (lf 900822188511789114) (lf 12282224791) (lf 12282224791)) (node (lf 179227241136200) (lf 137999715483684) (lf 179227241136200) (lf 179227241136200)) (lf 2007267) (lf 9150485866255372320796)) (node (node (lf 123705863954589) (lf 125352782102592) (lf 123705863954589) (lf 123705863954589)) (node (lf 14832804037) (lf 855774098281185316) (lf 14832804037) (lf 14832804037)) (lf 925761) (lf 126450682822696)) (node (node (lf 12282405043) (lf 9150593983432754987092) (lf 12282405043) (lf 12282405043)) (node (lf 1008928926708973774) (lf 101166882226232) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3318163) (lf 9150566939844758159404))) (node (node (node (lf 112711552835717) (lf 8265042165009354391606) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685107373) (lf 138002266390602) (lf 12685107373) (lf 12685107373)) (lf 136904835915977) (lf 1117012563684425818)) (node (node (lf 1319049) (lf 1035930177333149754) (lf 1319049) (lf 1319049)) (node (lf 120410282221763) (lf 138001461411902) (lf 120410282221763) (lf 120410282221763)) (lf 2007253) (lf 8855464061865049227292)) (node (node (lf 55528894308389) (lf 8043744296414825070664) (lf 55528894308389) (lf 55528894308389)) (node (lf 1761481) (lf 882806691161735224) (lf 1761481) (lf 1761481)) (lf 3522845) (lf 116556688949288)) (node (node (lf 101716973740197) (lf 9150593984532266614870) (lf 101716973740197) (lf 101716973740197)) (node (lf 15504023779) (lf 1071961176730878014) (lf 15504023779) (lf 15504023779)) (lf 3285391) (lf 900818886352961588))) (node (node (node (lf 10403094675) (lf 8265123229802647207990) (lf 10403094675) (lf 10403094675)) (node (lf 565315) (lf 1103503964429336596) (lf 565315) (lf 565315)) (lf 137454927306978) (lf 810733698323644444)) (node (node (lf 8043492070650799079562) (lf 981896874993221696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 121509793800333) (lf 1130534363923857512) (lf 121509793800333) (lf 121509793800333)) (lf 16577781975) (lf 900818886352863272)) (node (node (lf 127005875298467) (lf 8855473093253559795784) (lf 127005875298467) (lf 127005875298467)) (node (lf 1558297154224275482) (lf 882786900220870676) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359031) (lf 125352782102568)) (node (node (lf 93696104703966975552176150) (lf 1053962168028708954) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1603338648727093284) (lf 3359103) (lf 918833288486420532)))) (node (node (node (node (lf 1335431) (lf 1035926878798266420) (lf 1335431) (lf 1335431)) (node (lf 31339772813353) (lf 1053967665586847844) (lf 31339772813353) (lf 31339772813353)) (lf 1108013067185963174) (lf 1116992772475125814)) (node (node (lf 12147925125) (lf 918836583665762362) (lf 12147925125) (lf 12147925125)) (node (lf 125907571875973) (lf 134701181567012) (lf 125907571875973) (lf 125907571875973)) (lf 132507124957360) (lf 837755296893321244)) (node (node (lf 10805829787) (lf 1117012562409111616) (lf 10805829787) (lf 10805829787)) (node (lf 14430134467) (lf 90170692010020) (lf 14430134467) (lf 14430134467)) (lf 8523735103) (lf 100064014286888)) (node (node (lf 103915460010125) (lf 8634103159368411021388) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738461) (lf 1044942875085570116) (lf 14832738461) (lf 14832738461)) (lf 3391829) (lf 981879282807078956))) (node (node (node (lf 13221601413) (lf 9150422830154240180278) (lf 13221601413) (lf 13221601413)) (node (lf 32439015923739) (lf 16845635720) (lf 32439015923739) (lf 32439015923739)) (lf 66527500738633) (lf 136348502523968)) (node (node (lf 10134659209) (lf 954865384040333370) (lf 10134659209) (lf 10134659209)) (node (lf 7047028805) (lf 1130507971215212582) (lf 7047028805) (lf 7047028805)) (lf 2023651) (lf 8855392004271011168284)) (node (node (lf 1335331) (lf 1080992560946430016) (lf 1335331) (lf 1335331)) (node (lf 5839151127) (lf 828753600028540966) (lf 5839151127) (lf 5839151127)) (lf 3547567) (lf 8456241192)) (node (node (lf 12550856883) (lf 1026937271729553492) (lf 12550856883) (lf 12550856883)) (node (lf 1008928926440472734) (lf 882795691481841700) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424613) (lf 1026915281496997932))) (node (node (node (lf 918828891447050372) (lf 7896125297933001785398) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12684992669) (lf 138004279656552) (lf 12684992669) (lf 12684992669)) (lf 1117024664621465828) (lf 1035953267949748324)) (node (node (lf 1269787) (lf 1080966173606936634) (lf 1269787) (lf 1269787)) (node (lf 129207314768067) (lf 1130507972423172152) (lf 129207314768067) (lf 129207314768067)) (lf 8121147495) (lf 9150620974244193681436)) (node (node (lf 125906229436579) (lf 8634058121173113978952) (lf 125906229436579) (lf 125906229436579)) (node (lf 1843413) (lf 1071957875511640120) (lf 1843413) (lf 1843413)) (lf 3195179) (lf 117656200593448)) (node (node (lf 103915996881045) (lf 1035945570495938646) (lf 103915996881045) (lf 103915996881045)) (node (lf 15772475619) (lf 7453367412465659838520) (lf 15772475619) (lf 15772475619)) (lf 3391859) (lf 981883680853590068))) (node (node (node (lf 12013723795) (lf 8412724203990356328502) (lf 12013723795) (lf 12013723795)) (node (lf 15235326147) (lf 1130494776001740822) (lf 15235326147) (lf 15235326147)) (lf 62129856929895) (lf 1116978477548240924)) (node (node (lf 1286173) (lf 1117004865827602496) (lf 1286173) (lf 1286173)) (node (lf 990904631520952460) (lf 9396355114) (lf 990904631520952460) (lf 990904631520952460)) (lf 2039929) (lf 981883680853491752)) (node (node (lf 126456052375686) (lf 9150639012831959007304) (lf 126456052375686) (lf 126456052375686)) (node (lf 122610245066955) (lf 104464343203902) (lf 122610245066955) (lf 122610245066955)) (lf 3391803) (lf 1117021358502264872)) (node (node (lf 105015777091735) (lf 8486529217773582450784) (lf 105015777091735) (lf 105015777091735)) (lf 128108474179749) (lf 102263909990440) (lf 8265105214304626065460)))) (node (node (node (node (lf 1597579) (lf 1080962875072053300) (lf 1597579) (lf 1597579)) (node (lf 66524279136297) (lf 9150666050922397696102) (lf 66524279136297) (lf 66524279136297)) (lf 62129454243941) (lf 954865384912748602)) (node (node (lf 117110136348821) (lf 1008908577555349562) (lf 117110136348821) (lf 117110136348821)) (node (lf 8412670172896167502018) (lf 134702523744312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 974931) (lf 963856087936139292)) (node (node (lf 10671579287) (lf 1053965465221333056) (lf 10671579287) (lf 10671579287)) (node (lf 8043744303020015894674) (lf 104464343171134) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1040505) (lf 102263037575208)) (node (node (lf 846773498580074636) (lf 9150621000632472748108) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 69825498701915) (lf 8191093040436098662420) (lf 69825498701915) (lf 69825498701915)) (lf 3539285) (lf 1116987273641459756))) (node (node (node (lf 1122439) (lf 963870381587300406) (lf 1122439) (lf 1122439)) (node (lf 105016045559963) (lf 16845439018) (lf 105016045559963) (lf 105016045559963)) (lf 66528037642281) (lf 1117002667811340360)) (node (node (lf 1237129) (lf 8265123232001670463546) (lf 1237129) (lf 1237129)) (node (lf 128106595131529) (lf 1130534359494672422) (lf 128106595131529) (lf 128106595131529)) (lf 2056403) (lf 963856090620674076)) (node (node (lf 12013838499) (lf 131949851967552) (lf 12013838499) (lf 12013838499)) (node (lf 14967038103) (lf 1071947979906990118) (lf 14967038103) (lf 14967038103)) (lf 3162391) (lf 1080973869248479272)) (node (node (lf 12550824083) (lf 1117009264277127252) (lf 12550824083) (lf 12550824083)) (node (lf 15101321377) (lf 7453367401470543560740) (lf 15101321377) (lf 15101321377)) (lf 3408231) (lf 1116987274044571692))) (node (node (node (lf 1695883) (lf 918834387998048310) (lf 1695883) (lf 1695883)) (node (lf 69823350956091) (lf 138001461116990) (lf 69823350956091) (lf 69823350956091)) (lf 1925227) (lf 1080990363735162982)) (node (node (lf 102815008792731) (lf 963880277192015936) (lf 102815008792731) (lf 102815008792731)) (node (lf 8634058123378647646346) (lf 1130514569895690302) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8523800663) (lf 9150666010240467468316)) (node (node (lf 810742502000967812) (lf 9150593976835685220424) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16711950537) (lf 1071961174046523454) (lf 16711950537) (lf 16711950537)) (lf 3457325) (lf 1035951066443415592)) (node (node (lf 9002857884217955877012) (lf 8634085152666482901082) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15772442787) (lf 3375481) (lf 1053941275965259828))) (node (node (node (lf 7748434236364146507923) (lf 1008906380545622070) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 1130514567211335702) (lf 1613893) (lf 1613893)) (lf 1648386740367253610) (lf 8412490002516081475612)) (node (node (lf 88521223397517) (lf 1026937269984591936) (lf 88521223397517) (lf 88521223397517)) (node (lf 16040845519) (lf 111060070760522) (lf 16040845519) (lf 16040845519)) (lf 16712016057) (lf 1053941275965161512)) (node (node (lf 57728185999397) (lf 1117002667207360584) (lf 57728185999397) (lf 57728185999397)) (node (lf 9224371956933029609626) (lf 999889286625738788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211583) (lf 136347898544168)) (node (node (lf 100617327796375) (lf 1026943868799320160) (lf 100617327796375) (lf 100617327796375)) (lf 1099005867796758692) (lf 136348770959400) (lf 8634058110177997701172))))) (node (node (node (node (node (lf 1106053) (lf 8634085131775761973300) (lf 1106053) (lf 1106053)) (node (lf 9076653869361651925158) (lf 1053965466563592288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449927719) (lf 1116987274916986924)) (node (node (lf 10537312403) (lf 1035927978309894198) (lf 10537312403) (lf 10537312403)) (node (lf 112713432342723) (lf 137999044395034) (lf 112713432342723) (lf 112713432342723)) (lf 131957436268774) (lf 9150395794262824747036)) (node (node (lf 103914386137229) (lf 981902372551442496) (lf 103914386137229) (lf 103914386137229)) (node (lf 5839167571) (lf 828743704423890964) (lf 5839167571) (lf 5839167571)) (lf 2056413) (lf 100059853537320)) (node (node (lf 1417261) (lf 8634058123372137234508) (lf 1417261) (lf 1417261)) (node (lf 14832853197) (lf 101166882062392) (lf 14832853197) (lf 14832853197)) (lf 3195211) (lf 819749694476828716))) (node (node (node (lf 2483200005) (lf 7822257256844736544822) (lf 2483200005) (lf 2483200005)) (node (lf 12416639157) (lf 1117024657439916144) (lf 12416639157) (lf 12416639157)) (lf 62129454243881) (lf 1053944576715079738)) (node (node (lf 152837887811602) (lf 1116994970222854202) (lf 152837887811602) (lf 152837887811602)) (node (lf 8412670172896167501956) (lf 134705744969832) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1666396739890462770) (lf 1080949679992602652)) (node (node (lf 14966841503) (lf 1053967664244621376) (lf 14966841503) (lf 14966841503)) (node (lf 186922681532436) (lf 90169080627236) (lf 186922681532436) (lf 186922681532436)) (lf 991329) (lf 119852807749672)) (node (node (lf 3691421747) (lf 963886876946251860) (lf 3691421747) (lf 3691421747)) (node (lf 123710025195727) (lf 828759098794639386) (lf 123710025195727) (lf 123710025195727)) (lf 3490139) (lf 918828890439909420))) (node (node (node (lf 1269899) (lf 1053942375476887606) (lf 1269899) (lf 1269899)) (node (lf 1126003273486450842) (lf 138001461084222) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 128108608659657) (lf 1008923973604081750)) (node (node (lf 1220745) (lf 1026922978078392378) (lf 1220745) (lf 1220745)) (node (lf 1486246156249423938) (lf 138003608223786) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 9224480056518695862450) (lf 8634085118581622439964)) (node (node (lf 1351717) (lf 918844283602698312) (lf 1351717) (lf 1351717)) (node (lf 16711950551) (lf 107763951796292) (lf 16711950551) (lf 16711950551)) (lf 3195163) (lf 112158642372648)) (node (node (lf 11363446580124630417428) (lf 8486511197877514797142) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 7181475939) (lf 8781650069469870669862) (lf 7181475939) (lf 7181475939)) (lf 3441003) (lf 8486322028001467220020))) (node (node (node (lf 1543675923) (lf 8634040096878999814198) (lf 1543675923) (lf 1543675923)) (node (lf 12819316918) (lf 1130488178797658132) (lf 12819316918) (lf 12819316918)) (lf 1630361895557480490) (lf 136348502573176)) (node (node (lf 120409073901723) (lf 109959619084352) (lf 120409073901723) (lf 120409073901723)) (node (lf 121509793849541) (lf 1130534361910591562) (lf 121509793849541) (lf 121509793849541)) (lf 16712130791) (lf 94566456066088)) (node (node (lf 1026919682631049348) (lf 9150611991234194735176) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1794139) (lf 1044946173352017994) (lf 1794139) (lf 1794139)) (lf 3473717) (lf 1035953265466703912)) (node (node (lf 31339772698647) (lf 9150621008329054142554) (lf 31339772698647) (lf 31339772698647)) (lf 1603338648727339044) (lf 3187075) (lf 9150485879449511854132)))) (node (node (node (node (lf 1597573) (lf 9150611980239078457396) (lf 1597573) (lf 1597573)) (node (lf 9076653868811560468630) (lf 8855473108646722584676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1108016365787996386) (lf 1116991672963498036)) (node (node (lf 117110136283283) (lf 1080963974583681078) (lf 117110136283283) (lf 117110136283283)) (node (lf 125907840344261) (lf 1130514567479771162) (lf 125907840344261) (lf 125907840344261)) (lf 1974385) (lf 8486322014807327686684)) (node (node (lf 8117414157133615939724) (lf 1117010363385823296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295916739) (lf 747682209665957914) (lf 14295916739) (lf 14295916739)) (lf 1810621) (lf 1026920777309929512)) (node (node (lf 103915728511141) (lf 8634085144969901506636) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101304989) (lf 909828289194442808) (lf 15101304989) (lf 15101304989)) (lf 3490125) (lf 9150422824656682041388))) (node (node (node (lf 13221568645) (lf 8412553067204515938358) (lf 13221568645) (lf 13221568645)) (node (lf 136351858475188) (lf 137998776729622) (lf 136351858475188) (lf 136351858475188)) (lf 66528037642341) (lf 125353654517824)) (node (node (lf 14429905047) (lf 9150503897146556252218) (lf 14429905047) (lf 14429905047)) (node (lf 179227241136194) (lf 1130507971080994852) (lf 179227241136194) (lf 179227241136194)) (lf 2007251) (lf 900805695837372444)) (node (node (lf 15100813471) (lf 1053968763756265536) (lf 15100813471) (lf 15100813471)) (node (lf 14295802005) (lf 1044925282631090212) (lf 14295802005) (lf 14295802005)) (lf 794689) (lf 128649974513704)) (node (node (lf 12550840499) (lf 1008922873220038740) (lf 12550840499) (lf 12550840499)) (node (lf 8265145767599913156766) (lf 882806692772347960) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3514795) (lf 8412724198492798189612))) (node (node (node (lf 112711552966797) (lf 8855337975369133785142) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107357) (lf 134705073684574) (lf 12685107357) (lf 12685107357)) (lf 136905372803301) (lf 1117015862219309152)) (node (node (lf 1515681) (lf 9150639005135377612858) (lf 1515681) (lf 1515681)) (node (lf 129206375243971) (lf 138002266718282) (lf 129206375243971) (lf 129206375243971)) (lf 2007221) (lf 1026906485403975708)) (node (node (lf 55528894341157) (lf 8265105225299742343240) (lf 55528894341157) (lf 55528894341157)) (node (lf 2040023) (lf 909828288926007352) (lf 2040023) (lf 2040023)) (lf 3408169) (lf 981902372551442472)) (node (node (lf 101716973740181) (lf 1008923972731666518) (lf 101716973740181) (lf 101716973740181)) (node (lf 15772459235) (lf 1071984266475061352) (lf 15772459235) (lf 15772459235)) (lf 3309935) (lf 918833285130879028))) (node (node (node (lf 12013707411) (lf 8634058111277509328950) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 1130488178931875862) (lf 614467) (lf 614467)) (lf 137454927306954) (lf 85766202261532)) (node (node (lf 8043618172539944263818) (lf 1008918473160097856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 120960038027460) (lf 82472768438294) (lf 120960038027460) (lf 120960038027460)) (lf 16577781943) (lf 918833285130780712)) (node (node (lf 100066766635142) (lf 9150620998433449492552) (lf 100066766635142) (lf 100066766635142)) (node (lf 1558295504352788506) (lf 909808497985142804) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408183) (lf 1080990361923141672)) (node (node (lf 105015777091763) (lf 9150666044325327929434) (lf 105015777091763) (lf 105015777091763)) (lf 128108474425541) (lf 3383707) (lf 8265096207105371308084)))) (node (node (node (node (lf 1597575) (lf 9150639001836842729524) (lf 1597575) (lf 1597575)) (node (lf 66524279136309) (lf 9150666049822886068324) (lf 66524279136309) (lf 66524279136309)) (lf 1108016365787996326) (lf 102263910039610)) (node (node (lf 14295408773) (lf 954865381221597242) (lf 14295408773) (lf 14295408773)) (node (lf 125908377247941) (lf 137999716450340) (lf 125908377247941) (lf 125908377247941)) (lf 16175186096) (lf 9150422815860589019164)) (node (node (lf 10805829783) (lf 119855223881792) (lf 10805829783) (lf 10805829783)) (node (lf 14430134419) (lf 91270203637798) (lf 14430134419) (lf 14430134419)) (lf 8523604031) (lf 102258876825640)) (node (node (lf 103365905588388) (lf 9150611993433217990732) (lf 103365905588388) (lf 103365905588388)) (node (lf 8265136760400524181660) (lf 828750302298963988) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3424597) (lf 1008900880973955116))) (node (node (node (lf 11074183301) (lf 900819985864589366) (lf 11074183301) (lf 11074183301)) (node (lf 1414164371814629418) (lf 134701181370404) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 66527500738601) (lf 136348770959424)) (node (node (lf 1237141) (lf 8043744288718243676218) (lf 1237141) (lf 1237141)) (node (lf 860233) (lf 1130514568285077542) (lf 860233) (lf 860233)) (lf 2023635) (lf 8265105201110486532124)) (node (node (lf 2617548835) (lf 1117021358502264896) (lf 2617548835) (lf 2617548835)) (node (lf 6376054807) (lf 855775197792813094) (lf 6376054807) (lf 6376054807)) (lf 3383707) (lf 1008916274136809512)) (node (node (lf 12282388643) (lf 9150621005030519259220) (lf 12282388643) (lf 12282388643)) (node (lf 1004422578034032798) (lf 828759099465728036) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457381) (lf 9150620983040286703660))) (node (node (node (lf 918828892453707914) (lf 8265060179407863906358) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 851282596235411612) (lf 138004682309742) (lf 851282596235411612) (lf 851282596235411612)) (lf 1117020816129425608) (lf 1117018061242564708)) (node (node (lf 50031738724379) (lf 1116994970625966138) (lf 50031738724379) (lf 50031738724379)) (node (lf 8043708269824413548682) (lf 1130514569493037112) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147479) (lf 1035913684658733084)) (node (node (lf 125906229502117) (lf 9150566955237920948296) (lf 125906229502117) (lf 125906229502117)) (node (lf 16711852233) (lf 882809989696618558) (lf 16711852233) (lf 16711852233)) (lf 3244331) (lf 1117012562409111592)) (node (node (lf 9002857885867424759972) (lf 9150639020528540401750) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15504007363) (lf 8191237175415384080440) (lf 15504007363) (lf 15504007363)) (lf 3424627) (lf 1008905279020466228))) (node (node (node (lf 14161207443) (lf 8486511180285328752694) (lf 14161207443) (lf 14161207443)) (node (lf 14161633475) (lf 137998775959574) (lf 14161633475) (lf 14161633475)) (lf 69826572574827) (lf 85770363011100)) (node (node (lf 156132597514260) (lf 112158642372672) (lf 156132597514260) (lf 156132597514260)) (node (lf 120960037978252) (lf 11812307080) (lf 120960037978252) (lf 120960037978252)) (lf 8121032761) (lf 1008905279020367912)) (node (node (lf 31338833174565) (lf 1053952272424058952) (lf 31338833174565) (lf 31338833174565)) (node (lf 122610245001371) (lf 828752500785348644) (lf 122610245001371) (lf 122610245001371)) (lf 3440955) (lf 128651317035048)) (node (node (lf 135802505339063) (lf 8634103170363527299168) (lf 135802505339063) (lf 135802505339063)) (lf 1099005867797004484) (lf 9328656424) (lf 8634040095779488186420)))) (node (node (node (node (lf 1335443) (lf 1116991672091082804) (lf 1335443) (lf 1335443)) (node (lf 35737953542185) (lf 1117019159881777254) (lf 35737953542185) (lf 35737953542185)) (lf 66527500755045) (lf 963872584167505978)) (node (node (lf 117110136283269) (lf 1026922976333267002) (lf 117110136283269) (lf 117110136283269)) (node (lf 7822338331541218279556) (lf 138001058627640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 974899) (lf 1008892084880932892)) (node (node (lf 12819095707) (lf 1080987063388209216) (lf 12819095707) (lf 12819095707)) (node (lf 1744981) (lf 107762878054468) (lf 1744981) (lf 1744981)) (lf 1040497) (lf 109955995140136)) (node (node (lf 1450156) (lf 9150639015030982262860) (lf 1450156) (lf 1450156)) (node (lf 69825498701911) (lf 7231979442191768993812) (lf 69825498701911) (lf 69825498701911)) (lf 3359067) (lf 94566456229932))) (node (node (node (lf 1237127) (lf 981884780365217846) (lf 1237127) (lf 1237127)) (node (lf 103916399648923) (lf 16443113608) (lf 103916399648923) (lf 103916399648923)) (lf 62129453998121) (lf 1117002668079775816)) (node (node (lf 1515671) (lf 8412697184591615311930) (lf 1515671) (lf 1515671)) (node (lf 15638012041) (lf 16845766698) (lf 15638012041) (lf 15638012041)) (lf 2056371) (lf 9150566931048665137180)) (node (node (lf 15235063971) (lf 136347898544192) (lf 15235063971) (lf 15235063971)) (node (lf 1108007568553951382) (lf 101164197019690) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211543) (lf 1117002666804314152)) (node (node (lf 1482805) (lf 8486484176279750525014) (lf 1482805) (lf 1482805)) (node (lf 15101304993) (lf 8191237164420267802660) (lf 15101304993) (lf 15101304993)) (lf 3457383) (lf 6863008549512073887796))) (node (node (node (lf 1302663) (lf 9150539923744552026166) (lf 1302663) (lf 1302663)) (node (lf 69823350956087) (lf 134703328886852) (lf 69823350956087) (lf 69823350956087)) (lf 61030076604459) (lf 1117019160754192486)) (node (node (lf 102814874558611) (lf 1008916274136809536) (lf 102814874558611) (lf 102814874558611)) (node (lf 8634058124478159274122) (lf 1130525565012131902) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523800631) (lf 1116978477951549468)) (node (node (lf 1026919682631049378) (lf 1008916276150272072) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1843401) (lf 909834885995774020) (lf 1843401) (lf 1843401)) (lf 3522861) (lf 1053965465221333032)) (node (node (lf 9002857885867424645268) (lf 9150593986731289870426) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1876069) (lf 3408249) (lf 1080962874132135988))) (node (node (node (lf 1220629) (lf 8486529194683838267446) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 1130525562327777302) (lf 46734412161093) (lf 46734412161093)) (lf 132507192090855) (lf 9150359765465805717532)) (node (node (lf 86322065875085) (lf 1035944469373550656) (lf 86322065875085) (lf 86322065875085)) (node (lf 6510190665) (lf 122055187038302) (lf 6510190665) (lf 6510190665)) (lf 1121531563521933496) (lf 1080962874132037672)) (node (node (lf 10920940896786378440740) (lf 9150539935839179931724) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 9224362949183415074970) (lf 855775198061248550) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567) (lf 810742495222071340)) (node (node (lf 105015642742935) (lf 8855473106447699329120) (lf 105015642742935) (lf 105015642742935)) (lf 1892455) (lf 9060728872) (lf 9150566944242804670516))))) (node (node (node (node (node (lf 1138821) (lf 8855446060660679245876) (lf 1138821) (lf 1138821)) (node (lf 9076653869361651925142) (lf 9150666047623862812768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 108203214782563847118798886) (lf 98965375156276)) (node (node (lf 12147925139) (lf 9150639002936354357302) (lf 12147925139) (lf 12147925139)) (node (lf 125907571876035) (lf 138000521707546) (lf 125907571876035) (lf 125907571876035)) (lf 131957436268750) (lf 810733703289798684)) (node (node (lf 6936696433977169445004) (lf 1008923970718318656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6107603027) (lf 82472499232790) (lf 6107603027) (lf 6107603027)) (lf 2056381) (lf 918834384642424872)) (node (node (lf 164929764409380) (lf 9150566957436944203852) (lf 164929764409380) (lf 164929764409380)) (node (lf 14832853149) (lf 104465416945726) (lf 14832853149) (lf 14832853149)) (lf 3375437) (lf 8264961094718503436332))) (node (node (node (lf 9463472261) (lf 7896044233139708969014) (lf 9463472261) (lf 9463472261)) (node (lf 136901614297269) (lf 16845471880) (lf 136901614297269) (lf 136901614297269)) (lf 66527500755017) (lf 1116994971498381370)) (node (node (lf 1252047979033059346) (lf 102263037624378) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 6912925769) (lf 138004279853160) (lf 6912925769) (lf 6912925769)) (lf 2023669) (lf 1116978477548437532)) (node (node (lf 8191210140627843104918) (lf 1080989262411497536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295916741) (lf 96768030212132) (lf 14295916741) (lf 14295916741)) (lf 991297) (lf 123151745286184)) (node (node (lf 3959857203) (lf 9150566961834990714964) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195679) (lf 7231952423892539605018) (lf 123710025195679) (lf 123710025195679)) (lf 3539291) (lf 954857687458938924))) (node (node (node (lf 1663115) (lf 1116992771199598646) (lf 1663115) (lf 1663115)) (node (lf 1126004372998078618) (lf 138001863737412) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 136905372803303) (lf 1117010364661170262)) (node (node (lf 1515669) (lf 8634112156672061128762) (lf 1515669) (lf 1515669)) (node (lf 113813212455107) (lf 138004682096682) (lf 113813212455107) (lf 113813212455107)) (lf 2040053) (lf 8855446047466539712540)) (node (node (lf 29140078370853) (lf 9150539933640156676168) (lf 29140078370853) (lf 29140078370853)) (node (lf 1843415) (lf 127555161096296) (lf 1843415) (lf 1843415)) (lf 3440925) (lf 1008922871206674472)) (node (node (lf 1387137825643986964) (lf 8634085150467459645526) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6778806339) (lf 104465416306730) (lf 6778806339) (lf 6778806339)) (lf 3457387) (lf 8855256909476329340980))) (node (node (node (lf 1812127763) (lf 9150548930943806783542) (lf 1812127763) (lf 1812127763)) (node (lf 12819316894) (lf 137998641741844) (lf 12819316894) (lf 12819316894)) (lf 131407411962059) (lf 136348771008632)) (node (node (lf 120409073868947) (lf 954875276826345536) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713566560397) (lf 1130534363252768862) (lf 112713566560397) (lf 112713566560397)) (lf 16712130775) (lf 819754091852234792)) (node (node (lf 1368103) (lf 1026930674659786824) (lf 1368103) (lf 1368103)) (node (lf 52232909840411) (lf 1044957168468295774) (lf 52232909840411) (lf 52232909840411)) (lf 3506485) (lf 1080989262411497512)) (node (node (lf 34638307581975) (lf 1035947769519194202) (lf 34638307581975) (lf 34638307581975)) (lf 13134550210374361710628) (lf 3219847) (lf 900818889976905780)))) (node (node (node (node (lf 1138823) (lf 1026919679543509044) (lf 1138823) (lf 1138823)) (node (lf 1515577) (lf 9150621013826612281444) (lf 1515577) (lf 1515577)) (lf 9076870068535266394278) (lf 837769595577647158)) (node (node (lf 12147990677) (lf 1116992771602710582) (lf 12147990677) (lf 12147990677)) (node (lf 112713432342661) (lf 1130525562596212762) (lf 112713432342661) (lf 112713432342661)) (lf 132507192074417) (lf 8855256896282189807644)) (node (node (lf 8117414155484147122316) (lf 117656200593472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295916691) (lf 84671522488346) (lf 14295916691) (lf 14295916691)) (lf 137455329837244) (lf 1035927976698888232)) (node (node (lf 97318390243469) (lf 9150593979034708475980) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832804045) (lf 1044936278015803448) (lf 14832804045) (lf 14832804045)) (lf 3539277) (lf 918828887084367916))) (node (node (node (lf 10000375941) (lf 8486340043499488362550) (lf 10000375941) (lf 10000375941)) (node (lf 1531963) (lf 137999045165082) (lf 1531963) (lf 1531963)) (lf 62129454227529) (lf 126453166161984)) (node (node (lf 7896026205551422750854) (lf 918836587021303866) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1646665) (lf 137999849701414) (lf 1646665) (lf 1646665)) (lf 2007219) (lf 9150503880653881835548)) (node (node (lf 15100813469) (lf 1117019159478976576) (lf 15100813469) (lf 15100813469)) (node (lf 9003002017000365523092) (lf 91268592255014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371) (lf 131948912050216)) (node (node (lf 12148170915) (lf 8855464092651374805076) (lf 12148170915) (lf 12148170915)) (node (lf 1008928926708973726) (lf 1044936279357980728) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3375461) (lf 1008900882987483180))) (node (node (node (lf 774704907278172292) (lf 9150485880549023481910) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12685058221) (lf 138003608567902) (lf 12685058221) (lf 12685058221)) (lf 132506789388489) (lf 123154363039840)) (node (node (lf 1515657) (lf 1053944575842664506) (lf 1515657) (lf 1515657)) (node (lf 129207314784459) (lf 138003608895582) (lf 129207314784459) (lf 129207314784459)) (lf 2023543) (lf 8634112140179386712092)) (node (node (lf 99517413499043) (lf 963880279876485192) (lf 99517413499043) (lf 99517413499043)) (node (lf 15101239497) (lf 999900281473581112) (lf 15101239497) (lf 15101239497)) (lf 3457321) (lf 1008923970718318632)) (node (node (lf 99517816152213) (lf 1026938371241181270) (lf 99517816152213) (lf 99517816152213)) (node (lf 15369789635) (lf 7231979461982978293816) (lf 15369789635) (lf 15369789635)) (lf 3482023) (lf 954862082686713908))) (node (node (node (lf 14161191059) (lf 9150566945342316298294) (lf 14161191059) (lf 14161191059)) (node (lf 13624713411) (lf 134700913049622) (lf 13624713411) (lf 13624713411)) (lf 137454725906634) (lf 1008892084880736284)) (node (node (lf 8043618171440365453450) (lf 1026932871938015296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713499443340) (lf 84671791693850) (lf 112713499443340) (lf 112713499443340)) (lf 16577650871) (lf 954862082686615592)) (node (node (lf 126455045701766) (lf 1035937873914544200) (lf 126455045701766) (lf 126455045701766)) (node (lf 122610379350227) (lf 90170692042788) (lf 122610379350227) (lf 122610379350227)) (lf 3522871) (lf 1117019159478976552)) (node (node (lf 101717107957927) (lf 1080983765792981082) (lf 101717107957927) (lf 101717107957927)) (lf 128108474425509) (lf 94567328481320) (lf 9150539922645040398388)))) (node (node (node (node (lf 1204363) (lf 1053941277307781172) (lf 1204363) (lf 1204363)) (node (lf 35737953558569) (lf 1117018060370149476) (lf 35737953558569) (lf 35737953558569)) (lf 1108016365720846502) (lf 900822189384204346)) (node (node (lf 14295670933) (lf 963872580610555962) (lf 14295670933) (lf 14295670933)) (node (lf 125907840311429) (lf 16845635626) (lf 125907840311429) (lf 125907840311429)) (lf 16175136944) (lf 900805692213428252)) (node (node (lf 12819112095) (lf 1026943867054456896) (lf 12819112095) (lf 12819112095)) (node (lf 14698569923) (lf 11812470920) (lf 14698569923) (lf 14698569923)) (lf 69826438225983) (lf 981886979388424232)) (node (node (lf 103365905588364) (lf 1026932873683042380) (lf 103365905588364) (lf 103365905588364)) (node (lf 1826911) (lf 7010501419716539875348) (lf 1826911) (lf 1826911)) (lf 3473749) (lf 1026915279751872556))) (node (node (node (lf 13221666949) (lf 918834384642506806) (lf 13221666949) (lf 13221666949)) (node (lf 1414164371814629402) (lf 137999716253732) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 57731139051561) (lf 9060728896)) (node (node (lf 10805764233) (lf 9150548933142830039098) (lf 10805764233) (lf 10805764233)) (node (lf 15638012101) (lf 1130525563401519142) (lf 15638012101) (lf 15638012101)) (lf 2023603) (lf 8855401011470265925660)) (node (node (lf 2885984291) (lf 128651317035072) (lf 2885984291) (lf 2885984291)) (node (lf 14967038163) (lf 909818393321357350) (lf 14967038163) (lf 14967038163)) (lf 3178773) (lf 1026930672914726952)) (node (node (lf 12282388627) (lf 1035944470984310868) (lf 12282388627) (lf 12282388627)) (node (lf 794719) (lf 8560118002699601379364) (lf 794719) (lf 794719)) (lf 3506533) (lf 1035922480751755308))) (node (node (node (lf 7527046286980775231620) (lf 8855355989767643299894) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564735) (lf 16845635724) (lf 1564735) (lf 1564735)) (lf 1117024664621465800) (lf 125353654730852)) (node (node (lf 1270046982634954770) (lf 918844280247222336) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8634004080183119200394) (lf 1103509464403476536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121147447) (lf 9150638988642703196188)) (node (node (lf 125905692565637) (lf 981894678385999944) (lf 125905692565637) (lf 125905692565637)) (node (lf 1745097) (lf 999903580008464446) (lf 1745097) (lf 1745097)) (lf 3375405) (lf 119855223881768)) (node (node (lf 9002857885867424759956) (lf 1117010363788755030) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15504007331) (lf 8781695136252470034526) (lf 15504007331) (lf 15504007331)) (lf 3506547) (lf 1026919677798383668))) (node (node (node (lf 12013756563) (lf 8855446061760190873654) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 1130504671606538262) (lf 15235375299) (lf 15235375299)) (lf 69826572574823) (lf 6641602571436743295004)) (node (node (lf 156132597514260) (lf 963886874261880896) (lf 156132597514260) (lf 156132597514260)) (node (lf 14966972619) (lf 101164466110520) (lf 14966972619) (lf 14966972619)) (lf 1693419988264484920) (lf 1026919677798285352)) (node (node (lf 57727112241189) (lf 9150666034429723279432) (lf 57727112241189) (lf 57727112241189)) (node (lf 9224371956933029675210) (lf 855774098549620772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473723) (lf 1117024657037197352)) (node (node (lf 105015642841255) (lf 8855464099248444571744) (lf 105015642841255) (lf 105015642841255)) (lf 1099005867797004452) (lf 125353654517800) (lf 9150548929844295155764)))) (node (node (node (node (lf 1597587) (lf 837769590544482358) (lf 1597587) (lf 1597587)) (node (lf 66524816023605) (lf 9150666053121420951658) (lf 66524816023605) (lf 66524816023605)) (lf 57731273498697) (lf 981886982677020730)) (node (node (lf 7822230220957683957892) (lf 1035930175722225722) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8412634141899923931268) (lf 138001461280830) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 811091) (lf 1026906483658850332)) (node (node (lf 14966579355) (lf 1117015860944044096) (lf 14966579355) (lf 14966579355)) (node (lf 186922681647172) (lf 122056529215582) (lf 186922681647172) (lf 186922681647172)) (lf 1040481) (lf 112155286831144)) (node (node (lf 16107577516) (lf 1053954471447314508) (lf 16107577516) (lf 16107577516)) (node (lf 69825364451415) (lf 7453367392674450538516) (lf 69825364451415) (lf 69825364451415)) (lf 3391835) (lf 900814491930394668))) (node (node (node (lf 1368199) (lf 1008906378532094006) (lf 1368199) (lf 1368199)) (node (lf 1126004373065261234) (lf 16845766792) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 66527500509225) (lf 109960223506504)) (node (node (lf 10805747849) (lf 9150566947541339553850) (lf 10805747849) (lf 10805747849)) (node (lf 127556839309448) (lf 138001057775658) (lf 127556839309448) (lf 127556839309448)) (lf 1859795) (lf 981870489130188828)) (node (node (lf 12013854883) (lf 8265060189303468556360) (lf 12013854883) (lf 12013854883)) (node (lf 16711868629) (lf 122054918258730) (lf 16711868629) (lf 16711868629)) (lf 3227927) (lf 109959619084328)) (node (node (lf 31339638464533) (lf 9150566962934502342742) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709958095008) (lf 7010591501604692099110) (lf 123709958095008) (lf 123709958095008)) (lf 3539303) (lf 819754092523339828))) (node (node (node (lf 1695879) (lf 954863185017077814) (lf 1695879) (lf 1695879)) (node (lf 69823216705591) (lf 138002266423370) (lf 69823216705591) (lf 69823216705591)) (lf 1630363545429098570) (lf 126453166358630)) (node (node (lf 120407060603027) (lf 1026930672914726976) (lf 120407060603027) (lf 120407060603027)) (node (lf 1679437) (lf 1130531062570352702) (lf 1679437) (lf 1679437)) (lf 7986798679) (lf 94562295316520)) (node (node (lf 1026915284114751620) (lf 8486529204579442917448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 2040033) (lf 999906878543347780) (lf 2040033) (lf 2040033)) (lf 3375413) (lf 1080987063388209192)) (node (node (lf 1499191) (lf 1008926171754922074) (lf 1499191) (lf 1499191)) (lf 57731139264581) (lf 3449251) (lf 1116991671687970868))) (node (node (node (lf 46732801187861) (lf 1026920779055136822) (lf 46732801187861) (lf 46732801187861)) (node (lf 55530505183301) (lf 1130534358420930582) (lf 55530505183301) (lf 55530505183301)) (lf 132507192090831) (lf 774704906270769180)) (node (node (lf 103914386186381) (lf 1053958868151468096) (lf 103914386186381) (lf 103914386186381)) (node (lf 7583932489) (lf 127552745177192) (lf 7583932489) (lf 7583932489)) (lf 2056427) (lf 1116991671687872552)) (node (node (lf 1333122668064743460) (lf 954875279644983372) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 9224371956382669815962) (lf 909818393589792806) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211591) (lf 8264952087519248678956)) (node (node (lf 135802505322647) (lf 9150621011627589025888) (lf 135802505322647) (lf 135802505322647)) (lf 7047274595) (lf 9329164328) (lf 981883683269722164))))) (node (node (node (node (node (lf 1204357) (lf 9150593965840568942644) (lf 1204357) (lf 1204357)) (node (lf 9076626847213796245654) (lf 1080987064327864416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 128108608643239) (lf 1026919680415924276)) (node (node (lf 14295408787) (lf 1053942376819408950) (lf 14295408787) (lf 14295408787)) (node (lf 125907840311491) (lf 1130504671874973722) (lf 125907840311491) (lf 125907840311491)) (lf 131957436235982) (lf 7896026204447548293148)) (node (node (lf 8117288054694580748428) (lf 1026938369496236096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6107619411) (lf 828744803935518742) (lf 6107619411) (lf 6107619411)) (lf 2007261) (lf 963870381587218472)) (node (node (lf 164929764409380) (lf 8412724216084984234060) (lf 164929764409380) (lf 164929764409380)) (node (lf 15101305045) (lf 855785093665898552) (lf 15101305045) (lf 15101305045)) (lf 3440973) (lf 9150404810258172526636))) (node (node (node (lf 10000343173) (lf 8043618185729653817398) (lf 10000343173) (lf 10000343173)) (node (lf 16711622839) (lf 134700107628564) (lf 16711622839) (lf 16711622839)) (lf 66527500754985) (lf 102263910547514)) (node (node (lf 12282159251) (lf 9150485882748046737466) (lf 12282159251) (lf 12282159251)) (node (lf 179227241021506) (lf 138004682506350) (lf 179227241021506) (lf 179227241021506)) (lf 2056437) (lf 85770363207708)) (node (node (lf 10805829789) (lf 1117018059967332416) (lf 10805829789) (lf 10805829789)) (node (lf 117112149942421) (lf 828752500516913188) (lf 117112149942421) (lf 117112149942421)) (lf 925793) (lf 125351036977192)) (node (node (lf 3959873587) (lf 981901275455766612) (lf 3959873587) (lf 3959873587)) (node (lf 122610245099679) (lf 828753601639153702) (lf 122610245099679) (lf 122610245099679)) (lf 3277151) (lf 963864886713696300))) (node (node (node (lf 112710479093893) (lf 100064014368822) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685107381) (lf 134703731507274) (lf 12685107381) (lf 12685107381)) (lf 132506789404873) (lf 117657073336406)) (node (node (lf 12416458889) (lf 9150620990736868098106) (lf 12416458889) (lf 12416458889)) (node (lf 120410416455883) (lf 134702523875384) (lf 120410416455883) (lf 120410416455883)) (lf 2007269) (lf 1008892086894460956)) (node (node (lf 55528357437477) (lf 954873080621727816) (lf 55528357437477) (lf 55528357437477)) (node (lf 16711868617) (lf 855785093397463096) (lf 16711868617) (lf 16711868617)) (lf 3490077) (lf 1117009263874179112)) (node (node (lf 1387139475112755220) (lf 8855446079352376918102) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 7181492323) (lf 855785096081817656) (lf 7181492323) (lf 7181492323)) (lf 3506539) (lf 9150404814656219037748))) (node (node (node (lf 5570224147) (lf 963870384271835190) (lf 5570224147) (lf 5570224147)) (node (lf 12819284126) (lf 1130507970007253012) (lf 12819284126) (lf 12819284126)) (lf 1126030764498763978) (lf 774704900767809564)) (node (node (lf 6862900449933387776138) (lf 963882476215304256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 121509793849485) (lf 1103512766159634536) (lf 121509793849485) (lf 121509793849485)) (lf 16712130743) (lf 98960341893160)) (node (node (lf 56628540153895) (lf 8634112164368642523208) (lf 56628540153895) (lf 56628540153895)) (node (lf 1558297154224275530) (lf 1071984263790706792) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522869) (lf 1117018059967332392)) (node (node (lf 93696104730989123407855654) (lf 9150639022727563657306) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1603336999258325028) (lf 3416479) (lf 9150503893848021368884)))) (node (node (node (node (lf 1204359) (lf 8855473082258443518004) (lf 1204359) (lf 1204359)) (node (lf 35737953558581) (lf 1035953267077333092) (lf 35737953558581) (lf 35737953558581)) (lf 1071984270166999206) (lf 1035927979182309430)) (node (node (lf 14295474325) (lf 900822184887844922) (lf 14295474325) (lf 14295474325)) (node (lf 125908377215173) (lf 1130534358689366042) (lf 125908377215173) (lf 125908377215173)) (lf 16175186152) (lf 9150404801462079504412)) (node (node (lf 8117414157133615890572) (lf 1008926169741606976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14698602707) (lf 909811796251590682) (lf 14698602707) (lf 14698602707)) (lf 8523735135) (lf 1116992771199516712)) (node (node (lf 103915728511117) (lf 1008918475173527628) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832803997) (lf 882809989965054014) (lf 14832803997) (lf 14832803997)) (lf 3375445) (lf 954857684640202796))) (node (node (node (lf 11074117765) (lf 8633913996089433210934) (lf 11074117765) (lf 11074117765)) (node (lf 34638576050203) (lf 16442982536) (lf 34638576050203) (lf 34638576050203)) (lf 62129454227497) (lf 128652189450304)) (node (node (lf 10805764245) (lf 9150539925943575281722) (lf 10805764245) (lf 10805764245)) (node (lf 598085) (lf 1130504672680280102) (lf 598085) (lf 598085)) (lf 2056439) (lf 918820094346887196)) (node (node (lf 123156108132508) (lf 126452293746752) (lf 123156108132508) (lf 123156108132508)) (node (lf 1761367) (lf 96768164429862) (lf 1761367) (lf 1761367)) (lf 3195139) (lf 136347495432232)) (node (node (lf 12148170899) (lf 9150611997831264501844) (lf 12148170899) (lf 12148170899)) (node (lf 1008928926708908190) (lf 828752495148089380) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391845) (lf 9150611975841031946284))) (node (node (node (lf 918820095354028164) (lf 900819989488533558) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12685058205) (lf 134705744773224) (lf 12685058205) (lf 12685058205)) (lf 136905372803273) (lf 123154631475296)) (node (node (lf 828750302433935496) (lf 9150666026733141884986) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 129207314800843) (lf 138004682637422) (lf 129207314800843) (lf 129207314800843)) (lf 8523817079) (lf 8855473069064303984668)) (node (node (lf 125905692565667) (lf 8265123239698251857992) (lf 125905692565667) (lf 125905692565667)) (node (lf 16711950549) (lf 1044936277747367992) (lf 16711950549) (lf 16711950549)) (lf 3522857) (lf 1117010363385823272)) (node (node (lf 103916265447573) (lf 9150621006130030886998) (lf 103916265447573) (lf 103916265447573)) (node (lf 15369789603) (lf 8560145035292481929272) (lf 15369789603) (lf 15369789603)) (lf 3359091) (lf 963869282075672628))) (node (node (node (lf 10403111059) (lf 981884782781349942) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 137999447932950) (lf 14161584323) (lf 14161584323)) (lf 1957999) (lf 1026906483658653724)) (node (node (lf 8043618172539877081226) (lf 1035940071326974016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 120960038027404) (lf 10738565256) (lf 120960038027404) (lf 120960038027404)) (lf 1117028512710705334) (lf 963869282075574312)) (node (node (lf 1035927981061849222) (lf 8855491107652069310536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510733373595) (lf 101165808320568) (lf 121510733373595) (lf 121510733373595)) (lf 3359035) (lf 126452293746728)) (node (node (lf 105015777091751) (lf 1117012562812010586) (lf 105015777091751) (lf 105015777091751)) (lf 125909316706469) (lf 98965375057960) (lf 954862085505450036)))) (node (node (node (node (lf 1335435) (lf 9150666023434607001652) (lf 1335435) (lf 1335435)) (node (lf 66524816023607) (lf 9150639029324633423974) (lf 66524816023607) (lf 66524816023607)) (lf 1908841) (lf 918836587893719098)) (node (node (lf 99516339626117) (lf 981886979388473402) (lf 99516339626117) (lf 99516339626117)) (node (lf 125908377182341) (lf 16845766816) (lf 125908377182341) (lf 125908377182341)) (lf 974947) (lf 918820090991345692)) (node (node (lf 14966595743) (lf 1035951066443415616) (lf 14966595743) (lf 14966595743)) (node (lf 14698569875) (lf 101165808287800) (lf 14698569875) (lf 14698569875)) (lf 14093884494345342271550) (lf 1116994970222805032)) (node (node (lf 103365704188044) (lf 8855473095452583051340) (lf 103365704188044) (lf 103365704188044)) (node (lf 53332690034775) (lf 7231862348601457147924) (lf 53332690034775) (lf 53332690034775)) (lf 3490133) (lf 1035922479140831276))) (node (node (node (lf 13221798021) (lf 954863182198341686) (lf 13221798021) (lf 13221798021)) (node (lf 1414162721943142426) (lf 137999850471462) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66528037642313) (lf 9329164352)) (node (node (lf 1319063) (lf 963872583295090746) (lf 1319063) (lf 1319063)) (node (lf 13490495625) (lf 1103509463195516966) (lf 13490495625) (lf 13490495625)) (lf 2056419) (lf 9150548916650155622428)) (node (node (lf 11208532131) (lf 1117024657037197376) (lf 11208532131) (lf 11208532131)) (node (lf 16577716439) (lf 1044926382142717990) (lf 16577716439) (lf 16577716439)) (lf 3195157) (lf 1035937872303685672)) (node (node (lf 12550824099) (lf 1053958869493825620) (lf 12550824099) (lf 12550824099)) (node (lf 15101321437) (lf 7231979450987862016036) (lf 15101321437) (lf 15101321437)) (lf 3539301) (lf 9150638997438796218412))) (node (node (node (lf 1302667) (lf 9150503894947532996662) (lf 1302667) (lf 1302667)) (node (lf 35738356244535) (lf 134701181403172) (lf 35738356244535) (lf 35738356244535)) (lf 1117024664621449416) (lf 1053968765970890854)) (node (node (lf 1270064576834265106) (lf 954873077803057216) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8634058124478226456714) (lf 1130534360702631992) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8523800679) (lf 1053928083168247836)) (node (node (lf 125906229436549) (lf 8486511190180933402696) (lf 125906229436549) (lf 125906229436549)) (node (lf 2040021) (lf 1044939576282251326) (lf 2040021) (lf 2040021)) (lf 3440941) (lf 1026943867054456872)) (node (node (lf 9002839869819446395028) (lf 8486511200076538052698) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15772442819) (lf 3252619) (lf 1035926877187342388))) (node (node (node (lf 14161240211) (lf 9150593966940080570422) (lf 14161240211) (lf 14161240211)) (node (lf 1017928978064244931) (lf 1130507970141470742) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 69826438324327) (lf 774704902110019612)) (node (node (lf 19059154964) (lf 1008922871206674496) (lf 19059154964) (lf 19059154964)) (node (lf 16040714443) (lf 104463000993854) (lf 16040714443) (lf 16040714443)) (lf 16712130745) (lf 1035926877187244072)) (node (node (lf 57728185999399) (lf 1080973870188331080) (lf 57728185999399) (lf 57728185999399)) (node (lf 9224371956933029675162) (lf 882795696313892900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506491) (lf 131949851967528)) (node (node (lf 105015642841239) (lf 9150612004428334268512) (lf 105015642841239) (lf 105015642841239)) (lf 1099004218327990436) (lf 126453166161960) (lf 963869284760207412)))) (node (node (node (node (lf 1597603) (lf 7379535399074901999670) (lf 1597603) (lf 1597603)) (node (lf 66524279119913) (lf 1080992561886003306) (lf 66524279119913) (lf 66524279119913)) (lf 57731273498665) (lf 1026922978950807610)) (node (node (lf 1237015) (lf 1053944574500143162) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 138002266587210) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 811059) (lf 1035913683047809052)) (node (node (lf 12819095703) (lf 123153758814272) (lf 12819095703) (lf 12819095703)) (node (lf 186922681647124) (lf 127554087354472) (lf 186922681647124) (lf 186922681647124)) (lf 1040449) (lf 116553870213160)) (node (node (lf 1966257) (lf 1117004866230616140) (lf 1966257) (lf 1966257)) (node (lf 1576329145188302934) (lf 8191237155624174780436) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 3440987) (lf 8265060173910305767468))) (node (node (node (lf 109960357789828) (lf 1026920777310011446) (lf 109960357789828) (lf 109960357789828)) (node (lf 9224227824150620029082) (lf 134702523547704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 132506789404901) (lf 1117004867103031372)) (node (node (lf 1319061) (lf 981886981804605498) (lf 1319061) (lf 1319061)) (node (lf 1663051) (lf 138001460477994) (lf 1663051) (lf 1663051)) (lf 1859763) (lf 8412724189696705167388)) (node (node (lf 15235080355) (lf 8633995070778330677320) (lf 15235080355) (lf 15235080355)) (node (lf 1761493) (lf 127552476479530) (lf 1761493) (lf 1761493)) (lf 3277079) (lf 1008918473160097832)) (node (node (lf 1387139475112869924) (lf 981902374967394390) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1859683) (lf 8560145025396877279270) (lf 1859683) (lf 1859683)) (lf 3359083) (lf 8043600170231632674868))) (node (node (node (lf 1695903) (lf 8043744286519220420662) (lf 1695903) (lf 1695903)) (node (lf 1432213955031851062) (lf 138003608600670) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 1630363545429098538) (lf 1117021359777448042)) (node (node (lf 120409073885339) (lf 1053952271081603136) (lf 120409073885339) (lf 120409073885339)) (node (lf 5167996997) (lf 1130534361105285182) (lf 5167996997) (lf 5167996997)) (lf 7986798647) (lf 1008900880973791272)) (node (node (lf 1026919682161262724) (lf 8634103157169387765832) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 2040009) (lf 1044942874817134660) (lf 2040009) (lf 2040009)) (lf 3391797) (lf 1117015860944044072)) (node (node (lf 34638441930791) (lf 1026940570264436826) (lf 34638441930791) (lf 34638441930791)) (lf 57731139018789) (lf 3473785) (lf 98964502741044))) (node (node (node (lf 10182836931262867980292) (lf 8634112154473037873206) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55531042054213) (lf 137999447965722) (lf 55531042054213) (lf 55531042054213)) (lf 132507192058063) (lf 810733699129049116)) (node (node (lf 121506572230797) (lf 1117009263874179136) (lf 121506572230797) (lf 121506572230797)) (node (lf 7584096329) (lf 87970863448084) (lf 7584096329) (lf 7584096329)) (lf 2056411) (lf 98964502642728)) (node (node (lf 58827831877675) (lf 8265105227498765598796) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101305051) (lf 999890386137366566) (lf 15101305051) (lf 15101305051)) (lf 3227975) (lf 9150395803058917769260)) (node (node (lf 135801968320663) (lf 1035951068054077536) (lf 135801968320663) (lf 135801968320663)) (lf 7449944167) (lf 1026915282369413164) (lf 8412724202890844700724))))))
set_option maxRecDepth 524288 in
private def p22039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c1178511191902c62578a4d096e329c647841509fa14046548ab115be100c22d89e1118a034c05886cc99532a3c55348b991722a9a64ec45b1921323e25b84af09fa140451b8a431492294c117845b191d293663c8ca9149a02d45164a4d85f232a46558c9d016a2932655c0b5149132766548ca7016a0d9427f8501193a290a654ca7f18f2329c17c8a9d153e2a841b284ff0a023272644cac5096e12bc20a8c9f1911329e05c8a389943328453e4ca595962aec22d8ace99470ee41d74ca188b629ca64fcac508062ab24f0cab115be13fc25b84af09fa105420189e09907150c2be4c7398e6320a45fc22f03ca209a2dcc5d10b7122e627f8501045e145445f48b389fe140445f88b9073622ca64ec22f0a2622fa2c1c5e50b050b5e02282d699370ebc1a283b2993313fc27e82db808a0b6a64bc1e5192b116c4174c9385f231e2648cab515ca12dc25784fd0a02323e20a8c4b8806231256fcc4b15bd323657184b7095e140420a8c5d11912a3e11784fd0a023232541ca83151d323622d85111199322e56d812114ed322627f8abf158214541b289e4990f08bc5394c8580be31e627e8485091212dc2578c788bcf116c55f45d18bce1744251470184b21c02639c4ff0a0231cc12b825b117d320e27f85011076244c12e889698fb2afc0f08abc95a72b640f08ad298f312342084aa5954a12345534c7389fe14044378259104d31be19980a298b731cc44f4c4f891a120a60dc48d033d2fbe55d822f1591298e09b8c4e943f01940504181845e0602498c501189921ae0888c2d001e006c0b18043097612bc623820b02da0184435819e91fb30b4034810e90d711fc2474815902a147c3ec45718bce15c23f9c7f314c6030c51647f9831a066a3f9c7f3019629fa3f9c07b0ade31f4282850309fa2a1c3f9821b043e1fe408489330d420d5c03e88fc90c701040c68c5a8ff312ec25780b7188e08123f9c07b0976141425381d509fa1fcc409851910291fce27f84fd0ff220541a5835d0fe60ea41ce8a8c90070964632454d8b9a1532317c007004a043c076456f8ade31cc63c456f89fa14042b78bef0a3e227a2b7c4fd0ade210c2b784fd0a02069c431886b0286098c317820d1006306c3ec48038c5e13f41148c6e8c5f2a2427e862f0a0a129c27f84bb0a022b44401893103a921ae2b78505094e12ec43581d909fe13f428082630c5e2a24498c085011a03b2435c8630ade31f425384b709fa140440182630fb22b44555822b0292248c1fa844b0a3624c2401cc7d09fa0864108881306ba1474401459d8bce1672431c56f09fa24d22b7cc7d094e12dc27e850104c6218c568886b034e08d42b785eb0aba149464182290a3e20540df8143029228441fa844b143d320e27e8c818a3e288263ac52b140521ae27e8c7490c7140413184ff09fa088410a8885110e21ac1a5835d10c60ea41ce8ada98fb13f463e877298ff2a240b18a7698fb147c39545918bce16423adc51d0eb531ee0d281c098ef069411a4c7389fa140463b8c7317dd31e627e8501113e31de27e8c7704ae097449a4c7789fa221c12c884298eb147c4434a1f8a52287a639c25b105d31c60d281be98df14644994c6d8a4a28820b1c11902c503ee02184ff0a0201a407d80ec9517069c12e823495072a0c22d8a8a875b0eb45164c6b89fa0be424a848498d301a46214c67818a0422632c1a5183530ce61987b8983706fc60d823498c717ac2b74c619266146449a4c5f818e28e262ec403156530f62518c3d0b59316e017804c98b317942a84c578082009402640b18a0a140c05a80b098ab14142818025004e0432629c2f50765314613583330555058e0218162989f00f40f7816a989b046c1324c4981f231222a1c5e50a85312e6238aa6816302c40844c498a0213fc075c04301d5311e2808c45822a0992621c11b185931061118c288a6f179429b4c3d8bd6173a5ffc04517fd17062f385c082c7140427f8c3c82b7056c0048162987f14041324c3d80de03ba61dc03d187304dc0b54c37807a04dc0b64c358a3230ce292879a9863002c617c01f02b130b628084ff1857010c0774c298a02098a2b6c50109fa122402f82648a6314c42b64c1b983615ba09ec13d027e130a613c0ab040d157e2f3855e984b132c0d481d49847048c1324c218276008260fc24b011a307a2b4c5eb0ad1307e26281ab0452075260ec44f091d306e2f5855c98330c1418f4c17870614322e9c5d30945166e2a285938bba164a299c5330b360d9a2bbc5a30b5615da60ac58f182717ac2cd4c1186d2128c2cf85dd0ba5090628082408ac317742b04c0f87060b341754c0d89b6096c0f34c0b86060c72604c007003a0a6a603c1391809090e28082490485301628082428a7f172429f4c03848e06ac0e94c0180b20174010413b827204ec2614bff85ea0b6a5fec48f17f70be40304bf987120bba5fbc01d04de09c404e81cd09852fd61c482f297e7016c0974bf18f3609244524bef89fa14044664bed807200fa5f5c03917d30ae401f4be7810a053401043ad94920d9452643a9875a017c1d4415782ae05440104be587222f8e128850c97c30e442864bdf8bb616be2f385ae97bb0e2428645e985820daa186c5eb0bd10c2e185830d00412f6e0d3825704652f661cb830706cd2f5e0b3821502f5) (q (ReplayFast.packedGroup 6 0xfe007850104c6140400784af097600fc10380b1823e099201fc00f188e02d2007c0bd159602f456480b102c603ec01f8111097612bc102811309fe140402180ef001e077a089c0b101a212ec257816301f608142b7803f02223124281811305de04d201fca9d016202f407d8a3d007e105401c80d1097612bc0b182050ade1414021850309fe14040f181e101da05ac09b819300a214e20f0c03903bf006c0b5403f8162105401c8503007e0adc17540fb817a033451e40bd817a00f4058804309fe140407d8111189203bc00d800702d605b4435819f0c26289207dc0bd007a02c40b180d10a0a129c25d84af03be31fc5218415007e145456882050336067c61c816b02e2065c3098aab03a6006c07d8add185a299c0bc811d069206f456d83330ddd077e05e803d0162058c021850509fe12ec2578501016a08140cd8c3902d6065c00d80ed00962a7c068856f026a077c0f08a9a83bf058c53740c1803a0a8205ec0b1017a04446248163097612bc1058a5902223124068856f02c6030408980d10ade140c1778a5d026b04d463941138226077a060c0c718e6140c51b8a491456079416082ef018102f605e8a9c8a73030c0874515819a290a0f1c1e318e5105601380430a0a140c27f85010c5d0a9e226848e83c70b045378113018102f60588163097612bc1058a31007203442b785050a0602f405a819b18e6065c012803f056e0bac5378113153e04d616080c0822707840f28aae8183078c41a40bd8ff2295205ac0cd146102c60588415145902c605880c10192290a058c0bd018202c425d84af026a031c05a8205022600f425d84af040a31cc0b8840918d62b2c1b28acc826b28f405ec0c1016200f425d84af026a02f4153819b030602d4063820502d604c40c085530bae14f429c851514f22b4c50f453995ae29f40f08a1e854f29245478a52817b03040588505094e13fc25d84af0a0228e41538aa9016a29cc06380bd00ca31f450f8abd03a608145328539004606f42f187bb0f7e14d4069807e854f031c1534135818204d40648a48826b02c40608827019204d2153c03d097612bc61c80b5040904d6512826b105e2944159822f094e13fc25b84fd0a02066c3fc8183146a0fd409a81810aa6175c2bf82a707f6122417c83ad0e2a107c45d482f89fa102462748278182032451c47f393ba147c48746cd814e01e22a8c13702b9030654b8a9d153e03046548a9481832a7454f84fd01820be424483fb090a11bc0cd8183152a2a9413582b314aa0a9c3fc857d1526179409a85510301030654e8a9f01822a8445c8a948183129c27f84af0a0228c40cf848d019a13ec54a8aa1153608bc1b288bd112e088438a40b1818202c454240c18162030456445e7807200a401f41e383c6096442c451589fa14041178a70822713f42808ca517de316a060c0b1159602c406081128a231474353411395762a3c56740c181622b2c27e851500be1214244805b0162030408981170a222aec36688be8a2314442f388be8d9b009424a8613888e00fa28ac0b10a2a2b2a288cac306ca317c2884515816228f427f80c10a2a0be465145158a2a2b322f3ca5f0a2b0d940638511897612bc1018c7281832a5c058c0b1018232143f94415819229fa0f1c4ff09fa1404417882705822082060c0b100be31e42888ad915be179c28a8a77097612bc1058ab100be31e456f8403148612dc20a85050a0613f428089e1118a21fc1b280d303c62b6c3668ad1022e0304084451580be31e456f809f19160d942f389e08a2312bc058805f18f212dc20a84bb0a0214445598ae318ba14541058a7903ca20b44418259108114560898a9e8a2302c402f8c79095e12dc20a84bb0a2a082c3098117154e144442f8a8f1559217e0f28c8714d5144627e85010a2208bc64a46138a2a02c402f8c791166184a28ac0b100be31e408981210a2a184e6448ac28163217c30984bb095e02c410584b709fa10544668a4315b22ac456f8a770806116c43f81e3019a2b42466c4af0c2612dc20a885f0fe612ec058820b0a0208bc4668ab314f22b8c62e81e51059233642f86130fe612ec25780b1041622cc46684ff1935233611788cd09fe140453a8a4d104d29d625784b7082a13f42808a6b157229c622d8c5a94d713f428081e514fa32846254a4d80ba12bc25b84150a0613f4280882f105a116c1608ab91042100417782eb15d200945f448cd89fa140451b8a2b192e294a459c22f097612bc1058c7306ca3274572485f8c2612ec25780b104162afc5568a7303ca144656284b7095e105464f85111105184e25d84af0162082c3098a89150229ac0f284af0972324c19d8a8d0666144c43346138162217c466460d845e1834313825b0c25217e25d84af041613fc25c8c7919260cec45f88b315b22ac456d8a7706660d9442f874b02ce26ec23f819e9167324c11780c91165077e53881df14e922ce25c84af0676140c1de88b3149a2a7a459c4ff0a02209c4598ab503ca29ea526c365154122fe25d84af041613fc2808a371456290c1d688be919b12ec257820b157e2b045568a7303ca29cc27f84af0972324c19d8ac306660d9442f40b1949a02c43f94515845e13f42808a8308b6233428a8c9095072b9445cc36511711fce54187f2816329346538c8f016a329c52680b115b2) (ReplayFast.packedGroup 6 0x332e0098003070e332a66bc4bd04792c6e01c82af16352d7e15982af16bd2d0e1578b4299ab0abc5a44b0387920df257fcb03018a2bfa2ebc5d70335334e065810e97b705fc5ed4cd18b3215640e34b0380722c0c05f8b16999f071c666cae907d1332e1c4829a9993004c00184c9098e0a7a663c05d007a00e40098c99007f00fc5244cc586a20a6a57fc0391606032c57f4cad87920fd2209c4cb1959103e20984b1081d15fe00980030afd330e1f8818d02b9330616681e2997f012c1794cbd829231c265dc03919730acc5a74cb785662c7a658c24b196132d61e083e096cb0acc5b24bd58a7a302a54acc5b15292f0e0d1814907822a5426f8c3c97832f545e083ff17852f56200840317a9193665a864d0a5618d265ac51d0a3e18a2659c4e703c12a5e1288a9699630e1406f8108995f091c2864cad849e2f82655c3850a1932a65698c7a994f00f4652c3c90821328e0d88ca1849208fa64fc2e5193b09b41694c9b877204ba64bc13d02d532561258be081af0d9406b40a580ca0292643c2750985119617b846504ea0b52094c129190d324e29685a0992311b42ae4c8f857e11721eec55d0ab210542f083dd09e930460d380d31821323627684c2991709fc19185950b32128c2ac83e7093e070a644c27f15af0f0c1f044998932126c56b4c8787160ef254dc2231535321613e843107c1191e1e486468a7314e42da4a7b87ea0df401b8a7a94ff0f0c53f845c98ff06bc04581d898fb0944025819498f30a1414880208183001c0604c73828e0622635c03100a916c602285b098bf196c21185f898bb0f0c1f18c5b94f216da627c07b0385312e271844903c131260208c3982a6065a30ecad10c39191e221837c8c87051c1f446418c82190c1cc86469807138c0f04bfb802e05aa5fbc38915c52fbe1408beb88ce2fa629e831c97cf0e441774ac5958a15925b4c3e315d3128c2b14ae583460702303c05900ae01140218ac307620de22fac607028a052c2fa46078bde051c3034ae3808a01041774adf828e2b761e183e28c9f148c28c864e95b70f0c0bf845e95b30b041b34ad1808a010c1c08ad095af0c7c0e08ad38ab21662568c30906f52b3e319851f0cc915d62968574959b128c1f04acb828e2a52564c5710ad52b1629e831e95870114021830f06f52b0629285190c6d2afe319852b0c952af60188050957704540304ab9822e0182557c521155d2ad65588ab50a36147c49b4ab5944614a449d4ab39372147c47f4ab18a421464557c5251271287e1878a1e955b0f0c1f34aab80c22aa60218c04954f0b7c5b44aa5806e0082550c3d3153f13ac2614a9d823201bc0564a9b8352093c0ea4a978722012c0874a9587820f8a549c303063d2a3e2d783e2951b02340ea4a89870e1432542c4e708960782541c30f06ed2a0603480e694ff0f842ad85c2854713fc28642998532002c1514a7d80620b9453dc26d053529e62ac81be94ef12fc1224a7588960df2539c1ab180929c62c885af07c2127418e4a6f861208f2535c15303b1299e226837c815702ac276833a94cb164c18e4a5f897a0fd41be803704de0a6a52ec1a903ad2966236855494ab0a4c1224a4d8796078a51ac383059a0dd2515c385143f037c1bb49e1879e0082466c3cf079a0082462c2490a1904a60948060917f14bc07ac07d01e922ee1e583f491730f0c23148b3860a0daa44bc00702b121fe28582ea90d70e0c1bd45b98b72101242fc031009d20be16b82db04da2fd2413c3d103c51eee1c5810e8e2b046403780e680eb01d40d580e68c5f00ac5f54613861e0dfc1d083748bd70ce405645e581ce03ac03b83748bc700a415d8bec820f0f6408345dd871e14322ebc18f0a1917561c482ea8ba709c414d45cf8ace17362cf83668b970c141b345c98352074a2e2c3cb06f916ee1328267049616ea06ac22f01a916fe13385bb836230122d9c12317f516c61e883f28b5711f403045a9806e0a6a0fec1fd03ee130a2d3c3cb07e5168e262850c88f3301c0ac420983060822235c46b08f1165e20a855c8b1700bc0c88589820201322bfc3f1053d09c6138826f09850826078804c8403080425a82088af700d45fb456f81222f9a2b3c5dd0ba5156e2ee85b087f3178c1fc45598af6159a2a9c57b0ab5153e2bd854e8a9315ec2a445478b56168a29ec5ab0b2d14e62d5858a8a5f16ac2a3452d8b9a171228ac5cd0b7513ee2e68588894717342d944158bd61052236c5eb0b7d11ae2d485ca88d317242d340018bca0002233c5d5094510562e784a2800314bc00043f98a5a0002169c04505a50156020805480a3010402843f5898e0fd20ebc4cb03ad076626581d882d700f40b542d5808a0b5216cc04505b10fde27e846882df00f40b7416d807a05b20b8c03d02e108fe280823e86ef13fc1bb43f389fa11b21bcc4ff06f10dee27f837a86eb13fc1ba40ad807602b2027c041009d0136020804c80a70104029437d898e0fca196c4c707f1091626383f6847b132419641e589fa11aa0f1c4fd08cd075626581d483b7132c0ed41d38996074a0f0c4c509f5077e280824482c7140411e40e9808603a2073c04301cd03b602180ec826b13fc1be403f857e00fa089c4cb1805041e1eb8020820b31c407dc1870ac603be2e68558817b041c2858104816b0ebc1d8830f06f5))) (q (ReplayFast.packedGroup 6 0xb842c385850ab611b46c847e98fd2147c3e54d938faa147c4064cf18a4633c26c8c3e11b1f35fc22e49b78a3226da361c51d0d853636365851d0d7d262e4c5851d133936262ac81c48f3f362c28e88531b121e7a6c5c7a310b236260a581a30389361617b80609acf261c28e89949abf066c68f453784ea09b429b4c07848a0fd4226829a94eb09242808d5f180e359c2d1836f0482301425f81b70362099c02f82d5001609b4027819714ea057a6b3ccf91abe31846038d6699e7148c6794d679a9a351c6b384c71b0a01f46c3cd731a4714946914d859b0e35c46c4851f124e0a046c281490e5d362650a82811b0a05243bc4d878a4a146447989290502360c6c2cb4d1b0316d42db85590a7a36040e24d8382921cc26c0c4a1064135fe2378d7d882e123a6bdc53d064535e6269890c8a732d3429c82e09aef147c68788789aeb08443974a01940234062918d009ae71b6c28f86a49ae323c428f899e9adf087410f872a9adb087c38e4d6b879210fc1fa4d6984421baa6b3c37f1189359618b80e506ed34ae2228d2a9aab0a046054d118a0206c45504c07870a037c68842e785ce131c462838905c635342258b03091e169617b848885cf357c6aa82490b4a0b9c0cb8cc3180d16966af82490a020afc2d188c51a8e353467c8d53095a090c0688d25116616941ad854901ea359428f85250db5359634e827f0d2935561248163095a12fc462838905ce0b8c6a6819714ea35526afc2490a02011416383830b4633740718d5f1a99301e2df805f02360b6c6038d448b7f03a42df4d5582c609040db8d5502bd358e4898bd9121935860d8826102c5357e12483bd118a12b4252816300c200ec01e82670196081a462c5011189357621e84250ec5356e1ce83669ab3017c1334d57803a0b6a6aac007001603a402f82da9a7f0e4412885010a1a131c262804b057e34fc6a6882f197e123c1628279056a0a7c01a810d01a234946a9cd510a3e14644884d51922614944f745778aee08da67ec9ab06ba33e6636851f19f131b64808525137126a667e89a8900b2064402851b1011206628e85271031281663685290a4a14ac5024c6d98da148c290891a98db24dc293891c98c3318428f8c6c9a9b35346a7c5230a4a146448f4d4d9a92147c6a5c52b1411352649d851d12392806499852b1401351e6a38ce98a4a33a26a3c81b0a3e1f7245cc52d11713516005815e9a870a2c65f405d802601726a0c311004134fe17b82db04da32fa69ec39104a234ee2808cee80bb017416d4d39864234de29e85b49a6b09d4136837c9a670a2c3234d31823201bc0744d2f8bb6157c2c881c109420c7a581c441160534b627c8b169a57138c2054d298ac2071a4b4c47308ee25a2693c02103720c4e18984c29a4b0c144598c150639270e1ce89c29a4714643534d21843608743b84d1f85ee124a68ecd1d0a3e14ac4fc4d1d9252346e28e89149a33147c29288d299eb33ac67a851f101126ae68c851f0a5626aa68cc8f70a3a2402503c7ef0a3e1f32231c5670b86118a49cc9390a5214ac50349399272147428d891a927324e4293891e9a2f243428e89049a2b33d4404851f0fa525be13f8c0a92cf259c4b74d0d9a1a31d628f8c749a1b343448c4d1385160912688c377095613fc4624d0f841e2b92686c51d1269342e1098ae49a130a54683c1550489341614a82f29a07230428f88989a03149448c4a07940e147c48d4cff856e033a2cdc07d0646166c0794cd199a20c8a67ec52b19f7240467cc51911fd33de28c892899eb14ac28e87de935326a428c89aa99e714643634cf18a322022677c4c70a1933b6088812e99d71f74674c5190fbd339e25f81de99c30e14670466f823a19ba546c24f151932fe1c88cbe99cb048c1334a1f870a287a075c4ff0a0203b400e84fd01d6017c16d811b001d33260d58cc8880f101c57f4c49849a312254dc08d1535338e0128bec99c3037c1bc4cdf81be33761bb8cd989823012665c14b030d332612381629597107c5654cc38036001c0af4cbb826e05ba61fc2d30b4d2fce25f841097c700cc04e4b4d85022ab221bc4dd09a6136450d442d885a10da5a5c96712da11c44b9496788ea11cc4b34b1b89d60f24205443b886e258c21c8734886f10ec21b87668d030dfc33cc30906ed19d61ea80208cdf0bd41b983ae8cd308a40f046678cce19a433a81490cf119a60a281470d01199e333866f029619a258ac38b17c52c1e08f826695ff12c425484b7097a175e09e816c826700c40264081871a08f2001c30506390006000808115fe04cc1568cc9019600e400980030c9a0d44665829b05de175c58a4aff95fe000c156808100260a6c1a8864c95ff02041728001019600e4577457f86760d8229bc159048904ce02d8c3f001d020600080cb1635004618c84c280032bfc01c800300220abc65d8b49168200040118af519862c9a000cbf300720ab457f803b160e018c1578b49169a14ec29b8cd9197600f459880810afe2c9c099800104d62d2c1728af4810300e401d8b0700c6016c18d808101e20d440974bf380720ab457f803b160e018c1578b49169a14ec29b8cd91976004c001829b053a0c6c1f88b2700460204078835117e52d3666c803915fe00ec583806318de2d341dc864c99b70e0c1774cd995fe01ec01d8039019d) (q (ReplayFast.packedGroup 6 0x1b8e03e8d8115591a760a486e28cff0c0c5624629865a0fd414a89e081e703cc67e40f5834606fa079ca7501e603d43c28d230c5235ca11dc4bf180903d607a838301e60b1c53a804504760ef4314812b0cfe1a7428c863100c11a7631a80608cff149428f866300c118a6225854583361252233c4eb040d08ee022850101ea0e0c6b280f3098e0b2415f8d151a9a3434286807d08961514233851d0c5219fc18784e51506078411d820d09860f3c1e48021122e0a543f4832d0b86050c694467f8a3a35342258d1702ca0c0c26c883d063e068c2c78599082a156433f44678a8a353468a807d069635342258d1702ca0c0c54988470b3214f40d184e10ab2119c33fc1c50cef0efc0a183f48a8b353468a834b0a3e14ac03e89cb02ca0c0c5628d76845b2b145724165844e2a12079c0f5070629d407981650a8a1a746918677045a19fa2a2c0f5070603cc0b285110a4a147c1ae86da8a2314bc288869a8a5f147c29586c6845b052c35082bf078608b42d6846d08ba11bc24786a50d4e11143f4869e89e70f0c20b844507c61b042d6846d0fd108b61e183e3082e123c237845d14b20622079c0f30b0e08b4499835d1a1908b663a835d18c103ce53a80f50f3e01f41c182bf01e613cc2a2852f045a052c07b831f060212841bb88bf038914be28f852b0f12052c4c6852f041e0d74446498d8a56147c1e1807d1a9a35dc2b184a30a5a2ab422e827f08de30744ad478980fa1e243dc87ad1a1e0d642b2879d0a7a09fc1914545878601f415f8545045a052c2a484e71316158c251852d1b1e0f8a2b0c3c30ac614b422e846f09462ab413f85610a3a1fa448b86cb11b5262e0e381c5041a12840f08417063e34dc1f145618ac61594251853d155a2a4c13f8d17068e238a2a4cd4d01ee0c8c18f827f060623841a0890a81ef16642a480f68a5f01f429781c6845b140411687990b462fc428e835d0f25151615f851f0a5615140a5856106ba25f60a583c30ec2086c0e38563094614b45568acb08ba09fc4ff846f0d96256a2b0c51f1a9a158410d87788ac3322c1ad89788a8b1ee43d683590dc61e7410d8149191513ce27989290a3a249c1ae891489e7147c68e835d142903ce03e82bf0a4a146449483c301e61e6c0a5854508de117427985c28a8b0f0c03e85450ac6128c6be83e28a8b342c0e3821f0e2103ce1e185190a4a13c41c182c70f36052c07984f38ac2156c0e384f307c503ce0d880450a8a353431a83bd157603cc06881de928711140f04923888a1e9611381e08f4710c4644479f9a8e0d7468a46cb888e123a357c1a3041e06fa34bc1a3041e052c0df46858786128c2968d90847311bc22e40f581ea29d411c853705aa0bdc2c28cf8847303d450382390d09144e01780548473147c3c28a750a0233e44d5878f1abe23e41bf82d50296168c00f800b04e601540b0837716f208e42898b748d0b03d453a850f140e1e144dc87a51362052c4d8897d1356357c16a801f001609b402a816116ee09f41ac89468a1f13c467c40f58f0a03d4287867d8dae147c350450f94ea365453a878501ea1a143cf8677057e19f434b851f0d3a0f0c0a582811abe2d3416a85ad003e002c136846d02c22eec287845c8d2f19f436d86cb0d4e052c140852b169a1b1c2da83430a7a302c35c467d8d5e147c34b46778cfa147c33b479f8f0a348a3c6c21318b62d32342c6850a3e19fa3c2c38502cb092c66f40f594ea059407a853705aa0bdc2c28c6081eb059440a807d01e20afc2c387850f1a147c686892306fe0a0407a478d94220a0407a837f1a191e1653a898b0f1a26444ce837f0f0916361398c868b0f13c4630416594ea36540b245858896123a29cc43f1ad6103c58d8c3a82cb161403e8a75057e30d42c3858d0a3a1e8c285837f06de09046028255034212d425f81b10f3e14e44fb887109b6250c0e085630aba14b42b487e903ce27c40b284450821250e10887568f3f14744c68d6710a61e7c1e1814b09b6158c2ae841509460c0c556897f04fe0d1c49e47a394ea16142c6851f0b0e0afc61a807d01e21e8c29c80f504f63474493835911b91e8e28f88ed0f0b052c6b28a750a0235c46af85a305aa007c0058273013a05841bb8b990472144c5ca458d8b0e0afc53a8585186a01f42c6850b06de30140d081b10f0a14e443e87a3038214be2b2852f01ed1e8e10887688f0b267c4ca8d8b0296158c2b284a30a7a2ab4549827f13020d1c4a1458d8b0e0afc53a8585186a01f40788d650b1a14e407a8a1504f625941ac8d1c8b1b267c4ca814b11e6357c29582d5131e007c005826d013a05845cb827f06b2250a2c3ca750b0a01f43c685870a160dfc1b78c05034206c42c6851d0f561e143d181c10ac6128c5a686df82921b7a3d1c2110dbd16363d88789050216342cdc1c11af615922c6c2110dc5161e53a8585057e30d43c6807d01e2161c28f87950502147c6b28a750a021e646af85a305aa002c139826d013a0ddc5cf82390a262e6a2c3ca750f1a1ec41408d5f05aa09cc1bb80d10b3503d603e82e10b0e16342c98549064203d418080d106ed1e363d1851f0f1930d62928519186a23cc494853982960a0429c48bf81a222fc2b2458594ea16146cac5371b27357c16a4537803e002c29b47e9878e11dc22e4585857e364c1e187e90502) (ReplayFast.packedGroup 6 0x30124a1c91104361d4a45fc4330e611e163c285ac847708ec6a64869882e2b72404c281169a34dc00143dd986a16b2109c1a3042610545f583dd0bb206fc1ef84f48d3b138c4a145cd82961a722cbcd37169908ee11d8d1d0696131412585010bba307c43488bf0496202468689ab1a7e1fcc18282c10b2e06c42d04597878634543f985970a3e241441e839d0b99165e2cb891e927b0a0413f893c9acf0c745cccd37155922fe262824b0a021774295851d10d226ac4048c1f122623cc3ef8d0d0f360bec14082c10786052c47183e7068e22fc2d645338a6616b24cec2c1177121a612585011acd20261a58b988b9b35dc2e647ad858226722cbc9dd0f5a0f0c43c89cb0b2e2022357c86904b627722cbc14b03460c1c27085970d5d35de0d184e10acd1a7634e87809aeb105c6014d678722168a491c4e31245359627382251285240e1cc890299b30f0c22f4b9981be092c66c838501be092c515837b138a2e626b1c5530b6d356e3578ae915b934ee0b384049a4b0bdc2c682da97d3324c22e4a07864234dc56b47e9829603d22d0c2c1050234940688c048ac334dc1f444798502158211dcd4d1a76268c503824b0a0234344d585a3070a1fcc1828d3f05820d7c11d80d10bd216842968d25127209e45f4867d0fd108ee60f89390896092c11d84789a7f23ac28f898e9a7b083c3924d3b93463534295851d11e60bec1af88e29a570df401b81589a531374690c30317d5342e04681d89a0b0c440ab4cdf85ea0b5a64ac311098530d66098c348d57068c0a286aa98cf31e41be49c98196319a23cc9c908f20fd2645c2670481321e17a82d498eb09ec6054479806e11e227dc4fb0b29316e1608d24986b0c142f44c1d8012007c14d4a9f898e0f2454f4be9931e09ec4ad46e58dca085c10c86e68dcb1b9411087bc97bf0e440238d0497b32eec53aca75041e35d25ddc21d043e084c3814b9f843a087c38f4b9b843a086c3af4b9985ea0ec25cbc1b702c52e5626784d509a2220a5aec7df04421bfa562c043048106de0db81b9004129d6387821b108929c6294883c942308ac0674a07871e092c69d49f3834206fa4ecc4411805240e1cd8902939308ec1be49c5824609024d1c4c7076926761838d5a932309b416c47899a4224ca02ec05d06ae1e223f4c51f0fd2245a36fc14b0dbd262e397852b0ebd260e27583d50985257e016804c92a30e741cc89c8928f0884377493f8362281c0348c04917f304c6b1478982520172371c4bf02c51b0e10e821f0e611af61aa89788d732f7c27a467d879210fc1be45c3844200022a4c4e9098504a61a88d4c81e70e041848037006608f202ec1290b86017407985010a9226aa094c67d0b86131409488c48cfb03cc16b85c305b209d417b8d2b00ba0d2c3c4867d0a3e26d415289a28cfb23ec15288f48ccf131428081b109ce130a2e3c4b50821170e02e8cf88b7f06c40ef45618ac22b5a2c9c30304fe32242b0cbe90b69151e14086e28a5f0c0c4de44f38296052436e42e78502349207bc0ff032d017607984f305ce14042a484f305ce131402e80f7118a0e2c33e44f385ce03cc279898b117e158416b44f381e6017417384c501ee14bc27986c3076a2de2279c4c50dae0ed416b82f7091e113c279452f81e6017417384c5118a04a416b82d905ee002c136848f089e2fb4279852f0a8e164c5ae839d07320d2c4e24593850209fc49f454793e6264417d895e8a5f27644c182fb12a113ce501899d05f625ca173cc6100bb03cc280805d098a0b9c2798389118a1522279c0f305ce0174262850105ae0b6402f801d0a920924462838b0b7d0b9e02e84c501ee03cc15f8947076a0b9c297898b1b1a0f0c279846f08ba170c2e385930a8e199c28e869a8d5708440df46678d8e1af43558bd9068e1ae2279cd8d0786123c60e84170cce0f8c2da853d0d56147427946ab8d7a1aac4f0c30504fe0c724a3c05d098a03cc16b82d900be0bdc00f800b0b0a057c6af8249118a0e4c0cb80ff128d262e29b82db0ac30bdc2c243b58a023252094c39105cd0176079805d076a03cc0948d4c80bb03cc2b08d4d1abe01722b0c0f701e60afc6a983051b0e34fc4c58d710ac226c650a851f124d262e28c8525125215844794129898e0924462838b0712284202ec05d008a0b6c417800b025201324bec037053d251e2dd8240917f34f41734685850229c22b0c2810d0a165418e40f794ea03dc079850118c234342a4cd5f128e0b5a07bca7501e603dc1dac5371abe0b6a07bc9b114ea2b144f0807d01e6140415f80f70a3e14741da8389117e01f42a48926876b34746a687930786052c2b081c51316068c273883c81ef26c453a89e101e6140407882bf01ee357c16d801f003a002c0b0809d128e0ed245fc8bf07790ed603e8d1d172a052c5cc83b512fa247a5cac79b0a561eb25bccd5f05ad2b164f080f309e203de03e8d53060a03dc18f4a7581e203cc12482e714230b5c16c805f003a16fa45fc3891abe168c16d88bf105d281e0d88c051ac203a24fbc21d0e4d278607880f30a0226c41738d471a2a251e6af8946936303c407982d705b2017c00e8d5f132b09242df498d894a12a4205494785b620bc1c483bd0b4622fe00585888b7f03a42df82408f1326ac67c8359128e147c46b46db9a461b6a3c2c3030829)))) (q (q (ReplayFast.packedGroup 6 0xcd66a6838b03260a8c33e8ce3098e00bc0ac801b079e04e41be84171b462724282858b077a0cd4017850502b2006c0a183190fc927261c58869139229026d1c38b09fe21a42c583bd074213fc20b802f02b2050c6d187e5827613346d487e509ea36b650d89791b4f0a944ea47f78a3e369a082cda90f3a1f9427a881b11a60cdc08247e58bb6157c6d58c710fee204415287e49b57232445482a5116d36a628f85191b4f23844968da5854a242a6d1c37105d601426d0c16d17750cde19b87b8999b234c12b888c983f06a46464a4985920baa51cc221042e1c420c9c2a30cfa131c128804b032635341c5886909fa12dc27f824505b20634666452f9aee14bc4d2419380960944151867d19c6131c1e6824502a606340c98c1f1a9a0e2c43484ff1472368c52086c31b42309c5248a5308b614643c44da3871600744e4c22b095e272405d8c43186e082a60fc251098e12ec60f4da19a3e0b5a6cec47b1499365e26385010496307a151c2a31ad610fc2a2818d0929364625a81a9192f325c2084d8f89d6247426149bd968a26f240fc259103d25b63ef8c7111491ba610e86e88e7b25b4213873c910f095c0bf88868e331c4438c82570e611c060018cf88bf717ec38087029b171fd4409c74f0436242a3c4c789102535864a387cf173f087c39046ed973e1f3411086ec8f6b05146384337944205fc46942a38546066c3da4335866a0cdc09d4cdd89da0c4a3dac7b509292af61fa84bf03a5022604480208f6b0a8c3da82e515793336613849298ff06b40d78020923b06cc48e403b807a00ea613c56d0a191ed624982a30f6a00c42638051072235342b6850d0b120ef453ec2f909111ed61f583f2824316cc09047a78a3e1e623cec79d0f4e0a943da419383260fda48ec1b5004117ee12d825d0e2515b62b6800e8547012c12884c70bf6247453e826d071e0a8c16c4947843a251a4dec8a304ba2112058c0b1040524c61cd89bc923b0944263891d071e023c498850c943f03741bd4931801e311c4988108923b0944018804b19c6131c14d801f02da00fc60f480798fe07640d680208c7b247440345fb84a2131c61345c38cc618f42fd85c30c691b0e50f86c30ef2086c49d4c8b8e6224bc21488e2990b14743924c53821e04340938c2a984f13f460fc50d17df0e2c6a647ed8fda23fa5f0c8e311e609ec4804bbb89da309a5cdc04b17cd2d762608202904b096412d8824906f224c12e88368fdb1d1c10d87ec968b096c12c8830824304841004aab968a05dc5974a7580d601b42614a2b89fa143250fcb5d103523a627387a4832b06940d18828832709441e584c709fa0fcc17b819306fa09b40ca8cab05a5065612884fd17c1064e12888e9032612340ca48e991d20fc450f8b031a99287e47483cb07e60bdc24389fd8896353248ecb9b123a087c3924807900e1bcc11087d280b71d7c0b389fc807700ec02d82650401234618b837690131dd410d89368f8f13444e8457f8a3223420cac251033e064a07fc6e50f8d004e128801301be0e1466e8241024616ea009c9a307960fdc1f982f7008a094426382d3002609b4139837d101223a450f844b14ce12344628195071e03fc1218241096a16cc583857e943f24e4474c4c7117f094427e88688f8f29d43e387dd042a1bf2434c38b0a19202600982510362358455546e597761b92162cbf9105e0b145ff47bd999a06fa3c8c3c319091e3626b89ce8f0721143a5c51f11191ce60a581490dc118e6218843308561ce207cc0f906a208ea000c0010c7116862ed84f484270c0c3a540f981f213c463085a1036206ac25681a101f20f0c6c58525076a28ac3de878d060a084c3c18835029620223c6c791107623a40a5878c8f7b1f443de87cb060a13545f745a181f213c463080f90a4a03e42d085190f35168664580f91b1622fc60f823b09e20e2c12585191aa6351c2d0814b173209e413f82eb11c601746cb886918a522fe29284cb076a092c45f85a189e214646a985a111e522fe11d8a1f0a3224344798303117e11e26c5c50f01f1084e1e1821299172ac407c469788661cb207cc0f91b1e1a5a559c2811b151a5e25683b5036206ac5158ab31a8e1a5c6a98d9f02962e643dbc2811ae11a5e3db899b13ce221449982810d2d28ae0d884c10476092c06f8a2b074a322a34bc6971acf2b4c00140f981f2359c63080f91b3a359c6d0823b143e092c6c88d530b42147c4784da181f2359c67c4a1f8742287a6cec0f91ace31846ce8d9f8f32147c3dc4d9d983e33e428084131aa6351c0a58d97173209fc6cdc9791b33147c4704b999732000a6cbc3410475359e1a1823a81f303e46c78d669b2327bc2d0899e9acf092c67c8c1f1aa631842d08d70938b051c3bc40f99b1e03e2434c24b01b2271207ccc6104962aa411d838b0a02359c55a8413183e365c6a98d771a8e147c31887991216052c1ce8c0501a2036407c8369077a167c5fe855b10d1136e26c84db10c9359e28087b913aa26e418184131036052c6c8897904fe359a6cbcbf900ba0bd44174d9186b608ea6c7c23b04960e2c28085a29b1b14a44f64d8b84fe25026bec27f086a190a6bdcbd50ac935de18283071341324e64985e88ceb13a426183d387a619d2109c4d5042534fe4c180209a1b00dc14e8c35803e057260fc24b01be) (q (ReplayFast.packedGroup 6 0xf2c1fb4331866207a233cc3810cf119fe33f8ae4851f0a3c323433186621052033c06700c60c7a646c28f14cd322e0d2841498d3100c5984c65834e095c0f34c278492058a610c6e307ed2de60af815d168b09340d4822303a903ee1bf80fa91a30e144684ac3848e2d12546c11519352a0e0148c2093b704ec11d49c98b2a128c321499d849a14324b6c03505352546244848e890b017c2424943808201141784931808601141bd47fb923a33720f9c1f3098516ee125804300ae16ec56247bb879a0a241be47b58192043a090c32d07ea0f3414d40f3988e003a01dc4eb0821000601d812100020e3c07940018f6a04841c7800104a200ec26387bb1a991f9e16c800e8fa30f3c0a783f48f97254449889da8f4f333449d41218f960e4401d82f3000200ec3e587a70f8e0e4412884c706c204b409088688f4f0e443d347cb8002094401d84c717de1ed43e587bb825a21a43dd810b11fa13f427f8083112e017c16b800e8f970d843e3c3451a991ed65f787a78002131c4624723879e14da374c4ed1929184e04186cc89b710dc3e34001825200ec000820d09b61ba43098bef0e46310c11d867d050e35ac01b843f151a12d46538ac28e47000410684db0dd2184c1e4843f098e297c53d8d9d153608ec1068263001e364454646e99ad619f401b83c9087e03fc0ac868189d605a420844db8002083426d8d4d0c27093c263886909762a322f0c5e104421ba22f0c7c9043e1c6a26dcd4d0002136c36145178a321b0a26dc519068a1fda266c7e704361d02209cd6d0f950cd64a187fa861b04dc5dd41938fa2087c391418583522a8209cc17f030903ee1d08a828003000404cc43f0a8900062638d4d027600ec000809917ea2fe41438d5f1932104c19a80fa813300042638d4d17de0264127886909fe2de40c94099898e353409d8001013203ee09c87b90ef2206c4698337028a03ec3da41398a4a322c09c40999a9a00ec18684cd049e026409687ba899b353400084c702760cd628c87a718c2351c28f892d11461cbc1e3847702fe1ed4648845e861b331c1868d4d0002131c27f8869049e3654309813b0a32136c6308d4719f2147c49688a312160f1c0d28d20861b331c6a6800116f2131c09d8bef0a3226741278193898e309c0cd8492827714041258868800304a40008d4d098e13f4434824f049600ec09d8bf517f209e4166830d13721ee43bc881b11a627bc0a28192861b1494480896d1ace244a09dc0011a9a131c27e8869049e092c1e5830d139204ec1be430d87ea04ee20b813b054725e450d83451b4d04ee2928139925e25b426885590bc213d2000cbef00760a8c00080f385260bca000c2a31a9a0cd426384fd10d2093c125851900020c2427e84c701e6056409d84cd079604e40a18d470a3e238449688a3061a097428b88448003000456883cb09fa131c1228289052e1e9c6a3851f11c224b44518d0509ae0c3412e8845123a145e6348da4861b31c42ae830d18ca034434083f7072a11bc28b4335898e13f4434824f06690a8e1e58d4d00760a8c1228bf51a9a131c27e88690b4e050c1278bef00760cd46468cc78a32147c47f88e104f623c2646c24f1a8e33e4668807b19190a8e6a684c709fa21a4127824b007609e41518bf9059a14644cecd470a3e1e6447f88a31a0a064c48842a39a9a131c27e8869049e2fbc01d899d13920a8c66985a7191b04b405e837307790c4e274831295870d846638c8d158631fa646ccc7035e093c6464d058fba05143974cd38796169c2e1c245006a170a663c24f011a334c546479d808a1e72646c08d18a519be1d7866f047f048c11f45c38b86301a212c43d084a1dba4b6c7df0e621e6c0a2896c91a303744684c69861e323247ec50d11fa042a621c3cb185f11ec1fb4c1f891a0fda5f0c03706f9272601b8c2f05350a8e2d389c905452ebe25f81391a552d160d581d4939311f468f8a4c933b0f2c2d383f7091a29ea44bc11b1855221e00d88968243331c085810f008604840348c69006a003c3cec26d00411e3616c83cd0b8709b412245378012007c603433587960fdc1f9847d054714dc16941939ace31c2090c01f003613fc6158c4300be041664c800e807735341a8803a8207131c60f84c719ba341201dcd9719c6131c6a6803b049e21a40968a3081fb12f41bd403b854619f407e820d01fe00ec12284bf079e3684080403b898e0a8c33e8d4d01fa04b407f820d00760e2c0c98041005e056400f83cf026e040c1de834500a20bac5ff82f507ee04841d94103871613fc434858b077a0e84080cda90d8503f66a6838b03260a8c33e84c7066a091419683bf096e0f341e783cb10d203f40818101020a170c3c685190a3e23c448888e10fba228c49688ff04f6069426b830517d51e3643f8bff0779170e1de8bff05d6170c3dc8779103626e44bc899f066e051413d8bb08b8731846a98d470a4a1e6c39888f317c205144ce4335832600bc0ac801f0669136e21b878c820b105c25f84bd071601041bb837b07460e8416a804709b6170c01080790176029c08287b90ef2206c19b8145175d04161318ce3172a04143ce8b471b56221c3ef81450e61221e4438b3a89b7105c25f84bd19c6010428c8001004201e405d80a704c6136c0828b47168a1f7439781450f311f9610180bb0415) (ReplayFast.packedGroup 6 0x5618682ab056609a4247847d061a005455c8b1e861b2d7c5f6802505660abc5c84015800a00646dd8015053d0aae0158bec85530d741a583a8853b29ec14c42938012007c14f426986ba1932006cac1001908be1118a5c83df016424440b5871a0a4c4a14017800a005c0af40a585822fa41b3401580b2015c568834f067a0eaa006c417002a1254006801503de029405a41fb83622aa2032c0430362090a00ac19f001a00546dd8059082e2542006c00d09d6105c3d28ace801b005420b806500b2015c0068bfb194a138c5674065802a01946dd8059082e25440cf41ef98be1982032c06501fb015c13340b580822bca032c0150082105c05a81fb0c2218cc03280fd0c4a095c57b40fd83de03f2032c0650cb507ee00a80b5082e07ec0f880650c5907ee00a80b51b76016420b81f10912019424880590912196432e860f0cae11cc12d8b5880cb100403241f18792138c20881ef987632b20b0c0411709041625a8bf281fb010c0ef8ce70b8d035e1bf837a802b005405acacf014b00141af8bec802b029400a8057016a035c32d865d0c420994316825909ce001400b8417061a05b42fb815f166605d459440d7816a029400a84170802035c20f841d01fa2c8c33240fd80ae005c2738265061a05b42fe85f10be62cca06bc057002e195430f82650c5609640b68b32816b029400a8005002e010c53981b10486058405a840101ae17fc2fa816d1641035e2008005002e058400a841f002e05b42f785ed02962c8205ac005002e29cc02181b10486058432886090c02052c0cd8b24814b005403284010cba147c3164065802e05bc02c805700862cb458580650912027c25f82671666077c3064065802e05bc0228b3500ca2ce41ff81e50cad027e02283f280cb2cb422d8b38802b015c032801509d6099a00ac0b5014a005404f806500ae105c06b84bd0676099c3d283d1008a1994324865f0c8a0ccc5b082c10c7e2fdc32540d7882e104403281ef03c2370a05ac065008a010c20b80d7016a04d425984bd082207bc0f08abe816b019406b841709fe016402b800d008a010c05a83b1094e142c1b684e900ae03f425f8aa904c903f600b84111b46130a06bc0450086105c1bf837b096612f420881ef053a078432985f9086a18ea00ac04101ae005457540a580b2015c1d783b3014a0d04159863a802b019420b833900b2015c0228015008602b41d883b303f60dfc07e803a81af019402280410086105c06b810515f22bb41b28afa820b015c1338045008613ac0f881fb007612f409a81e10c91035e0208aea80cb01046e18d750176035c0328aea81af181402080d715e20104021822f15d9035e05280590032041402b80450086035c05a83b10a160d1c12082b30c29035e022804306b20dfc1bd84c10566077c30a40a580b2015c1d78343076501966ba80bb0c0a010457d83fb008a00640028333014a019415582a904d20ab45ad829f15a20d3c19e864080cb010c0228b0f00ca160429f8c6e814b0fec020804318a215f42a180a515da08bc03280d6814b31442c084690a7e0ccc0218b0d00ca0d940528b0504ba0e7a302c04115ed17ce002801702be010c12c862b0c0a17cc0a48b089b87105c33286530bf210d4591c63b053a192e28e864a96132c241178b229907010c59ec249048129ce021824714e52c160218b0d160a2cf46288c8301ad07be02b81ef04cd0a7600c800517ee0a7415e4cd7871a0a4c66b8a549a57007418a886b1a560dd26e0c249180a046c0304dbf84922e5a6dec3cb003a06e41fb85a704860bdc07282d29b7701142d34d07852e341a6dcc249009e065a6dbc28115ad358e246845687bf0f7c37a4b9f8312358c1f344a78a0e129c05a804300c1251e28c890c8fff13143ff89471027204c10e8b9e928f131426587f5128e1f3a3ffc4c50f8d1eae28c87488efb1bcc3ff81470ef91b7e36f87ab028a1d5a6dac1490ce116f628c88788a6314c42de4c3d878230f41f04db380be2ff26d8c4c51a9936be43b852b108936ae28f89d49b3b36742474d3b89be34ea6d4c2251509369e26482510bb936960a48211034631721b8c27306e20b6a6d1c1f502d5368601680548ff71fec0104d9d85f22ae211fc11d047d365e0b381a703cd36563cb892b02fe227214ec2a1069a0a726c8c4c909fe0e042864d6d86fe0e2c0744d67804a0142632c10504da003a299c30507860a041f082c10a6530be12e81a704652b661838ad8977b0f446174b5d871e08f2413c47b104d284e2008bbc941712cc5ae476b925e227412e88408843137c0b38c648833108450987670eea10643b647638ece1bf40a586e0887305140a3880a884310e43b5876508421d8a3b5c41b08561daa21cc427086610e45054a139ace284c2118a0c9acf107c2178a189abf10d45094bfb97f60182516c0eb145908d60d382349a5704740734d2180520df40af47d3842a08443e946898d1219b40b386c09a3f0f2422083f4880f101c61b82449a0b09b46434cdd859a21aa669c07d15c933360b48158998f31fc010808503a932ce12381d8994f0894659430d844a07820c0c22303520c340c04c95897a0ddc1bd8275190d028e05181e8881b13fc1c285a2830b132c0c2420987a210320f1cd1f08fa078a0c0c2231b41035606a8209030104f609e816e9923))) (q (ReplayFast.packedGroup 6 0x29ba318c36305a50666128804b033109a613486630c62146431a463184d218c23bec24717b91d963b2877d141a10d44b5477d8852107c4b147658e761d9c20e876c8dbf12fc25a84bb0982325a33bc41f17ad18e61e7813707e917460d2855f18e219dc2e8455387220bca21dc6df0ef910be2a98138885b10b431c843b12c210f43b2442d885a25d46af8774885b10b421d842f0e75057e014815f17d920e602b8a7304c91fee16082e68e43242c49d839d12211ba62698990856f1ba43fd4217856e085c48582190e41085e10b82150e9d1546290872c856f1c1c43282211071057e61b8137056e178c0af8029018603342a881a902d5205e0d4822304090c5e27f84c3062b0c5c18a802082bf00a40af83c91a41061613981848aa3191c2a848099012205a266c4cd11e1154609b855102be09340ea4937926e146c49d4697924a1a5c49b4a8d85f20eca544c3f305ee0fda439c84910e60a9443043e5878205241f24a8387320e5c4a647818b9a1bfc0a381490f0107ce48e81f290530a0c464447388e620a253bc389026528862268a210fa231e2175c11d05ea30b400e8c9882670bbc09982ea8f4b0c1c06987a494db12346484a6b9ad610fc534c18b0929292e17b8c9c949309446b943e5883e0f92523c21b19791b360da86cc846b034c11a4a3f846a28be564842094530d146a748a9868e22a2513c4431959198e28f85250cc528861be88cd02aa0cb250ec7d118cd281e4238519108926f628c89bc93af0d144ddc34b1a9908de2b882368f4f26f4511423584ae08d2300c51d11e50e9e25f87a6865f0694300430f843a35a2097c30f19da04bc1d38376838b2b4c0e242bb85760cba038c07109492676326837a93231354267886693070d441ab8d4c929f320449940938f9627ba043c087012600824a4c12f019d101626b840492870b246954421842a1082104c4450411136e27884da807300e4541466f85ea19ba2e6c1bb0b9923261c18a4889b7133c26d41b38366260a461c4311ab90e6e4a489550736253a45bc37317fd1e261e0841b0f11226e26f8d96913305b461b83cf07e91e263c48c0a90bb1e244b7483f85021e246aa482d89922a22415c44d09291f661c483bc8f132b342ca46f9802a254223ac7891ade1be411087d888e711cc50c8477143911ce2398475142d20a650d8a2308e22882178c38305920a1c178481f8446331c0488c24880b0f1c23b8404900f240403e86a6881b092c20647ff8516299a2a4c3c90a911ef622583f48f4f175c10347a58582324c22e476b81a608d2081c1a902051b9e0d385d08d7b30942e480910aa119862f884bd19b9187e08383f282eb05d430f465d856e0a6232dc51b0ef119660d287bc8caf0f2c2f84655881205c2329c28b0659194620d8a9484db0bd4136464d81ce03b408e83748c9701f46684649889a0fd22bac25704ba238a298c281140d01b60368d4088bf365c2988d3a8467117c2ba82328c8b06a40c28d3e8c8309340a988068c7f01a4074463b8c760e3431f8357133d18fe31d863f06ae1af231fc63b070e0bec1ab8a088c7713c41c38d4c8c5b29dc0ec462b862e0c540ab4621904a20e229fc3f3032e0bdc64f41778f9628220bac17502ee14fa30fc1750a7e05cc5954615829218240e3401b8036001c0ae42d98492065a13ac27505b118461c685a288d32c7c2348b108a972a3c2a543e185020f82307c47b0d9518360d482230122075a304cae907c918160d48223177518060a48c5c8bff13c46a945fd849a29aa136c26d05b500f6022803d1b0917e64dd839b13ad14de01e8536864701f465483228bef132c4ce45f582fe30ba2f9c12307610f661ec85f1859a0fca2eec24b0a0213242ee4203897e12c410145ed85ca2642243c483090e0bdc1f944f989f208aa2c0c1ab196514de09b83de8a6b0f2c12244b3876e1432252c11f01590fe61268c2487bf09c4552437185ea0dc2199c76b1192095c441432f90fa24a412b88c285770aec41f825d11350aee12d8259105509ae3b5825b04b220b20dec9bd0f4d05e641e825d113104fe12484b2822b23fc352807d0fb903c618380a480ff0b7c5b54023803e04fc29b82a0802f05e451780cb02f228fc5178581094a12b405f80b7040e0814514803d022a005c3ff83330046292c51982f9057630da011ca3f144e06f4011832f00b228a4031803d098a13241998a4b07722a3417a8db306c203c4523844700fe09ac0b6853502620fe215dc4c509921ffc247832f088e0ccc1b083b9149505e626284cb02f208ac07f82ba82f303340bc82bb81922a620bcc0c30072129425680c9017229b410382050be22a442f68ce3056e0aec3ff848f15460ccc00685b302f2131c2658a6915c206f41ef45f18052131c265813702bd17be28e86c28bdb14240cb409d806a027200bc4c70a12132c0308041002e065a2e3c35b1a99160626284cb045603fc51f420989c611ec1044175969e2cc40ba8b268afb2ef40b8453f964205e459b44b38486046c0b144a795562d02248cbaf02b511a60ba8b1287ff096412d8828875f147c64243ab8a3a19ca1cfc36706db14ac28e873086cf1c9428f8760868f096c40f434390ba22c412b8900867b22dc433825712190ce637384f30e4d00561ae8015061b0c34471852b12b50c3628f851d11b5) (q (ReplayFast.packedGroup 6 0x3e421e8d4f025a08dc1ad84d509ea176c2d7859106362a5c2af86aa86370c6c4768c8914fd08de26a843d00f602341ad84f50bb616bc2af8ae50faa32243e440f99a9e0e2c09684d5087a1c7c3c8824f021203441ad86b906a223e407c84f511261e3c2ed81a7046d1e4621e8d4f09aa1c7c1ad86b909ea176c2af83510fd11ae60968a9706a21ae43c888f88e3f023c04688f90f9a369438f48ed91f2241c46e8c7511d91e46472879111ad194e226865291930a1c4644b39829203d2353cd430001126e0df849b09e905460a88d0a8333067c0cc440582ce10143534acd82ce245a562c28915491dee15287d68e4f13fc1bf85f68d571dec39387950d561f523bdcadd09e713cc19c81470ef51e3e449817f0f1d2af628c88f28fd323e43c787e90f99109626584248117295405a808b19ad07e662487bb0fa20cb414b81f892870984566476589fe305a39ac7350ec9008e09b80228dc70924371482f8706250a0fbc3cd105d01c60fb8070804b315400380eb0a0a140c28084ff004a009c629453f8a7e0fda22fc4df08bd2ace2808ab28c8b132c3224abb80822af20f8c44103e1008e00480229557320c55d4a81958a2aaa507c37b05aa017c5408a0e854309c401a82a092db35ac55a4327898609c4193896c80a3063402846b598161ad211dc5010475270e60c8a93137d25d607189f68dbf09344ba413f827e0182199c05d06f109ae13583328bf312b436f43998bf20e644e14a67897e06b40d78aa314cd109e213841b08661ca2564c30515912cde42c88ad91e6095c45640898112076221ecaf7087928e651c87310432211a59ac0d318b52cce2928b2d8a32211a27dc1a30b35118e0d3846285c313ec170459b80fa166a595c0950b012be62ae8569181910f6576843d111d253628f894c838b068c0e2477386fe26723adc75b0ee51bfe37f851d0de52bae28e884895330944677482f850e0df2320c073040911ee144847a8b5302fc1de40ed81da2ac2045c3cd079e022a23dc3c9052e2be2212c24f10d103b66a7835b01d907d61bf81f481db353c1a880ec83f3022c32041f5874a0ef2076c4f115d600046a7841708f615b42128aeb082e297c33e83c9181216a453d80ed0929049609580ce81db2bac20b8b1b08fe35ac2758ca5098e3444006818b00c203b40fa8a990b662a8428183bc81db13ac652800f153e33bc0fc837f01da0edc1dd81248adb131c2478495071220bc2b682f712a222ec0c58a2a8adb2fe42b68b0f831e2f72417c48f098e19f46b5847f14d60a1c5878bdc88f713c457580011a9e1094263800d082e13ac33e8d6b006e11ec00e826f18623294322815f033628f223dc67d1ad600dc1e484eb098e003420b84110b5224740b4848f092a29dc134847b08fe218c4174b29801a105c55188cd06f92c8e23e8c9c9643148c31e4b1381520802588c15f194916a61be85a907e918a619682870c511cf60a8881e884b1464212873c961f140c64c84950ff20bba585c48f161629da548c50115212c362928cf68efb14043be4b0b88de323a4fbc3150269230e1bf850c8deb27dc37a44279242109c393415d803e002c0ae47378e6e230a507c67905ea0dea461c769084e283a39bc41b08661dba39ac8c30e6e230c39a437b86120e044ce806906f52c2625e8374960b11ec2474afb899213fc18484c295f313241858ab895ef13c42e3451789e2145a578c26100c12bb628c85250e612bae28c85250e6210cc494408b8136022c0104ae9828631c218fc0a700410716181807d038a0c7a2b7c24d03522d14111856f03a52b861248c2086230c4433a4ad38a3e25e24a5c88f1b3522a61cd8399073a252a447c5190a4a238a085c04b0722042a2bac3890bed0d1e1a38833068e15d444743479152095c1a3884e95a3069c2bbc17f0aed2b360d8811d03bd118e0bf846292bb068c32847358e6a25722bbc2c1060e034c2bb836a8477369c264838f049608ea564c0d30bd1264604a822e839307241ef42df97160b7c5c44677923a081a31fc2511321006e074863f003616022a7cae907c90c5e0a38acb0b6e153c33b426984d20c5a18ac26906290ade13482b6810f09a40434a2184d228820f9c26903e528761348a1c903f09a440f4abf84d2367230fc2690c3d190613486408c5709a4315406d84d201b21e9c26907a519d613486748c8b09a432245ab84d216aa1efc26907bd2af61348dc0957709a46df4ab984d2363a466c26911992ace1348d26955709a45cb479d84d21e72081c26902052a961348c7e923b09a448e41b784d206da314c2690c512a8e1348c78953309a455d45b384d216ca54ac26917f915be134856e82af09a40ab406184d20182010c26900410c2e134830a8efb132c3be4a918716092c58a8a2b01f12a3e18184dd07822faa217c42f169929fe46a8d5511b129be265824f14551a1634285a0947f023454b4a0d81a628fa45cc42f15b9162601885888ff72b2c0a3842f885e16da39bc43308361cda39ac4270e6908c61e182c1060a0a043fd8d5517d6165411888b892c70b0453f42e7857e0b9a371c6e307e5251602a8c6b005e14d2083c9451566258a04bc269020d0226134809701112646025819692eb054c55e423b945608ea42ec27f078221724b5c41f1785258620f8cb48cc70dfc51546358702) (ReplayFast.packedGroup 6 0x25c2c64423812a0042063c44d0659014e00884ef0996025406380f90846243c33887230f0e1e340b7846300a6066c41540c789fa18aa008cd4d03ae00441a880c6846b03e44118cf90a5e19c411a8576818f098c1ad894b08a60a6431082b118ae031c5b8401183b2141427784cb0c8a0d6c1a880110c561c8c13a80f902de243c33886e10cf5163626183190b1a0fca322c1d90a0a13bc2658351084618ae1e580108b730c543224573919a09a22b3c7a11332266c3a087fb11550b5664a899d01ce017c16a44e1828e249a243c0850122008200dc1ab048e3014410801a88e323c449982c11221054612781ad02a101460178050884312f4315824484270c1410943dd81f236ba11ac235110220c4347885710da107c06983dd1b6d08d61e184e108e2121c0d384210ace24b42b98234890f231c20f84788843069c1e386e70ace15ac2cf842112222b24352447191561ab44cc88f1141a2612211c0f909c214bc24385770b720f1c211886510621a3c44488570f4a21b2211c3c70ed6069c238856708461b622dcc8f9143111c60b383c70b72159c23886d98ae61b62243c0f9090d1386270886509ba2202270c4df09c2273a36acdbb052e14d2368c9270e5e1b4447f457781f2221449985770da91b4636887988dc3014c23146718ce21b82368c845125a242c45181a709be0f043c28aca8d770334577469381f2262a338c7530ee219c43a7870f0e2e2b443a045778f16232a231c6bb0d5a1adc34986d10d1e1b546bb82c109ba118a029c7870f4e014c3d481a70f162f6c51785768f53213442b886d110a09ec59a478b93ce283450b4053918e20c445e88ab1196059c160805316f91e1e370867b8f0e1ecc3c5867b141a1ea23d3c9a510b626cc3a38a0d115d118e1e38462808f093c0ec8391049e12fc0d787cb07e6011c1668c5280230044122476b914614a446746d98db2233c3d388890ed627aa4adc4bf154a0a5412249318cc635323dbc7b719f123ee1ae8938820f23ec08345778aee231a11ac8c70da2278c11a8880922b2454294852b13e915de36889cf13c626642bb87b2922b2454293892486f7283c2c6837a921f1e64352884511e2242c451891115a224ca47cc52912591e9623887a49183130c232899c805b36e401682d8802309c4008489589e214642928d5318c20b0447942039072080a13bc31504ed224602281328b670ecc2d98b128aff31346118376813f027c25e893087ff0a0461e42578a4215fa119c0f9037a1e644968933108a24ec11988a282f3095c1ff81788d5f1abc4874835914a069c42343e1850234e41f0482582c6099c410c16302363012158cb5705622d4a310c621068d1ed628f89168c430aec13588f90686217419e4297852e2b1212ec62104ba096c44846219042096441a42eb852a0baa1ebc347067a0a9413542cb87ae0b2a12bc8c1123e095c43c43999ace1ed219ec33d0c420974412889482ef0e640bb4907925a147c50d42d18a32366213bc2d104ed23ee47d8907135d20de58689b0904703e44d84343868620dc12c825b104523764b2851f11b9241e13d827f132523ee13e827f12f5180e301817f0c49239e1dd85f690a32604428825b11cd230e27f88c291f309ac20e82ba8f9712fc1658aa48a630c1429842cb85960fca119c1a702fe11dc1194399873227941cb89d082ef0e644ff40938f9605dc049839713a9009e0ed802717d923d627281e09097140c27f84fd001e319442548ef87e2114a2fec5fd02a612fc1fa4869806e21a2189c2af16a50c461898311004101fe03f8aa7173923b600e829e905f1b8421a87ae8f9b20bc427478f8f9a1e3a3bac5350f3a169a32dcbbd1922114a243c65b0ee90fde24383f691530fdc0f28045012d224e01a829e90d330d414f484b85e60b5a417c51b10950e6e454839b1506256a038c071019d1f365a587cc88b72d8c59f845b16cd1fa61578a448f9b25a44bb46c58d8a146c36347a380820114176479184fe15844b7478f92ce25ca3bdcd2d163d0c6e27f831a8e8714643a1471f836220bc48e46e595420f4c55c40dd81ba008207cc0f9166518b61c684c91189161e24e832081f303e42c345a19832000c03d82790c5903e651480f888c30d6c000440584c6003a18dc4c71955043e27f8caa81f3149407c4109825a28fa07ccab10a3228e428c86991a9e1684084835b01f2135421e84f5021e24342ed85c10b22146426a84f119f20c0c6058a9304f201ec33e888f063610143be8bf50baa218c15f849308de117423083c71b2910162ed859118ea0a94477431b848a16041df86e71149043e0a98d6b121a054c2ed8591021e302c549827900f60c6c122410989e203fc2d08d4f01f2135421e84f106a20d6c27a85db0bbe157c2c88515080a042447a440599f2302c13c867d080a334c3bd87c8880b19ac202869e821304243e745a18b421ae628c8a388b432c346a7869909aa10f428785a10b5e1e8c355c35b111d1a661a88d4e863712fc2fe410f91ae0a9447d410999a61a6207ccd4f025a0e2c07c820d06360234127810f02122a74067835b19c50c6e37280f885d70a1c55240f99a9e03e41ad8ab1046f13c400040f99a9e0e2c09684d5087a03e411b86ab049e042457b84f50bb616bc2c8831b049e132c3be87d910d2098c175800e8d57))))) (q (q (q (ReplayFast.packedGroup 6 0x13c46a680f9177a04744eb834d0147223c28c8525014624ba08ec2cf01f20a845de80e109e2354c67c8d470a32149459983050e6225ac49740e197ee0e24166811d181e0bbc018818f0926198430f80e10b550a8607c8519177a0a821e8c3d10be104761c182cd0eca12ac254837510d6330408e85aa874f11bc36542cf87b60b3a1ccc51d0eb90b3e2788d4d074e0b3c215843108660e62167c3511666135428c8a3909e21a1467c416183360582078c0f1002e198a078c2cf1b7212fc005823e8023022c0088b0c80ab0e74078401180aa004455e82210e8500466a7851900aa004421189910841108e292851900aa083400880ed09e210842e4834519f22434398824d050235544e4879a884313c4361441385020c8202ac055074f149455e42cf85b236e41218c271576001c08d80e91ada2a241d182cf161101561d380110a4a1464576822300a6183412680550f36051c5b943a789e204a400880ed0a3213c4674852519f2201c14087310292333a008caed0022086459940118a4a2af42928b2d15da10cc2788519002206ec0a481a306f608ac5da86510ac6128c1f4827d111e2ad4223892e802313c45768519165a13543ef8d4d00220d6c471401181f210cc27e82ad04fa0044126882d0d0a2402008c637011613c4008879b0b022cac0a38da105322dda1ccc52501f213c421386970c1e1c6a150c4f10a4a2ccc6a3892f05421e6a1bdc21116710de61078b3883f3054c0fc431b80ae25d215cc2b916210c3e18784cc8543052c4ae423f87e62a241694237847e0ec2101c28107d1031e021804506f1022e045820306b60a840634203956208dc18d40c789e2031c6a641e989b613d2063c4f1156a080c18d843d09e200040f480c7089a0a1414883bf079e123c4a8846f05f23004468834109b613d42ed88950b821174630420386360f2c2788202861f0c3c209437787960fcc5918c9086371a6418d80270a2d0d0e1838c8a867b1464480431b804e10f418d4327900e1f7a18dc4f105ab351c67c81d31a450ad602e8252856314943ed821f0aa10a8601384f116410a5e25e84b7074d035e06b8d0506ed08d61d882f9092508ce061839883b3094418d41d380fa126469784f48397092429f41af9b7200c416c415189d22aca046c493025616aa023c2b506c1009e0238c49011a12fc1228027050e256a013c08d0352011c62484bf048a0a5c5588a6701f20fd412681510396170c0138a4d091a1464158415189e23534023824d03b608343938519156235ac278808d03522e5421e84f50bb616440238c49097e091414b824d02a216846a941518a4a2402046c047049a074c06281d880cf0f34243405384461722023c4f1098e019c1278a9b011a014c2c081d901f2054404484bb035e14d445d8047154607a41f984550a1a0e1464884811939080e55a81e98c920002044c24f097e0f341e7808883cf05a42338a0b01520992033c067011735ac558406780ce13c40f3808b0c922ad20f3c51909e21f1c29281ad925e238c051c2a51219022e1e783cd044608bc2438aff0405019e0338581018a044a033c4f100a60044045843d01f2116429a82790a3214942908aed16662ad467c8a39106a13546b584f5125e176c2ef85d902ce164428a856903ce07a418e8c0b00ce127413581671a76028c235854080a736ec07c40118f8e014c0d6801102520a8428f82330f6e249a0e7c37f06ed004602981ad00222ad45338d6b0fed06b6029899f035a285411a81cf13720a04119c263037a2dd46358bb6839f24ec1a88d4a835b014c00881ad097e1de44468263037a24ec2948a231ad609140b78a1b18d6059c5bd4053846604a40e785190dd21cdc51c8b0d19f214940294233802208cc07c85351176105c35c82790a321ba427a85db0b2233e42928c0b121908ce36a80f8802300440038055064e098c0de82d50022001c1938129156a00746b58c07077e0f2c11985c7037a098c02a829b0a3e267c4dc897904f62e3a193c0f9013604a40088327010a0cf40eb4327802203e4094801d000e0f2c29a88bb180e302422183f685ab0a845ba42b194722d02008c01104c604a44b681cf037a3534150835b0532041c5db42a1846a147c39784e10f3108d650a89c50f71073e07c809b977a2ad2029c68511e5004626584ef002213fc029809b046a0a840e78263104603e42b381bd0da233e415d8281176e147c0a387b8839f132c02984ef0022026c27f823505420ac436881cf057608543a542bb8a3e1de20e7c1bd04c6132c6a68663039e0d6c0838bcc85631ae41318da105762e1c26581cf126108d6277801100a6026c2658263046a03e40de82d50e4602442b9423589de004402984ff09960f2c29a88bb056a0c9a04dc4ff0996026c57d809706f5014e00881d903ae014c11a8263068606f42e3829905610d0e00881d903ae014c11a833d84c6108415d85c70563252c22980cd05610aee15d8343067a14641408b368843171c14c433d857609ac19e8789068508d66a6801103b2075c029826309de132c11a80f9037a0b5439185730016364c3b9842118d6032c35d42d5833a120c2398bc8846b075c4a2835b04c6032c1eb8b7080a7142c27f84ef09960d4431a8afb06120d5413882d51182281432d848e8023014c00884ef0996108c048823509fa) (q (ReplayFast.packedGroup 6 0xd7403641d18eda1dc41e3821e83271df46a640b191c223fc478890b08e209ca04dc09b01620d6c0c28193044214640d64193813602c41ad8aed030b1fdc6d64169849a054c2e4409b813602a46d488fa820304040b489b0813700cc04d883682d3088467b41018ed214643b3409b86ba026a054c0a906b604020aec4b1052d0406054835d020200cc13b815c820304041a280a8820300cc054835d02ba04041e4816903a2131c1fc81851ad619f421f86c302aa15b41a8830f18120a6c19a829d14be31d468888270b1e1dcc23a8c130f5a064a080c0a9068a02a41ae8100830b02a41ae82b10a361b0a0aec15d030902a605485ef0c790fe66b08d8a866b1bb43f6419383260cd2158c2b110110fde254867287a71f4401081550c510cde1e7814f04890b4625e8d0706150ade32084c2843b0e5c05241d18a2e07420c9c193043a10aa13bc461156909ce63a827b05c1074613981d1028209da139c0b1068a09ca13bc431016109ce058835d1b160d6c0b482a5120d087e3a787790e821d4c02a877080472264203802302d90746058803306ba06163b3880b0436249a0b4c5e10e761f8c10d88e082c30f2c1fb415d8dea088410f87d4828313ac33e843f1ad6329401b8ccc81633534054c20d01362a1449c409b8066347204bc44103c102561be83f5006e0ada014c029017219da048c39111f901b648a803380da00cc2048ace810b29cc31286650b9218cc41c824d04b20582036c515068a14fc54d8515035210242658033041a025c04d83f9049a15bc03d8085012202542e4801f028601b42978529030a02a467c8c61093235c2054c3890282218c24a80b10925026e04b85150a7e06a4204803307b60834139809b184a1af4059846681370f6c04d81431536091c1ad80a90a2634341a883db020e33e42408c611ae22ab42da8b810a7a0cdc63a82d081530d6c0e8824706a2142c0ae897d05e6116401780a904ca05a2139c4090a7e00cc10683db0a2a025c0d484cb0b92044c52e89910c1a141404284270dca0f4c010806d04de09cc1f982bb06b61754083827717722ec4238851f066d09de0a38d9e82832f742d484ff0589025e04b8515081200cc0a1835106b6118c67c40978a2a102429f803307b608342e48a5d049a025c20c850b0336124c24482f90b51025e106853f0a2a11443068a5d010a025c2e4850b035222a41f981410f3a0bdc01082770b6616a2228c53f041a29742e4824d13222a6c28a840900660f6c0b6801f06b6114c39a889308a236840838b9088a3257c5fa4419883211440ce847285770aec3974473890611cc5e5453f8812351c28a835b08121b0c019853f0a2a1024361803306a21fb420480330a3e0b4439781490f220d14409453f8a3e0b4421a872e8a53102455a451588123532274c07d0e8d10261ae8408899b133426ac7770a3e1cb2266c51b0a521cc2204c4cd041a13541fc824d00a624e42738923016606a420444d586be135226dc91f04361d8226ac4e7041a0d5c49c892303c20d2c20b84db09aa13a428a87e10436236a28ac5150fe20a94400451584fe086c48b890509e70f9469b896e89d31d643a6885d0e65135626a874489b70c34270836d1a2a083427381e1082e0d2c10d84db09d113861ab89aa89b705243c844d58fd6086c47b44ab89561d721ccc4bb073113361af84cd11d2105c1ab834b09e6135418689ab0f22147c4e544cd841a133454d814314ba030c0cd895f15e5133626683570696083427381e1082e138426d84f3861a14ac4d5879109d3147448644e186da1ccc3a287910e99136e26a821b0fc21fc43c887ea89ab236c47b87911209133e22781e0899b0f6c0a6852b087505ce5928173165d12ee29384ab8a361d82254c51d0cd912662cb841288d70b042e781a51a8d118e483848108d6118c16844819b56242a235c97913aa286c231c41d0f2111760d88c268867267c14089b888630d7455a403389e21f1c01980ed09e214642928d4d15da24343cd814706a233e43c886aa884f079c3724181899e35e20a6c3db09e500ce5608d4f0a2e093410685c9099610c4076803306b62f742f38a508067060407684310a2e08341fc824d0b92053401984331a9d060607684310a2e08341fc824d0b920534019856f0d3213c457b8ab1030a1464292888f19f2243449784270f1101b627f85b88067021401981a909960604302806d0cea057c528431f99c62fb401582f282d313ac48e87e5040a05a418f439987321dda22ccce305e510c66a783450a2e09340298143041a0fe404a807b1a9e03b4393845908ba16c4218445d956211646a785170e4e09340298143041a0fe404a807b01da15bc218818589fa061441344599a9e13c41ed835b08a510ce3938143012a01ec218c4330a3210c2219c4f10b2a128c56e8c60881330dc10340b18812231405844319386240411087488857088437840b189d602c4233442784fe09f4472412580be1222054c0a90249108e06180c9152d0b3e6ab8c2a854314642e6417b803e351208ec6b909e22ad4278811d01f213f416782a10a3214945768b331a9a15d45de879b028e24bc1e081670a9605ea210c92f0e622b2c3cd441b88062efa150c41b086203e428c8525111e183c497411d823a2ac2024c24905b20b2c0208049036e2a046ac8aba823b) (ReplayFast.packedGroup 6 0x2cec06a8ba281bb03fc4838a49057605cc580803d022a17545a3827904b20a9406e40919ad6131c0458723120e024446280ff02da099415d8b310402059c0e4409183361c8c0458d6b02da0cca02ac25b072a00bc26383b303360bd44628091129e0f1c2408055133e27bc469830708d501561e384771aa601546b8425b89ae13744ea41e382e20b3a046c9331222242c02a88f0805f36ec01781e3011900be01781e38336078c1e58c1f0ad900be017825b0796091424a862f15dd096e0f183cb005e091417283f283cb00d4129402f83c6125422580f3098e0e2451583f117ea064401741e38796079412d800b03c636ec16382c90b5607d461f41e584b620ac5f681e504b6112c41582f312950dc6152848085e7079412d82f3066b0fc45a1433382e60aea179c3cb048a096c41583510e4630243ba42c984b6124a163c25b1b76023212dca6d03cb0ce42d3414587420ef204fcd871a8e166c67c40458e1e1cbc12d8778806b12341c184ff095200d404f815b0cae01140a2414d88161c42022c38309fe00d424684a9013e056c677804510fe0fc424a886305dd01160a6838309fe00d424684a9013e056c67786571862011416388b706e2079421f844b0a3603fc07c8cbb0d2608ac48383dd02ce07da0f2c15b09220cd42f98951098e15220a6c48d006a027c27f83830952056c32b8c3114ee053445b805c829b123401a809f09fe0e0c254815b14ee33bc32b833307460e941b881170922254419a8a9f04cd045e1f882f3005f00bc026409f870613fc06f824b0906143201ac0350cae0e0c01a84ff134612a42468117013e051602e8132813f0dcc04f412f82e207da08bc0351ad6045c1c180f909fe12a4199814d120e08ac07f8cef091a05145718abf02e204bc122862f0b120b3c66d82c70911053609787bc828b0e0c27f84a90666045c07f822b162e00d408b8653025e0aac122412f99ca339a08bc383006a268c2468133006a045c14a88c907062b8c27f84a9058e017445b8af107f1045e01a838315c613fc67784a910fe0b1c02e894300c1027e1c18132806b123401a84ff070612a40a6851f0f021da43d88145101900d61c184ff013e0794254805d059222dc163848d095a144c28d8515022e0e0c04f81e509fe12a402e82c9116e1234256851305e633940ef83f9037200d40158a95025e13e41068c9b019d13e627c8b26825f02b41a2812f16d9145608b838309fe027c0f284a900ba0b2445b85290a2a33940ef81b90bd514a60f2838309fe027c254805d059222dc163848d095a144c28dcaf10b7d1456246809f095a315c0f28117070613fc254805d0a26257c54a8c9b09f2033a08bc383013e079427f84a900ba0b2445b82c7091a048c08b819b0b7e12542498489088a03fc1158ba88a270e0c4484505841a078407f41e58706123404f84ad0265027e1c182cd013e19840f280e30b5512b606f89db0a12120a254c4cb195d12660e58525029912361c1824909fe005c2864483895a301223ac0330f0511ce019851d108d11c602f8059152a067a159c2b316ad119e3e281670df5119635b82a50d51025e6dd8839012d118e03e86be8817147438443d3911a085449d42f1848e06aa16fc6f70e52083c38642cf98d22d42145ca13179d0a1e16f874102ce215a0fbcba701922cc20e6c251145506662f383f4824f07345f1410d83462be468740158896161400a82f913b22542085c63902d5022604487bc81e711340004021862a287c01040dd934222d419187f48123020c2638b0f17f1020e25b808303ee0fd41be828b055613fc25b84af09fa294401f82db05ee0acc247840b0f1e294a01fc00f007e30ec53180331481020e25b850509fe13f40418197048a17b431780f31461020e025808310c6178c51e408387e2140c179404b898e09440258083152e042c03483b517ca0764048889700be212a041c39104a2131c515804b072209440938bdf197e2f9c57182870106043431f814f0832036c06e82f718fa067c2c286a6810732fc143839115c6020c1e9819908961a9a0ccccbf050e0e4457180830832066206ec2cf05e2037221cc153024217f401a832c880b0f9c192c53d0b0d01fe46a87c911ae01fc34a41ab8356209203fc07d00fd0a7e192829e843b0c1c10e436386c60ea20e5c763039610e439c877e83971d9c21c87ae803f002c5f681cb0a021014005801d003e1e743f441cb80162fb42808c29068e290a0d7c0190bf20c42009c3cb002614d40e585f1035d10461e4844109c630ec20844598c1a2fb2228c94d11b1111e61885f9048e209212cc25912f110c60aa8aaa885711344a5442791c2254c4bc87e30d52229c069880284b30964453441982aa053c01040ff806603fa204ccef080f062c0cd43f9836e077a19cc48f08ca0d441ad8a7a866b094c24881de861f112c37c414d829a0ce43ea81450f290ac615c864682e705cc5a0429d837e351a13bc9170a3a24ba139cb5f061904e60bf813914b2336210fc54f148d07264eb886511020a944264101891a05d2054c5fb0e31026e2958730800f001c47640998996072204bc19b0c661994312809704b22f1204bc6030cbd01b622384108067275c054820d013601b40198169013100ce01980a9013601b46b2810080db083404d84eb00da025c55a406d956a))) (q (ReplayFast.packedGroup 6 0x25446b5867d006e3312031cd3500c500f600781d9007a1512026c30914bd00c601884f108c100c600a808b009a0fb4226803106a200bc21e800f06fe03e403880c70066022c33e84f109fe0b5408180a280e3003c026844d006219f41d080a280c7003c1bf8015004600bc64383bc809b0054017800f06fe00c41be8c95009a0f3425e867d1b260dd41d18950809b0df41e784b1097e12f433e84c7118a05b407c87150afe082a018c031002a022c1f7803707e20d4401784c7001e0dfc1ad8c09183a297c53d80d70c9a23140ac4031802a022c1f783f106a2003c1bf84ff09520d6c6048a5f14f61dca007c34500620d6c007843f014500fe57880f8807b112c0794031805e0d6c007844b087e00c400a8907007a25c4152834513a500f648383c708ee147c1a2808c8063003c225843f06b60a8a007c35b002a0d4403a835b001e12bc1a8801509620df4018820d04f212d452f834506ba08ac54f803d1aa610f40f485db0b221c0201ec4c7001e12bc25883f506a20d6c00a837d183a01440ac8b1500620d7411584b514be2a7c106827902860d144838d4708ca192c67c403186ba0d6c0078031000212bc25a801506a2297c54f803309620fd41be8c09009a008c01784c7091e049407485450dbe2f8c06781fd194601fa018c351002a0d74017834506b6003c25883f506fa3024028829b01f2307425a804d004600c4000803d0872111c13181bd163100f60ac8be3019e34c42528ca1037a217c5b84031868a003c1ae84ee801f00c41be801506a20d6c028829b0032302460e83f5007e003c01e8c41013100f61ad803107ea00fc0078a63194a00541a88a7b14be0d74026803d08c2018c52880eb075a28dc21e840113c5018e26384c303d608aa007c03f041a00c41be801506a20d6c028829b0032302460e827914f60fd452f835d098e003c26180990002068404f403f80620df400a835106b6302453d83f514be0d141ae804d0046131c01f800f0986000409380cf00c603fc03881b100ff0d741ad8001002a01441fa8143009a32e40278b8d087a109a038c02f015a17e4092848e80c7005403a403f80620df400a835106b6014414d8a7b07ea297c1a2835d009a008c2638001007e130c2bd807080630d441ad8015096e0f3c018812100c60e2c54c842502b1018e1ad8351002a018c03ac4390a89018e1ad84b7006201340318351002a131c25f85d3005e09d41ae804f16be01fa031c0c50166131c1e4802f00c60a5c07c406386ba0d6c1a28184806300c419681550a8900c6018804d00462bba028cbe107e901361ad8015098e013402883f5065a12dc25f84b100560d442e9405186b6179a026c35b0bce18bc01e8023077a142c06180cd03b602e400a8503087e112c0458907005e1e341ad8ce3098e091425e84b102ba04f407f828703ed00f6017834500ea0134226843f00a20494249803d030901561b88d9a80a30edc1a28a8d00a2013421f8063007a01d44838015005e337c26388c500aa099400785f6809b013454a8051002a00bc66f84c700be048c007895114d612ca03ac44b00a2013400a802f19be2a54091800f00ea04942c24075889600542638d6b0cfa138c1ac89d903e20554652834f03da174a028c02f068a066c2a2843f00a1018e546849280a3124c0928a8c809b275c02c8057076500f61538015005e337c045803d0bce00fa01ec0150116131c0cd818b0965005601187d917ee0e2401784c7007a112c1ac8585002a125411482f909ee12246528d1f160607c453181ed00c6221c6328536807b118401187d9071200bc263803d009a230c28684b7010609141368132809b00f432980230fb20e24017805100ea013462b813300160a5417a82db03ea00d404880270c1a09940de83131b35024601780230fb20e2403a813300a20bd4026800b03ca0b6a03ac02f007a35ac02880230fb2063c53e849280a3008c3ec8bf7071200bc17782c505ea07d4030403d80461f645fb802f007a2fd416283f103ea2a5201ec0510712064401e405180461f641c4802f098e230c28682c5010600f643181170929008e2638023007a01d422683f100a20e245fa858b0a1a0004041811680a30eec028407f80fe223c569405180ea00f4028842b00ea008c22685e70669014603a8023089a179c0288a25081101d601184c70776125403a819b031623142868c450672003a03ac4950776008c0cd80638316020c677403d8896018c1be8585007a311c00782f718c900f622583bb092a00f401140638896008c25b83bb092a00f620385a280470d74017812d0256008c013803d041a00cc23a8113037a098c1ad80c907720d141a880bf1486075c47384c1097e01d404b82bb048a073c1758215016100f61dd8063004604ac01e80c9019609945a340638046009c1dd803d037a088c05f8a5c807b14042544023807a03fc24983b9025604b406483bb019602dc1a88063033635ac01784c7118a099401182010121018e07f8a4119de124c0178063031e2bd2048c0f903c6241a031c2b5026500f61dc812b025a00bc1dd85a906b603240658345016e0d44048803d026603fc02e8a4104a633ba01ec0911ad600bc26388c5010615b407f826519de306c06e80f903ba05741008d09007a05b417785e5168e04c45d08b0100c6028429d8c590a86) (q (ReplayFast.packedGroup 6 0x1212020c4eb0076289c01982b91482003422182850522247454f80bf165201dc121828500760034148891d09d6131c1e48443017e289c01982b914822a7c5948073056e29d46228cfe8077289c1e484430076110c019815f169d009e0208027008f0d741864041804e366c013888e806f054c1964027844600cc013819519a9009e0238085008e02cc0198223008e009c05c8a41006e132c5a28b7910d20d5c06a81b308a61cd45a74027808e02e411181690082011c0d480331482132c13881ff09ce009c04f88ef015e03b45a740af8576066c253409f810a011a020c0470066088c0538041010b02cc11740278446029c0d484cb006613ac54f8271015e091c4ec8041045e009c04f8085090d01061f8804102ad02be11181a900660754029873d015e0fc40068bac808f031427584e709da03ec229845511de003c4c8804681f70aac11180331971031611181a90996205c1038839018a1404123811304e204dc40f40c5902e088c0198c45032a2c5a056caed05750286140814900fe04cc24f84a107ce34dc20940918cf2024c5b2407f8122085410c80a100fe24da050c8fb00ff01fc1ad81ac80ff02b4094807f0122086410a80ad124e238421a80a1099623fc07d81d7018a0c0c0e784ff1a92198c5ee893308f223c20e7c0ad018a01fc0488219042a249c13f8435039e1c8400182a50b26163c48389331826209c15f85ca83af0d140d6c0ad1a9903ee21a80910432085449d824f049a091c35287991146051c6be87910b5a242c6a68c631516034406980fb039d02b6106835d0d3a024410a827706960d7404882151a2e0d741af82a5061902860d680a1089e03fa050c0910142086410a820d0fba1f2434e834b015a1f5a0d6c20d035a1a7407f41ad835a0d7c07f41ad8122028410c8215041a1f743eb87c911ea02b615287ce80ff01fc051c00f1a9901fe0078091042a083434e844b11ea0d7c0d6851d00fe245a048c09108ea0884051803315ee20ca048c35f014600cc048884e814702b4051851908e9028e1ae80a2815b028c01980ad06ba0f4a051c03303b6028c10681d711161a74441834b054a219a051c1db03ae0ab4019820d0a3a21d434e80a283b711d428c80ad08e9075e019852714e1028605081d70422086c23941d783760d7401e41d38a3a21f20e7c03303a620ec10d87bf0a3e073a0e9c219042a0726488835d038614743f941c3922617fc4f781c9038625520e7c9130bfe27bc0e784e70392255411284cf1b19073e3aa886f039e17fc4f781c912aa08a462589e502ce04ba0e7c215122507266a881d309c60d5c4d381cf12461114038866913be072448941cf93da0d740e741d393ca0d2c15289be839f149c4ee41c386b2070a0e4c7fd1aa61d541af895504fe072443789230696279427989be83931d5421a814906f6356c2b189e90946018c1f289e4838714ac4ee41bd89d21bf20dac9f10eae059c43841af9a26022a0cac5e708b10646049818f9782241a0c2c94112a625c410e895882f31eec11f415d801e3452063c0db018d0546076803309ea126c24b8b68828b27ec0b38874808300340208b8c827b119c407413382920a040e185630aca128c202413182ce08440fb412d93a2220c4da876f06060844116412b8da601f44da402f805e1b02093c51f121104860b38852822f00cc13140f784a203da086c3c106f6052420f8b68821701f4081c149038e1854192856481e713dc65c40e9841e043206ec6550215035e1588a2681ab09bc14f40c7836a184a062c033042d01ae0358126817f0f5434040b189a2096a056c033147102860198bd8813f13040f340998a020f2426387d100a2054418881b1035d007e27e84ff003e1f9a048c51f1065016e3e6884f11ba003c5754013807a0d7c0f880128097027c41e401380b6004c68a804b04560d2c04880a11356026426e84df10c102666818099069606543e8816f0146098c05f80ad01621d34214841a817f0efc24e87bd06fa17440a182790ad631c444d856517aa1d32058c0ad0e9a10a422f40ad860634a464582790aba2ba419640a3869621ca050c01300960d5c115409f8a3e21e204cc34b10921ccc228895709be226c2b585d106061382048c01301220cb41be8155079a0954555817881233454009804b012208aa04bc3c71a51024612a834b02f202443de84bf184d02460bc824904f209540a18155184e2a040d082891356192c0488a790b3102460bc800318161abc20686b280ff236c152890480971f440b781f71a9e012c0f084b5011a01fc6138178811b098c6ac8249155204fa03fc28b00b71ed44ff40139a2a112c21f863d0456004c19b816f03ee012c2de8525159a1c92025c05b10ed004e21f844b082e09e41f583f102e207dc03f801310ee059c483401381f2007404580131356012c68183230d1101fe3af807f0116012c344407f8ebe007403ac1d3135501c62088d6a80c711145824055850a191a01ec03d00661c2469e86f2807b00cc3e9883d04361f02018c14b02fe31c42b180ef199500be03e89aa804715f4104401d94aa022a00ac3891189003e007837f0046051400a844b006210fc483844d00a900561ad800f002a0134031837f007a131c461802f003a002c3dd899d0242091c4628c30805f003c1bf8015009a018c1ba83a3005e) (ReplayFast.packedGroup 6 0x49c02b8013189209340a98089006e217c61c4013824e12c40f0800f008a01440094057808a014409384b103c212dc00780570027089c0094057824e093401b85f705d230e2028c127098e231402884b107960784114800080a3049c1fa837d02a600046dd811305c60fca022c12703f21eec0228501049200046c88611079608fa022c12703f2003c01fc16500250066007800d80fe0db401e4005824e003c4eb80051ad6254402f8471046900160938a688003131c00781270fa209240008005008a003400c84bf0372288401f40198492049c3e8800f046e0be429c816c801b131c00781270fa2092400287d1013205b2002c005003207ec006805700b20ec2022c00f024e0924000804500b6254402c805080b7041420782f9046d0146000812712a2017c54a4045801e26ea000c1270fa2131c02281b1000214040328095097a02aa022c1270fa205ac07c8001024e01446b5834907ea12f4258805506762c1c1a580bb01fe241c0ba80450515014600081550492049c3e884c7104a130425a84bf06fa00341428055067602ec47a80b701fe2c5a006c825097e12d455980fd150100060938001001a00fc0288ca5096a0924554840f08fe04fa028c001001a049c1be827907ea0924007806900da01443dd8361033212540b187f9034212d40f0850501962bf4007805d00b6035c67081771639016e007836102860f6c05780850852114402d8167012e0ff4045851f1a521fba028c249024e0144540406d80d2049c006800100a23564244806d04ce015c0db808c80db003c3dd858506c101a6006812700020df4007845d00d21eec137866706c101a613081b100ca049c02883f50a02003c26384190486036c03b806f00d207cc03c403f824e1f440b681270fa205ac09383f506fa14043e8800f098e01940d884eb153e11ec1ef807703be298c34e8360801b049c000805106fa0fd412487d1050a00fc540816d1876298c006403f800200fc05184e300d900fe093800106fa0a140288249007e16ec51081b701b6301201fc12700020df41428c8d0ffe014402e82490fa2003c04880931ab2099c02b831b036e02e401f4093800232343ff812700a201743e880651442024c05c80a2812703944fb4091824e0df4142843107e9000625f8001184d0076065801c810f0354408401d88d20db2000c4c7118a021c6ac8249097e2aa41e684bd00ba049c4748001003a0e0c09a80e5083200a60cb885f0659000612484bf155212f400080c71441007626388c5010e356412484bf1552049c007801d06aa0e4c0148652803b12c428084c7079212f404385d7024e356447488c500ba003c1b0838d0c760ca41968055003a0244049852501da116c4818918812314640c7402987920f342588c3707de0af40668028807f12245548261007e05bc0c840878792049c4a84085810a0574325809e80f3179c4a44043806a19bc02e401d86aa179c0a1800f067e0ea4019849500f2010c6dd806503de0074048842680f3062c19f87bb06aa179c0a7815508de003c263830b123a106404380a700f203ac28683290b8a0df45af863b077e114428c8184824f003c4fe4113879636f42d38a1d14f503ee09389d081af050c06b80b30fae242442081c50d3d035e00780d681bf112c238830e81af345428f80d5825604b2057c0bf04f2112c02a80c5001e131c06a80a90476092c20683b5104a0ddc0d0834b010a02bc10984df17d60f1c3ad40d58ff2112c02a80c502e2003c1ed80d5068e103402d834b0552059c1cd8b7e81ab01fc22580551972032c65b40bf88960154062837d096e12fc05f850b02c62d7c1a340c58896003c1a580c5070a0ea45aa82b3073503162258a431532151205fca99033502e612485010b46003c1c940b5994e113c01340b399f60d744d540af801e053204bc2a511be025c46b409f801e0fda045c4dd034603d42ae85690661021600789aa80ab179c155832c80831464458401d810a06ec1e4801d0082050404f4041810a00cc01d85db0abe0f2400e814318e2015426384eb029e0b44020850313e6130a02ac03b0bb616746dd80b50c36188c30e861715b20e743134041879200740a780410286021401d85db0abe0b4402a80eb011610fc33e87bb06561b3420c408b806600ec2ed855f01150106278804100020f2400e80330076050c2ef854d01da14840be84d480ab0f2426384eb006611ec02a84c2813f00cc01d85db0abe050c045cc7104ad015626081a1189e08f2020c355008214941e481af028602140dd803b0bb6157c01980550a0206c454f8c31110e0c6404f8c0501be022c0e3409f810a0f240d7852500aa092c01d85db0abe050c01981c70376022e28c832680ab00cc01d85db0abe050c63885231a06003c12b4041810a00cc01d85db0abe0f240d7814318e2110c2c8828f06fa09e402080650c36302c30c4041888603b427580d714a20f241be827900aa010414785250076176c263859115720c0418e833c810b02140138223001902166788073801e2ac2020c1551a12022a01dc0ed006613d4292851909e22ad46a6800f1252060401d8d471b06054201dc341004d00361e4844306fa110c58d8d33050a00ec0068291123a13ac26383c9017e09a45258033144e0ae45208b2914ea0adc2d3804102b22b0c0cd82651056)))) (q (q (ReplayFast.packedGroup 6 0x105c247846f08fe037439a8341083e036a01fc249127e2d12001cc6101ca000c0a48043007e037c29840e7849202140378015001e265466180f081cb31846c38cf90a8e02fa070cd4d188a0eec03440ab8a02045c5204003800602aa00fc003003d037e00181bc81bb000c48340db8006074206bc003086503560018d9e818f000c24040c58006041a05fc0031ae102ee00181148173000c6bb40918006182a047c0031145020e00188f08103000c3cc4077800624ea039c0031411019e001888c80b7000c40d405380061a92021c0030e810106001872e807f000c3a3403b883a00a201ac38900e90086051816080231ad4358400389e235340398b0d000600cc08e40038006008401a811d01da00ec2ed85af007e0104008403f817200fc25c8da7004100fe08e803f0042016c1a68d4e807f008400180430022023c029803f0042000c02180110076176c2d780ed16ba09e456b88150292149439540538042000c0218011071e022c05c40438076176c2d780ed006a0084020c14307d209f41aa8028807f00d4076803b0bb616bc1f4802104fa00a41a68add1a01008608e84f119f203b401d85db0b5e00840a18203006b14940018abc804300ec2ed859115ee00a401080350089008605c80030022094404140038172047407680030376008401f8501049206c40208ab100ee010c5cd8066808302e4316803f93ae014c28c803f017201041c184ff030614945f8806c8083047401d85db0b222bdc014896f09a6000c2af85af0bb203b40d28c7b00f601041e18ad70a4a105413c8301010202ca020c11d0076176c57b80290b2225bc01084f10a4a02cc1a88a00807f0084001811d0076176c2ce85710abe17640ee82dd0172011401f8091008202ec18383c3078a146429286d701a631dc1b5825f0586160c2bc4041807e010428c8003023a00ec2ed855f067e31c40a4875080a714940464041823a00ec2ed855f000600fc63881490b222bdc014804513c21eaa01fc03f0a460d44681403f823a00ec2ed859115ee00a402289e1008100862788021156900d64f0850e804313c40948af70052047401d85db0b2202e42788d4f01c201144f08cf8800733a405c811d000615bc5fb864e80070474076803b0bb616bc05c8ce9049a014c0a18add0006016c5a2807b007e00ec2ed85911052011460c89b6800702e4674811d00061e8c165856e800733a402d8283051a02e412684fd156201dc08e8003006a0e0c16683d90c0e00841e880be8007047413c803b0bb61644022800319d2016c05c84f1007e093427e8077135102fe27e871f062a337451a85f10e2a308c2588089041502ee2698342817302ec15080b919d102ee05c811d0076176c2af85af01da00cc27883e3093e0a7205cc11d0076176c2d780ed0172149428c879b126a2b7c39840b980b6047401d85db0b5e1494558860f0a321082057c1dd04ba22b2055cdb50d05029e13d8028813f0e2c03440999962011204bc0151a9902565e98bd106ca2e92049c14b038d023668b835d0119024663881430c7d02364a3890a80b7009c02d4017802e22fa045c0170399022600b85d6810b005c4614083802e043a03cc017152101de00b8bdc80eb005c5154071802e2f9201cc017007101be00b813a80db005c286403f86a600fa034c0171189019e2788cf500ea33ca02ec3830089016e28c805b00262aba02dc11d1619016600b83b480af0bf40144045808a17fc0e4405582ce03a2023c27f0051011628f81c2802b005c00a401b802e091c280800f1186109400d4017808e03340228017158d014628f80b2809b26b403e86c8808f28ec00bc051008e013401484c7098a10b400b843d105d0146028804d098e13146b1804d00a9014602684c7098a132c02884530e6a293c5738bed001205b455b8403120e145c0668ad480a30134263898d098a115c00b819a808f131c265818302b6060c0268507098e142426284c900a2015c3178ce3008e296c08382330021015e0c184c7098a132c24c8a3280a30134028805594c2338c5274051809a131c26284cb087a072c52b8ce3146501361ad8db0808f141c18f4045898a132c07f403f869a353201bc0c919c62dba014c04712950076093801c803f1de40a38a14803b1f440a985fd00ce0fd2009c00f1a9a001600980050335006604d87608027112c24a4005800a00641e5812700a207e400040058032049c25881e106be015400287d1079205b400e8012800b0d7c00c80050796049c24a83ef0b0a0f24092826502ca02fa002c01907de12dc1e584c7097e12c400285851a4a049c24a818d05da062c677800f06ae0e4a002c127003212dc00784c703b2001460b802907de0d7c02a8272800b00641e584bd0a1600141ba801907920f2c2d285848033049c1fa8a6902ca006427f84c7182e0d5c01b803f024e0df41af804d14f630240f88585092a037c09a85a7024a039a00cc357006e00fc09383f502a60df4007816506be066400f839305d2098c2c280dd06be00641fa804509c6139406b84f701e60d1c145404583c2032c577401f82ca0d7c01f85a304c6020c00f403f824e0fd40a984c7118a0144000838d070205e201bc0370bba014201bc12711d20d7c03881270332098c1fa8495015e09ac0624013824e003c022805100260fd40a9803e8027) (q (ReplayFast.packedGroup 6 0x1f400886a30d1a16642ac8378812f03a44d5807d0d8902560148bcc812301fc048409380fe0b7a048c71d00fe1bac1078704811f0274167826a810b081c10081b11889020e03f807700790206057825d10b1000620b8000802f005c1494079872e0e74002402b8056023203bc0e909a900063bd800080eb23a400040738d3a0002011c023000101ae273800080cf138c00040638882000202fc4490001016e222800080a707840004051844e0002027c25100d900ae03f80330109001e2a9802b000e0a4c3ce8be68033007c00c404986b20002022c52b000b000449c800513f201140768760808b00041ab80010086345426d8939000a27e44d58047008a1d840a4810b0d8e01644c782030b6a16dc29e8559037e128418e4045800224e400289f91356011c0218d151a061d84000800513f2247c10f80cf13fe018c5014043800208a400e40418d1a04c4367403f80fe011c081403988c626aa01bc5611815009e07480570e7d00866018000803b000400f80370042007428e807f0135008600e807f003e0d9a00ec00106be00740138021168d007600e8262804f0004013801f006f02d449c403593b20002013c001004e007c01a826b0d3a24e201ac001069600b401383fb07ad00b61af8000804f00041af801c80430084114800080430324671801d004e098c5b8801d004e02a403f8036803f0d74000401d848e009c0d5401b9a2a147428f8917107a04343924017802624e2000cd4d06a20002007c30309b21052000cab5003a006c00b8d471a9a33e428f801f001e1b0c2cc88370ab2008468c800100f2035402d8092804335340078837148e02b200ec01b002e02cc03b8ceb003a023c4eb80c71a9a0c0c26c800f106e007c2c78c8b07820f0c016401f93ae302c063401d816600044eb808d0606020400b8ceb00363534007883700f2052c05d8d81007e0c8200dccf91a9a003c41b835b008d005e00d80010042353467c801f017e007468c801718c200d406d80df0bed00d66a6800f106e0f0c00f80bf13ae031c18180ad0582355411884790b2a10dc076852d04721b2a00bcd4d001e20dc1268001002d0076010801b19f2007c05f8d4d001e20dc4eb80c7049a000403b808f006a318400bc075003a005c0218d87104e034c173403589b2003c41b80350bee08c406d403581be0e7402f401f9a9a003c41b89d7018e0c0c12680010aea00d408480db01d631846c383c3003e01dc04784d9073a034c6088a870446281a00fc0eb01b634640698a2d019a2a1a00dc01b00720354056851f1a9a33e41c4800f0efa20dc00f8d19008a31845378040808b22e46bf813880831b6c007801f106e011406e831700a2019a01cc0b10072013c6304039809202cc00d84fd007210946a64039811e0204020814700ee014c02280dd159635342d6856918c600e4503805186b6009a022c827057e011406988b30b3e183c2ad804701da0fa2027c0810082051c0598049011e05fc0c385570aaa156c2368acb155a2b6c06e83a7008d01260c9801b815a028c41b804900a2013c041808113ae031c6a6801b0606051c140808f085e318403580dd0782107c41f406b904e183c15f82e1014d013e28f8049815a30cc63680770a5601cc0078837003e035c6398b9f0aae1274532403983ba26f40478081018a17d4016c0dd177a3182010c07f0159007606f80748017140452080a5015600cc0548a42800700a45a440018002353406f806880032ad40018cc90042034400088370016318404f801d005a025c4eb80b919f202fc2098c150bd100761248501003900b605d851f01f9008655a80031679002e55a80031906000404f82490a02025422e86e315c2309c120847d098212d40dc8021001600b4088811901c601241658039142101260bd8630805b2b8464185aa801711f4124850100920b64036800b01c9008655a800308ba309c04f82490a020084024802c804301ac00ec82d1a99002e027800b0c61000600080911a8e007455a400183762ad40008c43004103f602d8c6c816303f46a640a78166029c18e404397de037402180ff020e04140568281060a0f04285841f12c20f842d68d8713ae031c03d8c1301a602c41b483ff073a06840d381d50446019a083cd4d071202fa082cd4d070e33e207fc0df1a9901e603c8d4c812329cc048407980f220da04fc09f1a9903f6007883681f3011c547405b80b601f436d40f38a3e0232078c0f1007603bc38540f18e1a03b443d4029855e00a2077c429005103b621a802881d30bfc01440e7854a00a2022c2cd0089038e071804481cb0dbc02240e1870a011206fc37f0089036e27f8044819f01fc19740c580fe226a060c07f1681029603f8a40813b01fc5a3409580063322017c02f1a29021e28e8086810b1c1c10786ee80df1ca43eb8921113a0cbc49540658a560232030c14b0126158c077818880bf0c141e185331afe0292021cd19011d00fe1f38599093e362200ac2fb0051000e6a68249010a0114280882d00de005400780e10006017c130811f0236048c01f80ff0456010c03080950182027432e80ce80c30d6c0624043849202140378015001e0b5c169817b01e100fe001826105e1000e124808500de099c0328061007e0924042804500de005400788370a0220b407380430006351a021c00f106e) (ReplayFast.packedGroup 5 0xc2012c0030215008600180f4803b000c32c40178006192a008c00319a100360018c70800f000c0e0400181960002002c0510001000e1068001803e001c0018011016e001403a80330001000e0028011006629040018b17000a005c00684c100d6022200bc00500d631141024003800a00b40088033130601ac0d882070006005c0b64011805a338c002803301922dba006c00500d602dc042400b803e24e2004c0e1009d001e0398938800b001c033800d0012001c0398011003e001401a89831356275c00e8d15004a002c013805712fe23ac4298021130d009e43a891b13ea00844e3400b87220944211800b00d9009600e803d033a056c21d8bb2800b1c9428f80048043011c6bd8378801314ac004400d80be014a004c009130602ca004c00700e6007c0048399005a00844eb808d00e6105c0318527124a011c0a48036801300e4003c02d003e00340128013000e260c14c4007803e001c0048002804b0024013812e801b007c0148025001a12aa014c0110722007c003800900160074009804f00b2056c1318171005200ac0548b4680570404015402984c605cc0548bc6804b01dc006c011000e002c038819d0181002600e800c800f004400f801d005a260c06180c919c600940098007001200f400a80908013260c00f8011005a275c06180c9004a338c0098007053200a44d58bed001205bc0fb81b5127a2eaa014c0150052098c01f402999c602f404c80d906c6099c04a885100f200a45e94027805e010401380e902422622020c4d5132e059c42a402f802a015c0a284d4804b2fb401285e719c602f4017801d01062e0a01fc081012900be0ce80f7009d00464c180108057098c0474011802200d40088013005e33f400e802b00fe05c40fb813d007e030c064804100fa2e4a01fc171002200ac016807f0026067c253817307e2000a017c011005601fc00f802d006a275c00e817103ee03a468a89ab0d1200a427d88728057004400984cc8023007c00e801100fe00b44eb802b0976135403980e70125004600f8011005a275c017839f00ca26ac026867f01f60154077803f13990156046805501f501961cf801d19fa03c468a803f00c900be0168011003e00740b881f7005e33f4043807d0dfd021e1d58688805f07dc4eb801d005e33f40438d1500fa039c34340878f8601f4345402f82ce021c017401180e6019c00f8053082e017c4eb80110732013404b8cfd00cb0194438867f138101960e9867f00c9025e01f8cfc809b007468a4039803a01cc40c4011803e01cc1cc801f00e6019c029805f003a201400f8011007203a40264011803e275c04b8cfd008e))) (q (ReplayFast.packedGroup 4 0x164001879f0002002c5de81490166011c076801d114a227c6d280050045001e4c181490166105c02d805f008e00943518059003a2282001c021000e260c00d879f004200040a4800901660e4402c889d001a158c2518003008e03b4321802901161e5a001c003125d001e00d892f0022000e28e8049122d0006004802100360004394879f1306002c5de80b300321cac33583c300fa001c1d781a500060e2438980690db9000600480210f3e016400b800100162ef400c872b0e260f0c0d2800700f6009c54b86dc800f260c059800713ae003a00bc01b0e510056245800a801300b400f80088023260c059804700361e7c394869f01da0092004c0210016002400a86008013260c059804700361e7c48b88eb00b62ef448c8011002e1a6c2478725001211bc0768962802f260c059807d01421c92008c98312320004059879f0f26052c0088017173201ec013869b0132340a010c929003e346a00dc01b0026007c68e401b80560014010801b108e14ac00f804a80370fec00f801a801f0234007855c804300b43cf802f0042275c0794021808e00ec1e0801902920082017c79f034603e2009c0130015002606d80088057260c67e4023803e345401680230a3e2074381884301da033a010c6090041000e00180608053000c03740278006) (q (ReplayFast.packedGroup 1 0x2cc0108009002a00040a48003000e002c5de8005005a011c07680250d420f0c0678aad17321a442d6805d08da01a45858510800b00b44c180090042) (ReplayFast.packedGroup 0 0x2d0086004c00f80010a3e0112000c9830f3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22039 : (runProg 6 (evenMask 217) (s22039,get4 s22039 0) p22039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h35 h40 h64 h76 h84 h85 h87 h96 h99 h104 h108 h118 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u40 (R u8 (R u7 Z338 7) 8) 40)
  have u4 := (R u40 (R u8 (R u7 Z341 7) 8) 40)
  have u16 := (R u40 (R u8 (R u7 Z343 7) 8) 40)
  have u24 := (R u40 (R u8 (R u7 Z344 7) 8) 40)
  have u12 := (R u76 Z546 76)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22039 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5398,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1388,Z5848,Z1388,Z1388⟩,(R u35 Z2623 35),Z4236⟩,⟨⟨(R Z462 u12 12),Z5501,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1729,Z6244,Z1729,Z1729⟩,Z2863,Z4946⟩,⟨⟨Z692,(R (R Z5616 u96 96) u127 127),Z692,Z692⟩,⟨Z2083,(R (R Z6737 u4 4) u24 24),Z2083,Z2083⟩,(R u126 (R u121 Z3157 121) 126),(R Z5088 u84 84)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5724 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u126 Z2380 126),(R (R Z6974 u6 6) u85 85),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3647,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5420,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1412,(R Z5871 u127 127),Z1412,Z1412⟩,Z2671,Z4404⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5518 u96 96),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1763,(R Z6340 u16 16),Z1763,Z1763⟩,(R u57 Z2947 57),(R Z4987 u96 96)⟩,⟨⟨(R u71 Z749 71),(R Z5638 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6793 u4 4),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z5118 u84 84) u96 96)⟩,⟨⟨Z1235,Z5759,Z1235,Z1235⟩,⟨Z2428,(R Z7238 u24 24),Z2428,Z2428⟩,Z3738,Z5266⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5438 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1497 u85 85),(R Z5992 u4 4),(R Z1497 u85 85),(R Z1497 u85 85)⟩,Z2694,Z4592⟩,⟨⟨(R u76 Z586 76),(R Z5571 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1879,(R Z6472 u85 85),Z1879,Z1879⟩,(R u121 Z2963 121),Z5037⟩,⟨⟨(R Z859 u85 85),Z5661,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u108 Z2273 108),(R (R Z6829 u4 4) u24 24),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3428,(R Z5146 u84 84)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),Z5796,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2509 57),Z7630,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3803,Z5320⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),Z5474,(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨Z1591,(R Z6094 u6 6),Z1591,Z1591⟩,(R (R Z2743 u54 54) u61 61),Z4724⟩,⟨⟨Z638,(R Z5596 u96 96),Z638,Z638⟩,⟨(R (R (R Z1949 u6 6) u46 46) u54 54),Z6618,(R (R (R Z1949 u6 6) u46 46) u54 54),(R (R (R Z1949 u6 6) u46 46) u54 54)⟩,(R u57 Z3034 57),(R Z5071 u84 84)⟩,⟨⟨Z915,Z5695,Z915,Z915⟩,⟨(R u108 Z2289 108),(R Z6871 u4 4),(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3566,(R (R Z5177 u84 84) u127 127)⟩,⟨⟨Z1347,Z5828,Z1347,Z1347⟩,(R (R Z2581 u54 54) u58 58),Z3864,Z5356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5402 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1392,(R Z5852 u127 127),Z1392,Z1392⟩,Z2646,Z4296⟩,⟨⟨Z472,Z5506,Z472,Z472⟩,⟨Z1746,Z6260,Z1746,Z1746⟩,(R (R Z2877 u87 87) u127 127),Z4959⟩,⟨⟨Z701,(R Z5620 u96 96),Z701,Z701⟩,⟨(R u121 Z2115 121),(R Z6765 u4 4),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3206 126),(R Z5095 u84 84)⟩,⟨⟨(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54),Z5733,(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54),(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54)⟩,⟨(R u126 Z2388 126),(R Z6993 u6 6),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3675,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5424,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z1436 76),(R Z5962 u4 4),(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2676,(R Z4442 u96 96)⟩,⟨⟨(R u76 Z525 76),(R Z5531 u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u39 39),(R Z6356 u85 85),(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R u35 (R Z1790 u3 3) 35) u39 39)⟩,(R u121 Z2951 121),Z5000⟩,⟨⟨Z788,(R (R Z5642 u96 96) u127 127),Z788,Z788⟩,⟨(R u108 Z2173 108),(R Z6797 u4 4),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u64 (R u62 Z3279 62) 64),(R (R Z5122 u84 84) u96 96)⟩,⟨⟨(R u121 Z1265 121),Z5772,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2448 u127 127),(R (R Z7434 u16 16) u24 24),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3756,Z5290⟩⟩,⟨⟨⟨Z292,Z5447,Z292,Z292⟩,⟨(R u126 Z1535 126),(R Z6008 u4 4),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2700,Z4644⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5580 u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1902,(R Z6500 u24 24),Z1902,Z1902⟩,(R u126 (R u121 Z2997 121) 126),Z5044⟩,⟨⟨Z879,Z5672,Z879,Z879⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6840 u4 4),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3458,(R (R Z5156 u84 84) u127 127)⟩,⟨⟨Z1316,Z5800,Z1316,Z1316⟩,⟨(R u121 Z2535 121),(R Z7704 u24 24),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3823,(R Z5340 u96 96)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5481,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z6158,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,(R (R Z2767 u85 85) u118 118),(R Z4905 u84 84)⟩,⟨⟨Z647,(R Z5600 u96 96),Z647,Z647⟩,⟨Z1968,Z6712,Z1968,Z1968⟩,(R u121 Z3058 121),(R Z5076 u84 84)⟩,⟨⟨Z958,Z5699,Z958,Z958⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6893 u6 6),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3572,(R (R Z5182 u84 84) u127 127)⟩,⟨⟨Z1365,(R Z5834 u127 127),Z1365,Z1365⟩,(R (R Z2586 u54 54) u58 58),Z3880,(R Z5372 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5411 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1396,(R Z5859 u127 127),Z1396,Z1396⟩,(R Z2663 u99 99),Z4364⟩,⟨⟨(R u76 Z480 76),(R Z5510 u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1754,(R Z6294 u16 16),Z1754,Z1754⟩,(R (R Z2926 u118 118) u128 128),(R Z4966 u96 96)⟩,⟨⟨(R u71 Z733 71),(R Z5630 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u121 Z2123 121),(R (R Z6779 u4 4) u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3220 64),(R (R Z5101 u84 84) u127 127)⟩,⟨⟨Z1119,Z5739,Z1119,Z1119⟩,⟨(R u126 Z2394 126),(R Z7014 u6 6),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3708,(R Z5239 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5429,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1464,(R (R Z5972 u4 4) u16 16),Z1464,Z1464⟩,Z2680,(R Z4462 u96 96)⟩,⟨⟨(R u76 Z574 76),(R Z5550 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u35 Z1821 35),Z6416,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R u121 Z2955 121),Z5018⟩,⟨⟨Z811,(R Z5647 u96 96),Z811,Z811⟩,⟨(R u35 Z2204 35),(R Z6808 u4 4),(R u35 Z2204 35),(R u35 Z2204 35)⟩,Z3339,(R (R (R Z5126 u84 84) u96 96) u127 127)⟩,⟨⟨(R u121 Z1274 121),(R Z5778 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2452 u127 127),(R Z7504 u85 85),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3778,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5455,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u126 Z1546 126),(R Z6024 u4 4),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2714 u84 84),Z4676⟩,⟨⟨Z599,(R Z5585 u127 127),Z599,Z599⟩,⟨Z1914,Z6536,Z1914,Z1914⟩,(R u57 Z3020 57),Z5049⟩,⟨⟨Z899,Z5683,Z899,Z899⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6847 u4 4),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3519,(R (R Z5164 u84 84) u127 127)⟩,⟨⟨Z1331,(R Z5810 u127 127),Z1331,Z1331⟩,⟨(R u121 Z2544 121),Z7742,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3835,(R Z5344 u96 96)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5488,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1695 65),Z6184,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2826,(R Z4919 u84 84)⟩,⟨⟨Z652,(R Z5606 u96 96),Z652,Z652⟩,⟨(R Z1975 u118 118),(R (R (R Z6719 u4 4) u6 6) u85 85),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3071,(R Z5080 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5703,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2332,(R (R Z6937 u6 6) u16 16),Z2332,Z2332⟩,Z3591,(R Z5188 u84 84)⟩,⟨⟨Z1373,Z5838,Z1373,Z1373⟩,Z2602,(R Z4136 u84 84),Z5383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5416 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1403,Z5866,Z1403,Z1403⟩,Z2667,Z4384⟩,⟨⟨Z485,(R Z5514 u96 96),Z485,Z485⟩,⟨Z1759,(R Z6310 u16 16),Z1759,Z1759⟩,(R u57 Z2940 57),(R Z4982 u96 96)⟩,⟨⟨(R u71 Z742 71),(R Z5634 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2131,(R (R Z6784 u4 4) u16 16),Z2131,Z2131⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z5114 u84 84) u127 127)⟩,⟨⟨(R Z1128 u118 118),Z5745,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2404,Z7092,Z2404,Z2404⟩,Z3715,(R Z5245 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5434 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1476,(R (R Z5984 u4 4) u85 85),Z1476,Z1476⟩,Z2684,Z4506⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5559,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1860,Z6448,Z1860,Z1860⟩,(R u121 Z2959 121),(R Z5028 u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5651 u96 96) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z2222 108),(R Z6817 u4 4),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3422,(R Z5135 u84 84)⟩,⟨⟨(R u121 Z1280 121),(R Z5788 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2487 108),Z7540,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3786,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5463 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1557,(R Z6068 u6 6),Z1557,Z1557⟩,Z2719,Z4700⟩,⟨⟨Z628,(R Z5589 u96 96),Z628,Z628⟩,⟨Z1922,Z6580,Z1922,Z1922⟩,(R u57 Z3030 57),Z5054⟩,⟨⟨(R Z911 u84 84),Z5691,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u108 Z2285 108),(R Z6855 u4 4),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3531,(R Z5173 u84 84)⟩,⟨⟨Z1339,Z5819,Z1339,Z1339⟩,(R u121 Z2551 121),Z3858,(R Z5348 u96 96)⟩⟩,⟨⟨⟨Z436,(R Z5493 u127 127),Z436,Z436⟩,⟨Z1712,Z6212,Z1712,Z1712⟩,(R (R Z2849 u23 23) u39 39),Z4931⟩,⟨⟨Z680,(R Z5611 u96 96),Z680,Z680⟩,⟨(R u71 Z2023 71),(R (R Z6725 u4 4) u6 6),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u108 Z3117 108),(R Z5084 u84 84)⟩,⟨⟨Z985,(R Z5707 u127 127),Z985,Z985⟩,⟨Z2345,(R Z6956 u6 6),Z2345,Z2345⟩,Z3608,(R (R Z5192 u84 84) u127 127)⟩,⟨⟨Z1381,(R Z5842 u127 127),Z1381,Z1381⟩,(R Z2612 u118 118),(R Z4184 u84 84),Z5393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1389,(R Z5849 u127 127),Z1389,Z1389⟩,(R u35 Z2632 35),Z4248⟩,⟨⟨(R u76 Z467 76),(R Z5502 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1739,(R Z6248 u85 85),Z1739,Z1739⟩,(R (R Z2873 u87 87) u127 127),Z4950⟩,⟨⟨Z695,(R Z5617 u96 96),Z695,Z695⟩,⟨(R u57 Z2086 57),(R Z6738 u4 4),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3198 126),(R (R Z5089 u84 84) u96 96)⟩,⟨⟨Z1076,Z5728,Z1076,Z1076⟩,⟨(R u126 Z2382 126),(R (R Z6982 u6 6) u24 24),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3663,(R Z5209 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5421,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z1423 76),(R Z5872 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2673,Z4408⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5519 u96 96),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1764,(R Z6342 u16 16),Z1764,Z1764⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4988 u96 96)⟩,⟨⟨(R u71 Z751 71),(R Z5639 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6794 u4 4) u85 85),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3276 62) 64),(R (R Z5119 u84 84) u96 96)⟩,⟨⟨(R u57 Z1239 57),(R Z5760 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2429,(R Z7343 u24 24),Z2429,Z2429⟩,Z3739,(R Z5267 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5439 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1498 u85 85),(R Z5996 u4 4),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2695,Z4596⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5576 u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6484 u85 85),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u121 Z2964 121),Z5038⟩,⟨⟨Z864,(R Z5662 u127 127),Z864,Z864⟩,⟨(R u108 Z2274 108),(R (R Z6831 u4 4) u24 24),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3443,(R (R Z5147 u84 84) u127 127)⟩,⟨⟨(R Z1312 u58 58),Z5797,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2512 57),Z7631,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3805,Z5322⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5477,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z6108,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,(R (R Z2744 u54 54) u61 61),(R Z4730 u127 127)⟩,⟨⟨Z641,(R (R Z5597 u96 96) u127 127),Z641,Z641⟩,⟨Z1955,Z6672,Z1955,Z1955⟩,(R u121 Z3046 121),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R Z916 u84 84),Z5696,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z2295,(R Z6872 u4 4),Z2295,Z2295⟩,Z3568,(R Z5178 u84 84)⟩,⟨⟨Z1349,Z5830,Z1349,Z1349⟩,(R (R Z2582 u54 54) u58 58),Z3866,Z5361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5406,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1393,Z5854,Z1393,Z1393⟩,(R Z2660 u99 99),Z4308⟩,⟨⟨Z476,(R Z5507 u127 127),Z476,Z476⟩,⟨Z1750,Z6272,Z1750,Z1750⟩,Z2878,Z4961⟩,⟨⟨Z702,(R Z5623 u96 96),Z702,Z702⟩,⟨(R u121 Z2117 121),(R Z6766 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3209 126),(R Z5096 u84 84)⟩,⟨⟨Z1113,Z5734,Z1113,Z1113⟩,⟨(R u126 Z2390 126),(R Z6995 u6 6),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3677,Z5233⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5425,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5964 u4 4),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,Z2677,(R Z4448 u96 96)⟩,⟨⟨(R u76 Z529 76),Z5540,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),Z6368,(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,(R u121 Z2952 121),(R Z5001 u127 127)⟩,⟨⟨(R u76 Z791 76),(R Z5643 u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u108 Z2177 108),(R Z6804 u4 4),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u64 (R u62 Z3280 62) 64),(R (R Z5123 u84 84) u96 96)⟩,⟨⟨(R u121 Z1268 121),(R Z5773 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2449,(R Z7445 u16 16),Z2449,Z2449⟩,Z3763,Z5292⟩⟩,⟨⟨⟨Z293,Z5451,Z293,Z293⟩,⟨(R u126 Z1536 126),(R Z6018 u4 4),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2703,Z4668⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5582,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1903,(R Z6512 u24 24),Z1903,Z1903⟩,(R u126 (R u121 Z2998 121) 126),(R Z5046 u127 127)⟩,⟨⟨Z882,Z5673,Z882,Z882⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6842 u4 4),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3509,(R Z5157 u84 84)⟩,⟨⟨Z1317,(R Z5801 u127 127),Z1317,Z1317⟩,⟨(R u121 Z2538 121),(R Z7732 u24 24),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3824,(R Z5341 u96 96)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5484,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z6172,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,(R (R Z2769 u85 85) u118 118),(R (R Z4908 u84 84) u96 96)⟩,⟨⟨Z649,(R Z5601 u96 96),Z649,Z649⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6714 u4 4) u6 6),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u121 Z3059 121),(R Z5077 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5700,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6895 u6 6),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3574,(R Z5184 u84 84)⟩,⟨⟨Z1368,Z5835,Z1368,Z1368⟩,Z2589,Z3881,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5413,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1398,Z5860,Z1398,Z1398⟩,(R Z2664 u99 99),(R Z4372 u96 96)⟩,⟨⟨(R u76 Z481 76),(R Z5511 u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1755,(R Z6296 u16 16),Z1755,Z1755⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),Z4977⟩,⟨⟨(R u71 Z736 71),(R (R Z5631 u96 96) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u121 Z2125 121),(R (R Z6780 u4 4) u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3221 64),(R (R Z5102 u84 84) u96 96)⟩,⟨⟨(R (R Z1124 u85 85) u118 118),Z5741,(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨Z2396,(R Z7072 u16 16),Z2396,Z2396⟩,Z3710,(R Z5240 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5431 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5974 u4 4),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2681,(R Z4464 u96 96)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5551,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u40 (R u35 Z1824 35) 40),Z6428,(R u40 (R u35 Z1824 35) 40),(R u40 (R u35 Z1824 35) 40)⟩,(R u121 Z2956 121),Z5022⟩,⟨⟨(R u1 Z814 1),(R Z5648 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 Z2207 35),(R Z6809 u4 4),(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3341,(R Z5131 u84 84)⟩,⟨⟨(R u121 Z1276 121),Z5781,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2453 u127 127),(R Z7512 u24 24),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3780,Z5305⟩⟩,⟨⟨⟨(R Z297 u72 72),Z5457,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1547 u96 96),(R Z6028 u4 4),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R Z2716 u84 84),Z4688⟩,⟨⟨Z609,(R Z5586 u127 127),Z609,Z609⟩,⟨Z1919,Z6548,Z1919,Z1919⟩,(R u57 Z3021 57),(R Z5050 u127 127)⟩,⟨⟨Z908,Z5685,Z908,Z908⟩,⟨(R u108 Z2282 108),(R Z6848 u4 4),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3521,(R Z5170 u84 84)⟩,⟨⟨Z1336,Z5812,Z1336,Z1336⟩,⟨(R u121 Z2547 121),Z7745,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3837,(R Z5345 u96 96)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z5489,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1703 65),(R Z6188 u85 85),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2827,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5607 u96 96) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R (R Z6720 u4 4) u6 6) u24 24),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u64 Z3089 64),(R Z5081 u84 84)⟩,⟨⟨Z972,(R Z5704 u127 127),Z972,Z972⟩,⟨Z2336,(R Z6949 u6 6),Z2336,Z2336⟩,Z3593,(R (R Z5189 u84 84) u127 127)⟩,⟨⟨Z1374,Z5839,Z1374,Z1374⟩,(R Z2607 u118 118),(R (R Z4140 u84 84) u96 96),Z5386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5417 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1405,(R Z5868 u127 127),Z1405,Z1405⟩,Z2668,Z4388⟩,⟨⟨Z486,(R Z5515 u96 96),Z486,Z486⟩,⟨Z1760,(R Z6312 u16 16),Z1760,Z1760⟩,(R u57 Z2941 57),(R Z4984 u96 96)⟩,⟨⟨(R u71 Z745 71),(R Z5635 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2136,(R (R Z6785 u4 4) u16 16),Z2136,Z2136⟩,(R u64 (R u62 Z3266 62) 64),(R (R Z5115 u84 84) u96 96)⟩,⟨⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z5748,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2407,Z7137,Z2407,Z2407⟩,Z3733,(R (R Z5246 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5435 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1479,(R (R Z5986 u4 4) u24 24),Z1479,Z1479⟩,Z2685,Z4508⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5560,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u108 Z1864 108),(R (R Z6452 u24 24) u85 85),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u121 Z2960 121),Z5034⟩,⟨⟨(R u65 Z847 65),(R (R Z5652 u96 96) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2241 u99 99),(R (R Z6819 u4 4) u85 85),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3424,(R Z5136 u84 84)⟩,⟨⟨Z1288,Z5791,Z1288,Z1288⟩,⟨(R u108 Z2493 108),Z7543,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3789,Z5313⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5471,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1560,(R Z6070 u6 6),Z1560,Z1560⟩,Z2735,Z4704⟩,⟨⟨Z631,(R Z5591 u96 96),Z631,Z631⟩,⟨Z1923,Z6592,Z1923,Z1923⟩,(R u57 Z3031 57),(R Z5056 u127 127)⟩,⟨⟨(R Z912 u84 84),(R Z5692 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6857 u4 4),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3534,(R Z5174 u84 84)⟩,⟨⟨Z1340,Z5821,Z1340,Z1340⟩,Z2560,Z3859,(R Z5349 u96 96)⟩⟩,⟨⟨⟨Z440,Z5494,Z440,Z440⟩,⟨Z1723,Z6224,Z1723,Z1723⟩,Z2852,Z4935⟩,⟨⟨Z683,(R Z5612 u96 96),Z683,Z683⟩,⟨(R u40 Z2041 40),(R (R Z6728 u4 4) u6 6),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R Z3119 u128 128),(R Z5085 u84 84)⟩,⟨⟨(R Z992 u24 24),Z5715,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2346,(R Z6962 u6 6),Z2346,Z2346⟩,Z3620,(R Z5195 u96 96)⟩,⟨⟨Z1384,Z5844,Z1384,Z1384⟩,Z2613,(R (R Z4186 u84 84) u127 127),Z5395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5400,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1390,Z5850,Z1390,Z1390⟩,Z2635,(R Z4264 u96 96)⟩,⟨⟨(R u76 Z469 76),Z5504,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1741,(R Z6252 u24 24),Z1741,Z1741⟩,(R (R Z2875 u87 87) u127 127),(R Z4951 u127 127)⟩,⟨⟨Z699,(R Z5618 u96 96),Z699,Z699⟩,⟨(R u57 Z2089 57),(R (R Z6752 u4 4) u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3199 126),(R Z5091 u84 84)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5730,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u126 Z2384 126),(R (R Z6983 u6 6) u24 24),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3671,Z5215⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5422,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1424,(R (R Z5956 u4 4) u6 6),Z1424,Z1424⟩,Z2674,Z4416⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5520 u96 96) u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u35 Z1773 35),(R Z6344 u16 16),(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u121 Z2949 121),(R Z4989 u96 96)⟩,⟨⟨Z754,(R Z5640 u96 96),Z754,Z754⟩,⟨(R u108 Z2164 108),(R (R Z6795 u4 4) u24 24),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z5120 u84 84) u96 96)⟩,⟨⟨(R u57 Z1242 57),Z5766,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2431,Z7354,Z2431,Z2431⟩,Z3741,(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5441 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1499 u85 85),(R Z6000 u4 4),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2697,Z4616⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5577,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1898,(R Z6492 u85 85),Z1898,Z1898⟩,(R u126 (R u121 Z2992 121) 126),Z5039⟩,⟨⟨Z875,Z5670,Z875,Z875⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z6837 u4 4) u24 24),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3454,(R Z5150 u84 84)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),Z5798,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2515 57),(R (R Z7634 u24 24) u85 85),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3806,Z5324⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5479,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z6124 u85 85),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,Z2757,(R Z4732 u127 127)⟩,⟨⟨Z644,(R Z5598 u96 96),Z644,Z644⟩,⟨Z1957,Z6708,Z1957,Z1957⟩,(R u121 Z3047 121),(R Z5073 u84 84)⟩,⟨⟨Z917,(R Z5697 u127 127),Z917,Z917⟩,⟨Z2310,(R Z6881 u4 4),Z2310,Z2310⟩,Z3569,(R Z5180 u84 84)⟩,⟨⟨Z1358,(R Z5831 u127 127),Z1358,Z1358⟩,(R Z2584 u58 58),Z3868,(R Z5362 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5407 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1394,Z5855,Z1394,Z1394⟩,Z2661,Z4316⟩,⟨⟨(R u76 Z478 76),(R Z5508 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1751,Z6284,Z1751,Z1751⟩,Z2911,Z4963⟩,⟨⟨Z703,(R (R Z5624 u96 96) u127 127),Z703,Z703⟩,⟨(R u121 Z2119 121),(R (R Z6767 u4 4) u85 85),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z5097 u84 84)⟩,⟨⟨Z1114,Z5736,Z1114,Z1114⟩,⟨(R u126 Z2391 126),(R Z6999 u6 6),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3679,(R Z5236 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5426,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1447,(R Z5968 u4 4),Z1447,Z1447⟩,Z2678,(R Z4452 u96 96)⟩,⟨⟨Z545,(R Z5541 u127 127),Z545,Z545⟩,⟨Z1818,(R Z6404 u85 85),Z1818,Z1818⟩,(R u121 Z2953 121),Z5010⟩,⟨⟨(R u76 Z797 76),(R Z5645 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2187,(R (R Z6806 u4 4) u85 85),Z2187,Z2187⟩,Z3317,(R (R Z5124 u84 84) u96 96)⟩,⟨⟨(R u121 Z1270 121),Z5776,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2450 u127 127),(R Z7451 u16 16),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3775,(R Z5297 u127 127)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5452,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u126 Z1544 126),(R Z6020 u4 4),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2704,(R Z4670 u127 127)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5583 u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1905,(R Z6524 u24 24),Z1905,Z1905⟩,Z3018,Z5047⟩,⟨⟨Z895,(R Z5679 u127 127),Z895,Z895⟩,⟨(R u108 Z2279 108),(R Z6845 u4 4),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3512,(R Z5158 u84 84)⟩,⟨⟨Z1322,(R Z5806 u127 127),Z1322,Z1322⟩,⟨(R u121 Z2541 121),Z7733,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830,(R Z5342 u96 96)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5486,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1692 65),(R Z6174 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2770 u85 85) u118 118),(R Z4914 u84 84)⟩,⟨⟨Z650,(R Z5602 u96 96),Z650,Z650⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6715 u4 4) u6 6),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z3060 121),(R Z5078 u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5701 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2322,(R (R Z6932 u6 6) u16 16),Z2322,Z2322⟩,Z3579,(R Z5185 u84 84)⟩,⟨⟨Z1369,(R Z5836 u127 127),Z1369,Z1369⟩,Z2590,(R Z4124 u84 84),Z5380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5414 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1399,(R Z5862 u127 127),Z1399,Z1399⟩,(R Z2665 u99 99),Z4376⟩,⟨⟨(R u76 Z482 76),(R Z5512 u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1757,(R (R Z6304 u16 16) u85 85),Z1757,Z1757⟩,(R (R (R Z2930 u104 104) u118 118) u128 128),(R Z4979 u96 96)⟩,⟨⟨(R u71 Z739 71),(R Z5632 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u121 Z2126 121),(R (R (R Z6782 u4 4) u16 16) u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3231,(R Z5107 u84 84)⟩,⟨⟨(R (R Z1126 u85 85) u118 118),(R Z5742 u127 127),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨Z2401,Z7086,Z2401,Z2401⟩,Z3712,(R Z5241 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5432 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5976 u4 4),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2682,(R (R Z4466 u96 96) u127 127)⟩,⟨⟨(R u76 Z577 76),Z5557,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u108 Z1858 108),Z6440,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u121 Z2957 121),Z5026⟩,⟨⟨(R u1 Z817 1),(R (R Z5649 u96 96) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z2216 108),(R Z6812 u4 4),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3412,(R Z5132 u84 84)⟩,⟨⟨(R u121 Z1277 121),(R Z5782 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u64 (R u40 Z2462 40) 64),Z7529,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3782,(R Z5306 u127 127)⟩⟩,⟨⟨⟨Z298,Z5461,Z298,Z298⟩,⟨Z1553,(R (R Z6044 u6 6) u16 16),Z1553,Z1553⟩,(R Z2717 u84 84),(R Z4692 u127 127)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5587 u96 96),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1920,Z6562,Z1920,Z1920⟩,(R u57 Z3022 57),Z5052⟩,⟨⟨Z909,(R Z5686 u127 127),Z909,Z909⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6853 u4 4),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3527,(R (R Z5171 u84 84) u127 127)⟩,⟨⟨Z1337,(R Z5816 u127 127),Z1337,Z1337⟩,⟨(R u121 Z2548 121),Z7852,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3840,(R Z5346 u96 96)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5491,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),Z6196,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2830,Z4921⟩,⟨⟨(R (R (R Z677 u6 6) u30 30) u46 46),(R Z5608 u96 96),(R (R (R Z677 u6 6) u30 30) u46 46),(R (R (R Z677 u6 6) u30 30) u46 46)⟩,⟨(R u71 Z2018 71),(R (R Z6721 u4 4) u6 6),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3095 u44 44) u58 58),(R Z5082 u84 84)⟩,⟨⟨Z974,Z5705,Z974,Z974⟩,⟨Z2342,(R Z6950 u6 6),Z2342,Z2342⟩,Z3594,(R Z5190 u84 84)⟩,⟨⟨Z1378,Z5840,Z1378,Z1378⟩,(R Z2608 u118 118),(R Z4168 u84 84),Z5388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5418 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1407,Z5869,Z1407,Z1407⟩,Z2669,Z4392⟩,⟨⟨Z491,(R Z5516 u96 96),Z491,Z491⟩,⟨Z1761,(R Z6316 u16 16),Z1761,Z1761⟩,(R u57 Z2945 57),(R Z4985 u96 96)⟩,⟨⟨(R u71 Z746 71),(R Z5636 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6790 u4 4) u16 16),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z5116 u84 84) u96 96)⟩,⟨⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5749 u127 127),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2413,Z7146,Z2413,Z2413⟩,Z3735,(R Z5257 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5436 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1495 u85 85),(R (R Z5988 u4 4) u24 24),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2686,(R Z4510 u127 127)⟩,⟨⟨(R u76 Z583 76),Z5564,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6456 u85 85),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,(R u121 Z2961 121),(R Z5035 u127 127)⟩,⟨⟨(R u65 Z851 65),Z5656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z2271 108),(R (R Z6826 u4 4) u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3425,(R (R Z5137 u84 84) u127 127)⟩,⟨⟨Z1302,Z5794,Z1302,Z1302⟩,⟨(R (R Z2504 u104 104) u128 128),Z7588,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3792,(R Z5314 u96 96)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5472 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1566,(R Z6080 u6 6),Z1566,Z1566⟩,(R (R Z2740 u54 54) u61 61),(R Z4708 u127 127)⟩,⟨⟨Z632,(R Z5592 u96 96),Z632,Z632⟩,⟨Z1924,Z6596,Z1924,Z1924⟩,(R u57 Z3032 57),(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R Z913 u84 84),Z5693,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6860 u4 4),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3563,(R Z5175 u84 84)⟩,⟨⟨Z1341,(R Z5822 u127 127),Z1341,Z1341⟩,Z2563,Z3861,(R Z5350 u96 96)⟩⟩,⟨⟨⟨Z459,(R Z5498 u127 127),Z459,Z459⟩,⟨Z1724,Z6232,Z1724,Z1724⟩,Z2854,(R Z4936 u127 127)⟩,⟨⟨Z686,(R Z5613 u96 96),Z686,Z686⟩,⟨(R u40 Z2042 40),(R (R Z6729 u4 4) u6 6),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u126 (R u121 Z3155 121) 126),(R Z5086 u84 84)⟩,⟨⟨(R (R Z996 u4 4) u24 24),(R Z5716 u127 127),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z2347,(R Z6965 u6 6),Z2347,Z2347⟩,Z3644,Z5201⟩,⟨⟨Z1386,Z5845,Z1386,Z1386⟩,(R u35 Z2616 35),(R (R Z4188 u84 84) u127 127),(R Z5396 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5401,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1391,(R Z5851 u127 127),Z1391,Z1391⟩,Z2643,Z4292⟩,⟨⟨(R u76 Z470 76),(R Z5505 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1744,Z6256,Z1744,Z1744⟩,(R (R Z2876 u87 87) u127 127),Z4957⟩,⟨⟨Z700,(R Z5619 u96 96),Z700,Z700⟩,⟨(R u57 Z2095 57),(R Z6754 u4 4),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3205 126),(R Z5093 u84 84)⟩,⟨⟨(R (R (R Z1101 u6 6) u30 30) u54 54),Z5732,(R (R (R Z1101 u6 6) u30 30) u54 54),(R (R (R Z1101 u6 6) u30 30) u54 54)⟩,⟨(R u126 Z2386 126),(R Z6992 u6 6),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3674,Z5220⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5423,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u76 Z1430 76),(R Z5958 u4 4),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2675,(R Z4420 u127 127)⟩,⟨⟨(R u76 Z522 76),Z5530,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),(R Z6348 u16 16),(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,(R u121 Z2950 121),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u76 Z785 76),(R Z5641 u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z2171,(R Z6796 u4 4),Z2171,Z2171⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z5121 u84 84) u96 96)⟩,⟨⟨(R u57 Z1248 57),(R Z5767 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2440,(R Z7413 u16 16),Z2440,Z2440⟩,Z3754,(R Z5284 u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z5442 u96 96) u127 127),Z291,Z291⟩,⟨(R u126 Z1533 126),(R Z6006 u4 4),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2698,(R Z4620 u127 127)⟩,⟨⟨(R u76 Z589 76),Z5579,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1899,(R Z6494 u24 24),Z1899,Z1899⟩,(R u126 (R u121 Z2996 121) 126),(R Z5041 u127 127)⟩,⟨⟨Z877,(R Z5671 u127 127),Z877,Z877⟩,⟨(R u108 Z2276 108),(R Z6839 u4 4),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3456,(R Z5155 u84 84)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),Z5799,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2518 57),(R Z7688 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3808,Z5325⟩⟩,⟨⟨⟨(R u1 Z402 1),(R Z5480 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z6136,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,(R Z2766 u118 118),(R Z4904 u84 84)⟩,⟨⟨Z646,(R Z5599 u96 96),Z646,Z646⟩,⟨Z1959,Z6710,Z1959,Z1959⟩,(R u121 Z3048 121),(R (R Z5075 u84 84) u96 96)⟩,⟨⟨Z926,Z5698,Z926,Z926⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6883 u4 4),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3570,(R Z5181 u84 84)⟩,⟨⟨Z1363,Z5833,Z1363,Z1363⟩,(R (R Z2585 u54 54) u58 58),Z3875,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5409,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1395,(R Z5856 u127 127),Z1395,Z1395⟩,(R Z2662 u99 99),Z4352⟩,⟨⟨(R u76 Z479 76),(R Z5509 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1752,Z6292,Z1752,Z1752⟩,(R (R (R Z2925 u104 104) u118 118) u128 128),Z4964⟩,⟨⟨Z704,(R Z5625 u96 96),Z704,Z704⟩,⟨(R u121 Z2121 121),(R Z6773 u4 4),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3219 64),(R Z5100 u84 84)⟩,⟨⟨Z1116,(R Z5737 u127 127),Z1116,Z1116⟩,⟨(R u126 Z2393 126),(R Z7001 u6 6),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3707,(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5427,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1461,(R (R Z5970 u4 4) u16 16),Z1461,Z1461⟩,Z2679,(R Z4456 u96 96)⟩,⟨⟨(R u76 Z573 76),Z5549,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u40 (R u35 Z1819 35) 40),Z6412,(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,(R u121 Z2954 121),(R Z5011 u127 127)⟩,⟨⟨(R (R Z808 u72 72) u96 96),(R (R Z5646 u96 96) u127 127),(R (R Z808 u72 72) u96 96),(R (R Z808 u72 72) u96 96)⟩,⟨Z2189,(R (R Z6807 u4 4) u24 24),Z2189,Z2189⟩,Z3319,(R (R Z5125 u84 84) u96 96)⟩,⟨⟨(R u121 Z1271 121),Z5777,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2451 u127 127),(R Z7502 u85 85),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3776,Z5301⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5453 u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u126 Z1545 126),(R Z6022 u4 4),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2709,(R Z4672 u127 127)⟩,⟨⟨(R u76 Z593 76),Z5584,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1911,(R Z6532 u24 24),Z1911,Z1911⟩,(R u57 Z3019 57),Z5048⟩,⟨⟨Z897,Z5680,Z897,Z897⟩,⟨(R u108 Z2280 108),(R Z6846 u4 4),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3515,(R Z5163 u84 84)⟩,⟨⟨Z1326,Z5809,Z1326,Z1326⟩,⟨(R u121 Z2542 121),Z7739,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833,(R Z5343 u96 96)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5487 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),(R Z6176 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2825,(R Z4915 u84 84)⟩,⟨⟨Z651,(R Z5603 u96 96),Z651,Z651⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z6716 u4 4) u6 6) u16 16),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R Z3069 u127 127),(R Z5079 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5702,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2330,(R (R Z6936 u6 6) u16 16),Z2330,Z2330⟩,Z3589,(R (R Z5186 u84 84) u127 127)⟩,⟨⟨Z1372,(R Z5837 u127 127),Z1372,Z1372⟩,Z2596,(R Z4128 u84 84),(R Z5381 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5415,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1401,Z5864,Z1401,Z1401⟩,Z2666,Z4380⟩,⟨⟨Z483,(R Z5513 u96 96),Z483,Z483⟩,⟨Z1758,(R (R Z6308 u16 16) u24 24),Z1758,Z1758⟩,(R u57 Z2939 57),(R Z4980 u96 96)⟩,⟨⟨(R u71 Z740 71),(R Z5633 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u121 Z2128 121),(R (R Z6783 u4 4) u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3237 u61 61),(R Z5113 u84 84)⟩,⟨⟨(R (R Z1127 u85 85) u118 118),Z5744,(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨Z2402,Z7087,Z2402,Z2402⟩,Z3713,(R Z5242 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5433 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5980 u4 4),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2683,(R (R Z4468 u96 96) u127 127)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5558 u127 127),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u108 Z1859 108),Z6442,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2958 121),Z5027⟩,⟨⟨(R u65 Z840 65),(R Z5650 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z2221 108),(R Z6816 u4 4),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3413,(R Z5133 u84 84)⟩,⟨⟨(R u121 Z1279 121),(R Z5785 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2481 108),Z7531,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3783,Z5308⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5462,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1554,(R Z6046 u6 6),Z1554,Z1554⟩,(R Z2718 u84 84),Z4696⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5588 u96 96),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1921,Z6568,Z1921,Z1921⟩,(R u57 Z3029 57),(R Z5053 u127 127)⟩,⟨⟨Z910,Z5688,Z910,Z910⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6854 u4 4),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3530,(R Z5172 u84 84)⟩,⟨⟨Z1338,Z5818,Z1338,Z1338⟩,(R u121 Z2550 121),Z3854,(R Z5347 u96 96)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5492,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1706 u99 99),Z6200,(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2836,(R Z4924 u96 96)⟩,⟨⟨(R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46),(R Z5610 u96 96),(R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46),(R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46)⟩,⟨(R u71 Z2019 71),(R (R Z6722 u4 4) u6 6),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u108 Z3107 108),(R Z5083 u84 84)⟩,⟨⟨Z979,(R Z5706 u127 127),Z979,Z979⟩,⟨Z2344,(R Z6951 u6 6),Z2344,Z2344⟩,Z3595,(R (R Z5191 u84 84) u127 127)⟩,⟨⟨Z1379,Z5841,Z1379,Z1379⟩,(R Z2611 u118 118),(R Z4172 u84 84),(R Z5389 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5419,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1409,(R Z5870 u127 127),Z1409,Z1409⟩,Z2670,Z4400⟩,⟨⟨Z493,(R Z5517 u96 96),Z493,Z493⟩,⟨Z1762,(R Z6328 u16 16),Z1762,Z1762⟩,(R u57 Z2946 57),(R Z4986 u96 96)⟩,⟨⟨(R u71 Z748 71),(R (R Z5637 u96 96) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6791 u4 4) u16 16),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3268 62) 64),(R (R Z5117 u84 84) u96 96)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R Z5752 u127 127),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R (R Z2427 u15 15) u39 39),Z7149,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,Z3737,Z5261⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5437 u96 96),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1496,(R Z5990 u4 4),Z1496,Z1496⟩,Z2693,Z4548⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5565 u127 127),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1871,(R Z6460 u85 85),Z1871,Z1871⟩,(R u121 Z2962 121),Z5036⟩,⟨⟨(R u65 Z853 65),Z5659,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z6827 u4 4) u85 85),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3427,(R Z5141 u84 84)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z5795 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2507,Z7603,Z2507,Z2507⟩,Z3801,Z5319⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5473,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z6092 u6 6),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,(R (R Z2741 u54 54) u61 61),Z4716⟩,⟨⟨Z635,(R Z5594 u96 96),Z635,Z635⟩,⟨(R u40 Z1925 40),Z6600,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u57 Z3033 57),(R Z5066 u84 84)⟩,⟨⟨(R Z914 u84 84),Z5694,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6861 u4 4),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3564,(R Z5176 u84 84)⟩,⟨⟨Z1346,(R Z5827 u127 127),Z1346,Z1346⟩,Z2576,Z3862,(R (R Z5351 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z461 u12 12),Z5499,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1726,(R Z6236 u16 16),Z1726,Z1726⟩,Z2857,(R Z4939 u96 96)⟩,⟨⟨Z687,(R Z5615 u96 96),Z687,Z687⟩,⟨(R u40 Z2047 40),(R (R Z6733 u4 4) u16 16),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5087 u84 84) u127 127)⟩,⟨⟨Z1032,Z5718,Z1032,Z1032⟩,⟨(R u126 Z2377 126),(R Z6968 u6 6),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3645,Z5206⟩,⟨⟨Z1387,(R Z5846 u127 127),Z1387,Z1387⟩,(R u35 Z2619 35),Z4232,Z5397⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22039 ok22039)
