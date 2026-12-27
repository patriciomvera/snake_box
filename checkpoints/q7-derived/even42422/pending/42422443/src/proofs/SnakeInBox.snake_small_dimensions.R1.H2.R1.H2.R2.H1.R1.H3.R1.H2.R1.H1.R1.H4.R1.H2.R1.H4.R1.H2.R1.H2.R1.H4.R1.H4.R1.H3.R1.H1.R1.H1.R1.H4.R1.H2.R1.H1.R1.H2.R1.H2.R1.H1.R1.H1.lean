import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s39825 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 141304224751809) (lf 8117414153830718210074) (lf 90119)) (node (lf 1315106069726691362) (lf 1026913080728641576) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 1581121) (lf 1135039057694261272) (lf 1581121) (lf 1581121)) (node (lf 7315693667) (lf 1112518859460280328) (lf 7315693667) (lf 7315693667))) (node (node (lf 147337511018506) (lf 3326245) (lf 891809488611885104) (lf 147337511018506)) (node (lf 1433647) (lf 1026930679290298440) (lf 1433647) (lf 1433647)) (node (lf 876623) (lf 9298167905236374257692) (lf 876623) (lf 876623)) (node (lf 132507057627309) (lf 655411) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12416393353) (lf 3293535) (lf 12416393353) (lf 12416393353)) (node (lf 134153036538034) (lf 1008893187614048286) (lf 134153036538034) (lf 134153036538034)) (node (lf 14430036119) (lf 8412724196293774934056) (lf 14430036119) (lf 14430036119)) (node (lf 8121131109) (lf 122054918258696) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915343) (lf 116561319952468) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860077) (lf 1035944472192270420) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218653) (lf 8486511182484352008250) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768221) (lf 999876089399083020) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1153006175592775706) (lf 1597587)) (node (lf 1384489) (lf 1116987273641484332) (lf 1384489) (lf 1384489)) (node (lf 106115691421873) (lf 8412471988117571960860) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365720846502) (lf 98418102239246) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 88520417976457) (lf 3359035) (lf 130854501072956) (lf 88520417976457)) (node (lf 1071961176731410598) (lf 1144031966183538774) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906611405) (lf 6641602572536254922782) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735787) (lf 16577839214) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 837756402579759250) (lf 3260781) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023591) (lf 1116985076229275688) (lf 2023591) (lf 2023591)) (node (lf 16711852233) (lf 9297969755648862617644) (lf 16711852233) (lf 16711852233)) (node (lf 16443547829) (lf 9445795890026731372552) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022470681) (lf 900827138058944536) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187765) (lf 1117019161089736806) (lf 106115557187765) (lf 106115557187765)) (node (lf 105784551419033653416149022) (lf 8486529204579442917448) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345131196) (lf 846764694902669326) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208302727) (lf 3162383) (lf 108862389141536) (lf 11208302727)) (node (lf 101166882300040) (lf 900827139937992756) (lf 101166882300040) (lf 101166882300040)) (node (lf 7121298999747529801888) (lf 7084360458003596869660) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621351947657871400) (lf 16577151002) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 5704687641) (lf 3211591) (lf 122060555403356) (lf 5704687641)) (node (lf 106114751766697) (lf 1144040762276560998) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040714439) (lf 8265006123018195828766) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107185) (lf 6493884492663606050824) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214830093) (lf 3424633) (lf 2214830093) (lf 2214830093)) (node (lf 12416622745) (lf 1026916382216585262) (lf 12416622745) (lf 12416622745)) (node (lf 8255152219) (lf 9298276000423524368428) (lf 8255152219) (lf 8255152219)) (node (lf 16712114361) (lf 693631313797922828) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521357631633) (lf 954870333855924252) (lf 88521357631633) (lf 88521357631633)) (node (lf 103915996946589) (lf 1080949682676662296) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371950412022486253726) (lf 1080989269927690336) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824415) (lf 891816085010481166) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 110511187370117) (lf 3293467) (lf 8191345248612301635616) (lf 110511187370117)) (node (lf 59926672416781) (lf 131954483085370) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821735768159698950) (lf 8412580074508629049372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958123) (lf 12013928496) (lf 1958123) (lf 1958123))) (node (node (lf 10671546503) (lf 3424597) (lf 8781641079862801956934) (lf 10671546503)) (node (lf 434227) (lf 810733704497758236) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 7379481348182792060968) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 6936669400828223897608) (lf 2007267) (lf 2007267))) (node (node (lf 121508719730843) (lf 3506559) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001528627387) (lf 1135009370343440442) (lf 138001528627387) (lf 138001528627387)) (node (lf 1810525) (lf 1080969475765305396) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 8781442889593360089100) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454609) (lf 1008913529518686238) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341791) (lf 7896017195049270280216) (lf 4228341791) (lf 4228341791)) (node (lf 17248821471) (lf 135798812950536) (lf 17248821471) (lf 17248821471)) (node (lf 70926889394241) (lf 129749620490254) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 286739) (lf 141303956250817) (lf 120956614574106) (lf 286739)) (node (lf 1368103) (lf 1116999921246863400) (lf 1368103) (lf 1368103)) (node (lf 35738222010401) (lf 6862900449926877265948) (lf 35738222010401) (lf 35738222010401)) (node (lf 15839568098) (lf 792710503654096908) (lf 15839568098) (lf 15839568098))) (node (node (lf 95118293082253) (lf 3506479) (lf 990888681219424304) (lf 95118293082253)) (node (lf 61026184060943) (lf 1135017070347386952) (lf 61026184060943) (lf 61026184060943)) (node (lf 12175328519692063621130) (lf 9150611967044938924060) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8855504637150434525356) (lf 14764703795) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 32437673615379) (lf 3440993) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515699) (lf 1134993977180651550) (lf 1515699) (lf 1515699)) (node (lf 14430150857) (lf 9150611973642008690728) (lf 14430150857) (lf 14430150857)) (node (lf 8389566549) (lf 891787498379329544) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357615255) (lf 125357412974692) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311925) (lf 131955757809750) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265136760400524181660) (lf 9371846814931498893376) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139105067049149) (lf 8191345237617185357836) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9396355205) (lf 3178761) (lf 96767761055776) (lf 9396355205)) (node (lf 401449) (lf 878300895061114926) (lf 401449) (lf 401449)) (node (lf 141300197744817) (lf 6641602571436743295004) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121016421) (lf 1466382) (lf 8121016421) (lf 8121016421))) (node (node (lf 87970662154376) (lf 3522875) (lf 8781713131959281877052) (lf 87970662154376)) (node (lf 35737416605737) (lf 131956429316192) (lf 35737416605737) (lf 35737416605737)) (node (lf 1695823) (lf 6862999530218191224862) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 135802974240838) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 981886983952621714) (lf 3285391) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543157) (lf 864785696119324716) (lf 4362543157) (lf 4362543157)) (node (lf 15101141145) (lf 9150449846254446313516) (lf 15101141145) (lf 15101141145)) (node (lf 1040503) (lf 846753699786244108) (lf 1040503) (lf 1040503))) (node (node (lf 53328528793625) (lf 1035935126880305176) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665325) (lf 138554572406908) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862871) (lf 1080990367828721736) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872510601273245884) (lf 990879885126008846) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 891803995751907463) (lf 3293455) (lf 129753110380576) (lf 891803995751907463)) (node (lf 15772115117) (lf 1026927929504596020) (lf 15772115117) (lf 15772115117)) (node (lf 9445602264933327044768) (lf 1080962877084827676) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449976939) (lf 1062947928685772826) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243039680132481042) (lf 3195211) (lf 129757271130206) (lf 1243039680132481042)) (node (lf 132504104607917) (lf 1135043458626453624) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513262256791076936) (lf 9371846796239801221150) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1153054011731837104) (lf 8117197971152999383048) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 51129505521677) (lf 3187075) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711688377) (lf 837768496401563700) (lf 16711688377) (lf 16711688377)) (node (lf 6107586587) (lf 1080973873409228846) (lf 6107586587) (lf 6107586587)) (node (lf 8523849851) (lf 6936696424625011425292) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677910169) (lf 1035935127148740636) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084401006900703232156) (lf 7379409281792660979736) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051105) (lf 1144046261780856928) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881521099733975230) (lf 655374) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261243017) (lf 3408159) (lf 8707863089876363362336) (lf 110512261243017)) (node (lf 59927477723149) (lf 954870336271843392) (lf 59927477723149) (lf 59927477723149)) (node (lf 7896134315035445444742) (lf 1080973872201269276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792478821) (lf 98418102501424) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1253401) (lf 3473751) (lf 999920069864292432) (lf 1253401)) (node (lf 1482931) (lf 1008892088102420508) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 7084387486198430908456) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 87970057289736) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730829) (lf 107212585435160) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325083) (lf 131954281414720) (lf 12819325083) (lf 12819325083)) (node (lf 68725718556701) (lf 9371846808334429126708) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889607277) (lf 108861046964236) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8265006124671624773776) (lf 131954482855966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8523341855) (lf 8264979098121896673304) (lf 8523341855) (lf 8523341855)) (node (lf 15101304993) (lf 806241099449761800) (lf 15101304993) (lf 15101304993)) (node (lf 141304359002361) (lf 1062971565098647566) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1106053) (lf 9482770506747171700928) (lf 140747824168986) (lf 1106053)) (node (lf 6912532487) (lf 878300894926897196) (lf 6912532487) (lf 6912532487)) (node (lf 35737953509409) (lf 1080950782456741916) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892455) (lf 9395658764) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 3260721) (lf 8191345257408394657840) (lf 918828891648401540)) (node (lf 11142328850567594819598) (lf 1035944475614822484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925325) (lf 1117024659453181980) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 14899634270) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957988797898440714) (lf 3211625) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 810740301567524904) (lf 2023609) (lf 2023609)) (node (lf 16711950551) (lf 1144046258022760488) (lf 16711950551) (lf 16711950551)) (node (lf 16980582645) (lf 1062924286098538504) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365609119) (lf 138551552508028) (lf 122608365609119) (lf 122608365609119)) (node (lf 33538661785629) (lf 1035951069262037088) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976408625308) (lf 1117024661869101120) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224653533) (lf 8781650055176219508748) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 8191147090228696973344) (lf 2617319431)) (node (lf 3288670217) (lf 1008913530592428078) (lf 3288670217) (lf 3288670217)) (node (lf 141300197728441) (lf 1080958479038251036) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121016361) (lf 129754385448974) (lf 8121016361) (lf 8121016361))) (node (node (lf 1204243) (lf 3309885) (lf 129755660517446) (lf 1204243)) (node (lf 1369129474381414440) (lf 1035953271707844708) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5436465167) (lf 7896017198347805163550) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452463) (lf 120958292295760) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 33537319477275) (lf 3359091) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543145) (lf 1008900884195442732) (lf 4362543145) (lf 4362543145)) (node (lf 1008923978503880856) (lf 9371846803936382615596) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2089207) (lf 999876089398542348) (lf 2089207) (lf 2089207))) (node (node (lf 53330676293661) (lf 878288799225069596) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021037) (lf 6198808653873847435288) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699612319) (lf 1135039060915486792) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634747966) (lf 846773490995822606) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1188989885655097350) (lf 3227925) (lf 8117459193125526880288) (lf 1188989885655097350)) (node (lf 128655344107682) (lf 1135014320561684532) (lf 128655344107682) (lf 128655344107682)) (node (lf 1728707) (lf 7896044218846057807900) (lf 1728707) (lf 1728707)) (node (lf 8255299691) (lf 10738393120) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838675991) (lf 3342667) (lf 140753327095916) (lf 5838675991)) (node (lf 132503030800529) (lf 711652313672171544) (lf 132503030800529) (lf 132503030800529)) (node (lf 5839167571) (lf 9150611968144450551838) (lf 5839167571) (lf 5839167571)) (node (lf 140753663525040) (lf 792708304429236232) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 6241624093) (lf 3416479) (lf 6241624093) (lf 6241624093)) (node (lf 9150449853405299277976) (lf 1026919680751468596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846135515) (lf 7084387492795500675124) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 8707583855704349605900) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521223381137) (lf 1144021518205829148) (lf 88521223381137) (lf 88521223381137)) (node (lf 9298010295745849426076) (lf 8486213926217247342616) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010313297) (lf 1135039062794535012) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841401) (lf 15972810766) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 7379454317793297612932) (lf 3211553) (lf 8707709976285125509168) (lf 7379454317793297612932)) (node (lf 12684992653) (lf 1035935129564659776) (lf 12684992653) (lf 12684992653)) (node (lf 1646665) (lf 1080980469271134236) (lf 1646665) (lf 1646665)) (node (lf 1639370194860933164) (lf 12617932860) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 3825410057) (lf 3195229) (lf 1062971565098647632) (lf 3825410057)) (node (lf 1482805) (lf 1134992877669023772) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 1080969474959999016) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056403) (lf 96766150443016) (lf 2056403) (lf 2056403))) (node (node (lf 990895282853224588) (lf 107212988088350) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738222026805) (lf 1008916277358231624) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492372788973043740) (lf 1135039059573309492) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492541) (lf 129751768203276) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 811043) (lf 878297596123529256) (lf 811043) (lf 811043)) (node (lf 17114341567) (lf 7822284261949826400280) (lf 17114341567) (lf 17114341567)) (node (lf 7181475939) (lf 9127780360) (lf 7181475939) (lf 7181475939)) (node (lf 141304358969585) (lf 8117288053041151606810) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1204359) (lf 9482761497348356702400) (lf 990876586591518746) (lf 1204359)) (node (lf 15503532199) (lf 1026927928967725100) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241696) (lf 6862945485923151052828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407143526599) (lf 98415686582284) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9961593097067773902854) (lf 3408183) (lf 12617121852) (lf 9961593097067773902854)) (node (lf 131403519221927) (lf 1144030866671910996) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794243) (lf 9372062967922403770396) (lf 1794243) (lf 1794243)) (node (lf 13503516619794991923246) (lf 15839158380) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102814874558611) (lf 3441003) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564839) (lf 963862688898400296) (lf 1564839) (lf 1564839)) (node (lf 16711868569) (lf 8264952087519248678956) (lf 16711868569) (lf 16711868569)) (node (lf 16980549861) (lf 9445723832432693313544) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581619609754) (lf 878297595049787416) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 95509714830349899919687724) (lf 1144037460319125600) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 69825498701855) (lf 1080981571735568456) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527037) (lf 84667764260878) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764852231) (lf 3244301) (lf 7305757417884556427296) (lf 4764852231)) (node (lf 101166882300070) (lf 1135014320159031342) (lf 101166882300070) (lf 101166882300070)) (node (lf 106115288670369) (lf 8264925057125391384604) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778593321) (lf 1112492472388780058) (lf 6778593321) (lf 6778593321))) (node (node (lf 3556974611) (lf 3440961) (lf 14898937936) (lf 3556974611)) (node (lf 132503030849705) (lf 1144039662764933220) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449862223) (lf 1080962877219045406) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762365821102) (lf 1112511168515915868) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6241361947) (lf 3539315) (lf 6241361947) (lf 6241361947)) (node (lf 8120639529) (lf 1116987275252531244) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867118911640) (lf 9298185928430976794668) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8121131065) (lf 6493947545257412608012) (lf 8121131065) (lf 8121131065))) (node (node (lf 10625756967207516225564) (lf 878300893853155356) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472885) (lf 7084252369413516525592) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 1080987070099095636) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985919) (lf 999895880608120846) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 110510650499207) (lf 3162395) (lf 999887084515360800) (lf 110510650499207)) (node (lf 3288702989) (lf 954870335869190202) (lf 3288702989) (lf 3288702989)) (node (lf 56630687883271) (lf 9150422815860589019164) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846266603) (lf 135800424103968) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893319) (lf 3260753) (lf 1062958370958999622) (lf 10268893319)) (node (lf 8855234388183685070992) (lf 1116976280136253464) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916691) (lf 7084324435803647606824) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 990866690986328072) (lf 679987) (lf 679987))) (node (node (lf 103914654638235) (lf 3383707) (lf 103914654638235) (lf 103914654638235)) (node (lf 94905178124558541550665754) (lf 864793392700719162) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070875) (lf 9150422829054728552500) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 96766418878476) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454621) (lf 878307491057238046) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592303) (lf 6862945483724127797272) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695200) (lf 1144050660901109880) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023808577) (lf 1062958370958917646) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 122891) (lf 3178789) (lf 122057602613296) (lf 122891)) (node (lf 130304812916909) (lf 1144021520621748288) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416009) (lf 8412724189696705167388) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091627) (lf 13288128563) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893321) (lf 3342685) (lf 8781650099156684619868) (lf 10268893321)) (node (lf 103366442524850) (lf 810734804009386014) (lf 103366442524850) (lf 103366442524850)) (node (lf 14967038163) (lf 1080973873006575656) (lf 14967038163) (lf 14967038163)) (node (lf 1728691) (lf 103363220307976) (lf 1728691) (lf 1728691))) (node (node (lf 18144022421519) (lf 107214464483380) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504365) (lf 1117002668415320136) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766813) (lf 1080973874214535226) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 8117459182130410602508) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6778363945) (lf 900827139132686376) (lf 6778363945) (lf 6778363945)) (node (lf 12819226783) (lf 9298122867041077215256) (lf 12819226783) (lf 12819226783)) (node (lf 15772475619) (lf 135798813491208) (lf 15772475619) (lf 15772475619)) (node (lf 141304358904001) (lf 8191147086930162090010) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 155655) (lf 141304224686305) (lf 8707709964190497603610) (lf 155655)) (node (lf 1315106070263562274) (lf 1026927928699289640) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 35738356162593) (lf 1144046256949018648) (lf 35738356162593) (lf 35738356162593)) (node (lf 893029) (lf 1153019920025387016) (lf 893029) (lf 893029))) (node (node (lf 1206988891270258698) (lf 3408175) (lf 8117459201921619902512) (lf 1206988891270258698)) (node (lf 26941189316623) (lf 1035937878545055816) (lf 26941189316623) (lf 26941189316623)) (node (lf 647179) (lf 9371954881531346681884) (lf 647179) (lf 647179)) (node (lf 139104127590573) (lf 1466448) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 828750302635278472) (lf 3318163) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516153) (lf 1026907586123563038) (lf 516153) (lf 516153)) (node (lf 122609976533143) (lf 1080987067146305576) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 129751499767816) (lf 8121131093) (lf 8121131093))) (node (node (lf 52231030431759) (lf 117660831580246) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860061) (lf 131955623592020) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 1080987068354265146) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768189) (lf 1062926485121794060) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1597603) (lf 3514795) (lf 8191345245313766752282) (lf 1597603)) (node (lf 2751782921) (lf 1116999921515298860) (lf 2751782921) (lf 2751782921)) (node (lf 106115691421857) (lf 8486258964412544385052) (lf 106115691421857) (lf 106115691421857)) (node (lf 1108012517094375590) (lf 135801497583630) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 97316510998665) (lf 3391803) (lf 140750105870396) (lf 97316510998665)) (node (lf 1450033) (lf 1026943873429831776) (lf 1450033) (lf 1450033)) (node (lf 14832738445) (lf 7084324430306089467934) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735783) (lf 17180917811) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 981871590655615122) (lf 3309933) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023575) (lf 1134999474738790440) (lf 2023575) (lf 2023575)) (node (lf 14295834777) (lf 9371756731943835041836) (lf 14295834777) (lf 14295834777)) (node (lf 16443416757) (lf 693631310173945868) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342749213) (lf 954870333587488792) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187757) (lf 1135033559599251558) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664121374) (lf 1080989268317077576) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345000124) (lf 10737680398) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3211535) (lf 10738073632) (lf 13355786375)) (node (lf 11745468579) (lf 954870335466537012) (lf 11745468579) (lf 11745468579)) (node (lf 9445602264933595545776) (lf 8264952078723155656732) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621361843396739112) (lf 98416626106394) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 5704687645) (lf 3227975) (lf 129757136912476) (lf 5704687645)) (node (lf 97318390276241) (lf 136355549569144) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040845519) (lf 8412580075608140677150) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363505) (lf 6936606350433440595976) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (node (lf 16711622837) (lf 1035923581471342638) (lf 16711622837) (lf 16711622837)) (node (lf 6241869851) (lf 9372062976718496792620) (lf 6241869851) (lf 6241869851)) (node (lf 17249018041) (lf 8117261023746805940236) (lf 17249018041) (lf 17249018041))) (node (node (lf 106113677910173) (lf 963877533110681628) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971885) (lf 9150287705672744402968) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 9298185957018279116896) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 1062952873400696846) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 92919001391241) (lf 3326235) (lf 8707854082677108604960) (lf 92919001391241)) (node (lf 4094009357) (lf 1116999922454822970) (lf 4094009357) (lf 4094009357)) (node (lf 127008023060679) (lf 1080969474154692636) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925347) (lf 11812134960) (lf 1925347) (lf 1925347))) (node (node (lf 14429708439) (lf 3359063) (lf 9445723866517553774662) (lf 14429708439)) (node (lf 483379) (lf 837755302262030364) (lf 483379) (lf 483379)) (node (lf 6241820755) (lf 6862999535715749363752) (lf 6241820755) (lf 6241820755)) (node (lf 2007251) (lf 84671522357256) (lf 2007251) (lf 2007251))) (node (node (lf 103914654638221) (lf 3539327) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107355) (lf 900825488254632000) (lf 12685107355) (lf 12685107355)) (node (lf 68725987057749) (lf 9298023803242437673012) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 103363488743436) (lf 16846119099) (lf 16846119099))) (node (node (lf 7084274890716363292816) (lf 1026907583170502686) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341883) (lf 9297969744653746339864) (lf 8523341883) (lf 8523341883)) (node (lf 15101321377) (lf 806229004821676040) (lf 15101321377) (lf 15101321377)) (node (lf 70926620958785) (lf 130849266335758) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 548883) (lf 141303956119745) (lf 122056126218266) (lf 548883)) (node (lf 3154452519) (lf 1135014319756378152) (lf 3154452519) (lf 3154452519)) (node (lf 35738221944865) (lf 7895918118056491204636) (lf 35738221944865) (lf 35738221944865)) (node (lf 16376439010) (lf 792710508217499660) (lf 16376439010) (lf 16376439010))) (node (node (lf 112711552868493) (lf 3178801) (lf 999895880608383024) (lf 112711552868493)) (node (lf 11142112670088899641358) (lf 1144024269602144328) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695949) (lf 9298185919634883772444) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 14765416540) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 85231410240267290920763402) (lf 3490145) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564857) (lf 1144001176435408926) (lf 1564857) (lf 1564857)) (node (lf 16711868629) (lf 1080990365681238056) (lf 16711868629) (lf 16711868629)) (node (lf 8389566517) (lf 8191246156226359771144) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282395) (lf 126456924602470) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221912093) (lf 1117010364996714582) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811344028) (lf 1080987068756918336) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719085) (lf 8707854071681992327180) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1105927) (lf 3211529) (lf 7305703374689027883040) (lf 1105927)) (node (lf 3825541129) (lf 878307492130979886) (lf 3825541129) (lf 3825541129)) (node (lf 141300197744801) (lf 6862963500321660567580) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040457) (lf 974862) (lf 6913040457) (lf 6913040457))) (node (node (lf 96766755176584) (lf 3178813) (lf 13288210502) (lf 96766755176584)) (node (lf 11215908654132681343016) (lf 1117015865977405536) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436465223) (lf 7084360459103108497438) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 990900781685899334) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 900814493138354220) (lf 3825639465) (lf 3825639465)) (node (lf 16711950489) (lf 9298023798844391161900) (lf 16711950489) (lf 16711950489)) (node (lf 974951) (lf 9395355660) (lf 974951) (lf 974951))) (node (node (lf 53330676293663) (lf 131954482806808) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399665309) (lf 139654084034686) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862863) (lf 9150620998433449492552) (lf 140202833862863) (lf 140202833862863)) (node (lf 2089087) (lf 1062937480237678606) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3326223) (lf 130852622024736) (lf 1122313)) (node (lf 102266259734690) (lf 1035935128759353396) (lf 102266259734690) (lf 102266259734690)) (node (lf 9445602263833815416992) (lf 9371756723147742019612) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7315742819) (lf 1112518860668239898) (lf 7315742819) (lf 7315742819))) (node (node (lf 1243039680132513810) (lf 3244363) (lf 130856782774366) (lf 1243039680132513810)) (node (lf 132503030833297) (lf 1144050657881211000) (lf 132503030833297) (lf 132503030833297)) (node (lf 184723389923400) (lf 1080987066475216926) (lf 184723389923400) (lf 184723389923400)) (node (lf 132507124990128) (lf 8190984947447971807240) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 51131384602653) (lf 3219847) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416524441) (lf 864790094165835828) (lf 12416524441) (lf 12416524441)) (node (lf 8255135771) (lf 9371846805035894243374) (lf 8255135771) (lf 8255135771)) (node (lf 8389615723) (lf 87970325725196) (lf 8389615723) (lf 8389615723))) (node (node (lf 106113677910161) (lf 131954482839580) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401697964) (lf 7822131139562495524888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 1080990369707769956) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881518900173848766) (lf 14764703758) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 6198790635083801870468) (lf 3440927) (lf 9445732852826087604256) (lf 6198790635083801870468)) (node (lf 12685025453) (lf 963877535526600768) (lf 12685025453) (lf 12685025453)) (node (lf 8486430125394151096454) (lf 9150485866255372320796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478765) (lf 135801497845808) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1677910025) (lf 3490135) (lf 1062970465587003472) (lf 1677910025)) (node (lf 1532083) (lf 1026906486611935260) (lf 1532083) (lf 1532083)) (node (lf 16443482325) (lf 8264979106917989695528) (lf 16443482325) (lf 16443482325)) (node (lf 2023635) (lf 720650712538939400) (lf 2023635) (lf 2023635))) (node (node (lf 846764701413228684) (lf 85771570872331) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16845856923) (lf 1116998270368809024) (lf 16845856923) (lf 16845856923)) (node (lf 12839492374438441861204) (lf 1080987067951611956) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019293) (lf 9395896332) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8265006124671624741008) (lf 1116999920575774750) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575611) (lf 8486340027006813945880) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474209) (lf 846775145363636232) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002353) (lf 1071978764487606286) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1204357) (lf 9482770506747171569856) (lf 891797393983979546) (lf 1204357)) (node (lf 11342766243) (lf 878304193461829676) (lf 11342766243) (lf 11342766243)) (node (lf 70922862534689) (lf 9297870667660967264284) (lf 70922862534689) (lf 70922862534689)) (node (lf 6913024071) (lf 12013633548) (lf 6913024071) (lf 6913024071))) (node (node (lf 918828892453732493) (lf 3309873) (lf 8707863098672456384560) (lf 918828892453732493)) (node (lf 11879702695) (lf 131955624009812) (lf 11879702695) (lf 11879702695)) (node (lf 1695939) (lf 1135039057962696732) (lf 1695939) (lf 1695939)) (node (lf 69826438324271) (lf 14899142750) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 85232590957989897410068490) (lf 3228009) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564851) (lf 837761899331797032) (lf 1564851) (lf 1564851)) (node (lf 15101255833) (lf 6862999537914772619308) (lf 15101255833) (lf 15101255833)) (node (lf 16712114405) (lf 1071931485487497224) (lf 16712114405) (lf 16712114405))) (node (node (lf 855771900802187414) (lf 139651064135806) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570810925) (lf 131956428898400) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 1135039060378615872) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 792718200033984526) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 8707655924293503942688) (lf 4764803079)) (node (lf 97318121824393) (lf 1035935128356700206) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557105825) (lf 6641611578635998052380) (lf 106115557105825) (lf 106115557105825)) (node (lf 6912811049) (lf 135805524606990) (lf 6912811049) (lf 6912811049))) (node (node (lf 221203) (lf 3326269) (lf 130855172161606) (lf 221203)) (node (lf 97318524526761) (lf 131956697751652) (lf 97318524526761) (lf 97318524526761)) (node (lf 6375989319) (lf 8264952079822667284510) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017742) (lf 122057803939920) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51129505521691) (lf 3391859) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543129) (lf 1026915282704957484) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253227672) (lf 8412724198492798189612) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023655) (lf 1062926485121253388) (lf 2023655) (lf 2023655))) (node (node (lf 53330676293657) (lf 878294296783290396) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021021) (lf 6420169582758764707864) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 1144046260170244168) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634616894) (lf 11811553294) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1188989886728839174) (lf 3375385) (lf 8707755003485306273824) (lf 1188989886728839174)) (node (lf 128655344124066) (lf 1144021519816441908) (lf 128655344124066) (lf 128655344124066)) (node (lf 1859779) (lf 8264979100320919928860) (lf 1859779) (lf 1859779)) (node (lf 13355992209000642732130) (lf 16577200160) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 5838725143) (lf 3178833) (lf 140753461313646) (lf 5838725143)) (node (lf 132504104607889) (lf 1026904287588679704) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 1135039058096914462) (lf 6107619411) (lf 6107619411)) (node (lf 1007733) (lf 846751500762988552) (lf 1007733) (lf 1007733))) (node (node (lf 51131384569869) (lf 3441021) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 131953476108340) (lf 1531963) (lf 1531963)) (node (lf 14832853147) (lf 7822257255745224917044) (lf 14832853147) (lf 14832853147)) (node (lf 8255266875) (lf 8781370831999322030092) (lf 8255266875) (lf 8255266875))) (node (node (lf 106113677893785) (lf 878296495940796446) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808193998979228) (lf 1080950782188306456) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555735073) (lf 1144046262049292388) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841377) (lf 17180917774) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 7379454317793767399558) (lf 3277089) (lf 108863462883376) (lf 7379454317793767399558)) (node (lf 15906349229) (lf 131954483134528) (lf 15906349229) (lf 15906349229)) (node (lf 5436416071) (lf 8265105201110486532124) (lf 5436416071) (lf 5436416071)) (node (lf 1639378441399517228) (lf 16577429564) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10330428900450345598984) (lf 3244381) (lf 1071978764487606352) (lf 10330428900450345598984)) (node (lf 4094107701) (lf 1144000076923781148) (lf 4094107701) (lf 4094107701)) (node (lf 12618104422856248672278) (lf 8265042157312772997160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056371) (lf 792708306576998408) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 107213659177000) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 1026930675867746376) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441811996) (lf 1144046258828066868) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889361469) (lf 130851279847436) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1368227) (lf 878300894658461736) (lf 1368227) (lf 1368227)) (node (lf 12819325103) (lf 1080973871932833816) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 16577003528) (lf 15504023779) (lf 15504023779)) (node (lf 141304358969569) (lf 96767358402586) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 999883785980477466) (lf 1335431)) (node (lf 11745419427) (lf 1035935128222482476) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288176160) (lf 7084306414808068325404) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 127008828350631) (lf 1112511163147206668) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9961593105863866925062) (lf 3424567) (lf 120958896275516) (lf 9961593105863866925062)) (node (lf 131404458762415) (lf 1008923977362178134) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925315) (lf 9372080982320913285148) (lf 1925315) (lf 1925315)) (node (lf 13503584176538449985582) (lf 15838666860) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 120409073885339) (lf 3178861) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564823) (lf 1008898685172187176) (lf 1564823) (lf 1564823)) (node (lf 15101239497) (lf 8412526040109193527340) (lf 15101239497) (lf 15101239497)) (node (lf 16980549845) (lf 8707863076682223829000) (lf 16980549845) (lf 16980549845))) (node (node (lf 999903581619609750) (lf 878300893584719896) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 95509714830349899919622172) (lf 131956697333860) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825364451415) (lf 9371909869724328706120) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664395965) (lf 1062934181702746126) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764917767) (lf 3260685) (lf 8117414157129253093408) (lf 4764917767)) (node (lf 96768366002312) (lf 1144021519413788718) (lf 96768366002312) (lf 96768366002312)) (node (lf 141300197695665) (lf 8486285986010308657180) (lf 141300197695665) (lf 141300197695665)) (node (lf 8120770601) (lf 10335182874) (lf 8120770601) (lf 8120770601))) (node (node (lf 5704458259) (lf 3522881) (lf 15838576720) (lf 5704458259)) (node (lf 106114751783057) (lf 131956831969382) (lf 106114751783057) (lf 106114751783057)) (node (lf 6375989263) (lf 9150395795362336374814) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762097385646) (lf 1062971569863491678) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537051025421) (lf 3252619) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639513) (lf 1135001673762045996) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9150620983040286703660) (lf 1794139) (lf 1794139)) (node (lf 8658034745) (lf 6936669403027247153164) (lf 8658034745) (lf 8658034745))) (node (node (lf 10625756967207516225560) (lf 878304192388087836) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557073053) (lf 7895909108658213191704) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194654) (lf 1080989269122383956) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887647) (lf 1062946276330831886) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 84122371432581) (lf 3195163) (lf 1062937480238071840) (lf 84122371432581)) (node (lf 7315267629) (lf 963877535123947578) (lf 7315267629) (lf 7315267629)) (node (lf 98531217821735768226848834) (lf 9297996768450533867548) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941739) (lf 1112511164489383968) (lf 1941739) (lf 1941739))) (node (node (lf 14429659287) (lf 3293521) (lf 1071965570347958342) (lf 14429659287)) (node (lf 8855301943827497320592) (lf 711654512695427100) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698602707) (lf 7379472340983537303592) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 999873890375286792) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506840682651) (lf 3408255) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104751532957909018) (lf 1008908580776837178) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14698569883) (lf 9297996781644673400884) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 792710505600253964) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677861009) (lf 900827138461597726) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592287) (lf 1080958478769815576) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 1144052859924365436) (lf 15101321437) (lf 15101321437)) (node (lf 70927023611969) (lf 1071965570347876366) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 221195) (lf 3195173) (lf 129754184122416) (lf 221195)) (node (lf 130304007577741) (lf 954873085252239432) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 8486511165991677591580) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091621) (lf 13289021510) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715631349897) (lf 3162463) (lf 9445732885811436437596) (lf 101715631349897)) (node (lf 1098981675520925874) (lf 864777999537930270) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430134471) (lf 9150485872852442087464) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056518695862450) (lf 108860778528776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636831121423) (lf 107214867136570) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504349) (lf 1135017066924834888) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218709) (lf 9371846811632964010042) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419772) (lf 8191246158425383026700) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6778429481) (lf 954870334661230632) (lf 6778429481) (lf 6778429481)) (node (lf 17114325167) (lf 1080987066072563736) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 990890333439754248) (lf 15504007331) (lf 15504007331)) (node (lf 141304358772929) (lf 8707655920994969059354) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 286727) (lf 141304224686273) (lf 108861986488346) (lf 286727)) (node (lf 1315106070263595042) (lf 1035935127954047016) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 70922862583841) (lf 6420178592157042720796) (lf 70922862583841) (lf 70922862583841)) (node (lf 134156258156770) (lf 135799081385996) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 1206988891270258698) (lf 3440943) (lf 8191246178216592326704) (lf 1206988891270258698)) (node (lf 61026184060967) (lf 131954818703432) (lf 61026184060967) (lf 61026184060967)) (node (lf 876611) (lf 8486529180390187106332) (lf 876611) (lf 876611)) (node (lf 9298240007368016167116) (lf 974928) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (node (lf 516119) (lf 131951999713310) (lf 516119) (lf 516119)) (node (lf 9076798001593970114710) (lf 8486529186987256873000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 130851011411976) (lf 8121131061) (lf 8121131061))) (node (node (lf 86441664369572614550798358) (lf 123158389719136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221977645) (lf 1135023663994601556) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053652125) (lf 1080989267377553466) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067180253) (lf 1071933684510752780) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 873787397950718084) (lf 3547567) (lf 9445723842328297963546) (lf 873787397950718084)) (node (lf 3825606697) (lf 1135001672419401772) (lf 3825606697) (lf 3825606697)) (node (lf 141300197744829) (lf 1080956280014962716) (lf 141300197744829) (lf 141300197744829)) (node (lf 1108016365720617126) (lf 103366105989134) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 97317584773261) (lf 3440955) (lf 8117459208518689669180) (lf 97317584773261)) (node (lf 35737416622125) (lf 1035951072684589152) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480269) (lf 8412490003615593103390) (lf 15906480269) (lf 15906480269)) (node (lf 132507192058063) (lf 17181335680) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 981886983952629915) (lf 3342701) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076653869361316282518) (lf 810742500590780460) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711852185) (lf 7084387488397454164012) (lf 16711852185) (lf 16711852185)) (node (lf 9298276040562678857908) (lf 720652908340822028) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53328528793629) (lf 1008913529116033048) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187741) (lf 1144040758854008934) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424395685918) (lf 9150611991234194735176) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513899808129212) (lf 891800691847462926) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355901063) (lf 3244303) (lf 120957017227296) (lf 13355901063)) (node (lf 12550791341) (lf 963877534721294388) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933595545760) (lf 8412526031313100505116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361843262521384) (lf 135800021450778) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 1243022086335823890) (lf 3293511) (lf 130856648556636) (lf 1243022086335823890)) (node (lf 132503030833321) (lf 138554572824700) (lf 132503030833321) (lf 132503030833321)) (node (lf 130856783569094) (lf 1080969474288910366) (lf 130856783569094) (lf 130856783569094)) (node (lf 141303419347121) (lf 76974940848136) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6241394717) (lf 3506553) (lf 6241394717) (lf 6241394717)) (node (lf 12953526441) (lf 131953073455150) (lf 12953526441) (lf 12953526441)) (node (lf 8255168603) (lf 9372080991117006307372) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315284664) (lf 8191048000041778364428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123705863954589) (lf 1008913529384468508) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971869) (lf 9297861658262689251352) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690051153) (lf 1117024664016584800) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881521099734106334) (lf 1071960072789655566) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110511187435657) (lf 3490077) (lf 8781641058972081029152) (lf 110511187435657)) (node (lf 7315365933) (lf 1144021520219095098) (lf 7315365933) (lf 7315365933)) (node (lf 127008023109831) (lf 9371810766343270563868) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056427) (lf 16577331248) (lf 2056427) (lf 2056427))) (node (node (lf 14429642887) (lf 3408215) (lf 8707863110767084290118) (lf 14429642887)) (node (lf 417827) (lf 900805697045331996) (lf 417827) (lf 417827)) (node (lf 7852499029) (lf 7084360464600666636328) (lf 7852499029) (lf 7852499029)) (node (lf 2007219) (lf 693629114774667272) (lf 2007219) (lf 2007219))) (node (node (lf 121506840682637) (lf 3277185) (lf 121506840682637) (lf 121506840682637)) (node (lf 16845873339) (lf 1026926277821235264) (lf 16845873339) (lf 16845873339)) (node (lf 53332555767837) (lf 9371810779537410097204) (lf 53332555767837) (lf 53332555767837)) (node (lf 9372081034554964132026) (lf 8117414146134136815628) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8264866511433774596240) (lf 1035935127282958366) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4228243487) (lf 7379535382582227583000) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490593) (lf 1112473779482869768) (lf 141302345490593) (lf 141302345490593)) (node (lf 14167680482238421467232) (lf 140746078945294) (lf 14167680482238421467232) (lf 14167680482238421467232))))) (node (node (node (node (lf 548899) (lf 141303419248833) (lf 129752707727386) (lf 548899)) (node (lf 6912532515) (lf 1144021519011135528) (lf 6912532515) (lf 6912532515)) (node (lf 70922862567473) (lf 8264852999531353325596) (lf 70922862567473) (lf 70922862567473)) (node (lf 134156258156770) (lf 1112485874379390988) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 774704907479523460) (lf 3211569) (lf 1062946276331094064) (lf 774704907479523460)) (node (lf 11142328850567662002214) (lf 1008922877850550356) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1679555) (lf 9150620974244193681436) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 16577691740) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85232590831888008332066826) (lf 3514795) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 774711504548495400) (lf 1515687) (lf 1515687)) (node (lf 14430150809) (lf 9150620980841263448104) (lf 14430150809) (lf 14430150809)) (node (lf 7852564565) (lf 990866690986868744) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606352326811) (lf 16107724944) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311917) (lf 1144031962760986710) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811278492) (lf 9371954901322555981888) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224719069) (lf 9445723834631716569100) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1006706695) (lf 3227913) (lf 792721500716531744) (lf 1006706695)) (node (lf 466985) (lf 900827139535339566) (lf 466985) (lf 466985)) (node (lf 106115557171377) (lf 7084324429206577840156) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040425) (lf 2023438) (lf 6913040425) (lf 6913040425))) (node (node (lf 96767761850508) (lf 3195197) (lf 120959567364166) (lf 96767761850508)) (node (lf 1369121227842879528) (lf 1135030264486920288) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6376005711) (lf 7379508364282998194206) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 1112511167039520838) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2214830107) (lf 3342703) (lf 2214830107) (lf 2214830107)) (node (lf 3825639449) (lf 954857688666898476) (lf 3825639449) (lf 3825639449)) (node (lf 16711753881) (lf 9371810775139363586092) (lf 16711753881) (lf 16711753881)) (node (lf 974935) (lf 891789696731037708) (lf 974935) (lf 974935))) (node (node (lf 35736342732825) (lf 1116999920173121560) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021045) (lf 1135043455203901560) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862815) (lf 9371981927318366765128) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023726687) (lf 1071944679626637326) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 22541666164743) (lf 3178773) (lf 140748226822176) (lf 22541666164743)) (node (lf 128654538801314) (lf 131954483036212) (lf 128654538801314) (lf 128654538801314)) (node (lf 581699) (lf 7084387479601361141788) (lf 581699) (lf 581699)) (node (lf 8255283307) (lf 10737836064) (lf 8255283307) (lf 8255283307))) (node (node (lf 1237015) (lf 3260747) (lf 140752387571806) (lf 1237015)) (node (lf 106114751733905) (lf 1144052856904466556) (lf 106114751733905) (lf 106114751733905)) (node (lf 184724396580942) (lf 9371954882630858309662) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011731837104) (lf 8781280757807751200776) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 4093878285) (lf 3375485) (lf 4093878285) (lf 4093878285)) (node (lf 16711622825) (lf 900818891184865332) (lf 16711622825) (lf 16711622825)) (node (lf 14967087323) (lf 1080987067548958766) (lf 14967087323) (lf 14967087323)) (node (lf 8389615675) (lf 720652911562194956) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954577) (lf 1116999920441557020) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401697948) (lf 7895918115857467949080) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332689952801) (lf 9150621013826612281444) (lf 53332689952801) (lf 53332689952801)) (node (lf 9408965512754617893054) (lf 14898937870) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7379382255801213173892) (lf 3490079) (lf 8781713116566119088160) (lf 7379382255801213173892)) (node (lf 11879686285) (lf 1008913531800387648) (lf 11879686285) (lf 11879686285)) (node (lf 8486466154191170060422) (lf 9371846795140289593372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792429613) (lf 1112511165563125808) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2214797321) (lf 3539287) (lf 1071977664975962192) (lf 2214797321)) (node (lf 1466531) (lf 131951865495580) (lf 1466531) (lf 1466531)) (node (lf 134155184283858) (lf 7379562412976084877352) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023603) (lf 8117288043145546956808) (lf 2023603) (lf 2023603))) (node (node (lf 990895282853224602) (lf 85771571191836) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9224227824150620029082) (lf 1135012668878323776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366271999406669852) (lf 9298167918430513791028) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727731888189) (lf 120955675049996) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8265006124671490523280) (lf 1144021518340046878) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575599) (lf 9150422813661565763608) (lf 12953575599) (lf 12953575599)) (node (lf 17248821409) (lf 9127223304) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002337) (lf 6936696432321592819738) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1335429) (lf 9482770506746634698944) (lf 8117459189826991996954) (lf 1335429)) (node (lf 11745435815) (lf 878307491996762156) (lf 11745435815) (lf 11745435815)) (node (lf 70922862469153) (lf 9371657643955939688476) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449927751) (lf 9396215820) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828892453707908) (lf 3326257) (lf 8781650074967428808752) (lf 918828892453707908)) (node (lf 12819243183) (lf 1117009268907638868) (lf 12819243183) (lf 12819243183)) (node (lf 1794255) (lf 1144046257217454108) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 16577708126) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 102815008792731) (lf 3309929) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 864783497096069160) (lf 1466535) (lf 1466535)) (node (lf 16711868617) (lf 7084360466799689891884) (lf 16711868617) (lf 16711868617)) (node (lf 16712114389) (lf 1152996279988125704) (lf 16712114389) (lf 16712114389))) (node (node (lf 999887088878043286) (lf 878287699444989976) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 68723570745373) (lf 1117015862554853472) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701911) (lf 1144046259633373248) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224522429) (lf 10334978062) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1543626759) (lf 3178765) (lf 8781442900588476366880) (lf 1543626759)) (node (lf 101716705222793) (lf 131954482987054) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728433) (lf 6862972507520915324956) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121000009) (lf 1112485875318915098) (lf 8121000009) (lf 8121000009))) (node (node (lf 10403111059) (lf 3350935) (lf 140750776959046) (lf 10403111059)) (node (lf 106114751783081) (lf 1117018065000661092) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 8412526032412612132894) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017710) (lf 135804584968272) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1946378253) (lf 3424627) (lf 1946378253) (lf 1946378253)) (node (lf 8120705081) (lf 1035922481959714860) (lf 8120705081) (lf 8120705081)) (node (lf 1117010369560772760) (lf 1080987067414741036) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2023639) (lf 1071933684510212108) (lf 2023639) (lf 2023639))) (node (node (lf 10625612834976808796184) (lf 783712100156669963) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138605) (lf 6641530511643681980440) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699514015) (lf 9372081006510169096264) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304358985967) (lf 891809487940616206) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1188989886728962057) (lf 3424537) (lf 8781541979780278698016) (lf 1188989886728962057)) (node (lf 1417261) (lf 878307492936286266) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 8486340029205837201436) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 891800691847618592) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893331) (lf 3211601) (lf 990900775847329862) (lf 10268893331)) (node (lf 7084346957107568115856) (lf 1035911486843437080) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430150867) (lf 1144046257351671838) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 9126920200) (lf 958547) (lf 958547))) (node (node (lf 85837127663781805736280076) (lf 3539325) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11584834534455804051482) (lf 1135006071808557108) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967070931) (lf 8264979113515059462196) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 9445453618654073847820) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677893777) (lf 878297595452440606) (lf 106113677893777) (lf 106113677893777)) (node (lf 1564735) (lf 9150296712871999160344) (lf 1564735) (lf 1564735)) (node (lf 70925010313249) (lf 1117024664419237990) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841345) (lf 990900775847247886) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7379454317793767399556) (lf 3293473) (lf 11811815472) (lf 7379454317793767399556)) (node (lf 15906218125) (lf 1116999922857476160) (lf 15906218125) (lf 15906218125)) (node (lf 44535120453641) (lf 8486466129995403804700) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788191944845590572) (lf 891816092325429308) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520954929289) (lf 3277149) (lf 1153043558988234832) (lf 88520954929289)) (node (lf 466997) (lf 756691608480841758) (lf 466997) (lf 466997)) (node (lf 12618104419007622332438) (lf 8412616109902717845544) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 8117360100739585015816) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454287) (lf 94567664214060) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026781) (lf 1035937875122503752) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 1080969476167958586) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366109) (lf 140746884644876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1859747) (lf 878304193193394216) (lf 1859747) (lf 1859747)) (node (lf 12819325087) (lf 9371846792941266337816) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 891811141637423112) (lf 15772459235) (lf 15772459235)) (node (lf 141304358969537) (lf 792718202181648410) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1062934181703188506) (lf 1597575)) (node (lf 15503515811) (lf 131952938606636) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268019740704) (lf 7379454319987958022172) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143297191) (lf 98416625664014) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9961593105864873598986) (lf 3506487) (lf 122058407919676) (lf 9961593105864873598986)) (node (lf 16040452263) (lf 1035945575126450262) (lf 16040452263) (lf 16040452263)) (node (lf 1925339) (lf 6346436652957855711262) (lf 1925339) (lf 1925339)) (node (lf 13503584176538181550126) (lf 16577822828) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 102815008776339) (lf 3195245) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023615) (lf 1026913083681701928) (lf 2023615) (lf 2023615)) (node (lf 16711950549) (lf 8486313016404165951532) (lf 16711950549) (lf 16711950549)) (node (lf 16980549813) (lf 9445732839631948070920) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581552459926) (lf 878304192119652376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 95509714816837451367415836) (lf 1135032460087623780) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825364451359) (lf 1080987069293789256) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104127525053) (lf 1071941381091704846) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4765048839) (lf 3293453) (lf 8707709967489032486944) (lf 4765048839)) (node (lf 101166412513416) (lf 878304193998700596) (lf 101166412513416) (lf 101166412513416)) (node (lf 141300197695649) (lf 9297942725255005323292) (lf 141300197695649) (lf 141300197695649)) (node (lf 1621361843396968520) (lf 12013748250) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 3557007385) (lf 3547567) (lf 15972810832) (lf 3557007385)) (node (lf 132504104607919) (lf 1117019164512288870) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731087) (lf 9297969747952281223198) (lf 7449731087) (lf 7449731087)) (node (lf 9372022478413690945710) (lf 1153057309192093790) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129237069837) (lf 3375481) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526453) (lf 1144008873016803372) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 1135039059036438572) (lf 6376104027) (lf 6376104027)) (node (lf 13872528070710259515448) (lf 84671790792716) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10625756967207516209176) (lf 878307490923020316) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472877) (lf 8412417942723020161048) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 9298185950421209350228) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887615) (lf 1071953475719790606) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 92918464454789) (lf 3244315) (lf 1071944679627030560) (lf 92918464454789)) (node (lf 33538393350157) (lf 1008913531397734458) (lf 33538393350157) (lf 33538393350157)) (node (lf 98530627489893313900199942) (lf 7379562406379015110684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943843) (lf 1112492473865175088) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546515) (lf 3342673) (lf 1153030364848586822) (lf 10671546515)) (node (lf 8855301943827497287824) (lf 756690508969213980) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430134419) (lf 8412490009113151242280) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 1062924286097997832) (lf 2023669) (lf 2023669))) (node (node (lf 103914386186381) (lf 3441023) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819341499) (lf 131953878761530) (lf 12819341499) (lf 12819341499)) (node (lf 16846119067) (lf 7822284277342989189172) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 8117360102938608271372) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863905425) (lf 954870333990141982) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523358271) (lf 6862999526919656341528) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490653) (lf 630578718045208584) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 120952453726222) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1155085) (lf 3227941) (lf 130853695766576) (lf 1155085)) (node (lf 130304812884109) (lf 963880284506996808) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490503816) (lf 1080987066340999196) (lf 13490503816) (lf 13490503816)) (node (lf 132507057823917) (lf 13288529990) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10805780617) (lf 3211615) (lf 10805780617) (lf 10805780617)) (node (lf 1098981675520925874) (lf 900806796556959774) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967038151) (lf 9298059825442386935848) (lf 14967038151) (lf 14967038151)) (node (lf 2007157) (lf 9127460872) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165839) (lf 107215269789760) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860085) (lf 1144024266179592264) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890928797) (lf 8412670162993851039802) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658288700) (lf 9445624755439914237964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6778429485) (lf 963877533915988008) (lf 6778429485) (lf 6778429485)) (node (lf 17114325151) (lf 9298167903037351002136) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 999897532694511624) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224751857) (lf 8781442897289941483546) (lf 141304224751857) (lf 141304224751857)))))) (node (node (node (node (node (lf 548871) (lf 141303956250849) (lf 10335420442) (lf 548871)) (node (lf 1315106070263595048) (lf 131954482937896) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 35738222010417) (lf 6641539521041959993372) (lf 35738222010417) (lf 35738222010417)) (node (lf 134156258156770) (lf 1112473779751305228) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 95117487743109) (lf 3457327) (lf 8707755012281399296048) (lf 95117487743109)) (node (lf 34637904994319) (lf 1117002671837872200) (lf 34637904994319) (lf 34637904994319)) (node (lf 876635) (lf 1080989265364287516) (lf 876635) (lf 876635)) (node (lf 9298240007368016167084) (lf 2023504) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 32437673631771) (lf 3375457) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 1116979578671136798) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255893) (lf 1080989266169593896) (lf 15101255893) (lf 15101255893)) (node (lf 8389566565) (lf 140746616209416) (lf 8389566565) (lf 8389566565))) (node (node (lf 86441664369572614550765582) (lf 125353990062147) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738221977629) (lf 1008923973939626070) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811344076) (lf 1080973874617188416) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139105067180221) (lf 1152998479011381260) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 8781650062872800903194) (lf 9463472261)) (node (lf 3288670217) (lf 1135014320024813612) (lf 3288670217) (lf 3288670217)) (node (lf 106115691323553) (lf 9150341751067296202780) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 417806) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 97317584773257) (lf 3506491) (lf 8707863105269526151228) (lf 97317584773257)) (node (lf 35737416622121) (lf 131956428505155) (lf 35737416622121) (lf 35737416622121)) (node (lf 129757137707148) (lf 1080958479172468766) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507192058031) (lf 108863664291910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 981886983818403986) (lf 3162479) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 837764098355052588) (lf 1515577) (lf 1515577)) (node (lf 16711950537) (lf 9297996777246626889772) (lf 16711950537) (lf 16711950537)) (node (lf 991351) (lf 792710503452491788) (lf 991351) (lf 991351))) (node (node (lf 35736342749209) (lf 1026927927625547800) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472891) (lf 136355549151352) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862875) (lf 9371972920119112007752) (lf 140202833862875) (lf 140202833862875)) (node (lf 9335178535360133824700) (lf 87966299193358) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13356032135) (lf 3260687) (lf 122056528871456) (lf 13356032135)) (node (lf 12550774947) (lf 1008913530995081268) (lf 12550774947) (lf 12550774947)) (node (lf 9445602264933595480224) (lf 8486313007608072929308) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1925227) (lf 1112511164086730778) (lf 1925227) (lf 1925227))) (node (node (lf 1243039678521868306) (lf 3162443) (lf 140752253354076) (lf 1243039678521868306)) (node (lf 106114751766673) (lf 139654084452478) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513262256791076936) (lf 1080973872335487006) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140753663541484) (lf 630578719991365640) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 33537319477261) (lf 3539321) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526425) (lf 1116988374764159022) (lf 12953526425) (lf 12953526425)) (node (lf 6376087579) (lf 1080969475362652206) (lf 6376087579) (lf 6376087579)) (node (lf 2056315) (lf 9445426597056309575692) (lf 2056315) (lf 2056315))) (node (node (lf 88521357598865) (lf 1026927927893983260) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100905906333) (lf 6641539518842936737816) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329693) (lf 1135039062526099552) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099734106302) (lf 13288128526) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110512261177481) (lf 3359007) (lf 9445723845626832846880) (lf 110512261177481)) (node (lf 7315234829) (lf 900827140743299136) (lf 7315234829) (lf 7315234829)) (node (lf 8486466157489772093634) (lf 8412616103305648078876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 891811144321777712) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 3424599) (lf 8781650087062056714310) (lf 7895918115861830975622)) (node (lf 417811) (lf 954848892573876252) (lf 417811) (lf 417811)) (node (lf 1531287651155091538) (lf 7379508369780556333096) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056439) (lf 8117261021547782684680) (lf 2056439) (lf 2056439))) (node (node (lf 121508719763613) (lf 3309953) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393243) (lf 1035933477075992640) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057693) (lf 1080973873811882036) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 8707709956493916209164) (lf 2072701) (lf 2072701))) (node (node (lf 8265006124671624773784) (lf 131951999082526) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341871) (lf 7822257240352062128152) (lf 8523341871) (lf 8523341871)) (node (lf 17248821469) (lf 806232303356608520) (lf 17248821469) (lf 17248821469)) (node (lf 14167680482238421270592) (lf 999920069864292366) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 9518817198302440800262) (lf 9482770506747171700960) (lf 130852219371546) (lf 9518817198302440800262)) (node (lf 6912598055) (lf 810742495423397932) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567457) (lf 8486213928416270598172) (lf 70922862567457) (lf 70922862567457)) (node (lf 16376496357) (lf 1112492471449255948) (lf 16376496357) (lf 16376496357))) (node (node (lf 918820095555379332) (lf 3244337) (lf 1071953475720052784) (lf 918820095555379332)) (node (lf 91277957943850287122137102) (lf 1026937276360065108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794253) (lf 9298194926834138529820) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 14898937907) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 85232590957989897477251082) (lf 3178857) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 783718703803252776) (lf 1515671) (lf 1515671)) (node (lf 15101255881) (lf 1117024660258488360) (lf 15101255881) (lf 15101255881)) (node (lf 7852433461) (lf 999873890375827464) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606352326807) (lf 136352529252472) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311901) (lf 1026943870007279712) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298154428528259072156) (lf 1080989267780206656) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224719037) (lf 8707863078881247084556) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1543577607) (lf 3260681) (lf 8117360113933724549152) (lf 1543577607)) (node (lf 335881) (lf 954870335063883822) (lf 335881) (lf 335881)) (node (lf 106115557171361) (lf 8412490002516081475612) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121016393) (lf 12013142030) (lf 8121016393) (lf 8121016393))) (node (node (lf 96767761850504) (lf 3277117) (lf 122059079008326) (lf 96767761850504)) (node (lf 1369129474381430828) (lf 1144037463741677664) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449747535) (lf 7822230222052832739358) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 1153030368271532102) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888236557) (lf 3482023) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639541) (lf 963864887921655852) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227720) (lf 1080973873275011116) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2040055) (lf 76971182768140) (lf 2040055) (lf 2040055))) (node (node (lf 53328528777241) (lf 1135014318682636312) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399599773) (lf 5829873772398985314328) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699612375) (lf 1117024662405972040) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711704186634747998) (lf 1153009474127265806) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1188972293469052934) (lf 3195157) (lf 891800692518862880) (lf 1188972293469052934)) (node (lf 128655344124076) (lf 1116999922052169780) (lf 128655344124076) (lf 128655344124076)) (node (lf 1630403) (lf 7379535384781250838556) (lf 1630403) (lf 1630403)) (node (lf 7449960547) (lf 12013797408) (lf 7449960547) (lf 7449960547))) (node (node (lf 2080579607) (lf 3293515) (lf 130857722298476) (lf 2080579607)) (node (lf 132504104607913) (lf 702645114417414168) (lf 132504104607913) (lf 132504104607913)) (node (lf 184724396580936) (lf 1080989265498505246) (lf 184724396580936) (lf 184724396580936)) (node (lf 140753663541424) (lf 9445363544462503018504) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 6241361933) (lf 3391869) (lf 6241361933) (lf 6241361933)) (node (lf 16711622809) (lf 1008905282241953844) (lf 16711622809) (lf 16711622809)) (node (lf 14832853203) (lf 1144046258425413678) (lf 14832853203) (lf 14832853203)) (node (lf 8523833435) (lf 8117288045344570212364) (lf 8523833435) (lf 8523833435))) (node (node (lf 123708011454623) (lf 1135014318951071772) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401632412) (lf 8264852997332330070040) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 1117024664285020260) (lf 70925010329633) (lf 70925010329633)) (node (lf 2105473) (lf 15838576654) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7379454313395251101828) (lf 3178785) (lf 103365904662576) (lf 7379454313395251101828)) (node (lf 15906250925) (lf 1026927930309902400) (lf 15906250925) (lf 15906250925)) (node (lf 8486466157489704943750) (lf 8412670146501176623132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 1112518862144634928) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3825475609) (lf 3178845) (lf 1153042459476590672) (lf 3825475609)) (node (lf 1466515) (lf 1116978479159509020) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 8265006128515753967656) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 9445453616455050592264) (lf 2056419) (lf 2056419))) (node (node (lf 990895282651873420) (lf 107212853870620) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 963880281084444744) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 1080989266974900276) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492573) (lf 122055186694156) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1335331) (lf 878296496611885096) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 9297996766251510611992) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564941984) (lf 12013600776) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304359002305) (lf 87971265249306) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1597573) (lf 9482770504547611443392) (lf 8707755000186771390490) (lf 1597573)) (node (lf 11342766215) (lf 900827139401121836) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228421268288241712) (lf 6641584557038233780252) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6912794663) (lf 16577036300) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448981879698046982) (lf 3359031) (lf 108864268189756) (lf 9961448981879698046982)) (node (lf 16040468655) (lf 1135023667417153620) (lf 16040468655) (lf 16040468655)) (node (lf 1925327) (lf 9298275991627431346204) (lf 1925327) (lf 1925327)) (node (lf 13503584176538450182222) (lf 15838576691) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 120407194837147) (lf 3391851) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466519) (lf 900812294115098664) (lf 1466519) (lf 1466519)) (node (lf 14430052505) (lf 7896017206044386557996) (lf 14430052505) (lf 14430052505)) (node (lf 16712114357) (lf 8191345235418162102280) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140627843104918) (lf 878294296514854936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95507501207548606221221916) (lf 1135030261064368224) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332690001951) (lf 9371900862525073948744) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664527069) (lf 891797393312530446) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617368583) (lf 3195149) (lf 103364830920736) (lf 2617368583)) (node (lf 828759099802173576) (lf 1116999921649516590) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197728417) (lf 7895990175650529263644) (lf 141300197728417) (lf 141300197728417)) (node (lf 8120999977) (lf 846775146571595802) (lf 8120999977) (lf 8120999977))) (node (node (lf 14161240211) (lf 3375425) (lf 14764703824) (lf 14161240211)) (node (lf 97318524493969) (lf 1135032463510175844) (lf 97318524493969) (lf 97318524493969)) (node (lf 5302181903) (lf 8486313008707584557086) (lf 5302181903) (lf 5302181903)) (node (lf 8855513644349823500462) (lf 135805524607056) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4093878299) (lf 3473779) (lf 4093878299) (lf 4093878299)) (node (lf 3825541145) (lf 131952939237420) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253129368) (lf 1080989266438029356) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2039929) (lf 5903651734897633214476) (lf 2039929) (lf 2039929))) (node (node (lf 10625756950164884652056) (lf 783712101566103580) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138589) (lf 6862891440528599253016) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 8412724220483030745172) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985951) (lf 96762392346638) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 92918464454791) (lf 3490073) (lf 990879885126402080) (lf 92918464454791)) (node (lf 4094042157) (lf 900827140340645946) (lf 4094042157) (lf 4094042157)) (node (lf 56630687899719) (lf 1080966175619760156) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726115) (lf 98417028759584) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671562903) (lf 3244369) (lf 999907975236288582) (lf 10671562903)) (node (lf 8855301943827497320616) (lf 131951597060120) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14698586323) (lf 6641602578033813061672) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 891787497707782152) (lf 1007699) (lf 1007699))) (node (node (lf 88521223397517) (lf 3359103) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751533025091634) (lf 1144013271063314484) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846151899) (lf 8486340042399976734772) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 6936768482219049484300) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863938193) (lf 878300893987373086) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592315) (lf 9297870665461944008728) (lf 4362592315) (lf 4362592315)) (node (lf 70925010214945) (lf 1135043461646352504) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023808609) (lf 999907975236206606) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 106507) (lf 3326241) (lf 120958090969136) (lf 106507)) (node (lf 103915728511117) (lf 1135014321366990912) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528713) (lf 9371909845535072895004) (lf 4899528713) (lf 4899528713)) (node (lf 1639378441399468076) (lf 1062952878165819452) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10805780631) (lf 3293533) (lf 1153051255569743952) (lf 10805780631)) (node (lf 499765) (lf 774706006990356510) (lf 499765) (lf 499765)) (node (lf 12618104422856248573974) (lf 8486403086197690269736) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1859763) (lf 8781442887394336833544) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165851) (lf 107214061830190) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311931) (lf 131954818285640) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 9298023806540972556346) (lf 121510733455517) (lf 121510733455517)) (node (lf 68726792364093) (lf 891789697402585100) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3557138473) (lf 878307491728326696) (lf 3557138473) (lf 3557138473)) (node (lf 17114325179) (lf 8265105198911463276568) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 98415418146824) (lf 15369789603) (lf 15369789603)) (node (lf 141304358904033) (lf 8117360110635189665818) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1071941381092147226) (lf 1335443)) (node (lf 15503581351) (lf 131954482970668) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228420168508112928) (lf 8264898035527627112476) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1108016365720846534) (lf 135800021008398) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81605370723245044522893318) (lf 3522871) (lf 129754989428796) (lf 81605370723245044522893318)) (node (lf 16040583343) (lf 131955758227542) (lf 16040583343) (lf 16040583343)) (node (lf 1053962173398220994) (lf 8412471989217083588638) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507192090855) (lf 15973376110) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 120409073901723) (lf 3244397) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 131952670801960) (lf 1368215) (lf 1368215)) (node (lf 15101239449) (lf 1080962878158569516) (lf 15101239449) (lf 15101239449)) (node (lf 16443547861) (lf 8781713103371979554824) (lf 16443547861) (lf 16443547861))) (node (node (lf 1318945) (lf 878307490654584856) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 1144039659342381156) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364418591) (lf 9371954905720602493000) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345131228) (lf 792721498568917006) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134560903) (lf 3326221) (lf 8781496943784004911136) (lf 10134560903)) (node (lf 828759099802173576) (lf 878307492533633076) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197630113) (lf 6862999529118679597084) (lf 141300197630113) (lf 141300197630113)) (node (lf 1621361843396968488) (lf 10335739930) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 5704491033) (lf 3162439) (lf 17180917840) (lf 5704491033)) (node (lf 132503030849681) (lf 1135033563021803622) (lf 132503030849681) (lf 132503030849681)) (node (lf 14966972615) (lf 1080966175753977886) (lf 14966972615) (lf 14966972615)) (node (lf 141303419363565) (lf 630578715562180616) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51131384569883) (lf 3408249) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622761) (lf 900815592649981998) (lf 12416622761) (lf 12416622761)) (node (lf 6241869907) (lf 1144046258291195948) (lf 6241869907) (lf 6241869907)) (node (lf 17249018101) (lf 7305604284502109274124) (lf 17249018101) (lf 17249018101))) (node (node (lf 88521357631641) (lf 900827138327379996) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472861) (lf 8486204919017992585240) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 1080987070233313366) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358756543) (lf 12616957966) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 110510650499205) (lf 3277083) (lf 1153009474127659040) (lf 110510650499205)) (node (lf 59927477755949) (lf 1035935129162006586) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217785703672605851654) (lf 7822284264148849655836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846282987) (lf 11811577904) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429642899) (lf 3375445) (lf 8191345269503022563398) (lf 14429642899)) (node (lf 8855301943827363070096) (lf 774704907478728732) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8043744303020015894674) (lf 1080958479843557416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 1071931485486956552) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230797) (lf 3473791) (lf 121506572230797) (lf 121506572230797)) (node (lf 105016045559963) (lf 1116994971833925690) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675162) (lf 8265006135112823734324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816731) (lf 8191147079233580695564) (lf 17114816731) (lf 17114816731))) (node (node (lf 123708011454617) (lf 963877533244899358) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341807) (lf 7084360455804573614104) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212065) (lf 98415417606152) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590849) (lf 122052099571726) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 147336437276682) (lf 3309861) (lf 140749300564016) (lf 147336437276682)) (node (lf 1062952877965025420) (lf 1008916280780783688) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 745551) (lf 9150593952646429409308) (lf 745551) (lf 745551)) (node (lf 139104396091565) (lf 16577511494) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12416458905) (lf 3277151) (lf 12416458905) (lf 12416458905)) (node (lf 134152768102578) (lf 963857191340261406) (lf 134152768102578) (lf 134152768102578)) (node (lf 14967038103) (lf 9371846801737359360040) (lf 14967038103) (lf 14967038103)) (node (lf 8389599349) (lf 120955406614536) (lf 8389599349) (lf 8389599349))) (node (node (lf 17044242358287) (lf 109964250185800) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064438813) (lf 1008922874427998292) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218701) (lf 8486457139288823463994) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224768237) (lf 990868890010124300) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1315079681447624738) (lf 1008913530189774888) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 9371810785588751483038) (lf 1080989265095852056) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1876069) (lf 1062947927477813256) (lf 1876069) (lf 1876069)) (node (lf 141304224751841) (lf 103364428267546) (lf 141304224751841) (lf 141304224751841)))))))
set_option maxRecDepth 524288 in
private def p39825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15348eb4877916a21da93ec2f70189197e32f865d0df549ee23c9216a4f3102c0dc50db896212b47eb50d7a1ce436c25c90d6a1cf12bc25690e6a4ef06349155211a42242aa93ac02d242d49ce010849ea4e30d4c128526f8ab20492936c1f504a5482e2f2920aa4d71f0c2de52698e66188c37086ef0f4d499e3ad8252a4cb1eec35c52639362072c4de52618e221e9a92fc49f24bb114c37d525b8a9a48f292cc2f7073d495e076804ea4ab2234456c94b11590d1e1a38440a4a7171c2b75251868a110a927d20303d549360098126a497127412952498452180c10051bb8ab204a2457c929115d20fe45a883e8907120c23f91baa48f24a443952458cc209fc12748f1929623c2921c6610d71490633082530046127a91fc92111ea15ba91ec661093d48ee2f085bca47315343dd85dd0b7948de38d87a0a46b052c2b752338bae48c623c84cea45f103411882b0a45b1984129522b8ab2048a914c165011d489e26792258562488e8fa88daa44312048ff521f8e6a1cc42e0521d8e6a1cc42db51f9891a122c23d8914a3df0c5437b8620a3db01fc41a88371292252c42c882b021a000c0294083a3f2484c8f784ad0962120c24091ed0bae020c7e6521982ce07b2041c0832431486e04088351292216409a91baa4333f2c2518f2a8107170c7d1848f091613f42dc818d1f9e3e5409a8267010547b68f684b11fa547e68f691f8a42f089c029521586c604928f6d1ed242712ac908c4b11f8d217e494885ea41f1b0c35c520d89fa16da905c7bb0b7947b68f984af0962170c8f647838f061e3c37d520984524542903c3650ec947b6247848b09fa47b28ffd1fd0101248e3bb91fe8107248c04152058b7e23da901c42b087a0c92900c2ef05da00928ffc14f04d201fc8fed11d0ce5453e118914e924720f44818923222d47ee40c86ab102547be25684b11f9a47ec25584b123de13f47e351fb894212c47e591f9896217447e951f7a19a174486051f59206224a8f9c4ad23e312c47e651ef895e12c42e1848f091647b62db87bb1fa147ae00991e9894a025289fc4a1227d479e03b814100fd47962e984cea3c7021488e86708b7f240c49145bb8b7e12542dd51e1892e12742dc46a18d521a8424f51778e620fdc8bb47c98e621f228efc3b10eb61e828eec34d047d0bf6174834105f9476e02888419082252441451d9861e0c2c0ce51d78bbe1632468c8d10911475604091d38992474641f88b511b9473e1f88442905b24ec416518f89c2161a4abd18f12ad47364a5891ca3971c543a251c987e21fe4224435985c6041c1ac51c785c60d628e2c30f0616064a8e1c95912ad1d16397834d0e8947062a38181021946fe18d8448a37b075422351bb816604328dcd121106946de18f8192a36b230c49d8844a36723ec4a488d2917722ec45e8954a363214c450c959114146be1858238a35b086431144f581a6134427a51ab8e5e1d128d4c0fd00d945c63979170a34f13f42dc51a581fa079a8d1c4e90df5468638c867b0f3d467e397834d22e146761fd86b6a3370d141f882cf0885238e8c788e2a3331c7417f519782a23d0a8cac7310eaa1f128c9c1391fdd464617483b9067a1c7417e51798e6645e28c7c9591279463633f87a4a31722e44a0c9431281462638c87a286030ba418041998eaa1e820cac195063606628c3c2cb0da1461609c8f36a30720dc4a58870904b209445d5181826a3e228b9d17301e521564a18854a2ff1cbc3899179061a1d12498c72f0e2e0d0c3a24827904e24c436d517d99d2214a8bdc30d06161f1c3778620a2f317cc31151778ec21f2244bc827112e0c1a8bac21f0d4e18928b9c855128622e28b8c7110e8945be39082fea2db03f4038485781ce0c92411c82310ad45ae17587310ec21bea17dc2e905f50bfe17482fea2d341ec3b79076a2cf0f7c8b2c74d06af0b8c1ab4ce992b2238a672c7550f8d1ea62a9812285f30ba417c47a58f521b7c3d24c1b983633941bd8ce8a2c71c6c3d3512b87b21074307c307225622da304c733043a17ec310444b8c121b84307444788960c2c223516186160c6411e515f9b22375c3ea8dd8a2bb1c7c302515b8ff60fc43e4443b869608fa214c43b08520c9248ac4fd08d120864108914a2b30c6422144f78e5a13da147c28f22af0c1c8aac8851286226a235c44f08d5257e1a2834b03d524be4af8887925e221a120c2190c4908ee11d830d0481454e10f85f30c41454612c914f81024536156914b906e252c446514988ee44c28a3c2970d6d45162b79143907623d649488f4a28308bc029513f8cb6127a89ec1f50df544ee13a868890ff240c43f51398aaa1bea1afc35f0316048289bc289013544d613a868aa267156424f511ba236020603b8080a26300cc029409b80f2026a897c06f00da0d2c11c512d868e112245fc949117d44ae4ac8896a25303b40db51278072026a888c3fd0eaa4442892c8352247252442040f581ea0c92890c94910b1447e42d894b1085447649189031079446e1009119907221f649d887ca22f180c33851158ac61c243be490b921a242a889c4d109e5444639885ad0fda1f22887c73304320c92886c3f70ec20db2885c3db03561072884c21f0c4d441e28280db0a71441604481d102e1440e1619101811209fa87fc04508dd43f61948371082d) (ReplayFast.packedGroup 6 0x4dc686b806aa6df1e2c37d536d8f221a129b5c843106e02129b4c819102e1d543e6536787ee1d843e652e1896a4b829b2c5f30c414d8e3f487a2a6c3122c24b8688a6bf19543608688a62f12f498b535d81fa01aa9adc54711a2218c08640fb8a86044207ac0fb01e94d6694f86df0dde1d6c9abc60b0d194d5641f807ea35311c48d45353906a01fa9a8c50101cd4d3e1f9929ea27b046c2ad855d227a09429a6c05308be22fc414534b8f7616da9a4c48910be4d1e059813902194d163b1836ca687448c04c534190be211c04c533f9086026299ec5e90b194cee18c8238a67303f42f681e4a66f1dbc33b5335814a09b4998801501194cce00c806ca66309b495c532f840221f448f8670a65b180c3205133898644ca995c09b265321248fa82aca64f010c012532589fa119a991c0b30a8601e499082810136210c42d800f25ea49c60f79270a643093412781ef06a6207c42e8110a63f210c42d931d8166043298dc0fd00e54c66968806aa62f00b489b5315887e029c0f55313852a0c92988c83501094c3e35e85bb261b1844985c4ef08c14c262a1810ea49300149245307887e1b0c16e53059152258a981c6732603121c2b752ff8ab2250a97ec7bb10294bde890854325ee043297dc14f01094be644c895ca5ef002c44d52f58a864bce0598110a5c3185422f52c18f561a5a94bc0a7252d4afe0a7807e80eb01d4893526b884e4b8291cc5472435482e0168098a3f3098404051ef898211a28f1c02d0135470642191a7906e02028bdc27f0499444e1449126a20f060449c90fd80060262873c64905121a6a86bc233046a0c924b3c02d12cb20d4891809a92b312fc2a691a692a301dc8f1494f8e6a441a4a5c4ab2581252625592be9287130c905493b898649aa27ac72d09e924e603d91c0926f1cc48bd4915897e24521adc2e306b50d56171835489e71cb427949358e5a444a39ec7270e791ece39487b28f5f1ca43d747b18e521ec2230c44d08c1044e03d8112821701ec085411180f60442087c07b021d116e226845a88bf113422f410d80f6043204ec0790139025e03c8096813f01e404f409980f2026222ec44d08b924ce1eb90fc80ff01dc03f408580ee0212470c8e121ad243602191f891c312ac87348bd898648e2454c8bd1151233e4a188ce9133250c44c48b592862382459c8b51165220645a888090c722d4431484b916a212a463c94b118d003e4a5800e90f7252c43d48eb921a23aa432c90d10c924a64a8893291972544465492792a2253a451c9511145219e4ac88669207240c4b348b1920622c248cc92912c9207e49d881e922724ec48948c39276230a44dc9491135206e4a4881a922f252449348fb929223ea36dc9390db5233e49a86da919b24dc36d46539232194a465c9170ca5122646684889193232c24448c79192122244ec8cf0911226e4638488860f2274183489991360c1a40ec899060d003e40e800e903f207c007481b9036003a893c4b700f2449a8d6c733235933963988ce4a2eb1ccc8ba519b8ff2466a8adc73122b5454e399915284831ccc120446f889e11ba233c44f08cd43fe22790fe8f8b1cc43e247cd8e621f323e3c7310f8d137e22884de8f971cc43e546238e66188a884c7332211189e39986268c3f1ccc30f46218e661882312c7330c4911b6227846c88d3113c23445fd88a617f2282c7350a091bb637691eea5e31ff48cf48ff925223fa90dc0772435091e00f8247024d4bbe23d806ca5db130424f52b58aa24ad2975c47b0bd203f403981e525d308d4119818b25cf062419252e5897e469a495c90312554b8e3d6869aa5ab029425192d4a5a7029c96952e188724b4296fc75b04a14b76074817303c94b4601f92d0a5b7099c04052d9814a4b5e251816525ab09b404952c781424b1a969c1e503da01ac0c8818f08724b460208324a45302942519228a59f192434d463d8c2a18f2966c3071136250c442828ca597130c2a685df0b714b262389140a58f128c0b292c5804e023a419c8b510654b0e0ad87a8a58311cc26552bf88ea132a95ec22f229101d6140824c80e701cc0088074a5771c643d052b98cc20a5c12652b78eee15ba95ac54f0df5435e86b84b3096a43ca946c2f70195227e18388bd113d498640a9261102d216e4a5885a90e74a34439526d8cc649b27f6cfed1e923cec0998f649fdb3fb4097814920013fb681d813d1fd94ace4158837929620da958c451093d4abe84d876f21454436175910ca55b29b453c87d714e94aae3559240a5531d7c3e452a7846202048a582b0a54b452c157529d87de4a740cd489392060a0444982ae86db0bac1fa836c9e6f3cdc0a3813102963d0a79bd2a502a604fc79b52a59e9e04ec7f8523f890211fc3bb923ea54708a410052a18baa15ba94fc2eb06d94a761878440a537102c15752998cca1bea94bc0fd03d50e6e206839aa52b19841275293829a05447bf4895916a225226ac4d50df548fe91f8672a52308c48a4528f81122c12499c9330db521b6486886ca2ab44844554291860e45541485211a42212dc2558fc8a51b24a4417528b8ada4a2647888d4923b24744a588d4a50f20ac427c94b109d4a161fe87c890a324ec428528392822422473c94311cd4a062298663093d49fe33286630df5216642c894910dd48ee3dd923aa3af)) (q (ReplayFast.packedGroup 6 0x54de32484af113554d60169343a68620d2907c7bb241d54ce0ac9502aa6305cc2dc552fa1fa0432a96c027014201b2a95d1430ad954a629e84ad118d164621f80fd0b21549e2858468aa4b00e422f4591814e07b22c5c58b091e1642a14c12d2851548e24e811f04a554861b4836b0f8d1a3e013868eaa3f1eb42d1551d82d209dc049551b8026023a8fed1fd010954660c790d688bb00e422e52d382e606440c7809f21ae0a0496981c305a9545e2ac818d0b7154562a19346aa2709d4a88c65b04a1543e45988f8aa1b17b421b81ecaa1706440f55509a3a213329b8c0a726e1541e41e8080aa0b1e5421b858b0a16204c40c86a30d95540e248848f06c6540609394ff803e0942a7ec03308b950ae09e807e909b03b409680b3018e21348919121285553ee00880190aa6057c24f812704920252a1bc363024d1a3e25294368d0f1a1c248868ea9f31a9c10f8620a9ef085411c421b804a480410d83248eb3033c0d480f28eaf1d5c3ac849ea9eb0f9c3d854f3894605942c4511d8c064472a78c7550fda1e7aa77c751238d53b61f5929ea9d71c242b4877ca9d31d243d854e7a08a1dbc82454e5808611a4289806c99cb1fac1fd86ab19c9538e3ea94e187ba1062a6fc6a30f95528e1ed84189b571a843e34da5878a0bf26d0c7030fb2528c39e4cfb822a0db267bcda119f633dc3148cf49b43369431b86311b4136966d5862d1b4953761ed94db8fbe0cd439e94d9a3161062a6bc8d70995535625884cb2912026aa69c6550d1553463aa87c8a4a714f492954cf814a024aa66c1652669532e2a684c3093d53264a594c791aa20dc96d54c5896200b49ebd3d72905530e9be88d4a98312bc26554bf8c06446a464c44d119152f6a449126a977171426354b7806652dc97054b98bd2056c2c3910d092a1af2a5bc8bf11a62522a5ac3fd0f9952ce2e884c6a8fb179ca3e548d906e175ca4654b18c8e1d9c345549182ae5242a57c89b295b246c33951e1892e47842db83fd0f8d52ae24e8688a953056ca53c5530b1152961409126a947462c20b54a18bba4d2aa4fc4e909d64ecaa4ed49b23a2520aa4dc14900fd526641984c8a92f05949e554958aa6049aa49c0ff01ee0c92a48c18d03c94d2e261934aa91f4d0c41453b18d1e1a243ab93b0a91b2354264548b887e0b7aa44c84b11b9521e469912324154cfe059933ea90b05d404c54838ba61322440c8811249232697086491191520695e894b106720cc46e547f8f7616ea9ecc03327b151f63c88586a8f7131ca3cc8c311ad51de8e8807ea23b19c488e8080a8eb252ca39d1d1010151c62a188c6a6b702cc9ad546f8066252c9ebd3d711ad45263169148a8db0ab404e946ba246222aa34d1f50561519e8919454a8cb15640cd54638caa1ae2a30c72105f5517e100800500a551762ff87670d19516e3ad929ea6ef12949bb54598be61beaa17c557285d22762df889ca8af227c4a346698cd2231aa2ac039096e0262464c8c31191514e2808468a8a322841ab544f8b4213bc234544d85120272a25c043089e11ec48a5423804e508a89bc4bd226d512632e85db2879511e1449127108a230c9705445804e5082a21c5f908dd510627e862108dd50fe890810ca87b16342c4871b0eae1beaa03c0b3280d50ee3b083f70f8d50e689187a902e6482aa1bc0a3286b09ec048543382fa17249fb5431806611dc9ea8829117e4b82a17c665093d50b64958848a85700b49f75429805a4f54415882910b6448c9f7542782ea482aa12c26d0129508e051942184da024299fc07b089a00e40ba800f267d507e2ed8586a83b08840ff541b8c9219c2a0cc10101f20c92a0bc83723cd5056362868aa4bf153425085db0b12163427584e90f0a4ecc92f54138e32181aa08c54d227d503e25c889aa81b27e431b8a86a81722a436d5409845e0152a03c177280b151c08654038c922542a00c5e70b0d4f660a093d8a7ff227c47684f3126a14fc2b653fd90b206da9fdc54302ea4d04086538f889e4e3a9fcc17301314fde9f581b727eb491c42353f3a2464faa9f8c04706494fae25d93eaa7df05d4241c48301314fb605980c6a7d705f404c53e9845e013a9f3c4f909bd4f9601c84b727c705d409793e18132449403f53df8caa44ca9eec02d00a14f6e3309132a7b301fc41c93d7905a4f560768050a7a70fcc15053cd894a4f329e8c24d002a02529e7c0270142023a9e6c27501294f2e25280a504f6024a9e4c1f50bf94f1e0c0921aa78b470489353c3868a08e29e0c29304994efe25d818101394ef63ad836ca777225c9dcc85301e54ede2f5858ca76b12d430a845aa76719649d8c6570df54e5e2509396a75f04d403f53ad8e420c029d5c26f25714ea6059813512714e9e0fa860aa74b05cc3d453a38d8a1e4434553a188be0a0430886b6a73f15d4346539da56a1bec32c849ea73730849ccc635184d4e5e344868d0f221b3a9cac55d06d6049a9c9c26f0d114e4629281eca6f712ec9bd538f8caa4bb28dac45f236a449a9c6c5510aa64a7a9c5c2812713196c137824ca70f03fc0f6538584b202029c1c55b0df54ac63cb8785256a4ac437d534d896a18549a65381826a4c729bfd2b300fd4df641b92bea6f7060404c5379894a009c050937784ea02429bac34d0471233e3a58653919e194a9b9d14d0109) (q (ReplayFast.packedGroup 6 0x392c6b382e11b32361c5f98cf90e5a0ccc6a482a7041644aa719c25502e614ec9a2922d050238d47198e429cdf12c404e4e39893a38e272ec49d010e0bfc71cc25107a64d1202fc49901ba03841918317256a07d4012849d0d7e017c043844b049a1a9c9e4405f893203740708323062e4ad40fa80250d861afc24a80e31c4a154c0b9853b093a02ac02e805f08964f248ba824d04aa392c2258e391cba3dc490d900c9cbb39747ac82291cdb180c67a4e5d8102486c41b900511aa252a725ce3908e6390e7b4921b200938e6803921b1ed52dde27580490aa2154c2a6849d086e10aca769539033a0c5c19192b503ea2ddc1284e37816209fa5bbc4950a9a154c215819d06460c5c95a8e25091e072c21f843d086e0bec5bb93cf04fe1afc56b8b53017a2bb271ace3524363e5271acf231e523c9c1148137184938ce7198843106e216c0408f3d01664e0408681371ec538ce01c84b7013d389630c90fe96ef11f429b880916ee388e7008efd1c0f11dc8554e0188e611e477d4049aa86162c27580489bcb42e40c08fc89b9f3f3465fc4b1099532e66e7954684873fcc0598e768163127424786bf0d090126aa181e70aa6154421b94ed087e10ac21e81e5091e012435f94d304ea19a4aa58243050202c2609c8a1129902c62a9855129da100405849e79e723c9c0598f5681631afc334848f29a60954055849d091e1a1424a80b10086182c2f9847b08d502c605582fb093a123c34285530a9a126430586f725a2304c4f380b11e7a48247f940b1815632fc02f8025016232e4157888b23ea448c46d91271f9235e625584ca997339dc7ac4c139826279e7e390af200a279c84b4c1388e6426480390b913ce3f22334c49d092a086e39987310d650126aa181e7086e10fc215843d093a12543348f9b00921fe435e8281053a162c27081e70aa61544a76840103ca153424a821b1bca304c0558e0d04aa32e46bc82af111a222c8fa91cd109e448c46d8e011c46252c71284cb08e211e46f08ed71c0e0c92712c481222d388e84c813701664a32700d3bf0166380480b90989c03449c25884cb013611c423c802b08d63c2a6bcc54d0166380472e8e6d1af2388a700c49d1c3932e62a9854d19721274157888f105a38747008e331d6e08c423c8e0f805a014a706c49d091e0254702c01504a1304e17d854d093a123c9e78e051826383412a825103ea4ad412c8e6e9c1b383470793bf1086216c9d44e0fa10e3eea706d0872125304e7c78f3318263d9a702c54d0a7612747078e05256a07d413f82509c0b3834157888d111620dc89180811c0a4efc70d4e1f82760212706ce6d1c464f1c7064e0f893a095412881f5256a099472e82611c1d37962a9849d091e379470ed2b508964f22703c04508d5379671a8e391c96379412f93cf055e381c8d3888c9bcb379470f8e451b0b11e401694d48437079c2a9855129da07942a6849d09320bb437b8d8504a209fc96380870c0e08e4900802b0436390c70e8de308f2535210dc21b08e202cc71294d5213235e47594e259c4238941148603026e308210dccf70c06086c66881811c51334675984791bf9086e64f863b19a101260f386691f36550c2a98551086e53b4215843d03ca127424a880f0d6e1cc4140829d1c6e086c02482509fc33f848065087a54a020265cc0b3197139de09a8e769eaf3d7c6bc8f5699733fec84990711af23eea024c80f0e62079c2a98551086e53b421f843d03ca153424a827f05f64b1c043804921fe119c237920308e200ac37b8d850c1a32e484c95511c8536166c28e489973535465c8e248093127402492b5089617f2024c499062e01249005017826e4a327f0d09f219235e47e74e77a0f2553c7d94e379f36203c39885530aa210dca76843f0a9e153424e84991c6e55042824e37893a125435b829d1f36203c39885530aa210dca76854d0a02480c37b86051fc238dc73b8e489fc3361473b8e709f37127424a87f510121aca334d5430b16079c2a98551086e53b4399954b2a92142c39981e7080210dc21e843f0aa61544a769543093a10acaa5821b04a2095433492b505d21a9c7cd8e371c92181465c4f9b8a9a1ccc95a8d851ce2181439992b51cef0ba465c4e318166553a6c2c2e91c6239dc75d8c13830204dc60946698e66552caa486a70502162c2a9854d0be6186429082fb0cd2361465f8f9b109247d4157908708e642327cdd53b08e6449c7f04d859ff63e6c66990169827304c603837d181135e609b954e99a70abca35912693cf06044f34cbf9af231a40838cc68cd3154c65f86691f923f1c7df813708e631a265fcfff1973180c6e88d8506fa35ba334d5510cd1279e6698cb906fa32fa334c0790a9a14ec84c84b1213a4efc0c0884319a6333c4f38668aaa304dc6498c4906fa315aaa7d3bf2a9b447c49c554ba45a49b417692b4aa931ac4353880eaa87079c2a98551086e53b421f81e5093a12543c885750f1a20043f788050d66550c299421b8932007c00d801501ce086a6e7d5491a1e18e46e755498c7618d4683554799f2368c31b8daeaa8b004c00880e6aa871ccc2a7854d093a12642319541862e039406f92b503ea0944012953f810e09faa9ec4b31fd154ee8729017277e3f62231c50508c614e2a9cc7350aa61534071819d268a0c4c1fc926d2569) (ReplayFast.packedGroup 6 0x18dc56e4e25a4e6049a70ec0a30da1381e16384469bf30dcc5a54de1896e117262fcbb91882030462f4dcf816649f2693c4b1099134960c0920a9a430534689c263010933463cb878d21a130b63ce879b0c0930ae381873c968315ec38d879e95fb16b41fe87ca93cf180c7e74577894605a404a437f87160e441bf8d5081ff03fc1bd8c2906e230b21bdc0ff06ea0dec68a4575805a523c02941d1816638cc08840ff9856344c1c38d2481ab059c1e74049809234ac69083711a4d01260248d2506fa3452024c3770712344a014c0290f2a1e342ba80d50af21e4402485510aa6153424e827f01fe07447258323063a06740f480fd015515d62a9849d092a0a5c3618e250877443435c41d1a02e093207fc78d0f2a15442a9849d100a53b43348e4b04a1035696380290f1a1e542ba8afd03a2153c2a885530a9a127424a80d5253e443418d831d053e1af495a86190a0a11f429740d580521e3457e81d10092389414e80d50e661ac43538fbb102d035602480290f1a38942bc8e0d0502074499a879104aa4b1c2ba8afd093a387407484950e6a14bc238847d08de00ac06a822f00aa20c48fa82ad1cc903566f094d51bf100a657e81d1009215442a9848f092a3d5c7f0857701fe143401492c71b0e03547c78e0d04ea10ec0ed808f00220054916829d2a9208dc23789e701ee148c90186e90c1a33445a08e071bf1279e2758fe0887707447f085770052154c2a880ff1b0e03547c791fb09d6389206ac437211900a67f08afd03a2127401484371032204c35f87310d4613ac70e402981fe3f840e88afd009215442a98f8f08761afc6e786690e3e552c72589e71c6e00a406a4fbb81ee480a21dc1d10aa615447c78f57248a552414e80491f7612547f0850d15fa03f407b85230876480c23386e922ba49147118cd081ff03fc024508d84e20f4a7f0c58b02ca3f8206cd10d0d79035624c80d901aa009280bc297053e09fc94f82509fc3374c0e880490aa2154c2c58f571f1e074c7ddc81923f61afc9224afd8dca1bdc3058afc9e6709c484c4afd8dca0bac7128297062a012457e80fd08753806258809a9bbf2dbc7414d49896200b48ed809a95fb012407e8e8316de2bf2668ccf70d4e32e25b7c4791bdd2d062388cb91c021a9c2354afd8a9a154c02481d105da127417582510dca389414b8dcf062e0c4c0ce828109322bf40159201167e09fca9f816503d22d042c588051e662e6a5a0c5750a46552467b4b3f8dca0c2417581671a912bf617586e51c4a0a0457e8e82961f53546ef4afda9aa38a20e8c72f0e7e01241a78553093a125407b852d0a32149466892b51ba60bec71b926d221a1ae43fe804901fa374c2a9855124da4a7c18c849d092a443435c86c30876123c0cf87cf0b1607440df81d3297218642f98b0f1c462bf458b8b63169a2dbc198820b054e0b8439680d322552c3e59f8b0f0c722d0271bc29d053e0c926e9c1670f2a162a668c2e905d633440b384370f2a0f32668c73f0dee1cbc725849d05d6094402480fd0a5a1494305854d01ee154c1898e25033a0a5c1408e370b161e443fe87e91e66368c6e98dc1199e16646684fb18452341a799c6031cb938de2bc81651c6d373e3c880b093cf0a7414f80f48487373c25684ca8093279c79982430aa61544024816702ca15e42bb82a30e7e3e3c92291fb087a112c17c87249f37234c26649e784861cfc4f34f299f9e43248068f23a242448c25d91069d67217c46c4b57906e235426549e793ce3ccc12185530aa201240b381650af215dc3928f571f1e49148fd843d05f1279e79982430aa61544024816702ca15e4095854d0e263d5c7c792450502279c5ab90991f6e422c7fa908d04d23aca5abc54d0aa61544024816702ca15e412187131eae3ccc7c792450502279c8fd81d50e4217fc2bb812b0a762d5c3558f2896af01fc41b88d5106a448441e85bf1e463ec47c98fb91f7609a40599381022212b433b837d099a16645ab4f2389623c8c2654f8fa21a53b44094f57887e1b0c40c4f33848601242bc85770d7e02c4390871310320754794cb5315ae03045c14f2388e214e2785c6bf29a5390e67d94ed03d5090e24e80490aee390c71282971cee392c12882550485217643e885c84870594095828104863cac2a98f3d0a9a38c47b74eb780ce08ea121c2811d6e154c2a682429d6f021441e91f51d6d3b5e17b8229040d3ade140822905593ace9b593be9cef1cd439785329cbb3f84059900c81bf037c0124e4b85da07d495a4e259c4a552a721c49d0aa61544024816702ca15e4175910d253e53b440a831d053e1afc36192b503ea45ea71cc61908dd38d63a183249c67217c41d80849c4b127424a8d998e661cc435e4d878e460bfa6b3d2b50f1a13ac2c54d49886e1e5417f83cc812f00b404b40e187f20fd491640cd924e256a02fc4eb256901262a685530092127424c805f0b161e443ca878d268a54e4066819d062e0c8c07080dd256a552c0fa8297004a094429988012a7e07b25f9c59512692dde8e18906819b0c741fc954a80bf01242a9854d09d6017c0ce831d07f20fd4aa5405f809213ac5bb81ed0aea15342a98499092a1f3c06683170646038c07080dd256a07d4712802500be206429091d91cba05cc29d819f00520bfc053805d1c72095471983cd048a)))) (q (q (ReplayFast.packedGroup 6 0x2e467b890491717505c46a469b909224ac34d4b81803618242354b67808611aa5a7c5f30c3d0a3e14790ba968f24144258098851f0a3c82482cf058a0ae41688b471e063f3c5a78f7116ce430c5c08473216203f4a2585e903da04ac0ad807f1e5220d25c0c4b10996235441b807f010204ac131909f026a40341b1855316eb092c00f812696d745dc35e4b679f9e2d3c7b884b116ce530c2654b67968e3c0c7e78b4f1ee212c423990b1289643249b99498969f0a3c82482d1058a2d1c7818fcf096208d41678027258e0234a9d90c30256055c84f82f9201a03f45b38b4f08e211cc036804321612d9e168828f20920b145a38f03004e4b1c861808d02ae403407e80911d3a3a647e784b10b8654fc2e8937321624344864803925a52d3e2a184c711aa23c442d856f25ea1d9c1a9838100912d1e7e78221168711e456c4b3585ee2d5256cc4b1005a2b62147c22121760a3c7818fcf096211e4265802d11ae20b492b4ad9899620cc0294ad588ea2524419913088b3122c048428f846a42ec16782c505a2088414790711f9e1164569c5cd0c87512c8644459899a235441b885b23ce3dc4013808d0122128c8618413213e11645948b31081e43444018b3b071254c222cc413213e0be417b8b4b169e103c1c690d110062d52087c54302ea043a209c15d201a05d40599250851f112c85d82cf058a0ae416882a31d363a5c858847309562cd434886c321a2175c26788db11a6208489188bf051e184422f80391f9d0a3e1478b7516562dcc0fe8629169a24c45bc428f844201a456986430c8a185c14789310a4e2d3c0fe8b30851f2e545a38b6b15b2143c1ec8413034e2e2c068845901320a3a569c73b15aa18a45c78b6515a61f7c3ec81a7173a2e7c8888b0295ab116c22f8b4316ce2b540688039007a0f641474b35a17642c423990cf0d8e090430a8b4316ce2dd459a83d900d22b540d983331722149c40187f70a362e845d18ba517020e346d0534d806611dc9a653738b8a42ea9a3c28926e548662199218a5a7150c98a817325a6447c9a3553f8b8a54f648690c8aa77058c13b808caa73128c0af92c4831302d40c48122aa632c94586952b867e0be2a6bc2712973058c04654ab829649e2a53c17302ea05f480690c90ab248ee261923aa287450c0425499aa124afaa46c5c528fb12b426640838996020c267544f886e10cc36753f1895e12b486553a1891e52aa9cdc7770c9247f29acc3bd0f494d560be8574a68b12bc2664e2586c6093a1b3c55d06ce389222ec4b708b94bb64ae87b2a54b00e489188bf2742026a946c26d094a196c048801524fb0934128829526b149ce252827d0125496620582b0a4a3150c099810ca3b7052c2e4853d256d474e48e8670a37314f447d91230b924fac0be802b289d117645f91230072117404c84ef2a6119e6250849d0cf2163a8d3c03308bd45ee24082670ce145d62b7935511f144ae8dc807ea20f1e4c34350ffaa560212854c4a128f9429e06989348f5f1d243d75093865e1cf2834c01f016a405e070819aa00701149f84fc382be529a668c063069622ac18f823e9157018c1a5810290e73c8c41a41bb90e606ec668871d0f2e1c6c3c6879b0ece41ec84f840d115609740a68085107a22c492c48ab8ece400c7b884a3213e41ec12b82f7073e22ac7e180890b1215342a98f28a007427c09b90029f873f0c614487399a21e5c3cd901720d242ec84f90931ee202942bf90491f9e03b42eb840f005a06f443993d4a127427c0a6807f106e423646a84cb20e312c47e75069a1763c0c05180a71f9e12c47b8857f2092523403f505b80fe2d5e2558b56a07b00b42588051105a535a80bc1bb19a21e5c38d879b0e2211c429c80e9202e40ce78184792175405e84f80a3014e3dc485d857f2092103c2eb81bd2306479a801cf710afe40342a994f29fc30bdc12b8c289f8746f468a4fbb8a9a12fc2db4f8f859a49427b3c13b1e453576a4c805098c352242664c5f929e14ba5efc2bb04992ef61f78197061e11120ddccd10e3a1e5c38d878d0f3616040dd8bbd0bd231825dccc5f177202fc5ef4c61a13e41242bf840f18be111c70380a31ee20bdc1318c28977b06ec66887970e321e343cd87110bd22ef262ed1d300fd2f7e05e8d5c97732f7c5dc4bc3889e4bb25dec5810afe412462e8bc3213e2ef42078bb9088e0b3431b8bb098bb03b47814bf180261ea25efcbdf01862fc22bfd09f028641220ddc57f0b02334438e87970e321e343cd87110ece07740dd8c61213e3c0c207852921763d9c0a18c5c9ecf111c1668cb985a632e262ec47918b93d5e097807e9ea3050c0de4e1d896e54f2630c1dd2091311641688d7099d06ee0ee806300ca06ec81e905b18c2235441b88ad188a38740a68f509c3b387465c4c45a07a01fc6228f51081a028c8194c618b86133425685db20d106ee032806303ba03a42e181bb1eae318484c4f57828642620ddc05b01d2170c7ab814302823d9c051809520e23f0c12a84150962133446d88dd23ea21dc15781bb051205cc0ba817d2152400c85393db00421ea27abc06500c6077407485c318c23d5c0db8fc302fa176c8534f57a48e23647e184b10999318620781bd10e222b4622cc4527363072622cf57188a318470381f7185d3d5e0fc81fb073d392e5778e3395d6) (q (ReplayFast.packedGroup 6 0x23540f8c837270904768618051023a07c4368442b881a1dcc3f341f1a01a07c4824948f1e06028420990bb00a241ec74c8e9d173e235446d885b23ea17b407e842b03d605cca8a442b8142009c200843d08560ac41109318823b430c0f89049291e3c0c050805102ae047499c86d0823b523c78192d303e241247e78157279e123c24680a1004e023485d8173031a4324a4688d32246027404c82810056091c012811d245907c685d841325a6014483d93250ba6235446988dd106e216c89188770c8640342a08f7103e252ac84f8fcf013a0a04330953e8a83052404241f1828a4b4c85d85d3264a2354478885b0c864034a478f031f9e05f486488d3224607c42b98541121b512c8584541a24e529c14090d10cc224320f8d2d3082642ec2e9932511aa23c442d88dd10ee190c806948f1e063f3c0be90c902f6234c8918b7900f2236c8fa805120f63a6c74b84e3289642c422691270072529c140828321a2105415881bd044a02ec72e84e5113e206c2a081f10db539762b7889b0c8e24363b995408c8754540ba8fce88273f3c12a92d32176523c781805120f612c420982810cc2093c1268353002a096412b8f71213e15dca5c8e252186412480693250266235442d810e882742ec25892d3291e3c0c028890d1ee2104c44591f52246236c893809d216205cc32186d121864b1c45e904902fa4322209c90d08263dc25cfc643173e132a486c05104b241ea209c2552176523c78180270826412405094b9012202340ab8e5d297a24348584413a91e3c0c01390bb09620954aaf857721864c9446a88d3297a216c89190b10826027404a817d2a79557e028907b2ab2427aa5cc027014252e2a5ed4bd12950cc61568331055d557684f825d1ee1190ea478f03291a190aaadc2710aed556612b929aaaaf057c04a555584ba054c04255538aa650daaa8c46f0a1211aaaa5c79b0df548562a981612429552688685baaa8f1744a4c55438a0218741925541a13e54fe1388e24aa63095c92c5329a62e0a249944d2589763492a47cfcf00a241ec85d9445844e2d0a92dc44f24b550e61388094a6e7014436853258ba6133298dc49b0d794b7623a93d4a253051489452d786820be2969c0510d954a262568b958b9a0a3e5c584cc80a3014485d828f1729423625f93248d371a6c04d4bf189fa3eea5cac4791e050a3e85d8fcf09622fc484688d5106e0144238828f24522e52846c05108e242ec14784cd211a4124914c0a72635423685d85cd2192512c4a590b097e3014423890bb051e028c013806f00862e7e23990b096e30da4125408380724b82028d0bb20e2132c5cf80511e06235c416904917423f3a028c0511ee2028c04190c30946511204bc0b3109e216c45680c50216069c1cb408380a23dc45cf9049012e427c0418b71217647942e988d311ba22fc43b8fcf096248a4867908d2a4a2fc2914c02701460a3c361933121a2006c207806b01d206f2846c61517e311ec8584b9f812e427c04180511ee242ec14780a5173e055c0b2900d21862fc417b8f03211a009c059884f10b6031497a80e906a601ac136944500363686248825097e342ec1178ad91f9d2e8e944856e973f01447b880a501060a3c56e844b15d607e4567c26d15bd025e04180511ee22dc485d828f04ee025c052816315be2b740fc844b15d5025e13b9049012e05a486191e511aa216c2098fce812f41245f88013004e3c0c076809701262b3c25190c30a52174c57440979f9e12c4016942917464f548069483105250e4861408380a23dc45b890bb051e04ac5cf81731b4209dc5f880271e06020c8248fcf096200b4905884127a9020e095827717e2009c7818173014a10cca6782d501060a044699123012e3f3a6d0d09f0afe054405292d721852fc60468095014a020c5d19048973f04ac5cf909f0afe054409b90c3201a2fc49144b9f825609dc6d0904908662e7a6d0c12b025a051480690c30f52128c0098094973f02940f1852903d1014685d8fcf0962132c46a88d311ae20dc891882d23ce41246d08f0300fe00b4095809900a205cc074814d213e10cc0f392bf173d36868f39049217612c41478e991d3a029c95f808100fe430c12a812b026a0534806909f0aa610cc16a8281013a05cc0f181e9024a17ac1f986c7053203d25c8c49b00492dc685d8da120922dc45c88fcf0962132c5d1cfcf11ae20b45d14b919b4242ec7e784b11722132a5cad04923ce3dc25bcc03502f202625b8cda120922e5485d828f16e2174c2eb90c321a21b0c86784af16f23dc45c584ca96f32c5c251951d0896427c1178b7305ee3c0c31b8b4d00e62de438b82fca4af523c0284da19b423dc414780a5162e4c6c1178f029b432e5485d828f1b423f3c25884cb11aa234c46b8837224620b492b931b1e05495e258802d00fe0264028812b25b9368685d82d3014e3f3c78184b1174b00b426588d511a6235c41b9123105a01fc04c8051025605cc07481e69747028c5d08f02973f17a48614b95a1762e8c7b885c3099e235441b8b9f1e062e940538b94974b0a3c58b8b9f1e0601cc2958b790c6e112c5b94ba38b8642ec26788d3117e2e7c781828f004e028c0378073162e00ac0218fcf216212c422f86310a562de25d0c02d27a92e7e7e7802d2176170c26788d7105a45025cad1e72091) (ReplayFast.packedGroup 6 0x12849ce560b89421a1424e8586abaf122caeb5609895a581e2a3889aac0b150c29e901aac070bbc1758126a1f717342eb90faa70715749c1534f84a24d3c126547d8b9a51f2b00c8372bed56f632d95bcabff007c09055fd891e57ee24e868cabf311c448a55f791aa5232afac5cd095a5422af9c8d52be320dc69055efaa1201faaf6c48b092e1a32af5c6df0dde182aaf4c4e90b1d579e39a80e3064957963c994d085b30b6416d83450479578e32d93a704a15786250879d02ce475a971c4b925c5577e38c860aabbb1eb45d555dbab06234aadcd49b23a24c92ab5c4812b7122ee3ea88baa73709a49cd533f896e4cfa9f7c12d27dd4fee09993faa27b127489e52f780f64bda849c705212553ee8ca956aa2e7069c8b9535589764d52834d06903290dfe25194fa86f70dfc1bd53c78a8e4f1a0e8c13503a1537637f94dca96f11e4a5b54e588f6539288ec2672239510625f9440924701dc491410f8266043a209c5e50825387e1348e1e805317ac014559f84e6567aacec4a52b39557e1ee955eaa770294a9d5525896e54929bfc3e326fd38e62608e389ba717ac6e9551d89465472a77c3e329dd4f9e2aa93e6a5ff063497f55d982724bd29e4c6632791361e1a08d869b4b1c746d255d7892e1a2aaead11f02253a6e2508e9aaba7029c21982deaba311c4a6055cf8aa62f0aae6c4bf089e5042ae5c55302b61632ae4c18b2429571e1f682a0ab8b1e74ad255c389421e74ae0c65b0d1556fe29e85a0ab7b0d8ca7f8120ab7723ec2d155b98a7a1714349948d2366168a40fc81f108956de3908604ab6b0a5c16d4915889e2452ad9c2971c4903ee17382e301f546768ce86b2ab63174426655af8ece19daacbc8372b2d56b632184caab5703b406255a985ca0b840ff541da83a01c28d3c4ab08ea469aad3c54d283d56962a981610b1d0d7e0ac835eab430634ad055a384d60d7414a824aab4315640ac8122ab3f196c1ae824eab3b09f4048559b8502027aa23c039288d4c2e308930b0b7156661308541a64a47442a0559791aa32faacac2812979564eac08eb3280d5646059958f8512553aac6c4bf093d562e013826d01460232a5dc4ad2975562601693eaa4bb114492e5407825a501a9f6c12d27d92b561138ad4ab0f23c48e6856d090e19c2ac2d291256647e2ac1c44d0a7a12cc44d48c988ee23224a4c82d11ae2522ac0c5cd099d55fe23c84c8aafb196c126557b897646e25a1c22f1685521e258948729053f0e2518fc2aaf30954126421982fa12ec2e4853d043155de27e8530aaeb12c4a41557389760262ab8c15f23d61ea2a07c53d281d55be23992e0a7ef11dc970530582fa4fda849c0d12126238c27b46bb87c61d441ab93050f611ad635d84970d6955b627f85b8aad71f2c8bb83f1079d22ee3a488bb29c53fb63a6877c9e6f3cdc7f655698b2e429a17ec72305f9559e336877aaacb0cec615419d81c606728b9c0cf066645cca5148bb91761dea17dc71d05f5558e3829092aac30fec3e5555f8faa55063a487b2a6e3063c0c89370aa6b12c4a9a807eaa7f1cf43be8927127d1a6e25e869aaa7b52249df5505a2320812a6dc6ff29b5529e2ef81e6a91f1e542c6537f8ea21eca029c02d26fe014aa24c33f22dd4dce6bc91d1010941c6838810ca67300d401b8898a5a70fbc22252a586861c5c17d5281896e4a928e7d11903fd41c623f80989e531b143c9868a9d371e743454b47930a00923dfc3490fea473a2eec2b1229602122bfc21f0541104e3df81910b79090e389874484332d1c2d041bb9096241208ec219047102e61dd844680a3177482490bb20e2047402885df0a9a4b4c2618fcf291e3c0ca25857f2161014605c8f710826014441a808080a343242ee9049217602e47b89071023a4b4ca478f0300a241ec74c8e9d270a20dc46a84cd0486170c2e5847121a203f44a590b10086130423584690d4e1a8c30c861d0a0213ec90180291d36079ca8281ed248a0fd40ce832506d61d0c37d81bb10253a6e095815b1e512b4e0ad900c8bbb42ec05c8f71082641c42ee90c90b9a3a5a2eed2d326e642ec05c8f711f9e41c408e8413291e3c0c261854d0bba15fc8588ad31d2f51cc266457f88e6252c22e88d281733f3c85d9071023a4b4ca478f031d323a7496384a3209202e42a9815f0afe05cc0be87a92192008405b9449226515fe85d9071023a128ca478f03004e02e40af8095011e154c96390491f9e104c969805120f63a6474e8e97213e102c72e82810cc2091c129836b26723a6c26194cb2502114437d81bb0b1a170c2bf4e9ba09243242e68e9aa673104c028907b10ea47d411492589d3741242bfc57f03713a5e85d9071023a128ca478f03004e02e40af94388173523c78190bb20e2047401380b9173f556c84f40b98172523c78190bb20e2047496390491f9e40340ba84a308264b4c028907b026219845cf94cb21923ca42e6886f24f12e7e4d889710112274a05cd48f1e0642ec838811d258e41247e7900d02ea128c20992d300a241ec0ca84c30a9a2e7c72e82810cc248f4920844f00460d4c1fa90b1049a064c01c8271061e035c04c909f0882267c2bf884310b622b41cb80b90215397604e946b055d2e7e2a684a3082a102c868909f0f2a17740b4858c823b42ec861805120f604747b88b9f0c87))) (q (ReplayFast.packedGroup 6 0x5d5e3629756ac17179c3c884a12c16527c342554b8942552ababc7910d0d4fde01993f691fb05dca03854711f922ce0a182f704ca1dc4459575585ee310aa1ac4a528695d4e2a181332541232601984b511914d36117934cadef1dbcb6d48b3adee22cc33b45738eee15ca5bac55302c22dd297cc71d0601102620492f8920b2414a0357518c062e6ab17d6b528f92416b17886312095d3e2eb84cc97172e2c4a553a3892e122c9d14d799af251e4970568388e65a0aba6ca1103f62862a01c60328055d2e04091d126895d2617b8204aa0b053417b950501095d1e48e941aae8b1904ba1c91311ad5d06374860aae7f114c246849b0d16577c34448fd90b623f42d1573d890e168ab9dd2d700e55ce634586870cae182a800c13520014c5607e85ed26295cde2f48dc8ae6b10fc2f581ecab4b1e7425095a50a36552a21ac27908695cce2f3879110295cc649586968ddb1ccc37644358d8a10d2b5bc0152711552e3ce96b6a807099ca0146ed8dda50623c4c7892a9543ee2e990faae5f17548744daf84d609326d4cdaf1b5218c467c572da8ca049ab95c611228d5ca627484deae2b12f492b4b71852a2dc287ec17521fa4942a99d5332e2a1a22b93c1ef103501360ff8003009a03125bac36316e95c961b18128ae2b196cb8a5723827a3c8a96fd2df269d5856b0a8f170b963c62b90c26f0d1555de2f19576ae3f05dc7cc510784f2441ab8ec49d0b1d5c6e16282b904995c660f98252ae2f12ec92b571586c61a2c3cc95e2ae2705d49285711852a567ab84d1232e115c3e3ce84a10d195c3632d960caa3f12f42a381812a3d19e63ce8678ae0f05f4a2a429985325c1a21ac43505bd5c2e0b99454a28f19848a3570985020272b83c29b0649554e0b09552ae0b1d9c1cf569f85d25a7ab81c29724595c062f0934aadff1eec92156cb810220dc46a8835224612c4b65920b0352349a921c29724855bf68e187b2adf710d416b56f98962235446988d7106e448c416807f241606849ee56f78ee2103c1cf56f58ab2178497256f381ae040ab78c5e909d95bbe17582ed04a55bb60a9813b20315bae2e584c6add306349725199879e46641e456e78976226ab72c26b25715b8e1628b9aadc3006c00a806cadbf010c23656ddacaa246a90cc5e901fa029c90c4503a006140c23756db8c9219bab6cc14d2131495e0169256adaf09ac69b56d58a7a15aab69c5e92d415b462588cbf29120272b67c771175147f632491fc89ff13fc0c785baa3fb1dc40a691fcad9b053404256cb81024acc9ee56c98e5e1cc440b56c7896251cab62c18d02b20d8c93755438982206440a87430f7a400c234954308d55b0e8018914ad834e0c09456bf82e607a29cdc15327355af6a5a81e6ad7707bc1295285889e2f0c35c94cb0aa24a128d1c4eb234558de09781772c6d4a863b792a0ad731ca43958696ad6f154c0b0858ca533094c9369298ad6b04bca3b56b3895e51ca988c1352c0e4c422a5c54b2639477610a91dcad6317b440a56af82b658a2b56c43702b2079ab55c3bd03cd20fea0d8925107e47e2a3fc4150379486e2f0947e8ca3486c80945458ca2151444d56a98c6e321ab53c21f0c495a962a98128aa8b13fcaa24b778f662ddc2ec514da29a47e2b49c4af2d255a8e3088698ad43059c2c5569f867a0c92b4ecb8b29815a6e2eb84cead330bac176922c96af2d5c040569782b6079ab03c4b92c0d5a562ef854d12755a4e3248698ad23481433b568f91ea2364a5d568d8dbe4d3a927c5ed249d5a2e48e84c6a95f097c03d8543295d5a2639a87310b755a1e12f9674ad0b185455d56838c2a1902b40c5d1099d59fe129824d04fe0e8c1d781ecacfb0f4c12283ccacf7247433b567987da110ab3bc72f0a6d59d63bb86769b9f04c40768dceace7103482f567190b25912b37c649096a231aa57c777295d59b69238890acd70fc43e55669a49a3ff2b33c61d08dd599617b81feacc7097c92c44f989f24d2ab30c78d0b0d595603d9654acbf097cb2ec7772cb71924339541f8a9a1d9ca0f565984be1ddc981c14b2605582603d9608acaf209c49e56558a8654da9adc07b26b5594e1f783bb0881594605a8024a123174c848564f867e0f0417c564d8996592e91182acac9348041148972873310343b88398ac8f035c192529b84be4a6ab22c17724f1590e2d98812a4f304c493c564191a651f2b1fc2f7072d58f618f8238a63b04b498e56398a8658e2a81c4152a064cdab1dc5c10a2616f2a57c649295d22ce4598924a7a3128c0b4827127a158e6099856cac4f589c2f387810f1a468c7e155578946555ab1bc4150b9e06e2b1ad58311de476ab19c5db094615340b48588ac63057c2a9858eac5f05dc2a385a0aa0758b4158524d84e20d8c0ae95031c1a493404a562da39a2232b15c15f2c53154c09256278946057cb12c5e700bd581e03d9606ac470fbc22051d3a3a651f2ae7c4a32b9d4ad602f85890f364ad202fc58d00be162ab10c1470371587e2ea961d881e06e27f8c1350282053c7f8561b8a8604f42b75619889e11f44bf5617891e1274345467989421a1c33c868ca077053c0a6903aac2b17142e88f1cac2709e43ce8686a8e751cc2654eef9dde174477653938cb64e4ab08c4af09564152835c5c50ba241aab07c73308dd583613c8e9aa73b) (q (ReplayFast.packedGroup 6 0x11c3105417a82e210a357c6af043e18829dbc791276d5186a308684aedf171429e856d11ea2364a46570982ae4f3ab7fc40f03795bbe13a94d292a309a40a68950ad97585c2c656a5808617cc23556a189861af435b87bb0da156362ac844f2b195a6613e8576acb357ac342557390b6448c87e5527831a4b0aa8ec4c32dfd544e1a995d8a8ff024400a934ea5fb179497e54598aaa155c24e84c30f761afc78586890d661e2ca2c546b8ba64c9446a88f1239a5962a32c27d0f263c2a2fdc21d0bf6188a980c17528a919d69808674a7ab20248d54c4d834e528a1bdc25904c641ba07fc0ff06f6313461f8373188131361c2837918993cee7b281391e7517f632b85fc8ea31484a9345ab8ea20d5a2d3c5ab0b4e127a9ddc4a10f223c2a9c0c13b04ba0212993c5d528fd492e052951ca377057c96a514184da533a895c5e7291d3aee01695729d4b01747414e4996ca380e133911d090251ca5b2ce99046f5e1c5688b65046e384a60dc15727950bbe2ac82eb05de306a6ffc4c324c937f63ce96a09bf7058c9394df582b65dba6f5c6550942532a6f3c22919e9378e19693ba87930bac174827707912d2e12a8b4a99b321144168bd2879310cc1e44cd7a24620a45b64c1b831a04a2026c00500992f4e0168b6d88f245025b2c65b2ddd2c561409698962718e4b634b1185ee335a4e9c13522564e02189c649223908de140920880bb38a411b828100ba0bb41758312846f017490482371c25259613982ed05d6544211bcad1046e5e3c02e82a31c9e3a6473d84ab1c522d2cbc2803904e20264738884923ea4a6c17682eb05020c4e144922d1d3d08de11b8271062508de11b831380ba0a8c5a5423780ba2db44b282a306260c242208315046e0954738823105d60ba45888b1306e2274a4b2c2a306260c242208315046e1bdc37282e91bce37ac12b840b1652259458a8b650d0618325b6c05d054602ba5a5c31506260bb4175824b04a219841504b1585d60ba45a58b5906fa2db257cd46b25352b4617682eb2a25274e17582e919b2306c0448b1492cb2c540fd8b4a8ae7448c469894a80bb3984727978700ba38a208bc5d3268901762588573022e05d4097805d04aa0bb4175807f106a5c24125405d8ae6045c097808512ca12c40ba883522460264015883711aa0c4c18b81050326274c568805d15ee0b145824ad18dee1b9430682e915a22be458181fb15e92b4637b86e50c1a0ba45688ca5194207ec64e4ad193a6016c16582c717a613340d98cc493a70bb417789d315a20b2c4f4802495a325c490049d393a648024b2c11702ea15cc0978835224212c489180990006043429d802b28aa20dc46a8f232a6a37d46fe95f909623a94264411792ca045c01c857309622b4441a91232f0a0262568d1bb010a04aca324965822e00e42b984b105da0bac12a82671c925194095824b0502259403f41178ae62b4408b8e491bc6099c75d411795a215cc25886f7062a0c4c18b94650256479c41a8837224623546ff93271d7637d49ea802b2496066c08b978d1bf613f448a94410bb64d2c238969b1c05492e92593251bf54f5617582ef2ef13aee23c96ca9bff37fc016953527d605cc75d532784aa12c413493d502c24c9cadc8dfaa64f12c417682eb264d4f5617682eb1bd64c9e8f18281049546ee96d8e4895a32b4473d91bb1c7a492e17582ef2d4946ee18983172896066a75dc2eb05de39248dd8eba95a315cc25895b91d1515ce5688e130ae6492c013932727aa00e473d53d58962448c04c81731c7a0bac1778129091e508a925c57309624f54925802d1bdd492e89182ed05d60bbc04c809b02e60a049258128a7ab2b44709979127aa15cc89184b105da0bac6f1802d01360a040b6827704954f56a328e3c8ae75e4441488d30ae64f52bc9c4792ae94f56bc68dfb16ab00b423c93d48ae75e447098ad10de61b940518e3d28ca04ac0ae87a71d163a642e988ef10de0ba4bc28e71036e1ddc2b980c116a95e467098ad12ef638f2a37c47528dd4946251942295a32b440ba84b101663a2c928885f11b24c92bc7c027264d5e362589324af17234c9924ad186260c5c08281931c263a64251978b02ea5e34a118309062e0ba40818ad101da37ac136978eaf1b04b40ba8309062e028c08180a305d25e34044978f01460bb41758deb049603b415f8bd2af1f0bdc1328ca0af1b0ba46038baf01da0bdc6f5578b85da0bac174951d02d209dc1e482bb04955e264699344ae070bb41759702af0f5e0c730546586260c5c17582ef02425194b015467a8ce20d2bc2c2eb05de05cc0ba817d1c7a46ec7485779a7d60264bbc8dfcaf070bb4175826f2a215e06140922caeff37bc23a8e7a9d4b1bdc18a85c30bae3a9427e934b28815df6250938ea64f0bb4177844f264d5dee0af976ea7af12ac23a803327ad5de60b991baaeef103c3b98d62aeeb1c2c7f648b5916a139abb9c27d23d15dc605993faaedf154cb01576d811205c2bb5c4a127621e5c34340018002001ca9b5769825e3ffabb3c86f036d15ce0a585728c4317e431057658e421beabb1c1b72b7e23ec43750f5a1de172487a569d88f25a72bb0c1451ed95d7e1358b74ae5313ecb94575d88524da2badd65511a55cc63b9840f0fcd5ace13396b2918b5cc4462575992322362b94c0b72e51) (ReplayFast.packedGroup 6 0x2d843ee8b5a96032c043ee8b08960f2bbc5af8107160d31de1a092d707720ed434383b704260c6463c981f01fa472433c832105d24b4493995ed0cce0e847c4801300c2320c63b82ff0a5e322c37198171b9a392c5bf8ff130493e2696b83b9076a1a1c1a08319076e084c63c981f01fa472433c832105d24b4493983a100de0bfc23d85170dc2187c7c4801f2a213e266418c7719162bfc6118b7f20c23e240979022b05305147a555fb891a126c3464c8babda2c2cafd85bc84274b5c1da821504260e841254c7983be20342244c6f991631bc2b18c7896ef1d242cc83e916ed0d661f08358b04f16641f49540a5070e0c7f64c89a5061762642c9c70049309e4df80249847308c6138c8898473214610862918453216318863719094c6e249931ab04b5fc47c55823a3864dfa64cc7dd0fa632629ccc63918492e365c698230c724e62c11cc890c763082c10c01f04a5599e5958b390c6a2cca6e1c5c90b8a40b26dec4b128d536de3118c8c98d72ba456d859915e5319e82285cd216d255e4ab937e971b31ac6334b87970e15942b38dbc970f36dc2b48dc2970b2e1c5c29045026240225c3d09b1ffe04cc81b4b85829604fc7f74b7f82562dfc5c24b0b8916123c2de4aff970e2e34585859515fd4006851909d0b9642625c6c5970b322e3264dc1c907de065a641c1c9303932063eb8c9a98ff31fc64087d119052e4614981f31722094a79dc0470982599a67bccf71e76053c8004f3b99ee3ceac0fc80912615c76248971c9733167c8534b8797322e1c2cf8b009b531cbc398880e9a1f343c957909e9a1f1dcc3b890c29a17343c6d4862f0c76342ac0ec3ef1a19606e627862f18a95cb633d8604a32f1cc41f8969e9bab113c3114dcd87da1ccc10f969e9a1f36a46ea86331a1d343663b81929a130d040814d0580ca040a639cc73158533de0a68137232d31ae60e863718d5323667b8c8d0c5618e431a8d0c991b323431786331a113236682863b1b99309e646862d184d31deb96812098e718dc5034c0d8ad2159c5464b7f8ad2159c5bf4b97972e3034639859f190530362cc859718ed2e5e6068c0b0b2a3052573cb8515d2158c5734b8595e22e142b28b96b033053c0a6909aaabb557412f82611ec5605e28b846b0a095e6610a9798b02b11cc4a594791bc14bbe02180fd25dd604e2a389d2b02303f4021847b2a595d9e0ba8f232ecd603e33096a0a6a712c49a957cd896201e4438886f2a52448cbe6556f807255bac06c76f24a5602e46b9809905a2db2c03c07d015960160af93ccae2f05f4b8b57e3807211ccbf1956ea24b44949f55803a3824faac00c01526615ffe0be944caffb45dc35a5727ae4e094abfdc29725295fe63ae87c4afef04ac9e657f5842a0a828abd15705155fce2f587910b1549ae07e9229046a08cc9358191031e579cb3b90d6a4d748a407e80a72d1207ac935842700da551486b57f18cb6093a3b1c763269d1bd637a86ef0abd19d647891cd0ce95fbe3019048afdb06042ba57eb84e20932bf4c4b12ae655d292dc4bf24b55f9e1178052afcb174c918578988962e3a8dcc4bb029246e2a9bd5372f110f8e45083e2afc751e465f57e1ac024afa88fd3a9223e3492befc55925c931760a78c5cadd3178c2ac96e8ae4b05ccb9253f3a7e621e2ba3d74726895f7622e849d25014f6623b93d8afb713acad357d984c6428a26cc2530253007c094404180e601bc020941889af136426b8126afaf16e42dd85572f415e5619f82faa2cb0854bca41cf87de073c0cd441f87c2459220dc41f0606106a6a8c39307023542bcbc36b2531457e1b9838d070a356a6edd79722be376c6ca57d5ab0252249f557c5a7d65224a3e5131844e44c29fec17727f94e1e2f69386af2f1eacbcb53b789424edabbac37d2ee931361998c4caca7070cb2955bd84e656f2835c5d320d50dfe00e837ea1cf12f487353d58bbe5f122d5c34927a90f260b183c887c70f8c2d55465894a5192b94c55b2e51441e3629106ad2b0644b4a55b38cc256ca72bc05d1cad4c8e09c9322a64301ec990530f89864c3a8f6c07b23d9025e0a18096a87b1274a1e57d38eba127a6a6cd4d2ac23722be8c0ed28655f3e05981392a9d460e8c1807ea6a7235499251b9a3724d4abe6d56b01395f2e3da86b2af9334940c0884310b65452be3c5130b815f162a694f2af87055cac551b580721eec26186b90d660a0430891b4af8312ec03c91231136001c9f553fda80e173409680ed27f94e1e21e9386a41f130c90756b1887e5ac2bdfc64312955d0e114894b0c065d0cb41557391aa55cc46957bd804e4f32bddc2750d1935762e980ed1ab95ee623c8e02af6f046c1284d5d895611d46ae489d8c922274a0d57b584b60802bd9c6b3233a4aa2bd8c41521455ebe1449208af5b4f2c0ab928ca89b12f4a2657ab808a02d423480e30f5156ce13595b2a667004c99957a98a7a45160a7914525f55e9e30a8649096a1a62bd2c3bb074a0942bd1cff320f206047d957a18d560fec3e3579f80360054037579d87da0fe40f5579b87e60942bcbd15f1bb65e5abccc3f90541376e3ec8ddaaf2f1f446c94ddb8fbe376abcac3f92bcd59e615a83452cf14666185842307e64662bc8cf6900723caaa7bc2b929ed5e362529708a8670514a1957858302545488f9454aef3))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc459e8e1296b75e046c24b3d962a482259ccb6f1c912cc6b818e60964318bc55a4b079d4a0f247384b018502448c7004aff895a172c26691b30b41247648e84cc95e70f94067889695df17442ea904295d31adc3e34ae7a062370c8174ae39ee2050482448b588a6182a435c451091a163427648698eca4972210d73908950b3e167933b08910ee6b8e8e9a876f0fb415d844886830fc43e4404180820d048b7421396425d847a541df9fe2077c7a1812d1e9d048679e81391ed901066c38040819b034c2cb818510d621a447388a309e61b5c1ac4061828a464a02dc60321850106574805b25ae0ed41db834115de03340818b2f1eda2bbc96b83b7076a0ee45838341019a040c5988aef00c24b5c1db83b902420fbc02082130cda1084579421395de0d04066810325ae0edc1da8b2f15d20ee445a4041a5ae0edc1d083410082004c641412186820334577810325ae0edc1da8b2f16622ba41dc8b0102420a8c10988b5b0522bc2109c66d0ede084c210cc791b7615a46434213884a3d540a28aea82430d0496b806115d22bbc066810304260edc1da8b2f1eb20bfc36e8421076e0ed459783a105d2010486b801302422e340efc1452309033657792d7076e0ee40ef8ae725ae10cc5778ae900b603341da83b7074222d457f8ae31eb922d696b81c915de2ba402d83b5076e0e8445a8f6c96632bbc574805b019a4b5c59881df167122d604680930026123c09388b496730ed41db83a107722ce457fc08d15fe024a59ccae71f152cc65778ae9019a4b5c1da83b70682040c7b88b2f804e0232596c80d0da12bbe1a081db1156018496b83b507420bfc38b8aef1b9a3232577c24b252a18246464ae980c2084c57481db11562bba590c14f02824112577ccb9300d2ba696b83b715d2084c030814f15ca2bac31a8aee960f2cec56f856916590106174842105fe1b7486b804095d32c1c0ef821300c24b5c1da83b72cce2c84575826715d12c8696b83b9076a0184109966700b603345908bad0cda430a590d2d7076a01841098b072cce077c31a92d7076e0ee45bd8ae50cda2ba2583c21300c24b5c1da966725ae0edc1dc8ae700b6033413390c295ff00546d04ae980b603340a09062916b2c9c56f8af7020e4022109c3410e2e0bfa030c52d25ae0edc1dc852915d22b9c96b8213086601841da83b715d2023402d88b508f63db482290b7171642b2574c21300ca22d696b84331a11084e1a082130847076c68242138a2e14a402d92d7076e0ee457388b5232e084c0e484230b762bfc75c969e84274b5c1b783b907420ed42948517076e2b9c45a919704262c1c02d80cd00c202345714213965e2cec5938b3115d2084c59e894d0b2a608a45ad2d707720edc2948ae7160e145c02d80cd076a0e841b7834106322c840308449011a1f3c5718b33165e2cec596821309a21c1c45a895296430d0496b83b7076a016c294851707722b9c18c81c9086e2ce407e83a116b612540928b2096b70d0496b83b7076a016c294851707722b9c18c81c9086e2ce407e83a116b6545c590c23b16412d6e18c8471068203a45ad8aff0f921b7c17f4b5b9e2e43a481e8fe69673024c17f848b091e1b7c2dc87c915fe4302583d2d70772016c06683b7160d01861a0806102052c1e294907b20ee180c5794b01876e0ee45734af3970e31ba574c7dd0fa6350a571c25904b63e2a109cb3b164e2ce437f8fec80b74b5c1da82130a3e0ee41db971d074253fc02d86dd0cf30d0417f405ba5ae0ed410981df0a3e0ee41db971d07420d042f3805b0cf211222c5c0270aed016e96b834104260ee41db851f0b1614a4b8e83b507420ba4210969f25a2435c571805b17212b8ebcf82508cf30fb4127458b8426077c6844213a5ae0edc1dc8d870b15033696b83b5076e0ee4afe80cd0cf2128428f858c819b4b5c1db83b5160e2b6c10980cc95b7009c8f4421386824b5c1dc83a1076e0ed410995fd024a0fbc5bf40cd96c20ba41a092d707720e841db83b50426465c5838b012bfa57b41b78c7716b6386c56d8c6b15e22b8c5758adf15e62ba43a683e10e0e1f4cab380cd0f65386e96b83b9076a084c8cb82e907420edc5838b0119161a1a5adc2e925ae0ee41da8213232e0e841db8b0716021a1c5ad8c8b85a602b25add2d707720ed4109919716c20ba41a095ed2bfa0e841db8b0716022d6c63bc3ef2bce16dc0cb4b5ba5ae0ee41da8213232e2d846458c7716b65a7a63bc73515fe386c75c813d1c8d2d8696b83b9076a1a1c40682e907420edc1099197160e2c04afe95ed16c2084c1a08b7fad3e1b7417f4b01abfa077c0ed81c9084603d421b812519162c02583c213232e4b5c1dc83b52bfa0edc1d08d0903be076c0e48423086e0494645969f16031cbc39a8aff1c8e3af45808b0696c30fbcbe385ee96b70fb4acf4b23857a4e22109d2d707720ed4109868707420af4bf84213a5ae0ed41a0821303b60edc081805b23d202b2109c21325ae0ee41da8687076e0e841a0981f16b6361c5914b5f845e3b02591c67924e61a1c18c8c792bfa040c0e48437024a2c865af8b2115cf2dfc5734b219dce40947fb823116462c843ee8b1a96bf2c1c5808b091c652d6e6c392d707720ed43438341063231dc35f80fd08912c2609c81351f192c065808b09020e2ba43ee8af09613) (ReplayFast.packedGroup 6 0x87494c42098eba1d7c3778727187e316c5db8c5518120b843ee86272ac6082410f8c231279381e3a386a9077a0eec1d1836f05a60fc43fc94b51c0e49bca6fc631183149be8cd92418c622f628cdc0bd1ab6304e3ee85671825381e35483a30c6233aa3dfc0cf1d311aa616983f10ff21efc8de8e07039653fc367875f0d561aa4a8492408c4f1a8ca6f8627089e12fc61ac49f0d021b32611caf318691efe16983f10ff2466c8de8e0703961efca8887c929fe5e843e395090cfe475c937867d0d4609d467b8c22aa230b4c3fc86d0aa13022c3409244a9ff1d848bb910d0f8e48ac2ac802129b31a8434086d0a96b0cf41da8442a9634714b11548f8d66087c35c545babd652d2a04c7bb0d864d2c28a8816a7f317ec311845300494fde25895730999326e06b8c9a9a87102c0a385dc9a5334a46a145318a62472c29b53af8e6a59da99dc5d1123a4cda99cd53d29194c7e14b8daea5db150c09f82652d2215ba5c5c215171540c62388e029d2f12c474b423d83e608f2720cdc51b8e1f7c6c54135a06204d47208ee2a51717aca474e41826a3904803520d88f618645b34e419c82050409a8fef246e053490651978bfe56bc2c64e41a4c2465c91b8141026a3fbc0a6812b251617ac8068fff23f2374c3ca8437106a20dc89188d5129640140218e3d1c8211ec8d281731f2a513480784c12a861d445b392b58d46204a945d00d202247e441b88d512964014a25900b24e712b42e5926baa1247e28cbc135029a3ffc095813502823fbc91b84a10f3a5784930900b095a09cc8cb900f1e164044932c5cb0c87190c26651978f3a12849c2883711aa53049a2894b08e2170c802858d232e1254b5295fca4c304d47f95237826a053c804520da4323ffa900d1230c92226c0039136918b185446293f6a06340c409a9006a32f38f4720919380be4ad42748788a30b196c1398e9aa0c71cd43998466a07b172c8085031826a2d0c7ca50258d82534a6a2c30f0616066a6a0c7dd0ac65dd2695c34b069a14da694cd411a561f446944d418fb21f546a04d439a8a34b43ef8d42a04708a458f43b98f3a0ee27fbc79304e63c2a7f8c7870d153fb61d582509fcf09143b24f8d8efe1e2c92e47878f0e1e6492e4f8b890e19ba7c4c22719053c5e23c94089d7b12ac23a94829d5f1d5c91b4eab8946025274fc0db302d3a661f091c7030a21b44534e9187de066a73ac3d929b539a62068257055d399e0ac95bc8be31c1c3a585f10db539862588099291255d2725c8f1118e52c42b74e4984f647a2723d7fb02ae03662fd80d89c67178c935483f84c220fa714c5a305021eac35c4d7988e635e2710c25b20dd386e12d8da09c274b7c34545738ae651526fbc65b094a127a638cc71189203045e04df5830234942a395d49bd3095c84f4ddf9a4a06042a3931e9b9b113401c93229b870a24a5e4dbb8b8a52626d0c23126511876023861d08d5342694584c69a0b0a0467ac2752af932e693a88411c01320e0168e0f108244da63cc289123624942df82ed122e225446d90e7055e1f6c9a24c77ac024b6a111cad929aa132c81e82230456234c891809907ca033c9664c6f8caa1b04b064c6b89861afc9324b7780f25b9a0d4c56303521f4c5bb4c1386761bfca9f41a3866a068ca5148e38e062e64471873c971b1f8c5c64bad869246aa5cec3f125512e4622292d307d604925c6c335036253646154b8b87f2591a4b0c0d101e50d0e1e081d72ed90b062cf83e917325504475896081cb1c5c1a182fe81bf039406f40b9858202e25c3c3b328b52dfebfc91950d152dee23c94c0967312bcad84b3584fa05a43ce96ca960f05a493943c99cc20f247098b07014a2cd21e4c60d1bde38a40168e8309620f246fa8e3d1c924ebc88f977f106a3a442f4912327f2256259ac2f7010e0ba45a943c99cc22cd41e48e131d06183459c4b359d165e1c37986e51ce21e9c59a4b5b887e4bf259ad7871d321ddc7308151166a384c03f8269107a16fcb2d8b5a966b398417480a516692dbe305868491a3192425e88d096c30bdc5a8460d96ca199c7308ea5014e021c37b86e50c1a5d425add7031d3d2d2e70c978f1d4d2cf63dd9260966307546c94b158bc24832587c6031a0d021e5878b4b010d2c3e0438b6504ce384c1328b0692cf259c04040879d06021c6f78b431c51021e587808716ca192488e8e12961f021cbc78b650c06506c48d88bf1c5255bc73d4087810e3a7a303c289097a4caa176c4af0c92246c48b96b9124a2254891828921ce44dc04e82af06620f74000859d26721d3c976423f895e1924b5c91230512439c89b809d055e0cc43a483dd0002167499c92ec846f0d5c609877c810f2cc45688b652e060c2418a8237047e2cc437b86e5010e398430182290c0e2c72043c2ed05d6021c6f48e6916b63882043c309062a08fc11486e50dee181c59e847108fa180c2278cdd010e48040158e2916c237dc58a8b0e96c32b647414b3d8c06377c67a4237967a2cc411b8b612e0638825b0c2eb05da5e045b04237846e2d94bc780270dee1bcc3728e671d4e028c361805d1d5e181c963953b0c063aac3cf8e750ee62e725b0d4bd2e0639a259ecb311c525e3c5b080a100ba3a9c01c84b716792d86151978f004e0c54184921104722cf40159648967b2c54114932a9663)) (q (ReplayFast.packedGroup 6 0xf24727434783b60d1a176c2ed2cb5189e81d832b02a23d3a2d5c75b0f4d0fb6389860486570cac0a081451ec90cae81d8f48860f00fcb2842f3819e0f6c44b41d38dfe1f7439e41bf90022eb205cc7171ad202e45fa87150182365a05cc73f0e2e35a438a8d970e2236d429585191b3e366c0df8cc92ad223b441280b91b120ca41ed83890b5606ac20c40b98e2a365c38b8d69037e33243888db50e7e14ac6cf85191b36189c0618c6d2ad2239445188eb0b2e16ec39682e10e26369c1f681d31a960f9417981fd060e34c410580b919fd0bce179832b213906fe38a8d9701ae1c5c6b487131b4e030c0fd8c6d19fe06fc4558b7c86570e941954627819e034c5fa85191b350fb64988d690e5e0fb41a48bad0dca1b8438a87131b2e189c67f82b5042a1124a4980c117e9189e6d3862d1b6653e46d645ab869e14ac8b88d9f0fc236d20e2c1c5015914c608a8192885f160c8b143df822a0fd45c3432ba2ce35ea108c44304de477a106c1d3068d068e19e83b50881042606985970fc6068c19a88b91282239c084420984861a1a0cbc7130b55061e0ea81cb172d042627986d50e790336043873107e21aa4313842f0f7e12543fc8b9d0b5e1d7c3e386a317d608242c983bb077a123c8eb855903c2067c0cb82d317de0dbca5a8c09009602840848187041a03345e78bd717a22f342b38be316121f745ea813501863de45e584570a422f22066c10717c603345fb856717f1033608383e101a62edc3a680cd17f908365f08bc701a62f620c3c0bd030e04d405f820d020e2f8c7a385d11e81083665b8cb1197a32bc3a6856718263de465d84570a4232b20c3ccb31ada041c0678bdc82130fc43fc87bf0ebe1f1c35197a1173a164c2d7862703c2067c104819705c60b4c5f786a9077a0eec1b794b517da0cac6198c391766301461e89b7136a30ec61b832d019e0f843a68e990eb20424429886719d2225c0c384f7041a084440f912686570fc43fc87bf0ebe1f1c351862703c208240cb82d317de1aa41de83bb06de52d41958c0f188e323c63d8bbf065a1d343e08c0a8657065c1ef86a907761fe43df8b9d0b5e0fc43af87c70d462fb431381e1033e082417182d317de0ef41b794b5041e2ebc6038bc51776034c5f482d307e21fe45f786a9077652d45da87bf173a16bc31381e1065614c45d84c07980e310c60c8337182e14c675b853098332bcc605c8530eb1301e067832d15e64ee25d7cc0b175e301c0688de298131aa4169827101552fb6395872d18e92fae801846e97d32074451841e97cf1cb418388eb09ed2f96be98daa97c704d47a14155826a05525eccbc717b22f8a5eec74d1d312f663a68bb7820e3a623dfc2d307e21fe4a5a86a906de0e8c1dd83bd032e082431387bf29b20b4c3fc86ce8f830f7ca2847bf83c20b4c1f887f917de1f04b3587c70dbe1d1c4358593033e2d5c35089dd1346041c3df4b57932a26e44fac0c113811f06246849325551a8606180bf1335189e35482711915082635483bb07461fe41f882d30396112418782091a1a3a4401085b10d42022c056421d826a08747a545b5949e26b405e89cc843b04b479e420983960fc416987f908920d245f786a9077a0eecb3587c715fa08742d885b30dbe21ac29941978ff20fc416982090396112418681970d560a820cbc5b50412072c1f882d30ff211241a2830f17de1aa41de83bb074652d45ab875f0c4e59ac0cb8127003e48b2313c2d307e21fe410481cb08920c34377875f0eba189c2da83450d520e8c3e0821d13ea18c452f4b578f921f1c2d885ad0b661a8c5ec859316ae30fc6aa81af18112d5e3518b57176e06bc67586311b012ede4dd94d896af1a8c2c98255017a316c62a8c53137631443ee86a12126417c045845716ae3d522dac3f105a61fe410481cb08920d245f786a907760e8ca5a8d5917ba2fb210ec75d0ebe0b4c3fc966b0b6a30d2104c6a907760e8c16983f10ff252d4104821d176e35645eec0bd18b12bce3958af2976f087416983f10ff21aa41dd83a3296a2edc5f387150e262f7461f80bf1aa52f7635483a317ca0b4c35483bb07462f725f2c0c11af92f76316862b17ba3adc5f24be78ff22eb25f2c0bd189d2f7605e8c18976f1fe41f88bad0dbe1c543e386a31aae03046bf421d8d520e8c16983f10ff22fbca5a820917da0eec5f28bb7043a2f725f2c7150b5508760618be684130b4c1f887f917de1aa41de83bb074652d410487c90f8e164c3518be9033e078410e8beb0c5e2f9475b9240843b087475b981b18130cec05e8d5b1aaa1bfc3ee856719121cf25f4c3f10ff20b4c5f782090f8e1a8c35483bb074652d42248345181208765f480bd04392bce1078af298131a8c5ec4bef83b644b2104c6a907460b4c1f887f9296a0824197833b17b908263ae875f0dde1aa41dd83a305a60fc43fc94b504120784224830d068a189c10e8bef17b32f643188bea97df02f45f4cce30c62355a10ed4df18a9082635483a307760ef416983f10ff252d4104821d06de2fa461f8c5b176e30243ee9563128a208c3ac804b04752fa63a3919b17ba2fbc38287dd0ace1df44a9821f9282558a104c6a9077a0eec1d182d307e21fe4a5a8e07041208766aa8c53017a2fa2104c75d0ebe1d1c37786df0de20dbc39880870412466c5f58627043e) (q (ReplayFast.packedGroup 6 0x14ac5778a7e98ab29ec3158a8e98a71d1438a89310476019c034896912f203044c04c519492269e4d38a8e989f2f3c627862d0c6218cc55a8a81126214845248a8f0a5a269e06089a6989f280c315862913f228242908931188f27cc5fec9fb0a5a311a5e7cbcf18862f745e78c4308a6113c30587210e3e2ff43188c39149e2a5423e8065018226b25fec611089e28244f989fb0c5e2ff423e8065188f03044cb4c398c6218cc5434c358ac62712602c44f00ce11f25e7cbcf048619ec33e8b2300ea126c011844f047630148398c35089e0884308849b091a005c24986bd050253dc8a883451ed2024405080672082306420a862f14e93016591823b179e090c33d867d0c2201d424d848d002e124c6028c390d7a59e46948c3f0122019c60c862f08e6313c84c4c3f86f63d8c12b8f589873126c0118c358d560932602cb23179e090c03a867b0cfa126c011824d05021aaca7b8345180a41d4a5e8fb2980b34a411d8017180a5674a5c8067183218bc2398a75082a410a60cca8715121f445454c0584b23daca5e8f2a979f1b3c591c023183230e461f8c19186a19ec33e844f08a6301430f8bcf00ea310c5918bf7180e311c3188c4e97ef2fdc5054c4f95920e3453a4bdd97ba25ca591c0231645311e22790970c2a428261fcc19186a19ec2278453180a187c0118c3f2711310e2298c3c987f01d422982bd17ea30f6389860a986b30642278453180a187c5e780750936008c61a8ab1187a57ec96f824d04a2548415c82bd1582281453887db0fb218e45528abd0a4e2a0a61ec2c9058a19fc5388a0517ea2afc31c87e11506149c5524c3b857e4e2261cc2b9271130d624d848d186a09bc3464c35983201d424d80230cfe093415f82b9057a339461a8a0314de2ae431886330fb62ad45408527154530d600b801d089e18ac314862d13f2282423e8c338a5a01aa611c629150d3066137973e982f113c229861f1cfe5a147504c1395862aec607c631140d3016602849309361b0410d848d08a6113c1848c09061a1d04311925d0d661d545b74c0b891a114c228860b2761302624d848d22e246ac389868486130c2437291aa980b124c360972b179e0a8c1e4849309361b0410d807508a6113c55d91ad0c4631cc1868319291e2acc6028bd517da57ac8ad85e30889301624d848d08a6124c958875523112f3e03a849b09262f3c6028ea10d82086a602c44f1cfe1cc439783230e66126424980210c2a2af456087d10fb21eb455f8a711d2a10cc1d383bf303a487a5e7c49b00462f3c60282b91b5d2fd65fa8abe980b126c5e7844f0046005c00e8c0508e2388c03782bf1b5d301613c849b091a2f3c04387870d1a114c3058713089e1b0430f8bfd180a11f2603ca23143618c44f74c05810e126c0118017003a0934ad18293057e50640354bfd93f22a1c5fcc63115052fde4fb87df14112fd655e87df14e12f3e15183c9179d2bbe57790b70bae41125f9c499091a1494295858697db2b1456187df14e52f565ea8aa897c326440eb8aac97ab2b143ee8ac2977f291c3ed8a5287930f247524075889e01d485a42b3a5be569a03acbbf1eea01d4239807517aa416a03acbbf1f0e2f8424d80231fca0acc040807510690ace5df8f870566417c7f293e5204200e425b849900422fb40a0972527c12fb65df97d91f0d2fa612d8a1897c32f545df8f7504aa021422790b5106e23544a590be97bb18c44c74bd98932124cb1d4bd5977e3dd4159814120992f368d689f697970ecc1284bbf977e42fa5e2c1750ae52efe5df907f1796028c24d8023089e2f3485a8f071fa611d40198bc4979b2efc136907e86e70dcc50a8379147d0dce1b9837114212f2e5df8bcc978b093414094d4977f0acc82682a305662f145df80172d325dcc0ae90c72022174c9fb8fd2978b0a8c3688bc4977f111c851840b12fa2f2c5df89bc9797022412b8a14978b2f145e58fd317aa05a40ae90c720222f5e2e993f697ab123400b943897970a8c15990a3088e102c5394bc5856641325dfc1432145252694088d285672f1483f844f216a42fc1598bbf1eea02847e98f07007211d44a49216977f2f145df907e978b42fc15980a71e0e2d0c7e942b3a17e2f2cb0c844f216a2f1483f8fd3007242fc5e58bd51eea35e470190d3056643425eacbc520fe1234a114bd1858a4ae2159c49309361b042298017003a113c9ae91ad05652f3e24d848d04f23fc2159c6b705665cfa5e6d07f091a005ca104bcb889e2f2c85a84751e0d2f2e00b801d23512f262278bc6978b113c5df8bc5178f388cb0c4bc5802e00749ae848d1eea4f3c04881632c9e428c17b8978977f113c85f97bf21692eee12e934301010e0e4de8a55070629da5d7c009000a44848918bae976f0c3c8df4075a24601d25dacf4102723dfa5d9c5532ef904a6094825097630d8c1399500975f05d48384b8b8a7a2e2a313c4ad2dd50cae313814306552e76a4791790d652e5e0558b929717171c8ba4b87a6fa23025bed1a327cd26de397852e936b428c12e907e91db2f0c23e48eb8e32578a369c6d30f6517e631186250bf21f0c26186b891cb0a6c90748a3b042049a44bc26105124532433d12523cd207e33f87fd0f490d2e1a58b8a8f831d5438887e90f411d7e2ca91c319d255041828bf28dab1f443a494ea8d53) (ReplayFast.packedGroup 6 0x1f6c4e789d10e221d543cf49bb937626e44d880e5139926ee4e289b1139a077422889bb132a26fc4e7871109da27d24dfc2f1136227340ee80cd137a02e403a845308a21d9c3ea8d0f13a20f348b5871513e926ee4d8852b139926c60ee80cd137a02e403a8023002e007401087df0fc61f644e789c513a2272ca78875523421c6c38e8c85138226e406089950a5218d44df41dd819a26f403a849908a611440108bdf181627343f187d9138a27444e5857b0e6244443aa80871382048c4d8878924ba443438e89bb13720dc47ff8fbf018205d44ca896f03ba40da605c0cd137a2f7c05c807508a611443978c0b138a1f6c4e589d11963021c3c487c0981703344de8bdf0e5e114c228857b0a5627044ca85e91d4a1e2495280c113712f7e03a8499091a16344e7858f0fbe14744e647bf8b5a45da164c1210bd20872066c0cd0f7e0b2424d8023057a09325eec453089e302a3dfc0b90da203321dbcbdd131503364c68453089e0edc3df82c7179a188c05c8bdf1576126c0118cb12cf203347c74cb198ea303c559871317592f7e16386d08f7f02e43df82d30da11efe24d802317be0edc05c848d002e46f450f80952aba3d6483d826920dd0ede24d80232f4a0eda364ca0b151218e455b442d943e2acc3368ac4876f1b2405c8499091a005c3df809519620edc169842d059a112c6398bad22e21c542c7821298e731cc55943b78f7e1b2424d8023196632dc65d83b7049932ee229844f061a0d143118c12996f02e43684cb392620d248b883d107d61122658ccb105a6272a658c0b90da2272a3dfc0b90f7e461c4e547bf8d92008424c83a3024e09c410e46c9817201d424c848d0042113c21981d50396078409186c9077a16343df812101421b4423e8e2315091efe24c89cb138a273c3df87d313a11b2605c80751962272c4e286c90936008c12682510d560e9c4e887d3139d32c62468017012a008424c81231962048691b81209963123424c849b004616341d38250978f4d745e34caf85420932656c71b09d9323e5148999018228ba645c453089e1a9c8844c89820e3ffa63dd74d03ee07e45244c6d98b62b343ed8aac98b71f843ea8aae98b31f843f18ac898ab110c56487e31559314e24d848d08a630f43424c198fb6281c6728a0c982f2b2c3ea8ac8964726248378415206d2626206840f20511e1e0eb898e8e831f7453644438fbe1f8455540cd87d6094a05ccb2308a6113c3a089890172033433f867b17fa110c3c386370c6a302654191ad13f12ff6229844f157a2ad451191ad03f228223c3c989019a19fc04387411646114c22784430c6e2ff439887871812302e351861e9813123400b8a05143608ec61f806701212ff60438075151a1f644e38bfd140a302498d86ce98130d14a7b4bfd88a6113c39986230f0e2f361869158951b114c2278ac1235a28324e3c453089e2f3453844438cf6021c03a8453089e2ac4399861f0c461a8c3c3830d06322ae422187d914dd033605c89890e822c8c03a8453089e033411089c70c3e188c3518a8d15d2306423e8bfd0c6e2adc3e88ab897fb0c641868075002e00745648acb0faa1f4c53a8aab089207849ae4ae98c7218ec55a4a8d8936008c227845316461d044c480b9019a271c30f86a70cfa09324e3c22100ea005c00e844f157a2fd455f863b0fa21f745418ac1154a0fc4294847d0a3626a40358a9103c21124060833d1495033605c89890e822c8c03a80cd157a2fd455f8a050fa21f741a28ac1154a47240f0898a819b114c22780cd0c3d26ce229844f156246b450140cd88a6113c8d686a31412282c3e88a0c81732624591807509361234229844f1262033430f91ad0c461a8c8bf830d063245c48d5868d0e2a02e457484430776271c54689f313f6030c4d94a8d8c722a345448a51152e14b45eac0c1135d271e5478a490186271a546c63917aa14b454687d316ae2a6654c80c314a52f560fd8a40951b149c2968a47134a03045464ae994ee27dc5378a790c721f4c533852714d902e6498807515d202e455b81fb14a102e603a87e10faa2abc55c85270c7202e2574ca0b0faa28320cbc44f20de425c84c822908e62ff44fc40cd926226243a08a4b019a19fc8cf8a1b03ee2812066c9310e82292c03a8abf019a2b043e98ae8819b1d0455f8989093612345ea8a71032e1a34066898a97ab24c452580750fc22ba6552852b0a3a26a40608a90931301d460b87411646114c2278abb235a188c18a830d063230246398c5514e61124221878717aa07844c6474193121d046058c5b13121d046058c0f0c222c8c5598ac314e60d1462980750936124c56287d12bd608e45638319042a2ba260bc49b0926086c60b4c0f981e2b0a605cc09069229ca3a0c98900ea31b43978309181231643a08c0b18ea2acc50386830c662b1454287e10a4e2aa263ac62d140d31b64c48c5518b718a45614c5598aa2b0a62cc34d1811315620080750e6e2fb45598c538d065cfa627c7310eaa4972611ca750c5229ba5e7c49b091a1e1c139868c93132c8c627823b179e314c5908067131218a44c74b2198462c845404c238c56308a629cb23189e2f3c1a68239063253dc3a287150dbe4bc4498823b0c2201d424686cf26361f24ad38c5318aa316462880fd0a562bbc5514c598c56290406089a101fa)))) (q (q (ReplayFast.packedGroup 6 0xd6480488a70b1e21940aa81a10a3e267a3dfc4990042049c3df812293d3305c3ef87d915990f0e174871d189e04ac2468017012a023c1e182cb0de62c8c0e689ec93bb033403a82e90e3a313c53c87d714da00840cc812b093202e41d689d7824e0b224dec7310eaa021c92e498980ea03340cc89a7131229e43eb8a6d0af61e7a4d3c08714e526263aa873124ba1c6c3cfc0c314d119b603a845308a21f8c3ec866d0e3613b42bd87c115521cc43aa8087234519b633687248f0f0664095849900421e1c09395a122ed1c9605c87a5033204ac24680170e4a02e43d281990256126401094368f0f04ac24680170e4b50e4090466d833204ac24c848d0b1219b4095849900422a648888123221a19e43798a3d01862962379c375191119e64eb80c313b919b624c848d02561624229845100421e6c54c8731222245ac3c48123010e38f44f4810714c1180603a8199019a29d41e0857b152a180405f89ac8c031c7433c43ad8e3a1d6c1d687a08887126c01183c304a10f063e08aab0e621d544fa808724ba1c6c38e81fb952a030c52741dd88a656da0ccc1fb01ca07ec1e0844303ba033405c80750936008c30087df0fb206645f6898917c22b320ccc0750b020f140cc460183f60f0422181dd017201d433686010b02066638e81990f8119b624d80230f3d180603a80cd17da0f0462a81dd0936008c4c781d70f0e2c8c2bec2bf049907ee1e0844303ba033405c807508a611444d385ff0c021bcc5f68c5500a215f439289bd1592293c60b866d22d6288c0fd8bf70936008c4ff49bd8c02269c2ff86f303ba110c03a83c118aa15f439280cd17da02e422984510fbe1f645288acd22d627f44de83ca93ff0b1465949fd83f607f450589fd144d1bce30083c10886077403a85810de62aa44fac7e315851bce03a83c10c02077422185810f821cc44d380b908a61144043878913ea1f8c52781fb03fa1bcc51189fd858a09fc0b28b2293eb2aac4fa863713fd27d6229844f235a18a455247c18f822abc3ec8aaa8f831f8c3ed8aca8de727fc3f18a088c030f0422181dd017201d430085810e221bcc4fa87c10e8a27fc3ed8a0c93ef2b1c3ed8aa893eb1cbc221845308a226fe18487888de7180438881dd088616044d385ff078202e403a86c90de61e841e38c7a8d931cbc22984510f121f040fd8bbe8c03269c2ff860114a226fc364844303ba27d42be8a9717e62f524fac499091a472c2c349bf8886126424685210a4e161a300c9a70782110c03a8499091a18044df89f518b6161c316863917ba148454149f5817201444d3866d03ba149c4fa8a170f0e25fa4fac639134d26fe0fd8a4c8c030f0403a87e1088607743008a4d155215f454980c10a5626aa300c9a70e0e0f0403a87e1088615840ee80b900a21da44df89f313fe0b842be851113f627f439684d109ce237c3008826937f02e401186d117a21b1a4d3c3c10886077405c8075137e27d41f68ab714921f84551857d0a56269a4fac44b156e1f7c55a49bf88a616044dd941315461f8c55a49bb88a6114439783ed15461f6c5598cb115711e1e0eb89f4878302e422580cd08a6113c5378787137629dc1e089f7235a4bc46118a708783033453789bb14ee02e43c3805103ba26fc1e383c118f526fe06689bb14ee0774221858114da316406680b900ea1c7495287a114ea1d543eb8a78937702e43c38051019a01d43368a15137629d43e88a79143e077424d8023058a26fc1d78cb384a60fee1fd86ab2fe926fe0ee80cd0172440c4be49bb819a02e43c380510cda28540ee89bf137627da4dfc051137e4a9462cc1fb147d0f061e283c114ee19b450a4a1f8c6e27da221c1dd0886126c0668a1f18b229da50fc0cd017201d42258a6f00b61dbc0288a72937f19b40fd8a15078228fa4ddc2c50da11e7e1e08fec8f0f0334539444383ba01d405c879f1a1e26ec1e083af137e26ec03a80b90fbe1d9c0668bed088645a4165898e888701d405c87df088610543c394e6937f01d405c8a1f0fc2114c22783ed137e2aa45598a4d0a222a7c0fd8a070a4e2a148d68c8588ae2aea50fc44f21621dbc85649bf81720fb403a87e100a21dbc4df805b1546280c05c8017003a461c295822f00d63bfa4dfc49b058a0d3411c94f72e3126ee05c849b00463214659834d137653dc12649bb87da287c55989bf0cda26ec5264cb381720fb46598a07143e07e45594cb381720fb40288cb3137e19b463d8a02996702e402883ed0c062862642c0750fbe1d9c066849b00462fb45f08c168f3f126c3cf81dd18b302e43d28c0b878e008c5e5479f8f3e077403a8ac90fb22b340668bed0936008c4de8be1849a126c01197a10ec209424dec075019a2fb44de899113eb022416580ac937b31645f0498998b22ab45f683c1137a26240eb8990937b105420789bd20dd262681b8989137b0b2c4c8479f83ba1e7c4de89f507824a924faca5118161d1405c83ed156e1c544fa8453089e14b48d68a890c562afa605ca5101720fb455b81fb14152f7e38a84ec93eb26bc0608a9687db114c1f649bd83ba02e422989bf07da26f24dfc49b00463fb495249bd8f3e2adc51381fd14a11e7e0ee80b90936008c3d287110f3e1d6c1e38250937701440fe8a1e9363114c30241dd819a02e403a89bd03ba26c44e689bb0fc2) (q (ReplayFast.packedGroup 6 0x1a622b806913ba0fec3d58095093212340118017003a124c010897f10262d1c4eb85210a2a161c4c089830b6e158c2ca906092ff0fec4ee897d07ba115c0348969012a1f3c39b849b091a201c28d898f1302559405f893d12de03048e1897929d2593ca2486910d1a1b2a22bc3fb08a6113c8d680870f56126c00b801d0926113c4c5897f179201b44ec845706961af44bb869513d342cc23990bc88af262c3d58451003a124c227897117b23a7c4c184570b3e42ba4ecc72f13b1277604a8453089e46b440489e913b927de59089b3150618d455e49e9812a2034404834507f61d243e78453089e46b404387370046005c00e802108fa01a4025898b131e2d1c4b4833b03a624f44a291c310461f1c4df897112ee0fbc8b289830b2a25849bf819f035e25ec22083a512dd26fe34a94f487f702544df809508a6113c8d683fb13261fc43fb89d713ba01a6227806893af008c00b801d0042275a034c06908f90fee4c980950fe20fec4c7897d12ee39d41b783892a5625e24eec98b12fe2766317898e93af25f45a381b312d126fe3fc899293771d341eb837706ad26e604a8451089e038c28285e12c851cde39b898d0936008cb8d47378e6e263c4d3cbc9002e00744d34737812a263439b8453089e1b0c30f83b6934f30cc03749a581ae3a424d1c5971541267e1bb8a5e933b0f5c1bb841693373d8c3bb8f6c8a0712748f04317862e140a184c3f1061126260978bae92cb196c5d8475f8fa61d7a4acc965179d229e0b3928a90d31b0c5ad486584f23ca23eec38d1aa11f1e3e998268f83130490647bf8bb625623d0c2b72f3106fe38881be8c3b130430e43fb85720fea3cfc01526ed1e6e26092848f0f5b24aa14741896e46d2392c5c92ec51c5e2a795e88de7123ca2c46c984c65412281c30f0a051a86248943c8cf312bcba7466d84d247f22a2c4b90a891806bbd96268b5b1134b37457b8296587a2b4c2571dad147e229844f2359110e0608a9287ef126c01182c704990f0e3178a0483fb31ec50189f303fa27ba1e0c1811fdd02e605c899b137202fc52140b9817227040608994875b11445ef43a1874207640f0896e8743008c00b801d004227140ea8b46870719f422543098936126418e83eb10d107ee174872f0936126438b925d0eca0e8495241998cfa0fb20aac33308a6113c1798af30416262c8d68972820f114c2278c08819b126c011957881731a8452180bd1345025603a80cd033202540aa8107017207ec184851d15310c2603a80b90612066408387d514a20e0c05e89ae8707025403a81550172033429581fa8613066404a8107019a28fc05e80c3133e149453441fb98da29e453b87d314d902e60838155012a1cbc0cc812b019a02e403a849b0932123401187110e4a07ec2c483090a4a0e0c92e875b075a4bc412983c113761b2460c43c1947e02f44cf43ad93ee29ca1c1c08713ee269a0fdc725012a1cbc2298451137e0e0c392857b012a14ac3888107033204ac06680b9093200843d0875b024e07ec2ed8194870717a43924359826a3d8c09b8f3c86131c940838095033204ac24c848d0b12291c29280bd134907ee09580210932048c5dc86790de628f405e899c82ab025449880cd03f6055451f8a77012a066409580b900ea114c22883591a1e0f348b587150f3d07ee04a87110612313a0aac095033204ac05c8499091a0554292858f070607ec02890c30ad22a4a1c1c199020e02540aa852514a2030c54b415582aa06640958095020e0d6405c81fb00a2293405e89aa86b31264246858d0a3a163a0fdc0750ede06641c781070256033405c92af0f0e0f4c109904504ee10548b441558332041c4d780bd14a1041e49880958332033403a835902aa041c5f6809518aa0084095849913ad041e0aa819906b20e0c53183c3004204ac24c812700ea0f0488889eb020e38f462783ad0e3a07ea1c1c15507860e0c33682e90e3a313a1c1c15500ea00840cc812b09320d6409380cd17da315404a82c882ab0f0c0108199025612641ac8127019a02e403a845314ea0fdc5f68a77070601445ee87690ede1f745fa8a6d02aa27641fe85ad0f921b7c3028c2287ef033453a83c3134e313c38c8a6f0c6e18a44e343c380420664095849906b2049c06683c314e6025409080cd07860fdc51f8a7500ea29e43e8898914ed0fde03a80cd078629cc04a8a7514f21f444ee8a76812b066409580b9091a005c04a9187011d0f0e03a80cd076200840cc812b09320d6409389e907ee1f645328ac7010e0f0c22186f313da176c2f481948887114c2288789185a1ccc55c862915810f0e33680750fb200840cc812b09320d6409383c302410fde03a89e9019a0ec40cc835907ee0eb422181fb88a232b40fd43ad875a06621fbc19901721e941d6c6010af607ea1acc199019a02e403a835907620fdc4f4875b075a2d0433681fa87ef01d406683590762066405c8a7514f21f4453b875b075a2d043cf8a3e87631f049564359819a01d4229845122d645dc1ac83b118aa29d43a08a768763066409580b90932123400b80210e3616243d283b1012a0484ad0821286b31144229916b033204ac24680170f7e44341ac879b076202540904359833204ac3df910d0936008c3b083f70f8e4c7c06680b900ea1b445f6415594aa04ac24c848d020e) (ReplayFast.packedGroup 6 0x14944d040dbaabe1f1c2c9859513b6241c53e4041874a01a402080db037e0fc43f78bef150a021c627871b0e2214e20dfc041074a29fc5458a85100a01d43eb81bf150d036e03482bb01b5010604a80410ff22a1206dc3f700d1010604a83a5008227e408380db1505041e0838095078a2a2c53f8a7d0b2a2a243a480950f9e2a1c40783391916074c516893d07ce5bf2083ca8915161d2404a87cf14fe041c54183c5150e203c19c8c8b03a628b449e83e723861ecc3e38593120e276a1e2c80907f5041e04a80db98722024542404195122a2c3a480950f9e0e9453f8221068a2a140438809020e2a1c37f83c5008224f48e189bf0f8e28b48b289da8083558c19d8a411342036c02043c5950e02543e78a7d0b2a0f144ae89412ac62c84a248a40878b1d2404a87cf00d226fc1e287af145a276c34887a0874b0e9454243c587d2167caa043b18d2a309a1d2c3c513f2105c5438339012a1f3c40688030fee299c5448a8b07ba1bfc39e8947104a503454083b1074910be54389f90c6e2a021e2c3c5150e105e4038094878b02541dbc221020e01a43e7880d10061fdc5338a8915160cd437f874907ba1cf449e894723862094aaf87b1137e1a4451687a113b6167c53e85130a0e268453d8c4d01820dbca958a40876302544068a67054e28b46458bf8874b105c1c68389142e290433e81dc86cf199c8ae42fb8e322612034c0690129023e53a8c2314de18dc4e34069811e01a4401898c82ab0ba438e86fa811f0e944be8023002e00740108b47011e01a450a87e3076d023e047806906ce160c4c0845308a201d43c6878102aa25e419482fb06e225ec17583df22d61bec4b889930e6a1cbc4c188e3131d0bee034808f0f021e343ca82fa86cf023c0348499091a25bc2c4871b076201d43ca878102aa25e41c382fb93862712160c38514250556034808f0f021e343ca845308a20ba437d831105f5030e3aa871126c5023e0348017091a030c048808f078e0e9424c802308a200742498021089e25f45a3898d0cfe207c39b898f0f9e1fac393836712f20b0417095630eb60f7c122893d085e25c42de897719d22604ab48155130625a428b894e86cf030c4c68069091a005c04780910e6e1fac4c983a512fa0f1c40f898f0f9e19fc0118021003a2d1c38e8da50d2a1e9c4b489810e8e1e3cab240c3931a1d7c03a8367018601a4229844f0ffa1fac4de89a7235a0f144ab47038daa558c39e87031485255e1d280690932114400e849305820f7c0f585bd0daa3a7c4c7899312e226044eb89828583008c00b801d00422d1c4c7899312f60b044bc89572ac50f1603483c52f29275e19a88e2934f0d9c00b801d089e2f1a4c2c4532e591e3e1ee893d23860b043d9475f874a1d7c4be89a713091d7e034871107611cde1e3918c876328544c24367818601a40b8849b18150cae1e38bca83bf097c82440c3874a01a406181ed03be0d9c38d878f0e3a0cac5ab436783be0e9406189d703da395c03484990926313c4c2896f13260d9c160921d1cb50d9e22984510f061cdc37d41df930a01d41d280c303da275c03489bd0fc627d41db87db074a1d7c72b80690762313c0ef8a9913a1077e24d848d08a6114424982e9254a313c37d836703be27424fac07500d21c6c50a49bd874a25f21d8c3a500d227d44de83b08ebf1cbc39883b08187030c3af89c3810e26323afc0230042005c00e8b471386285403a83a512fa25bc1b7806908a611443c18c4f0e5e264c4c783dd171a1d7c4c04a15874a25f403487db131a26f44c949c3874a25f4034878f0e2201d44d3c7e3131d030e1d28069093200844d39603272a25f44b789c312f20e1c4e2871b018626024e2c0230042005c00e8b4700d2126422984510926313c37d8993243a0b0484e49c38046008400b801d168e01a424c845308a2124c17e871d1302313c37d8565132648741608eb8934f33dc4b7499194d6165453c497399ee27023afc45109d91cde24c80210eb61e040938f368dab1c6c34ac4510b0613b21fdc453089e284430f43b78e22263a1d2c09500d220144c642c1948e2852106cac70d2a2aea080c321062a3e32034c06912e626340348bc9002e0074035806f0a5214b404a810110262f741db410180d2005c00e8bc900d601bc28b80f9020203f42968529132202543e7898d0e6e1fe402083fb14b2269c24c84930b6e0ce439e893d127e228449382c1041a29143af8a528583126424985b715362abc16089e107de326c220810506de53bc36a8a5d022a2712106c0c31a82298452d89c307d60e941064a6199d255a43af89ed14ca274408a8c9a94b301a400b801d179201ac03785231301293655a8631156128e651c8c8b157d29263018050940728243148a02948f164c2ca89071305288e24d848d28c1269e4d3898e943f2adc524838914dd28562cc89709423126c00b801d09260084227948f27f21aca4d3c069134d27fe229845105d25d924feca15071228424eec72f0e622042221c9ab088629324eccac3157618a4559498b88a637524bfc721116901a64c680691321241e228844f01c6141222bc4530dfa1bfc383860515690cee19d873c87f71c2c37f8a4e80d302543e78023002e007401083fb0f56277422b8069033e17b440985210a2a2d1c4c089830b2a158c3af89070bb1))) (q (ReplayFast.packedGroup 6 0xeb6229844f01b60dcc285809500821cfc92e82cd0c3e2a141dd849b004611441d6862f04190eb606d83730a1602540208743089e2a147118069002e00741d6941907be01c21d6c50b01b60dcc04a80410e7e4974229844f038e0b3430f8a851c46005c00e821500e2314c30283ac8a172a142278e7b08e63a0a1b9c735136d071e54281c724ba0dcc38c82fc838f02542298f8d150a01a400b801d089e1b7c3aa81c715861d0c711860514220fec1d680710776083410a83df856e08e2106c20d14690eee22789e8875b113c711806900c61c020e3c1c71509036e542844f01b639ec3c78453002e00740e383df0776388c8208ac301fa1c54038925d235a0eb455d915d0c562aca1efc44f01b639ec3c784530a3a0bf438f915d075a49721ddc44f01b6071c73d878f012a42ac56187150a1649741ef90af0b9a2aa206dc06908a6113c06d85251c46018c1dd82cd0c3e342a1ddc78f01b6113c71180fd1d4a14943d8925c81b7113c711847301b50eb604a849b091a114c3bf8b6e859b1e9c04a40db891a124c40f8e83002e007403882210f1e01a424d86d3059a02840538f6b20ea3f2406d8685217647e444b8835217a448c89382810a3e1ada06dc09500d2036c62181d510310b3674186d3012a01a424d845308a20eb4621871f01b620642768309068a0b3422083bb1d3645721d6ce830da6126c2468685075a42ea369c09508a21c6c276878124b90eb633390431d0602542468453085a0eb485b96250da62064285851f0ebd0eb6216809500d215840a283ad103216ac4e5481f812a114428e85e709da1ec638f82fc8f4f1ed4508478f889e39fc54284731d0d1d7e6428a9e8e6f0adc8ee4703a8f2117a380cab318ea2aea36acab90c562b02369c069058e1a561dd91008c5f45ac12945ab87765db22b2c5ab152e273c2b28aac8a63112c29845ab981a30d44e0453580d2126c24682d3058e1a2a1d0c06508f906a604a840100d2126401080a1086e07540e5812319ee25cc1d09263132a27440d489ce8a63114c22789d9235a31ca297c2eb0eb60dca289ca4d0c6e18b455e450d828604dc7f74507980a01a2217c63715711076227847c86e71cbc388925c85830dcc52a82c11479106e2299412882f0b4c8de43f7947e27cc1538a2887c701a41e3910085e70ccc8b980cf04c603ccad482f310a50f7e24c84930f6e16da0e9c3df14ee074c51f43df87be29441c28a2687bf0e344fe43d7a9ee1af21e2c6c50895076e0ae9772837f01a42f6881303b607540df43b188a20ec429a85390bc21414187963c87631c7c45a43a593f629a41538a2e808301041c5c1c715850e1e14493c485fb114c2278ae9164227dc4d991ad0c6a282215dc2bb155e268c4f642bb857627842ca89de857716642cf8a9a82ab114c2288154838f114c227863b0c5e071c50341d385e20e4c4fe41c7a35a2aea0dfc53901b7126438f886a80eb199c2254041874a29fc0208a67150a071c06d8a870fc60cd403a81bf06ea1fac54482bb05fa22e44a081d285fb008c00b801d0042267420d910b14ae0dbc1c789db0ec233ec61342bb9512299c54383350fc6008c00b801d0042067c0d881ab184e276c1fe80d703a6251c412899d0a62295a0dfca6714fe036c54387e300ea0cd40118017003a008440981bf036206ac0d98c2713b626846d283df14821c0c52b918b126506fe54583dd14fe2a1c3f18075066a021c034845308a2107445c8941185629ec38d81bf05761cd47c6878320de0b44302842e857722dc8e188b912822a1c53e85950da61cf20dfc2bb037d036e533824501b62a2a0e3ca8500820e9408481c7048b1fc404a41c7874a0104542810914ce29fc54387e3066a01d43f58a8906ea0e1c0e9893d128e2284412838b038e276ca51836f07120bf452041c7874a29fc0208a67150a042454387e300ea1fac5448375066a074c49e88a101ae01a40e38244871701a40cf81ab13b6035c122c8ab13f20aa41538a17145a09144dd8a56870f2a1c5448a67066a29fc3f18a7b0ac630ac4a2890b070e06ac4ed89b90a5d0e1e53f8451089e17642c98c5e86eb14e45338a7f150e1f8c03a87eb1512114c228837507120ddc5208a570e4645aa1baca7f150e299c3f180750fd62a2437f89a10676251c41281b3066a01a4229845129ba39d420c89db145a0f5c8fd8a570f4245ac38f842e8213021c5338a7f08a62a2c3ed83dd00ea036c5438813066a0dd408489a10a7206cc38d841911724ebc4a08f8d06761c043028a80821329fc54587db00ea01a424c84530046005c228801d092600841c38a7b0daa143461385b714fa06c42ca8109213a276c3c181c71cb50e1e19a83dd0fb6008c00b801d004230ac5c6893d128e309c41294e10356276c1ef83e314ad0dd653f8a8b01b62a1c19a87db010e12642288493089e06fc15d8a7b185624f467483751b4a29041b88a5707be16f44ed894f173229f21bac36f093212340118017003a00846138589070e0e2c1ba8a41142e295c38e867f0b550aee1b78023002e007401086d505fa309c1c38a40837f114c011801708a2007401085390e364ebc37d875b14ae0dd41d840db8fb601d43fe8a8901b60dbc1c492a51481036e3ed80750ffa2a2406d8963104a256c4938749222a29ec15d94e3036606fa15dc333037f) (q (ReplayFast.packedGroup 6 0x113c0d6809508a6187c36181c50346023c1068a38811f07e407c85310082141c22781ad012a114c30f86c3038a1a445ee8c8b0f9e115c105895d12821cf419a808e841702543e781d3147628ac1ee94e883a702543e781d30e9253d20fcc0f90a620104283844f035a0254229861f0d8607146458214834703340208069089e14c40d6847d00ca012c00b8021003a4fe418c830d012a114c30f86c30d222f7464585070f9e20340fc8a09159226b45558acb146e0cdc3a494f512ba21543ac89eb0396594c0d185b483f3010428381f9156e18dc50541f9808201a4227847d00ca025428387cf0dfe07e439e833b0672265a0fcc531012a203406681ad1916005c010801d0082113c9fc80f900d211f4229861f0d860194025830d063e1a445ee81f9085e2a320fcc945104624f48e180950f9e1144227874929d21ebca7a8303060a0fa42c98a31133203cc4ea85050b2a06bcb298c36819b14c40d68c8b008203e428380cd08962ff44f78637143107160208471089e07120d6c531008201a407c8471089e07e450d82cb035a071683990750956132c46988bf2a4a3eca0d6c0f9157a091455f86ff0a6207e40208507140a0ce43938471012a1f3c24c848d089e06b4200880d0ff22a9456081c5139216342b390ad216e3a2425584cb11b6234c8fa88bf055e117c39e820b07ce00eca2b41c580d207e450d82cb0d2906b607c824500d214c40fc8a1b059601042838a0514e20a9c51981ad0d561b2a0d6c0f914e22afc55e8041012a2b0440983dd0a5226a40e281ad071e536a0e2c0410a5226a40348a1b059611c422789c90112075c0e289e5034e410c82093731e95091629880f90082141c50282fb0a2507e60208507140a112c0fc8ab0821310dc40c40f9848a042407c861100820b0c283867d180d0b0e02080692e7e303c1618eb68577126c246871b0e3e1a12122c44b0211087e0348499091a161c2d5420d94160a9c53b41d3941a0a9c53c40f981f204220dfc2651c41042630880410a26141c50140f988a603e4084860b0e4207dc52741098c6203e2083c0950f2639c47398f8c81f301040348453089e141c23e8065132e182c38f872113f603044f940418082025408381d301f22024403810881f30104229844f01f246b411089f705f603e40208107150e02541db8107150e03e4110804108a6113c8d689f7070625fc520832f142e2a241c986ff03a62a2c3a4806905a202543e781bf0e7a24fc4938cd10ef60d9c29c41d3820e010407c806905a202543fc87f10fee0dd4031823a820f0104229844f01f246b41108107012a01a42288e2308e6018c10687f90fe21fdc3f589f70a720e0c38f897f22d6074c1e59096841b010403480f905a2113c22991ad0936124c106834d043e0f5c365421f843e0254020820d0ffa126c24c8087089e041c2398e7f0e7e49743b2880901f21234346824507524a92122c44f1cfe114c8d68221048a256484b4245943e18ac55f8a4b0712271a10fcc43041b03e4020822108a6113c8d689f700d2388c03182d10762025207cc0f9043e0834122863b18722af2122c3c31411087e22780950082083417e8b4f0d7e112a106c041012a1f3c22789f9150e30e431b8a831502322c5ee8b4f145a2a2c34886bf07ce106c0ee8a89148253a410f895c81f3010404a8809048a201c08480950082201c12287fd0e5e041c043849b0932123400b801d0926113c711847300e21cfc07e80f90a4a146492e94010b6e1d9485690af0aca0aec08a83f50325041e0208087012a01a424d8499091a005c00e844f1d0e0eec1f9850b17ba041c3fe8809100e042471180710e7e149492e94010eca42dc2b283af2209041e020850b17ba322c1f983ad07be199c3658691077641d422780950f9e12642468453002e00740838e2305fa01c420d81dd22ba03f4a009043216e05141068a0913e6283450589f12ac61d2449e91c329e90836034863b139a28dc2d5820c820f01042858bdd19160fcc1ef8667075a41d44fc8a87145a18dc1538a8114ce106c59681068a170f7c33383f30a16112c646450b87e60eb402083df0cce1b2c743844f010e025424d8017003a124c4048245100e042435e8e2300e21d0c07c8e3687e70eb402083df0cce1b2c1dd8e87010e025424d849908a6124c2278221235a0e0c4fb87fd048a1af439f8fe724b90f7e1dd8e87089e42ac0208087012a01a422980510d7e19f47c690bd0c3e18545418ab1157e388c17e86390e0e20241228807140a29c436a8aa500c626a419981b311760dbc1c492a514950eee1d69075089e42ac020809508a60eec02886bf217a187c30a8a8314360f7c502863b05522af44048a7087bf113c855809500820eec02886bf217a1854229861f00d22a0c711806313523a1c0438f8d091a126c346860b0e3e1c8454883c58182292a1ddc3ad20ea199c225860317d10eb622790ab0082025422986c30d8a0f1485e861f00a218543018ab087171cfc92e437382d244aa184c14704d2021210aca09146e08361538a74838f192463c867081b749347f74041950a0e2c2858041150a0254034849b0932005c00e8021089e1cbc39f87430a5614443f987ff24ba388c1fd8a110eca01c41dd820d042a1e841f988568083036c04a83730a16071c020873f24ba0eb43dc83091029) (ReplayFast.packedGroup 6 0x234c8e69123222606b483643dd80720f7219ccfa51f523e847d683391f550f7e1d29052866b3e8c820894b11aa234c43d9123224e0a0467a81ef206e095c19a43dd9af240fa1ebcfa32082252c4699123078b444c82543c39e46234a1dbc655076d0eee3bb967a876f1afc3a043b1a0560eb681a97e31f3d0e96b2f825f18f10e867d48dc320c90e3e013816d27990e2e59c87730ba22e8a1c4c3f9236e0a821c1c76304a10dd612b903686cf4d04984434390f6473419fc25f042b180c11482148673597c48f891306710cee29e85c50add0ce630a847304524cb219ac2292cc90c563cf8cf4860b196c70942ff84ee15da17ec597099d0bee09b8dde843f520410f42eb81664c82174c49d24750b9e47384f285cb1534a5042cd881a0ac2161c27527750b066bc904a857720cca5d42a782a64ada122c7770ce648fcb454223805a12c4111421f96863e9210ac677040e0e2415842118dc6157a106d681081a4892105c257162107f63bf936e83f720dc46a8b7a83f30b94173881a83bb1c8c19f82fe83a7060425d813d27c1071638f84d483671ddc97641ad8c0659d20d4d4892ffd068ea3b867883332f34ae3419790020d2438883eb042105564a9894d1282470c39e83030f65041e00b92a92fa61f22080c475226103e63019745129503362558703129502e6097936b2601025625b8b7928aa449c0bd92cc811f4ad440c40218ae66054a5e80d3004101a602184c108f611a2032c3e722ad01061b18159004757fc129402187ca4b3200ed3a70499005e04a8041011e005c3fe85211886008a00bc01d0dfa008433389b1002d008e00e8023156e1c3454b4023803a1c243838a8e8043007437e808f0e5e010404a8b6524ba008455989b10efe148456287091525008600e808f00821c342908a92803b023c04a8021003a20043fe8a72803b00840478041012a01a424d8499091a113c0118065019a202c3fa8a110a42161c0fd80b903aa16ac34583ed003a10b4858934d219d03360108a7700ca023c3978041012a1264246845308a2113c29085270e7e14542c38a6914da205453584d10ac645ac39684e7215a3a2c7448a5511be49743a68827059a184c30f8a7080cb023c020809509321234249852710121fc45368a770a4214542c38a69132216dc2b190c08047023c296804080430084047852f008201a424d8023019a019c03240cd811e02543f487fd07f61004380808f0e2214bc397809513621dfc083868302aa0b02010c02101ca023a00bc04100d2301400b870080cb1cdc1294021811e010403480210a0e148406680f90596019462340cd811e025424d84990fe2021c397873f240e4972032c041011e01a4290841d00ca141c22980f9019a1844a7c8c8f054e071207cc08f188607f2066c041011e1484034841d00ca141c0cc8c510c5a2afc5258389032d008604780410a4214b4221401d802e00740108041011e1b7c4d88069089e1484296870100ce3c1477d89ab152618541e24021812a126c24997ca803b023c3978041012a01a439f89b124ba37bc0338700802f023c397809508a6005c00e8021089e0fec9fc861f062a1ed41c5408f8082068c08080cd012a06a4408844f01f2123424d808f0d0a146c3998b4f0f6a14a44ff8442835303e4047809508a6113c35f861e834703e408080cd012a20645ee881281f3040406680f9008202543e78069089e2af455f8a710dfe0cd40d18aa508fa1cf40258065128a26a441181b30eb225844f289b91539068e07c8abd019a29c419a8101157e1bfc0478667008202543e780690a5226a40d187f70a36179c560873d15221d2449f80bf124e2724060877b14960e341a18a1a834703e455e80cd14e20cd40808abf0dfe023c33380950f9e126c246868513ba204439e893f124e068c4ff87470ec2267c3bd41a381f2010429489a91496030428d8a908203033404780f9020e040453881a305d20bac525837114bd068e07c810103462a9404780950f1612642498f8d189e1cd490e8ac1153a165474a41a381f2040404a88031575040604780950202262a066c08f012a113c06688050202068c28f917918e5068e04a80cd100a03e455d40cd811e010404a80690a6a068c3fc80cd1d6e304a066c1a3091a126c04780950ff2033434587fb0e6201040348453002e0074010844f0c3e4fe43da831f062a0c3492e82bb0352108c05c41a980d2075410f41a3808201a422783a1011e0254229844f0346187c35f83fa8347068c047866701f202543e78069157a2afc56089a914961bfc3a4833b017a24fc4e4892703aa1dec3bc836f07261584bb68a1a8347113c04785350cce03e404a87cf00d2114c19e80cd0d7e203430f8abd157e2b044d48aa50dfe1d2419d893d127e470c49387c70ef627941b783ef03961102066c33d0936123434583b51445023e020809500d212642468453089e14c40d6847d17ba0194066808f05f607748ae9401034620340d4821f0171068e2988041035a023c229915d03ba0bec07c80690a0e113c23e80950c3e1b0c0e280650d222f7464587cf03f20fdc1d29563127a03048e189af03a62662047c0cd0a620104034844f035a11f404a84530c3e1b0c0328733010e023c0d183e30da602e20d1c531035a1ccc0478c8b0936008c9338154811f03e429880410a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1456080894b11aa216c22684ab0a26191c09c80fb0a86129433388db104223c422a822926f2036c2e997e92c72208c2b784e309ca09f43b3868d1c5617fcb4185150c8124ceace8927015d14563098514820308ec56a8ee3129604e422a847d11ae20b41148101162e30740448cdb04ae3be40b180ae924f058cbb9491d95aa3b8a1e1c3c32975244e13a8cf5049e00543cf93cd03ae058caa4490b88fa2c5a160c0390581241e75992f291d302849bb48e380a211f467c48cf8b961b4a45dd1f50b9a236c26748b9a5963c1245bc2750cb61e7c70948b582ae49da455d12303de341489348a184ca2cca435d2bd1da5215ea408ed490a75204768483384b637a2412c0671a05208e46d91f5103f08a4a988fbe90373ecc56a8ed4901b0a5cbfd910d0d69202e0ba822f0ae9201e1149530900b52047784803889639b2400d48311a6448c73094d52faa2de40bd8935051a221c47447ff876e141c3d147fb95aa3bfa3fad5db29751fc601980ed0fe24b723f9c5592e011fc694393ec8fd751bc77147b5a49a1ed23e3c0391aba3c122dac5b51dc51ee63bb8f8b0c3d1ed683e946b21411ec625290c28f5f0c8c18e8193243d1e862a987a08f4f196c139970e8f4305844b2478f8aa6110a3bdc65526d91de605192c48ecb3fcc9fe90788ec7128c2a684428ebf501c7714757afee06e23a6cfcd27fa3e523a4c4a30cc210b239bc2550aee06fa397c3010e4f099417b814318511c3601c866709460a8c12d97c52196556c2a685db21420bdc20581430e1a403c98080b31086213c45680cb073e1384a0f470d8946057c7e1858d09d60c046248c41100a1b32383c2710b150dce25183728e07009cb4c47018f2236a4b0546d5909e373a2b1c56320fe103c83746d3988a485a355c7972fb519d61328777029619d234ac44121391a163bb85d3264a235447891cd260519a6a0c96e08c63028c318463ba49a3efa318c27702ba2cba23ac4c3084614c2115d24d2139068675e88d32246449c45f91a7041e1cac23a84ab29fa235c41688d511e2521c0bc817b00725f5403c85d3089a383c9ee81f9045606849ff462f84ca597230fc77724691816395872d08b516d69268ef88b57544c12745a7898619a490e4589a2260a2457c4567898610bc2984565894a196c89d456388165ec229ad771201514c6261821b22720ec2297d40b083d14ae1a983632bb23cf2294c25705ee1dcc1cf45219fa25fa4893900f0502493413a93cd21425fc4095840b04ae0d4cb1f451fa49a3b8a28ac8f10266150c28988cf0add144e03d947081b7036c820450b84f21a1a283c4c308450ba6174920e89ab09bc9dd449f8986252224dcaf125f22b821b2c36504a112661408611301d0c1e0b98281261d005e00b83068927005c5f2448d802e3aba06fc01701bd117e00b8df688af005c9ef4453802e169a228c0172739113e00b94108887005c91e4441802e4f6a217c0170ead10b600b94ca8847005ca17441d802e44ca1fbc017227d0ec600b849e804b005c01240db81b6532421140dba092036c20e84231f460fdc82586c10caa58342399045095631748228aef0b8a0ec21d6d06b20cd036e06d842308e612ac81482590759108e06d8f4a883b036c7a5903704c63e8c20dc4732d8d0feea95973a87ef5f8c7d143ef8caa0a5c00e43d7802e37aa1d8d047076e41321d6d4731e950e863619146843f196c93e41dfa5be1b7c377935681b7036c0ef821f0946508c77441dfa082005c06d84a303be0fbc962812b2a723fbc1d08fa300721984a65904701660b021d0c0db0946077c1f792c502d20f5c1d642c1aa9a4dea06dd0410582077c1f7802701b63e8c2268039074209dc5978091025605742488fef208a150c059829726410e860ef83ef004e036ca1a9045206e0fdc82443358d865472160cfa3208200e416041adaeb6530206dd041066a0e841f781ad01b60ec20d6c3fb035a0ec21fdc3ef004e077c9bb43f78eee09941f9c94b0c0659ea0efc1df01460fbe10f8ee883bf077c81443c5ac4a359c3c091a30b11077e1e280af004e556c0ef43ed851253520efc1df20810fa63b885cb123a19da1f1cf230b963e6a1ccc5cb1cd2488c26641df802e0f1425180af07ae3e8c1f1903703be412433094cb07d211cc17b855302be394c01c84ab0946132ca6a88d511a60a048e688ad117e228ca9283530c220e6482686010bce465c9e443e9a08e3fbc0c0857287c702bc01380171bd6411c81b825704ea4eecaab8447209a3fbc0ca840d0302328a1ebd0371f460f5c82481df07bf39348258c792fde506a1ebcfa3004e09d49e69557094609d432d812b206e3fbc01c8079089a412c889828901660bdc421954f001e213c82381ef019615342ed92df231d0f1619a83c520563e7c817844d095600e41eb83b0878b0cd405783c501b50f760068485265d0f5e3308271249a4c8c7f743c5a0820e8692690451f4609c41d08fee81b70f5c8228fa320820f142a180da878b01e41e28843209216b482543d7804e5dcc0ae8fef04fa0f5c82290411f460e8623984ab09962354469885b2246449c14095d906730d4c94a4335a0520cd48228fa3208240dc82484730eee077c25884cb11aa4734bf78676835b0ce40d68e5520aa40e41ef9050835b0ce41d083dd08e6077cb0884cb11aa) (ReplayFast.packedGroup 6 0x284a5e80cd11a6122c140861122464a0435e94550da21fe43fb96be812f01ac0ab93cd002a565467a406b81de080404b806b09463e4c10f82e708aa51bc06d40efa90200e40888201012e01ac22a853501b65f544a58d790ae6235446994d5302a03341f28179109e21ec30b80c98e5a448c01c8079089a180c0fc828d012a221407782f5045a239c1018009126a0322088c45505fa036c10f8201022250c480741118402403422a8111046e01aa17ec11125b201aa173c1652281044610080971f26087c04b82011ff601ac22a811101b603b4b8b8ff928620f5c7fe4111812e08047fd806b05ce3fe4af0811085cf087c255822f257a15d4414882d117e235c17e8de0843f087c173925100d50b9e1008ee2846f196c13d86c126623a6c111c5fb1019087e04b8ff304030804a378222840301ac251823705ce08040b487791da9080617382370446080403584a32846252c46b882d11aa21ec8e6844d04da21ac059812d04ca180c88b941b2e92121c76f8005043d0b9e04b82230402564c11b807b00d612ac4a588d511b6234c49588bf09a23ef43248d790b5a5e9c30a93b5007a00ec2a4869707ce0a2c173888489a3128c330842d1f7108de5e2822380d6128c22a80db02ca450403580970446115406d92c710a5088e04b8237044652dc83e42238d2208dc04b8e631cbe088a201c65d232508de035845501b64b1c04b8ef0840301ac2518237284601ac10084030a5e04b4059807b0ac212ac2268edd00664b743f893fd105620a4427885b117e07e4ad594fd234e1c3c39684d10c26139c46f8ce9104e429c2a5452f825a02cc9809429058221148918f1b1186234cab78de12d363c7c27782e51e41100e11b827b0d1e080403584030a5e1a3c13d84030b5650c47e845ab8d1e09ec2018ed48a5f1a3c03583d70e9a3b52201c12d01664c04a1482c1108a448c46188d32ade5a6c78283d727763c7211bc09720f6080404b8237004e01acb4c906f026202cc7d993010582211483c88c307ae55bc83e42378402025c83d809700d63bc4a18876507ae41f2100c06b08aa036c0b292c708fa08040528403026e2b92100c06b258e025c4298097040241bc059852f20f5080611b813701660b04100452f80d6556c00a8271258e025c32d95e120f23bc412883531be9100e9259497213d08de04b8fb284030dbc04b907b022301ac0b280970946196c13a93cd20f2005496f91d6812f14bc22a84ab012e132c46d91f511aa21ec8e6866701b601ac10084ab0996236c41091f511aa21ec42d91cd0ac202cc096825b0c0608a488b83f32a62081c32282b1090e193438587df080608dc088409795aa025c806852f08aa036c0358f950072511cbea900b07ae403a04bc52f00d616ac22a80db1daa3f3c013955b04ea196c7df822904ae0bdca98888d10f6025c93881fe8b5714bc22a8bc501b514be03592c70a5e247229ad2c71dc514be56a806b258e3b5425584cb11a622fc891803907da51546f0937b02e613bc45c8f008a2b04dc16044998546115411d822911c50f8632d8e9b06090eae344868d0f261b3a0efc507167902ee26184430cc20e0a035c0bb08aa402403580db1296234c89193011f9501ae05d81df07560f84013953b21360284136942309220bdc1328b2525ae54ac180806b0dbe006c9a743e1817640240ef83ab0142009c05994d7213604dc7e584ab20ee132c46988bf0cce402401c83ed05825354a9290c5093243021d5c0a1004e4ddc86141df8176520477f41019bf603eea1a801504f6196c0ef947e8177040405d82a3095611541f080db00c2520c4699123117e03ec8068e3f1c761fac0518f95224e5494ab782810c2e403c136958b252a02540b6844b07560bd43018b5081f712aca4188d510b623c42e9844d0a865fa4289963901f615bc3a587091f9e38aca8a95d909c6187c325852e87c3040405d80a50a2a403413694811dc652e41f08ffe8a2b02ec08080a50a2a009ca9d844b04da508c24885351f9e279c4508fbe8a6b252ca5e88d50502216c2d54515827202cc2a180a5089a115423e844b15ca2dcc0b18493006652dc136821f1656433c13290a08927180c78143e184ca1ddc17b8b2525f22cea10fc2970cc24c82080c0bb02021a3c22a8ee327ae036c0528dfb1ffe0bdc23e8b4d045e54ac58b410181761a3c25584550202036ca4197e911ae20b495e8ed4820309ec25280a5286a37ec00a821e817702ec7f980bb020202cc03d844d20f6252c0d688d520fa216c33095d91f660d4c01c849329a9040605d8455100a009c47480db2fd23eca05dc94b11aa236c8e6887b23ea02ec08083e10403403412d8603042a08a488b82011ffe0ab4323853488b7174c06d43e19296235442d95152bb20f8422684ab0a261d4c1a98647027203ec059807b11a622fc46d91f510f6473447884550452145432080db0ba658e4a03953109c613941ab88a51152239c853845b0e56184c36d4641804e0284a6b88331f9e08547df4535850207bcbf54515929623542268039297a124e00782812d7502ee08084a51296237443b88d3117e236c8fa88d50956113422a851504524de406d80610ba654c47ff8f9500f200e4a2394bd2a4a5f5429a900f0502196c30883b7098633d4acf86b70d7a124c80881ef0a764c9c00780bb1a11)) (q (ReplayFast.packedGroup 6 0x11ccad6907d0a9641dc41a8837224622fc46a94551bc25a04a5d817309de41fc90d907883f30cb4a3a826304aa106c15184731c06152422a82f308220fbc04ac0db08e600e4bea8e0300ee12ac226894b297a605406688d3041e1cb4309912303f202545bc830309a50fbe25082552432428436094d326be1e5c1f742f388aa0bcc867909f2b66486480693e501b50cb6a3a8263083611cc70185491f9e3f44360832c8823128477c84111e09134e14688851106239c27986d709a6232c44d441b88e6380c22a85ab0836036c9f2947504b2098c8378535a0f61e847f9441b8b5600e42398e030956106c12c826320de41ec29a87a12bc25e8c9f045aba8ea09647d9454988e61154a6088d5106e15248f380da8a9311cca6088d5106e01fca5b97e31c064e1469085490b2b4afc7e5454ba70a4afc83b45498a6a3efc90c8ed48a6b41bc2f4907b2a964982297c7b70efe5ac2065c0b3026e032a07bc0f7031e5512290c4c32fb91456a2a937b02e65a5c79e44e781661452268d30b0d6d126e1109123294a0b5a20fd60d21410cb6b868fbe85e712ac781826728e5031617980c4858302cc16040f3aa5257da067c1492bdd031e059813911e2213c42d8571018e032ca8a95d9065a033c07982f72362107a20cc419106912661eb8f6e8833130c01c9123117e026ca2a828102e61adc98692ca860f05cc90a8f3c85fb172c74b42378caa31aa0e8c25901df174474b40c98a86074405983532e4d025e01c9123117e026c183945480d7025c064823708aa03bc06d847309461de403588570aa6128c3bc82fd08322114a2a81730246004ca124419905a230c0418ba11e0910463ce902485fb128c17ad801284908de04b815f08e601aa077c0c925aa025a064c47301923ecc04b806b02be03bc01393cd012e01ac0af80ef004e3aac12a80c9046d0b9e0a1909e846f3f3c4a588d511b6473443d91f5042a18ea077c8570193025c035815f01925ef422a809700d6032411b809700d6057c06497bd01de025c035815f0192115417380db015e2c1c837847d02862b92173c0c900d6025c251845701de057c01c8553095611549db907f047611f417388d3224622fc04c809b2a4a05cc1408611024604948f591770d6a19fc33e858d0b1e147464642e7899e0b862e5907881df025c035815f01925ef4077809700d6057c064855308aa08ec23e8229162e33e405793b70d9d08de0af84a304ea087c0af855304ea117c8f59527098903be04b806b02be0324bde80c900d6025c01c84ab02be128c13a80ef043f02bc04940ef82be154c9db92c70946115c13a91eb0f5205cc04c8845224620b446980ef0c4e485c78040efa42e3c1a064c097043e115496380db019241ec01c806b288e5f5486780970946110486440c9812e087c963845501b600e42b9894b1af252f4bea83e502f223544699815019a213c43d86170192025c035815f043e4b1c22a894b11b647d446a887b239a036c01c97d51af2009c7558255094603bc386421f84761154a40847d0896124c6f38ef08403230c2ca8de0812f11cc04b41118a7a17145d1948c812f025c0888fca834356048604111812e01ac25584550222068406d85d32906235446b882d257a3b54347863113ce3f3c33a8fbe8343044404b806b02ae4f2c7e7806b014a055c31d826502a22b3a088c09700d6115440d80270222036c255948311b647d40358fb3045203e4a988fcf03b63efa088c1572f1a028422589e715d6054431d40f98c06174c4a588db104247d446a887b239a096c1149337028a0fcc88b80f90562081c32295870eea1dac325872b08220b8427196570e79025e22a809701b604440d090c30402087c34790c528623bfa10fd077288e4312100c455012e044406d81a1007201ac3d890c308ae5f5486041a1807235e410081a10f8e1a3c86741a1840212aca4188d3117e54943089123224e0a0446d890300725f5403581a1043e129422b868f1e01087e2e980511e06432435a86310f561eec84f973121a10806255948311a6448c46a88ad007235e410087c7219e009c290907c840312aca4188d3117e54943089123224e0a0446d91f500725f540358201094a115c83c82292a6208aa100d80f2191044622a809701b600e44a585732faa35e446a88d329aa6054066817b02f2213c43d82810c22185c10f90c521820444100421f8072033430b894b11aa21ec427857302f205ecc0a94d511a635e4bea81110ba600e4066861129aa0a044a588d5239a23c46bc97d500d612ac30187b904561ed4100c667301d044615180c881df08549268694812f00e404b806b02ae02949e5844b1af2033407793352b163c12077c94b11ae20b422a804b08fa45245b94097a90203bc04b894b11b647d446a887b239a00e46bc806b0222096c10a924d2141044601c8097019a1844a6a82810ae605cc4a588d30cce01ac0ab81110ff65c24050848b09224a0435e86d10ff21fdc0f441118072033430b98150e5a252c46d91f511aa21ec8e694d50ae60f94069819f0956096c1148603042a0ac4103933b06521064170860e81df025c83b806b02ae4934837877705ee054477880a10935025e5a18097007201ac08880ef1af23bda088c06b288e433cbc68f0481df5e3483d40978cc2025c83d806b02ae00e424c894b2e12) (q (ReplayFast.packedGroup 6 0x8a416690bf076e42e429e958309e2165c87f91750e1200ea02cc655000209cc9c288352246448489382812fe238941a99007027a4bd202bc00108aa11f4055839a804b0854151800108aa0f9401383c7094a1954208827515a215949bb93cd29a657ac38c860b2bc600743d186e90be617dc9a78017023238dc012874300ae01646854411894a195413e97730d12534c1d988ea878f000485b82150546000422a83c707cb11f4711823b047a0f9484c83f384ea095c66d43e58546000411e84551c4611f411d8b17015e249c00a8cf50502449c422882d25223bf21e3c6bf042a00e425b8001004e42fc9bb80a120860f1c84c825706510f1e0ed9771200d0e6e11d823d162d0d2eaf5832e868b0f1cb55432f8dea157c371860a865b1d543f687a2865308a40a882cd081a495429442eb8a860baa174c0011ed5084621782110f450b3e1a282ce851b08a4837428ba132158cb39902c847b08bc1148ef2845b08c45af421580023f220f4c659234506160f4834b03d905562f281de81f3127404b40d38ee20e6a066c4a12b89031e25086bf0ef502562e296d480d7178ca8b40658d7e2c7a000d481000100ee3b686528043196c01e400180d6000404a8ec480030194000809508e601ac25580210caa031c06686c10076132424f8f6e8077000401d809508e601ac2e880d2819b000432a803900760254239806b01f25a042e894bd019a235446d8f6f1eb20a04308885b1206130c35e87ab08563d8c139852b252903e604a847300d6034e7b783b71ee9031e01d8065004200e4000809508e601ac22a85c529765f5446d88d301b6240c89188bf28aa4dec6f081730b3e3cf4181803b00020254239806b1eb208a47338f6308563dd435f85ed1b3a20945c9403d84e6389201dc001012a01ac01d8ec90cce2d942398455007a00e40638ecd03f23b0411d80ab04522c7c1eb86bf1d963b3cbea85cb01b617a458d40c7afc600f604a806b1d7e00ee0328001012a01ac22a803b007a036c7b6803908e65f5404a806b093100f61968039012a11cc0358455007a036cbea84991ed900f603580951eb23db404a806b093203f42f4822900720254239806b007a3dd42e584cf11b6234c8fa912328aa4dec28a81731e7a10047338c3f056100f62f484a10d7e1e443bd80291fee16342ff8f630256056c2b48f3d1e4621e201dc065004300e404a806b1af23dca000c001012a01ac7b840018c0600044a588d511a622fc46d882110f60254239806b01f200ec01e806500725354c0a952505021cb430b8155018e37740108661064e08b4322832f0e76081c767825504ca1b0c1268ec3047a5bea063c00100ca031c01c847329aa03e4301894b11aa00f446988bf2a4a185c2b983e5051a22144738941302a034c39680792246236c410887b11e212ac22685d32e0e200427986d90a7e0084463856b045a1dbc33586452ac6081a063c0010076019401c847329aa03e4301894b11aa00f446988bf2a4a185c2b983e5051a2224436888511ce6054069845501b6085427990a7030a14fc06342158ae605cc98a98150ae6167c2e284731296234c45f95250c2e1cb446d8903012a01ac7088f7500421dbc39d87e482ab000430180f9007a02540358f7280cb02540358f2a807b252c46988bf11b624ac46a91cd08e612ac30a80830c9235e403296db2dee5e9c34b803d0ed60f9c3d9892f051500ee00080f90c06252c46988bf11b6208404a847300d600ec7048e0b1ec219847938079007215cca6a98152a4a0f9414086110c26185c14696a10042221c7af822d0fea13c4322864d0e72233207cc94b11b620848fa88d510f6473430184730452096c07c82150c8a0ab41f98e75056100ee04a806b2e863824705803a800302540358f710652025403580011ee63db4301894b11a622fc46d882105460254239806b02aa3caca5e98150ae65494140872d01a605cc1f28617051a221447384f30db2008411686450e763dbc1748f7482ab02540358f2b012a01ac22a8039302a5f142b980db0b2e3b142f480a72f1100064a588db104224ac46a91cd11a6180c23984ab0c2a19246bc941b2db618f403286970002099437f874f0fa205543be40659296234c45f88db125611cc25586150c9235e49da86970b36000201dc6031296234c45f88db104224ac23984ab0c2a020c3248d792d065e9c34b803d007608b40324329812a01ac7ac809500d63dc411484731296180c12d83f311aa236c8e6887b23ea208410a8671040e0ac4322864d0e0a0ca43ef953e83f3128432a86c1052e09bc9c9957d204a4eec38c85fb03ea07e2196c4550607029c196420f8bda164204ad481012907e614b97fb0ace5ff204ac4ab08e656b42a4845506060254107854903f23c142398e0308aa3c0c360829704de51d49c482630bf63be48a386b52e22130caf295d683f30c0c107854908aa03f405381f908220cb401c84731c0612ac0288661083643242f187410a4243444699680883717140e991d5201a098cad9909e882311cc1f790cb0bc651d413190a108665b140f5900f02e6150c4e943efa98652ea0fcc20f014e07e42398e030a92115486190c5065b1b0414b826f25725fec16d85fb084e10fc8a386b509861d843e4430383f2252c46a88370b290bce0b995bc841f07e42a485ab0956) (ReplayFast.packedGroup 6 0x2d9417984a106720f8c02c82f31766199c5b2804308f61f048f7850109f607f4795813505320dec042883d23ea0dec7df8fb309923f4a14cc47b008647bc27d87c10a0207f426090630bd2128432a86c1245208d486b8299084e1e6c94b43e380b20bcc250866716ca0f8c19cc167098217a423d87c120c6464a089c33902250f8e02c82f3176613042b5832928960f8c61f8359010220f48fa88351d2e15cc83c909d099243322b9cf2320790f8e61f8f751ede0d647b18f3d1eb23c8c114888b05990ca601483f685e7199c5b2805900860bcc2b9832907c6512c23d87c123de140427d81fd1f963f347e9854b095a4744ad84591827a21cca15432985e615cc3338b6500b2010c1f1944b08f61f048f7850109f607f419490772182431c12c82fc86530ca42a582590b1f20dcafb90788ae70bcc3338b6500b21304021944b08f61f048f7850109f607f42b98fcb1f7e3f347e982630b8a14f43b991448ae7152461f8081107a47d41949077213613248634329810220dc46a8e97291a174486642f38cce2d9402c80430652512c23d87c123de13bc28084fb03fa0bcc7958f6d1eea3cf47b7854303022bfa179d44b02b23db47ba8f6f0a7a0bcc57f43298ad6199c5b28059008611ec3e091ef0a0213ec19481fd8982418c30e86bf0bda480c0fe878686533d647b68c3f1ec60ca47ba456b80b214a626086550d82086c053866716ca010c29445498d8209bcbfd917724850f8e053843307c514a6977847b002a48a48f782350a020a649c443e38d820a5c13782da86073c8c80240c789620f8a02cc009215614a400483031ed2199c5b286551f8e39fc83984b104b24e1411492092b5a20f414091f510fe016484b82cd0ad2031c85a4529801242ac004830309e73da432a8fc7215a41cc0e88259241242d41408e970d7e37fc2e290ae85370a6c21382da89e303f4a86409591aa23c404a449f8caa130c37983b0872b0604a8a43678dba5d02102c1ff0c6e08121b2c27306c90d06059856910ba24e2174c7d919290b3e2528275059e055c04942cf894a22da01dc151081a1dcc929950f0a51002601d82a3079211540fc8008846f173cb0e4215896e00e411b4201827e3d0201dc03b0011046625083010e461e5c2c7403b8076085202bc0272d32426432a84a1085a4b1c13a8fa71f3206547ef93bb02ee095c278403b86ce000422a803b1eb6015c100827502be128404982e9015d015e000803b0caa12841b38f5b085a422c01c8ff526f6210c422885b105a04649639407205900ee1b3800108aa00ec167823b047a015c17480af093d0ba60af823d0476154c25086550bd253ccaa584eb11da388c84c830119ce30741c8856a859f0ba4100c027300900ee2508655085a0004167823d047608040ca80af15ea0f0401d4201859e00e403c8367000211341008f0f20363e0495e80b3105620a4455800e8403115416785e9000208f411d84a106ce195427985491c4611f460e8cf30ae609549dd8eab002a0e543ce8e9b2e1e37f42c695eb09d6125430585f30402338435e82a5068233b2100c039096e0a04bd0809b19fe0804422439584aa42641ca92df19f915ce22a80010a9208f411d856b84ea388c23e8cda8a9300047638f41257a210469242cf894219542168367000215240ca82cf20363e0482c802702ea5a6484c825709a50b3e00083670a92065432a83c10ad609549dd825721323a6c2c58f4d015a3e1c114841515ea0b3c57d456b80020d9c2a483c1032a15ac38180ad04e62bda2b5c00106ce15241e081951ed6134e01384d3279915269638f6a8a7f09f474d4515894209d49e6801507c113ce09581651d8e377c7a044f18516111c57d8ca304ea02b2269c275004e4ddc9dd91bd0516328a1e0c17d0781132611482cc86cf13241b38009000242e47e484d30f42401c160c1350581134e114825921320534042883d23ea21fc1668569217e031e2ff80c689930f5c004449f9c46242a24dd14b0599015e22a8e2300ad106e82193eb2171104667a801527990f9620a85d503710e6e0ac89648013002400090b68233000408c403b896e0004787901b20b211dc405400988aa0f94711839b00120854000803b082242640a997e71df9104622a8e230d82000413c84331dfa053c95f8053093620d201dc00100750f961cd8009042a1154181807d007212dc00083e52db205c482192bf10ce4f949f088352172401c0b991232456449c00f938a87cb000482193e5076f56cc803439b8012085422a839b1c4600041db83e51ed612949e580a501f7055c07d43e5807200047b584a504f64d7c81287190ffe3bf482197d121710ede17483b7078f058c9e543b785d2129401c84b700023bf48219771045e401c9aa845721710e6e000868f1ed500260048367800241d211bc17506cd046695e8ef28077410c9ec8efc804b17fc2b44009800242dc10a82a3004a0ba401c86550002115401d8e2308ee3a0c7428e8704b208a49c2883d106a20e48fa887f22462144893945505020a0c02c909902a60b3485f823721724fac17b81ff00120314158405988e209ccacf824d03de006c00a85fb03e6446ca0c86350c5601c49ba8d3a8077085401282e9096e01e433386910002016484c825d02a6021441e883523ea448c45f94551bc2549430286131d02)))) (q (q (ReplayFast.packedGroup 6 0x1eec9a580b11c7230f44074529895a526226ac4fb0a0207f2264c13d0a8647b21f2c3e5089f2d0c79543e580ae3b12194c4b1224623ec7148e6e85e711e4ad642c3a70a474491842bb857649d20d0c057034200245a18fc68343002477d410d845e383a033c02d00b32db423c82ba80af0bcc03381a117660b0c347805900ae3eda02cc05905e6019c0d08bb3021a0b0c1eb8329032a5df42a780272d324264bc7868f0942130432a817508f61f048318451256209d49dd868d088e158c39082f719550ca61eb8195004e5a6484c868f1f323fd480d825706510ece26084d50a910b0e0d083b307ae0b0a1d9c10d05e606845d98067200e04bc7b542c385e606845d9806709823f248038f6b21723c8c41a808504aa09649dd854920e90686086806705e619540d084a50d1e2f0c83a8fc9216e14ec11483b3200e05d409982c32132519485f931d10b20f92161c2c3026605d425d85c9019e59121d9c68f20ea129414d8457213242e40a58257081605f42e481b928d221d20d0c06705e6130485b810d1ed63f24a4d81a10587512c85c41a1906a11ecabd410d80ce016482140cf90e221bc42d91232a5d019e17980cf004e1a3c02c8067021a2eccb4c83d71f2a3efc7e68fa31f66095c2e6817704524964b369278821b009c34784a500863e8c7e58fb3045204347ca82c31f7e09f40d042c38ba654c444892472c8a0836a258fcc821b1a3c7d984a50536115c7df8fcd2a62488ca46406785e6195406784a51786009c347805900ce2eccb4c83d70aa206541068655094a2f0c1eb80272d322ecc29d868f0086043423891ef09de0b0c1d98175089e4274205825704ea4ddc9e693bb237a328a227c4b10a510ece805844f071e23ec44542c3896241e42948ff2821b19542528bc307ae009cb4c8bb3096214ec16183b302ea132446a88d310b6448ca4280032fee0432264d69b099e1734866847b0d7e331a1d9d00b1176113a161c3d7004e5a645d9868f20f241bc7f9813109925a6c161907e841b12c48149037208e08a412b83c128da0a0413a934f2fe232740f991af253d019e17980cf094a009c021806704fa0a6c0d0d773289619545e184c106964e84346842f0766157c26d846f0d4e5fc2033c05905e6033c0338655094a2f0c29d868f008608345c2944b0341113e4038ffe8343068423891ef09de113c8058bd7218106860d084c920165fa486044c991ba21dc469817d0b9a3c8c0dc8fff08163fca106c05905e6033c03384b10caa12945e1853b0d1e010c22b820d08e247bc277844f213a430483c82292a62488c992444f89620e3c48088ff23ea23642279325100e426a227d48d20ed0836067868f00b20bcc03384a508ae068446988fb11b647d432a8bc30a76010c23d91ef09de08341c7c4b102fa17342d041a1aaea0682106d09d100e41e2033d44b004e0834bb9812b28ca019c7f79047018e4132106c38f00cf19542528bc30d1e199c5b284c10536115c2ae855b208a394c8149037208e095c1148067291a11c446d8b6723ea186416686fb209a1e2c13a8f0a80cf1a3c814822904ae009c106904d0d7e09d49bb8d2f00ce337a067c2f30982033c227856b09920bcc0678bb300b23e8c7ca962f1f9915ae2648f2a89a7179c3c344c9819e0f5c17980cf1766134c26484a10caa15ac63784b10b2e05d409793e100fe2f0c00188350a7650fa2cbd00b1fe616562e6857384b23a5a2b5c2f30982033c26484d300b215ac2388b670c32479c260906309622ecc250866716ca20d441d8837248e2354ba78573025e3c8c866879102d658922b9cbb30cce2d947ff900b202205f42e686bf0f22179cb1084010f0d15ae2588bb32b5a15ac63790791fe65ad4ac0456b9766565c690976900fd134e06783d705e6010c269847123de13bc26480cf09622ecc79e8f6f0a53173448244d389920bcc0678bb31e7a564c7b744c9819e0bcc260844f09920bcc0678bb300b23fbc82383c13025132602c8f4a819f0bcca2580cf00b23cac7d18fcb1f9a126e0a485d3095a57ba067c4c905e60164a2580cf21823db410985cd0935033e25885d308f6033c26084d289e7526ca4e883508e255ea269cf6f2af65902264c2f32896016482280591e96411c2e28213093712c4af743e39a8a4b4a19cc2f702863102179c2f306050ca60be84d28607002485542f380123f1c19c805900120c0c14d80272ab60bcc06d430380b20ca419c8009096241cc01393cd025609d406d8229212e095c92c888b23ea236c99290ad07ae555c18190ae86730ca402c8009015a3f1c06d9073067209cc27983d70f423da4857819504b205f457b433981b608a47b49097187e350a179c2f321590ca6360829704de5fec9c485fb03ea451c35a84c32bae4d848bb878b0c150bce2e993f720090a6e01381da80b34de402c42999f9a00ec7df40598caa016426082f30f820a6c2508bb305320ca43ce83390dca021c5b7432986520f8a14cc2a307920a6214dc49b00b2010c23d91ef0a021304831944b05e619547e48f6b1d0642e414d907504b248249e38281007a401a14dc6c1014e09e414d95d289370164021847b23de13ec28087c105e614a484c8f6b1d0641d461f81fd0452152c24d90be87c742647b59007217e41d461f813b081a08a42ee429b8536435a179c0590cce) (q (ReplayFast.packedGroup 6 0x194a3280bb051a00f40329465094a4e3c05d8067288a09f47e985d12462235c4168f17012a1d9c11195fc812b11e47e6822d017e0252033d07900ce3eca111d24d069502ee26094650a91019603280bb0012015c77d4211881a489a05dc03d0cce2d9405d811f00ca015c00482111f825114837411f894a195426183b10a0e1b0413d821b060502ee032803d00ae002405d811f0421025604a94ba842308ec711847d20e6089c1f9411f8012019486d803d023e437c7ea8479045e15d49aa818101b6306c80a411f80ca047c01e827b0d82088c95c411f807a129413d935f204a1b040048065017617fc86d97fb052e4ae417a875b03de17ec0ab91890d6a036c3f785d305ae047c11082f70405047e43f88db2afd02ee8528fc100ce4272032c03d094a01942838457059a130402b865509fa09d405d947f00360054057846f279a178c16181c10b75019601e806501ff12949c7834b094a4e3c26082750aca57f435f821080cb015c16680ff00ca08a4778406580ae0b3407f8ef9007a019408f96151dfe3bc412b8f07081a0ac48fa88db099a52342588eda823f055c252938f0982199c5b286550d7e17b410d82750aca4f347068f0b0e32004408f93830c3238e423586b30a2e1fbc0f3406580ae0b3411d80ff015e0194b0a8ee9088e17bc2b18cee81ff0b3401e84a5271e13043338b6500ae195407f82990a0e09d405d947f076600549e681d70382041eb44849f020e13f4beb8912876702bc0b68092865b06443e185ba8607127c08342c38d624434bf8429981fe00f4252938f09820a6435f8211069609d4afe429981fe00f4252938f06961592083c6892312585a07fc0ff0d7e00f4252938f0ab20b34083828d88f23f2c83b90c1218e00b4467410796863f4c14c8fb281ff00f432a84a5060603fc38c913481ff00f4252938f0982195410d866716ca0c0c16682c30256156402b93830be64674359810707661a0c3f7832d23d2024c00880af1c7211ac180851708e2079c0b9811f01fe427414684ad0aea3efa1d9c4a52ddd0c0e2b2803c8587130432a803d094a4e3c2ac83030d12585c38c876705850c0e13a803c859b00f43338b65059a130432a86c10436129413d938f2c2e10bc34487190f46127c19784a52c2e1a2438c866716ca44f2166c4a505e90b0e32a821b0cce2d949c185f30d6e0a046c2822d9f963f3423c81d3ad1e0cea058c3fd29a100f6058803d060501ae5928b2706e22ca201ec0b11ed6015c01e81d318de08ec058823d20ea096403541d3807a2ecc058909903a60f5c8038fc920ea42e409d81fd90e64e020e9c2c3007b02c401e8f6a80d702ac24c403d80ae01ac11d80b1047a41d485b8259007a02ac58681d3200e04f456e827302dd074e22b8681163d00f605880571dfa41d412c8081107220b441a9123107a47d47418e87047a195485c80ab1f9200b47078d250976106c75d804f08e2401c8f1817301d21874140803d21320b3485f924f008a02d49a8406b81623dac05880571dfa02c4117806b04aa098c84c81d31f9242dc95c95b30036401c09e95f900a5074e7e490b7217200b40e983b680d702c4116822f05460f2436084c11f9242dc0168081106a20e441d882d248e23d4707804f08e203a427e81fd217e01ac803813d0a860eccabb85e309c214dc2b8856d0e2a46ac1a4834d0fc233c21d9d0b720862bbc4c481750af6586c88d90990ece17fc285406b80d603b4821422d8162020441c882d106a448c11782a3079213047e490b9005a383c25d841b013611c4140822d0a9107f648a8045211a186427e86550bc24d2c47287f3243615540fe8192845b195436084c10d6e1864a31861d043617b43de843f09aa524c3c387e90a6d07e60be8147046d02c602b800903f23bec1f280b103f2015c1d9823b07de02ac1168ef104b208a424cc273161908b65d9837b010208b441a43ef80ae02c40fc83d71e010ece16180b0845b3b547718f671df107e611681f90162015c0048479045e3cb4707882d11ae0ecc11d80ab163e0f5c35f8f7b0c4e3df21d9c4f3045b11e41f784ad01622ecc0fc8057076608b424c43b387de0ecc05844999e565fb479e43b38b260eca1f7c1f9093202c20fcc3ef016200242b584ad03f20bcc5a18fb48ad70fbc05880090ad60f5c2cbcfd7288a42122b5c3ef09e702c40fcc66716ca07e21f7c0b105860fbc25682f309932d0c7d943ef88f202c416183d707de47c4a3943ef84b241e2161c3d7076502c602b80b11dfe2d0c7e580b187ca015c05882c3015608ec76a8ef10452074458f86bf1e0d0b0e05883e50342130402b86c107de13242c982c309e611c436084c10cce2d94774826f228e152495c8619003613548f744f38a7a171425886552976475446a88d304c620dc194807f02e604ac09a95bd1df113262648f0108e2245400d93aa89933c0426485d10d82547478344c9a986349a1f7c0b100ae3b52161c4b109e502c61f281a100ae02c40558b4308f20fbc1178057047613241178fb305862c7c2e985d10d7e3eba058c47907ca0fbc5a183e5034202c411784c99f9a11e426085e309fa545c7ca942b099220dc0b988d524360526b408fd2816302c42e98fa281633e8c360847929360524a4e8839106e11fc41688d522ea2db4b40876700563f347e984fd0bc2) (ReplayFast.packedGroup 6 0x46aa0ecc1d503b20df227cc5e109f10fc61f894d081a7097c0694215826608522cbc2a3037d14be362852e8aef1754b9843e189420f822b6c5e70e0112d625a88c48a6f1be429b452d8de214b206fc01301bd15ae02293508acf12fc58a42cf9bf60b3a0e2c73503890e0e24e8382862f12fc18b44ab8956436a1b2c66506c9157e25086aa8abb128c3d841978746065a0e4c1c91349156e25092b08a9301e490045378dd62df2298c5e1281114b637397968a2f00249cb450f8f9e343a18cc3190bf1061e0f081868a1701e44684509990e4e64634450582a645d2279c5e901fa468c29c44dd815a2e4a24fc135093d136e06d904e89ab14b43a1931889a742b40a89096893f3de409c8f3e85c3103417040df89ba037a24ccbad04860b7a06fc0df0a090f9623d84d287af010c23d916c807b00f41eb83e52e5e416223ac3c12e3e3e9a22bc4531f9a411c0ba900a88a70f047d181771f2910be021829908f60d2a19ecdc5067a371a1f9c4c10c3a0fbe831834a807b00f487a905e87cb173c2e3905687af175c83585cb20c10f467a08f7f2f9e3cba1e7d0b70b8e42e21dbc3b7078704d45da43b7876e17442e5918117c50ede58481351e8d0ece57385cd21210df61be8b92875b2e9c5d587d117510e4e6e48dc70faa362a1becbab0fa62ea21bccfc921723c8c803434ba006514c192433d8fa23722181c30316d10cbe949909886072e9c3ec8baa84032ea45d387df16d101ae100806a85c335d46b0837d1b25015e30e8056820f041c84c42cd81023e1a161c18b00ad025604a90be857711bc287846a856f31fc64c8c81192d0a6639a960e851b364431a8d8e84370b8483f420184020de46fc420196920e145ac419dabce06742d9948e821b043484c411f87fa0fe435c410dadda08047bf410788f23be207fc7bb0bca205a05dcdc91b8a1f646c54065984a5aa4648404980ca01243ee8d6306f235da04ac4791e0d019e1c9838d1abd0196200915f0091015eaf3900323dd00f687d83ac8013002401e8065215500f601e80bb00ce19542608057051a0252061c3d1079e0cf48b7409580ae00f405d80670caa0252033c2a30792019a05dc06500ae3bf401e80ff04fa019402b80bb047a19540618933002a041c12883531f92383c415885b200e576485b4107807a02ec07f805712660044061827d094a4e3c260847123de136c48a834b0abe10bcafe40ff807a02ec56880c300ae12949c784c10caa09d41c183b3002a1e7c9e681c103ae03fc2838106818700f45688065007a12949c78559217202ec06181570ab6157402b823d0982195413a93cd0022005467a8281021a11c4831846b0c321a9c37d85650e321a2a086cfc9005a12ec70788410135030e02b803d094a195405782750f3e5edc04940bb807a0a8c1e484a504f64d7c81287190d824e3c26080650caa030c05d83c708ae11d414c86190d6616bc2338471200e50a482140c3807a0a8c1e484a5098209ec812842f26be4e3c08f832f007a0a8c1e4811f00ca129413d935f204a1c6426086550d82086c9c793830c321adc35980c3053200b414090b90976026c422882d021a11c42358011286a0adc685429980ca3f220d0d1eb258505269fe900480cb068402b803d0cce2d9403280670caa13040a4828d84fa15dc29f8b070f3a004400a80af19ea1a9c235846f0a125b4a0a4c655007a199c5b2806500ce015c04ac4a5271e573c2a884a504ea0e0ca3f8015015e05949e64067894a4e3c26083d70caa1b0413d902504364eec95886192f65019602b8009012a3bec04a803d00ca019c252845700ae00240a4823b1c4611f4856828d01b6058c1178b43183a04e47cb428da3ca080e46b882d01da3c5a0a4c095007a019413e8067094a1954261845700ae002436083c726be2e7406d8e2308fa114c0a4901528523f520a4c5d31b39025604a80571dfe015c01e806500ce02540a4823b094a115ca328933002257e47788f071dc63b5411485d102725fa477481630bc6307a0a4c66716ca09f4252865509860ec429d845728ca1b041e390250ece1e642b386190d6e1acc14084530b5e16c423780110056392409581491e323b9c7768ed90bae05d46654149829215bc47791231c023b520a4c5d31ddd025601e806500ae02540a484791266005483b8fcb005a49d44148b0119e9052604a803d094a195403384c30762141c032827d0cce2d9436090250f3214c430c86b70d660a042d78e3900562db441491231c023f2a04ac03d094a195403384c3076214ec22b806528ca09f402b809512660044afc822f15b23f4c7d98f950ba21b4cb408139000a235446b88f110f620b42b6856f1e2e1d9c06095fd0bfe080a04ac4a50caa130c1d885550a0e519413e866716ca1b04812821b0f321bec30c86b70d660a042d78e3908ce00ac2388b6d105220b489188d71c020522033c0570012019c77d805700ce3bfc02b803d00ca019ca32961506de3c04256948d11a623ec04a8ee9124e0044146847123de13bcadf8ed5030216d2146ced50b6a04e41e14095a91a235442d94070b69019e01e806528ca0024033809521be438c23c822f0c4e235c4168e0f1fa908b69269004844703b40169432812b019c01e806500ae0024711809520e6165c15d8fc6812b0f1c06d90af1f8e05f4a434067807a))) (q (ReplayFast.packedGroup 6 0xec3e780090bde0c0a183c4470ac6362a0d3cdc906f21f2c9b3966b0f8a4654207840507fa360c3a38e41199605dc0d391c700022fec45285190a4a239c6df84f51b710c0e2e5805d0f9e0c0c3d68dc90e621f2c9b387c52ac20ff436f86ef1996115cb60801f0a590c0e25685cb1fa23dcc862904b20fa05f43478f052416211c923912885c30b8425685cb0076461414784ad206e57cc26641f983f2051c8c142e18b9600ec3e780090bde0b843d68dc92cd646541be8e4085c300ec004904b0936431216fc0bd18050a968ca830b28c20b820ccd43b1a7d062e000907282432dfc69f410782a2044205dc153022100ee01d90b9007602ec3e780090316041c3d682df024205948c29099081a10440b2956104ea0b3c28a8d9523d6072c3d441218f5a1f3c0cc828119ea048400a892683331f3c00482a521321034181956103323652181cd4f2cd6351a152c7cf001237ec13e8163054a0284a7d85c71a9e3c348cc82272fea344216fc03b017641d2121cd21229639a20d0c25d210d062e083818b00763dac7e48289270a20f441a91f5224639a49df9099067a401a0c5c1070f5a00ec05d87cf034246148378f5b06f63edc0048081106a3d9c7fa824303161f2c16f906e8487154c0ad906f00125abc08c943b029a0bdc62541a1817600ec7ad8fb721120adc84c833d0b223fd2083c03b001242f201dc0bb0012041c01d81a1258e461484e90cb20f23f3478081cd84ae36820d0c03b1f9a068400481070076432c14484af218256c446d88d323ea448c7349317213a3c0413a94b8834302ec83c803b820e002401d87ad048646140e681a10b961f3c7df840d0bd20de20d0d185095a172c14482a9099a234c891944d277e05cc1cc92c702ca3b8413a81a08553318498b41cd81763ecc05d87cf020e090c963816500761eb42e584a500123bc40dd8ff304ea0b3c1a791eb039a4b0a121c03b0f5a172c08387cf017600241218307054a1eb42e58fcb06063efa152c4a51bf609f41548b7f1b9234fc0f082a51b290c1e3d685cb094a1f3c14482a9051212b41cc828921364ce4a468fff11a65c2489193171df10c0ea46975908550aa62528dfb04fa058c5bf8dc91a7e353c0f091991b2a5fd41548d10848702ec7d980bb020e00ec25685cb094a1f3c83b948d11a6448c47d951f1fe65c24778802d01360a0492681208077041c05d800900763f44004907d258e172c782802d08f21b4a01dc1070176002401d907c8243129413a865b0aca1a2cbf8875b231100ee862948d11a6448c090803b214104866fd80a1249a090a083c1211ede02ec08381210012432c83c8fcd095e1f3c14493850c8620f48fa8e69230a4002090c107017600242e584ad02420c0c32183071e550de66e4966b1b150c1e14485cb095a190c1cc84cd1ec6234c891944d277e0c1a181c0090176041c09084a106063c9c3d684ad0b961f3c26688d311f6547c79c85e9069f37248ca95ca860702ec08384ad0b96133446a88371a42020483782552b85048625685cb0242172c83e85731ee504867de86431e69041e05d80090b564fc426688d5106e041c83c93851edd041e00493f1017616ac08384cd11b6240c46a88370f5a048461f80811eda3d8c2158f58824316ac00493f1067a048418195ef018e3caa19ec2730cb654ca181c1212bde3cf2083d07d1ee63f440e890c4817702ec05282ce8177041c7b58107001202ec7b785cb1ede3dcc3d684a10f9e0d3cb9b42df82b6154c17b814d0232312a100d119040d041e05d8303020e426425082632172002485e87ad0f9e0d3c1378d3e820f002405d83030402029c16f82010606172c083833c869f5fe43e291952cb10cf67e890a104c63a5a100c2011e022d0c7e6430389421e740b382792c2e4cf2100c4ad0b96080418182631d2e3b5423c91d486073be4174cb431f7d0b267828b431fa1080625087cf0f3a5834b09827908665fe421087131bb5041e3d680a704022eaa05dc107001202ec1008f6f014e57747b940bb820e029c00480bb04020b2416fd09d04c609bc59b42c9814e57741644201814e1f3cb3587c5232a558436f82010e8a0b72164d0c5056e428205dc7cf017507661c88d72837734940dd951e820f1f3c05d810703b2426215bc1530ee62e2a0ecd0b71ed60f3c85c87730a7a1412083c7cf001202ec2d593f1099a235446b8837105a07dc69081d9020e3be47078fbe83ef3cac5a18ec483b334841178ef8817700240ec9195086607dc05d830303ae0734ade8009232a04841744243a1963f447828d25201d07de219827903b224c48b8919f069e0b7c12181f70a3a07340eb95bd078631c20fbc1d9048609e48cf8931079e07da121c2790866467c8b882df069e24c42d581f70a3a07340eb95bd059231c20fbcd351ad607dc68141d983b209f4aeb961708bd076600481d904860804b3583ac83b3002412182730d0e585caf5839b0f8a376c0ec81e1056e0edc19e4243848609cc00486870e26182c8d585f70bea0c341858cae8487002413c84330d0e57ac3e28ddb12621c4c12183d309320b5c09581d702b20a041c983d100fe0de441a43938b560e4a05dc0bb0b621f8c3ed8dd88b6302ec6ca87d71b210f461e88f808b5f32443eb8c948b5717442e590c085d332441748c6286fb1f2c3e2830b0dbe) (q (ReplayFast.packedGroup 6 0x76605781d8843f087c86442378962526210fd0b9043e3c04a228fcc843f3dbc85c800100ba09848669047215e02b47e68b37096215048f390c1107a24ac06690cb04fe07e623d879507ca10c421283f283b308ec81141cf84c208a4a5f41c5b02243920ded6871102081a0d1c25504be162c84e416b85125a4a0aec22b2015035e41a82ed23ea24ac11f40cd8c920a2425e883f112e18b434c407b898200f60148442803b007485c8061007a00ec06681bb0f9e00ec030803d019a073c2eb807b069d03360e78061007a007401d87cf0bde175c25287cf060e09f483c84151b16196c34583bf074e3814bb9407b894a196c13a82df0a29018600e90b9007a073c01d87cf00c2111c2b180ad16d101868c281d8807b007401d87cf05460f2401e806104f6033475a905907264274207814300f6154c0af91eb0f5204646a282f71722310203dd059213a050c3478f0f01da406c06b807b0369035e36a8870819b073c2eb8061007a1a3c15183c9003a3a54780839301da42742078143037a491c46c923280c3007403090b880f741640ba8fde80c300740e78009007a018403d909d1ede432c0a381a280f70a8c1e4879d04f25834b0980cd00f6575c32c8657038a1cccad2846700023ab203dc2a3079209e406b4061803a00ec00490470bae018484e840f00f605740a381311e8905760d18f45213a103c3e7816b18c62ef460881751e6101ee7c890271eae20ec923962102ea3faa030d185007b007401d87cf001200f42f781f9039e42e4347806127e24304780814501da133463e88dd02ba21dcb7f909c80c309ec25293f121964304805806100f6150c5538e4b11aa19e20fcc01d21720766004801d039e432c2578f6f2b7243020e7c03b003a411a0ddc275034f057c2508adb043d0486b38940681af12843ce80cd02c23a6c34387170e3e4eca00ec121034e128400e80d700761f3c004866716ca42f474390750f5a10540dd8393073106ee83a8415217a1f3c0e784b90f5a3dac0dd90070aa605040ec93672ff2558457e84d883b3365464a8161088d06ee2e796370a8e05dcadd886e8243069c00e85cf01ae00ec3e78009230a426420781210d1e06ec3d684a1001209ec5bf909903b2154c0af91eb02321ea46a292d318ca34b41c88d6483b34264004814308ea065411b81f883773c4c0a181d88243002406b801d034e00ec8c2909903761eb420787cf04de4264250800916fe04841be817d04c63cba11bc4a116fe30542c095c0841313bc308846c83f311d40ca81f92cd633020fcc475032a33320ddcf8503f23f8a0d3c01d0b9e00ec3e785ef034e0c1c00e80d7034e4264207803b0f9e17bc2e780090412129413d8b7f037643b43d68d8d1fba05f41f18ccc83771f3c0049099081e173c0dd814b0d1e002478981d983b23f8a104c01d01ae069c84c840f00761f3c2f785cf001206ec2e7800921da3e1429e814b0ee645d20ecc17d2b124fd411b41a781ae007401d87cf0bde069c00481cf8b9e1f3c83a90bd082a06ee3d68378834f00ec3e785ef003a173c06b800904f2069c3d690bc834f1f3c1bc8dc908024654ab08e4104120b5a00ec0d700761f3c004905d0f5a069c250801d205a461484c8447051636543e593672ff20a9200ec03b01ae069c250800920ba1eb43e79185213206ec13d8b7f0242128413d865b0d161e142b28719003a578c14a938d253e057c64a811903b106ee3e7800920ba1eb40d391851e9a09bc84c84a10012098c09041a78f9e17bc01e800920ba1eb41bc8dc90f964d9c8ca95611b06371c1bb959f2131035e01d87cf0012017406b82a3039e1294181841503761eb40d385ef073214fc1c997f906220c742248d948733111c1cd434f869e0c1a0ddc0d7060610540e782a30b9600ec3e78009073217bc0dd844716d202bc013947d11ba21dc3ab817702fa3e747e2815f0286318a1ccc009060e2e4c6c580af176e0a6c7488ccb02ee05f47ce430386061eb401d81cf01ae172c02e83988737365413a8b7e87330a8c01d87cf00123e8c72982891a9a17bc1c9844716463654ab08d46860700ec004904a85bf160434541cf8076035c15182df00120c0c20a81ce861712b493241cf8b961f3c00484dd015a2da45db84472cd6073c3ce83ad17562c14288859f17110c0e15184ad0b961f3c05684cd11aa20dc9c28f531e4a1eb41448bab2ac22d12170c2592e950b7e06b82a30b9600ec3e785ef09b9069e2e587cf034d035e18182e10b9600ec3e7800906161eb406b82df1eb10e4e29f816904fa527c1dc42dfa05200247d9817d0376111c2b18307198a2bf41be41bb960e05a413e8adb015d035e004803b0b960b84181830b0f5a128402e87cf07261a3c13d8b7f1b92035c0dd82df081e0df40b9957108ad0b7e7df8ef902fa03b466a8c031a8a5bca0ddc27b0a7e0bfcb0981690772125c32c86570022071428d8001234611a473f40d784f61a3c3d685cb00ba036c7d18e531dd206ec7f7815f2e5247ac64a976b0f5252546a283f522de066c6b980d705bd0e4e3d685cb0f9e3cac7a5817d230a3d8c207837906fa59ac57e8cc486fb33541f18d94869f128459a430b9ee6412c83e868f04f63c1400080ed27fa42cc807855302be47ac09181271fa20fd4016971703364c1423897ab0286125c20f430385c2) (ReplayFast.packedGroup 6 0x35481995ac81ab1e542f58437102a0004858814704aa03540fc9366828f40347b893c71f9d04c685d8f71213e55740989049028e57d40424131aaba427c7b88131201a04ec04288351e463f3a098d55d02b6427c7b880b5829a02d208ec5e70789035e2f58795086e205425188a702ca09c401493671c1902de5539536816b09fc61840ad829a425a031d4451e5500c649580cc802f005c01840199f8e425c1f29004802f02b401381772ab6018c0008177015a4b1c25181a30b2e005c0ca845703ba329c0448c11003202d405b8fa31f7e04c47ca40b78b2e4b1c25680b7099a234c46e912310ee5134825900f24f2428205bd2c70b9a0f7a05ac66109822f0c225853b199e279cbf785cd28fa0ca4469401981b6425c0989004802f018c00080ad004e05dc96381a30aa6057caab8247002e02d400c904d1fa606a48694019804e555c2a9815f048e005c963805d00324a740cd831d07fa0fd41fc949504a602dc93f878d2e3a1c544084019a58e000401395570aa6057c1238017016a0174251962b0f520dac1b48249003202dc1d884c50bce009ca9c815f0aa6128c2c6878d08f6112c1a386fb2792186c23286ed023a01c205ac15f0cc2405cae780db1f8e425c0be8143182102b603181770ac2068c12d80d700ba02b41e98b3706de0774082855302c2091c90a83632aa62bb45ae80b7016a066c18e83d507f20d54936929911521e2437e895525062ea20eec19508ae2c120d8c3e32429035e25681dd0362035c19c8f7520223f4c86993850a8e152441a433982ce17ac3ca843702120a96152881481af06c40ee825b05e23a8c7ba8fd321a64e1406b95068363077412d8001067206c459f83b703f23da21dbc1f91f8e4f1c802433983ba0bc40d8cfd31eea03f40d842f182ce1e5421b839b021107762cb81dc80c7018c7e441dd8c060bc2031c1770346018c1dc802704b6410c0be844b0c0607741db8ccf249a0ce21dccf6b270a20d489183b908350f967b388351c3d018e0bb92c71ed64e1441e887f04c2112c3018229043e0bc45cd820700c6059c5ff80bd190d0f8e8349552835317340d44347863a4ebc1a396c8854b039415243d384fe096c59b43d1817a347a1cdc0e507350efe12d9803077300140e740cf8976151c09880cf24f10ce66a29099253a0be4205833883bb057c0ca8475251e07721dbc19508ea333a178c44b04fe34da0bbc1a302ee3f3c85d82f1288a3c0a178d0bb1f9e000485890c30b8a12b429e82f1209205f40d490cf0982133446983b92f810bc600090b121861714256981129323dc20d4c1a926890716aaa917282ef068c0e282f102ee0edc12d90451f9651f446a887b2f8a001402d92a2876f0edc77f94451f950ede0009811215908b6a358bd7045a425a0bbc1a305e207141db817700610ee6323832882ef112c25681771f46279ca35825b077234da0bbd48d11aa21ec469853d095a15240bb83d108f60efa1e8d04b07875f1412d9248877f523446d91f511aa21ec8e688d30a7a171433084c1065255ec229924d067e40da0bbd48d11aa21ec06d81772f8a165c92443b984e23efa1dbc2f10346071401880270142535cc088001212e1ddc269811083af388c23e8da282ef036c0008271249a06540eb8f9704b605dc65341d782fa075a1d7c7a517510bc601881c503460ebc85b90430b92096c29e844b0c0634dc1788f32875f42dc1d6c0a1004e180ca6b90992d0e247c43e8568873304b4aa742f18c3e4814b4341d784b6329a0e2c1c503ae068c178839380023da2178c4ad000207866dd90ac838b075c0d190b71ed609848558fc9007207148e0841a838b3dac8558fc900ee4e1441a91232b0606bc893864704fe0a040e2824c835f01dc89197232b06449ca2a90070c8e06ba0ebc393034612b41cc8f6d0b8a14f4a4688d511b6234c8e6887b23ea096c79585491ee61304330844b0c060ca4114833f1736081c6e0867703023d8c05682f103c2075c3b38f3d07370d8c1e6439987320e4c0d184ad2fc24e14321883d18ce24ac07e8fcb019a06c48624399872607dc0d18393095a190c2e282f31dfd0e4e0d184a71ed642dc29e9385107a20d42df91f510fe448c7e484bb0a925c8c85e90070cc22f0c0e79209067e00140f782812132106ca91804086f30de42a44391805a089c419860686fb205c9b483fd03cd0a4602191ef0f8213ec1484379a1ce1674a2643779cea18fa1a7c2290c065ed2181c7670f0d06c633081b085bf173493542d78c06517a083c777020d0a9e2f58167086e04249c88dd2854b4d9c1e642918f061e1a13ec15322860a9a084c5eb0f2a042208ecd2b0239087e3018fb083bb555c23a8195194d07660ca8cca838b07bc0e741af850205cc02041a59b0e077403840df803e037a0d1d0792172068c0d781a3006308a40d2402f805e00c41ec8290834742e400081a303b20714050844b2ea1076686490b9034603f47b78fcd0393447432381b1896215cc9049385039e170c1408835000a07bc12682532246026413f83af02e60e8c0f341a3834643220d7cf1b288a3fa20d1d047034607620d2c44b04762c3a0d1c21f2172112c3018b9b054a09f40d18d370112321c0d281af0362333c5ff81c91b1d0a963018dc104fa179c866427d9f9a08fe8608dbd1f9a43041158bd72015))))) (q (q (q (ReplayFast.packedGroup 6 0x71421b81fd093e3da4000826103be021441e892b1f8e000406690b283fb0634b5641df84c200042b092ff25fa127c3b38085107a16fc8fa86770ce6191c6ff82811f8e2c4c15641c580023da42b084a704c207f426192ff19ee02140ef883d038a100444941fd8002425c13081fc849312c49f041fd800242c400087771cf23f1c17690b2812f41d404b80a1059e025c96390b7075a42ea04bd0751ed6009404b944b00124e1441a91230219076620382250555070e86a83871fb9043685e81d9215503e613092ff026a1eec2f284b701ae02140b9883501f2250a04bd0751ed6025c85e90bb1f9220fc44b85ff0442087a018c0311079032601c80c8812f07f401285e32896198412487bb021a070c8758f7f211243547ee84b7012e20d48fc41c3917a10b40e1858525f909260fe8025289641fc87b90ef21ba3e1c7f28261096e1064166410d8cc2130ca2587bb25fe37fc12a948f053e043445e82e502e606747538b650c1a38bc70c8261026a035a086d2ff0f76178c8758f7f21123ac486a8fdd021a09241308b0b02e6035a12ec4f90cbd0326a5280c8833b063c2f185a709860674901874301fd07f601284c30cc2512c0fe90bf0f7610dc12a86b325fa17ec19542558cc2178c2d384c328961eec6ff84370d66523c8d280ff0c46063c3a186f71c6d07f62618561094e198420e81c505020a7414f8e8304923e1c4da81fc8493178c2d387bb03be10f427f832483fb43747c393c51fc90716330843b2489009605a802503470284167417f8f22572a090c229030251b2060c2290c0d00960128f75016a41fc00490d32f5e3f4a012c025016a04847ac80fd0bda002406084a10f2207f4ae58f731ede3cac1ac95911e790306124847b01fa17b40048f6d1ee63dbc79585c505122fec99c8f3d067a3d8c0a8976f09c2030429c92a51ad5048605a8667004a2d9423d80fd0bda4ebc0bf812109421e442b695cb04ba13a427593b30d16095483c8fb3278e3fca090c24900124fc4090907882ff02d42f68009034602d401282490cce2d9423d80fd0bda4ebc004819f038a158425087910ada572c2ff825d09d213ac9d9868b04aa4fc41ac8085107a20d441b91f522462354148934529820a947e68e931d1e402c2ec8289226e51340bf8909055e0cc401b83db11310a96042883d10fe0a942b48fbe854b021441a9123107a24ac144944d268e1664319869c85233f4486593c7201d09763c884a108f64ebc2c38539092a153c39f8b670be611420e2c0b5049217b405a800903aa60640e297af1f99071607e804b038a5ebc7e541c58b8a07145c941d5a7e2432c6dd90c4838b1714a468bfb18fa23540ea81c1106e362c0e28cca849341d410ac2151ed504de05981372b1d085600490bd2f5e3f220f0cfe3203e3d9c87941a3886e1e4c40c88150e7e4d9c13995e30d0d009601281a303bb000485a4025834602d400488e1004a03f40fe839300020784857402583160e4c3338b650012238400090af212e097405680812bde20f42e2887f215a00942b641a3816a42fc07e800903ba068c0fec4a10bda229c21b81670aa25af4b9941a38bda077425087912b96426485c8359034507760ee90b9215642dc80397851f9107762f680fd0012077421b81590f260a941be41dd865e42640049075217a3dac855825d010a20d489181d9a0ea444c7e441a3a0ea3dac80381fd1f91035ea338084816b02d400b907a816b068c00b907f016a035c0ee9075205241dc2e68fb302fa179c10a81d8848f13bc03442158946179c0af8553225641bc0a18c7c83f349347f941dd8346005c05a80d703ba41d40fc906f205208547d997c5000e14f42e280792a6e2f5cb344215842a3ecc778817d08f2521a10ac4c1095a11ec7d9957b2f1507e63bb81f91f3e052c08841f9a052476c4789352837312ec2e4853d23b606e447786492f8107760ee8017031506e60be853d23b6052c47788f9224623ecbe0887727d62de404e85a30c9a06e401b94f507ce10220eec0d7016a005c0d1902d21023edc0be80790966172429e94551086211c47885ad11fe476c2d190990d76493410a8ff482ef059475540d781ae005c83a84c91de1035e0d1801720fe02d42f690753022028496380d6821311cc83940d78002042484140b782c613c205ac0171eb202d406b81a3002e41fc05b85e72052173426e40b7876614a483b40b5816e068c06b80b5002e41fc0ee817703ba3d742f685c5172d077605582a682ef005c05b81a301ae5f84bdc8ef4828f11e492b41219b7641da084c5c5172502de0d180d7016a005c83f8f59016e03540848dd30316010c3a8410784ce3a5a05bc3c9031601dc21b85ed08f65b24148907d20ee14f42e280b681af005c83a40d58916125445340b5802e068c83a80b520de3d6406a902881771ccc23640b59eb202ec8378fb307ca3fcc0ad8f5904ce02d483740d5abea0c2205dd07520de02ec0838f5c817741bc83b87770175005e0d18177002e434485d80d50242035c824924d201a556c01393fd1e0504860d18177002e434406a90bb213e051c82485cd03ba048480641dda176035482485cd02be179c1738c7c828f000485890d11f9e4b1c78185610aba01ec1c890ce81ab42ec06a90490b9a12b47b8813195c657ba06ad0bb095a04c41788f7116ca) (q (ReplayFast.packedGroup 6 0x97c17b82290c0606f201fc025007e1f3c06fc6d100121b3a01fc215007d034e36e86eb09da39da01fc0250d9600fca2590bf217642ac7b580f91f9100fe06980250f82010c260847b08d653e435186d1010e01cc01f8f6a80e7010c23d91ef0e6a140430e92030bda13ec260846b0f8203f43c1808f0e7e1d0c37d842f04720d8403983ff01ca07041e640d39ed600fc85590b71f9242e49c281af106900fe84c90bb216e4b6c301883d0b7e5a1a012c03f01a60094a25803a81a7034c0c5907501a700fc00480250076034c06f80011f8e57840fe8001258e3da4144800106f6020441e91f5055e103484b40d3807e068c06f8001004a00fc00480d31e5a3f547ed85d105c1034e06f8001004a00fc0048f6900021f3c07f828901a615cc12c93852d8e090c32d883d08e2429407e91f5053a09cc15780150fb6066412840ff83a2438206fc0df034600fa06fc215007d034e2e88236819345f427b40bf848a48fc2438ba3098d02c63e7850f0f4a371a01fc03f004a4b1c050802729ae1f3c28783ae807f02c401f907a817b1dbcb3d94b2807f02c47ac8267007e00943e78fb31d2e00040ef821a816302c401f80251ee20004858944b06164322058c025007e02c479584b100023da4a258f6f0b96096c2258603267637042f48f6c816300fc01280b100023f1ca2592731f9902c601f809781fa072201fd075007e009c05094d7007e4b1c04b90eb004a1f3c84c8773258e1e940584097807e028404b802729ad02c60508ba8812f00fc0508025258e1f3c84c87a52d9d01962a980bf242900fe7e490bb00ca009401f8f6b289603f402580970ac217a40b380bd016207140ac40bd88f603f42f481670086154c06487672da6572c24880bd06c64854aa988a30396004c0d2967c8193154c0b385e904c203f48fc81dd106a47fc91081e72246191c05fc17306c6067404e4097a896032413091ff090e0f3c8a290b6807f3dac01290990ee21034032944b0f9e00fc2f480d30ee2097c20687cf029a06440cb4065a1763dac0328025012e178c07e804b017e059c06f96c5026a071457640df84c247e40ee883523fe079c891848702e60634a2a8650817f019401280972d8a02fc064c76f216d02fe130807923f220d48ff9123090a191c85b9007019242aa032cf6b004a025c84c840d04be1dc42f18065026a021441e88350b7e47d48918677056218e485585210219019601290990ee2025c3e7840d007e15342f180fd05de06340ad8189024a5a24a5381e507d62f347c78325069205341b580652576324a01fc7a5065e00fc5d4409781fa00943e78097017e3e0c87590f121b217a406f82c12039037e86c80391c3a43c406f9099242a05cca2a81f11085037e0ad814d177605cc0f281e7258658a406f9177030d02fe04b802501fe02fc0d08f6b02b347e409a883515da44840b390e92752406205fc0ff01fa070c7b580bd82b2098456b8b3715da02fc05e8b8316a61c8c1d483b509ae5bc40f641dd83ba0ef48c88bdb07a230c20eecc011a7a324c05e83b51ae1070e07f80250f9e4264206825f0ee23dac0cbc14d16d22cdc5d48aed02b64d6207fc09701fa009402580ff0bd2065c0e187712132059c7b581c58ed21dc413091f9026a20f45e08c7d186247d43f08c63055e0ac40e583a3050e0cdc6088c57038a0d5a0e1c5e90342059c7b580b18f9e098409a8c7d192630c41de834518c602c43ed8c94834342640698f411f02139c7bb40d3a13210348fc866d034204d441e883503c20a04458924506a6034a0cec2811145065e012809701fe065c7b590ab23f220d4891970b2429065e012809701fe17a40c89099029a3daa0c8c15b0f9e31f40c88c930fc21f4c6318c95039645dcb14419182b61f3c0c890992b92534464a87db18c6072c1d396288323056c3e7840d04be318c61881cb07e258a40cb85ae81ff1f3c7bf90d521d209848fc93c703864f1441a901921da0a04891866128aa05cc02090990f4a0cbc2068771007d025e01290bb0ede158412d83cf21725ea47b5403f9662324a012c025033a025cc0881dc804b067405082cf033a02dc01285e5014203f4a489811258e00fc7d980ff24223f3c7e38fcb1f2a3efc7e8844d295d03fe01287bb09860674c0892c7007e02dc7e780ff1f7d02de05080b681ff3f2c1b787770cc2112c4f386b3291e49a46e8403f833a025cc08818b012e00940ce80fd302217940508027007e03fc0fe828907da2d14015979d2fea4d7207fc097000203f40ce9811014211c4859807305122d14bce97f4807f604496380010bca028407e94910f7600fc348800109622eac26588d511b6473442d887b23ea401485890ad2bb20cfc35d403f81fa604405084712a5a01cc10b803f1cf617942d3924f2406064471a80fe833b025c000819d03be00920cec0252896025c000819d1ed10a76144938522a220d4110912300e200ac89b419d812e00040ce800904ab42ccbd78fc683fb0004859419d833a025c012800103bf512c83941c5914a21543ac419d812e00940ef8097004a512c0ee80252896025c0008f69012e0004012944b038a42b473d8fc723f220f449580cd2166130c3dd92ff2d2a22f41728661291e06720e2c097004a07140efc0011219071604b80252896077401285e3289603f404b85610002) (ReplayFast.packedGroup 6 0x6940ce8b43014a3e547df826d04ca18bc4ba96dc834b067405283c72a7609dc0b18011002a533c24584910276192421984af000206940d1802d2b46093414082931c025354424912308e224ac4698699268a18442e1846b03da39fca4941a58c9225ac4b680f3168600047ca8fc71f9a57e40d641a382723e520cec1572796493409d864902ae02942578561000209b4a67808d0916123c248801300220054091824d02e60634140819d09a60684016809929aa2124238892b2d4611aa0d0c1511f7d06764b5896d15be03cc132822a8333178485a419780b2054c0ac419184f65adc8f4415384062dea077c82d16a9016602980591e0a0024781815303223b8c2a180ef1df21ddc09f826d2ff60d4c13282f725e645541ce419180a6016478280a102a700247818ed509623ba40a98ef902cf0994342415397ae147a07dc53d2f81016602c82c8818b03ec9e5405980b2002409d405980a601645a18009014a158422589e704da4cc499a829703e6058c16c8fbf0d861ddc13287a51a71016602c8153018a412a099c65b2b1903167e8802d3016031202cc2c916863e8c0c88fcd02ce5f9402c84571f2a2354001813310b650120c8cfa302ce3e54bf288d511e20cd4ba98fd282cf174c33389e72fca235433a95b31f7d054e004904900123f3c23c94c481df058c99a40a182ae4cd2029c1f700a6028477c81531a2620dc46a80ef1e0a059c77c80ef1e0a4e6c78181531a2620dc46a826303223c047828b391e0e17940008efb097e1b14137865b29822cdc6188471038214bc5c097df269d064677c81532c02344a0b3c1171dd103be0a98d13107623d413180091e061ddc19d8f011daa03bc19a8f068143014c050816705d1061e13797f082cf07ec69040a180a602840048fd1214204960168d21301220e2050d7b9213e04949598d2080a7014c76a81671e0a0c4c781937d11aa3c140008efb16725234a608f0108e257e484680470141059e0048f0304ce03bc78386c31e06112c30196d6816f4b6c41b88d5107a16fc301917b2649014e05b805282b32d0c7d1413d8502008209dcb431f9d014e09d80091fa212c40048479045e15d40298173025604f4ade900e82775ee48678fcf08f208bcad98053027a4032092cbd31f9d048689188d316f50316bc98fd0816f07ec95f40a1812a4d94883408facbe0a2449288952535021e000908280e712fc21140679246121c13e403f8962027ca4484c6804b00fc0338f59004e0284a6b803f00ce3d64050802726ee00fc83a80671eb201cc96390771f66009406f86cb010e246c2df9121117e236ca5d907930224bfc8398ff31bc2545427781732435021e837907b0eee06fc524867680e700fcc08810880cf009406f803f010e41d40338073000241cc05b9077000241cca25858f0a9501ce01f9075004a037c365800100e641ca033c03f20ea3ecc01280df00ce41bc000907300fa30fc6908e97106a170ca2590790b8a3d9c83b8ff3094205fa033c03f20ea009406f86cb20f6099c837800120e601f413f8d21149220f42df8677011e1ddc83b403f804a00fc9638067024a056404380df0d961f3c2f5879109425734ae593f1016e30fc0628f2b1ee63cf47b78289024103160cf804b06f6059c7158fbf1fa23f347ca9385241208a409d883d10720a148fa887f10a20ac417b80b3018a48e20b3d7af0521056600082551ed10496033803f258e00947b58fc9217a096409284a11f920a2425e80df0bd61e4411495cb0c0e51b480380391bca573485541258102014205bc0fd0bd611ec9d784a10f22059c3d380d52d4a017a033c03f00ce0004004802501be014496380fd016e3da40e48fc680cf002401f8025024a00fc9638f6b004a002402891f9106a448c7e490ab28aa05cc89382810bd203f441e887f23ea16fc33080df117a073c19f8de503de426480380672cfd049606f80b7a58e01cc13f808f8bd6010c26082990cc2021c034847b0f82140430e8b6724061a8c353824d002a0f5c11c834d09e61e0440940678bd2059c01292150396037c2a9866106c6228c3ca839b23f500fe0339811007e023c04bc0012159023e03380a1004e4ddc01f8067004a014405080270002535c07c909680cf019c7b6808f1f965ebc862408f807e019c7e58f6d000242b401280870012129c02880df04c213042218e8d01fa17b4034944b08f61f0427d8501218218745b39203278e40249c1873f08c632b40474067804a00fc04b8f2b016e3dcc06f828900f200047b48e111c2a03f42f6944b08f63dbc2e2948d0a7a4ce446d88d31e7a47d48919137289a001c01b803502e6060c5bb85452d5a193c7b181512ede044427084e509c614e44948809254a20740338330821b512c7b740b7807e025c795802500123dc406f80011ed213042588e17010e03f42f68069289611ec27785011ede18745b392030b8a523434f86a711a623ecadf81730302079c79e812b0082266c0884097807e000404b80b71fa23f1c25794990b8a083205bc03f012e02da07fc0012a8e42d205bc0b728965ebc0ea40b780025ebc8594097807e000404b8fc7257e20dca2588d5291a3f3204bc025001200fc04b805081030984018808080e7021c260847b16ce1a8c3538072807f00fc050802726ee42dc01f90bb004a037c05b909901f3))) (q (ReplayFast.packedGroup 6 0x13436941f19f96320c86241ed8b8a174c82341e183c207a600694451f9d07860f281e083cf11e47c441e5a88a00320f0cf2b00123f4400684af05e5077e15180512192172c00b41cb8946110a0b5c915211a00ac3089137285a05aa0e2c2750cb6006c023825127a655f20e0c65b2f7506f6394872b0d3906d63dd81d0833750b4967419181f65e2a0bfd389057e0c120a9c1bd06d2549c00f85df031a5a240ad854d03124e241499493064a10e4a53405384de10fc36285ed2d920b6c14982952926014c97381ea82931b2c05a4147896212b47dc412d8d8a1e44bab85e70d16585c6d485870bea07a2092c4a302ca475c9ea871b0bbe1534261842d243a0974246411989420562085c4fd0b81014e186830f0bda1d0c0e2400d80a6003477840a9897e497c0b28106812f573483c40538992003604b800d1dfe02a408594cd1dd2000477d84c102323c04a3e88d510b6128c029875e8233000477d84c10ec5042e04b8ed50152003477f810b1e023c140928f0304f64b6477484a30cb604b477185b50aa6057c926955705ee050c0498119002a15f4624412d9e0a0494781827b25b23ba42e680011df612c409680b311fa564caa787ad08e20a047838cf527462e02092d2d91dd2173432493452f8a23544698007239a582409d85b48217025c0068eff01524b640008efb0792041e0f281e08153025c05480c780023bea054c0970792003477f80c71d8a3b540838ee90152002478184930896099c5cd8e970d86175c78341078216041c2f48f01021611c40048f030926099c96d82fd107a3c1c2df86c3087e0c0c33b410b8012380c7814107abf21efcb74802b02e604d412440c79e0a3b1408380c71dd212bcae68b951e01031e2508ed52b9a196c780810b04c63be43d088651dc604d40638f068217128474b93c70b86172c771817f1e0d041e7628f0506263c0a071c2692d9903162e68106812f003409280c501c6042c04b4121894610b428385db0cba468c7e1410b8946198417a842d02be059406d8001029242ba071c00d024a031426081cb25b22d0c7d184a30cc2014c216874c818b049400680c501c603be0008fc681c7025c00080e32162388ca4b80db01da00046a49429050240140af819081c7000401684b1012e4b6406d97c5215e176c071900502be3f0c275826d249a1cbc84b40e381da05d4a13884d025a02cc421884709c2213c42d92472c6656ac08581b506e2425a062c125001a0f2407180c501de3f4486784b1292e412c0ee80ed028d03be96c812103ca03bc7d181c11f9903be0af81e5095e054c0cd80ef1089066e0168e012b120a040c890c882a700b40af904904f647ac3d4817319ae482a090d2d903c2115c0a98f9502423e8a0a9c4af19b2482a062c0e30aba3f2c86290c3005a0314822815301da04cc8608c67260a050c926909a82a712c406281df208903160528dfb0189038e0e580e31fa24b640a98fa282434ff47e640e389624b64071904b1d420774905912311a65d3c86985e70242154c0af81e50c020dcc86586e12142173418081432ea90486825900f03c24ff486540e3a5b200b425186490242057c0f280e32f8a09b492694250456004c0a182f704ca1ea46148d4505f1038e251815f096201e4823826d249a509481b8013002a0bdc13294950f522dc49b381731a8a066c90582f901c6210c5078d171a46166c46341e582be154cb9484a3097e13f42ed958d06fe4874a2186a082434b6425881e108ae048490541e1894612fc27e854d0f5e1efc0e883b1238a0ff45f58193063e18820efd0090242509a09dc265222d0496227812500125ee409d41c188f2080cac041598f221b140d24125801a113c09281df02b25a747d14159838205620efc001218a3f44859904b03ba0504a9a41dd82e605f43df90ca83ab3a5c2eb90b483a3176c5f84125801a113c0e581d11fa212c423c85e9024a42842198ba4824b04947e841d1801a072c22785e903a22d0c5bd88d5106e01fc09a814d2a963efa0e8c4792d6604ea0e5cb431f9507269b383ca838b1b14bae41c384c65b1a0e0c4792df232fa0dec18d2d5d037690a9553052a037205dc735017506b63c981ac81bb03740cd41b9826a01fa006c00d1de2003426441af8d5e454c1d541ad8d8a5ac20b3c14b02ce06e207dd12301f50676ab7847328f503ee0be819d01f5069632d9720833b55ac7374127a366049a0cbc5131181019e134806682cf1dbc0884127895a1714adf411b8eee054413280be820b08bc99640599fb600247ec405384da5fec17a811b088500360298059032e059c0528127020a003478183c7251900360298059032e0f240b3812704da1584333819d1df21ddc132862f1236247cb2a887d001a287451287a50ffa288417b8204833b19240b381270a8609b476a8079014a37cc25784332a76058c0088015299e568c245849104a209341a9828105265764430885f12561224b49844d2926184477d82bb03d9049e13680a51dc616d40ab93cb299e0234781848f00261ddc3178265024e24841a9815105ee22bc1ce41679dd23b545eb826d0ba637b46f88ee30b6a052c0b38f010a7a4d4c1c588f11e0e06e42b78f030ece129432d941482cf000477d84af0ab212fc22f81671e05065e02c80530792065c0d281ad014a0674946813a835b) (q (ReplayFast.packedGroup 6 0x62e3018f2b1ede12b40c58f4b28fa5f140be88d511a6001443d9123013a0a040cc8f6304d62dd479e821d1e4506661329748831700340008f6908f6029c90c83fb16c23d8a0c4c87b069d0606aad813f87863efa09dc33f01cd042689190fd03f103d621f826d2b6903664cd813b1ec502fe928800c811700047e392130459008e225800d027e009401180d901ea512c06d845b017e0424239825b0452180cba39503216642d42f08fc71a662e3c330816b0116107205fc00d004a512c22d80bf0316133c00088d5239a096c301933704e2066469940bf801a009422d80db037e039c3bb814b017d05de07e82a30c1a38cc21f93150826063c9b890d700364b4426a83512d1a0c020b5cbd70002401201fc5d1007d04fe06c800d0046000407a813f2896036c22d92131f8e180c5eb84cd200a23543188675212d04fe07a8001001a009c151860d2a7638cca2584712426425c265860304ca0eea09dc2650ced03d6000800d289642b2066d09b04ca0be417b826d1a3500ee151860d0075008e2a680230986072c06c4023819a008c06c80f5001a0004093d44b216503d600680272ab603d2089c15f0b1903d6324800d2896036c000909720e608a409d962d2cc50366006944b0725008e01180d881cf000484b40d9801a49441c940d589d65982068c2f71f7d0336006944b001a4b1c1c940c981b25fea063c43f0a6101ee093948c80cb531ca3e4063a70a20d4891883d23ea09840e78229000a0ac40d5809880770a5c33084c31b3200ea02cc26b06ba5fea01dc4c30866029c330826b052e5b94bfd82d5003e006c2fd81f306ba435c35e80f5031e039c2d481ea805f058403240298c124f049b24023a896003601780c7005e37bc01d800d0546018c02c8ed5096201ec76280ab04c2035477480cd01923c042e58f0700524f1ca398ee308e2056c01140c9805e0354774800d054601ec055805900c611546f78df30b265a5427e87bf036a3cec0c780df29260c945c48ad7064e258406880c881ab0164031802f019a175c78381b50b9a3c02066c02f001a3b5406a807b805e016403184a302260334780813f0b9601ec783413f805e0334780811300c6128c76a84b1001a0a8c02c84c1099a234c330807b0886573c29d8ee30302037c1944113805e01640318ee9019a3c04a3e88d510b61984a0395cf1dc5033603184a324b60166017803b001a0a8c3338f05095e033478080591da90336006802f1e0a3b54144806300761efc0b5817308e25b42031c02f1bde37cc77f80630b8617142e985d11e023ba478384fd019a3c143dd921b26963cec196818f0aaa524c90183250e8614cc6568812819b00bc76a84b1001a3bfc03185d31dd2171478096e91dc6150c01d854902d6234cae84063805e3bfc0068ed500c6033406ac5731d89033601d800d0962133446a885b11a6448c01788db23ea24ac0668f051e020d0c29e802f1df216d4138937b2672060400182810225018e0178eff005e00ec00680630546199c2f1823b0896124c1148d00819b12c40178ded0076003406683a50a923b142a185b481871eb40a44063805e00ec0068ee91daa12c45eb946b0b6a566476240238cc21304831861d270e06241f98e3705860da4011405980b203542e5814880b3236c469892b00ab448c1bc402f801a00ec02c826123f220e441b882d11aa08c423c92a7288a453c93d8b7b00aa0ccc7158e27005d016602c806300190166006805900760a8c711847d0462199c11d880280b30034a2280c3027e128c02c84c1001a08c401d82a30cce08ec22589e71a0e00f406f413f801a0a8c057803b0cce08ec118844b163a51144f340c383ca3f2c23c800d046200ec15186670476112c4f38b1d04b6030c0578cdd291a02241388fcd18423efcb74813f1f29030e46b882d11aa21ec118825b05ad01ce12d911680b300ec333800d05461b2c164803b001a0a8c333823b0462112c68381e713cd0136862948d219500ee000803b1df6000401d804d16860162026c03b001a00047118f891f8d00ee01d8f03007601340398ed52b9a3c040068229054608ec0048f050512196c13a851702ee0dbc0b4879d0b6a030c9df8547030202cc1a995d482ef003477c93ad04150136004803b00e605dc0068ed51e0a3bfc78082890b8a4ce42da8257045201320bbc4bf094a002400682a31daa3c1477f84b10512196c13a81c52b1a57e477194c104522f5c46a964d1dd2216c12b84fd2a2a3be42378173035e244a039c03b001201ca06ac4cd268a12c476f4073801a3b5476297af1e090136b259344807707a40f0800d054609d400481c5094a196c02695cd007605a474d8b0727a21b3c05781af01aa5544bf9403b801a0a8c13a865b0a2e57ac252800900e6057c0d38553276e1b3c01d81f121a501ce00682a328fe4d3c057801502ed013600682a304ea002432d8073009a4934499801519ea09441408353034600b423c8cb883473f2c7e681a31f2a523429e8906809b11e40264073801a00241518275038a129432d84bf00e6563427e846f0c1233d40d7934e83e3089c00493f103e24ca412b9001055107c67df8fcd1fa60bdc12b840d0f5a172c158888d112221ec48c820728ba1f9a0d0c5c523ed013611381f1044e4fc456c84cb1f7e3f340d088d505ee095c2e2884f10f6) (ReplayFast.packedGroup 6 0x3db401f8f7480a30034009866716ca0094719847101fa1a3c05384b100123dcc70b8f692f22113404188c104de01447b6819d0ba23dd4362843f262a522c00c951880a3004c006802504de196c427868f1ec601e43338b650942054c79e82f70166032c00784e103de0aca011d70500b900662f1950a802f009ca9d40138026003400b8f7100320a8c0128001209242c4a2592892191006600980192092003400090b1289643242e68013002e3dc400c8fcf096204c200cc013002e3dc40068fcf000242c4258944b219200646dd90c28033004c00b8f71001a3f3c00090b120f6029c23d92292896432490c909f2a56098c0a682f7278e2b4c57040178026006400682a3004a412400090b1004e0144a2590c9002e077c7e7817d0352433c034844b09de01ec8618b9f045210543e7800d054600941b7825704220c1c22385110519006600680131f9e006482480012162010c83d80a30962009ca25847b219201b42e6817d01d2008ca1981450e4a001c0db84ef2f9a47bc8674023801a004c83d80a3004e3f3c00c9049000242c4021847b00da03a4a2590c90b9a157486187792a7204acbb3900c80330034c088013216211cc2258019219e004c0068fcf004e41eca9d909f258e430c028802321921714a5d88d3117e549403190d10f4a1dcc0588db11ba2149c3148dd680c7004c006907b0146014407a40238026430c0288b65001a38cc2f1802321a217440584023818e10fc24781548033003407e92c70026430c013907b2a76028c7e784b11d3a06742e185c50ba243248689491284609b4245848f092205da009c01300460064000800d054600947e38fa328963f348f982de8027018c006944b003218340118fb31f9a004c0328fa280270064006944b1f9a47cc021847b0176008c13380a725de48a422589e70026005411083dd00de3f4495c96e5058a54ac0688d6e80df01dc0068649113a4c4429e8f9500e63f2a031c01901dd00c6144944d03560aba00cc0190962008c93580310962018a018c02300de00648fc883d10fe12c4935800d0546009413080312896412c82381ed278e4114bf78fef0ad206c481b406f803212c4011926b001a0a8c012806301b50066006806f004a006401184b120524b6c41b88d52e9e41fc96d883711aa00340129029062602dca3e907d20ee06d483c406f80e201bc00c800d0c1a008c044800d008611ec05d84b125b620dc46a974f107a16fc18986031d2e19dca3e85c30ece433486580690c3a1b0c28084290f0d022601184b125b620dc46a84cd00320034011806f00e2112c306847b25b620f42df85c30112411cbf782fd062619dc826904b0ece1b0c3c38d37058e2e6a044c00d014e48a430196e3166501ce0ad92e90f5101c6133802280df0034a258019800241cc006860d0046112c0378019000242b463b90ae8033006406d8001018a42ba00cc001001a029c85792190c0602b400c815b15d501be03780db062600048598267066a0752037c00d206238ca02ec4a30aa6044a02dc69704121692011c02300b601bc006802705460094225807308f6022c02e808928fa01c446a887b027e02f44f3825b249a09c40ca8457194902f6a3e88d510f60f0a044c00d00860a8c0128e4d2fde41147d1825b0452071ca46904b11aa236c26091cd23ea208423596870cee0ab4158861106ed01760068073089611ec045802700ba51f446a887b030201c6a3e88dd10ee236c8fa85cd001a11ec021840b2cc6088403880e91ea10176251800d00e6112c23d808b008602ec8f980270546009402e8e4d2fde3e8c12d81c7209613043e0861d0886556c8978553206e065422b83e9194a4134044811c811701cc00680270546009474786031f9a411c12d81c72196187411f86610452411c151955b2b9e42740ca84570816327c9e18cc280e7003401382a3004a036c00090af28fa235446d91cd10f647d409d808b2ab642b2037c05b00463dbc00680011ed20a8c0128f4b28fa234c47d88d5239a173412d860300e65d1c2438f7300d213bc1c78f2a80b7008c06c80bf017a016c83c9029028e0ecc83b947d0c06235446986751f66216c084906e80b700340138001017a112c0c581670086028c23d806f046a016c2e28603004e010c051811a80b70034051844b1f96411402d817d019a2c0c318819482cf003406d8fc71cf239f4856816b02ce18c484b418b801a028c0008027208e42bc30190c10ba6010c08dc47b17362e3c03782c508b2539205ec00d004a5f0c05e40c98b56171486340bd817a0034c08818b001a0094013953b0236180c064411b9f8e11cc7e5811b1f7d032600684ab284609b4ac5848b092204ac0cc92b9052e03220ccc1990346425c0d99004834711cc0ce81d30eee42820ccd0ad033a43120c5c00d004a009ca9d844b0b561714863805b262a476406640bd801a0094c0884ab004e54ec857860321824274239877704ca02f433b90cd1236083c98a912102ae05cca8a900a817f003401392c7000202fc83c9029028e1cdc839947d0b9a180c8e988d32e8e121c3238fb311f641f4ae783c1048e168206ccf59001a3cac0118f6f0896180c0c58f6d000252347b488d511a611ec8e6885b01b206647a580fb2af613047b9419984d600340008f6908f6029c07e922917365b8415c852b0495)))) (q (q (ReplayFast.packedGroup 6 0x485f40b18002410a056c0011f91025e0008e82811700047434089800242f2043c0011e2501ee00090ec80ef000481640738002417a038c001200d01be000901e80db000480d406580023b92031c001202501860008ff480bb0004784405b80024352029c001210101460008ea8809b000486e403f80023c32018c0011e2900be0008eea80530004779402380023daa009c607055a00140c4888c801b12fc2a683b080030004011801300123f42000c02f095e003401482a3004a0004011800d1f463f1ca258b951f9900a6018803f005e12bc0118fcb1f6600a4adc8fa28053003423d80a701fa00a201fc02f095e008c0068fb30062512c23d8fcd007e2e547d1403f80463f34716802f00fa004c00680a7243217a403192291f7e03441fd8fd304c601842e582c51a3100c601180ee805f00fc0118013001a3cac7e5804d0d1e00c4017800111aa236c7e3885b23ea512c40f800d00261a3c012802305363e5422b9514807f013401f80231e56003401180011f8e512c00980272d323efc151865b04ea145c0d380d1032a115c9d68257194101360118013001a3ecc3478f2a807f008c00692c71e5500c6006802500463e8a017c001001a045ca3e90ad28964302011c02f096200fc01180510062016c026864300a50136017802300a200c401f804c80b7004c00485d30b9a43e2026c013001241f486285d30026002400690c51ee6432c0268bd7004e05f446e900f10ee076ca5590a080a300bc01f802300620144029801300121654865405380260024944909480a3014c0188023007e00bc000819f002600240068f732166432c013969903ba17340284053804600fc009800920f9014685080cf0376403a018c0230002004c00481270019008e01f802f09620034011805100a6512c018819f07660a3a029c051004600fc0178031096256e40434051804600fc017800d00a60144144805b289606a486085d300dd016e0068027000212c400990ad264a05ac46d81db23ea5564073405180ca01b2011c023007e00bc00080130062016c83985cd012d008e01f802f033e12c4009800d00a20a2402980272d32008c0d4909d0816095c72e81bb08ad008e009800d004e5a6400084b12896176c073840b04ae556417b81431cba22340ba88ad00464012029c00d0726512c02940519eb2004c3338b651cca00240009073015241e40be85cd001a11ec02184b128fa5f144698051000e448c3d68e6f20fe1a4c3c885e72c0e01747f9406f851212c426681a911b643048fa8bd72ab20572036c4b120ee064483c40658002004c83b8f5920e62f5c25281331fe500c62b9938504b220f441a91f5224600c202dc03f005e12c400986670c863a5caf7837b025e14d2029cf5903523dba01fc00d00261a3c01780010962002401f8f73216656e4862944b2196173474b95ef04c604bc85087a1201d00fe00680130d1e00bc000819f096200fcadc8053215a512c86085cd042657ba029c013094200042588159051e00342e685d7216a512c866403f805e0034009868f007e3dd42eb8393008612c4a25847b1ede05f43d6867900a3236c469892b11f65cf402d403f801a004c34783930962014c7b6932511a603ec0864035894204b2017c03f006a004c004904b2f5e40a40179045001a036c258944b03da5262017c01309620024825865b01b612840ac95cd209a411c2e584cd1d2e234c131912311f640dc017951f1fdd00fe01a8051096200fc032806d099a57bc4699123001a03f4095800d004a029c0099819246e10cc0f18173027a39ba036c1a101924302032c00d000212c4a2580ff215900fe00680250026199c5b286c5041e04aca3b8cbf08e238cc01f4051801a00940539219000201f425880130cce2d9402880651d2e57bc131812b06b202b473992ea80cb0034012921900da17a407e80a72002098cb63847124525b849d7806480db003401280010026199c5b2944b1c66425c23881c280a704640094051802612840068159004900fe00680250bda10fcb648063041e004c34780a70cce2d94004826f00a60b6c14a936901ca05bc0d68793039100d601f805100da01c4037800d004e01e40098009209641147288e4d208e40a4144948d2672235446d88d31fde21ec8fa912303b644dca26903706ea00140038035006e060c9e681d901e604ac44f976f02225d2427185f080e300fc0288f4a80df411c0098009209640a4144800d004e09d49e681a7025638c47f7406d807e0144009800d0d1e3d2a028c00d004a029c02880fd08f600a691496e1001a08cc11a804308f602ec009866716ca002432d826f27120ae414a834b21ae4d8428080292dbd018e00680250026199c5b2800900c501960068025014e004c3338b6504de4e2415c82b5030a056c1f04051801a004c012868f00123dcc0068013004a1a3c02884b11ed23db47b785c50339018e362960b087e4c54a2d973280a3004c00484c50bd20034012921901fa004c25080a70cb609bc1fb85530706006c00a935d00a20d9c9cf8e7680a3004c1fb8553001a00941379219070607d42a8865b0bd203f425080a70cce2d942ad805f034a390c15c97f0807f0034a2580db001a004c012868f014e199c5b280fd1c66178c238805104f210cc90c801903d6034c0b9818f21ae10d416a82812f22) (q (ReplayFast.packedGroup 6 0x1fc03380be80ff192490c80fb0c062542033c14f2805015e00b80888083067c15186a908f6010c91480bb25d100f601280868077009404080868067033406282270066013a00cc2fb01a1005e00480c700ae005c01d803d0bc601f42c9802d0096032404b804101ca02ac8fc8261107a20e48fa882d046256149538181009e0ab4062840107b211c407480eb01e20a0c27e801907e62f9c6958b188083025c04585e3098600b40258067106a20e441d882d11ea01fc05f814f0082028427e96e9065a3cec03894930a8615c427092c92aed028641692bd018901fe89091230bc6153403f96e90f7e01c409a8173090501fe0628e2308b9019e03f80d70269015e01d8017005a02c407691e7107220b402780570462039202bc0b1005a479c41a912122464fbc06f40418ece1dbc43480b680770104011803d002e012c0458097007602fc03380e50462028406296e900e204e411d844b0c0603e402b8c208143012c22a847708fa060a033c097007a022c01d80bf002e00b405280a100e202cc2a181390cc20a5c136844b0c06261c990405782c603ea020c041002e00f4011802d009602c407280ed0e9202fc0a28231009e20ac414882f10b6448c45f924727de4c9c03880b70ab21eec3f9856709de03147118de08083008c01e84c3002e012c04580970162019c23f8481096e031427e8057017e010405b85e10fe64d2c90d86c3023612748e2811f08e25b0a020c14501da00b495088f711e616fc416804080cf02c40168749017e5dc403883352b6602dc301816a808305fc5d08639009d00f605e84bb0222005c016804b007a008c88f807101ea039405591f904c208c495388351072259c2008661224620b41408ebb009e05cc074804103d603ec2e185e900ce02fa07ad11f01bf01c406bd5b30c06099c07d92db045e0bdc100403d8222005c02580f501ca00f405f80f901f6493406b403d81ca025c04584a302ca08ec225821f01be00f408e86a5279103d6088801700d2029405f80a100e2042409c9515224223bcc0680b70d8603d2088c017005a02f405880ed2b12038e42280e1905a4fa206bd7c900e102e642491f501ca493407d81bf245d01a68dd924b00e20bec07d40578986176c2a6921d09fa0614090813e802f005c066403b8bc6128c0b281250806061200bc057018a031c01c8017004a0394058803b004609848fc814110ce035c05c8835017a05cc2208559094e48ec06f80e08077005c07280250162031401c84b7018e009c01d80bf2ee201c4926814c8077039401c80c70cc2556c0c2860301f602f49f98568802f03140638017004601a405f81110162029c301826701c64bec07d88352b6600ec8908071275202f2088c02300d2129c01c886727ca02f4220807080d3031c03480b1014e486407d860301c501a601c84b7012e022c063814123ce219c9f293e1106a02f40388173117e130c2a685db117a55b42dc893b08ba02dc86b84ef08c218ac319844b116630840b080fa802f01a405880170cc20a5ca11826d2662562c2458e4680d3031c062844d0072494405f814500d2198414b826d066a180c05b88b301f618c4175807080d3031406380bd00d2191ca11826d2662122cbfd85fb052e0e845b54069889a494405f84b700f201a4b1a815d00e10386248848f0916176c01c84b7224622fca2a912702e60a04268406980f2150c0ba934880af033402b80c7289602f4034802501ca0efc0584069a89602f40638267278e01c403485010c0611ec04b84c100860a6422581110162029c07e92292666435c97480e106be4c5405f80fb056e02da088d3c700e2050443391b9000a02fc364911b01f608840b0850915d60b2c61740e1884e029c07e96e10bd203840f54057819a130422a81110896031c011847b289601a43018027302202f427780b102fa015c0728131017e0864abd800510f20d3a098d55b02de03ec038850d0681015ec0880a300ad0166093813080af11ec30e84c100860a6402b96e500b219a202bc66100d21404a25847b0982010c14c80fb07f60bdc1328d1b196a351480b8057023e0b14bcf4185894610b20c1c44b04760004736414d81f203ea067c025019d038e14b866104ce1b24071814d05ee07bc41e825310fe22c41a98207073a08843b89307016d06068fc82312566383a0bfc76f0cdd04fe2a684c3243a3eec2dc87c30d5a04fc0c941778aa60ec205cc071017203120b7c4a30f1d05ae45980fa824f05d409340dd81ba5d7a086c0fb021a344a0b3c313018d057631880fa82b7144c421948482b300940664055897a01520aac26f02fd04eebc1813a82435dec09040d58bce03520a9c6f10a6d051e0f993c0828712940e0413f86360c5a09ec4bd0a910206014808101cd04ee32d826f2afa4f049894133803a02da098c3c101a104beaf888c0825b128c180871d0e4658c2093c17d00d9046e0389429019904661449113285a5e9a009c2290512096c0094001800208f208bc0010515044e0009604822300045a5410d80025b62084c0011bc903fe0008e4481f7000484c40f380024172077c0011cb1039e0008f1081cb000483a40db8002423a06cc0011cd5034e00090e881a3000482c40cf80023c3a066c0011df903260008e80818f000485d40c5800242aa05fc001216d02f600090b8816f) (ReplayFast.packedGroup 6 0x3ec05880570512001443e888f2ab1001617b840b0296095c02b8289097a556472e888d111605d40bd8179115a448c48b839f072e44dc0de876d05c60d6c0028037114a07fc1128898808b004c02b8025008a0394023839101cd011e072801301f6011c0258071026e015a025c00f01ca004c07d825700ae3684067404782ae039400980fb002e09d432d93cd002a33d4bcd82a1061a0be40a88fe0808b004c07d80e5004a015cb2f891b2246245c09e8055262e444ca2690e70a76033c02e81730f560082009c01300ae03941448045249a011c7f780332f9e0342023d24d01ca003c05e805705125f3c0384045a49a004c019819f00ae039402c944d1086216c0098033033e0164089931d00e1004e072801300ad010e00593fa8037004413680910922051c245800f01620a8c1e48559002e006c09483690086423402883ee8037004413680910922023400780b1022a094400d89150087012c062402b80960134008826d0066010c07d808f0792192425e8559002e24548468047003600ac0228b71064a01440b9804f013101462ac96f5126e0082027c847248e2124495908d0c2205cc2bd92c109fa12fca2585670b6e00c42e19128809b1ccc8468050809700cc02180fb011e004402594310199012e03a80e501f6028c1fd860301462d82021d24d002100ce0638011001e129402b84bd0cb601fc025802d009e5634019804303ea33d4140809b108a230c71192e1018900ce016804b097a02bc3cf8cf50502026c422882d0162012c07280ed0065010e00884a5001e010c027865b2b1a01340d295df0ac9013632d8275028e03ec2b086c500760204026867b25f2020c3d1836b049e0afc035408380961c44711847d01060b446db408396c62d341c28b2a809b03ec0a193ad0099020616982bd06290136a18804d05ee5dda027c00f0022010c2b0804e80ff003c00880570086158403f804f82da09d425291e915b6024c00a804e80ff003c0088057008603ec32d84a52b1a01fc01784db0d1e00e403b8257018101fe06680110d1e015c02180fb00fe095c072407f808603ec008868f00fe102c072407f80221a3c0728011094a196cac680c500fb0a246694043802212f413a865b249a01f403f80170b26020401580390086150c0ba931d10be211c04e944d050233d40fa81f32882014c347805c8087010c0314081a49a12f4bb8807080ff003c0178fef2896373426d407d801e02c4016804b0022493425e800f00fa02bc32d801104ea051c01684bd002e03b4bb880e301360a0467a801b03ea5104a18806280fb493432d82750f3e33d4128828106a6026c421885b021e01c2027c155015d00460048022801f178c004800f0046025c02b84a5097a031c324801102b20334052981101fa38cc062949108e2113401c92e1032e01c2008c057001e002401184a5018e1924248848f0916178c00b802d00fa05cc0c680710022031427e85b70f56013c072807f050209b41268147003607d4a20407f897a066c04f404f805a013a03ec5bd25ca1eac25a80c4809f0a2434d40118a86015c226850b10c65452007c00900460044072815900ce210c42d804f04ea01b403880b3001e5762036c15723d622d2027c0571c36031a007c353005a015c004802300f23e2423882750cb609440f7801b001e245422680c48023002401180a5009e04040048023014a013c038806d0022009c066404f82ae546c45a40118096015c06386490012008c05284bd012e178c09c804f018a12fc27e806d002203dc48a846f08e2112c3088603045e0414488890f0a264bdc500817322c2257c887406d814a5082027c54300ae01e44644021897e042a004c0090042015c12c804f00da050404288352246444c062406d870e136a027c0090162008412c8057009e00240a08085106a448c066944b01625ffc05e4021802e022400480210161010e032944b00d900860b384bd0792039402180c527ca01c401092bf021a1e8405f40218cb609bc9f2807100720504004807d107a20d443f88b12246449c9f58099050202f40b99389030e00842ac801f03de0d4c07d812304c60bdc0b89749073a1284a2e4043809e03340458141097a0024021847b289602f40be826f0cb6051c03f8843013a4fac14080052712061c00a91e7107a20d443f8f2300e200841b480fb2832098c17b941c80ff02f441b885b257e0434a0380bf01ba01c2033c057262e0392027c02d0012015c05884bd01da4f8c0388167045e019c02782811056008441b810c80cf12f4a0b91e280774d3426d400980120a0400b803b00ce015c14480e504de4e2432d814703de006c0fa934d045e0314a2080bd223e01c471280fb1a42098c17b91ce80cf005c0b380888013015c0b38009011200ec25e91e3108620dc95f80bf007612f48f18843106e04342f4954b0371010684689152ef2003201dc0cd00760024044806701fa0094053803b0012022c03f80c508f6512c91496e1266608d4137865b271204ec12882b90ad64d9c00e8041277a5ac405b407f80ce03ec01d826305ee0094053800908aa1854097808308e248a41fd824104de3472033c025243200ec05f806708e211ec0628b870105019e012971101fa067c15186a9014e002471992292dc20d949c487cd057206b4099403b80ae031c348803b019a))) (q (ReplayFast.packedGroup 5 0xb411387a102ee03ec25482572655000632d8275279a005412680172f360a8418683210afe0a04252809315b602bc8f58ad1097a17a40058553272a572ca5492c300da4edc8d181730bfa027433d8001108a00744168031012a383a005c5e90cb609d49e68015049a2b4425285150036002c96f805e80371e743d3916f289e59f200cc16900362b4413a801901f6057c0b2800f002e0bdc010806f01fe018412b840b003e01f402c80a900c500860b480fb05ee006c32d82750032057c0b2800f094a05d400f8025194200846558117071a1e4465e402581b22b4400b8389032a33d405481ef267e014a010c44729621e443468cbd2bd60e04a768ca8803f095c2058ca12962345200dd3ad25f2050a00cc16901f6057c0b2812b001e005c0798e5701de01dc7f782f70512095c059954f01a2153405484db2226210c42780cb00fa13848548116801f525c007801b02be3fbc0b480fb0d1e00bc077801701e60a8c1e4801f0031006e007949704f60a8c1e4803500e603bc347802f002e03cc00d801d003f02a401d401b84f612940498e49002a30ea007c01701121a3c007801b019a211401680ed01c1003e0b480fb05ee05a407d815f04f60a8c1e48035094a005c9468155003e07d40078143034a4eb430584170dbe157c024836d024e32f4650838d1955006e25e827b094a392404991eb002a4e2414082bf013a4e941f0400f85460f24a4b868f0f2e1e142bc85810b06117c00786fb06460c440818e76801f054c26f84fb0989002e3778663269d001e42388ff109224ac25e87ad0b9e05f4b9e92e2800b155c3ae83b0800700440028003014a001c6fd97ac800f031c003800300ae002c07d800f017a14f4285924d10c60e54038400b800e015c324800300f21ddc132800f017a503ca56400780ae12f40028003001e02f40058007003609dc0b1953b299e0054248924d00e204e4084893910be211cacd824c8037001407d82650eee0bdc1368a2525f2283a001c0b10042015c00d80030065006e00d8070804302c405e801b028a065402c800500ae12f4012868f00e2031c324935b0c06112c4f1401ba49a03ec05880050036008434780c68043493407d80b1003600cc01280b08037006c0104025804a0332010c77700ae180c05e91db11ee16fcb6d401b8eee001401080270146015ca25801b018a11c401c92e11182473430196da8043156402b80cd01da50c4062802b08e22e84b8a883102e6240c01096f50f5615dc05b4025844602f2001c003000e12f4021800280270a2498b944d277e019401283c08007150c32484bd02b6142c00188632e25001607280450026) (q (ReplayFast.packedGroup 4 0x2400280070002005c00180d300f6512c08c805a80130024011800b00ae001400080fb1c361c1c066400b800a0a8c0068159001a015c005800500020334058944b0b120312006c005039a015a002c0050017001c05e400581ca003400284550022015c0058001002e199c30a86c7001e112c6e581d72d4e18941208027258e028c18c830d05ba0bfc222400d801e002c2a6801106e6128c06a83010019003e3018000801b03ec17b800104ca0044333826d0896346a002c0e5018a002c2a685db0022128c00b84bf09fa074400680050a060f2408380a500820594b9a852329e5001e00180bf0032004c008800100ae02c40728289000e5ffc00a80b7109201c48fa85532536003a00cc0110032494406640198022004c00080b12b12210c42d940700e2057c136924d01f604b439340138022004c005801900d2039200cd2c725b200a2009c2a30002199c2c980170032015c06180010546439c496884b00250066008801b0b26000400b86670006006436680b50006006400081590172019a00dc0110b26000400b866700061f3c0a48019a37602fa00ac0b30731003e1b980fa800f5ffc14480068003004406380010017000c05f4001894a005c007801904ea196c9e6809315b60054057824d05025e6c1508321061a000406d803d0016) (ReplayFast.packedGroup 0 0x568007001200140008017000601ec70d803e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39825 : (runProg 6 (evenMask 217) (s39825,get4 s39825 0) p39825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 49] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 49] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h34 h38 h52 h56 h71 h74 h82 h85 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39825 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3303,Z7347,(R u1 Z8 1)⟩,⟨(R u18 (R Z906 u2 2) 18),Z4291,(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨Z1606,(R Z5052 u56 56),Z1606,Z1606⟩,⟨(R u18 Z2548 18),Z6020,(R u18 Z2548 18),(R u18 Z2548 18)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3496,(R Z7652 u104 104),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1148,Z4568,Z1148,Z1148⟩,⟨(R u37 Z1880 37),Z5176,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2795,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u108 Z611 108),Z3755,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z4777 u8 8),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u108 Z2205 108),Z5397,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2948 57),(R (R Z6843 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z739,(R Z4016 u8 8),Z739,Z739⟩,⟨Z1509,(R Z4871 u8 8),Z1509,Z1509⟩,⟨Z2371,Z5688,Z2371,Z2371⟩,⟨Z3187,(R Z7011 u104 104),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R Z7376 u104 104),(R u65 Z32 65)⟩,⟨Z989,Z4359,Z989,Z989⟩,⟨Z1634,Z5082,Z1634,Z1634⟩,⟨(R Z2642 u116 116),(R Z6122 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z390,Z3589,(R (R Z7695 u34 34) u98 98),Z390⟩,⟨(R Z1199 u71 71),Z4648,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z1939 101),Z5209,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2834,(R (R Z6564 u34 34) u98 98),Z2834,Z2834⟩⟩,⟨⟨(R Z665 u69 69),Z3814,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1391 91),(R Z4796 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2263 108),Z5441,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2981 121),Z6882,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z778,Z4084,Z778,Z778⟩,⟨Z1527,(R Z4895 u8 8),Z1527,Z1527⟩,⟨Z2404,Z5774,Z2404,Z2404⟩,⟨Z3206,(R Z7071 u71 71),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,(R (R Z7444 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4432,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1653,Z5116,Z1653,Z1653⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z6256 u34 34) u98 98),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R u10 Z475 10),Z3644,(R (R Z7754 u34 34) u98 98),(R u10 Z475 10)⟩,⟨Z1238,Z4708,Z1238,Z1238⟩,⟨(R u101 Z1996 101),Z5261,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2889,Z6719,Z2889,Z2889⟩⟩,⟨⟨(R u10 Z682 10),Z3860,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1423 91),(R Z4820 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2284 37),Z5506,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u108 Z3094 108),(R Z6924 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z805,Z4156,Z805,Z805⟩,⟨Z1543,(R Z4917 u56 56),Z1543,Z1543⟩,⟨Z2434,(R Z5839 u56 56),Z2434,Z2434⟩,⟨Z3251,(R Z7119 u71 71),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z182,Z3447,Z7474,Z182⟩,⟨Z1111,(R Z4500 u56 56),Z1111,Z1111⟩,⟨Z1791,Z5142,Z1791,Z1791⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6454 u34 34) u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3710,Z7785,(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4755 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,Z5330,Z2117,Z2117⟩,⟨(R u121 Z2932 121),Z6768,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z707,Z3885,Z707,Z707⟩,⟨Z1477,(R Z4847 u8 8),Z1477,Z1477⟩,⟨Z2329,(R Z5604 u56 56),Z2329,Z2329⟩,⟨(R u121 Z3144 121),Z6980,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z823,Z4228,Z823,Z823⟩,⟨(R u27 Z1565 27),Z4983,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2467 108),(R Z5960 u71 71),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3280,(R (R Z7149 u71 71) u104 104),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3308,(R (R Z7356 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z936,Z4304,Z936,Z936⟩,⟨Z1618,Z5061,Z1618,Z1618⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),Z6053,(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩⟩,⟨⟨Z287,Z3542,(R Z7661 u104 104),Z287⟩,⟨Z1158,Z4584,Z1158,Z1158⟩,⟨(R (R u37 Z1888 37) u38 38),Z5180,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2802,(R (R Z6545 u34 34) u98 98),Z2802,Z2802⟩⟩,⟨⟨Z630,Z3760,Z630,Z630⟩,⟨(R u91 Z1378 91),(R Z4782 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2251 108),Z5405,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2952 57),(R Z6848 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z751,(R Z4028 u8 8),Z751,Z751⟩,⟨Z1513,(R (R Z4879 u8 8) u56 56),Z1513,Z1513⟩,⟨Z2377,Z5716,Z2377,Z2377⟩,⟨Z3194,Z7022,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3351,(R (R Z7424 u34 34) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u52 (R u18 Z1002 18) 52),Z4372,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1641,Z5089,Z1641,Z1641⟩,⟨(R u52 Z2649 52),(R (R (R Z6130 u34 34) u71 71) u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3596,Z7730,(R (R Z401 u71 71) u104 104)⟩,⟨Z1212,(R Z4660 u56 56),Z1212,Z1212⟩,⟨Z1958,Z5235,Z1958,Z1958⟩,⟨Z2840,(R Z6572 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z670 u69 69),Z3823,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1395 27),(R Z4802 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2267 108),Z5461,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6890 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z784,Z4104,Z784,Z784⟩,⟨Z1531,(R (R Z4899 u8 8) u56 56),Z1531,Z1531⟩,⟨Z2414,(R Z5779 u56 56),Z2414,Z2414⟩,⟨Z3210,(R Z7076 u71 71),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3388,(R (R Z7450 u34 34) u98 98),(R Z139 u71 71)⟩,⟨(R u85 Z1077 85),Z4448,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1657,(R Z5123 u56 56),Z1657,Z1657⟩,⟨(R u37 Z2703 37),Z6282,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z3663,(R (R Z7760 u34 34) u98 98),(R u10 (R Z483 u2 2) 10)⟩,⟨Z1242,Z4724,Z1242,Z1242⟩,⟨(R (R Z2033 u8 8) u38 38),Z5276,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2907 u116 116),Z6725,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,⟨(R u91 Z1427 91),(R Z4826 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2294 37),(R Z5547 u56 56),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3106 57),Z6935,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z809,Z4172,Z809,Z809⟩,⟨Z1547,Z4927,Z1547,Z1547⟩,⟨Z2439,(R Z5849 u56 56),Z2439,Z2439⟩,⟨Z3260,(R (R (R (R Z7129 u34 34) u71 71) u98 98) u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z187,Z3462,Z7480,Z187⟩,⟨Z1115,Z4520,Z1115,Z1115⟩,⟨Z1813,(R Z5153 u56 56),Z1813,Z1813⟩,⟨Z2758,(R Z6462 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z565,Z3721,(R Z7803 u104 104),Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4761 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2144 108),Z5352,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2936 121),(R (R Z6783 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z717,(R Z3976 u8 8),Z717,Z717⟩,⟨(R u85 Z1487 85),(R (R Z4855 u8 8) u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2348,Z5616,Z2348,Z2348⟩,⟨Z3160,(R (R Z6992 u34 34) u98 98),Z3160,Z3160⟩⟩,⟨⟨Z827,(R Z4240 u56 56),Z827,Z827⟩,⟨(R u27 Z1572 27),Z4995,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2474 108),Z5982,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3291,(R Z7164 u71 71),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3312,(R (R Z7361 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u27 Z956 27),Z4320,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1623,(R Z5069 u56 56),Z1623,Z1623⟩,⟨Z2594,(R (R Z6061 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨(R Z296 u69 69),Z3548,Z7673,(R Z296 u69 69)⟩,⟨(R Z1174 u21 21),Z4604,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1892 101),(R Z5187 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,(R (R Z6550 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z643,Z3794,Z643,Z643⟩,⟨(R u91 Z1382 91),(R Z4786 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2255 108),(R Z5414 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2973 121),(R Z6860 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z760,(R Z4044 u8 8),Z760,Z760⟩,⟨Z1517,(R Z4884 u8 8),Z1517,Z1517⟩,⟨Z2381,(R Z5747 u56 56),Z2381,Z2381⟩,⟨Z3198,Z7029,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,Z7429,(R u1 Z91 1)⟩,⟨(R u52 Z1008 52),Z4396,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1645,(R Z5098 u56 56),Z1645,Z1645⟩,⟨(R u52 Z2656 52),(R Z6158 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z406,Z3603,(R (R Z7738 u34 34) u98 98),Z406⟩,⟨(R (R Z1227 u8 8) u56 56),Z4676,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1962 37),Z5239,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2850,(R Z6606 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z674,Z3833,Z674,Z674⟩,⟨(R u27 Z1399 27),(R Z4806 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2271 108),Z5472,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6896 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z793,Z4124,Z793,Z793⟩,⟨Z1535,Z4905,Z1535,Z1535⟩,⟨Z2424,(R Z5784 u56 56),Z2424,Z2424⟩,⟨Z3233,(R Z7107 u71 71),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3415,Z7455,(R (R Z163 u2 2) u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4464,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5130,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2714 37),(R (R Z6311 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3670,(R (R Z7767 u34 34) u98 98),(R u27 Z522 27)⟩,⟨Z1246,(R Z4734 u8 8),Z1246,Z1246⟩,⟨(R u57 Z2067 57),Z5300,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z6736 u71 71),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z690 10),Z3875,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1446,(R Z4832 u8 8),Z1446,Z1446⟩,⟨(R u101 Z2310 101),Z5587,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),Z6943,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z814,Z4188,Z814,Z814⟩,⟨Z1551,Z4932,Z1551,Z1551⟩,⟨Z2449,(R Z5858 u56 56),Z2449,Z2449⟩,⟨Z3265,(R (R (R Z7135 u34 34) u71 71) u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z191,Z3470,Z7640,Z191⟩,⟨(R u85 Z1129 85),Z4536,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1818,(R Z5161 u56 56),Z1818,Z1818⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6494 u34 34) u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z579 10),Z3743,(R Z7809 u104 104),(R u10 Z579 10)⟩,⟨Z1307,(R Z4766 u8 8),Z1307,Z1307⟩,⟨Z2181,(R Z5369 u56 56),Z2181,Z2181⟩,⟨(R u121 Z2940 121),(R (R Z6819 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z723 u74 74),(R Z3984 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1501,(R Z4861 u8 8),Z1501,Z1501⟩,⟨(R Z2354 u38 38),(R Z5648 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3173,(R (R Z6998 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4260,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u91 Z1586 91),Z5003,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2493 57),(R (R Z5991 u34 34) u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3295,Z7301,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3316,(R Z7371 u104 104),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4348,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1629,Z5076,Z1629,Z1629⟩,⟨Z2632,(R Z6070 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R Z322 u8 8),Z3574,(R (R (R Z7689 u34 34) u98 98) u104 104),(R Z322 u8 8)⟩,⟨Z1181,Z4620,Z1181,Z1181⟩,⟨(R u101 Z1898 101),Z5191,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2829 u56 56),(R (R Z6558 u34 34) u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z650,Z3805,Z650,Z650⟩,⟨(R u91 Z1387 91),(R Z4791 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2259 108),Z5436,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2977 121),Z6873,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4068,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1522,(R Z4888 u8 8),Z1522,Z1522⟩,⟨Z2392,(R Z5764 u56 56),Z2392,Z2392⟩,⟨Z3202,(R (R Z7060 u71 71) u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,Z7435,(R u1 Z101 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4416,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1649,Z5108,Z1649,Z1649⟩,⟨(R u52 Z2663 52),Z6252,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u10 Z462 10),Z3616,(R (R (R Z7743 u34 34) u98 98) u104 104),(R u10 Z462 10)⟩,⟨Z1234,Z4692,Z1234,Z1234⟩,⟨(R u37 Z1972 37),(R Z5243 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2856,Z6656,Z2856,Z2856⟩⟩,⟨⟨(R u10 Z678 10),Z3841,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1403 27),(R Z4810 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2275 108),Z5497,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u52 Z3067 52),Z6920,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R Z801 u8 8),Z4140,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1539,Z4910,Z1539,Z1539⟩,⟨Z2430,(R Z5798 u56 56),Z2430,Z2430⟩,⟨Z3241,(R Z7113 u71 71),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z174,Z3441,(R Z7463 u104 104),Z174⟩,⟨(R u18 Z1107 18),Z4480,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1785,Z5135,Z1785,Z1785⟩,⟨(R u101 Z2734 101),(R Z6320 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3692,(R Z7773 u104 104),(R u91 Z546 91)⟩,⟨Z1250,(R Z4748 u8 8),Z1250,Z1250⟩,⟨(R u121 Z2100 121),Z5316,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2928 57),(R Z6742 u71 71),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z700,Z3881,Z700,Z700⟩,⟨Z1470,(R Z4838 u8 8),Z1470,Z1470⟩,⟨(R u101 Z2317 101),Z5595,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),(R (R Z6972 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z819,Z4212,Z819,Z819⟩,⟨(R u27 Z1558 27),Z4940,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2458 u44 44),(R Z5870 u56 56),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3271,(R Z7142 u71 71),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3488,(R (R Z7647 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1136,Z4552,Z1136,Z1136⟩,⟨(R u52 Z1837 52),Z5172,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2781,(R (R Z6533 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u108 Z600 108),Z3749,Z7835,(R u108 Z600 108)⟩,⟨(R (R Z1354 u74 74) u82 82),(R Z4771 u8 8),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u108 Z2197 108),(R Z5378 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2944 121),(R (R Z6829 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z729,(R Z4000 u8 8),Z729,Z729⟩,⟨Z1505,(R Z4865 u8 8),Z1505,Z1505⟩,⟨Z2365,(R Z5668 u56 56),Z2365,Z2365⟩,⟨Z3179,Z7003,Z3179,Z3179⟩⟩,⟨⟨(R u18 Z896 18),Z4276,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u91 Z1596 91),Z5034,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2525 121),(R Z6000 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3299,Z7338,Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3304,Z7350,(R u1 Z9 1)⟩,⟨(R u18 (R Z907 u2 2) 18),Z4292,(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨Z1614,(R Z5053 u56 56),Z1614,Z1614⟩,⟨(R u52 (R u18 Z2554 18) 52),Z6026,(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3538,Z7654,(R (R Z271 u8 8) u38 38)⟩,⟨Z1154,Z4572,Z1154,Z1154⟩,⟨(R u37 Z1881 37),Z5177,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2797,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R Z612 u74 74),Z3756,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1363 27),(R Z4778 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2214,(R Z5399 u56 56),Z2214,Z2214⟩,⟨(R u57 Z2949 57),(R (R Z6845 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z744,(R Z4020 u8 8),Z744,Z744⟩,⟨Z1510,(R (R Z4872 u8 8) u56 56),Z1510,Z1510⟩,⟨Z2374,(R Z5689 u56 56),Z2374,Z2374⟩,⟨Z3188,(R Z7013 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3337,Z7383,(R u65 Z33 65)⟩,⟨(R u18 Z992 18),Z4360,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1635,Z5083,Z1635,Z1635⟩,⟨(R Z2644 u116 116),(R Z6124 u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z391,Z3591,(R (R Z7696 u34 34) u98 98),Z391⟩,⟨Z1201,Z4652,Z1201,Z1201⟩,⟨(R u101 Z1940 101),Z5211,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2837,(R (R Z6565 u34 34) u98 98),Z2837,Z2837⟩⟩,⟨⟨(R Z666 u69 69),Z3816,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1392 91),(R Z4797 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2264 108),Z5442,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2982 121),(R Z6885 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z780,Z4088,Z780,Z780⟩,⟨Z1528,(R Z4896 u8 8),Z1528,Z1528⟩,⟨Z2406,(R Z5775 u56 56),Z2406,Z2406⟩,⟨Z3207,(R (R (R Z7072 u34 34) u71 71) u98 98),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3384,(R (R (R Z7445 u34 34) u98 98) u104 104),(R u65 Z118 65)⟩,⟨(R u85 Z1069 85),Z4436,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1654,Z5120,Z1654,Z1654⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6262 u104 104),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u10 Z478 10),Z3645,(R (R Z7756 u34 34) u98 98),(R u10 Z478 10)⟩,⟨Z1239,(R Z4712 u56 56),Z1239,Z1239⟩,⟨(R u101 Z1998 101),Z5262,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2894,Z6720,Z2894,Z2894⟩⟩,⟨⟨(R u10 Z683 10),Z3861,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1424 91),(R Z4821 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2285 37),Z5507,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u108 Z3097 108),Z6926,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z806,Z4160,Z806,Z806⟩,⟨Z1544,Z4918,Z1544,Z1544⟩,⟨Z2435,Z5841,Z2435,Z2435⟩,⟨Z3257,(R Z7125 u71 71),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z184,Z3449,Z7476,Z184⟩,⟨(R u18 Z1112 18),Z4504,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1799,(R Z5144 u56 56),Z1799,Z1799⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6455 u34 34) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3716,Z7786,(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4756 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u10 Z2124 10),Z5340,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2933 121),(R (R Z6769 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z711,Z3886,Z711,Z711⟩,⟨(R u85 Z1481 85),(R Z4849 u8 8),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2341,Z5606,Z2341,Z2341⟩,⟨(R u121 Z3150 121),(R (R Z6982 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z824,Z4231,Z824,Z824⟩,⟨(R u27 Z1566 27),Z4989,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2468 108),Z5966,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3283,(R (R Z7150 u71 71) u104 104),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3309,(R (R Z7357 u34 34) u98 98),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),Z4308,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1620,Z5065,Z1620,Z1620⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),Z6055,(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩⟩,⟨⟨Z289,Z3545,(R Z7662 u104 104),Z289⟩,⟨(R Z1169 u21 21),Z4588,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1889 101),Z5181,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2803,(R (R Z6546 u34 34) u98 98),Z2803,Z2803⟩⟩,⟨⟨Z639,Z3762,Z639,Z639⟩,⟨(R u91 Z1379 91),(R Z4783 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2252 108),(R Z5408 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2953 57),Z6851,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z753,(R Z4032 u8 8),Z753,Z753⟩,⟨Z1514,(R Z4880 u8 8),Z1514,Z1514⟩,⟨Z2378,(R Z5734 u56 56),Z2378,Z2378⟩,⟨Z3195,Z7024,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z88,Z3352,Z7425,Z88⟩,⟨(R u18 Z1003 18),Z4380,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1642,Z5090,Z1642,Z1642⟩,⟨(R u52 Z2650 52),(R (R (R Z6131 u34 34) u71 71) u98 98),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3598,(R (R (R Z7733 u34 34) u98 98) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R Z1222 u8 8),Z4664,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1959 37),Z5236,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2841,Z6578,Z2841,Z2841⟩⟩,⟨⟨Z671,Z3824,Z671,Z671⟩,⟨(R u27 Z1396 27),(R Z4803 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2268 108),Z5462,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z6891 u34 34) u71 71) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z787,(R Z4108 u56 56),Z787,Z787⟩,⟨Z1532,(R (R Z4900 u8 8) u56 56),Z1532,Z1532⟩,⟨Z2416,Z5780,Z2416,Z2416⟩,⟨Z3211,(R Z7079 u71 71),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3390,(R (R Z7451 u34 34) u98 98),Z141⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4452,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1658,Z5126,Z1658,Z1658⟩,⟨(R u37 Z2706 37),Z6284,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3665,(R (R Z7761 u34 34) u98 98),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1243,Z4728,Z1243,Z1243⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5294 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6726,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z687,Z3868,Z687,Z687⟩,⟨(R u91 Z1428 91),(R Z4827 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2296 37),Z5550,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3110 57),(R (R Z6936 u34 34) u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z811,(R Z4176 u56 56),Z811,Z811⟩,⟨Z1548,Z4928,Z1548,Z1548⟩,⟨Z2443,(R Z5853 u56 56),Z2443,Z2443⟩,⟨Z3262,(R (R (R Z7131 u34 34) u71 71) u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z188,Z3463,Z7482,Z188⟩,⟨(R u85 Z1123 85),Z4524,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1814,Z5154,Z1814,Z1814⟩,⟨Z2762,(R Z6464 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u10 Z567 10),Z3722,(R Z7805 u104 104),(R u10 Z567 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4762 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2155 108),Z5356,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2937 121),(R Z6785 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z718 u74 74),(R Z3977 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1493 85),(R Z4856 u8 8),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2350 u38 38),(R Z5634 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3166,(R (R (R Z6993 u34 34) u98 98) u104 104),Z3166,Z3166⟩⟩,⟨⟨Z828,Z4244,Z828,Z828⟩,⟨(R u91 Z1580 91),Z4997,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2477,Z5986,Z2477,Z2477⟩,⟨Z3292,(R Z7165 u71 71),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3313,(R Z7362 u104 104),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4324,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1625,Z5071,Z1625,Z1625⟩,⟨(R u52 Z2597 52),(R (R Z6062 u34 34) u98 98),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R Z297 u69 69),Z3550,Z7679,(R Z297 u69 69)⟩,⟨(R u85 Z1175 85),(R Z4608 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1894 101),(R Z5188 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2821,(R (R Z6551 u34 34) u98 98),Z2821,Z2821⟩⟩,⟨⟨Z644,Z3795,Z644,Z644⟩,⟨(R u91 Z1383 91),(R Z4787 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2256 108),Z5431,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2974 121),(R Z6861 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z771 u71 71),(R Z4048 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1518,(R (R Z4885 u8 8) u56 56),Z1518,Z1518⟩,⟨Z2382,(R Z5748 u56 56),Z2382,Z2382⟩,⟨Z3199,(R Z7056 u71 71),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,Z7431,(R u1 Z92 1)⟩,⟨Z1021,Z4404,Z1021,Z1021⟩,⟨Z1646,Z5102,Z1646,Z1646⟩,⟨(R u52 Z2657 52),(R Z6160 u71 71),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3604,(R (R Z7739 u34 34) u98 98),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1228,(R Z4680 u56 56),Z1228,Z1228⟩,⟨(R u37 Z1969 37),Z5240,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2853,(R Z6610 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z675,Z3835,Z675,Z675⟩,⟨(R u27 Z1400 27),(R Z4807 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2272 108),Z5488,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6898 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z796,Z4128,Z796,Z796⟩,⟨Z1536,Z4907,Z1536,Z1536⟩,⟨Z2427,(R Z5785 u56 56),Z2427,Z2427⟩,⟨Z3234,(R (R (R Z7108 u34 34) u71 71) u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3432,Z7458,(R (R Z164 u2 2) u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4468,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5131,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2722 u21 21),(R (R Z6312 u34 34) u98 98),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u27 Z531 27),Z3689,(R (R Z7768 u34 34) u98 98),(R u27 Z531 27)⟩,⟨Z1247,(R Z4745 u8 8),Z1247,Z1247⟩,⟨(R u57 Z2076 57),(R Z5308 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2915 57),(R Z6737 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z691,Z3876,Z691,Z691⟩,⟨Z1447,(R (R Z4834 u8 8) u56 56),Z1447,Z1447⟩,⟨(R u101 Z2311 101),Z5589,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3123 57),Z6944,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z815,Z4196,Z815,Z815⟩,⟨Z1552,(R Z4933 u56 56),Z1552,Z1552⟩,⟨Z2450,(R Z5859 u56 56),Z2450,Z2450⟩,⟨Z3267,(R (R (R Z7136 u34 34) u71 71) u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z192,Z3472,(R (R Z7643 u34 34) u98 98),Z192⟩,⟨(R u85 Z1130 85),(R Z4540 u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u52 Z1824 52),Z5165,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6496 u34 34) u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z590 u44 44),Z3745,(R Z7810 u104 104),(R Z590 u44 44)⟩,⟨(R u10 Z1319 10),(R Z4767 u8 8),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R Z2193 u44 44),Z5375,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2941 121),(R Z6821 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z724,(R Z3988 u8 8),Z724,Z724⟩,⟨Z1502,(R Z4862 u8 8),Z1502,Z1502⟩,⟨(R Z2355 u38 38),(R Z5649 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3174,(R (R Z6999 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4264,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1590 91),(R Z5017 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),(R (R Z5992 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3296,(R (R Z7333 u34 34) u98 98),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R Z7372 u104 104),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z4352,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1630,Z5077,Z1630,Z1630⟩,⟨Z2636,Z6084,Z2636,Z2636⟩⟩,⟨⟨(R Z323 u8 8),Z3575,(R (R Z7691 u34 34) u98 98),(R Z323 u8 8)⟩,⟨Z1183,Z4624,Z1183,Z1183⟩,⟨(R u101 Z1899 101),Z5192,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2830 u56 56),(R (R Z6559 u34 34) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z654,Z3810,Z654,Z654⟩,⟨(R u91 Z1388 91),(R Z4792 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2260 108),Z5437,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2978 121),Z6875,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4072,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1524,(R (R Z4890 u8 8) u56 56),Z1524,Z1524⟩,⟨Z2394,Z5767,Z2394,Z2394⟩,⟨Z3203,(R Z7065 u71 71),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3376,Z7438,(R u1 Z103 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4420,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1650,Z5110,Z1650,Z1650⟩,⟨(R u52 Z2667 52),(R (R Z6253 u34 34) u98 98),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u10 Z463 10),Z3619,(R (R (R Z7745 u34 34) u98 98) u104 104),(R u10 Z463 10)⟩,⟨Z1235,(R Z4696 u56 56),Z1235,Z1235⟩,⟨(R u37 Z1973 37),Z5244,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2857,Z6678,Z2857,Z2857⟩⟩,⟨⟨Z679,Z3854,Z679,Z679⟩,⟨(R u27 Z1404 27),(R Z4811 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,Z5500,Z2276,Z2276⟩,⟨(R u52 Z3070 52),Z6921,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R Z802 u8 8),Z4144,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1540,Z4913,Z1540,Z1540⟩,⟨Z2431,(R Z5803 u56 56),Z2431,Z2431⟩,⟨Z3245,(R Z7115 u71 71),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z178,Z3443,(R Z7465 u104 104),Z178⟩,⟨(R u18 Z1108 18),Z4484,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1786,Z5136,Z1786,Z1786⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6332,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3694,(R Z7774 u104 104),(R u91 Z548 91)⟩,⟨Z1251,(R Z4751 u8 8),Z1251,Z1251⟩,⟨(R u121 Z2102 121),Z5317,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),(R Z6743 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z701,Z3882,Z701,Z701⟩,⟨(R Z1473 u21 21),(R Z4842 u8 8),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2320 101),Z5596,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),(R Z6974 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z820,Z4216,Z820,Z820⟩,⟨(R u27 Z1559 27),(R Z4962 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2462 108),(R Z5871 u56 56),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3274,(R Z7143 u71 71),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3489,(R (R Z7649 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1137,Z4556,Z1137,Z1137⟩,⟨(R u108 Z1853 108),Z5173,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2790,(R (R Z6534 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨Z608,Z3750,Z7836,Z608⟩,⟨(R Z1355 u82 82),(R Z4773 u8 8),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2198 108),Z5379,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2945 121),(R (R Z6839 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z732,(R Z4004 u8 8),Z732,Z732⟩,⟨Z1506,(R Z4866 u8 8),Z1506,Z1506⟩,⟨Z2367,Z5671,Z2367,Z2367⟩,⟨Z3180,Z7004,Z3180,Z3180⟩⟩,⟨⟨(R u18 Z898 18),Z4280,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u91 Z1597 91),(R Z5038 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2529 121),Z6006,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3300,Z7340,Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3305,(R (R Z7353 u34 34) u98 98),(R u1 Z10 1)⟩,⟨(R u18 (R Z908 u2 2) 18),Z4296,(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨Z1616,Z5059,Z1616,Z1616⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6032 u71 71),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3539,Z7655,(R (R Z272 u2 2) u38 38)⟩,⟨Z1155,(R Z4576 u56 56),Z1155,Z1155⟩,⟨(R u37 Z1883 37),Z5178,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2800,(R (R (R Z6539 u34 34) u98 98) u104 104),Z2800,Z2800⟩⟩,⟨⟨Z618,Z3757,Z618,Z618⟩,⟨(R u27 Z1372 27),(R (R Z4780 u8 8) u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2222,Z5403,Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R (R Z6846 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z747,(R Z4024 u8 8),Z747,Z747⟩,⟨Z1511,(R Z4874 u8 8),Z1511,Z1511⟩,⟨Z2375,(R Z5694 u56 56),Z2375,Z2375⟩,⟨Z3192,(R Z7014 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3339,Z7387,(R (R u65 Z34 65) u69 69)⟩,⟨(R u18 Z1000 18),Z4363,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1636,(R Z5084 u56 56),Z1636,Z1636⟩,⟨(R Z2645 u116 116),(R Z6126 u71 71),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z393,Z3593,Z7699,Z393⟩,⟨Z1203,Z4656,Z1203,Z1203⟩,⟨(R u101 Z1941 101),Z5216,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2838,(R (R Z6566 u34 34) u98 98),Z2838,Z2838⟩⟩,⟨⟨(R Z668 u69 69),Z3817,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1393 91),(R Z4800 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2265 108),Z5443,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2998,(R Z6886 u71 71),Z2998,Z2998⟩⟩,⟨⟨Z781,Z4096,Z781,Z781⟩,⟨Z1529,(R Z4897 u8 8),Z1529,Z1529⟩,⟨Z2407,Z5776,Z2407,Z2407⟩,⟨Z3208,(R Z7073 u71 71),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,(R (R Z7447 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R u85 Z1070 85),Z4440,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1655,Z5121,Z1655,Z1655⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6264 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3649,(R (R Z7757 u34 34) u98 98),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1240,(R Z4716 u56 56),Z1240,Z1240⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5264 u56 56),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2900,(R (R Z6721 u34 34) u98 98),Z2900,Z2900⟩⟩,⟨⟨(R u10 Z684 10),Z3863,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1425 91),(R (R Z4822 u8 8) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2290 37),Z5508,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3100 u116 116),Z6927,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z807,Z4164,Z807,Z807⟩,⟨Z1545,Z4919,Z1545,Z1545⟩,⟨Z2437,(R Z5847 u56 56),Z2437,Z2437⟩,⟨Z3258,(R Z7126 u71 71),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z185,Z3456,Z7477,Z185⟩,⟨(R u18 Z1113 18),Z4512,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z1808,Z5147,Z1808,Z1808⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6456 u34 34) u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3718,Z7788,(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4758 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u10 Z2136 10),Z5341,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2934 121),(R Z6771 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z712,Z3890,Z712,Z712⟩,⟨(R u85 Z1482 85),(R Z4853 u8 8),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2342,Z5607,Z2342,Z2342⟩,⟨Z3155,Z6986,Z3155,Z3155⟩⟩,⟨⟨Z825,Z4236,Z825,Z825⟩,⟨(R u27 Z1570 27),Z4992,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2471,Z5968,Z2471,Z2471⟩,⟨(R Z3285 u56 56),(R (R Z7151 u71 71) u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3310,(R (R Z7359 u34 34) u98 98),(R u1 Z17 1)⟩,⟨(R u27 Z951 27),Z4312,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1621,Z5066,Z1621,Z1621⟩,⟨(R (R Z2592 u82 82) u98 98),Z6056,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩⟩,⟨⟨(R Z294 u69 69),Z3546,(R Z7664 u104 104),(R Z294 u69 69)⟩,⟨(R Z1170 u21 21),Z4596,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1890 101),Z5184,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,(R (R Z6548 u34 34) u98 98),Z2804,Z2804⟩⟩,⟨⟨Z640,Z3763,Z640,Z640⟩,⟨(R u91 Z1380 91),(R Z4784 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2253 108),Z5409,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2954 57),(R Z6857 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z754,(R (R Z4036 u8 8) u56 56),Z754,Z754⟩,⟨Z1515,(R Z4882 u8 8),Z1515,Z1515⟩,⟨Z2379,Z5737,Z2379,Z2379⟩,⟨Z3196,Z7026,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,(R Z7426 u104 104),(R u1 Z89 1)⟩,⟨(R u52 (R u18 Z1004 18) 52),Z4384,(R u52 (R u18 Z1004 18) 52),(R u52 (R u18 Z1004 18) 52)⟩,⟨Z1643,Z5091,Z1643,Z1643⟩,⟨(R u52 Z2651 52),(R (R (R Z6132 u34 34) u71 71) u98 98),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3599,(R (R Z7735 u34 34) u98 98),(R (R Z403 u71 71) u104 104)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4668,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1960 37),Z5237,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2843,Z6584,Z2843,Z2843⟩⟩,⟨⟨(R u10 Z672 10),Z3825,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1397 27),(R Z4804 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2269 108),Z5463,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6892 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z789,Z4112,Z789,Z789⟩,⟨Z1533,(R Z4901 u8 8),Z1533,Z1533⟩,⟨Z2418,Z5782,Z2418,Z2418⟩,⟨Z3219,(R Z7080 u71 71),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z149,Z3412,(R (R Z7452 u34 34) u98 98),Z149⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4456 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5127,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2708 37),(R (R Z6309 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z512,Z3666,(R (R Z7762 u34 34) u98 98),Z512⟩,⟨Z1244,Z4732,Z1244,Z1244⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5297,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2909 u104 104),Z6729,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u10 Z688 10),Z3873,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1429 91),(R Z4828 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2304 101),(R Z5568 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3112 57),(R Z6938 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z812,Z4180,Z812,Z812⟩,⟨Z1549,Z4929,Z1549,Z1549⟩,⟨Z2444,Z5854,Z2444,Z2444⟩,⟨Z3263,(R (R (R Z7132 u34 34) u71 71) u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z189,Z3465,Z7486,Z189⟩,⟨(R u85 Z1124 85),Z4528,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1815,Z5156,Z1815,Z1815⟩,⟨Z2771,Z6476,Z2771,Z2771⟩⟩,⟨⟨(R u10 Z576 10),Z3724,(R Z7806 u104 104),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4764 u8 8) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2168 u74 74) u98 98),Z5363,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2938 121),Z6787,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z720 u74 74),(R Z3979 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1496,(R Z4857 u8 8),Z1496,Z1496⟩,⟨(R Z2351 u38 38),Z5636,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3168,(R (R Z6995 u34 34) u98 98),Z3168,Z3168⟩⟩,⟨⟨Z829,Z4252,Z829,Z829⟩,⟨(R u91 Z1584 91),Z4999,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2480 108),(R (R Z5989 u34 34) u98 98),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3293,Z7296,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3314,Z7364,(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4328,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1626,Z5072,Z1626,Z1626⟩,⟨(R u52 Z2600 52),(R (R Z6063 u34 34) u98 98),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R Z298 u69 69),Z3551,Z7680,(R Z298 u69 69)⟩,⟨(R u85 Z1176 85),Z4612,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1895 101),(R Z5189 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,(R (R Z6552 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z647,Z3799,Z647,Z647⟩,⟨(R u91 Z1384 91),(R Z4788 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2257 108),Z5432,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2975 121),(R Z6862 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4052,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1520,(R Z4886 u8 8),Z1520,Z1520⟩,⟨Z2388,(R Z5749 u56 56),Z2388,Z2388⟩,⟨Z3200,(R (R (R Z7058 u34 34) u71 71) u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3372,Z7432,(R u1 Z99 1)⟩,⟨Z1032,(R Z4408 u56 56),Z1032,Z1032⟩,⟨Z1647,Z5103,Z1647,Z1647⟩,⟨(R u52 Z2661 52),Z6248,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3613,(R (R Z7740 u34 34) u98 98),(R u65 Z443 65)⟩,⟨Z1232,Z4684,Z1232,Z1232⟩,⟨(R u37 Z1970 37),Z5241,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2854,(R Z6612 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u10 Z676 10),Z3837,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1401 27),(R Z4808 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2273 108),(R Z5490 u56 56),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6899 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4133,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1537,Z4908,Z1537,Z1537⟩,⟨Z2428,Z5788,Z2428,Z2428⟩,⟨Z3239,(R Z7109 u71 71),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3434,Z7459,(R (R Z167 u2 2) u8 8)⟩,⟨Z1095,Z4472,Z1095,Z1095⟩,⟨Z1765,Z5133,Z1765,Z1765⟩,⟨(R u101 Z2729 101),Z6313,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3690,(R Z7770 u104 104),(R u91 Z541 91)⟩,⟨Z1248,(R Z4746 u8 8),Z1248,Z1248⟩,⟨(R u121 Z2093 121),(R Z5309 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2917 57),(R (R (R Z6738 u34 34) u71 71) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z695,Z3879,Z695,Z695⟩,⟨(R Z1468 u21 21),(R Z4836 u8 8),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u101 Z2313 101),Z5591,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),Z6945,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z817,Z4200,Z817,Z817⟩,⟨Z1553,Z4934,Z1553,Z1553⟩,⟨Z2451,(R Z5863 u56 56),Z2451,Z2451⟩,⟨Z3268,(R Z7139 u71 71),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z193,Z3473,(R (R (R Z7644 u34 34) u98 98) u104 104),Z193⟩,⟨(R u85 Z1131 85),Z4544,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1825,Z5167,Z1825,Z1825⟩,⟨(R Z2778 u38 38),Z6498,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z596,Z3746,(R Z7811 u104 104),Z596⟩,⟨(R u18 (R u10 Z1321 10) 18),(R Z4768 u8 8),(R u18 (R u10 Z1321 10) 18),(R u18 (R u10 Z1321 10) 18)⟩,⟨(R Z2194 u44 44),Z5376,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2942 121),Z6823,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z726,(R Z3991 u8 8),Z726,Z726⟩,⟨Z1503,(R Z4863 u8 8),Z1503,Z1503⟩,⟨Z2361,(R Z5659 u56 56),Z2361,Z2361⟩,⟨Z3175,(R (R Z7000 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4268,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1591 91),Z5020,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2519 121),Z5994,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3297,(R Z7335 u104 104),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R Z7374 u104 104),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),(R Z4355 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1631,Z5078,Z1631,Z1631⟩,⟨Z2639,(R Z6106 u71 71),Z2639,Z2639⟩⟩,⟨⟨(R Z324 u8 8),Z3578,(R (R Z7692 u34 34) u98 98),(R Z324 u8 8)⟩,⟨(R u85 Z1187 85),Z4632,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1901 101),Z5193,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2831 u56 56),(R (R Z6560 u34 34) u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z656,Z3811,Z656,Z656⟩,⟨(R u91 Z1389 91),(R Z4793 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2261 108),Z5438,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2979 121),Z6877,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4076,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1525,(R Z4892 u8 8),Z1525,Z1525⟩,⟨Z2398,(R Z5770 u56 56),Z2398,Z2398⟩,⟨Z3204,(R Z7066 u71 71),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3378,Z7441,(R u1 Z104 1)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4424,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1651,Z5113,Z1651,Z1651⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R Z6254 u34 34) u98 98),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R u10 Z471 10),Z3620,(R (R (R Z7746 u34 34) u98 98) u104 104),(R u10 Z471 10)⟩,⟨Z1236,Z4700,Z1236,Z1236⟩,⟨(R u37 Z1974 37),Z5245,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2858,Z6688,Z2858,Z2858⟩⟩,⟨⟨Z680,Z3858,Z680,Z680⟩,⟨(R u91 Z1421 91),(R Z4812 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),(R Z5504 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3075 u44 44),(R (R Z6922 u34 34) u98 98),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z803 u8 8),Z4148,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1541,Z4915,Z1541,Z1541⟩,⟨Z2432,Z5805,Z2432,Z2432⟩,⟨Z3246,(R Z7116 u71 71),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z179,Z3445,(R Z7466 u104 104),Z179⟩,⟨Z1109,Z4488,Z1109,Z1109⟩,⟨Z1787,Z5138,Z1787,Z1787⟩,⟨(R u101 Z2738 101),Z6452,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3696,(R Z7775 u104 104),(R u91 Z550 91)⟩,⟨Z1252,(R Z4752 u8 8),Z1252,Z1252⟩,⟨(R u121 Z2106 121),Z5321,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),(R Z6745 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z705,Z3883,Z705,Z705⟩,⟨(R u85 Z1475 85),(R (R Z4845 u8 8) u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2322 101),Z5599,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),Z6976,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z821,Z4220,Z821,Z821⟩,⟨(R u27 Z1560 27),Z4979,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2464,Z5953,Z2464,Z2464⟩,⟨Z3276,(R (R Z7146 u71 71) u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z247,Z3491,(R (R Z7650 u34 34) u98 98),Z247⟩,⟨Z1141,Z4560,Z1141,Z1141⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5174 u56 56),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2792,(R (R Z6535 u34 34) u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u108 Z609 108),Z3752,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1356 u74 74),(R Z4774 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2201 108),Z5380,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2946,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z733,(R Z4008 u8 8),Z733,Z733⟩,⟨Z1507,(R Z4867 u8 8),Z1507,Z1507⟩,⟨Z2368,Z5674,Z2368,Z2368⟩,⟨Z3181,Z7008,Z3181,Z3181⟩⟩,⟨⟨(R u18 Z901 18),Z4284,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u91 Z1598 91),Z5040,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2537,Z6010,Z2537,Z2537⟩,⟨Z3301,Z7341,Z3301,Z3301⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3307,(R (R (R Z7354 u34 34) u98 98) u104 104),(R u1 Z11 1)⟩,⟨(R u18 (R Z909 u2 2) 18),(R Z4300 u56 56),(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨Z1617,Z5060,Z1617,Z1617⟩,⟨(R (R Z2589 u82 82) u116 116),Z6040,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩⟩,⟨⟨Z285,Z3540,Z7657,Z285⟩,⟨Z1156,Z4580,Z1156,Z1156⟩,⟨(R u37 Z1885 37),(R Z5179 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2801,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z621,Z3758,Z621,Z621⟩,⟨(R u27 Z1377 27),(R Z4781 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2250 108),(R Z5404 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2951 57),(R (R Z6847 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z749,(R Z4027 u8 8),Z749,Z749⟩,⟨Z1512,(R Z4876 u8 8),Z1512,Z1512⟩,⟨Z2376,(R Z5713 u56 56),Z2376,Z2376⟩,⟨Z3193,(R Z7015 u104 104),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3341,Z7390,(R u65 Z62 65)⟩,⟨(R u18 Z1001 18),Z4364,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1640,Z5085,Z1640,Z1640⟩,⟨Z2646,(R (R (R Z6129 u34 34) u71 71) u98 98),Z2646,Z2646⟩⟩,⟨⟨Z396,Z3595,Z7724,Z396⟩,⟨Z1206,(R Z4659 u56 56),Z1206,Z1206⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5218 u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2839,(R Z6570 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R Z669 u69 69),Z3818,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1394,(R Z4801 u8 8),Z1394,Z1394⟩,⟨(R u108 Z2266 108),Z5452,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6889 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z783,Z4100,Z783,Z783⟩,⟨Z1530,(R (R Z4898 u8 8) u56 56),Z1530,Z1530⟩,⟨Z2411,Z5778,Z2411,Z2411⟩,⟨Z3209,(R (R Z7074 u71 71) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3386,(R (R Z7448 u34 34) u98 98),(R u65 Z130 65)⟩,⟨(R u85 Z1073 85),Z4444,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1656,Z5122,Z1656,Z1656⟩,⟨Z2700,Z6276,Z2700,Z2700⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3661,(R (R Z7758 u34 34) u98 98),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1241,(R Z4720 u56 56),Z1241,Z1241⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5273 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6723 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z685,Z3864,Z685,Z685⟩,⟨(R u91 Z1426 91),(R Z4823 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2291 37),(R Z5538 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3105,Z6931,Z3105,Z3105⟩⟩,⟨⟨Z808,Z4168,Z808,Z808⟩,⟨Z1546,Z4924,Z1546,Z1546⟩,⟨Z2438,(R Z5848 u56 56),Z2438,Z2438⟩,⟨Z3259,(R (R (R Z7128 u34 34) u71 71) u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z186,Z3460,Z7478,Z186⟩,⟨(R u18 Z1114 18),Z4516,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z1812,Z5151,Z1812,Z1812⟩,⟨Z2753,Z6458,Z2753,Z2753⟩⟩,⟨⟨Z560,Z3719,Z7789,Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4759 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2138 u34 34) u44 44),Z5342,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u121 Z2935 121),Z6773,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z713,Z3891,Z713,Z713⟩,⟨Z1483,(R Z4854 u8 8),Z1483,Z1483⟩,⟨Z2345,(R Z5613 u56 56),Z2345,Z2345⟩,⟨Z3158,Z6989,Z3158,Z3158⟩⟩,⟨⟨Z826,(R Z4239 u56 56),Z826,Z826⟩,⟨(R u27 Z1571 27),Z4993,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2473 108),Z5970,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R Z3288 u56 56),(R Z7158 u71 71),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3311,(R (R Z7360 u34 34) u98 98),(R (R u1 Z18 1) u2 2)⟩,⟨(R u27 Z954 27),Z4319,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1622,Z5068,Z1622,Z1622⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6060,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3547,(R Z7665 u104 104),(R Z295 u69 69)⟩,⟨Z1173,Z4600,Z1173,Z1173⟩,⟨(R u101 Z1891 101),Z5185,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,(R (R Z6549 u34 34) u98 98),Z2805,Z2805⟩⟩,⟨⟨Z642,Z3793,Z642,Z642⟩,⟨(R u91 Z1381 91),(R Z4785 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2254 108),(R Z5412 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2956 57),(R Z6858 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z757,(R Z4040 u8 8),Z757,Z757⟩,⟨Z1516,(R Z4883 u8 8),Z1516,Z1516⟩,⟨Z2380,(R Z5739 u56 56),Z2380,Z2380⟩,⟨Z3197,Z7028,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3355,Z7428,(R u1 Z90 1)⟩,⟨(R u52 (R u18 Z1005 18) 52),Z4388,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z1644,Z5096,Z1644,Z1644⟩,⟨(R u52 Z2655 52),(R (R Z6138 u71 71) u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3602,(R (R Z7736 u34 34) u98 98),(R (R Z404 u71 71) u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4672,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1961 37),Z5238,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2845,Z6598,Z2845,Z2845⟩⟩,⟨⟨Z673,Z3830,Z673,Z673⟩,⟨(R u27 Z1398 27),(R Z4805 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2270 108),(R Z5469 u56 56),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6893 u71 71) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z790,Z4116,Z790,Z790⟩,⟨Z1534,Z4904,Z1534,Z1534⟩,⟨Z2420,(R Z5783 u56 56),Z2420,Z2420⟩,⟨Z3232,(R Z7081 u71 71),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3413,(R Z7453 u104 104),(R (R Z162 u2 2) u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4460,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5128,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2712 37),(R (R Z6310 u34 34) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3668,(R (R Z7766 u34 34) u98 98),(R u27 Z518 27)⟩,⟨Z1245,(R Z4733 u8 8),Z1245,Z1245⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5299 u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2910 u104 104) u116 116),Z6730,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z689 10),Z3874,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1430 91),(R Z4831 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2307 101),(R Z5583 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3117 57),Z6940,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z813,Z4184,Z813,Z813⟩,⟨Z1550,Z4930,Z1550,Z1550⟩,⟨Z2445,(R Z5857 u56 56),Z2445,Z2445⟩,⟨Z3264,(R (R (R Z7134 u34 34) u71 71) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z190,Z3469,(R (R Z7633 u34 34) u98 98),Z190⟩,⟨(R u85 Z1125 85),Z4532,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1817,Z5159,Z1817,Z1817⟩,⟨(R (R Z2774 u38 38) u56 56),Z6484,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z577 10),Z3742,(R Z7807 u104 104),(R u10 Z577 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4765 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,Z5366,Z2170,Z2170⟩,⟨(R u121 Z2939 121),Z6792,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z722 u74 74),(R Z3980 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1500,(R Z4860 u8 8),Z1500,Z1500⟩,⟨(R Z2353 u38 38),(R Z5639 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3172,(R (R Z6996 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z830,Z4256,Z830,Z830⟩,⟨(R u91 Z1585 91),Z5000,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2485 u104 104),(R (R Z5990 u34 34) u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3294,(R (R Z7297 u34 34) u98 98),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3315,Z7367,(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z4332,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1628,Z5075,Z1628,Z1628⟩,⟨(R u52 Z2604 52),(R (R Z6064 u34 34) u98 98),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R Z321 u8 8),Z3572,(R (R Z7688 u34 34) u98 98),(R Z321 u8 8)⟩,⟨(R u85 Z1178 85),Z4616,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1896 101),Z5190,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2827 u56 56),(R (R Z6557 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z648,Z3803,Z648,Z648⟩,⟨(R u91 Z1385 91),(R Z4789 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2258 108),Z5435,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2976 121),Z6869,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z773,Z4060,Z773,Z773⟩,⟨Z1521,(R Z4887 u8 8),Z1521,Z1521⟩,⟨Z2389,Z5760,Z2389,Z2389⟩,⟨Z3201,(R Z7059 u71 71),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3373,(R (R Z7434 u34 34) u98 98),(R u1 Z100 1)⟩,⟨(R Z1036 u82 82),Z4412,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1648,Z5107,Z1648,Z1648⟩,⟨(R u52 Z2662 52),Z6250,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3614,(R (R (R Z7742 u34 34) u98 98) u104 104),(R u65 Z450 65)⟩,⟨Z1233,Z4688,Z1233,Z1233⟩,⟨(R u37 Z1971 37),Z5242,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2855,(R Z6620 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u10 Z677 10),Z3839,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1402 27),(R (R Z4809 u8 8) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2274 108),(R Z5495 u56 56),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3052,Z6917,Z3052,Z3052⟩⟩,⟨⟨(R Z799 u8 8),Z4135,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1538,Z4909,Z1538,Z1538⟩,⟨Z2429,Z5796,Z2429,Z2429⟩,⟨Z3240,(R (R Z7110 u71 71) u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z173,Z3437,(R Z7462 u104 104),Z173⟩,⟨(R u18 Z1106 18),Z4476,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1773,(R Z5134 u56 56),Z1773,Z1773⟩,⟨(R u101 Z2732 101),(R Z6318 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3691,(R Z7771 u104 104),(R u91 Z544 91)⟩,⟨Z1249,(R (R Z4747 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u121 Z2096 121),Z5314,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2924 57),(R Z6739 u71 71),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z699,Z3880,Z699,Z699⟩,⟨(R Z1469 u21 21),(R Z4837 u8 8),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2316 101),Z5593,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),Z6971,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z818,Z4204,Z818,Z818⟩,⟨(R u27 Z1554 27),Z4935,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2455,(R Z5869 u56 56),Z2455,Z2455⟩,⟨Z3270,(R Z7140 u71 71),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3475,(R (R Z7646 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1135,Z4548,Z1135,Z1135⟩,⟨(R u52 Z1828 52),Z5171,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6522,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3747,(R Z7816 u104 104),(R u108 Z598 108)⟩,⟨(R u18 (R u10 Z1324 10) 18),(R Z4769 u8 8),(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨(R Z2195 u44 44),Z5377,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2943 121),Z6827,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z728,(R Z3996 u8 8),Z728,Z728⟩,⟨Z1504,(R (R Z4864 u8 8) u56 56),Z1504,Z1504⟩,⟨Z2362,Z5661,Z2362,Z2362⟩,⟨Z3178,(R Z7001 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u18 Z894 18),Z4272,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u91 Z1592 91),Z5029,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2523 121),(R Z5998 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3298,Z7337,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R Z7375 u104 104),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),(R Z4356 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1632,Z5081,Z1632,Z1632⟩,⟨(R Z2641 u116 116),(R Z6108 u71 71),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z326,Z3579,(R (R Z7694 u34 34) u98 98),Z326⟩,⟨(R u85 Z1189 85),(R Z4636 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5202,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2833,(R (R Z6562 u34 34) u98 98),Z2833,Z2833⟩⟩,⟨⟨Z660,Z3813,Z660,Z660⟩,⟨(R u91 Z1390 91),(R (R Z4795 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2262 108),(R Z5439 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2980 121),Z6881,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z777,Z4080,Z777,Z777⟩,⟨Z1526,(R Z4893 u8 8),Z1526,Z1526⟩,⟨Z2401,Z5773,Z2401,Z2401⟩,⟨Z3205,(R Z7070 u71 71),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,Z7442,(R u65 Z116 65)⟩,⟨(R Z1040 u116 116),Z4428,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1652,Z5115,Z1652,Z1652⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R Z6255 u34 34) u98 98),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨(R u10 Z472 10),Z3642,(R (R (R Z7747 u34 34) u98 98) u104 104),(R u10 Z472 10)⟩,⟨Z1237,Z4704,Z1237,Z1237⟩,⟨(R u101 Z1995 101),(R Z5254 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2887,(R Z6713 u71 71),Z2887,Z2887⟩⟩,⟨⟨Z681,Z3859,Z681,Z681⟩,⟨(R u91 Z1422 91),(R Z4816 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2281 37),(R Z5505 u56 56),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u108 Z3090 108),Z6923,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z804,Z4152,Z804,Z804⟩,⟨Z1542,Z4916,Z1542,Z1542⟩,⟨Z2433,(R Z5819 u56 56),Z2433,Z2433⟩,⟨Z3247,(R (R (R Z7118 u34 34) u71 71) u98 98),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z180,Z3446,(R Z7467 u104 104),Z180⟩,⟨Z1110,Z4496,Z1110,Z1110⟩,⟨Z1788,Z5139,Z1788,Z1788⟩,⟨(R u101 Z2740 101),(R (R Z6453 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3707,Z7782,(R u91 Z554 91)⟩,⟨Z1253,(R Z4753 u8 8),Z1253,Z1253⟩,⟨Z2112,(R Z5323 u56 56),Z2112,Z2112⟩,⟨(R u121 Z2931 121),(R Z6746 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z706,Z3884,Z706,Z706⟩,⟨Z1476,(R Z4846 u8 8),Z1476,Z1476⟩,⟨Z2325,Z5601,Z2325,Z2325⟩,⟨(R u121 Z3143 121),Z6977,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z822,Z4224,Z822,Z822⟩,⟨(R u27 Z1564 27),Z4980,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2465,(R Z5958 u71 71),Z2465,Z2465⟩,⟨Z3277,(R (R Z7147 u71 71) u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3495,(R (R Z7651 u34 34) u98 98),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R Z1147 u82 82),Z4564,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1879 37),Z5175,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2794,(R (R Z6536 u34 34) u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u108 Z610 108),Z3754,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z4776 u8 8),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2203 108),Z5381,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2947 57),(R (R Z6842 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z735,(R Z4012 u8 8),Z735,Z735⟩,⟨Z1508,(R Z4869 u8 8),Z1508,Z1508⟩,⟨Z2369,Z5675,Z2369,Z2369⟩,⟨Z3186,(R Z7010 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u18 (R Z904 u2 2) 18),Z4288,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨Z1603,(R Z5043 u56 56),Z1603,Z1603⟩,⟨Z2541,Z6018,Z2541,Z2541⟩,⟨Z3302,(R (R Z7343 u34 34) u98 98),Z3302,Z3302⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39825 ok39825)
