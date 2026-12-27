import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s19407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862999539014284247086) (lf 57349) (lf 57349)) (node (lf 1342130966160048162) (lf 108861181181966) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 1826911) (lf 3178773)) (node (node (lf 95667109314694) (lf 806229005090111500) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361316282518) (lf 120958896275516) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9076870067985174806694) (lf 3178861)) (node (node (lf 1286173) (lf 16577691740) (lf 1286173) (lf 1286173)) (lf 9298023808193998979228) (lf 1144045712696983726) (lf 1144050654123114616)) (node (node (lf 7010483411371519295630) (lf 8560181037701221892104) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 6375989319) (lf 2072701) (lf 139654620758136))) (node (node (node (lf 872488965) (lf 9298194936729743179822) (lf 872488965) (lf 872488965)) (node (lf 15906218125) (lf 8191048004439824875540) (lf 15906218125) (lf 15906218125)) (lf 1144037465621479582) (lf 3408169)) (node (node (lf 117110136283283) (lf 1153019920293822476) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416524441) (lf 129757136912476) (lf 12416524441) (lf 12416524441)) (lf 16712016101) (lf 3449251)) (node (node (lf 33537050976269) (lf 1062971569863491678) (lf 33537050976269) (lf 33537050976269)) (lf 1581121) (lf 2056419) (lf 109961766567966)) (node (node (lf 106113677910173) (lf 8707908112678497615880) (lf 106113677910173) (lf 106113677910173)) (lf 121510330785941) (lf 9335178535360133824700) (lf 9150422815860589019164))) (node (node (node (lf 13356032135) (lf 9371981940512506298464) (lf 13356032135) (lf 13356032135)) (node (lf 167130062766124) (lf 8560280123490093989908) (lf 167130062766124) (lf 167130062766124)) (lf 15101304993) (lf 3408183)) (node (node (lf 10671546515) (lf 16577101844) (lf 10671546515) (lf 10671546515)) (lf 35738222026805) (lf 16846282987) (lf 11678081070)) (node (node (lf 103914654638221) (lf 78074452492296) (lf 103914654638221) (lf 103914654638221)) (lf 15302557896) (lf 16980549861) (lf 109962706092076)) (node (node (lf 15235080355) (lf 8191048000041778364428) (lf 15235080355) (lf 15235080355)) (lf 6376104027) (lf 70927023841345) (lf 8486285992607378423848))) (node (node (node (lf 1269899) (lf 9127780360) (lf 1269899) (lf 1269899)) (node (lf 9002857885867424759956) (lf 8560289133987883630618) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876195) (lf 3244363)) (node (node (lf 828750302635278484) (lf 12013797408) (lf 828750302635278484) (lf 828750302635278484)) (lf 95509714830349899919622172) (lf 1957999) (lf 900806796221415454)) (node (node (lf 52229017165851) (lf 8191047997842755108872) (lf 52229017165851) (lf 52229017165851)) (lf 15638012103) (lf 9445854497302812360888) (lf 105565196386356)) (node (node (lf 11745435815) (lf 5682263785514463297550) (lf 11745435815) (lf 11745435815)) (lf 12839492374438441861204) (lf 3383707) (lf 9372080988917983051816)))) (node (node (node (node (lf 155655) (lf 7084387489496965791790) (lf 155655) (lf 155655)) (node (lf 499757) (lf 8781541969884674048014) (lf 499757) (lf 499757)) (lf 52232909938719) (lf 3375385)) (node (node (lf 1812111379) (lf 891811141905858572) (lf 1812111379) (lf 1812111379)) (node (lf 4362543145) (lf 130854501072956) (lf 4362543145) (lf 4362543145)) (lf 57731273498665) (lf 3342701)) (node (node (lf 51129505521691) (lf 15570231400) (lf 51129505521691) (lf 51129505521691)) (lf 4228243487) (lf 1941737) (lf 95667712540696)) (node (node (lf 8191210140627843072142) (lf 122054918258696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 6375989263) (lf 68727329366109) (lf 8412471988117571960860))) (node (node (node (lf 1006706695) (lf 9150449850652492824628) (lf 1006706695) (lf 1006706695)) (node (lf 909359) (lf 8117288049742616723476) (lf 909359) (lf 909359)) (lf 70925010329693) (lf 3195179)) (node (node (lf 810733705035423890) (lf 1112492471583473678) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094124059) (lf 129757271130206) (lf 4094124059) (lf 4094124059)) (lf 16712016073) (lf 3219847)) (node (node (lf 88521223397517) (lf 1153049059969204328) (lf 88521223397517) (lf 88521223397517)) (lf 4362543137) (lf 1859763) (lf 109962437656616)) (node (node (lf 123705863938201) (lf 9445795890026731372552) (lf 123705863938201) (lf 123705863938201)) (lf 134705007206549) (lf 115457138711704186634616894) (lf 8486529180390187106332))) (node (node (node (lf 9740061028098481635332) (lf 9372063008604333998182) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 483379) (lf 7305757414586021543962) (lf 483379) (lf 483379)) (lf 6913040483) (lf 3178813)) (node (node (lf 14429642887) (lf 806232304564568090) (lf 14429642887) (lf 14429642887)) (lf 33539064504365) (lf 1639370194860933164) (lf 12886040640)) (node (node (lf 121506572181645) (lf 8781289765007005958152) (lf 121506572181645) (lf 121506572181645)) (lf 98531217821735768226848834) (lf 16443416757) (lf 136350985551916)) (node (node (lf 15369412771) (lf 8781370831999322030092) (lf 15369412771) (lf 15369412771)) (lf 8255135771) (lf 70926889590881) (lf 6862999535715749363752))) (node (node (node (lf 147337511141389) (lf 1112511162878771208) (lf 147337511141389) (lf 147337511141389)) (node (lf 1515687) (lf 9445624766435030515744) (lf 1515687) (lf 1515687)) (lf 16443613413) (lf 3178845)) (node (node (lf 1269787) (lf 1112518861070893088) (lf 1269787) (lf 1269787)) (lf 103916399665325) (lf 13503584176538450182190) (lf 837764098019508268)) (node (node (lf 105014166282395) (lf 9445426594857286320136) (lf 105014166282395) (lf 105014166282395)) (lf 15638012041) (lf 8523849851) (lf 109964048269376)) (node (node (lf 15503515811) (lf 81373390077966) (lf 15503515811) (lf 15503515811)) (lf 12839492374438441811996) (lf 3178765) (lf 9150368781461153497132)))) (node (node (node (node (lf 548883) (lf 9150449847353957941294) (lf 548883) (lf 548883)) (node (lf 7315365933) (lf 129751902421006) (lf 7315365933) (lf 7315365933)) (lf 123710025195679) (lf 3195163)) (node (node (lf 14161240211) (lf 9396215820) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 122059079008326) (lf 8120639529) (lf 8120639529)) (lf 66527500738633) (lf 3285391)) (node (node (lf 33537051025421) (lf 15972810803) (lf 33537051025421) (lf 33537051025421)) (lf 12953575583) (lf 111830139851395718072385586) (lf 126454038577176)) (node (node (lf 53330676293663) (lf 140746616209416) (lf 53330676293663) (lf 53330676293663)) (lf 14430150867) (lf 139105067049149) (lf 6862963500321660567580))) (node (node (node (lf 9597689991) (lf 9298023806540972556346) (lf 9597689991) (lf 9597689991)) (node (lf 131404458745999) (lf 8707709960891962720276) (lf 131404458745999) (lf 131404458745999)) (lf 1585337444088922144) (lf 3178801)) (node (node (lf 954862087519273109) (lf 990890333842407438) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 105016045559963) (lf 130857453863016) (lf 105016045559963) (lf 105016045559963)) (lf 1925227) (lf 3383707)) (node (node (lf 103914386186389) (lf 1153051258992459884) (lf 103914386186389) (lf 103914386186389)) (lf 141300197728417) (lf 8121131061) (lf 126455112319016)) (node (node (lf 1008911880453079196) (lf 5682263784414951669772) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 47834326425623) (lf 140203773386943) (lf 7895981169550786134046))) (node (node (node (lf 9740205152083657170948) (lf 806225706286743560) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1466515) (lf 120956614574106) (lf 1466515) (lf 1466515)) (lf 15369789603) (lf 3408193)) (node (node (lf 10330428900450345598996) (lf 16577151002) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723570860077) (lf 15906726117) (lf 864774700667502616)) (node (node (lf 8117288054694580748428) (lf 8117233999950018412552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 117661167575174) (lf 2040055) (lf 102266258800686)) (node (node (lf 98967590600866) (lf 120955675049996) (lf 98967590600866) (lf 98967590600866)) (lf 14832853147) (lf 14167680482238421270592) (lf 9297996775047603634216))) (node (node (node (lf 11543879818) (lf 1112516660436992008) (lf 11543879818) (lf 11543879818)) (node (lf 1466535) (lf 129753110380576) (lf 1466535) (lf 1466535)) (lf 61029942616135) (lf 3342685)) (node (node (lf 10404369013426366930962) (lf 1071960077420576828) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557138589) (lf 17114718443) (lf 864786795295408174)) (node (node (lf 105014166282383) (lf 9445453616455050592264) (lf 105014166282383) (lf 105014166282383)) (lf 745539) (lf 16980599003) (lf 138551351017536)) (node (node (lf 8486285992611741450374) (lf 8781343811501069385742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139103322218709) (lf 3293453) (lf 9297969755648862617644)))) (node (node (node (node (lf 1335431) (lf 9150485876150976970798) (lf 1335431) (lf 1335431)) (node (lf 7315234829) (lf 9445804900524521013262) (lf 7315234829) (lf 7315234829)) (lf 140202699612319) (lf 3178785)) (node (node (lf 83417800140907063963435012) (lf 1044933529236733964) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622837) (lf 140750776959046) (lf 16711622837) (lf 16711622837)) (lf 13282128667113555558440) (lf 3359091)) (node (node (lf 51129505521685) (lf 17181335680) (lf 51129505521685) (lf 51129505521685)) (lf 17114325179) (lf 2007251) (lf 126454307012636)) (node (node (lf 10625756967207516225564) (lf 8560289124092278980616) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14430134419) (lf 9445872513900345131228) (lf 6862999529118679597084))) (node (node (node (lf 10134610055) (lf 9371954901322555981888) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 127553281785876) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 17248821471) (lf 3326257)) (node (node (lf 10268893331) (lf 1071955127135223822) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 140753461313646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040960235) (lf 10201686040)) (node (node (lf 121508719730843) (lf 8707493781512778776584) (lf 121508719730843) (lf 121508719730843)) (lf 1153027620231119008) (lf 16980582645) (lf 95669054717996)) (node (node (lf 319523) (lf 8191020978444014092300) (lf 319523) (lf 319523)) (lf 1108007568553951382) (lf 9408965512754617893054) (lf 6862972514117985091624))) (node (node (node (lf 900812294652502150) (lf 891811141637423112) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12685090997) (lf 130852219371546) (lf 12685090997) (lf 12685090997)) (lf 1876069) (lf 3227975)) (node (node (lf 101715094446217) (lf 1062947928685772826) (lf 101715094446217) (lf 101715094446217)) (lf 35738221912093) (lf 139104127639725) (lf 783712106397941788)) (node (node (lf 1302559) (lf 6936669400828223897608) (lf 1302559) (lf 1302559)) (lf 1646665) (lf 113643749955258445950943288) (lf 126455514972206)) (node (node (lf 125356406571176) (lf 130851279847436) (lf 125356406571176) (lf 125356406571176)) (lf 14698569883) (lf 17248821441) (lf 9371810772940340330536))) (node (node (node (lf 1216014783430647814) (lf 1153019920025387016) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 2023615) (lf 9445777888822361391136) (lf 2023615) (lf 2023615)) (lf 9076870068535266394310) (lf 3359079)) (node (node (lf 8043492070650799079562) (lf 1112516664597741638) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 139100905971869) (lf 17114718383) (lf 1116998270033264704)) (node (node (lf 105014032031887) (lf 8560136001704948105224) (lf 105014032031887) (lf 105014032031887)) (lf 1925339) (lf 17114816699) (lf 138553498501216)) (node (node (lf 12416524425) (lf 9445453619753585475598) (lf 12416524425) (lf 12416524425)) (lf 1008927827197329564) (lf 3244303) (lf 9298023798844391161900))))) (node (node (node (node (node (lf 155653) (lf 7084360467899201519662) (lf 155653) (lf 155653)) (node (lf 1342130966965370924) (lf 8117459183229922230286) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 69825498701911) (lf 3195157)) (node (node (lf 95668115988618) (lf 1112473779751305228) (lf 95668115988618) (lf 95668115988618)) (node (lf 3825639465) (lf 122058407919676) (lf 3825639465) (lf 3825639465)) (lf 1908841) (lf 3195245)) (node (node (lf 18143888236565) (lf 16577708126) (lf 18143888236565) (lf 18143888236565)) (lf 4362592315) (lf 1958125) (lf 85772107743256)) (node (node (lf 8191075032088930599054) (lf 8707754990291166740488) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7449731143) (lf 70926889492573) (lf 139654889193596))) (node (node (node (lf 1409359877) (lf 9298276001523035996206) (lf 1409359877) (lf 1409359877)) (node (lf 129754989961356) (lf 8707556838504631844884) (lf 129754989961356) (lf 129754989961356)) (lf 1144037465621446814) (lf 3457321)) (node (node (lf 117108525703317) (lf 806225706689396750) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622825) (lf 130856648556636) (lf 16711622825) (lf 16711622825)) (lf 15638241481) (lf 3506553)) (node (node (lf 51129237020685) (lf 1071978769118249054) (lf 51129237020685) (lf 51129237020685)) (lf 4362592289) (lf 2056403) (lf 95668786282536)) (node (node (lf 123705863954589) (lf 8781695088973470040072) (lf 123705863954589) (lf 123705863954589)) (lf 14295916693) (lf 9445872510601273245884) (lf 9371783744745506291740))) (node (node (node (lf 7305658333200028598407) (lf 9298276029010826690656) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 167130062766120) (lf 87971265249306) (lf 167130062766120) (lf 167130062766120)) (lf 141302345474209) (lf 3424567)) (node (node (lf 14429642899) (lf 990890334245060628) (lf 14429642899) (lf 14429642899)) (lf 35738222026797) (lf 1126030764565946594) (lf 11677491246)) (node (node (lf 121506840682637) (lf 8190993954647226564616) (lf 121506840682637) (lf 121506840682637)) (lf 1736904) (lf 16980549845) (lf 116559775957036)) (node (node (lf 11611218083) (lf 87970325725196) (lf 11611218083) (lf 11611218083)) (lf 6241869851) (lf 70927023808609) (lf 9150368779262130241576))) (node (node (node (lf 1155085) (lf 16577003528) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123072213014) (lf 103364830920736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15906709733) (lf 3260747)) (node (node (lf 828746454143238280) (lf 16577200160) (lf 828746454143238280) (lf 828746454143238280)) (lf 95509714830349899516968988) (lf 69826438291535) (lf 1008893187278503966)) (node (node (lf 52229017165839) (lf 8559982879317617229832) (lf 52229017165839) (lf 52229017165839)) (lf 13490512009) (lf 1153058410315284664) (lf 138550545711156)) (node (node (lf 11342766215) (lf 5903624714399380570126) (lf 11342766215) (lf 11342766215)) (lf 12839366271999406669852) (lf 3178761) (lf 7379481350381815316524)))) (node (node (node (node (lf 286727) (lf 9150422825756193669166) (lf 286727) (lf 286727)) (node (lf 368653) (lf 120955809267726) (lf 368653) (lf 368653)) (lf 69825364418591) (lf 3408153)) (node (node (lf 1812127763) (lf 1112497969007476748) (lf 1812127763) (lf 1812127763)) (node (lf 4362543129) (lf 140750105870396) (lf 4362543129) (lf 4362543129)) (lf 66527500755017) (lf 3162479)) (node (node (lf 15944730714125) (lf 16577790056) (lf 15944730714125) (lf 15944730714125)) (lf 8523341855) (lf 2105581) (lf 102264782405656)) (node (node (lf 1318945) (lf 127552476479496) (lf 1318945) (lf 1318945)) (lf 7449731087) (lf 68726792364093) (lf 8486258964412544385052))) (node (node (node (lf 4764803079) (lf 9298023803242437673012) (lf 4764803079) (lf 4764803079)) (node (lf 7449468943) (lf 8191075026037589147668) (lf 7449468943) (lf 7449468943)) (lf 53332690051105) (lf 3260715)) (node (node (lf 954848893111279762) (lf 891811142040076302) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228341787) (lf 130856782774366) (lf 4228341787) (lf 4228341787)) (lf 16712016041) (lf 3375485)) (node (node (lf 103914654638235) (lf 1153057309863182440) (lf 103914654638235) (lf 103914654638235)) (lf 8657575969) (lf 1728691) (lf 117659019165736)) (node (node (lf 123708011454621) (lf 5682236762817187397644) (lf 123708011454621) (lf 123708011454621)) (lf 16443416725) (lf 141304358985951) (lf 9150611967044938924060))) (node (node (node (lf 9740205143286557491204) (lf 9372081023002843512934) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482931) (lf 103364428267546) (lf 1482931) (lf 1482931)) (lf 6778806307) (lf 3309885)) (node (node (lf 1253401) (lf 846775146571595802) (lf 1253401) (lf 1253401)) (lf 33539064504349) (lf 1639378441399517228) (lf 15033524320)) (node (node (lf 121508719730837) (lf 6936642379230459625480) (lf 121508719730837) (lf 121508719730837)) (lf 98530627489893313900199942) (lf 991351) (lf 138550008840236)) (node (node (lf 12148121769) (lf 9445453618654073847820) (lf 12148121769) (lf 12148121769)) (lf 14967087323) (lf 70926889590849) (lf 7084360464600666636328))) (node (node (node (lf 1206988891270258692) (lf 1044909887320383496) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515671) (lf 120957017227296) (lf 1515671) (lf 1515671)) (lf 1941733) (lf 3195229)) (node (node (lf 10404224882845128286226) (lf 1071955128343183392) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021045) (lf 13503516619794991923246) (lf 864785695783780396)) (node (node (lf 122606352326811) (lf 6936696422425988169736) (lf 122606352326811) (lf 122606352326811)) (lf 15638012041) (lf 8389615675) (lf 123158187999296)) (node (node (lf 11745419399) (lf 9445399576558056931342) (lf 11745419399) (lf 11745419399)) (lf 123709890978005) (lf 3195149) (lf 9297942734051098345516)))) (node (node (node (node (lf 548899) (lf 9298023799943902789678) (lf 548899) (lf 548899)) (node (lf 7315234829) (lf 130851414065166) (lf 7315234829) (lf 7315234829)) (lf 140202833862871) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 16577036300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 127556637229126) (lf 12953526453) (lf 12953526453)) (lf 66527500738601) (lf 3309935)) (node (node (lf 51129237069837) (lf 15973376110) (lf 51129237069837) (lf 51129237069837)) (lf 17114341567) (lf 2023669) (lf 136349643374616)) (node (node (lf 53330676293657) (lf 8191345235418162102280) (lf 53330676293657) (lf 53330676293657)) (lf 14698586323) (lf 141304224522429) (lf 7084324429206577840156))) (node (node (node (lf 10134560903) (lf 9371810782835944980538) (lf 10134560903) (lf 10134560903)) (node (lf 130854635823270) (lf 108861583835156) (lf 130854635823270) (lf 130854635823270)) (lf 15101321437) (lf 3211569)) (node (node (lf 2080579607) (lf 1112510063769780238) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393243) (lf 140753058660456) (lf 138001394393243) (lf 138001394393243)) (lf 7449976939) (lf 3408255)) (node (node (lf 121506572230805) (lf 1153052358504087662) (lf 121506572230805) (lf 121506572230805)) (lf 869299194305118368) (lf 8389566565) (lf 136350717116456)) (node (node (lf 1008911880453079192) (lf 5903624713299868942348) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 52232641372183) (lf 9445881521099734106334) (lf 8264916051025648255006))) (node (node (node (lf 92369178402950) (lf 806229004821676040) (lf 92369178402950) (lf 92369178402950)) (node (lf 1482805) (lf 122056126218266) (lf 1482805) (lf 1482805)) (lf 15772475619) (lf 3547567)) (node (node (lf 88520954929301) (lf 990890334647713818) (lf 88520954929301) (lf 88520954929301)) (lf 35738221977645) (lf 16980484331) (lf 1008889888743620632)) (node (node (lf 8117414157133615939732) (lf 8559955857719852957704) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 126457260597382) (lf 2089207) (lf 105564793733166)) (node (node (lf 125355869667490) (lf 122055186694156) (lf 125355869667490) (lf 125355869667490)) (lf 14967070931) (lf 17249050873) (lf 8265006128515753967656))) (node (node (node (lf 1171471) (lf 1062947927477813256) (lf 1171471) (lf 1171471)) (node (lf 1466519) (lf 130852622024736) (lf 1466519) (lf 1466519)) (lf 61029942616103) (lf 3318163)) (node (node (lf 87421711769747) (lf 13289021510) (lf 87421711769747) (lf 87421711769747)) (lf 106115557073053) (lf 16040943791) (lf 1135002772938129454)) (node (node (lf 122606352326799) (lf 7305757404690416893960) (lf 122606352326799) (lf 122606352326799)) (lf 876611) (lf 16980598971) (lf 139650862661696)) (node (node (lf 1384489) (lf 9445426598155821203470) (lf 1384489) (lf 1384489)) (lf 123709890928797) (lf 3326221) (lf 7084387488397454164012)))) (node (node (node (node (lf 1335435) (lf 8486529190285791756334) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 5903651739295679725588) (lf 59927477723149) (lf 59927477723149)) (lf 140202699579551) (lf 3211553)) (node (node (lf 83418980732527781374738436) (lf 1112516660705427468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526441) (lf 8707908146763358076998) (lf 12953526441) (lf 12953526441)) (lf 15638257893) (lf 3391859)) (node (node (lf 33537319477261) (lf 17181892736) (lf 33537319477261) (lf 33537319477261)) (lf 12819226783) (lf 2007219) (lf 136349911810076)) (node (node (lf 10625756967207516225560) (lf 8707863076682223829000) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 981902380739747986) (lf 9445872513900345131196) (lf 7084360458003596869660))) (node (node (node (lf 11208351879) (lf 9371981922920320254016) (lf 11208351879) (lf 11208351879)) (node (lf 4362461225) (lf 129752305074196) (lf 4362461225) (lf 4362461225)) (lf 15101321377) (lf 3391797)) (node (node (lf 10671562903) (lf 1153019920428040206) (lf 10671562903) (lf 10671562903)) (node (lf 1126003273486450842) (lf 8560289170271767347292) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15906726115) (lf 10470121500)) (node (node (lf 88521223348365) (lf 9445363544462503018504) (lf 88521223348365) (lf 88521223348365)) (lf 1153027620096901280) (lf 16712114405) (lf 98967589650476)) (node (node (lf 811043) (lf 5903651734897633214476) (lf 811043) (lf 811043)) (lf 1108003719927611542) (lf 2105473) (lf 7084333443002902364200))) (node (node (node (lf 109962438312073) (lf 1112497968739041288) (lf 109962438312073) (lf 109962438312073)) (node (lf 103916265447573) (lf 140747824168986) (lf 103916265447573) (lf 103916265447573)) (lf 1603345245998456930) (lf 3293511)) (node (node (lf 101715631349897) (lf 1071955127940530202) (lf 101715631349897) (lf 101715631349897)) (lf 68723839311917) (lf 15906676909) (lf 837755301926486044)) (node (node (lf 18144022454295) (lf 7305604282303086018568) (lf 18144022454295) (lf 18144022454295)) (lf 57729259986953) (lf 13872528070710259515448) (lf 136351119769646)) (node (node (lf 3154452519) (lf 140746884644876) (lf 3154452519) (lf 3154452519)) (lf 16846119067) (lf 9482770506747171569856) (lf 9298122875837170237480))) (node (node (node (lf 1216014783430770703) (lf 1153057303420731400) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1368215) (lf 9445795903220870905888) (lf 1368215) (lf 1368215)) (lf 9076870068535266394278) (lf 3408231)) (node (node (lf 8043618172539944263818) (lf 1062958375723958342) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 139100905906333) (lf 140203773485287) (lf 1144019867797536832)) (node (node (lf 122606218076303) (lf 8781496930589865377800) (lf 122606218076303) (lf 122606218076303)) (lf 1794187) (lf 16846250171) (lf 139653010145376)) (node (node (lf 15637749897) (lf 103363622961166) (lf 15637749897) (lf 15637749897)) (lf 1135030266232520860) (lf 3260687) (lf 8265105209906579554348))))) (node (node (node (node (node (lf 286725) (lf 9150395804158429397038) (lf 286725) (lf 286725)) (node (lf 1342130966965354530) (lf 8560181040999756775438) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 53332690001951) (lf 3227925)) (node (node (lf 783713206178758790) (lf 806232303625043980) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825639449) (lf 127555966140476) (lf 3825639449) (lf 3825639449)) (lf 66527500755045) (lf 3260781)) (node (node (lf 18143888236557) (lf 15570108467) (lf 18143888236557) (lf 18143888236557)) (lf 8523358271) (lf 1958121) (lf 92369177608216)) (node (node (lf 8191210140627843104918) (lf 8781541966586139164680) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5302181903) (lf 70926889492541) (lf 9150359763266782461976))) (node (node (node (lf 1409392645) (lf 7084387492795500675124) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 7305631310497920057364) (lf 1433647) (lf 1433647)) (lf 1144036915530088606) (lf 3522857)) (node (node (lf 117110136316053) (lf 806232303759261710) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 140752253354076) (lf 16711622809) (lf 16711622809)) (lf 15638241449) (lf 3539321)) (node (node (lf 51131384569869) (lf 1062977067421630568) (lf 51131384569869) (lf 51131384569869)) (lf 4362575905) (lf 2056371) (lf 102265856147496)) (node (node (lf 106113677910169) (lf 9445777875628221857800) (lf 106113677910169) (lf 106113677910169)) (lf 16443482325) (lf 2089087) (lf 9150593952646429409308))) (node (node (node (lf 1122313) (lf 9372063005305799114848) (lf 1122313) (lf 1122313)) (node (lf 167130062749736) (lf 8117288053041151606810) (lf 167130062749736) (lf 167130062749736)) (lf 17248821409) (lf 3473719)) (node (node (lf 10671546503) (lf 1062947928283119636) (lf 10671546503) (lf 10671546503)) (lf 35738222026781) (lf 1941613) (lf 12080734260)) (node (node (lf 121508719763613) (lf 8559928836122088685576) (lf 121508719763613) (lf 121508719763613)) (lf 1867976) (lf 16980549813) (lf 117659287601196)) (node (node (lf 15369314467) (lf 8117288045344570212364) (lf 15369314467) (lf 15369314467)) (lf 6376087579) (lf 70927023808577) (lf 9297942731852075089960))) (node (node (node (lf 147336437276676) (lf 990890333439754248) (lf 147336437276676) (lf 147336437276676)) (node (lf 1515699) (lf 8707709967489032486944) (lf 1515699) (lf 1515699)) (lf 1908965) (lf 3293515)) (node (node (lf 828750302635278472) (lf 990890335050367008) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115557187757) (lf 69826438291503) (lf 1116979578335592478)) (node (node (lf 52228882915343) (lf 8707556831907562078216) (lf 52228882915343) (lf 52228882915343)) (lf 1908937) (lf 1121531563521933496) (lf 105565599039546)) (node (node (lf 15503532199) (lf 6936642382528994508814) (lf 15503532199) (lf 15503532199)) (lf 12839492374438441861148) (lf 3211529) (lf 8264925065921484406828)))) (node (node (node (node (lf 548871) (lf 9297996778346138517550) (lf 548871) (lf 548871)) (node (lf 892973) (lf 122055320911886) (lf 892973) (lf 892973)) (lf 123710025195735) (lf 3490073)) (node (node (lf 10403094675) (lf 9395658764) (lf 10403094675) (lf 10403094675)) (node (lf 8120705081) (lf 8560280145480326545468) (lf 8120705081) (lf 8120705081)) (lf 66527500754985) (lf 3211631)) (node (node (lf 33537051025429) (lf 15839158380) (lf 33537051025429) (lf 33537051025429)) (lf 12953575611) (lf 2105577) (lf 105563317338136)) (node (node (lf 35736342749209) (lf 129751499767816) (lf 35736342749209) (lf 35736342749209)) (lf 1843401) (lf 114852675792889672658288700) (lf 9150341751067296202780))) (node (node (node (lf 1543626759) (lf 9371810779537410097204) (lf 1543626759) (lf 1543626759)) (node (lf 7449468943) (lf 8707583860102396117012) (lf 7449468943) (lf 7449468943)) (lf 70925010329633) (lf 3309867)) (node (node (lf 954862087250813074) (lf 12013649934) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8254873627) (lf 140752387571806) (lf 8254873627) (lf 8254873627)) (lf 15638012073) (lf 3416479)) (node (node (lf 121506840682651) (lf 1071986465699643500) (lf 121506840682651) (lf 121506840682651)) (lf 96718788228421268288241696) (lf 9224480056518695862450) (lf 123156577386536)) (node (node (lf 864779649745649816) (lf 5903597691702104670220) (lf 864779649745649816) (lf 864779649745649816)) (lf 1098999269653364884) (lf 141304358756543) (lf 9150620974244193681436))) (node (node (node (lf 9740205152082650513412) (lf 806221308240166920) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1532083) (lf 8707709964190497603610) (lf 1532083) (lf 1532083)) (lf 15504023779) (lf 3350935)) (node (node (lf 13745439023113) (lf 891811142845382682) (lf 13745439023113) (lf 13745439023113)) (lf 68723570860085) (lf 13429788191944845590572) (lf 16644137080)) (node (node (lf 121508719730829) (lf 7305577260705321746440) (lf 121508719730829) (lf 121508719730829)) (lf 98531217785703672605851654) (lf 1040503) (lf 139649520484396)) (node (node (lf 15369347241) (lf 103363488743436) (lf 15369347241) (lf 15369347241)) (lf 14832853203) (lf 70926889394241) (lf 9297969753449839362088))) (node (node (node (lf 94568470126730) (lf 1044933528968298504) (lf 94568470126730) (lf 94568470126730)) (node (lf 2023609) (lf 122056528871456) (lf 2023609) (lf 2023609)) (lf 2007269) (lf 3277149)) (node (node (lf 10404368998033204142098) (lf 891816092325429308) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021037) (lf 13503584176538449985582) (lf 810743599766863918)) (node (node (lf 88521357582479) (lf 7305631303900850290696) (lf 88521357582479) (lf 88521357582479)) (lf 745551) (lf 8523833403) (lf 126456722931776)) (node (node (lf 15503581351) (lf 84671925010446) (lf 15503581351) (lf 15503581351)) (lf 121510733455517) (lf 3244301) (lf 6862999537914772619308)))) (node (node (node (node (lf 1138823) (lf 8412616113201252728878) (lf 1138823) (lf 1138823)) (node (lf 4094009357) (lf 140747018862606) (lf 4094009357) (lf 4094009357)) (lf 123710025162911) (lf 3293467)) (node (node (lf 1220629) (lf 990890333708189708) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 129755660517446) (lf 12416622761) (lf 12416622761)) (lf 57731139051561) (lf 3342703)) (node (node (lf 51131384569883) (lf 15972884590) (lf 51131384569883) (lf 51131384569883)) (lf 12819325103) (lf 2056437) (lf 94568469331996)) (node (node (lf 10625612834976808796184) (lf 8560280116893024223240) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 14295916691) (lf 139104664395965) (lf 6862972507520915324956))) (node (node (node (lf 11208302727) (lf 9150593972437638709312) (lf 11208302727) (lf 11208302727)) (node (lf 130853629116558) (lf 120956211920916) (lf 130853629116558) (lf 130853629116558)) (lf 141302345490653) (lf 3244337)) (node (node (lf 5838675991) (lf 1044933529370951694) (lf 5838675991) (lf 5838675991)) (node (lf 855787295844221082) (lf 130857722298476) (lf 855787295844221082) (lf 855787295844221082)) (lf 893035) (lf 3441023)) (node (node (lf 103914386186381) (lf 76974940848136) (lf 103914386186381) (lf 103914386186381)) (lf 1153027620231151800) (lf 8389566517) (lf 138549740404776)) (node (node (lf 1008911880453062808) (lf 81373255860236) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 122609976631495) (lf 9445881521099734106302) (lf 9371720695450234617886))) (node (node (node (lf 109961364447366) (lf 806232303356608520) (lf 109961364447366) (lf 109961364447366)) (node (lf 11363716799950966136882) (lf 127553684439066) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 15504007331) (lf 3162439)) (node (node (lf 88520954912905) (lf 999897533902471194) (lf 88520954912905) (lf 88520954912905)) (lf 35738221977629) (lf 15906726061) (lf 774704907143184412)) (node (node (lf 8117414157133615939724) (lf 8707529810309797806088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1035945575462789254) (lf 2023655) (lf 109962840309806)) (node (node (lf 125356406538402) (lf 127552744914956) (lf 125356406538402) (lf 125356406538402)) (lf 16846151899) (lf 17249050817) (lf 9150449844055423057960))) (node (node (node (lf 1215997190170861574) (lf 1112518859460280328) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1564839) (lf 140748226822176) (lf 1564839) (lf 1564839)) (lf 108203214755541699262988326) (lf 3375457)) (node (node (lf 120407194837147) (lf 16577511494) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472877) (lf 17114718439) (lf 864793392365174842)) (node (node (lf 122608365609119) (lf 103363220307976) (lf 122608365609119) (lf 122608365609119)) (lf 876635) (lf 17114816747) (lf 117661166649416)) (node (node (lf 7046766601) (lf 7305631307199385174030) (lf 7046766601) (lf 7046766601)) (lf 139103053717661) (lf 3162383) (lf 8264979109117012951084)))) (node (node (node (node (lf 1335443) (lf 9150611976940543574062) (lf 1335443) (lf 1335443)) (node (lf 12684992653) (lf 84672327663636) (lf 12684992653) (lf 12684992653)) (lf 1144037465621479638) (lf 3277089)) (node (node (lf 117108257235091) (lf 1062947927746248716) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526425) (lf 122060555403356) (lf 12953526425) (lf 12953526425)) (lf 128108608659625) (lf 3252619)) (node (node (lf 51129505521677) (lf 1071977669606621276) (lf 51129505521677) (lf 51129505521677)) (lf 17114325167) (lf 2056439) (lf 138548935098396)) (node (node (lf 10625756967207516209176) (lf 8781650052977196253192) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1744981) (lf 9445872513900345000124) (lf 7084387479601361141788))) (node (node (node (lf 13355835527) (lf 9372062987713613070400) (lf 13355835527) (lf 13355835527)) (node (lf 1369129474180087848) (lf 130851816718356) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 141302345490593) (lf 3473717)) (node (node (lf 10268893319) (lf 846775146168942612) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078618) (lf 9445777921807710224476) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16846266603) (lf 11275427880)) (node (node (lf 103914654638229) (lf 5460875831733246869512) (lf 103914654638229) (lf 103914654638229)) (lf 581699) (lf 16712114389) (lf 102266124582956)) (node (node (lf 1368227) (lf 84671790792716) (lf 1368227) (lf 1368227)) (lf 1108007568553853078) (lf 70927023841401) (lf 7379481348182792060968))) (node (node (node (lf 1155211) (lf 9127223304) (lf 1155211) (lf 1155211)) (node (lf 12416622741) (lf 8560280126788628873242) (lf 12416622741) (lf 12416622741)) (lf 15906676963) (lf 3162443)) (node (node (lf 6789122479188201341064) (lf 1112519960179884058) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661785629) (lf 16980484269) (lf 900805696709787676)) (node (node (lf 18144022454287) (lf 84671522357256) (lf 18144022454287) (lf 18144022454287)) (lf 1646791) (lf 13872496543863466164280) (lf 139649654702126)) (node (node (lf 6912548903) (lf 8707908114877520871436) (lf 6912548903) (lf 6912548903)) (lf 9224371956933029675162) (lf 3318163) (lf 9298167911833444024360))) (node (node (node (lf 9961593105864873598982) (lf 806222408020246540) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 2023591) (lf 108864268189756) (lf 2023591) (lf 2023591)) (lf 9076843046387410583718) (lf 3457383)) (node (node (lf 8043618171440365453450) (lf 1071965574978715718) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 9298023808194401697964) (lf 131407411994799) (lf 1117015862219309152)) (node (node (lf 122606218043535) (lf 108860778528776) (lf 122606218043535) (lf 122606218043535)) (lf 1925259) (lf 16846119099) (lf 136354877866086)) (node (node (lf 1044936279962468488) (lf 8117414147233648443406) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1135028616763703452) (lf 3293455) (lf 9371909854331165917228))))) (node (node (node (node (node (lf 548869) (lf 9297969756748374245422) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 8707754993589701623822) (lf 1417261) (lf 1417261)) (lf 69825498701855) (lf 3277079)) (node (node (lf 1204243) (lf 846775145632071692) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 129754989428796) (lf 8120639541) (lf 8120639541)) (lf 57731273498697) (lf 3309933)) (node (node (lf 33537319477275) (lf 15570722920) (lf 33537319477275) (lf 33537319477275)) (lf 8523341883) (lf 2105583) (lf 94568200896536)) (node (node (lf 8191210140627843104910) (lf 120955406614536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7449862223) (lf 70926889361469) (lf 7084333434206809341976))) (node (node (node (lf 1105927) (lf 9297996781644673400884) (lf 1105927) (lf 1105927)) (node (lf 385039) (lf 87970862596116) (lf 385039) (lf 385039)) (lf 1843297) (lf 3162411)) (node (node (lf 117110136348821) (lf 846775145766289422) (lf 117110136348821) (lf 117110136348821)) (node (lf 9150449853405299277976) (lf 127558247841886) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 136904835899561) (lf 3187075)) (node (node (lf 88521223397525) (lf 1071984266676387944) (lf 88521223397525) (lf 88521223397525)) (lf 8657575997) (lf 1859795) (lf 105564391079976)) (node (node (lf 123705863954585) (lf 8781713103371979554824) (lf 123705863954585) (lf 123705863954585)) (lf 14832803989) (lf 70927023726687) (lf 9371954881531346681884))) (node (node (node (lf 40134926082057) (lf 9372081019704308629600) (lf 40134926082057) (lf 40134926082057)) (node (lf 434227) (lf 8707583863400931000346) (lf 434227) (lf 434227)) (lf 1153045214564941984) (lf 3391803)) (node (node (lf 14429708439) (lf 1153019920830693396) (lf 14429708439) (lf 14429708439)) (lf 68723839311931) (lf 1639378441399517284) (lf 12483387450)) (node (node (lf 103914386137229) (lf 8707502788712033533960) (lf 103914386137229) (lf 103914386137229)) (lf 1867988) (lf 16443547861) (lf 126455380754476)) (node (node (lf 12148121763) (lf 8191075021639542636556) (lf 12148121763) (lf 12148121763)) (lf 6107586587) (lf 70927023611969) (lf 9371729708147047514152))) (node (node (node (lf 147337511018500) (lf 999897532694511624) (lf 147337511018500) (lf 147337511018500)) (node (lf 1564857) (lf 108862389141536) (lf 1564857) (lf 1564857)) (lf 16443613413) (lf 3342667)) (node (node (lf 828750302635262088) (lf 1062947929088426016) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115557187741) (lf 13503584176538450182222) (lf 783720902490964012)) (node (node (lf 88521357615247) (lf 8781343808202534502408) (lf 88521357615247) (lf 88521357615247)) (lf 1646729) (lf 1153058410315186360) (lf 138550948364346)) (node (node (lf 11745419427) (lf 7305577264003856629774) (lf 11745419427) (lf 11745419427)) (lf 12839492372788973043740) (lf 3227913) (lf 8486285994806401679404)))) (node (node (node (node (lf 286739) (lf 8486367060699206123566) (lf 286739) (lf 286739)) (node (lf 4094009357) (lf 127552879132686) (lf 4094009357) (lf 4094009357)) (lf 140202833862875) (lf 3162395)) (node (node (lf 14161191059) (lf 12013633548) (lf 14161191059) (lf 14161191059)) (node (lf 3825541145) (lf 120959567364166) (lf 3825541145) (lf 3825541145)) (lf 57731273269289) (lf 3244399)) (node (node (lf 51129237069845) (lf 16577822828) (lf 51129237069845) (lf 51129237069845)) (lf 12953575599) (lf 140753462198504) (lf 125354526933016)) (node (node (lf 53328528793625) (lf 130851011411976) (lf 53328528793625) (lf 53328528793625)) (lf 1835208) (lf 141304224768221) (lf 6641602571436743295004))) (node (node (node (lf 4764852231) (lf 9150449853951027707962) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 103364025614356) (lf 131403384938639) (lf 131403384938639)) (lf 70925010313249) (lf 3326251)) (node (node (lf 954862087519248530) (lf 16577052686) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178124558541550665754) (lf 129757942218856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9150634525732254580904) (lf 3359103)) (node (node (lf 86322065875085) (lf 1112519965682810988) (lf 86322065875085) (lf 86322065875085)) (lf 106115557171361) (lf 8389599349) (lf 125355600674856)) (node (node (lf 1008894837821505688) (lf 78074720927756) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1761367) (lf 140204578824415) (lf 9372062967922403770396))) (node (node (node (lf 9740205152083657170950) (lf 806222407751811080) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1466531) (lf 108861986488346) (lf 1466531) (lf 1466531)) (lf 15772459235) (lf 3375425)) (node (node (lf 18143619751945) (lf 12013748250) (lf 18143619751945) (lf 18143619751945)) (lf 33539064438813) (lf 1639378441399468076) (lf 711652313336627224)) (node (node (lf 6936696433977169445004) (lf 81372987424776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 126458200129735) (lf 974951) (lf 98967723868206)) (node (node (lf 15369412777) (lf 108861046964236) (lf 15369412777) (lf 15369412777)) (lf 16846135515) (lf 70926620958785) (lf 7084387486198430908456))) (node (node (node (lf 10470137994) (lf 1044909888327450632) (lf 10470137994) (lf 10470137994)) (node (lf 1564851) (lf 127554087092256) (lf 1564851) (lf 1564851)) (lf 1892455) (lf 3293533)) (node (node (lf 10404369013426501156891) (lf 1044938479656304700) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115557138605) (lf 16040943847) (lf 837765197531136046)) (node (node (lf 122606352326807) (lf 87970057289736) (lf 122606352326807) (lf 122606352326807)) (lf 876623) (lf 16980599019) (lf 136352327729216)) (node (node (lf 15503515783) (lf 8559982882616152113166) (lf 15503515783) (lf 15503515783)) (lf 139103053766813) (lf 3260685) (lf 7084360466799689891884)))) (node (node (node (node (lf 1204359) (lf 8486403089496225153070) (lf 1204359) (lf 1204359)) (node (lf 7315365933) (lf 8560280120191559106574) (lf 7315365933) (lf 7315365933)) (lf 122610245099679) (lf 3326235)) (node (node (lf 46732801155093) (lf 999897532962947084) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 130855172161606) (lf 12416622745) (lf 12416622745)) (lf 66527500509225) (lf 3482023)) (node (node (lf 18143888187405) (lf 16577839214) (lf 18143888187405) (lf 18143888187405)) (lf 12819325087) (lf 2007267) (lf 125354795368476)) (node (node (lf 10625756950164884652056) (lf 8781641045777941495816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 14698602707) (lf 139104127525053) (lf 7084333436405832597532))) (node (node (node (lf 13355786375) (lf 9298167925027583557696) (lf 13355786375) (lf 13355786375)) (node (lf 130854635823246) (lf 122055723565076) (lf 130854635823246) (lf 130854635823246)) (lf 123710025212065) (lf 3309873)) (node (node (lf 84023517438318590189256710) (lf 1062947927880466446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126004373065261234) (lf 140753327095916) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 909419) (lf 3211649)) (node (node (lf 121506572230797) (lf 8190984947447971807240) (lf 121506572230797) (lf 121506572230797)) (lf 1153027620231151776) (lf 7852433461) (lf 139649252048936)) (node (node (lf 1335331) (lf 8117234002149041668108) (lf 1335331) (lf 1335331)) (lf 1108007568553951430) (lf 9445881521099733975230) (lf 6641611585233067819048))) (node (node (node (lf 109962438189190) (lf 846775145363636232) (lf 109962438189190) (lf 109962438189190)) (node (lf 11363716797751741530132) (lf 129752707727386) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1053968771944571042) (lf 3211591)) (node (node (lf 101715631349909) (lf 1044933530176258074) (lf 101715631349909) (lf 101715631349909)) (lf 68723839311925) (lf 139104127639781) (lf 774704902311346204)) (node (node (lf 8117414155484147122316) (lf 8781316786604770230280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 126458200121478) (lf 2023639) (lf 123156980039726)) (node (node (lf 125356406571170) (lf 129751768203276) (lf 125356406571170) (lf 125356406571170)) (lf 14967070875) (lf 17249018049) (lf 9298023796645367906344))) (node (node (node (lf 1216014782356905990) (lf 1071955126732570632) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1564823) (lf 8707854082677108604960) (lf 1564823) (lf 1564823)) (lf 131407143526599) (lf 3391845)) (node (node (lf 6862900449933387776138) (lf 1044943977214443590) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 139100905971885) (lf 16040911023) (lf 1008911878976176192)) (node (node (lf 87421577519247) (lf 8117414143935113560072) (lf 87421577519247) (lf 87421577519247)) (lf 1486246157188972610) (lf 17114816731) (lf 136354475212896)) (node (node (lf 10920940896786378440712) (lf 87970459942926) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1135030266232520916) (lf 3211535) (lf 9297996777246626889772)))) (node (node (node (node (lf 89070240874630) (lf 9150620984139798331438) (lf 89070240874630) (lf 89070240874630)) (node (lf 15906349229) (lf 8117261028144852451348) (lf 15906349229) (lf 15906349229)) (lf 1008928926708973726) (lf 3375401)) (node (node (lf 117108525670547) (lf 1071955127001006092) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 127558113624156) (lf 16711688377) (lf 16711688377)) (lf 15638257833) (lf 3408249)) (node (node (lf 51131384602653) (lf 1153042462899437660) (lf 51131384602653) (lf 51131384602653)) (lf 17114325151) (lf 2023603) (lf 95668115193886)) (node (node (lf 88521357631641) (lf 9445732839631948070920) (lf 88521357631641) (lf 88521357631641)) (lf 14832804051) (lf 9445872513899808129212) (lf 8264979100320919928860))) (node (node (node (lf 13355901063) (lf 9372081002112122585152) (lf 13355901063) (lf 13355901063)) (node (lf 167128854790184) (lf 140747421515796) (lf 167128854790184) (lf 167128854790184)) (lf 17248821469) (lf 3359031)) (node (node (lf 14429659287) (lf 12013699092) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 9445777922907221852254) (lf 1548349) (lf 1548349)) (lf 16040943843) (lf 11543863340)) (node (node (lf 121506840682645) (lf 6936615357632695353352) (lf 121506840682645) (lf 121506840682645)) (lf 15369674953) (lf 16712114357) (lf 105564659515436)) (node (node (lf 1859747) (lf 8117261023746805940236) (lf 1859747) (lf 1859747)) (lf 1794139) (lf 70927023841377) (lf 8264925063722461151272))) (node (node (node (lf 1171595) (lf 12013600776) (lf 1171595) (lf 1171595)) (node (lf 12685058197) (lf 8707854079378573721626) (lf 12685058197) (lf 12685058197)) (lf 15906676963) (lf 3195211)) (node (node (lf 720660063086346376) (lf 891811143248035872) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570810925) (lf 1135037413930598572) (lf 864777999202385950)) (node (node (lf 34636831121435) (lf 8117261021547782684680) (lf 34636831121435) (lf 34636831121435)) (lf 13490512009) (lf 1153058410315284712) (lf 102266661453876)) (node (node (lf 11342766243) (lf 9445777877827245113356) (lf 11342766243) (lf 11342766243)) (lf 1810525) (lf 3514795) (lf 9298275998224501112872))) (node (node (node (lf 86871016292486) (lf 1112467182681440268) (lf 86871016292486) (lf 86871016292486)) (node (lf 2023575) (lf 8560181066288524214332) (lf 2023575) (lf 2023575)) (lf 9076870068535266164902) (lf 3309929)) (node (node (lf 8043618172539877081226) (lf 14765416540) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 9298023808194401697948) (lf 140203773485231) (lf 1144037459983581280)) (node (node (lf 122608365592719) (lf 8191246156226359771144) (lf 122608365592719) (lf 122608365592719)) (lf 15705260170) (lf 9372081034554964132026) (lf 138555109113976)) (node (node (lf 1342104577880981538) (lf 8781496933888400261134) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1135030266232471708) (lf 3326223) (lf 9371954890327439704108))))))
set_option maxRecDepth 524288 in
private def p19407 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f36236834697830f3c5e046938ce61a4a5e5c4b504262b825e4c5a709d900ce019803505012f1e25984ec8c57162c1f2422f86da18aa040c05f007608bc0404bc587260f725e1c17705012f061e6852c977f18b430a46118d521842591c19d0cd72c8c3354bbd844607625cbc05f07ae05ec5cb4bbb8bca17ae35485ea97730cac2c18770976f008434d4bb586562a2a5a7c061169d2ece1e583f8972f2e5c07c4bb18aee0ad25d7c58b09952eb601081f500ce2eae5808244968700845a147df8fbe1f742e187e097532c04120408380be020a15cc24d062e0ae25d3c58715412e962c587708ed71dcc3b585c30edd2de621783e481072de4041460f8c1e026c353860097470c941204ba1803a074a5cfc32705c118e63268638973b03c4007820497370e44296469b83ea2ba2288c69b0a212e6600c81d2972f005c03f4b95844a05645ae4b69820e2da2341c6830d522d9a5c9c45909912e4605d8b2c8c070e343b44051813617943548602809f0144000804e8367032c0d945e78bce1a7431a4b8d971a0fda5c7c3a5073e2e0a5c6c3a517170e7c5c243bb883a155c06383ba8c0b1a743024b89811203c25c3c1e104650ade12682b695cb0f2c5724b8597060dfa4ddc55713752e0e26084bf0a592d7602f80828c572d74154862b0c2603ba5c0c0190446074a5bfc1f303a92df60ea825d050102660678023011202625bdc441071d01be02e806e83f316c421040db81b607e402d4b7989e60dfa2b9c573056d1f363e882c10f992dde21483e496bb0dbc5ae4b7595fa1a025b9c36d14352dc606a805496df0d9c5984b6d80622c2a5b5c20715fd2da615482e08be719342f9461d8d2218725b3c6330481189e31386a70c612d96354866a96c70f4c5b0c55707752d7e154876696bb0aa41014b5b879610825acc5430b352d4602e8b5096af047c1f2446588ca0d125aac061011a167a5a9c05f16a300c403f4b4f811a0f5c07c4b4d80be01ba5a5c02100cd2d262ab855308492d1e2ab855308392d16138852908f52d0e03285e90bd61a9c354860f0bca03b4004804c96830414597808913c5184e3488612967f00dc1af8352967b2ccc0334b3b8b16086c09284cb16732b240344b378d0e19ba59ac251049e007a599cac909952c1601081f5160918de339863696630e9c1a14b2f804a045c0324b2d80ae015415080e082db05b40b8828095c30094570806a8d0f19cc3434b2985420392571c379083d13c6278837e8b6f030c1dc42e98aa60c6457142b58aa616da0e3c24d05d2098415a81c7011a007a2fac5f50d4e178a572c43707f5199e33383768ac715442b146db8552044436d46f78bda1b4e02686d18d3a179a2b3c551053e12a42b3418186f610840c0841c855f17dc0c8c6a90d05063e2a88ae48303018402f8311018e06020c6c18f0dee0634369418f831e0644368418f8326063a124c249055d1ac613582670301193e32786af8d621aba588c3c502ca03b2515c277067128860d583369437022407649e381da271e56785e893770e441dd46e38cb21a742fc419183221b3a0c6c18d03261b8a4d6c06100be01744e389bb02ca26b24dcc553093e13d458846ff83ca11f231dc54b050e18ea37cc05d16511a8e37c8b2d0d451bee18c86fa8d2f018402e86970dfe26e40828a208dff018402f816302c2278234bc06100be278c51581651435188e34b86228df70184126857905791a7e02e822300361a7a36fc4dd0a291a8e37d85cf0dfd063e0c786de8b47168c3514b2d8b86171437b4b2180c209345904b2b84960a4c1304b2989ba088a34fc4db03a918ee2ae8255030f18ec34f4183830609dc0c34b27821e26ea592c1970bd62c8e354861a96430c3415a467d8d2e19f234cc5510a7e0a642b045e18bc21a64288460b8c76182a58fc44d08f91946328863b8d5a18ea571c5790b6d18fe2f0863f04c519e635886788c1303441318ae30c1128a60f684f708fd183608e8a1a8bbf044c0828a288b47177c3064047808e1ae211bc213096a132a11ac23504ea08da0f8c1bd03e1167e1e880f88a2b168c28a859e961f155c05f8391077114ee2a8853b161d2c7612682b4854715441514b1b8a861682586c26315c6193a22ac55116190cee2aa81e908aa11ea073c5150a460eb206fc0e704d6037a19bc33b04ce0cda151c2a30a7a159258cc13f074e0fe2037c14300dd2c5e15081fc827704ec33f4b15814619fe02e806e8bbb177433f407180ba08840384701829201ba37ec5510546159a37cc7010dfa171c37c4b1385360a840d94b1183ca11fa587c2a30ac90a961528566961b0a942b24b0b80be0202584c1ed089a11ea583c53b0abd2c160338b03847e2c062f586a90c652ba61ad8ae895ff01740384afd8d4e189a57dc1250b1601a41f28af98bde19b6348866c95ef057457ac02f070a01da316c5dd0c592bce25c837e8c531aa43144af1805e2bbe115807895db01e4565cacb0c512bae1eb837e95d300ac0264ae7896e08a41004ae58a72158a32ac6a70ca92b8e358863e95c317c42ee868709912b7e25a84c895bb033c0cb4adb8c4e1a9c2f44ad9863608ca56bc02f00f12b561b7820095a717a4568c6a70be92b3e353860e959b1844565c6a90bed2b2634386730be12b1e0e2801e958b079423d4ac3817e0ee2560c1c3003d) (ReplayFast.packedGroup 6 0x26c3008ad1159e2dca679c4f703da11ea678c3d701f515c600f8b3503ce0a022b7c56f0ae20dfa118c01903ad05c6118817116b933be11482028abb14c42ae4ced807a2c2a675c5c119d30c141964ce789e216d2672c09701a12dde1e08b7699870f2c1bf4647867a330a2eec471093312642ee865a8c43191c3104ce3863e16e2670c58107ed337e1fc83ff077e1604571c6430d02132a31ecae3083a0c7c2da46238c4618f2644cc8917a9337609683d107f1336e1bc83f8990b12d41e08c8499b305240364c41804631025f2c3ab17c9335e1eb812f17a933560108cd3823a0192668c3d101f92ffe5ff85e2999f044c1e183e287c319b41f04ccd824e05ac5ea4ccb82e601fa664c4bd09760e941cf852c998f2b4c5f44cc582ba01da661cbdd0966197a660c02b18bb008462e4cbf8322132265ec02109922b240334cbb8786197265cc02500cd32de11f807b196b2b443184cb3889a0d4a21ac43507f532c61138ad115fa2bbc0058c9c995f2b4457a4cad8c5a17f403a4b4f82f62d3a64cc229193132ae06580ac993312d433386170c5e32620bec17d00fd32a63088629193332640764ca787aa0f4c6414ca5896a08342648ca38d0e1912650c4b50c85197e32c865e96a305fc5a84c9f845601ea64ec4b5041a080264dc4b504013266007820095df0e2c5774c97826e19fa64ac583085e0fa2649c2870ab1324613d8232991b323404d4c8f87f60fe42a1856f0a593236004804a9917022462f45798af20c642da4c89862e03f2643c0e7098532161bb866d181d320e22e84670a593206015802306b62f746058c4098ff06446384c7d981e313c2ff867098f713ac63cc6930bf92dce0148b7298ef008c0148c410bca178c3088ad116e52e465c8805498eb0d7c5984c73818e0ef2638c4b3099131be1c3864284c30a5c1304c6d87322d82607c42b181d31ae0998c69811a03f2633c37f01fa15ec15b4c6587960fda631c08f076a0e6a630c161078a2d0262fc161078a03b262ec1171856310262dc03900760a021ecc3db07b231665f0834697bb0e0c5ee4bc382f22f0a62bcc3706fd2ff61e1815d17fa03b262ac01903a9314e5c18c4695b712d4109820515b601a22fdc61d0bf51a9e09986a6989f0e246274b7382ba2dcc03b4c518112026a627c16300ed3136017838502ba0414625c07715a60192624c32b0e7d311e0308aea8ae70c5c2b94c4588d62f4a621c02900953106067804a987f10a41f04c3d844201b2617c53f185d30ee1c4816500f530e6054854901550d261c18471069130de25e84bb0a5930d610584b7169617cc3334c33978214b425e837e9863149c1dc4c278712309a617c2990ac530b62358344985330a45db4a1b8216286a615cbbb00c930a65dd8b4a984f059403b467d8bd22b4433e4c2589d61a3434786290cb22b9c611c00b0699177e2f885e90c5a2b442ef4c2195b62b9a60fc67d183b17dc2f5806898370a542a48260983317a40354c1788d60d1a60ac44d08f519f61138ad684c719f41314c1380fe00e41404c1187220ee25f4c38b17d1303e1e083e2981b029c130459d8a861672605c6550bc530260058074980f0e540494c0586be00dc02a4c038112043c0764c018182031400f4bff95a201da5fec6130bf601da5fdc58109992fe62c184ce97ef15dc2964bf586b22fce22c834497e300dc00f4bef8b06132a0d9c32103652fb61138beb0bee01e25f5c629096a089c32e801304012bb61138aed0d3900ce019805297d300a45774be78bd201a25f2c3a30a592f8e091802500d52f86230846d0a592f7e56783c301e200443214bdd88e20d325edc34d17b313ac5ebc6930cb52f5604680f897a70e9c1a34bd1878a16a25adc02900ed278e10c8b4a81a7034c06b82808d5b00a403c46a9807a0212353c08d01551a861e683cf08c214b234ec4b50d23089c101468b884215e418c82b68cef08ac56b4673801201da332c4b3045613b2329c43716b5193601e807e8c7700a42f48ad100f1177e03c800b040116a601289e28ab714c431d454f8216177a23ac54f08e9152e2a5855a8ab3152c2ac455d8a9615722a6c54d0b510d2619e8348869b0cf41a64255848e095212bc24704ad0d2e19e834a8ae709342b946258ca61892320c6a10c8118be326862e8c2f193430b45ff8c9a17fa32ec6a90cb9144635685108cc71ab433b46478d5a191a325c6730c9502de34880b68cb31a7432c46438d4e190a330c6a70d150dde33183768cbf19841bb465d8cbe0dda322c66506ed190e32e837684c7191413146418c86098a303c64104c502de30380b6968b018402f8182963f04a433f4ad7870a2b5a2b3c5d70acd1bfe2aa86fe8b6f0e642db4a298aaa28a2584c555163d167e030859e854b15441524b078aa22c1a562c555161103ee03080fa81ef018407b40fd80c203f207fc06101fd021602f80848b67154c2d942bd849a0af215dc24d057516e62a985b88b6b154c2da40f980c203e2036c05d00d915962a885648ac315442b0455f8aa2157a049c25101250986125826088fb155423e44818aaa120223cc55508f12b0e2aa8ac488f7155423d447f8aaa11fa03fc05f00fd14ee2ab8ac2876f155c1db43b98aae0ee21dec5570779147e28f8b44894f129c29d470180ba1c024f1c10b0112278c0354bcf874a)) (q (ReplayFast.packedGroup 6 0xaa412080f10c6136f60468131015103ee1e880fa98270f5c6094c6b991e0dfa56cc64d15b233b2522c22909d5287e18883328c1b0f44635454f8a9e183408b8123148918362a7860d143d36ee125824f03ad05f601c817c9b7305ec042801701fd36de2aa8557007a0d5a4b0c3c3078225826dac55506ad303e08e8c0e9b670f143214c6f878212dc6374db1878a05840774daf84a2093407e4dad82f601fa6d5c12d02ce2e442cf4da9811a04c412f80ae9b0705cc5ae4c13811a03fa0b6c16d182535d62cb814515c9353608580ea97930e1c5e44d23817603825fec25f03b12f7e08a8bde97d704245fe4aed841a2bb24e3c20d17d51fbe1048d4c8fdb044c4e34469871211a216ec2dd0fdd1a7608587ec830f0a1c0c342f985f2360a00dcb070035180621e8d7486e3004c1b8456d804618022adc20d0d39091e123855a8a9b0c142a64307860e15b2224c489089111d629884749657110c691455d850e1572178c2f1165516de2ab85b68f071e043b985cb0f05369e19582409b4b0d8c5bd4da3889a12745614da18796367e21b83f896ab04cc5aa4d9d86be0d126cdc36706890ac61e8813907f905a609582b102d203da6ccc16b07ae04ac07c4d9788562bc61e08d068dc700bc1c286e315e136565a98ad916d9364e1158c3a9a6b00dc1b18d349b2300a46274c8b8206322a26fc22109bd3146067810318a1363e29e855e87d70e7c1f58b849b1b0d942324d8b80422edc5dd8d3a9b130cf41e083810c85361e1ad8646868311641a04ccd87ae33326c0c36508c60d12649c35f068530be1c4807695ab089c56a8bfe876f0e441db4acd80622d4c1b3838f034f069c02a4651878231ba2c6c35b17b915a61158acc830f15a40c38c928ad7023407b40bf817e038227fc4ff06fd09862b5858c814b152405282608ab30a442ac45698a6209522a5c5310a9514e629c855e849315ac124454d8b8215a42a6432d8ca20cb200dc01b185e1bf40ea4d4784262ada101c35916f507fe02f8a13046a3602078cafd159e080c0ff8375001e03c25ecc38b17b1271e1e18d47138e01a26c2c59307f515b62b6854c8a7f058c52942998a7e0a620c6c18b168a06326c1c0a707ea039c58d4299853215926c0c2270d812cae2a480a7165535fe6bf8a43022629aa6bfc105023a29426becd7d020a042c5134d7d943a045c5214d7b86ce0e3a6bccd7913ee05845064d7982ca05745364d77842601aa60fc20b183d33fe08789bc9723005c03f40d98636015402b8cff172203640f0828096030914580806888ab14f422a4d758b5a05d421046e38dc62f72588c2a50dfa016a566c16516222b3468b4d4d87860aa46a68bbf19dd35ce17983369ae301ec65a82408ba30c9c2c385d09adf04740344d6d847e0a241204d6b829a35626b4c13700d916562ca852c9acb0f2c6b2408b811602cc0764d67807a007a6b2c4330841358e097867e9abb2fa41158d5c96b70e245ad4d61844e357e5ff8d5d996a08fa6adc21d15fd2e561e182a91a9a003c5ca4d59843a01b26abc03b04650b8619382e099df12dc6774d5588760e3a5eccbd900f1354e01b80569aa300bc5ee4bdf855212dc5ef4bd98bfa1a4c276433b80320cec1a9434d87062f641a64d4f8c5e1a52605c44d08f12ba6015835b15d2302c5ee4615960601a2170c58705c10dce2fb85eb16e50dc61b8801106e6353415486150c5a08126a6c2a9022a03c26a5c14100d935260988b4e9a8f044c0764bff844e01e223ac28704ad11260ee844908e911a60b18bfe86970e141a5445f8b2e11040a284df07f611a422f8bc099eb082c0334645896a084415483770c8a184c31680f1001e33d26a2c03117222d4a6a1c3c3021203b2315c11f08560f043154b95959e2bf40778b9503fd342e1ae834086971954568802f069601dc1d78d0a869b00ac1a64d41841634fe1138b049a7b10cc1c74d3b8432019a69cc0c7077134de1ae83429a6b0154596c351017e2cb21cdc09107352be657c806a9a67150c1d64d3182e61932697caf900d133961428ce48a970a1c2a54d2d82f603fa695c121022e299200ec01d015934a601e83509a4f09dc13380e49a4b061c12b4d1f803a075268cc38506952d6e0b28b5a8f27052c058478f87e2150c2cc409d813a007a16ec2d905ba0b3c41242d585aa1fbc3c782c10f251fbe16a82c505961fba5ffc02917fe01323f6c089004a346407842d58f221fb416a87f28ff309341258d1e8fe334943fc87f105821fda692cd250fe60b343f74d25858e0b5c3f640b9817a02e400f44f789ee0d4a691c1451a43164c1ff4d1f828a0cc42c982fe9a3b030c00f4d1b88ee0d5a68cc6130bde01aa03ac02900e9345e017838500f9324e2988c928bcf179c11e4d158052013201fc03f06a5344e044810d18752b5e1208cb515ad30ee61d8d11959a2c42687c8b715ae23ea686c2190995342e0ac841e9a13044c1e180ec9a0f048c5b98af995f20f8a682c03706a130261068227048218cc318862915a2302464e4d03848218cc31885eb15a2019c000807498ef040c63b4d01820a08640344cff818a02ec02a4b33966601aa1a5c02f069533f61eb816b083d300e1e18c0299f70d8c1c74cf98552199c317820299ef059c03f425b84b602a267ac4b504092dce012812300c9180606781030112) (q (ReplayFast.packedGroup 6 0x13e418e85b49cb70c6c11948378b7a170c41b4cf384e614ac1dc4c43844e396c5ff4077809a01dc6214c319a5200f41a9864d1616031c6188cf289fb13f40f68e4298fb303c08e8c7d0ce2000473ec5f319a503f61ed80fc8c1b18341584e7b843604845704e018432089c7004e7980c20dfa73bcad115dd39d6664837e975308a41058b9d06562ea2739c6370481375e2198dd69ce30d9c6aa4587874e161a020c041182a0d12737c3671a792e5e09a8b969b5b36b40bd8b911ba700ec6e98b5c9cdb12cc5d7453d8a7a1592735c17b084138b622c83469c1f01741a18b8f971e330a6efc2191ade17c42f786870cda2fbc1ba8e0e9ab308341138bef1b82369a20ac64d071e10546944c0780be2db42798cc293c30084035479d826a3562306c14b011a38b430646238b96377a12ac2550c4607da12bc285012e095a3cdc4a1160d1e662358d9a85bb044409089e085ab0b5416e879d0f320b0c3cd479d85a60b243ce40bd817602f403f44bb8b7a1dc222bc5c70ef503ce25d845681830304079809f180d0c6e585831b00fd103e207837e80cb044c032419d885e0672734c3990186024a617c029185d2e761058d6e8c5f185c3178b9c9ccf00c4138826f04662c2a732c03d06a5398e30880ec81ef09341288167024e03da730c00515cd03fe1eb824d04a203fa701c5971c05359e02f824f04a2359a25cc4b9198503fe0b580fe8c4f2b9c1148627047d392e02f8e4a9c9b21f40ae8e4c9cb308a472c4e5f8452248a72ec2291239396e65a823c9cb3089c45c4e5780522ffa6d7c21f1b5d395606787049ca7093412587618ec21d9416687709ca332d45d14221844236ba727c05d16693926126825111b239244904e4d82b20934128887d1102058c07f83d7112d32be65785e89b5f093c125846b03ad23960808123021623946d788c897e3093c1288bf097230f5c5c84e4b80622cd2724c3d701fd391e07280a89b5f0f446d74dcd81560a5c0574bfb807a017c694833b1b992f7e082895c8c1311645fd83f685672b3c108860917bd03f604682b301f9391632885e89c87114c23d4e418be601a26a6cd4d0cb538fe14e80e49c7b0e741a14e3b82f62d7271cc17b010937be1eb8dee99c32f3c1a3845908c2131c5e08ce08b1b00ac2c64e378b020ac271ac16117a138ce1e1810916f1361e01583831b0d386e2c58a8a9c2f160c70d4c9b80be00c470b4c2389660e0c275868d0d1e18a432c8c231935385e59a8acd1c2d38c60ac8bd09a47014c1348d229c2f0d9c06c4bbf8a46166a075cbbf01d5220e4418881050124be496892f0501288e0828117144523a647388e90501353634984e69a8702ec0c24d2b81123532620c0ff01f204ac15b4a658b2e38322cac5931c1916462c8859481df03ac077800f06ea0812526ca65149a046c5234a3180523102516cd2b145a046c518467382ba19cc6a14d9f806e0d8c1a841eb8ae207ac1404b71806e0d8c5b8460985521822147c4331c2d02ce088895c80ef0a3c01486ad00ee076c059460986da0dbc5ce4587879604fc6cf43098b0e2dda059c0b3061218225d9c433176538be0ae8d429c5b0bac0574bd582622f52715c27f04da0382714c24b049e07426a9c3631aa5252e08b811b1295371e08d811d12ed0c5e18b8d64831f063c2b1853d07f92df66ee801900722df22b9cb550c1a15cc6e341878b7a061a2e3c5a50ed617142e387769c4f0fd42d04cab8b0a32aa46ec8db11ba0a02712c3890c850d5601b83549c47148c2cc4e218b4e2f6270fc87110da0a0270ec44107f5386e25984c69c3331e45e44e1787960d2a70ac58502422cca709c12100d5384611685df8bbe019a700c0670be217a43168ad11c0201e260cc2a9022203c460c4e0f823a2de26e4c10502c237225bcc58316f1065e62f8161032d38361e8813907f536f612f8dbc81b300c45b680d916a5371e0998dc698cb10cc6324e0b889215342744db9855203c2690c3d71b712d3e0998b4e94cb04440828a64825b052c69040fb825a03ea1ffc13f07fd36ce1c08db29c1307d4574419d86560672703c1bf003d066e216832b0335317e0828c5e854f09641534b03960634ea702c2c70481380e0a283fe9c03002c64d4dff855233ba6fecb37099d06b603f801701520a4c0d64d4b843a352a6fdc2170b16133a6fcc65d0d1937de2c5811507c937d618782329be712cc3284df1872214ec0544b23885618ac08f8b229bdf05ec20f4ded89660e0c3214deb89660e0c32e4b95822a2e526f4c57b057536c608382a91b61379e0df84569bcb12d410684ca9bc70c946344dbf845236fa21ac3cb086932ae25984ca98d308a41048240825f04bc63449dd83ea27720cbc197010e32aa648c2771921378657e8c9c85e70c4417983329bbf0b5c0c34ddd8496093c0ea406d843a01b26edc4b1099537662388a4480db051c03640fd826203f25d1c2171745375e0a583f88c8b0f0c08a86449bab1a1c56f4dd3862a08ca6dfc2091b7d291625b8a449ba3097c3c94dcf863a0c3c2ed4baf842e2eba5c8c17b172203fa6e6c5b7003d2b7e1068ade9b970894676466b833a19ac1f44ae389662b8a6e1cdc3099d3726195842d0331371e1e883fc8c1f033c64581030112183a6e2c209020e0aa46778bbf1b61370e1228dc1832218ca6dfc325020e) (ReplayFast.packedGroup 6 0x934125849f105220bc1418535059a095224fc52f0f5e16f431286a50ab1061e126824b0f961f3c3ea87d7059a061a248c1fb1bba38a426d8459043a363445a8925138a2262243c491090e1f8c40c84db090a2052243c48709161fa426d881c8923205c3f3881f09b6124440d41fb891a09c4137823903f607342468e590e7107ee0fd826504e2366c0fe41fb891a07cc292851b04de0994252850d0a1207ec24f893310ee138c19a859b0ef623c2271c4e3113e2d2c2f886371cb208fa271c21d1b7512ae19385851025127e246849f095612b428685090d820d4c01381f304e209bc11c84e2914b08ac1c58d5e89c709bc29285b51cb208fc3ad87590eba18cc27181911abe22dc45d85bd1bc91b0624681fb04e209bc11c827304a2010c72c86c115821ce224fc49f0a3d221619e8ae28f9b22141a147c98ffa13222ebcad50bd1174e2eb85d30fad1e9e126824b0f9a093412582c705ae1f22246c48d00e21e9a157cadf055e2ffa3d5c58b16bd1e9e3d38505091a141c452848d0a0e14143d548c586ba0d123d5c5250a36356c2cd87aa914b099413881fd0a361584292826f1ab60cd42cd88a503ea1ccc39a87270b962462452c8790ef6215a451cd5f004e2cd2442c51b0a5601bc1d647ab84ca09bc19a89290ef623ba3d3c48d0a3614ac57f8d9b06ce0d0c3d481cd00b62e9c1d647678992185622c8d9a891b1d9c28385030f56231430a87a703e622142468227047e18cc31885eb0c522b444df448d917622946ef832b116212340128b6f11451e9e3d585030a0e1d9c30a88c5049e092c0ea836708b20d0c3d38885914221f44428e4d11870cac60447a795be271434488bb114a17cc6ef8cb911620e9c45146158c2a07cc5934615918a1e9c44788e7118622ec48f88c702461852461c5250a36239c2cc89b30be232e44618b270b06366c0e6874a93671a1c31b823f1366089c45849b38b0608da473c36716f51e9e292851b04de0994125825101aa02a4080813f027a166419a87a70c2a22843bd88868c2b089c30a48c5913a22dc49882271366239c59381f3047e18cc31885eb15a232e46878b7111892c9e28d852b06ce0d0c5bd805b01aa0eb24d9c2270656340c0ac815d02c639223b3c5030f5614144d9889d124a1d9c69f88b69367099413881fd0ffa26cc426884f138b2b7c340868915a22bf42f989bf88ca34ea4d9c9b3136e21f24d9c9b3113226de6ea89e2936707d447949b19abe08fc1b78cbf0c6523ce1138adf1b8208fa3fec4591bb91eae28187aa8e5f1ccc39884850e5d1eae725890d0ffa12d43d547fd84ca09c428281fd1bb91eae2828e4b08b21eac4368cbd11311eae6b38e4b10be223c6c588f28f5319fc6bd83671aa11d9e28188728ec71d8c16087668f4f22ec453877b864e394a3bcc4670ff91dde3bb87790b7a1dea01ac03500ad1c8614f87208f4b16f439b4789861e0ce23a6c5bd0e99153e2a78789137e26dc08189c48f1712d46ac47898f122c9c4d94789823204244d846ab936a33fc4e8448d99ea082c5d54489891a12243d5448d891a1e24242878a891b123424987a884c31aac13045bf8b7e1e9c3d24a778d5e0c1a3d7c29103b607da2dfc5c90b7e1eba52fc209150d291e52f8a87023e04545234a5f950e29dc0838a5e9833083c60c47a78b7a1e9a3d6c1bd03a50a761c584b305391e8e4eb87a194c2273a3c6c31116b912263d684890f191e7e3cf87a10b861e8a74bc30d056d078e01d807e83bf078c0ef4e9586b238f273fc35d1a6e0fcc1c74e7d89f208ca6bcce7d0ce1350e21c850e96ef160c5bb4c15869e0d4422681ef0a5a30541ed8ca789820dfa27bc03d09ee33b2627cad3189d315e0098c9c97af058c64f41df83be007a2bac5750b652bce1ae897c8a7f017c57943bd8c9a01fc01c83bc853f35e4521853f13d9063e14f818e974f2c541a14a61845a2f5a413c42f085a2a72412c16302ba29821a6c4b706991ffe31786888ffb329c62b47b18c5e19c2269c4d306fd107e21d817302fa2d7420f87b116c11fee1b38d9b0686151c65383a318ad135e1e58bd3074e375c632837f0a8215bc26b859a8f6b320c1a247b39a4e350a3d8c52307a639fc210441f883e108c1ea8e7e8817092c14a828085bf0b7c543858315010b7e2c28ba685a30b7c168882485a70b4c3fd87b308161ffa169c2d30f62100c3da42d3880a101c3fe42c385860b6c16988269d2709a413d80e488bb11746194db386be00dc02c48378b8a20da644c33d1b650bce0d082f28c1f008c307466587161992636c08d1911239608b88e484af14dc12b4c6387a6318a061c0c318d9319e0308c6688bf087c22f4c8d80463232323c3830c8d323e1bc8c8e97db08345f6465f896e197c2c64e918aea0dfa747c089021e30ea6a9cb3f093e354a746c39d18f93a2e2a383ac82db02040b8816c9bdb12cc1c384ea95ab0cf46f648a99152229c5f044658002001456a436986d21192651c4b3194631c2744caff1b360d9c0e68056869b11c4114834c9a1b12cc68645178a4e145c1d64e87960e363c1a34e8586ba2dea741c3a71a6d38461b28b30993f0e2c64f4d5187e60d0a14ec2131c2106be1a7803f1821038e0d781b1053a038a0d3cb530062069a1a5c34b0bd12f5e6a88bd71d0311c4259838309d537566ea85f09cff)))) (q (q (ReplayFast.packedGroup 6 0x9c42848e6703fa028c6ee40f58042382206ec90d00ea09bc246827104662db406e8ad916ba056407a819303b607ec4328e5d13c617c4343863715be11640d241fb8786044c03a826f091a09c41198b6d096a08e40fd88768473123401089e3167a17c43f685830c5a003c57388fd1266362c286892683b701d4137848d04e208cc5b6884d113e222444a8383067a0f0c571865f0b0608e20c9c48d00ea0374137827104662db456c8b5d01ea064c29484810a4a09340ed889f111222041148b910eb216e444b84710eba169c11cc8990a1a22820edc27115b212d412681db10ee214c432885510b22e445ce833d1c8a219a0edc27115b212d4137826504e609344f185f10bd21a1c31b8adf08b2069472e822911ba2e4447e8d891cbd0696127824b16fe08fa0c9c27104de0994139817302ce235446d88531106234c466838707820cf461a40f580ea09bc246827104662b645b685250a52130c06e805f04ca09cc1bf83bf07a203d446d8853110623342eb89e281eb037403a826f091a09c41198b5d0a4a14a4261805f06fe03d41e88273079606145bd83bf02b22b645b6824b04a2064c0d280a9111e16a445f4193896a093c12581930ff2143c25184ad03a9064e126824b04460b5442b8887150623b44f18187991217a207ac26f07a209cc1e5818502b20934125814507de04fc0d082230fe2221c54188cb17a222f206ec07500be1234294852504e209bc1398e670466130c5ae837f0cfe03d40ed80dd169a061a06ec07504de1234138823316ba19fc07a8101077e056456c85250a560f740b984110832064c06e887710a607ee11c8858832723ac46f82391191037603a838f04de123413882330cfe2d741328aff05e604040ac852915b2120413981fb03fa09540fa87230e4e1cc43968737064a064c272870511e201b406e4255924e23dc46b8239867a0e0c64c41fb894612b46ee41db80ea09bc2468271046619fc5ae826515fe0bcc29285290986017c1bf80f502020efc0ac8ad91cce146c1398873125a236447d8229096e0e0c65486570d1a163427689250a1a24c45e4892102e60f2c20888e90b320e3c41b832b095220420c3c3cb0309028e26d8e2880eb09c4137848d0472149428d826504e6061c03a84831cb2028c0ed892f0a1616d42b082c11265076e051848d03f6061c03a8255167e3964241827104de08e428d826503b623ec285856106ce121a0edc4830a36099423887c10fce243428584db0ac2206c249881e814712340fd818700ea095459f82cb1cb209c4137823901460e2c0ed805d0eb2228c24783670ea9076e0ed84b30ecd076e34086890cc239dc2f98e810002019c44440a3898a09c413782391bba116405189c5113d028e13782650cfe2bfc10e88f106ce0d0c02d80a30f9a0ccc475832503b50b2e0c38255167e01d40fd827104de123411c88ab1cb2123445c84710fce377422c84db116e3a0463f868c84ab061c03a848303f609c4137848d0472149428d826504aa0b2c45b884f0a1607d42da8561117639643e384870f860e342e187be8597061c03a81fb04e209bc2468239059607d472c8722859709540c38075090609c4137848d0472149428d826510ee21cc115850b0b6a158443c82c1890e0e343ab875b0b861d7212ac18700ea07ec246825505820b2c43b87fd109a124625984c90d021a2456885f315de000403342cb83ea00a4452889f1cb22c12160c8b9109e1ff443e829196960a265648c7084ab061c03a8483091a131428781fb04e209bc11c85250a5609cc126824b1bba116472c8e291c9e0874013804306ba095442788a903ea1f043de87b70f72122c16682c10ba61f0a12ac25510ee215c1c58cb115da1a043188e05099d09560fa89b0830f12340fd851f0936377203ac1fb091a09c4137826504e6061c03a850d0a16249c45a8e1f124a08ac1c58be9005217dc2fe85eb032218dc1208b4b1132377422c8e29099e2bb410e82c711dd01d60c3848d00ea0e3412a827104de08e428d826504e6142449388b51c3e15844948e59005212dc3ab875b0b862f6212ac48d047736342874075830e07ec246851b04ca01d445c88b5109e142445b84b3047621f401080670be21a1c26484590ac612ba11dc27104de08e472c8d5b116e22ec292851b04de099419a859b0956229a03ac48d1cb2061c03a8d8d10d901d60fd848d0476142403a824112262fa42fb85eb03222d2c12a84b30f910956498889d064e2a1c10e8e2884771234616850e80eb00a413785250b6a09c413282730c6618c40c88ad117d201d403c892f126605641b7838917de248c6b2891c830f01140fd827104de123411c8ddd1c52136c2488187124e22d428788ef04560d9c1a1823b03b617641c7423b849a092c3a782c10ea1076e292851b049a092c4018809059a0b2c4098e270f2d061e138826f0472149428d8265049a092c28684a1066a166c0c381db0f76200c404880f10260a0c29a84a483b70934125823b05120954403880d10462084160853103b50956144824d04960a4440f880b100a0774163853504a90a46126824b0b96188c54582c7100108ee3db87c30c461f120c3c18704761e9c478822b114d061e13785250b6a09341258187107a20b441f883310761f64148852f094b0b340edc1dd04a9061e0c3877103b6) (ReplayFast.packedGroup 6 0x109225dc46500cd0fc63c183f109761dba2e0c7350f4a1cca2dfc31f05690b4616382d08a5f16fc38e43218a5e20dc42185c110690b5e2ab8db485a32a2c164c5c70f050b1e3b08763058e0b5c3af42c385861fc4168882b059220c2161c32105861fc203cc22700520e2468a85f500f1214e2be82b681a7034c058484f87862d0a426c0290f2d121e243807e908f089c0b18d7085c30aa452a41158552082408a82e11b72192216ec45f05ba2792089c3c302262be2422c251049609cc1328e46907f195431847af82c61eba41ec0251c2519f633e8cf4893b059c24e417582ea07e241dc35919810666195842f033120e60328cd31485204e4098bfe9067024c2b8482f822625722aec1eb0ab9183640c860c905b16145cf48299cb62c2a411c3a7104313942b945c3874e16f42e1481f80c20f441bf481d878637da406c3cb1ce912f625e880c8943128457a46458112191240dcd0902b2108a40cc5eb0c520b0240bc549075920562f48b728613049418448138bfa089c739480f87962d1c5c740ef841203ba322c02f0c8903be0ae82a9020e03ba406c3d506fd1da619b878d0ed1202e0388aae9013033c4da4807819e27a20f3c6110c5203ba029c05d16a21c040188b6d04662e1c13481e707d6014a402cca10cd1200e2c58b56900302346368c668ff319dc1158e508fd308a464e478d864a2ed23bdc77b0f1a0ce23f3c32516d10f762b783dc8fc711ac53847d98226290a3ebc31f0fab106415a477f841208a425b8c2483d307a423e46459a22309a15dc57d05750dc61b886448c1b1a3452245c5979e017c1a2834308c21492251c10d09450e6e1e6839f073513b61068a70893b049c2b543db87020cf425b82291bf22f220e3c1e5093a2c220b2c1650712044c625418980c20f6c5c2412f8a8e2e6a07ccd9f167e366c20b8da3161e36ca062c3c3168102ee0a48cd900ba0f44046812f01f231b40c484ed0176031461c81c701510bae66882eb1c190fc62e085c50efd0c061f983f106010ba6259860c800700bc1c28beb000631320f7c57909720ba20f4c1e903de007a15acbb11d220ad23e6c02508be01aa3e5c105183a2bda020c35d06a201041a746f780421bdc4f04797823a1e5a3e4c98d0f8f29c40678a3a8f8b0bc42ed46df85f61b7a3ddc21714e118f62ea83368a6326844bc858b13290a1e298828682a7356c0a9454b84d609ec0fe442196c2031c2104287850e34942a542b3822a0aca1bcc3790c79069e10d87ba81b3069c06c47c3834e35123e0c31d1cf9110e1048dfe84ab0514221424f867a093a110c22104a90d361ad834c85b70d9c57941a7834e0e3a168c2db05a11efe1e58dd6882f0d9c1a14397872e105a0cbc105032d06b606b81ac8f7b2b3c5ca42b395fa0aca3ddc0251c291ee601d8b7c8f6f0cf46f547af82ca290a254c4a91b1d1e9e65a82428f2f058c6254789870a17623bdc29b0f111d9e11584b317b11d7602f875b87aa329a3acc26b14550f4e1e983451d160d0a3aac519177d1d4662383b888d307d4234459d85f616723a7c38907822fb239cc343068a0e7422c8dfd07cd1b0610c88a50456000458146ab989e2cba352c38317b516761fa859c86230f5c735430f86220c3c5ae46a187ea2c6a33ac29b06690cce14d83328ccf0f2c1fd45a39d22339a28dc6ab08be146a2aecc5b010903462ae85a301a1197e14982ef066918ee3588a1e8c4b12d42f885e90c5a315c321462387420ea45c2460d97d208ac1c58c7a8c170c9408d8b008bb308641138e01040312d4002800104022b2c5ff45d794ee19d22e9cb6d03c236522b4c0890ad1172e5e98b19179e1a820dbc1b716fd170e5e9808f17c116f61e7856f07f9110e2218d848b5316e42ed456d99260e7c1d28d9d006e0d7c1bd83cf0ac22fc4659852c88bf042c0918a5108be045c0858a4311ce257223fc47f145207bc585451f88e235342c6445f8202048408581171486147c6c688d1119e292c52a856d06ba293c22f8d8b14ad15b65e78345068611841cf8bc10b22387222fc59708be0de470e4563978231aa2b0c5570aaa0d3a2acc5970b26143a29acd3b15a62bba297c845108e172c41c452988ee379a292cbc11715147e085812314a1146e51a8113143913b61358267031113961d3860c89c70a4c14d81d489bf0f042c18c3e89b715bc5ac427584ea099c0fe44cf878e2e2220bc4171a7112be2c18dfd16ed09be1ae826e86830e741a0449184321242256ca7d08e20e2c11684b718f619da255c0e7068d12962a48c0c89472d6c0b283c50112128673185f6811f023c0a5825f074202ba24cc3d306fd124e1ae8c2c891b07d46ae44878636061222ec39f08b912062388229184510466a78ae687df00a468a85f515dd0f861e08bf90b0610a41f0868487d702e407042f3896a2eba16ac3f307da0fd45c642cb874a0faa160c20b1cc233d2137c4151861095e12b860b19c903260648d1c84ab30f42358c1719920fd426f40ad873a38b2055c0ab015a097c0aa424f896e0e0c333423989660e2c33341fb849a09441eb8d2c83b731dc74a856c834b09c413281fd1c5101d603a820b034a076c106807483b701d41038aff1139069603a82091b5e01c444340dd8b1a11c41ad8498814718ec5a5407581ba01d424680a2832708cc5ae40a384ca)) (q (ReplayFast.packedGroup 6 0x34f223dc35d068a010469b8461072200fe1dc827b08f600fa268cd8d089e134449a89d5139e320459889b489a30d643d189d4817302e4072444f935e113c284838b089e134459f850d08de275c4ed822b096613ac34a8639041a369a268c44f13ae273c11584b3005e2f642d284d113a6169c28689da89a3275c6b2850d02b2230c4ed4479887e1652227c9af0f32275427089d7020e113c4e74107845619dc63c8e8081d7041c075444f86c60e3c21f850e840710cc33340cd9b1a0332086c0cd021a270c227820288e710cc5d984db0ccd113e4fb850d1aa635ac2848a710456113c5f485f7032229d453187bb1955113e4b8896b0f760c9c3418caa8407270c4fb83651a7a1c0433f8c970202290c5338a270ad229b20b7c34307e619fa086c20300de033408689af0a1205bc49a80290a1a0ba64eb89d313b608ac2598e2082df24d401482e90a1a14240b785a50ece275a204c1450b2e3872174c36116f5043603789af1b4a01bc4e7836b0a1234f4286806f13ae274c4ed822b09662f24346868f0d2a1edc32c85ff1a32102468b40cd819a29ac0668a9f05d20d64066810d13a23554505822b02762bfc6a58b1f040e12344a8899312ee344c4af410d85d20d6406689d1027619fc58f8d550282113c50b8a4114ba2aec0868a8c889f282c57f820709c204ec42c84171d1211e401388a5089b0d640f98497091e016c22a877c85d3033417489d1153e282c4c38b6b09190ba60668a9f05d219fc0a084e1027621640668a8f019a0e0c23886e30efe27f2174c9d1019b03344e182e90e02325c521867f029a0d6469e89f70456289c5368d1314c50ba617489c309c20c1602e88c500820d7469b85470aae0cec1cf80c9077210cc66184d1089e01d42878d6b17c2323c2d5858f026e3594358863b0aca176a174ca6f13861c0417489f70dc625b41f78a2485d3270c64b828b86ce39bc0c18720817f2cfc5b78d9d1b46113405f8db2819b01bc06689d505160d64598428b88823a0c145887d10fe172a145c6e3111622242e540cd91ce26bc3238359126a26d44ea802900462fa40fa822b0bfa17e431b86d10486012414580cd185a2fa42fe869313aa08ac246888d11220e2c27089d70a1e0ba45e382170b7611cc67483051619191e4ea89af126a0fbc4da4355806e01746ce835f10a611840e68ac71586191c1aa486780ea215a432ce7101f1216602e803706c62c7c38e4857918a010469b81dd8a2e0772329ce7f0cfd0ae62bc82b90ca505be21983cb1aca10740b789bb16c215f43aa8c6490ab0f4409b83fa8b87052c2e141ed80ba07b2429cc751b3a36cc23080be909b00c403f817f16162e1c6918232817f0d7c68280bf04d211ec59f480180be20045fd481b878a2572157c227055e2b7a028c02300a2013a400ce650e3a2b1471c47b181ce0eb4261839306fd0fbe0fa83ee8ebf089c1148a12810b32440424205840a28f2323ccd91ad239a21f7c02307dd17d66f18974840b033c53941e78bea395a099c3d102662002075c2a902ba079c2fb8cc50016002407582048c27324424345b7878a33e2108c4b5042115f60a28da083db1d6c0f643a18962338207dc16b01f50d5e18a82b6842304241e182110f6107b64268c5917c20eac1d08be483d7324401e8db700be08cc13481ed06ae16dc0f544e78d0208da1bbc33d078612cc1bb86130f6e1a3432b84710c8e0d242738009075e169440d40c582ba03122bdc57b0af90ade15b857b0ebd21361d18c629087033c519483795120dc452c480384362bea3d8c80305521ec21b8c21106e115f62be837e906b39b411586890c722e8a416cca10bd235da016c02d0f0120ae1c883f6902f083452f402d8be200b42f447f186e619da3ebcdd519711e0e4f6837113f51c761a8833b0e39182630483468bbf0cc42ef412b825606c22efc0d50f0511e660584790a2e0d1a000c22b071612dc10588190bbe17dc000410d811204346c947a5995e01a23c1c13d036900b631b869315a200b23c0c2191971010e139827100862cd2157c2af0d02002c6f0400180022bba3bdc10318751dae1c4876a8977082c25d476b804221323b1cc7307791d861e084b50e9e003471246c18b6e37c405746b7867a0e041e08ca4838f0f0408e842b1a5d00d658481c70069158e1928b228a530e242ec43a9884e2bc21d0cb830a510c2e01b835f180a31d4596426387520e842b141dd81ce04ba016c219096608ac1c584910d822bbc3328677193e35b427581dd089200b4185826285330a6415181d48b43168458d8bcc8b6708a4105881916cd15d62ba85b30aee0dfa221c215022201ac2f8862d08850ff65b286b683570fdc0d583fc8ebf214c73c8b1c8e9b363c60b46fb842e20b2175c13905d5147e1c1851e87a70f2c1e94481841a12020eccb0703b104be2ab812e83df1bec0f7463d85ea18f23a5c05d09e2141c27c87d716b91cfe0308c14850b083447940d1850a0342305c2150c151cf602f82d4883f34c420f47358352016a34cc29b0ef5171e136827d03f9070e18e8b5c8143347c0508816806700c403f831b00be09ac13f80bd1802070c01944579a3e02a217ec7490e9a1d2a16cc25905f9076634c86fd03b10b3e3b585c708ae173c3c042c5858a0b641678764858b1cf4162873e8e3b39a400f442587ae) (q (ReplayFast.packedGroup 6 0x2fd4142401b898a01cc00d8d8d01de066c1ac835d06ce07b402e8043085a125c02e83cb101e2d1c5c68541068d07b60cd836706b236344ea86fb1269066e1c780ef803610e42198aa513a229ac48088ff00ba0834113832b18122b5c0ac815d151e29441ae81ed03ba103c212401b80e6363400d80ef06ce0c84036842d1ac600a438086e481df141c5988aa5153a1c7c535401b803636340cd835906ce0c8421680ef092f1bec54f40ef86ba0d646c68497192e01cc14f80ee892f2a4451b8385094103be61785f70df618a43088a6f01de2952216c367130e0b6c4b78d6b070a00bc4ba83250d150c8624b8934833713141a283430a0e01d43cd84610ea60174223877906422a745358a3503362a92190c05d1ad6113c26d83370aa6240c471891b085a0c823bcc98710c6113a3a9c9c313a6276c38fc20d07121d4a372c29f14a2156c540449793a61c7c4ea401b871a36341a1801b074e274454e8a9f088e0e241068757130d006e1a18d8d00360174223849702de2a7438f8a9e892f261c42f88630595006e1a1834508c23634449888f1386274c4e889d5089e0834113838902c610fc1f98b450036104c65b84970dc91c7e1c4871e8ee7085c122476b94e22634554876b154108be1178c42881b052420644e79942160c27347718a06295a3b7c78b0a0e276a292cba515150dd65bc83750a49175e08e87d88863175c218476783ea310a38fc02903ea1c7a3abc02903ea3582348ca711552066c55b4667896a083433386908cd710bc33545fb8a0e2aca250c06f14da079c518419b819e058c6c885fb03350d2e1a58b2e82070224081815d0941191622f864514ad1d4e19588468e7f06a469a47358f161cc628389908e472bfc33f8d9b06ce35ec0e687348df707d40ba41a98cfe30140d48cfa8c930aa439186490df50aee6f482bb06fd1c8e1138db88ccf2dd46f24175841a199a07fc43b00c233340b580ff07ae33f43ad8b4902ea310436e81dd0185156e154855a8a33146471146dd88821b72390cda50dc701d4371471f841a3582375cd8f160e342a371cb7103ba367a370c4b504262cf236ec06119ba1ac640f84bf089d199e113866684b704f412d446597ca34da1c9c39317ed013601481f5044e13b411f86330c6218d43148ad10da211940264697841630a234ac02113c607d45dd8d148adb07d414243ad80ea23141ae83430a8e01741d681dd072615b41a74667847e18cc31886350c522b4436884651a29103620683630ccd14962c184c689f7141c27883bb083a1d541c88c64829319fc0a48d348303060435143dd87ba0dfa209c6dd0a4a1b82207c40f082613ec1a7440d80ba33ec59f8d9f081a15b6277837e80f7089c0b18389078201ec4e385f68ab7089c656855a8a5718cc11f42e585ca3a5a223c7a9088d0d7e746841686030d9c2838417073e366c2a385611b3e00dc2b68cf307722c3c02c835f0eb2073c0e6818d0602205c3c686ea893f01743ad80450cfe2bfc2828d351af6366c20b83670a0e2c446b9859d084e00d40e683d31ab60dfc27884f30ed21e34295844d0ee61dbc3b8849f0e4d1a3e1ae86668a83150402e875b1ad6141c2cd43bb88660f2c1dd8d648d170834409466b8656160c335408f8296023c2c88202888f111c6bd46838d0a19b471945a18ade1682260c4c1097e2f941a340ab810e02aa333c38f088f141c2234659964a01a2327c517190d0d7e1af803706a2324c1c88b848c8f1184227429d853a0102295c52b0eae10e43c6452b8eae1d4c21c833688cf360446288571a6e119c29583ac8c77105c6cd854700ba145c3d840bf817e16aa31ccd8106ba34dc020833b0ac20d141d180c900ea1de460843b595fe366c20b8367039a2c5402d40a38416028a14ec35d076a18e2144c28900d1086e08d821b0b0a2cca100c38b045a0a74109820083bb0d7469b81dd06891136241844d00b61cc422a848b0e6518e65f083448bff0f5c3458c128bf332ec2fb8cc48b5736344334599845612cc33284cb1ada0904675864f0a9913ae25984ea8313148c0c441af86ba06ba2cac37b0fa9163e1c18dd88a4b1a5c030845f135a017408189c100be058c4d544d18ac21cfa168c5db05a1113e1d28524831314740c440a1872a0282019c2730065075e2b7859883a7074c60d81d686ab350c1c7430588ce0eac1a3428b82b22d543d74221857e062c0ae871f0c761d4a0c1c1831ad6062c2708305141e22bc4fd8a0104420c945088217051625040fa858d107e0912145cd6b13f6325c73789ed1b8a2832121cbe9064a17f431b8c6881df35ac0778a84830735ac0c584e10306090c182822b05162fa42fe863706aa242c54282210ff22aba1aacd6b11f229fc1108ba315350a2e6b5887112f2260411087f91341090e0c18d6b03161384182824310c60884145424384562fa40fa85fd0bf218dc32c82430b1a0c9453e428b931a041c4be418383161384145822b192e39bc4128183046a1c7a145c4e1031608ac1aa8aff192e0d9c20b8d9b006a0a2c0e68235089a1c8a174c2e913a106be0d78d3685d303344d782e9089e13422b4c50913a91346284850b126a27544ed822b17d207d419587a685d326bc22784d10ad2163c286859500520ba22cac939126e24ec259822b1c322f5a2c7c4d10ad2138423d456986ba) (ReplayFast.packedGroup 6 0x10e455c4035806a000402d8e711556006c2818aa880b7007c01a800100b6025405ac503147902562818917122607fc3fd8aaa80b7007c03c805b014501e6538801b14e5016e20b83a316de366c22c820b00b6006c0ff8aa3155635bc2f885e90d0e2b4456784c906de12c4339807795d6296202dcd9b082e151c00f820b156a01dc486890f1552314c08e8d6f0a0e295c2f78ab702ba18740cc40358802007c03c83671b36105c2a38001012a1c841db87990416036c6c68565006a016c051ca3d003628ea02dc0d500b6073c0e6873b0e821d1c38387450e9202d424580d0812b29cc00d879914e101e603c80a300361e6404a40a3803e28f420b8b6f073a31f45514095803e0d7c03b40798f32082c5eb85f70bd6007c6b783d300ef28ec5b78aa0806f0084014801f0bca17dc03b402d800200b401b8aab0712089c0514037806e140c282801b00422aa4014801f14760254550816514ae2abc05f81f500f102fe5578061121a243c1ac835b06860d1454a83a3075613440c4846517061d4422880c880f3008403c40958036243448780598882172a01bc01b0042007c2818a71155228ec3b5850516622abc1ac8468805b0c841b9898c803f00dc016801f1b1a2a9a016c037005a079c241847a803f00b400f80290d56080201bc1e706ba34f401681e7012a16aa00fc02d003e263c05f83f0805b079c1ae8059005a007c01b801b012a02fc4868a711542031452b81dd188e13bc1a740bf8926079a02cc02d003e079c1ae868f006f006c2838d3d0a061a444c6401f9b1a079c01b82d7167e367c0168095081e007c00d847714e224346cd841703ba0c04236812f0a0e113c219855f0b5e060455b401f803e02fc0ff401f83ce2cfc1b1833b006e00b404a801f08a6390c561826907d6016200fc1e71b3e0d8c19d8037003e0e6404a80bf0819103e0f383631859103619d81ff01921d4438e40bf89c2079c01680951aa602fa100c1e7005a1034100849314e110360168a7283cf079c012867c83cf079c0168a66880b2abc6408a9487e308044c643ef95461e5c55541e787de045c00081e687df045c00d8503183e2a5211dc20b00d5079e60f8a9682430f0c529402d8242079c016823b15422dcc2f48ad117d22ad4282828f9a822aba11dc12100360a3c2dd823a851f006c012802d005214d455c850d1a822ac2090c1211859079e5bd812183ce0d940908aaf0036080455841e7805a0d6401281f51a2a17942f58b730bc60fbc34a812106ba243c4868aa1152a2ad414786dd0c8a2aa2090c12106ba0d9401683a903ce140c54b41e7804a0e140f3869a8753140c558412186b200b41ae836507de2a4c6638b73183e2a7c22f812108822994542402d87521e6401643a9805a00041b9c503131d0d2e67185da805b0dcc00d802d0696263c1b38e71082e2194555839d076e2a5c5bd8aa30432048c1e087751a5e10143d24373931a0d9c1d4402d89c200b44c6836710ca2a545bd867706e62a82016c3d300590d2e1a58359004a2dec1f883a900362a8c69d8e710bd21d8455543a996f62a847388417071e2aa41ce83a887e30d641a58b7b07a62a8437187f115290f4e30a849086970d2c4c6802d90ba2184016434b931a0c8600d898e85c309042a68bc6836f08a434386370c5a31c411f8ae708b206da0f6c05f0ab900160fa81ed000a189a0f6c22903ea08fc313863500161b4a0cdc6d10c0a323208ace6d1b82378a085c20b00420e1c1e08c3519ea004c61040ff953a3644535404d898a0b7c70d8aa48037006c026810b03da084c25a8d8d033603fc08a8b4b0be21a1c6a08a9f17de17ea08ac987105e1cc40348ac917dd042e02688e70036018c2628213096a3634220819b01fe161c1e58b4702162d2c2f886870c1208dc2c08ae5028a088c0d286bf171d042e25a821312ba253c3c4810b15c20b6c5f940ef8782139a026c01b1b1a03bc0f681150036084c0268b4b0be218dc1138da70a0e0fc455241ed8036366c22c8adf0d021a245688afd0be612ea077c01b1b1a07b4077811594de35044b740ef803607b46c68213096a0454741882317a603bc22c8cbc822b006c0cd84331a7a0f2c1ac835d022a00a462e87891465066e109819b0bb2089c5828389131107b66cd845916de006c0f68a2704261f5a0f6c01b082e0e7c6cd845916de2f3c10984b503da10cc1e58075168e132462986891afa39020f6c4c5060214a43c48a90833714a4553417587460d0a08ac94f069625f2077c97d0f962572026c9870e6a25ba00dc4c500360f7c0268d8d01de01746a58b1f0b420aec391813b033635541ac811507a605d42c181f50cce0b845424115844e1cc44ba811512b9066e113819b00521d3c54187ab14a5066e4c4894f1d1e2572077cd8d009a006c4ea820d0336366c20b8e710a0e11641ce89d307c2276a026c01b03da36342628321081a29bc4b7804d03ea03ba206c4c5064236341f8c78b0e620f4c1a2850708b215b455943d386b21bec2fd432180ba111c6cd8367082e35ec33f83b50eb6141c6ad878f14421e6c24f83d314ea13c41f842859b1a366c1b38417081a2bfc01a85071ab60734226876883db006c3b789c28037006c6c681ed1a962c7c33f806f15fe141c52881011502081c3248aa483db27444ea88e7033724d40fa817501df))))) (q (q (q (ReplayFast.packedGroup 6 0xa6008801b01a235ac544821700de29cc0008aab00ba0f2c1bf84b1086633ec64b8a9714b20e1407540018022006c00080d10276100403980c90176035452c828b014600a46b5855b15110356068807901930004068813b01461004008801b00062a8c53580ff045617f431b806d17462a02051c0010712004400d800301a204ec0518aa314d62bfc33f8163040e051c01a8a8081470344008801b16de263c03ccd8d0191000606a8001192e0342000c0d50002034403c850d019101e606a80d10022006c52c80790ca62a5a03cc3c501aa03440518011098a040c03780788003000c0008073020e047c0664107820e00442628079023f03540688d6b0f1a058c6048010820f034403780d581aa03f6008801b0006000403980cd15450356008801b00062a8c06880a30022000c5eb822b0bfa035431b8a5117461e7454040db9ab6034201ac32500690356044877a81a3004400d8003000201cc17489d88147000c51a8001136a00442628d8d0192028a01ac22b1ae10046008807100690326001800100e602fe0c180cc806b00440018035017e2434487898d15422a540378d6b14e22a1c06482431569032602e88c50c8e34da05fc035002202fc0378149152902fe0018aa0806b00440018aa100de35ac5388035150d0046000801113ad026e20d857919e101ee067809a806f12cc28f402f86f202fc20e400d898a062c1ef8515066e1e345dc8524800700dc001802f0316363403d8071001a138400d80a3155e295c0ed8285131900361ef8003005e00dc03d80711b1a16ac31d80770192003452a8107149d03260178a3d131e076c52c40c58a460f5405f8421083902fe1ea8e90812b149c261849880f7000c038802f006e000c03683b5012a02fc08f801b1b1a0c9441a898f156201ec52c40bf803600bc544800d14950256017818b00060ed40368d8d006e0f7c5438aaf14ae291c4c6832500f707d40ae8029044e0824117407794762ad4202898c806f00dc001879d1b1a000c017818b07be01cc113807b098a006c106863b046a16ac06f80770e120e1403e8757020e263a03eca39019e262a03dcd8d0006202c1ef807b0b5601f42568a8880fb00bc1048035152a2a5c616848d05b501ee113802f0316000c2708503050a028c543898d0f92008c1928209005207d42f3804880ef006c0178a7d106a2a5a01bcd63000500be6c68003006e00bc4054037805e000c00d807b006e2ac403b83c3163e296203bc003003601dc4c78d5b098a000c09d80a300362a241b28b1f1aaa29642518aaa80ef000c1ef8aff0cfe14341b58207020205040268738806f000c6ad807b006e01dc03e838b005e000c1ef8975150a2bfc0d4850d040e29f4026888480fb08ac259838b003601cc5f485f70cba08d43614077806e000c03d802f07860f0403b8be90bee17f40c886370d262dac2cc4077963e01da01bce6d0d0219843328ad117d21a14336858b045612cc1c5800300f600bc33f8b1f020200dc1b8807794aa257403b8a5280f700bc6c68a6e805f00bc262807b00fa041c03c407d80060e1403e8a6106b235542598aff068a2c7c103845918e21a0456a8d89024101f6001801b1a962c7c41b407b805e131403d807914ce0e2c03e88c480f7000c00d848307be04ec58f8d4b10ce2a5c5278a7d07160dc2017c00307be01ec0178095152a01e455a813b07590256017807b012a140c539409580060f7c09d850308ce2a5a017c00300e201ec0018079156a141c6a58aff0e462adc5438207131a00bc1c283270ecd01ee001807b14e204ec51d8d4b163e2a1c52b80890fdd01ee038800280cb19a43408e170682137a001c0010006270c03289d3002201ec4eb40658002000c4e1801100ca27641c5889313ae223c1ef8d8d13aa08b404a89350d5a003408385f7137a273c0c885ab053a0bcc07e89cc812b0004008806513b2275c1c58d9b00fb1164157407788760dac1c740038002004403289d90716275c2598003126a39c407c8d9b13a6273c22c83c10f6e362434686811c2e276c28689d5045611c42754003800200444eb806513b201dc4e983c100060e3c1b2835d13aa361c4e740038002274c4ec84b3088a276c2d3800280ef3554000801100ca27644eb835906ca0d743d089d480cb000400d89d68023140c000856900220004032879912690196000834d0926273a02dc6930b1d004600089d8801b016c006838b0022016e1e184b3071617e411c80090c2e38ba01bcad107160f0432883e5001a101c03e401180222faa01ac22704120c9456b4003805208ac5ec40018002000a016c06915923432001c0350006006c0168503131900b6001850500360a3c2818002803f0d7403b400380062a5c01b8035005a007c558850906c22ad42868d3d1572377c551401f80062a5c0ff801f147a00d4016848306ba18e41aa4003806a00b401b80650042000c6268a5907ae007c51e8385005202541ce83a71546335408e85ef189619b40ac8c9517aa016c2ff409580ca000c1a183651b162ac2001cab5182e007c51e8ab5060a245c4898065004200dc1d383a3186e000a03bc1750f69019601a898e806f00d44c78911006a00b400f8021147a24545398ccd0876161c52c8aa300ca17ac1c7835906ba00dc1c28a9680072a8c017838503fe0fbc001807680b7) (ReplayFast.packedGroup 6 0x2bac21d8cfd199a000c1ef8d990c9e34dc061418f831e0d7410c89e30be21a1c5f98c70831f05cc0cc80030966008410c8b3d0b06278c2f481731c122b541e181db0a1a08b20a4ce71031d006e1c18376800705240b9801b029239bc001818f82e603aa001c003041605cc28680ff160a141c3af414982e60042001c173002205cc001801b80de058a001c149042634f400180610036018c21b83cb03161afc3658223057e05142be8e1d0d7612a417682f705ea117c36686c70d8a1b2414684750606173c19640039aaa000c21b83cb031e13c420e418f886e000c1ae83cb06fe12fc00d818f036613c41dd418f886e05142be80fb04e626ea001c01b086e35541ae800282d7206429540038796000c0628095061a0d845b040fb87962d1c07d414982e6006c039411182e601ca07dcbb30722323a00dcd75035603ec0b9816b0222063c25c84bd029207fc10581e70b6a0aa4189801a831f35d40b9814102e635d40d580fb02d60444281820f0292079c19382a90dea1ba418986750cbe1a7a088c16b1aea06ac07d81731aca044428181ff0292079c19386db0552068437a411182d635d40d580fb086e0f2c0b984b9029207fc10581e70552044400d82f1031e1e7a0d5c1ef062e0ada0b5cd7502e6138411a81ab097a080c10481ef057205ac6b24203879606ac1bf8d75086e2a2c105822909aa1f94269850904061fac16b82f10b921734408420981f605cc2708235059a08b41548111045205a41048794859b083c07d83cb02e6138411a81ab06fe0b34154811100360bc470e84d90f210bc61e581a11aca0c4c2d1401b879610dc00d87f50fe6173426987f680370f2c00d42cd82e608ba0d5cd75079605cc1b58141041e08a419383790dce1bc437c81ab04061bcc17882cd0dd90de611483270dde2c84378436b80c208b45458111045205a436c8209827e08221b0c2770b690c3669e850f06c20eea0d9c755105505ce20f830d1a6205f45b186011b0605cc0f181b304650c36665843d02e6108c2d681b31aae360a161c29b08160b0a0d9c507083d012e0108b4b0be217b431b86d1048206cc02542e7861a0b9c15b422b84560454113422b80e208aa152c0e717890a760e3898681e703cc075850b083e26220b4c025088503ce07580f30a060dac6d5821d02ce2d7467b803b002e142c14e897502d208ca079c50301e603ac1b7850b054a0dac10e8975132225f44c78309067a0dc66378668853b26444c7830908520ff42d385d081e7218c07585030a120dbc23f8075088203cc0e083cf079a320c1a341c180be134c1fb40f380be0e941cf829d18660704079436f8a1209ba152c503054a102410e80eb00be142c1b5837f0962305c616839d05b63624334899112ba10a466742a581d6140c200837b0a1615d4284898b0a061424137847f0a160dbc213838f084e26444c7897d0b4e10a423880290b2e0a9442585c910910dbe4c8898f12fa169c2388841071a30b21b5c07112690da610684b50d062fba18ccb9102f60c4418c8b5d03c608ca1afc50d04a909ee13d803910510d5e09c82b686ab09d4199434f82f62e445cb835716b9070e1098b39046d00be017800b0d4905fe2da817f038501961e08ad500c90d2e01a80eb0b06008437043419b16066219dc10b01d50a161548284866b0064271833503fa2e641778c5486630d7401e8801068909560a284410a1e156412a843506620f3c1c782a5069606c2190c1e316ba37d40d842a5828a159c0da82a508aa2caa18ec56f0b35070600c81c110510c1618e82b48603184c58542b399c6070c2dc4193905200e40c28192843b00a44cb418380ba017c0b140bf87be018c05f4115822a08740368d8d030606946c680ff030603ac6c680cd09c20acc1ef885703310ace1ad8480822b0acc066811502810ace0b28b1f1ab605040668e6d0d020acc11740cd80c603340088d6b028219fc09b8dbf045d060e022836903060f7c27083b5098a18ea0c1c063019a060c01442e9841a001216ec56f0bb615dc74842d79b1e14e463242af9af2303a14ec54708b90a3e02f8cc28517082c0024285896a0bcc1e187fe80030004403424380021e0a11cc00105b908be00089ec845b00044f9422b8002251a113c001129108860008a06841300044f54201800228220ffc00113fd079e00089f083b700044f741a98002279a0ccc001140106260008a028303000449f4175800227e20b2c00113ed058e00089ae82bb00044f44149800228620a3c0011425050600089fa824300044a1411f80022812083c00113e9040e000893c81ff000450740fd80022512075c0011281036e00088b281ab000445740d1800222c2064c001115902ee11182d28147005c054407b804601ea03cc001141900b610c802c80e70004508403580022852017c20b0822163a014c987002200c427085d306ce015a00dc4d506fd00460008a0a800700bc1bf4001800600a400080db1501000601480fd0022006c0018aa304560e2c0008a9d01a2085c3fc8ba3006a2a3c318815902ba2b4452886ad19ae1cfc4c34029805201e406840298022006c068806f14e635ac544832500e6089c11a802904422962014c0730022006c11a82270052263c068806f14e635ac544832500022aac219805d098a04dc099885508e6175406f82050f0d)) (q (ReplayFast.packedGroup 6 0xd645bd896f01fa254c081c5b3064a0cac4bc809b134903f61ac8b7b12de04dc105801b045220640b585b30d1a1254247832506560a246f68a83133e11e45ef40f18176255c00d899d010a04dc105802f068e34dc22c898509921a044118c8912cd02ee07e81370416006c079805b01c603c4081896f017605644c6813708be0094105806b0bd22b3c40d8a1b12ce0e1c1148624817711045ae81e306420ef43e081450175040e09b820b1c6a2572078c137041600946d5896f022e01ac2f886370d0e03f44c780f108f217d207ec137005e006c07980fd12de36ac22f8103133638b45e5410381e603f44b78e850a0e04dc6d58b7b0416040c4c682db0f9a12d40c34103888236ac09b820b005e03cc4ad896512d20cf41c084b5034e337c0a2895881fb141c09b80250416045c03585f10d0e038c71a895d01e3207c2588137005e03cc4c68991043608dc71b897481df059c09540e9843200bc00d834708b231c434086890be601ac077898880bb03cc02e409b887e04b2017c09b01e600bc07484b7134d03a6017809b010b12cc4c7402f8136263c09b80e906ca0d64042802f131503a60be809b131e04dc10c834508b21324340868915fa17cc160408592fa026c00d80e9024200f41ae8d2907220212074c0e901e211bc1c3860d026d02161dc80c7010903c600d81ae81df001c6f940e98136263a05bc49d19ee059c6e9409b82fa363405b83a7013604dc074826504e221440fe88e50ffa2f2a074c137016e0e9c04d896f0416006c0748bdf00d217a4567898903662572074c0b701d6017c43186b081c7006c4c440b78036262404d896f026e0e74105829c8137141c28280eb026e006c079826f131a26244be8991067a0e0404d80ef130d026e42f886302da09ac09b801b1312017c1058dab08820e9c16a895d129e38c4071408b840e0b6200dc05b126a05f41098d8d0036022c075805f0136261c28384d68137000c4b7801b02fa377c398408b81d605f40458781129d022e02f801b0a0e218c42f85f10d0e05f4001896f003626446ef89870866330c40783a08037263c001896f0116006c5ef80690be21a4c343858f02fa12cc16d81ee8037006c04d85f10d0e03c40be84b30996160405b806115d6132422c80f301d103c66a480ea81d3193c1a340b78866383204dc00312de05f43c08d6f00d2087408084e5086611e40818def01360c42045c01b000625bc0be80fd01161a242f98d010f02258c6a48952811721bc435817d0966000c4b784010996132429980e917be257403485f10bd217bc349862d159e16cc0b58cef15ce0ab4155832b0652002c00781bb037207dc078861f0cf2178431f8449078e0ec40ad808b016d03a60be84b3099603f400d82bf000625bc0748d4912a61e042f8862d0b6605ac6778ae706520c8c12481b90c4207da00dc18100360d6469e81e683df05f45f984c883cf060400d8359000625bc0be821d1b8e35bc2f886870c6e079c4bd8bf30511079e0be800312de39b419289a30ee612546fd4181800625bc0be84330872003410e401b800625bc0be80f303ce08746e38d6f0be217a4343865503de00b46388e6d0a6211640c0834506ba25cc00d834912ba0ebc6f741ef800625bc10e8d6f0be2192c3438dc702fa03cc02d897b0c160c942c582e31bf607cc12984591779079e0be81e718ca2ecc2c08101005a01a411385f1051e1a1c6ed41e7800625bc1d3894b00d217c431b817d000625bc4c7897504522e8a078c5b306460ca411484b704162914274836d00d217c42f4862d159e03c45738307001e1ad4076815b0c81076e30b824e838715ec15e417d931a03ce079896f0a1605f402d89350b660dca017c22908e200ba0d9cc8b129d06ae3de85e8831f017c1bf417d8656264209bc05b126904962cb850b00be000c22081450aea14247018d8f0a5d016e038805b00de356c02e405b9ab6016c02ec987131a04944ba405b92de017402d85070cfe356c57f81371ae60aec3c6895d00ba26344c88975179e1614154831d1061016e115870100ba063c1b2835d192e262c02d802706022c2c18d882902fa10cc062827d04d20254419405b931e0d6416d8bdd00b6196a0c7c16f071d04960c78935024a162c0e1418f8b16063c33786871bc9063e075858b00be085c0c78de50d021ef44ae8aeb163e2624315896e831f063c49a84b10cfe04045d786850cda06ac21381b305b60e3a0d9c68101d612c40d98989000625bc1a7842f12ba26441e1850715aa263a0d9c6850cda1a043158c8912de2c7c4ae41ab81d6162c40e83e512ba0f041a78988831f12c459d416b841608a40b5400582e6017c2418003031e00f403881db12de06ac5758e39044a13f473283590006001410581b2800b2c1400289c88357076c0d583591859076e1b18414835701c4001896f03561aa411281b304162c120d9c003138506ae0ac8003148606ac2eb89c2835707d4001884f1385063e0018a6682e701c40b1800302ca051c2858ba90069052624981988187085c142400382e6030c0b18aff040e19fc0808d4b163e000c0a0807100e60a1411740c39ce2030c07981490d2e030c0b9850901fd05260b981990926030a088cbbb0d35030e06181111ce2000c0b985070695030e0888173028e052400181730966063c59d814100c2) (q (ReplayFast.packedGroup 6 0xeb40b140b39a0e0e7469b4085803621940cc40438002004200ac043002a0e741c0833d000200440ae83c10a0e00d4214808502ca341c0b180711a962c7c57f8073040e090a042c00100220f040ae81190856365c0b1807100e620141f140618852011e2838034808700541ce833d000200440a3815d0782010c039807102c6048c1b883e30852142c01a4043822a058c6f98814802b000420b808502ba000400a816300e20d1c57f867f0a0e11641038101006a00442578072802b000420b800700460e0419e80110782048c281882d00e500066c6815d002a001c000804311ce060c0308079045e31840b2401580860184000804502ba005406f8b4502ca0a7c06786ce802b02cc07f80150a06031a021c04301fe02ec05980c9068d010e0ae8015033203fc05d8d9b002a011c00380c700860e3c1ac80b702c5010e6cd80b3068e010c33f80d505a902ee05f80b301a6105c06680ba81a7032405940cd8882037c20b8e2b059609cc13280e08193032406a82ca817f011c00a838f06ce001c05f80df018f01bc0b1834100e502fe1c783670177011c003801502ba06640398d8b03ea058c0378aff02ca073472a40b799820592023c5030165005602380150305011e1ae834508c234dc05985610192113a00acd37073e0d741a28461000202cc28386eb0ac200541a8835319e614ec608812f04ee031c05b844107e6104c18580070a96011c35e40b780c20e7c0598507000213d405b83f50b221be410582390da902de1be837b00c20fec2bf82e7163a0634351814502e902ce05b80b302ca02ec003814701360664640815c817702cc0b2815d028e026c24180bf02c6045c6cd845917961e6403940b38166066405d8483000211ea05dc0b3016e363408f40b78002363423d40b3828e026c0ae83df0316043424180f5000e366c22c879907be062c086807304aa12cc73d81408137363407f40018166140c04d80b31a7a0d9c00180df0162001c0008007004210cc1e58b470d7201d45c685810dc201ca059ce6f0121026e0b1809b0f52024204dc3cb03060dfc25f843302c601c45a380751c1e113c1ae809b176502c600181648137053421983cb09f5002e1098117019e008c56d8d2b0d3a133c00581bb0372057c0ad83c90092144414186068123006c0a38091019a058a048c0850122051c0038d3d06b20a2a048c0ff010a02361b28d3c810b006c008405d88b20dd200dc039028e006c0b182190966001c4f185f10d0e1324316805d08961fa2034c6790d5e01a202ec039028e006c0b182190966001c4f185f10d0e13240108b3d0b1201743318229160a116a02ec05d028e00e4259801b02c6001c4f182190be21a1c26486930c6e008459e86b30cf608a4034c4b305c2090411f83831c1501760a3801b0676058a01cc0070036058c0a3810b00e6142400d8163028e001c0a4807901fe000c2c686570bd633540b2401b828e04540388072800f03ac00d806900ba04c4003402f8636021200dc06900ba02340178dcd015e092c02e802f00d2006c01c817902ee023402f8bc3007602162b88b0a8073023403f8b5d0ad600e412683151b9a07b202dc0b701ee059c09381ad02d9006e02e813700b601a4105801b01e6155c28e855310ea36dc43484b510b6362434085e917de2e7443d896f088a059c24e812703620b94169405d826e016c105801b01e620bc02e88751b6e21a425a885b1b122f9a02ec085000f001c02e408580b6006c4b08137105e01a40178085027a097c05780b1002e021c12880d7063601fc585816d02b207ac048898f026e016c41780e8812303cc4b289a71306076c076408581c625bc4ae813700b601a4017825f08562e742f485ef159e18740cb4069800e04dc105808512a201a42f88cb880d304dc0be84b5041600bc3438068810b253c09b820b17c617c4343817d005e12d4034cb93068d016e003898680270ac409c859107360244639859e800f02ec4a78e11002625bc02d8069005e026c003855504da09e42a885530b8e21ec438833906560b3c3b68727091e180a034c02f049609cc13280e50f25001e00980691a4e001c0408069017a004c017805b0296006c1408da91b9a005c243406980b600bc6e84013805e11041ff858102fa37943408afd096a016c0a583f9077e017c04d801b000e05c415a807519b6020428283471a6e2c242808225193a004c32185c310b60e04434405b800e00bc079805b010a25ba02dc05f005e15cc15d8137000e082c5ef895d00d217bc30e85070316016c0798223026e082c00d878d066e1fcc1548a8b1b922a0a042c0810a0e017c2208171027e0ffc03a85bd0b36144c2a280d2800f02ec079800712aa38440798007134e12dc11480bb12aa006c4cd8137041600bc02d882112ca0f14042896f17be05846e28ca9150e186c04d8dc91351021602f8441027e09541ff850f04460aec54385d5058a1c52003cd8d026e03c407e800701761204042896f0b660c9419580b306622532059c02f1a6e264404d8972810b03c407e8007090208a409b820b010a02ec00d80f300b636ac12a8e85044625cc4a6897f12b602cc09f83870dae16da003c0f1010a04dc05d820b005e006c079899912a608a41c3810312de02dc2208255027e258c4bc8cdf000e3062081c02f020503f609b80bb005e) (ReplayFast.packedGroup 6 0x2c64b8a8514aa006c0a18a6f05760aa401280df00fa1c2a012c00115fe00c40298033090d006e002867f13a9002e0028d5b13a90016000800f000a29bc0018dab16f611045538a5506b2002c51c845f00362abc285850315662ac409281691509006e000821917a205645a9807f16ba001c01382250095002e0028a6f1216241c02c800e800b003c002800b188a2aba005c00b0432001401685f10bd200945678ab1003606dc12f8a84805b003c680882314a9009600884b500160014007890b120e17a42f78acf0c3a006c542814b04be009452a8da907a2188a012c001002210043608acf001e242c4838c5f1b9232240438ab3152602bc21f803d1a36098a00dc00f057e36c40998a54801700040088219000a003c1ef890b120e2a9c1e5828f169e29540828d010be21a1c31b86930c5a192c0168ab1097e188c0478c65150a16043f3400580c6062c0218aa7000a2abc10c8a39197217b430286d10bd22b3c2f8862d0d2618dc3438117004a003c1ef8909120a00b4558801b006a001c06f807d14aa314404c839d0a6e002c5d98c650552053c2c982fb048e07643c2402d843231c4016822919de01a46f185331b4e0982002c001001e0f2c29f8005109a001a021ca390086318452a4043801e242c483881f008601146648aae808b00044858c9b043228e465c85f10d0e01145588c7108b217b4021839d022e001c03e819b06b20d12022c0110086003c48589070d61010e51c80011216326c1a18d3700b6001a007c0111216241c54f804514de010c4ea800f154e011c5578219038e35bc1ce85e900ba28e471a8a5507b20dfc69b84b11b122a4a02ec04514de010c4ea8a9f008e2abc10c8d6f0bde18742f48acf001e2a9c0e3839d08560f044018a851b52097c0cb8a5480b720ec5494047808627540078aa7008a29bc54f8047038e0e7460b40478086082c4ea400f801e2abc1d4804514de003c557850b15662a7c0218ba913a9003e000804514de2a7c02189d5023a08646ef8d6f156617c42f484390c5a2b3c2838ab1063229541e18ad5152633b4326822502b203b40078c9c808701145378a9f00e2011c021805f14aa01b40848a85155e085c021828514a9011e0008071155e01145378a9f12162a9c0238d63193619fc03e81350ac62a12023c04500e22abc023867e808b016c4ea8b1f14aa0114405405b80022a7c0018aa70782242c64d826f000e2a4c19e8073155e086402d89e3156217c42f785070d0e19b402e8ab280e70ea4000850b156609bc549800307b62a9a02dc21900b62a140018aa7078237cc1c38ae30bd2160c4f18be31566001c51c84450bbd016e000890b00e628e402d8a55042a326c00381ab169501ce10a8003154e20f42f885ef0d0e19b41848ab30a162abc73685071561011654f83c3027628e40878d5b150a085c022404780022a7c4858a55020229bc0b0842b008e27541088a8500da28e46018acf0c32326c56e8006808f10ac0b083c30202018c10c8d2f0cb205443f6839d019602aa022c58b096a0aa431786890ce2133405683e680830084157403f87d22cdc263402380021954241858d04de2a52002c011000200141e58433168e070403a880c800b000c02280df0082008c01f80470a9e1c0c067820514d629bc7048004808301044da805f1a7a01cc0298079147a001c51c835900e20ba451d40798002004402089b500be01cc21983cb117e230400185070e962e3451f82d7059e18f457f40538002000c00d805280e701044da808d00bd01060018a27008228e41b28d3d0a12143451a8a3b1bbe28fa020c0730082001a039c02103ea018451d849314662ba405a4061800208646c58b051b9628ca02fc67f0002000c1a78152808f000c0a88039007d010e1a78000808300041b387c2807f36b40004039800200e41eb84f3031d00e671d8000806b004400083d703f605ec2198d65198637bc0fc84ff097e34841ab80fa8053082c4e1401f8022148c04a401b980e0002008c05f0003004428480ff0022140c000807102c6006c1b3800701ea051a00dcc2d0021000604d80010a060042000c1470906004426284e1003600043cc803880031384008800101b603440c48029003e01041ae80450a461484048803e803700047418198802b086414840118036000400880150e02058a00ac0010036004470880ff074e0054039401b8002006c0b1813b00e6059408a81471ac608bc1b480468037010c000816500e6000c10c80790782006c5b884171b3606641ce8459067a0e041f08ca3006a141c0a3401b800601e410c8007169617c42f786870cda006c01a805d97f202b426f404380e6377c10c8d6f006a17c434380430037141c00d40439b36141c22c8043028d005620b8d370682001a000c00100220574042811900c2001c0678061002a0244281807300c200540488507006a19ac0ce839d0c360d1c5b2819100b90186030850302e60052030c061002a10e46bd406182ba01cc0308d9b08b2105c1ce8015000600d40b28583192a19bc34384b5098d0216058801480c30404091867f02c5005600a807880870864638401580020044021801500c2006c07c8201010a058c03881150441021608381a90036105c1ce8d9680c3010c000868f002a0662021c015033200540218085078200040ae80610166)))) (q (q (ReplayFast.packedGroup 6 0x8c29e803504be010c017803b17320a0417782f71b9e176c18f8b5c805f0004008802e808702841ca8479012500d600081d518aa06f44144023800209a412c8c551051002e0008017068e0e3c1b2800f06ba11fc03a800b004e008c33f822300671eb45cc882880470004011831b094a3152013c27b0001008e0008011050200ec0f181f1018215c2005c001002e0d1c007838f06ca143c1ae847f00ea366c13482671052006462a8b990f720a642718549044619fc17c85db0046193c037800a804700040c78de70725005e0088347001e0e3c1b2850f06ba366c2a582750546006c20581fd0536005c00f823104460b74000867f068e003c1c783650a1e366c35085db0566000c005401f8002006c00788288037000401d81e11615005e00080111ab60e3c2a582a304ea07cc2878359000e09a414d8295054208cc4148b5d002e009c11882070036008c18c801f038600d42ac82fb006634ca01ac0110bb60bfc2d2841902020dfc25886f7000a276428f89ce80470004008819308f236f428b80e70f6216e42a185da8037000c1af81b504b60bec07385a8801f00440008d9b000e006c01285050086003c0b885070102140c13782b500ea00d437e854b0b8e2c5c20581fd068e2c4c14d8167036a030439e81c30096096c0738bc506fe13cc5858231040e167416480228097004414d84db04460b241618a8a806b00040088025001e01d42818043068e00d40b6804b177a02941118b8104ba0a4c5d08cf71c0e06d42278156806b0004282826f0a06366c003826d008a00d2025c0010022003c28380250a0a3a1c1a380750a0605c400d816d04b20cbc0ea8c5501de0a9c0df807f1616070c0cf844f09e60bfc28c83dc808b001447a8d8b121d00d6000800f00ea05b40218892805b07d4002400f8022000402180250a0a006c6cd80070102141c281826f006a00b41a383ab1d0e0e740eb804700962c5c05e8e3f05922ab4022800f0e5a10ac552404b802200040238503068e0eac0eb839d1d0e001c02581f3001e0b243bb830f06720a4c41384ed05fa35cc22b400f83ea003a025c0050096276c55b8d8b1531012e00082c90d321702023c011000216fc1828b5c808b003c4e58a691b1629ea016c5050a0e3a1c0008d9b000e1414021850304de00b406f803501020d1c28b847d000a1c4c38784850e2100d61a380011b36001c28280430a0609bc5e9802d008e011400d839d009500b63e3802d000a362c01a404b800e012c4e189bd136a183c4e9404b81be35f4381404780220004022802500ea140c28385051b360f4440f83f907f613cc35884db1616171c00b801905d60752022c00117a6140c0218045103e04e42798223161600640e98346808b006c1a3800100ea0fb402340438002006c1a3867f00ea010c02283ed192e011e39e808304fe09e40c24045800219fc012850715fe010c6b98101068e0e7400d88c5068a12a43a580710dbe0b245568ab715322a9453a833d07023212021c011000219fc0808347068a009428384a90e962bfc1038071003604a40378d4b027616842558bc5010606841648a8b156e296c1428aa48073356c00540359086299a019cb17081602a2016c8091385006e00d8025871a0d1200dc3470022141c00d8075101d006e0008011068a0d7428280390006363c00d83ab004a01c433f8aff00da075c0538d730e960aec16840259b36000c01687591c7e0cdc01280390a0a0d141ae801b006635cc1778456806700e4282834506ba006c001802d066e00945fe402d8022000401c8505068a0d7400d83ab1b1e00b428181d70066351c16484f109f216c42ca8b5c8067276c282802d004a000c0198028805b00946cd8505068a0d741ce8003000e00b401189c30067366c003800513a210bc1958032805b001c016802380460012016c0210072000c01685d7107217bc33680351486377c3b8403580420f0c08983e70b9a2eb4002402d8072000c6bf802c806707d43e9402d93c217b43688005176e2a3a012c0010022366c01c8505068a0d7400d83ab0746363c1ac875d0006001c0f982750b8e00940808155013e140c0ef81d7038607f4132829b098214b40458de71c0e009c4dc82c90dee008c4ef40258002000c6cd85050a962ca42e38275068a0d743ae8845098214b46f381e50816028c0008a291615008e54c8c2913b5006e6c7800300be145c28d8151000a006c37f87190e36121438b401b8022122405081e8801f277c55f8a7900822af2006c0010022392c01880d91b36105c1368055038a02741f5400b800201c4005867f020200345388a6b14c612d417980c30d0209bc5218a67069e3624536400d8002001400380710016003c5408a87001a09bc53e835b0902141c544400f800e00140fa807115fe081c0058325001e141c19b85150e4e09d40e582b7058d003e000800503ea091431986310322003c1798aa304de0d34547400f80462ad2005c0110002325c15d87010cfe04040388aff000e00140fa800b11c623845388a4314c60aa41378a6706b6120453985070e7a29d419b8347064e07343e7400b800a001c0fa80df001628745258e55019e0c9413a83330e19002e003800503ea037c0058a2f1caa033c04481cd068e0d141ce835900a1002e15483250e4a0d543b240058022003c00289d50e02) (ReplayFast.packedGroup 5 0x1fc000400f807a0002001cd8d0002006c1ac826f001e01c400680070016116400280030a0e007c54a8ab503ea008a00fc001001e007c137867f020201bc58f8d4b004a29f454780c3149d00960058459001a001c00f801b06b200140018507001e01bc0fa867f02022c7c6a5802315462a240618a588007000400f80050036000c1378763001600340078aff039a01bc58f8d4b00e2001c74380470a2a0e342878171163a00a40fa80248053013416f8ab6804b1f6c3ee87d10fc21f7c20184308037000400f800f00de2c7c09d867f00e2000c1c78343088a068c15280830a1d003e000801f00060034003800f0016116400d8b7b004a00a427b89cf13a6275c35b89d080530004012801f0006006c1c7844500162dec0068007001e143c24d8e65139e274c4eb89db13b201944e840258002002c0068007001e1164262846306de140c0128005139e03744ec401b86ca0014005800d000e003c1b2801b004a0d741ac84590052140c4e7802313b100a60068007001e006c4eb4025800e11ac4ee401b86ca0034003802d0035008e2ee858c80370d741b2800d000e003c00289cf0002007c0068007001e000c4e9835d0ec6002c19f8365004a006c0e68b17004e008c1068742804f083438340258002007c0068007001e000c4e9835d0ec61cac1c6872d080600dc39b89d90a0e011a011c1cf039a008c1d98257041a1cea011c20d0e89007e0068007001e270c00f8365071e109c286800b0a0a118c22c834302de19fc1ce810114e229cc53a8a6b0966160c01f401f801a001c0078039138500360008031159a0d9c0068056802f1ca40e68740801f003c00acd8d0009003e34b8015001e001200ac0010016118c1b284590a0a126c7328a97002a2a52007c0010906003c00b826f152d005e031800b002e00a453387e300020d7469480210016116403385f1160a1a1c11284c90d5212c41cb818e802f00042418021001611640018507010209bc0238b090a062a5410c80670be22c143438225099212c4280400f8002120c0058459002a09bc2358a9480170094000838f06ca366c00585c70aa6154413e8279001e007c2dd850f1052008c19a8016803f00041c783651b36002c2e38551001e0d7423f8007003e07d4397401f868e0e3c1b28d9b0016171c2a985510a3a0d7400780071256142c022889b0cfe356c35087c50069002e1c78365000a0004007800b1b360e3c1b2835d0a1600bc013874d08fe001c0fa872f04ea006c00f840b066a08c426e821f056e0b42017c011000215d4062817e804700cc000401789ba0b22005c001001e0e3c1b2850f00ea0d1c00b800b004e)) (q (ReplayFast.packedGroup 4 0x2c23580110012000c00680070042062c3e38013041628b4543806b064a17c42f685ef0c6e1b4430e823d176e06541128a9502b20092009c01900220024001818b001a001c3e380df001e363400584611a6e0d0c1ac804f0bca17ac38285c7003607340d2801314461c0a00dc00d000e0084080823a8033004400480030316003400387c7001e00845d9810106860d64615804e8023003c001800d000e2cc474183a706b200445d987bf0202006a008c00f16620d641d38e8300c6000c0c5800d000e002c235801900221a9c6e8801b020a046c5268d8b1491006e10586f70056182c53e4011801611ac6c68003031600347498b17002209b413282970076088c0e840198016003c1d380030316003400c81c9003a20843d9801a801f002c235800f007a000c0068007002a00fc1ae802f121a0772007cd8d000a00f4001800d000e002c01f800f00520d746598d3700620e745f28aa100822aa401a816b156900fe0108aa1152a0444669403d801a001c0058459136d0026004800d00c2001a004c00d000e278c2f686050da2000c0108117019e013c0248359001238f403d400186620002008c011017100ee00885c2806f171400040358eba0002019c26f000100c66b38000805f34a400040299b6e0002012c6a90001007e04080008037) (q (ReplayFast.packedGroup 2 0x5c19f8009071a141c3968b0713b61ccc19585c91b85002622c800706b607d401189d9003e062c0e7854b039a2ca425381fd0e761d0c01387490536025c6248286800b3634001818b001a00e2000cd8d001a001c0168d8d000a003c00580110012004c19f846b000600346c6890d121e00dc00080768027) (ReplayFast.packedGroup 1 0x15001611ac000800513ae003400381f50006363422c8033139e0d6c01189d9041a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19407 : (runProg 6 (evenMask 217) (s19407,get4 s19407 0) p19407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h72 h82 h85 h88 h98 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s19407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5509,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7138 u44 44) u108 108),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2382,Z3412⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6038,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1393 91),(R (R Z7712 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2646,Z3810⟩,⟨⟨Z671,(R (R Z6632 u44 44) u108 108),Z671,Z671⟩,Z1552,(R Z2858 u103 103),Z4726⟩,⟨⟨Z771,Z6852,Z771,Z771⟩,(R u37 Z1969 37),Z3158,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1140 82),Z7183,(R u82 Z1140 82),(R u82 Z1140 82)⟩,(R Z2432 u103 103),Z3509⟩,⟨⟨Z495,Z6098,Z495,Z495⟩,⟨(R u91 Z1428 91),(R (R Z7820 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u120 Z2684 120),Z3861⟩,⟨⟨Z688,Z6678,Z688,Z688⟩,Z1606,(R u121 Z2939 121),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨Z806,Z6878,Z806,Z806⟩,Z2150,Z3209,Z5135⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5846,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z7279,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,(R u104 Z2476 104),Z3574⟩,⟨⟨(R u91 Z550 91),(R (R Z6208 u44 44) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1501,(R u101 Z2740 101),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z711,(R (R Z6741 u44 44) u108 108),Z711,Z711⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R u121 Z2977 121),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R u65 Z872 65),Z6927,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u37 Z2278 37),Z3268,Z5335⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6003 u44 44) u108 108),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1356,Z7388,Z1356,Z1356⟩,(R u98 (R u82 Z2577 82) 98),Z3665⟩,⟨⟨(R Z614 u108 108),(R (R Z6322 u44 44) u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1524,Z2806,Z4214⟩,⟨⟨Z728,Z6774,Z728,Z728⟩,(R u104 Z1850 104),Z3100,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z7037,(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2350 u38 38),Z3341,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5521,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z7143,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,Z2395,Z3432⟩,⟨⟨(R u1 Z411 1),Z6066,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1399 27),(R (R Z7716 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2651,Z3817⟩,⟨⟨Z675,(R (R Z6639 u44 44) u108 108),Z675,Z675⟩,(R u27 Z1570 27),(R u120 (R u104 Z2897 104) 120),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z775,(R (R Z6864 u44 44) u108 108),Z775,Z775⟩,(R u37 Z1973 37),Z3175,Z5082⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5605,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z7196,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,Z2438,Z3519⟩,⟨⟨(R Z506 u66 66),Z6128,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u21 Z1455 21),(R (R Z7824 u44 44) u108 108),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u120 Z2690 120),Z3868⟩,⟨⟨Z699,Z6698,Z699,Z699⟩,(R u24 Z1623 24),(R u121 Z2943 121),(R (R Z4789 u8 8) u72 72)⟩,⟨⟨Z816,Z6882,Z816,Z816⟩,Z2162,Z3234,Z5178⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5867,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7344,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u57 Z2490 57),Z3598⟩,⟨⟨(R u91 Z558 91),Z6234,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1505,(R (R Z2776 u38 38) u56 56),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z715,Z6746,Z715,Z715⟩,Z1786,(R u121 Z2982 121),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u82 Z918 82),Z6944,(R u82 Z918 82),(R u82 Z918 82)⟩,(R u37 Z2296 37),Z3276,Z5340⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z6012,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1380 91),Z7460,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u82 Z2585 82),Z3742⟩,⟨⟨Z618,Z6340,Z618,Z618⟩,Z1531,(R Z2828 u56 56),Z4322⟩,⟨⟨Z753,Z6778,Z753,Z753⟩,(R u98 Z1860 98),(R u57 Z3106 57),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R (R Z7046 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2355 u38 38),Z3372,Z5428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5539,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1104 21),(R (R Z7155 u44 44) u108 108),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2412,Z3443⟩,⟨⟨(R u65 Z450 65),(R (R Z6075 u44 44) u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1403 27),(R (R Z7777 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2661,Z3823⟩,⟨⟨Z679,(R (R Z6645 u44 44) u108 108),Z679,Z679⟩,(R u91 Z1585 91),(R u57 Z2929 57),(R (R Z4746 u8 8) u72 72)⟩,⟨⟨Z787,(R (R Z6868 u44 44) u108 108),Z787,Z787⟩,(R u121 Z2093 121),Z3194,Z5090⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5661,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1194,Z7245,Z1194,Z1194⟩,(R (R Z2460 u40 40) u44 44),Z3545⟩,⟨⟨(R Z511 u66 66),Z6146,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1476,(R (R Z7828 u44 44) u108 108),Z1476,Z1476⟩,Z2700,Z3881⟩,⟨⟨Z703,Z6706,Z703,Z703⟩,Z1648,(R u57 Z2950 57),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),Z6901,(R Z827 u72 72),(R Z827 u72 72)⟩,Z2185,Z3257,Z5214⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5962,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7377 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u121 Z2523 121),Z3615⟩,⟨⟨(R Z588 u44 44),(R (R Z6268 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1509,(R u120 Z2780 120),Z4078⟩,⟨⟨Z719,Z6758,Z719,Z719⟩,(R (R Z1813 u97 97) u103 103),(R u121 (R u91 Z3029 91) 121),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R (R Z7016 u44 44) u108 108),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,(R u101 Z2311 101),(R Z3288 u56 56),Z5361⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),Z6016,(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨(R u91 Z1384 91),(R (R Z7471 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2600,Z3749⟩,⟨⟨(R Z643 u5 5),Z6526,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1538,(R u120 Z2834 120),Z4378⟩,⟨⟨Z758,Z6792,Z758,Z758⟩,(R u37 Z1882 37),(R u121 Z3137 121),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z985,Z7066,Z985,Z985⟩,Z2367,Z3378,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1111 24),Z7172,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2424,Z3469⟩,⟨⟨Z480,Z6086,Z480,Z480⟩,⟨(R u91 Z1424 91),(R (R Z7781 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2670 u56 56),Z3833⟩,⟨⟨Z684,(R (R Z6650 u44 44) u108 108),Z684,Z684⟩,(R u91 Z1592 91),(R u121 Z2933 121),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),Z6874,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u121 Z2106 121),Z3205,Z5115⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),(R (R Z7274 u44 44) u108 108),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u104 Z2469 104),Z3551⟩,⟨⟨(R u91 Z541 91),Z6162,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1496,(R (R Z7832 u44 44) u108 108),Z1496,Z1496⟩,(R u101 Z2729 101),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z707,Z6728,Z707,Z707⟩,(R Z1657 u88 88),(R u121 Z2973 121),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6912,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z2219 u108 108),Z3263,Z5328⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5994,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u82 Z1344 82),(R (R Z7381 u44 44) u108 108),(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2541,Z3645⟩,⟨⟨Z605,Z6282,Z605,Z605⟩,Z1514,Z2788,Z4134⟩,⟨⟨Z724,Z6768,Z724,Z724⟩,Z1818,Z3074,(R (R Z4821 u8 8) u72 72)⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R Z7020 u44 44) u108 108),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,(R u101 Z2320 101),(R u120 Z3310 120),Z5372⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z6026,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1389 91),Z7485,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2641,Z3784⟩,⟨⟨Z666,Z6588,Z666,Z666⟩,Z1545,(R u120 Z2841 120),Z4542⟩,⟨⟨Z764,Z6835,Z764,Z764⟩,(R u101 Z1901 101),(R u121 Z3144 121),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R u82 Z1029 82),Z7081,(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R Z2377 u102 102),Z3385,Z5462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5510,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z7139,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2388,Z3413⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6040,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u27 Z1396 27),(R (R Z7713 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2647,Z3811⟩,⟨⟨Z672,(R (R Z6636 u44 44) u108 108),Z672,Z672⟩,(R u27 Z1554 27),(R u120 (R u104 Z2888 104) 120),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z772,Z6853,Z772,Z772⟩,(R u37 Z1970 37),Z3172,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5584,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z7185,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,(R Z2433 u103 103),Z3512⟩,⟨⟨Z498,Z6102,Z498,Z498⟩,⟨(R u91 Z1429 91),(R (R Z7821 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u120 Z2685 120),Z3863⟩,⟨⟨Z689,Z6682,Z689,Z689⟩,(R u24 Z1614 24),(R u121 Z2940 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z807,Z6879,Z807,Z807⟩,(R u98 Z2152 98),Z3210,Z5137⟩⟩,⟨⟨⟨Z139,Z5850,Z139,Z139⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R Z7300 u44 44) u108 108),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,Z2477,Z3575⟩,⟨⟨(R u91 Z554 91),Z6210,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1502,(R Z2748 u85 85),(R (R Z3995 u8 8) u72 72)⟩,⟨⟨Z712,Z6743,Z712,Z712⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R u121 Z2978 121),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u82 Z910 82),(R (R Z6939 u44 44) u108 108),(R u82 Z910 82),(R u82 Z910 82)⟩,(R u37 Z2285 37),Z3270,Z5337⟩⟩,⟨⟨⟨Z247,(R (R Z6004 u44 44) u108 108),Z247,Z247⟩,⟨(R u27 Z1377 27),(R (R Z7437 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u98 Z2579 98),Z3666⟩,⟨⟨(R Z615 u108 108),(R (R Z6324 u44 44) u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1526,Z2823,Z4226⟩,⟨⟨Z733,Z6775,Z733,Z733⟩,(R u104 Z1851 104),(R Z3101 u108 108),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z7038,(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z2351 u38 38),Z3351,Z5421⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5529,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 (R u21 Z1098 21) 24),(R (R Z7152 u44 44) u108 108),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,Z2401,Z3433⟩,⟨⟨(R u1 Z417 1),Z6068,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1400 27),(R (R Z7717 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2655,Z3818⟩,⟨⟨Z676,(R (R Z6640 u44 44) u108 108),Z676,Z676⟩,(R u27 Z1572 27),(R u120 (R u104 Z2899 104) 120),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z777,(R (R Z6865 u44 44) u108 108),Z777,Z777⟩,(R u37 Z1974 37),Z3178,Z5083⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5606,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1158 24),Z7197,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2439,Z3522⟩,⟨⟨(R Z507 u66 66),Z6134,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u21 Z1461 21),(R (R Z7825 u44 44) u108 108),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u120 Z2691 120),Z3873⟩,⟨⟨Z700,Z6700,Z700,Z700⟩,(R u24 Z1626 24),(R u121 Z2944 121),(R (R Z4791 u8 8) u72 72)⟩,⟨⟨Z819,Z6885,Z819,Z819⟩,(R u98 Z2163 98),Z3240,Z5180⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5868,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7346 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u57 Z2497 57),Z3603⟩,⟨⟨Z565,Z6250,Z565,Z565⟩,Z1506,(R (R Z2777 u38 38) u56 56),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z716,Z6753,Z716,Z716⟩,Z1787,(R u57 (R u27 Z3003 27) 57),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R u82 Z920 82),Z6945,(R u82 Z920 82),(R u82 Z920 82)⟩,(R u101 Z2304 101),Z3277,Z5341⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z6013,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1381 91),(R (R Z7468 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u98 (R u82 Z2586 82) 98),Z3743⟩,⟨⟨(R Z639 u5 5),Z6342,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1533,(R Z2829 u56 56),Z4326⟩,⟨⟨Z754,Z6782,Z754,Z754⟩,(R u104 Z1863 104),(R u57 Z3112 57),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),Z7052,(R u91 Z979 91),(R u91 Z979 91)⟩,Z2356,Z3373,Z5429⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5540,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1105 21),(R (R Z7156 u44 44) u108 108),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2414,Z3446⟩,⟨⟨Z455,(R (R Z6076 u44 44) u108 108),Z455,Z455⟩,⟨(R u91 Z1421 91),(R (R Z7778 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2662,Z3824⟩,⟨⟨Z680,(R (R Z6646 u44 44) u108 108),Z680,Z680⟩,(R u91 Z1586 91),(R u121 Z2930 121),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z796,Z6869,Z796,Z796⟩,(R u121 Z2096 121),Z3200,Z5091⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5662,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z7258 u44 44) u108 108),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u104 Z2463 104),Z3546⟩,⟨⟨(R u27 Z518 27),Z6148,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1483,(R (R Z7829 u44 44) u108 108),Z1483,Z1483⟩,(R u37 Z2703 37),Z3882⟩,⟨⟨Z704,Z6710,Z704,Z704⟩,(R Z1653 u88 88),(R u57 Z2951 57),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),Z6902,(R Z828 u72 72),(R Z828 u72 72)⟩,Z2188,Z3258,Z5215⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z5966,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1307,(R (R Z7378 u44 44) u108 108),Z1307,Z1307⟩,(R u121 Z2525 121),Z3620⟩,⟨⟨Z592,Z6270,Z592,Z592⟩,Z1511,(R u120 Z2781 120),Z4094⟩,⟨⟨Z720,Z6760,Z720,Z720⟩,(R (R Z1814 u97 97) u103 103),(R u121 (R u91 Z3038 91) 121),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R (R Z7017 u44 44) u108 108),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,(R u101 Z2313 101),(R u120 Z3301 120),Z5366⟩⟩,⟨⟨⟨Z300,Z6018,Z300,Z300⟩,⟨(R u91 Z1385 91),(R (R Z7472 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2601,Z3756⟩,⟨⟨Z645,(R (R Z6574 u44 44) u108 108),Z645,Z645⟩,Z1540,(R u120 Z2836 120),Z4414⟩,⟨⟨Z759,Z6830,Z759,Z759⟩,(R u37 Z1883 37),(R u121 Z3138 121),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z989,Z7067,Z989,Z989⟩,Z2368,Z3380,Z5443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,Z7173,Z1115,Z1115⟩,Z2427,Z3470⟩,⟨⟨Z481,Z6088,Z481,Z481⟩,⟨(R u91 Z1425 91),Z7791,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u120 Z2674 120),Z3835⟩,⟨⟨Z685,(R (R Z6652 u44 44) u108 108),Z685,Z685⟩,(R u91 Z1596 91),(R u121 Z2934 121),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),Z6875,(R Z802 u8 8),(R Z802 u8 8)⟩,(R Z2112 u97 97),Z3206,Z5116⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1206 24),(R (R Z7275 u44 44) u108 108),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u104 Z2470 104),Z3564⟩,⟨⟨(R u91 Z544 91),Z6166,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1498 u85 85),Z7833,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u101 Z2732 101),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z708,Z6730,Z708,Z708⟩,(R Z1658 u88 88),(R u121 Z2974 121),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6917,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z2220 u108 108),Z3264,Z5329⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z5996,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1345,(R (R Z7382 u44 44) u108 108),Z1345,Z1345⟩,(R (R Z2565 u18 18) u34 34),Z3649⟩,⟨⟨Z608,Z6286,Z608,Z608⟩,Z1515,(R u120 Z2792 120),Z4142⟩,⟨⟨Z725,Z6770,Z725,Z725⟩,Z1828,(R Z3075 u44 44),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),(R (R Z7021 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z2322 101),Z3313,Z5395⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z6028,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1390 91),Z7487,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2642,Z3786⟩,⟨⟨Z668,Z6590,Z668,Z668⟩,Z1546,Z2843,Z4550⟩,⟨⟨Z765,Z6837,Z765,Z765⟩,(R u101 Z1902 101),(R u121 Z3149 121),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u82 Z1031 82),(R (R Z7121 u44 44) u108 108),(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R Z2379 u102 102),Z3386,Z5481⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5518,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z7141,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2389,Z3415⟩,⟨⟨(R Z352 u103 103),Z6042,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u27 Z1397 27),(R (R Z7714 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2649,Z3814⟩,⟨⟨Z673,(R (R Z6637 u44 44) u108 108),Z673,Z673⟩,(R u27 Z1560 27),(R u120 (R u104 Z2891 104) 120),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z773,Z6854,Z773,Z773⟩,(R u37 Z1971 37),Z3173,Z4963⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5587,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,Z7193,Z1148,Z1148⟩,(R Z2434 u103 103),Z3515⟩,⟨⟨Z501,Z6110,Z501,Z501⟩,⟨(R u91 Z1430 91),(R (R Z7822 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u120 Z2686 120),Z3864⟩,⟨⟨Z691,Z6690,Z691,Z691⟩,(R u24 Z1620 24),(R u121 Z2941 121),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z809,Z6880,Z809,Z809⟩,(R u98 Z2160 98),Z3211,Z5175⟩⟩,⟨⟨⟨Z141,Z5851,Z141,Z141⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z7301,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,(R u104 Z2481 104),Z3577⟩,⟨⟨(R u91 Z555 91),Z6222,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1503,Z2753,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z713,Z6744,Z713,Z713⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R u121 Z2979 121),(R (R Z4805 u8 8) u72 72)⟩,⟨⟨(R u82 Z913 82),Z6940,(R u82 Z913 82),(R u82 Z913 82)⟩,(R u37 Z2291 37),Z3271,Z5338⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6006,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1378 91),Z7441,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u98 (R u82 Z2583 82) 98),Z3668⟩,⟨⟨(R Z616 u108 108),Z6326,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1528,Z2824,Z4242⟩,⟨⟨Z739,Z6776,Z739,Z739⟩,(R u104 (R u98 Z1856 98) 104),(R Z3102 u108 108),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z7042,(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2353 u38 38),Z3352,Z5424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5530,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 (R u21 Z1099 21) 24),(R (R Z7153 u44 44) u108 108),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,Z2409,Z3437⟩,⟨⟨(R u65 Z437 65),(R (R Z6073 u44 44) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1401 27),Z7719,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2656,Z3820⟩,⟨⟨Z677,(R (R Z6642 u44 44) u108 108),Z677,Z677⟩,(R u91 Z1580 91),(R u120 (R u104 Z2902 104) 120),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z783,(R (R Z6866 u44 44) u108 108),Z783,Z783⟩,(R u120 (R u104 Z2054 104) 120),Z3181,Z5085⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5607,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1164 21),Z7199,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2445,Z3524⟩,⟨⟨(R Z509 u66 66),(R (R Z6142 u44 44) u108 108),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u21 Z1467 21),(R (R Z7826 u44 44) u108 108),(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u120 Z2692 120),Z3875⟩,⟨⟨Z701,Z6702,Z701,Z701⟩,Z1629,(R u121 Z2945 121),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z6886,(R Z824 u72 72),(R Z824 u72 72)⟩,(R Z2166 u108 108),Z3247,Z5184⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5954,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7350,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u121 Z2516 121),Z3613⟩,⟨⟨Z567,Z6258,Z567,Z567⟩,Z1507,(R Z2778 u38 38),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z717,Z6755,Z717,Z717⟩,Z1788,(R u57 (R u27 Z3012 27) 57),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R u82 Z922 82),(R (R Z6985 u44 44) u108 108),(R u82 Z922 82),(R u82 Z922 82)⟩,(R u101 Z2307 101),Z3280,Z5350⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z6014,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u91 Z1382 91),(R (R Z7469 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u98 (R u82 Z2587 82) 98),Z3746⟩,⟨⟨(R Z640 u5 5),Z6498,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1535,(R Z2830 u56 56),Z4370⟩,⟨⟨Z755,Z6784,Z755,Z755⟩,(R u37 Z1879 37),(R u57 Z3118 57),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z7061 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2362,Z3375,Z5431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1109 24),(R (R Z7157 u44 44) u108 108),(R u24 Z1109 24),(R u24 Z1109 24)⟩,Z2415,Z3447⟩,⟨⟨Z459,Z6078,Z459,Z459⟩,⟨(R u91 Z1422 91),(R (R Z7779 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2663,Z3825⟩,⟨⟨Z681,(R (R Z6647 u44 44) u108 108),Z681,Z681⟩,(R u91 Z1590 91),(R u121 Z2931 121),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R Z798 u8 8),Z6870,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u121 Z2100 121),Z3203,Z5103⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z7272 u44 44) u108 108),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2464,Z3547⟩,⟨⟨(R u27 Z522 27),Z6154,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1494 u85 85),(R (R Z7830 u44 44) u108 108),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u37 (R u21 Z2710 21) 37),Z3883⟩,⟨⟨Z705,(R (R Z6724 u44 44) u108 108),Z705,Z705⟩,(R Z1654 u88 88),(R u57 Z2953 57),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R (R Z6910 u44 44) u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,Z2207,Z3259,Z5221⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z5970,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R Z1329 u18 18),(R (R Z7379 u44 44) u108 108),(R Z1329 u18 18),(R Z1329 u18 18)⟩,(R u121 Z2529 121),Z3642⟩,⟨⟨Z602,Z6274,Z602,Z602⟩,Z1512,(R u120 Z2783 120),Z4130⟩,⟨⟨Z721,Z6761,Z721,Z721⟩,(R Z1815 u97 97),(R u121 (R u91 Z3040 91) 121),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R (R Z7018 u44 44) u108 108),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,(R u101 Z2316 101),(R u120 Z3305 120),Z5370⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z6020,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),(R (R Z7473 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2618,Z3758⟩,⟨⟨Z648,(R (R Z6576 u44 44) u108 108),Z648,Z648⟩,Z1541,(R u120 Z2837 120),Z4470⟩,⟨⟨Z760,(R (R Z6832 u44 44) u108 108),Z760,Z760⟩,(R u37 Z1885 37),(R u121 Z3142 121),(R (R Z4860 u8 8) u72 72)⟩,⟨⟨(R u24 Z1008 24),Z7073,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2374,Z3382,Z5447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1138 82),(R (R Z7181 u44 44) u108 108),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R Z2429 u103 103),Z3472⟩,⟨⟨Z489,Z6090,Z489,Z489⟩,⟨(R u91 Z1426 91),(R (R Z7818 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2677,Z3854⟩,⟨⟨Z686,Z6666,Z686,Z686⟩,(R u91 Z1597 91),(R u121 Z2935 121),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),Z6876,(R Z803 u8 8),(R Z803 u8 8)⟩,Z2117,Z3207,Z5127⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5751,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z7276 u44 44) u108 108),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,Z2471,Z3568⟩,⟨⟨(R u91 Z546 91),Z6190,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1499 u85 85),Z7839,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u101 Z2734 101),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z709,Z6731,Z709,Z709⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2975 121),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z6925 u44 44) u108 108),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R Z2221 u108 108),Z3265,Z5330⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z6001 u44 44) u108 108),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u82 Z1347 82),Z7384,(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R u98 Z2573 98),Z3661⟩,⟨⟨Z612,Z6288,Z612,Z612⟩,Z1517,(R u120 Z2794 120),Z4150⟩,⟨⟨Z726,(R (R Z6772 u44 44) u108 108),Z726,Z726⟩,(R u104 (R u98 Z1845 98) 104),(R Z3076 u44 44),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z7031,(R u27 Z945 27),(R u27 Z945 27)⟩,Z2325,Z3326,Z5401⟩⟩,⟨⟨⟨(R Z326 u5 5),Z6030,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1391 91),(R (R Z7698 u44 44) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2644,Z3789⟩,⟨⟨Z669,Z6594,Z669,Z669⟩,Z1548,Z2845,Z4662⟩,⟨⟨Z768,(R (R Z6849 u44 44) u108 108),Z768,Z768⟩,(R u101 Z1903 101),(R u121 Z3150 121),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨(R Z1040 u88 88),Z7122,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z2380 u102 102),Z3388,Z5487⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,Z7142,Z1095,Z1095⟩,Z2392,Z3427⟩,⟨⟨Z406,Z6058,Z406,Z406⟩,⟨(R u27 Z1398 27),(R (R Z7715 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2650,Z3816⟩,⟨⟨Z674,(R (R Z6638 u44 44) u108 108),Z674,Z674⟩,(R u27 Z1566 27),(R u120 (R u104 Z2893 104) 120),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z774,(R (R Z6863 u44 44) u108 108),Z774,Z774⟩,(R u37 Z1972 37),Z3174,Z4968⟩⟩,⟨⟨⟨Z88,Z5596,Z88,Z88⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R Z7195 u44 44) u108 108),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,Z2435,Z3517⟩,⟨⟨Z504,Z6126,Z504,Z504⟩,⟨Z1446,(R (R Z7823 u44 44) u108 108),Z1446,Z1446⟩,Z2688,Z3866⟩,⟨⟨Z698,Z6694,Z698,Z698⟩,(R u24 Z1621 24),(R u121 Z2942 121),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z810,Z6881,Z810,Z810⟩,(R u98 Z2161 98),Z3219,Z5177⟩⟩,⟨⟨⟨Z161,Z5852,Z161,Z161⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7304,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2484 u108 108),Z3591⟩,⟨⟨(R u91 Z557 91),Z6230,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1504,(R (R Z2774 u38 38) u56 56),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z714,Z6745,Z714,Z714⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R u121 Z2980 121),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R u82 Z914 82),Z6941,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u37 Z2294 37),Z3274,Z5339⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z6010,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),(R (R Z7454 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u98 Z2584 98),Z3670⟩,⟨⟨(R Z617 u108 108),Z6338,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1529,(R Z2827 u56 56),Z4314⟩,⟨⟨Z752,Z6777,Z752,Z752⟩,(R u104 (R u98 Z1857 98) 104),(R Z3103 u108 108),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),Z7044,(R u91 Z973 91),(R u91 Z973 91)⟩,(R Z2354 u38 38),Z3353,Z5426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5537,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1103 21),(R (R Z7154 u44 44) u108 108),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2411,Z3441⟩,⟨⟨(R u65 Z441 65),(R (R Z6074 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1402 27),(R (R Z7776 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2657,Z3821⟩,⟨⟨Z678,(R (R Z6644 u44 44) u108 108),Z678,Z678⟩,(R u91 Z1584 91),(R u120 (R Z2907 u88 88) 120),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z784,(R (R Z6867 u44 44) u108 108),Z784,Z784⟩,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z3187,Z5089⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5660,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,(R (R Z7241 u44 44) u108 108),Z1193,Z1193⟩,Z2451,Z3525⟩,⟨⟨(R Z510 u66 66),(R (R Z6144 u44 44) u108 108),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1470,(R (R Z7827 u44 44) u108 108),Z1470,Z1470⟩,Z2697,Z3880⟩,⟨⟨Z702,Z6704,Z702,Z702⟩,Z1644,(R u57 Z2947 57),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),(R (R Z6894 u44 44) u108 108),(R Z825 u72 72),(R Z825 u72 72)⟩,Z2170,Z3251,Z5191⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5958,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7363 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u121 Z2519 121),Z3614⟩,⟨⟨Z576,(R (R Z6266 u44 44) u108 108),Z576,Z576⟩,Z1508,(R (R Z2779 u38 38) u56 56),Z4054⟩,⟨⟨Z718,(R (R Z6757 u44 44) u108 108),Z718,Z718⟩,(R (R Z1812 u97 97) u103 103),(R u57 (R u27 Z3014 27) 57),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R u82 Z924 82),(R (R Z7002 u44 44) u108 108),(R u82 Z924 82),(R u82 Z924 82)⟩,(R u101 Z2310 101),Z3283,Z5352⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z6015,(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨(R u91 Z1383 91),(R (R Z7470 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2594,Z3747⟩,⟨⟨(R Z642 u5 5),Z6518,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1537,(R u120 Z2833 120),Z4374⟩,⟨⟨Z757,(R (R Z6786 u44 44) u108 108),Z757,Z757⟩,(R u37 Z1880 37),(R u121 Z3136 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),Z7064,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2365,Z3376,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1110 24),Z7159,(R u24 Z1110 24),(R u24 Z1110 24)⟩,Z2421,Z3449⟩,⟨⟨Z475,Z6082,Z475,Z475⟩,⟨(R u91 Z1423 91),(R (R Z7780 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2667,Z3830⟩,⟨⟨Z682,(R (R Z6648 u44 44) u108 108),Z682,Z682⟩,(R u91 Z1591 91),(R u121 Z2932 121),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),Z6872,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u121 Z2102 121),Z3204,Z5104⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5736,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z7273 u44 44) u108 108),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2465,Z3550⟩,⟨⟨Z534,Z6158,Z534,Z534⟩,⟨(R Z1495 u85 85),(R (R Z7831 u44 44) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u37 (R u21 Z2716 21) 37),Z3888⟩,⟨⟨Z706,Z6726,Z706,Z706⟩,(R Z1656 u88 88),(R u57 Z2956 57),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z830,Z6911,Z830,Z830⟩,(R Z2217 u108 108),Z3260,Z5327⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z5986,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R Z1331 u18 18),(R (R Z7380 u44 44) u108 108),(R Z1331 u18 18),(R Z1331 u18 18)⟩,(R Z2537 u97 97),Z3644⟩,⟨⟨Z603,Z6278,Z603,Z603⟩,Z1513,Z2784,Z4131⟩,⟨⟨Z722,Z6762,Z722,Z722⟩,(R (R Z1817 u97 97) u103 103),(R u121 (R u91 Z3041 91) 121),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R (R Z7019 u44 44) u108 108),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,(R u101 Z2317 101),(R u120 Z3308 120),Z5371⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z6022,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),Z7476,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2632,Z3776⟩,⟨⟨Z665,Z6586,Z665,Z665⟩,Z1544,(R u120 Z2839 120),Z4526⟩,⟨⟨Z761,Z6833,Z761,Z761⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z3143 121),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R Z1013 u18 18),(R (R Z7075 u44 44) u108 108),(R Z1013 u18 18),(R Z1013 u18 18)⟩,(R Z2376 u102 102),Z3384,Z5452⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z5578,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u82 Z1139 82),Z7182,(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R Z2430 u103 103),Z3508⟩,⟨⟨Z492,Z6094,Z492,Z492⟩,⟨(R u91 Z1427 91),(R (R Z7819 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u120 Z2680 120),Z3859⟩,⟨⟨Z687,Z6670,Z687,Z687⟩,(R u91 Z1598 91),(R u121 Z2938 121),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z804,Z6877,Z804,Z804⟩,(R u98 Z2148 98),Z3208,Z5131⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5752,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R Z7277 u44 44) u108 108),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,(R u104 Z2475 104),Z3572⟩,⟨⟨(R u91 Z548 91),(R (R Z6206 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1500,Z7845,Z1500,Z1500⟩,(R u101 Z2738 101),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z710,Z6737,Z710,Z710⟩,(R u98 Z1752 98),(R u121 Z2976 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z6926,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z2276,Z3267,Z5333⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z6002 u44 44) u108 108),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z1350 82),Z7385,(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R u82 Z2574 82),Z3663⟩,⟨⟨(R Z613 u108 108),Z6314,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1518,(R Z2804 u102 102),Z4210⟩,⟨⟨Z727,Z6773,Z727,Z727⟩,(R u98 Z1848 98),(R Z3099 u108 108),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),Z7033,(R u91 Z964 91),(R u91 Z964 91)⟩,Z2329,Z3337,Z5415⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z6032,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1392 91),Z7701,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2645,Z3799⟩,⟨⟨Z670,(R (R Z6630 u44 44) u108 108),Z670,Z670⟩,Z1549,Z2847,Z4670⟩,⟨⟨Z770,Z6851,Z770,Z770⟩,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z3155,(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z7126,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R Z2381 u102 102),Z3390,Z5493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19407 ok19407)
