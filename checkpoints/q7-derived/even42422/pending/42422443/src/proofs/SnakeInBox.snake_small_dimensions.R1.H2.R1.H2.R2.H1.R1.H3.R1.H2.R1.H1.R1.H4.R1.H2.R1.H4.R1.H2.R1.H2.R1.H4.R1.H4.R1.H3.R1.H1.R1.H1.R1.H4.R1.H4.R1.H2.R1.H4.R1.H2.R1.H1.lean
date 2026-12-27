import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s31267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 10625612834976808796184) (lf 1080987065535823968) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 936847139521822752) (lf 35738221977645) (lf 35738221977645)) (lf 1925227)) (node (node (lf 84122371432583) (lf 878296495940796446) (lf 84122371432583) (lf 84122371432583)) (node (lf 6912532515) (lf 8855301932278463594524) (lf 6912532515) (lf 6912532515)) (node (lf 11806208975238511067168) (lf 6493974564656153624584) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 974951)) (node (node (lf 7674638256168252850312) (lf 1026927929504596020) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819243183) (lf 810742495758942252) (lf 12819243183) (lf 12819243183)) (node (lf 1925325) (lf 7674539167076483022862) (lf 1925325) (lf 1925325)) (lf 3326221)) (node (node (lf 981886983952629915) (lf 837753103238774808) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466995) (lf 806221308240166920) (lf 466995) (lf 466995)) (node (lf 15034138776) (lf 7305703376888051138596) (lf 15034138776) (lf 15034138776)) (lf 3522881))) (node (node (node (lf 1204359) (lf 107214464483380) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 8264843990133075312664) (lf 106113677893777) (lf 106113677893777)) (node (lf 103916399665309) (lf 882803945067020336) (lf 103916399665309) (lf 103916399665309)) (lf 1639378441198141484)) (node (node (lf 1206988891270258698) (lf 878297596123529256) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 10920724715757726105608) (lf 1026906485001322524) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1597507) (lf 7305757404690416893960) (lf 1597507) (lf 1597507)) (lf 17114816747)) (node (node (lf 10182836931263069306884) (lf 1008913531800387648) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 62126769446957) (lf 9371900847131911159852) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302181903) (lf 96766553096206) (lf 5302181903) (lf 5302181903)) (lf 3244315)) (node (node (lf 4093911069) (lf 85771571626012) (lf 4093911069) (lf 4093911069)) (node (lf 2023615) (lf 1112473779751305228) (lf 2023615) (lf 2023615)) (node (lf 8523538463) (lf 108863462883376) (lf 8523538463) (lf 8523538463)) (lf 3162443))) (node (node (node (lf 565253) (lf 139651064135806) (lf 565253) (lf 565253)) (node (lf 11208532131) (lf 6420223628153316507676) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 936856486645727300) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 2056437)) (node (node (lf 96216999387271) (lf 1144021519011135528) (lf 96216999387271) (lf 96216999387271)) (node (lf 128654538801314) (lf 8855392005370522796062) (lf 128654538801314) (lf 128654538801314)) (node (lf 1026937276964839618) (lf 7305604284502109274124) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 17114833121)) (node (node (lf 10671546503) (lf 138551552344136) (lf 10671546503) (lf 10671546503)) (node (lf 106114751766673) (lf 864793387868880954) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906966672) (lf 7674584209669826576410) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3375401)) (node (node (lf 2214846491) (lf 1134999474738790440) (lf 2214846491) (lf 2214846491)) (node (lf 12416622761) (lf 9396215820) (lf 12416622761) (lf 12416622761)) (lf 6913040483) (lf 3277149))) (node (node (node (lf 4764917767) (lf 878294296783290396) (lf 4764917767) (lf 4764917767)) (node (lf 99517413499043) (lf 9371720694350722990108) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114341567) (lf 76974940848136) (lf 17114341567) (lf 17114341567)) (lf 8121131109)) (node (node (lf 114909770817679) (lf 1144021519279570988) (lf 114909770817679) (lf 114909770817679)) (node (lf 12685025453) (lf 9297996775047603634216) (lf 12685025453) (lf 12685025453)) (node (lf 44535120453701) (lf 7305703363693911605260) (lf 44535120453701) (lf 44535120453701)) (lf 3227907)) (node (node (lf 10805780617) (lf 1080987068958376032) (lf 10805780617) (lf 10805780617)) (node (lf 1532083) (lf 1080980466318344264) (lf 1532083) (lf 1532083)) (node (lf 16443416773) (lf 90170691190816) (lf 16443416773) (lf 16443416773)) (lf 3424567)) (node (node (lf 7010483411371519295630) (lf 98965711159348) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138001394393243) (lf 846775146571595802) (lf 138001394393243) (lf 138001394393243)) (lf 1892455) (lf 3244397)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 10625756967207516225560) (lf 1080989264559079524) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311901) (lf 16577200160) (lf 68723839311901) (lf 68723839311901)) (lf 2056427)) (node (node (lf 6198790635083801870468) (lf 878307491057238046) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503515811) (lf 8265096193911231774748) (lf 15503515811) (lf 15503515811)) (node (lf 12953575613) (lf 7674566185375712411656) (lf 12953575613) (lf 12953575613)) (lf 2023639)) (node (node (lf 221203) (lf 1144021519816441908) (lf 221203) (lf 221203)) (node (lf 11745419407) (lf 7084387488397454164012) (lf 11745419407) (lf 11745419407)) (node (lf 1794243) (lf 7305631307199385174030) (lf 1794243) (lf 1794243)) (lf 3260687)) (node (node (lf 2214830107) (lf 83572548370456) (lf 2214830107) (lf 2214830107)) (node (lf 516119) (lf 806241099449761800) (lf 516119) (lf 516119)) (node (lf 8389402709) (lf 7305757420083579682852) (lf 8389402709) (lf 8389402709)) (lf 3227973))) (node (node (node (lf 1597587) (lf 13087408200) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 810731500642664472) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557138605) (lf 1112503468981616688) (lf 106115557138605) (lf 106115557138605)) (lf 202317723467824)) (node (node (lf 774704907479523460) (lf 864783491928686632) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11342766217) (lf 9298239962830412316700) (lf 11342766217) (lf 11342766217)) (node (lf 811075) (lf 107761266884616) (lf 811075) (lf 811075)) (lf 2072701)) (node (node (lf 10182981059645553131524) (lf 1080971125838446656) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 11216124835161333678124) (lf 810743595270570030) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 13893165199) (lf 7305793436785970806798) (lf 13893165199) (lf 13893165199)) (lf 3211553)) (node (node (lf 4093878285) (lf 810734804009386014) (lf 4093878285) (lf 4093878285)) (node (lf 9076653869361316282518) (lf 806234502648332300) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1576329145255313438) (lf 108864268189756) (lf 1576329145255313438) (lf 1576329145255313438)) (lf 3178833))) (node (node (node (lf 13221568645) (lf 878297595049787416) (lf 13221568645) (lf 13221568645)) (node (lf 1859747) (lf 756690504137375772) (lf 1859747) (lf 1859747)) (node (lf 4362592303) (lf 936857579513495603) (lf 4362592303) (lf 4362592303)) (lf 2056439)) (node (node (lf 927828394321764486) (lf 864785690951942188) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1417261) (lf 7822194198753371848744) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 6493974566855176880140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17114603713)) (node (node (lf 1253401) (lf 1080980471888609364) (lf 1253401) (lf 1253401)) (node (lf 132504104607889) (lf 8855392020763685584954) (lf 132504104607889) (lf 132504104607889)) (node (lf 12470386349580669698066) (lf 96767358402586) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 3359023)) (node (node (lf 4228128799) (lf 1008900884195442732) (lf 4228128799) (lf 4228128799)) (node (lf 12416524441) (lf 806234502782550030) (lf 12416524441) (lf 12416524441)) (lf 15504007331) (lf 3211615))) (node (node (node (lf 13355786375) (lf 878304192388087836) (lf 13355786375) (lf 13355786375)) (node (lf 125906229469349) (lf 8855220867485170778140) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 6936615357632695353352) (lf 12819226783) (lf 12819226783)) (lf 8389566549)) (node (node (lf 114908697043081) (lf 107214061240366) (lf 114908697043081) (lf 114908697043081)) (node (lf 12684992653) (lf 9298023796645367906344) (lf 12684992653) (lf 12684992653)) (node (lf 1477224663142154308) (lf 7305757406889440149516) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3547567)) (node (node (lf 1269787) (lf 1080989267981631588) (lf 1269787) (lf 1269787)) (node (lf 3825639461) (lf 1135039055815114824) (lf 3825639461) (lf 3825639461)) (node (lf 5839052823) (lf 96767761055776) (lf 5839052823) (lf 5839052823)) (lf 3391803)) (node (node (lf 855771900802154638) (lf 1008911879311720512) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9224227824150620029082) (lf 1112496870435356698) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15504007367) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 123158389325835) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 131951059992688) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919687724) (lf 1112496871106445348) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 7181475885)) (node (node (lf 756688309946753158) (lf 1008913529518686238) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8486285992611741450374) (lf 8265105201110486532124) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559225) (lf 7305649318299359805448) (lf 12953559225) (lf 12953559225)) (lf 2056315)) (node (node (lf 945853788618670227) (lf 1008913531397734458) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 26941189365801) (lf 864785691287486508) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432133) (lf 6936714440123032567822) (lf 14027432133) (lf 14027432133)) (lf 3227925)) (node (node (lf 237595) (lf 774704907478728732) (lf 237595) (lf 237595)) (node (lf 1515687) (lf 1112497968739041288) (lf 1515687) (lf 1515687)) (node (lf 191323345518676) (lf 7674737337554715590692) (lf 191323345518676) (lf 191323345518676)) (lf 3162439))) (node (node (node (lf 872488965) (lf 125357412974692) (lf 872488965) (lf 872488965)) (node (lf 8264866511433774596240) (lf 7822131141761518780444) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472877) (lf 16577331248) (lf 139101174472877) (lf 139101174472877)) (lf 16174948529)) (node (node (lf 918828892453707908) (lf 963877533915988008) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11342749833) (lf 6641584558137745408030) (lf 11342749833) (lf 11342749833)) (node (lf 1859779) (lf 5903597691702104670220) (lf 1859779) (lf 1859779)) (lf 16980598973)) (node (node (lf 5838675991) (lf 116561319460936) (lf 5838675991) (lf 5838675991)) (node (lf 97318524526737) (lf 1080959575597318190) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513262256791076936) (lf 108861181181966) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3457315)) (node (node (lf 103914654638221) (lf 1144001176435408926) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639541) (lf 891811141905858572) (lf 8120639541) (lf 8120639541)) (node (lf 794657) (lf 114362497499206) (lf 794657) (lf 794657)) (lf 3293521))) (node (node (node (lf 1105927) (lf 954870333587488792) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 6641602571436743295004) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 13288128563) (lf 4228341791) (lf 4228341791)) (lf 2056403)) (node (node (lf 79724190736521) (lf 963877534184423468) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538393350157) (lf 8264952085320225423400) (lf 33538393350157) (lf 33538393350157)) (node (lf 98530627489893313900199942) (lf 7674566187574735667212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175079617)) (node (node (lf 3825475609) (lf 1008923977362178134) (lf 3825475609) (lf 3825475609)) (node (lf 8855301943827497320592) (lf 1135009369001230394) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134419) (lf 7674728324857902694426) (lf 14430134419) (lf 14430134419)) (lf 3211569)) (node (node (lf 2080595983) (lf 1135001673762045996) (lf 2080595983) (lf 2080595983)) (node (lf 11585104751533025091634) (lf 936847138313863182) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 6778560549) (lf 3457381))) (node (node (node (lf 13356032135) (lf 963877533110681628) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113757855906) (lf 9297969746852769595420) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356260913) (lf 78074452492296) (lf 35738356260913) (lf 35738356260913)) (lf 16980549861)) (node (node (lf 97317584773257) (lf 1080971124630487086) (lf 97317584773257) (lf 97317584773257)) (node (lf 103915460010125) (lf 8265096200508301541416) (lf 103915460010125) (lf 103915460010125)) (node (lf 647235) (lf 7674737324360576057356) (lf 647235) (lf 647235)) (lf 3227913)) (node (node (lf 10404224881745549475850) (lf 126456924405862) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 103916265447589) (lf 9372026969911710318676) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 7305793446681575456800) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277117)) (node (node (lf 35736342749213) (lf 131951059927112) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026781) (lf 10335182874) (lf 35738222026781) (lf 35738222026781)) (lf 15504023721) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 107213659177000) (lf 1106053) (lf 1106053)) (node (lf 106113677910161) (lf 6198808653873847435288) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187765) (lf 1112503468176310308) (lf 106115557187765) (lf 106115557187765)) (lf 8389533741)) (node (node (lf 221195) (lf 107212987891742) (lf 221195) (lf 221195)) (node (lf 31338833158153) (lf 1008892086491807772) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953526449) (lf 7305703361494888349704) (lf 12953526449) (lf 12953526449)) (lf 17114833147)) (node (node (lf 3557007385) (lf 1144021520219095098) (lf 3557007385) (lf 3557007385)) (node (lf 62125695688745) (lf 94566053642284) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436465223) (lf 90169483231246) (lf 5436465223) (lf 5436465223)) (lf 3227927)) (node (node (lf 4093911069) (lf 954848892573876252) (lf 4093911069) (lf 4093911069)) (node (lf 1466535) (lf 12013600776) (lf 1466535) (lf 1466535)) (node (lf 1567320846488993820) (lf 7305793455477668479024) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3375433))) (node (node (node (lf 106501) (lf 131954482741360) (lf 106501) (lf 106501)) (node (lf 1335331) (lf 8855148809891132719132) (lf 1335331) (lf 1335331)) (node (lf 139100905971869) (lf 12616958003) (lf 139100905971869) (lf 139100905971869)) (lf 1007699)) (node (node (lf 9961593105863866925062) (lf 92367030124555) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 6789194545579406164104) (lf 8855211861385427648542) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11953940565910847266882) (lf 78074720927756) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1720444884832141374)) (node (node (lf 10671562903) (lf 126456924258376) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783057) (lf 8412580087702768582708) (lf 106114751783057) (lf 106114751783057)) (node (lf 132505178579089) (lf 87971265249306) (lf 132505178579089) (lf 132505178579089)) (lf 3227941)) (node (node (lf 103364630364300) (lf 864783497096069160) (lf 103364630364300) (lf 103364630364300)) (node (lf 3825541145) (lf 936825696293617676) (lf 3825541145) (lf 3825541145)) (lf 15101206689) (lf 3424599))) (node (node (node (lf 4764803079) (lf 107212585238552) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 8412490002516081475612) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341855) (lf 13960110160) (lf 8523341855) (lf 8523341855)) (lf 1728691)) (node (node (lf 88520417992841) (lf 1080971124496269356) (lf 88520417992841) (lf 88520417992841)) (node (lf 4094009381) (lf 7084387486198430908456) (lf 4094009381) (lf 4094009381)) (node (lf 963883583311200390) (lf 7674584201973245181964) (lf 963883583311200390) (lf 963883583311200390)) (lf 139654084690112)) (node (node (lf 88520954929289) (lf 1144031966183538774) (lf 88520954929289) (lf 88520954929289)) (node (lf 483379) (lf 1035933474257174592) (lf 483379) (lf 483379)) (node (lf 7852433477) (lf 114359544709146) (lf 7852433477) (lf 7852433477)) (lf 3391797)) (node (node (lf 88521357582479) (lf 954862086713409588) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819341499) (lf 738675004706947098) (lf 12819341499) (lf 12819341499)) (lf 16443547845) (lf 3457383))) (node (node (node (lf 9740061028098481635332) (lf 107212853674012) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412526040113757855876) (lf 8855274910680699322396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35737953509409) (lf 7305604282303086018568) (lf 35737953509409) (lf 35737953509409)) (lf 16443547829)) (node (node (lf 6493974569610265067656) (lf 878307492533633076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34637904994319) (lf 9372080988917983051816) (lf 34637904994319) (lf 34637904994319)) (node (lf 1486246156383567882) (lf 6493947546356924235790) (lf 1486246156383567882) (lf 1486246156383567882)) (lf 3195149)) (node (node (lf 102814874558611) (lf 138551552344184) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002857885867424759972) (lf 9372081023002843512934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239449) (lf 108862389141536) (lf 15101239449) (lf 15101239449)) (lf 3375425)) (node (node (lf 53330676293663) (lf 1008923973939626070) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860085) (lf 806241101060374560) (lf 68723570860085) (lf 68723570860085)) (lf 131956832239784) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 10625756950164884652056) (lf 123154966970464) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977629) (lf 10737836064) (lf 35738221977629) (lf 35738221977629)) (lf 876643)) (node (node (lf 84122371432581) (lf 878297595452440606) (lf 84122371432581) (lf 84122371432581)) (node (lf 6912598055) (lf 9298023790048298139676) (lf 6912598055) (lf 6912598055)) (node (lf 11806208974138999439392) (lf 6936696422425988169736) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 974935)) (node (node (lf 7674638256168252833928) (lf 1080971125033140276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702671) (lf 8264952087519248678956) (lf 11879702671) (lf 11879702671)) (node (lf 1695939) (lf 84671925010446) (lf 1695939) (lf 1695939)) (lf 3162383)) (node (node (lf 981886983818403986) (lf 864774701003046936) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516153) (lf 806229004821676040) (lf 516153) (lf 516153)) (node (lf 15034122392) (lf 7674638258362913259556) (lf 15034122392) (lf 15034122392)) (lf 3547567))) (node (node (node (lf 1335431) (lf 107214867136570) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 6346436649659320827928) (lf 123705863938193) (lf 123705863938193)) (node (lf 103916399599773) (lf 891811144321777712) (lf 103916399599773) (lf 103916399599773)) (lf 1639378441600794668)) (node (node (lf 9887652997285959254020) (lf 878300894658461736) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 10920724719606218145800) (lf 9298185919634883772444) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 565315) (lf 103363220307976) (lf 565315) (lf 565315)) (lf 17114816731)) (node (node (lf 10182981046451145162756) (lf 1026927930309902400) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 62126769446953) (lf 8855446056262632734764) (lf 62126769446953) (lf 62126769446953)) (node (lf 647183) (lf 7231970431693979353102) (lf 647183) (lf 647183)) (lf 3277083)) (node (node (lf 4093878285) (lf 1134992877669023772) (lf 4093878285) (lf 4093878285)) (node (lf 1368215) (lf 720652909616037900) (lf 1368215) (lf 1368215)) (node (lf 1576329145255379022) (lf 114361021104176) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 878287699444989976) (lf 4630814725) (lf 4630814725)) (node (lf 1351843) (lf 6641584557038233780252) (lf 1351843) (lf 1351843)) (node (lf 9298023808194401632412) (lf 13153894451) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 2007267)) (node (node (lf 96217938927759) (lf 878297596391964716) (lf 96217938927759) (lf 96217938927759)) (node (lf 128655344124076) (lf 6641602578033813061672) (lf 128655344124076) (lf 128655344124076)) (node (lf 954875284410613892) (lf 7674539165976971395084) (lf 954875284410613892) (lf 954875284410613892)) (lf 17114833089)) (node (node (lf 14429708439) (lf 139651063988296) (lf 14429708439) (lf 14429708439)) (node (lf 132503030833297) (lf 8412580091001303466042) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898670224) (lf 90170288537626) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3424553)) (node (node (lf 18144022421519) (lf 810742500590780460) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416622745) (lf 16577036300) (lf 12416622745) (lf 12416622745)) (lf 7181492323) (lf 3293533))) (node (node (node (lf 9597689991) (lf 878296495806578716) (lf 9597689991) (lf 9597689991)) (node (lf 125906229436579) (lf 7084333436405832597532) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 5682236760618164142088) (lf 12819325103) (lf 12819325103)) (lf 8121131093)) (node (node (lf 114910844559503) (lf 878300895061114926) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879686285) (lf 9371783751342576058408) (lf 11879686285) (lf 11879686285)) (node (lf 40136939708425) (lf 7674638245168773726220) (lf 40136939708425) (lf 40136939708425)) (lf 3252619)) (node (node (lf 12416458905) (lf 123158389522528) (lf 12416458905) (lf 12416458905)) (node (lf 1466531) (lf 1080987063388209224) (lf 1466531) (lf 1466531)) (node (lf 134154714497220) (lf 7231916398394055458848) (lf 134154714497220) (lf 134154714497220)) (lf 3473719)) (node (node (lf 720663361889681550) (lf 1135006071808557108) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819325083) (lf 882790193923776538) (lf 12819325083) (lf 12819325083)) (lf 1612353544697692198) (lf 3260781)))) (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 10625756967207516209176) (lf 125353990226020) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570810925) (lf 806241101328810020) (lf 68723570810925) (lf 68723570810925)) (lf 8389533803)) (node (node (lf 684626317392527492) (lf 107212987498526) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745419399) (lf 8412670146501176623132) (lf 11745419399) (lf 11745419399)) (node (lf 12953575601) (lf 87970057289736) (lf 12953575601) (lf 12953575601)) (lf 206716307161204)) (node (node (lf 679955) (lf 878307492936286266) (lf 679955) (lf 679955)) (node (lf 12819226767) (lf 837764093523214380) (lf 12819226767) (lf 12819226767)) (node (lf 1925315) (lf 7674566188674247294990) (lf 1925315) (lf 1925315)) (lf 3326223)) (node (node (lf 18143888236557) (lf 1134990678645768216) (lf 18143888236557) (lf 18143888236557)) (node (lf 93696104730989123072213014) (lf 846775145363636232) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510256157) (lf 103365099356196) (lf 6510256157) (lf 6510256157)) (lf 3260741))) (node (node (node (lf 1597603) (lf 116561319952468) (lf 1597603) (lf 1597603)) (node (lf 123708011454617) (lf 864774696171208728) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138589) (lf 11811577904) (lf 106115557138589) (lf 106115557138589)) (lf 1974481)) (node (node (lf 918820095555379332) (lf 878307491728326696) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121808009) (lf 9372026939125384740892) (lf 97318121808009) (lf 97318121808009)) (node (lf 1614019) (lf 7674737322161552801800) (lf 1614019) (lf 1614019)) (lf 1024123)) (node (node (lf 10182981059645553180676) (lf 107215269593152) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11216124835161333661736) (lf 9297996778346138517550) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1712209) (lf 7674728318260832927758) (lf 1712209) (lf 1712209)) (lf 3277089)) (node (node (lf 88521223397517) (lf 963857191340261406) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515577) (lf 806241099718197260) (lf 1515577) (lf 1515577)) (node (lf 12913288357932064948254) (lf 114361826410556) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3211601))) (node (node (node (lf 11074117765) (lf 878300893584719896) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 8855193845887406506012) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 936857586157355078) (lf 4362592287) (lf 4362592287)) (lf 2023651)) (node (node (lf 927837190414786694) (lf 878307491996762156) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538393350181) (lf 783718698971414568) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 6936696424625011425292) (lf 1630279) (lf 1630279)) (lf 16980517089)) (node (node (lf 2214797335) (lf 116561319755860) (lf 2214797335) (lf 2214797335)) (node (lf 7084346957107568115856) (lf 9298113878533520130106) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430150867) (lf 7231970438291049119770) (lf 14430150867) (lf 14430150867)) (lf 3440943)) (node (node (lf 17044242358287) (lf 1026915282704957484) (lf 17044242358287) (lf 17044242358287)) (node (lf 864792845361676440) (lf 806241099852414990) (lf 864792845361676440) (lf 864792845361676440)) (lf 8634112179769926238370) (lf 3318163))) (node (node (node (lf 10134610055) (lf 878307490923020316) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 9371729701549977747484) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 7231763262812585050120) (lf 17114325167) (lf 17114325167)) (lf 8389566517)) (node (node (lf 97317584773261) (lf 954870335063883822) (lf 97317584773261) (lf 97317584773261)) (node (lf 103915728511141) (lf 1008898681950765096) (lf 103915728511141) (lf 103915728511141)) (node (lf 1477220814650114056) (lf 103363488743436) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3383707)) (node (node (lf 32437673631771) (lf 125357412778084) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074917) (lf 8855464092651374805076) (lf 4094074917) (lf 4094074917)) (node (lf 12618104419007622332438) (lf 7231970441589584003104) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3440955)) (node (node (lf 855771350710796430) (lf 1026926277821235264) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 891811142845382682) (lf 1548349) (lf 1548349)) (lf 15503777959) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 107212585435160) (lf 548883) (lf 548883)) (node (lf 88521357598865) (lf 1135039057157390448) (lf 88521357598865) (lf 88521357598865)) (node (lf 95509714830349899919622172) (lf 891811143516471332) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8389484589)) (node (node (lf 756688309946753156) (lf 1026927928028200990) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1384489) (lf 9371909845535072895004) (lf 1384489) (lf 1384489)) (node (lf 106115557105825) (lf 7674584199774221926408) (lf 106115557105825) (lf 106115557105825)) (lf 8523849851)) (node (node (lf 1946361875) (lf 1026927929907249210) (lf 1946361875) (lf 1946361875)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432077) (lf 7231862345302922264590) (lf 14027432077) (lf 14027432077)) (lf 3277077)) (node (node (lf 1946378253) (lf 810733704497758236) (lf 1946378253) (lf 1946378253)) (node (lf 1515671) (lf 936847137911209992) (lf 1515671) (lf 1515671)) (node (lf 191321466372124) (lf 108862657576996) (lf 191321466372124) (lf 191321466372124)) (lf 3211591))) (node (node (node (lf 73733) (lf 126456924602470) (lf 73733) (lf 73733)) (node (lf 8265006124671624773784) (lf 7895918118056491204636) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472861) (lf 882808893070671932) (lf 139101174472861) (lf 139101174472861)) (lf 1007733)) (node (node (lf 1171471) (lf 1008913530189774888) (lf 1171471) (lf 1171471)) (node (lf 12416589993) (lf 7084306415907579953182) (lf 12416589993) (lf 12416589993)) (node (lf 1613893) (lf 6051171644292049518604) (lf 1613893) (lf 1613893)) (lf 16980549821)) (node (node (lf 2080563219) (lf 117660831105096) (lf 2080563219) (lf 2080563219)) (node (lf 106114751783081) (lf 95665565270062) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513271052884099144) (lf 114358739402766) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 3522851)) (node (node (lf 846764701413228684) (lf 774711504548495400) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362543145) (lf 1112497969007476748) (lf 4362543145) (lf 4362543145)) (lf 6510223393) (lf 3342673))) (node (node (node (lf 1006706695) (lf 1008913529116033048) (lf 1006706695) (lf 1006706695)) (node (lf 55528894308389) (lf 6862963500321660567580) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 13289021510) (lf 8523341883) (lf 8523341883)) (lf 2056371)) (node (node (lf 88520417992845) (lf 1008913530458210348) (lf 88520417992845) (lf 88520417992845)) (node (lf 4094042157) (lf 810740299956912168) (lf 4094042157) (lf 4094042157)) (node (lf 98531217785703672605851654) (lf 87970325725196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139654890127584)) (node (node (lf 3825410057) (lf 1026938375871692886) (lf 3825410057) (lf 3825410057)) (node (lf 8855301943827497287824) (lf 9372080998813587701818) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1744981) (lf 107762474844186) (lf 1744981) (lf 1744981)) (lf 3244337)) (node (node (lf 2080563215) (lf 837768496401563700) (lf 2080563215) (lf 2080563215)) (node (lf 94905178124558541550665754) (lf 9529876494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13134604253569890156580) (lf 3359079))) (node (node (node (lf 7305658333200028598407) (lf 1008913529384468508) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412490009117514285188) (lf 7822257242551085383708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356162593) (lf 6493947543058389352456) (lf 35738356162593) (lf 35738356162593)) (lf 16980549845)) (node (node (lf 114909770817673) (lf 107214061633582) (lf 114909770817673) (lf 114909770817673)) (node (lf 846773498580074636) (lf 1008898683561574440) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876623) (lf 108861046964236) (lf 876623) (lf 876623)) (lf 3260681)) (node (node (lf 10404224882845061103626) (lf 1135033563021803622) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 134702859493557) (lf 9372081013107238862932) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101255893) (lf 7674728328156437577760) (lf 15101255893) (lf 15101255893)) (lf 3309885)) (node (node (lf 53328528793629) (lf 138548129792072) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311931) (lf 12013748250) (lf 68723839311931) (lf 68723839311931)) (lf 16175128745) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 94567664214060) (lf 1204357) (lf 1204357)) (node (lf 123705863954577) (lf 6346382606463792283672) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557187757) (lf 11006271524) (lf 106115557187757) (lf 106115557187757)) (lf 8389435437)) (node (node (lf 1155085) (lf 1135014319085289502) (lf 1155085) (lf 1155085)) (node (lf 31339370061833) (lf 9298167905236374257692) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953526433) (lf 7674638242969750470664) (lf 12953526433) (lf 12953526433)) (lf 16980599019)) (node (node (lf 5704491033) (lf 107215269199936) (lf 5704491033) (lf 5704491033)) (node (lf 62126769446959) (lf 1144008871808401452) (lf 62126769446959) (lf 62126769446959)) (node (lf 663631) (lf 7231916388498450808846) (lf 663631) (lf 663631)) (lf 3490073)) (node (node (lf 270365) (lf 1008892088102420508) (lf 270365) (lf 270365)) (node (lf 1466519) (lf 9127780360) (lf 1466519) (lf 1466519)) (node (lf 8523620439) (lf 7674728336952530599984) (lf 8523620439) (lf 8523620439)) (lf 3457353))) (node (node (node (lf 2483134469) (lf 9664659523) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 9297870667660967264284) (lf 2617548835) (lf 2617548835)) (node (lf 139100905906333) (lf 12617932860) (lf 139100905906333) (lf 139100905906333)) (lf 1007667)) (node (node (lf 9961593105864873598986) (lf 92367030345768) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12550791341) (lf 810734799177547806) (lf 12550791341) (lf 12550791341)) (node (lf 11953868501719538221060) (lf 5903651734897633214476) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 17114816703)) (node (node (lf 10268893319) (lf 131948912115723) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766697) (lf 1080962874132201524) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898670284) (lf 6493992588950267789338) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3260709)) (node (node (lf 103364831715468) (lf 1008898685172187176) (lf 103364831715468) (lf 103364831715468)) (node (lf 8120639529) (lf 1112503466565697548) (lf 8120639529) (lf 8120639529)) (lf 1843361) (lf 3178845))) (node (node (node (lf 1543626759) (lf 1135014318682636312) (lf 1543626759) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 8855211860285916020764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 13959618640) (lf 12953575611) (lf 12953575611)) (lf 9224480056518695862450)) (node (node (lf 97316511015049) (lf 94566053601324) (lf 97316511015049) (lf 97316511015049)) (node (lf 3020201997) (lf 837761894499958824) (lf 3020201997) (lf 3020201997)) (node (lf 1035941177349128326) (lf 90169349013516) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 138554573062336)) (node (node (lf 10805780631) (lf 1026943873429831776) (lf 10805780631) (lf 10805780631)) (node (lf 417827) (lf 1080969471201968192) (lf 417827) (lf 417827)) (node (lf 696389) (lf 6493992592248802672672) (lf 696389) (lf 696389)) (lf 3424565)) (node (node (lf 105014166282383) (lf 1008905282241953844) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559963) (lf 738675009270349850) (lf 105016045559963) (lf 105016045559963)) (lf 16443547813) (lf 3539303))) (node (node (node (lf 9740205143286557491204) (lf 1135014318951071772) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368103) (lf 9297996768450533867548) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 7674539163777948139528) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16443416757)) (node (node (lf 7674566190327676371080) (lf 107214463893556) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1360121175547961382) (lf 783720897994670124) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1695949) (lf 6936669404126758780942) (lf 1695949) (lf 1695949)) (lf 3244301)) (node (node (lf 102815008776339) (lf 139651063988344) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098981675520925874) (lf 1135039055815180400) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15034138836) (lf 114359947362336) (lf 15034138836) (lf 15034138836)) (lf 3408193)) (node (node (lf 35736342732825) (lf 1080981567977685078) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064438813) (lf 882803943993278496) (lf 33539064438813) (lf 33539064438813)) (lf 15436906664) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 87046201075363972919820312) (lf 1135030261064368224) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723839311925) (lf 12013797408) (lf 68723839311925) (lf 68723839311925)) (lf 1007723)) (node (node (lf 92918464454789) (lf 878300893987373086) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745435815) (lf 1008892084880998428) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421873) (lf 7231844327605877866504) (lf 106115691421873) (lf 106115691421873)) (lf 2089207)) (node (node (lf 1204243) (lf 107214464286772) (lf 1204243) (lf 1204243)) (node (lf 97318524477583) (lf 8412526040109193527340) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794255) (lf 6493974567954688507918) (lf 1794255) (lf 1794255)) (lf 3211535)) (node (node (lf 981886983952621714) (lf 1008889889079164952) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516147) (lf 806232303356608520) (lf 516147) (lf 516147)) (node (lf 14698569883) (lf 96768029491236) (lf 14698569883) (lf 14698569883)) (lf 3178821))) (node (node (node (lf 1597575) (lf 105562780491840) (lf 1597575) (lf 1597575)) (node (lf 123708011454621) (lf 8412471985918548705304) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100906021037) (lf 1112497971423395888) (lf 139100906021037) (lf 139100906021037)) (lf 1974385)) (node (node (lf 95118293082253) (lf 878304193193394216) (lf 95118293082253) (lf 95118293082253)) (node (lf 11342766245) (lf 9371972895929856196636) (lf 11342766245) (lf 11342766245)) (node (lf 581699) (lf 7305793433487435923464) (lf 581699) (lf 581699)) (lf 17114816699)) (node (node (lf 10182981059645553180690) (lf 1035935129564659776) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 91882494649641645491191848) (lf 1080958476622889004) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14027448519) (lf 7305757407988951777294) (lf 14027448519) (lf 14027448519)) (lf 3326235)) (node (node (lf 237581) (lf 1144000076923781148) (lf 237581) (lf 237581)) (node (lf 2023591) (lf 806232303625043980) (lf 2023591) (lf 2023591)) (node (lf 1576312651909808158) (lf 7305793462074738245692) (lf 1576312651909808158) (lf 1576312651909808158)) (lf 3260747))) (node (node (node (lf 9463472261) (lf 878288798956634136) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 6862945485923151052828) (lf 15235063971) (lf 15235063971)) (node (lf 1564735) (lf 13154803780) (lf 1564735) (lf 1564735)) (lf 2007251)) (node (node (lf 96217938911367) (lf 878300894926897196) (lf 96217938911367) (lf 96217938911367)) (node (lf 128655344107682) (lf 7084324435803647606824) (lf 128655344107682) (lf 128655344107682)) (node (lf 1026932878448541828) (lf 84671790792716) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114734817)) (node (node (lf 14429642887) (lf 1008922877850550356) (lf 14429642887) (lf 14429642887)) (node (lf 106114751733905) (lf 1080966172667084858) (lf 106114751733905) (lf 106114751733905)) (node (lf 1080987069898653840) (lf 7231916395095520575514) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3457321)) (node (node (lf 2214846487) (lf 864785696119324716) (lf 2214846487) (lf 2214846487)) (node (lf 12953526441) (lf 806229005224329230) (lf 12953526441) (lf 12953526441)) (lf 6913024035) (lf 3342685))) (node (node (node (lf 10134560903) (lf 878297595318222876) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 783712101901647900) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 5903597689503081414664) (lf 12819325087) (lf 12819325087)) (lf 8121131061)) (node (node (lf 88520417976457) (lf 878304193596047406) (lf 88520417976457) (lf 88520417976457)) (node (lf 12684992677) (lf 864783492264230952) (lf 12684992677) (lf 12684992677)) (node (lf 44535120453641) (lf 96766418878476) (lf 44535120453641) (lf 44535120453641)) (lf 3326211)) (node (node (lf 12416393353) (lf 1135030264486920288) (lf 12416393353) (lf 12416393353)) (node (lf 1466515) (lf 1080989262411497544) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 7305703374689027883040) (lf 1761367) (lf 1761367)) (lf 3522871)) (node (node (lf 855771900802187414) (lf 1008908580776837178) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 16845889723) (lf 882803943590625306) (lf 16845889723) (lf 16845889723)) (lf 13208400238163494748198) (lf 3309933)))) (node (node (node (node (lf 548871) (lf 3473791) (lf 548871) (lf 548871)) (node (lf 88521357631633) (lf 1135032460087623780) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570810909) (lf 846775147242684452) (lf 68723570810909) (lf 68723570810909)) (lf 7584178221)) (node (node (lf 756683911430455428) (lf 954870333990141982) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15503581351) (lf 9298113862040845713436) (lf 15503581351) (lf 15503581351)) (node (lf 12953575585) (lf 6936714436824497684488) (lf 12953575585) (lf 12953575585)) (lf 1693419988264583224)) (node (node (lf 10403111059) (lf 107214866546746) (lf 10403111059) (lf 10403111059)) (node (lf 855780697969049742) (lf 7822257251347178405932) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925339) (lf 87970459942926) (lf 1925339) (lf 1925339)) (lf 3178773)) (node (node (lf 2214830107) (lf 711654512695427100) (lf 2214830107) (lf 2214830107)) (node (lf 1515699) (lf 882803942382665736) (lf 1515699) (lf 1515699)) (node (lf 8389402653) (lf 7305793448880598712356) (lf 8389402653) (lf 8389402653)) (lf 3293509))) (node (node (node (lf 873787397950718084) (lf 117660831580246) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454609) (lf 1080947480969412632) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472885) (lf 12013928496) (lf 139101174472885) (lf 139101174472885)) (lf 1974449)) (node (node (lf 918828891648401540) (lf 107213658587176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879653541) (lf 1134992876326813724) (lf 11879653541) (lf 11879653541)) (node (lf 1630403) (lf 108860778528776) (lf 1630403) (lf 1630403)) (lf 1024117)) (node (node (lf 1237015) (lf 1135014321366990912) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 864786790799114286) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192777) (lf 107761669537806) (lf 62128917192777) (lf 62128917192777)) (lf 3326241)) (node (node (lf 103914654638235) (lf 1008893187614048286) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543157) (lf 882803942651101196) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 108864805060676) (lf 1843297) (lf 1843297)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 878307490654584856) (lf 13221601413) (lf 13221601413)) (node (lf 29139809902627) (lf 756690507358601244) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523358271) (lf 936857582130823238) (lf 8523358271) (lf 8523358271)) (lf 2023635)) (node (node (lf 927837191354318991) (lf 107213927022636) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 26941055082509) (lf 6862999535715749363752) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687899719) (lf 7231844329804901122060) (lf 56630687899719) (lf 56630687899719)) (lf 16980517057)) (node (node (lf 1677910025) (lf 1135023667417153620) (lf 1677910025) (lf 1677910025)) (node (lf 8855301943827497320616) (lf 9298194943326812946490) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14698586323) (lf 103364428267546) (lf 14698586323) (lf 14698586323)) (lf 3457327)) (node (node (lf 2080595991) (lf 1080958478233501740) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 846775145766289422) (lf 1531963) (lf 1531963)) (lf 1876069) (lf 3342687))) (node (node (node (lf 13355835527) (lf 107212853280796) (lf 13355835527) (lf 13355835527)) (node (lf 125906229436549) (lf 810733699665920028) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 7305550239107557474312) (lf 17114325151) (lf 17114325151)) (lf 7852564565)) (node (node (lf 114909770817677) (lf 1008913530592428078) (lf 114909770817677) (lf 114909770817677)) (node (lf 97318390243469) (lf 1080956277062434856) (lf 97318390243469) (lf 97318390243469)) (node (lf 1477224663142154248) (lf 7305793435686459179020) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 3178761)) (node (node (lf 10404098780955983101962) (lf 1135032463510175844) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 7852171301) (lf 1080980466855444564) (lf 7852171301) (lf 7852171301)) (node (lf 14430134471) (lf 7305757417884556427296) (lf 14430134471) (lf 14430134471)) (lf 3522875)) (node (node (lf 1318945) (lf 1080969473349779520) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 936847139119169562) (lf 35738222026805) (lf 35738222026805)) (lf 1108012517094375590) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 107212853870620) (lf 548899) (lf 548899)) (node (lf 106113677910169) (lf 1144046256412147824) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714816837451367415836) (lf 1112497970618089508) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8389533797)) (node (node (lf 106507) (lf 1035935127282958366) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 8412724189696705167388) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953559217) (lf 90169080578056) (lf 12953559217) (lf 12953559217)) (lf 8389615675)) (node (node (lf 5704458259) (lf 107214866939962) (lf 5704458259) (lf 5704458259)) (node (lf 62125695688749) (lf 9298023798844391161900) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758931085) (lf 7305649321597894688782) (lf 13758931085) (lf 13758931085)) (lf 3293461)) (node (node (lf 4093878299) (lf 864776900026302492) (lf 4093878299) (lf 4093878299)) (node (lf 2023609) (lf 1112503466297262088) (lf 2023609) (lf 2023609)) (node (lf 191323345518620) (lf 114360215797796) (lf 191323345518620) (lf 191323345518620)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 131951059927051) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624773776) (lf 8264852999531353325596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103915996946589) (lf 891816092325429308) (lf 103915996946589) (lf 103915996946589)) (lf 958547)) (node (node (lf 43433863667727) (lf 1080956277062393896) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653513) (lf 756691603649003550) (lf 11879653513) (lf 11879653513)) (node (lf 55531042054213) (lf 6493893502061884063756) (lf 55531042054213) (lf 55531042054213)) (lf 139105000128700)) (node (node (lf 5838725143) (lf 123158389325896) (lf 5838725143) (lf 5838725143)) (node (lf 97318524493969) (lf 9297996781644673400884) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513271053890756686) (lf 6936696432321592819738) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 3178789)) (node (node (lf 87971467575436) (lf 810740301567524904) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362543129) (lf 936825693676134412) (lf 4362543129) (lf 4362543129)) (lf 6510223393) (lf 3342675))) (node (node (node (lf 1543577607) (lf 1026927927625547800) (lf 1543577607) (lf 1543577607)) (node (lf 55528894341157) (lf 7822194192156302082076) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 13288529990) (lf 4228243487) (lf 4228243487)) (lf 1859795)) (node (node (lf 97316511015053) (lf 1026927928967725100) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288702989) (lf 9297969753449839362088) (lf 3288702989) (lf 3288702989)) (node (lf 98531217821735768159698950) (lf 6936714439023520940044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139654890127552)) (node (node (lf 31338296188937) (lf 117660831383638) (lf 31338296188937) (lf 31338296188937)) (node (lf 8855301943827363070096) (lf 1008911876090298432) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5704933445) (lf 7674737332057157451802) (lf 5704933445) (lf 5704933445)) (lf 3309873)) (node (node (lf 88521357615247) (lf 864790094165835828) (lf 88521357615247) (lf 88521357615247)) (node (lf 11585104750433446281242) (lf 12013649934) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 15369789637) (lf 3408231))) (node (node (node (lf 1122313) (lf 1026927927893983260) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 8264979100320919928860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222010401) (lf 6936669400828223897608) (lf 35738222010401) (lf 35738222010401)) (lf 16980549813)) (node (node (lf 114910844559497) (lf 1135014320159031342) (lf 114910844559497) (lf 114910844559497)) (node (lf 1433647) (lf 9298167911833444024360) (lf 1433647) (lf 1433647)) (node (lf 647179) (lf 114358605185036) (lf 647179) (lf 647179)) (lf 3326217)) (node (node (lf 102815008792731) (lf 131954482544752) (lf 102815008792731) (lf 102815008792731)) (node (lf 134702859460773) (lf 8855464099248444571744) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150809) (lf 107762877497376) (lf 14430150809) (lf 14430150809)) (lf 3326269)) (node (node (lf 35736342749209) (lf 1008922874427998292) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504365) (lf 16577151002) (lf 33539064504365) (lf 33539064504365)) (lf 16175112361) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 107213927612460) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 6641530511643681980440) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557187741) (lf 12013830180) (lf 106115557187741) (lf 106115557187741)) (lf 1639371844128374828)) (node (node (lf 1206980094170578948) (lf 1144021518340046878) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 89462576903014139050622984) (lf 9371954881531346681884) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12953460897) (lf 96766150443016) (lf 12953460897) (lf 12953460897)) (lf 16980599003)) (node (node (lf 5704687641) (lf 954870336271843392) (lf 5704687641) (lf 5704687641)) (node (lf 35737416605737) (lf 8855392013067104190508) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465167) (lf 7305703364793423233038) (lf 5436465167) (lf 5436465167)) (lf 3162395)) (node (node (lf 33537319477261) (lf 1026906486611935260) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564839) (lf 806222408020246540) (lf 1564839) (lf 1564839)) (node (lf 6510272543) (lf 107763951239216) (lf 6510272543) (lf 6510272543)) (lf 3490121))) (node (node (node (lf 4630618117) (lf 13087408248) (lf 4630618117) (lf 4630618117)) (node (lf 6644080675) (lf 9371657643955939688476) (lf 6644080675) (lf 6644080675)) (node (lf 7084401006900703232156) (lf 891820490371940420) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 111830139851395718072385586)) (node (node (lf 81605370723245044522893318) (lf 107213658980392) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15772016813) (lf 864777994706092062) (lf 15772016813) (lf 15772016813)) (node (lf 11953940559313576148996) (lf 6493947545257412608012) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 140204511772862)) (node (node (lf 14429659287) (lf 131954482479176) (lf 14429659287) (lf 14429659287)) (node (lf 97318390276241) (lf 8265096207105371308084) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008921229322190992) (lf 7231862351899992031258) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3309861)) (node (node (lf 1302559) (lf 1026913083681701928) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 9395658764) (lf 8120639513) (lf 8120639513)) (lf 15101206689) (lf 3195229))) (node (node (node (lf 2617368583) (lf 1144021517937393688) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 774704905868115996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 16577593424) (lf 12953575599) (lf 12953575599)) (lf 2007157)) (node (node (lf 114908697059465) (lf 107213927415852) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094009357) (lf 8264979106917989695528) (lf 4094009357) (lf 4094009357)) (node (lf 1035945575395639430) (lf 6936768482219049484300) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3162371)) (node (node (lf 10268893321) (lf 1035951072684589152) (lf 10268893321) (lf 10268893321)) (node (lf 417811) (lf 105561169920064) (lf 417811) (lf 417811)) (node (lf 958549) (lf 7231862355198526914592) (lf 958549) (lf 958549)) (lf 3473717)) (node (node (lf 87421577519247) (lf 1026919680751468596) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107355) (lf 806241100657721370) (lf 12685107355) (lf 12685107355)) (lf 15369543845) (lf 3178861))) (node (node (node (lf 9740205152082650513412) (lf 1144021518205829148) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154452519) (lf 864776895194464284) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238779568160) (lf 84671522357256) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 991351)) (node (node (lf 7674638247921714299016) (lf 954870335466537012) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1360121175480778766) (lf 6862999537914772619308) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1679555) (lf 7231817309306648477710) (lf 1679555) (lf 1679555)) (lf 3260685)) (node (node (lf 837756402579759250) (lf 702645114417414168) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1098979476296319140) (lf 9372081028500401651824) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123159665344664) (lf 6936768495413189017636) (lf 123159665344664) (lf 123159665344664)) (lf 3440961)) (node (node (lf 53330676293661) (lf 1144031962760986710) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860077) (lf 1112496870838009888) (lf 68723570860077) (lf 68723570860077)) (lf 16108011688) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 10625756967207516225564) (lf 1144037460319125600) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311917) (lf 10738393120) (lf 68723839311917) (lf 68723839311917)) (lf 1925347)) (node (node (lf 92919001391241) (lf 878304192522305566) (lf 92919001391241) (lf 92919001391241)) (node (lf 15503532199) (lf 1080949679992668188) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421857) (lf 7305631303900850290696) (lf 106115691421857) (lf 106115691421857)) (lf 2023655)) (node (node (lf 188435) (lf 1135014320561684532) (lf 188435) (lf 188435)) (node (lf 105015240155279) (lf 9297969755648862617644) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925327) (lf 7231844330904412749838) (lf 1925327) (lf 1925327)) (lf 3244303)) (node (node (lf 1286173) (lf 1080947483117223960) (lf 1286173) (lf 1286173)) (node (lf 516135) (lf 806234502379896840) (lf 516135) (lf 516135)) (node (lf 16846119067) (lf 7231970443788607258660) (lf 16846119067) (lf 16846119067)) (lf 3195205))) (node (node (node (lf 1335443) (lf 107215269789760) (lf 1335443) (lf 1335443)) (node (lf 106113677861009) (lf 783709902878392344) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100906021021) (lf 936847140595564592) (lf 139100906021021) (lf 139100906021021)) (lf 7583965233)) (node (node (lf 95118293049477) (lf 864783491727163403) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879653543) (lf 1080949680529866780) (lf 11879653543) (lf 11879653543)) (node (lf 680003) (lf 7674728314962298044424) (lf 680003) (lf 680003)) (lf 9372081034554964132026)) (node (node (lf 10182981059645284696068) (lf 1080969471201927232) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 11216124826914795126824) (lf 9372080991117006307372) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14027448463) (lf 103363622961166) (lf 14027448463) (lf 14027448463)) (lf 3178785)) (node (node (lf 499741) (lf 774706006990356510) (lf 499741) (lf 499741)) (node (lf 2023575) (lf 1112477078286237708) (lf 2023575) (lf 2023575)) (node (lf 1576329145255378974) (lf 107764756545596) (lf 1576329145255378974) (lf 1576329145255378974)) (lf 3342667))) (node (node (node (lf 11074084997) (lf 878296495538143256) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 7084306414808068325404) (lf 1368227) (lf 1368227)) (node (lf 4362592315) (lf 16577495108) (lf 4362592315) (lf 4362592315)) (lf 2007219)) (node (node (lf 783713206245908614) (lf 878304193461829676) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128655344124066) (lf 774711499716657192) (lf 128655344124066) (lf 128655344124066)) (node (lf 1026937276495052932) (lf 6051252709085342334988) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 17114734785)) (node (node (lf 7895918115861830975622) (lf 1026937276360065108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030800529) (lf 1135009369000837178) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728595) (lf 7674638252865355120666) (lf 1728595) (lf 1728595)) (lf 3522857)) (node (node (lf 2214846479) (lf 954857688666898476) (lf 2214846479) (lf 2214846479)) (node (lf 12953526425) (lf 806232303759261710) (lf 12953526425) (lf 12953526425)) (lf 15504023779) (lf 3162463))) (node (node (node (lf 11208302727) (lf 878300893853155356) (lf 11208302727) (lf 11208302727)) (node (lf 125905692598437) (lf 7895990175650529263644) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 6051171642093026263048) (lf 17114325179) (lf 17114325179)) (lf 8389566565)) (node (node (lf 97316510998665) (lf 878307492130979886) (lf 97316510998665) (lf 97316510998665)) (node (lf 11611185293) (lf 864783495485456424) (lf 11611185293) (lf 11611185293)) (node (lf 44535120437257) (lf 7231970430594467725324) (lf 44535120437257) (lf 44535120437257)) (lf 3514795)) (node (node (lf 828750302635278472) (lf 1144037463741677664) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482805) (lf 131949449314376) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 7674638256163890004000) (lf 5839151175) (lf 5839151175)) (lf 3359035)) (node (node (lf 855771900802187406) (lf 102264246042682) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 16845856923) (lf 882790197346467866) (lf 16845856923) (lf 16845856923)) (lf 1612353544697462822) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 3539327) (lf 286731) (lf 286731)) (node (lf 106113677910173) (lf 1080990364070707302) (lf 106113677910173) (lf 106113677910173)) (node (lf 95507501207548606221221916) (lf 882803944261713956) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8389484645)) (node (node (lf 756688309476966532) (lf 963877533244899358) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15503515783) (lf 9371900838335818137628) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171361) (lf 7231862342004387381256) (lf 106115557171361) (lf 106115557171361)) (lf 206716307161144)) (node (node (lf 14161240211) (lf 954870335869190202) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 9297996777246626889772) (lf 1450033) (lf 1450033)) (node (lf 1053962173398220994) (lf 6493992582353198022670) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 3195157)) (node (node (lf 1946378253) (lf 756690508969213980) (lf 1946378253) (lf 1946378253)) (node (lf 1564857) (lf 891811141637423112) (lf 1564857) (lf 1564857)) (node (lf 8389304349) (lf 107763145932836) (lf 8389304349) (lf 8389304349)) (lf 3342661))) (node (node (node (lf 1089541) (lf 123158389719136) (lf 1089541) (lf 1089541)) (node (lf 7084274890716363292816) (lf 6420178592157042720796) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557073053) (lf 11812134960) (lf 106115557073053) (lf 106115557073053)) (lf 16174948529)) (node (node (lf 918828892453732493) (lf 954870334661230632) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524453) (lf 9372080982320913285148) (lf 12416524453) (lf 12416524453)) (node (lf 1728707) (lf 114358336749576) (lf 1728707) (lf 1728707)) (lf 1024061)) (node (node (lf 2080579607) (lf 1144021520621748288) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783085) (lf 1008901980485648430) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716473473078771784) (lf 7674737325460087685134) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 3391779)) (node (node (lf 103914386186381) (lf 1080950781652107294) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825639465) (lf 1112496869495832588) (lf 3825639465) (lf 3825639465)) (node (lf 794705) (lf 114362363281476) (lf 794705) (lf 794705)) (lf 3260753))) (node (node (node (lf 13221798021) (lf 107212584845336) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 9297915703657241051164) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341807) (lf 1112503470458011718) (lf 4228341807) (lf 4228341807)) (lf 2056419)) (node (node (lf 927837191354310790) (lf 954870334929666092) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288703013) (lf 7084360464600666636328) (lf 3288703013) (lf 3288703013)) (node (lf 98531217821735768226848834) (lf 7305631306099873546252) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16980385985)) (node (node (lf 2214797321) (lf 1144030866671910996) (lf 2214797321) (lf 2214797321)) (node (lf 8855234388183685070992) (lf 9298239979323086733370) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698602707) (lf 7305793443383040573466) (lf 14698602707) (lf 14698602707)) (lf 3178801)) (node (node (lf 34636696870927) (lf 94567664648236) (lf 34636696870927) (lf 34636696870927)) (node (lf 11584834534455804051482) (lf 882803942785318926) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6778806341) (lf 3514795))) (node (node (node (lf 13355901063) (lf 954870333855924252) (lf 13355901063) (lf 13355901063)) (node (lf 6641602578041397330052) (lf 8264952078723155656732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 7674485120582419595272) (lf 1581121) (lf 1581121)) (lf 7852564533)) (node (node (lf 114910844559501) (lf 1035935128356700206) (lf 114910844559501) (lf 114910844559501)) (node (lf 103915728511117) (lf 1134999473396187176) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477224663142137864) (lf 107761535320076) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3211529)) (node (node (lf 10404224882845128286218) (lf 1144039662764933220) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 93091568025198314593337380) (lf 9298239993616737894484) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430036119) (lf 103364830920736) (lf 14430036119) (lf 14430036119)) (lf 3195197)) (node (node (lf 18144022470681) (lf 123154966773832) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026797) (lf 936833392875012122) (lf 35738222026797) (lf 35738222026797)) (lf 16175128805) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212988088350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 138548129792120) (lf 123705863954585) (lf 123705863954585)) (node (lf 95509714830349899516968988) (lf 936847139790258212) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 7584129069)) (node (node (lf 122891) (lf 1080971123556745246) (lf 122891) (lf 122891)) (node (lf 26940786647049) (lf 8855446047466539712540) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953559201) (lf 7231916385199915925512) (lf 12953559201) (lf 12953559201)) (lf 8523833403)) (node (node (lf 5704687635) (lf 1135014320964337722) (lf 5704687635) (lf 5704687635)) (node (lf 35737416622121) (lf 1080958476085690412) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 7674584203072756809742) (lf 1695823) (lf 1695823)) (lf 3326229)) (node (node (lf 2214830093) (lf 85771571232796) (lf 2214830093) (lf 2214830093)) (node (lf 1564851) (lf 9127223304) (lf 1564851) (lf 1564851)) (node (lf 191323345420316) (lf 103365904662576) (lf 191323345420316) (lf 191323345420316)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 131951059927107) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624741008) (lf 8412426952121298173980) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100905971885) (lf 1112497972228702268) (lf 139100905971885) (lf 139100905971885)) (lf 1007715)) (node (node (lf 9961593097067773902854) (lf 1080971124227833896) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416524425) (lf 9297915704756752678942) (lf 12416524425) (lf 12416524425)) (node (lf 55530236715013) (lf 7231763265011608305676) (lf 55530236715013) (lf 55530236715013)) (lf 2089087)) (node (node (lf 84023517438318590189256710) (lf 125357412614216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849705) (lf 864790089333997620) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709085556881) (lf 7231844337501482516506) (lf 123709085556881) (lf 123709085556881)) (lf 3195173)) (node (node (lf 103364831715482) (lf 837761899331797032) (lf 103364831715482) (lf 103364831715482)) (node (lf 8120705081) (lf 936847138179645452) (lf 8120705081) (lf 8120705081)) (lf 1843409) (lf 3359063))) (node (node (node (lf 2617319431) (lf 1080971123154092056) (lf 2617319431) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 8264916049926136627228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 13959299123) (lf 8523341871) (lf 8523341871)) (lf 1859763)) (node (node (lf 114908697059469) (lf 1080958476085649452) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538124849165) (lf 9371756729744811786280) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575865442498) (lf 7231862344203410636812) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 139654889996480)) (node (node (lf 10330428900450345598984) (lf 1135024766928781398) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 434227) (lf 1026926274868215872) (lf 434227) (lf 434227)) (node (lf 696403) (lf 108861986488346) (lf 696403) (lf 696403)) (lf 3375413)) (node (node (lf 105014166282395) (lf 98965710766132) (lf 105014166282395) (lf 105014166282395)) (node (lf 11585104751532957909018) (lf 16577052686) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15369789605) (lf 3424615))) (node (node (node (lf 40134926082057) (lf 1080971123422527516) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 8412553052910864777244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221944865) (lf 7231817306008113594376) (lf 35738221944865) (lf 35738221944865)) (lf 16443547861)) (node (node (lf 114910844690577) (lf 878304193998700596) (lf 114910844690577) (lf 114910844690577)) (node (lf 26941189316623) (lf 1134999473396580392) (lf 26941189316623) (lf 26941189316623)) (node (lf 876611) (lf 6051225688587089690638) (lf 876611) (lf 876611)) (lf 3178765)) (node (node (lf 120407194837147) (lf 1135039060579942512) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 1080987063925211232) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15101255833) (lf 7674737335355692335136) (lf 15101255833) (lf 15101255833)) (lf 3350935)) (node (node (lf 53328528793625) (lf 1135023663994601556) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504349) (lf 806234503990509600) (lf 33539064504349) (lf 33539064504349)) (lf 16108011748) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 107214061830190) (lf 1597573) (lf 1597573)) (node (lf 106113677893785) (lf 6862891440528599253016) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665325) (lf 846775148047990832) (lf 103916399665325) (lf 103916399665325)) (lf 1639378441600843820)) (node (node (lf 1206988890263601156) (lf 878296496611885096) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 10920724719606218145828) (lf 8855464061865049227292) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7121298999747529801888) (lf 7231970428395444469768) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16980598971)) (node (node (lf 5704687645) (lf 963877535526600768) (lf 5704687645) (lf 5704687645)) (node (lf 62125695672361) (lf 954857687056285740) (lf 62125695672361) (lf 62125695672361)) (node (lf 647239) (lf 7674638246268285353998) (lf 647239) (lf 647239)) (lf 3195163)) (node (node (lf 2214830093) (lf 1080949682140479516) (lf 2214830093) (lf 2214830093)) (node (lf 1564823) (lf 806229005090111500) (lf 1564823) (lf 1564823)) (node (lf 8523620383) (lf 7674737344151785357360) (lf 8523620383) (lf 8523620383)) (lf 3539273))) (node (node (node (lf 303109) (lf 138551552508028) (lf 303109) (lf 303109)) (node (lf 10699552943005363372067) (lf 6346436651858344083484) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9298023808194401697964) (lf 1112497972765573188) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 2023669)) (node (node (lf 87420906365063) (lf 1135014319756378152) (lf 87420906365063) (lf 87420906365063)) (node (lf 102266259734690) (lf 1080950779504295966) (lf 102266259734690) (lf 102266259734690)) (node (lf 11953940565910645915652) (lf 6936669403027247153164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 17114833137)) (node (node (lf 14429642899) (lf 13087211592) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833321) (lf 8855446060660679245876) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118928) (lf 7305649328194964455450) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326245)) (node (node (lf 18144022454287) (lf 92368641392680) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526453) (lf 12013633548) (lf 12953526453) (lf 12953526453)) (lf 1859683) (lf 3244381))) (node (node (node (lf 4764852231) (lf 878288799225069596) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044227608580) (lf 9297933718055750565916) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 7305541231908302716936) (lf 12953575583) (lf 12953575583)) (lf 8389599349)) (node (node (lf 97317584773263) (lf 1135014320024813612) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879686309) (lf 837761897721184296) (lf 11879686309) (lf 11879686309)) (node (lf 8486466157489704943750) (lf 7231916387398939181068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3195139)) (node (node (lf 101715631349897) (lf 1080987063388209219) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482931) (lf 1135012667535720512) (lf 1482931) (lf 1482931)) (node (lf 14295916741) (lf 7674584212968361459744) (lf 14295916741) (lf 14295916741)) (lf 3359031)) (node (node (lf 105014032031887) (lf 1080962876280012852) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845873339) (lf 1112485875318915098) (lf 16845873339) (lf 16845873339)) (lf 1099004218327990436) (lf 3195245))) (node (node (node (lf 79791760605869319544422404) (lf 878294296917508126) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6912548903) (lf 8412580074508629049372) (lf 6912548903) (lf 6912548903)) (node (lf 11806208975238779502624) (lf 6051252706886319079432) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1040503)) (node (node (lf 7674638256168252850316) (lf 1008913530995081268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702695) (lf 7084360466799689891884) (lf 11879702695) (lf 11879702695)) (node (lf 1794253) (lf 7305604285601620901902) (lf 1794253) (lf 1794253)) (lf 3293453)) (node (node (lf 981871590655615122) (lf 810731505474502680) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1098981675319574692) (lf 1144052852273938552) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14363033752) (lf 7231916400593078714404) (lf 14363033752) (lf 14363033752)) (lf 3473729)) (node (node (lf 53330676293657) (lf 1035951069262037088) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860061) (lf 891811143248035872) (lf 68723570860061) (lf 68723570860061)) (lf 16107995304) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p31267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad205ac0b50332333a27ac04b1d85104e258865a816b0b4c2798eb709ea104c667851b19563b1c23b8771016a36c428985170e523744103477189e634bc708861f1a2a1f8c3f3877106d6105a209c4f51956146c66784771d5a03a476382f50a46104a636c14900f11f7e1738e1a882713cc636861f0fbe1f8c40187e70ea21dc41958413052e0f3468a82e71d93090c15f4ec788ee13cc7634ead88ee13cc30f87df0fc6200c3f387510ee20cac20b829306ce0dac7644d09829e01e2667ccab0a4634223f2c24304dd13d666782d309ea13cc30f87e50f961bfc0508cf2998306ac66080aa8edf200c3b74e8595c20fb456a4e6d878e127a72dc5951ba316b429e4cc189fe05fa655ccab1982034c28d8db10a2616f428b8e6c9983330467482d500723a12660ccab1cb637440ea81950346330272dc2d3195637440de81d509ea13cc6798d571cb6187a6e8ccab05a63742746c4f509e63a346794dd18a2e3abc7568cac995736a465581991af132ae6bc8cab037a3742754c01b0305374623b82d31d5132ae6bc84770a3632ac6e84ec786521d4475bc8031d6d32ae1698cab0a2e13cc763861e9d9b14341634dd19b52333c1698dd108ee3b340de8ea99d52200c39485b1040d3b36169851709e63aa4401875106520bd406780630c3e0b4c27a87e50f961bfc0508ead18bd38461738e109d97154c2cb4ec99b223b060258ebb84863aea655c5171d6a13cc65580d70c3e033476087de9d8f1f7c3f188030fce1d443b883290656104c17a8297079a033406780d70046364417382be999f068c0cc8cce9d571f9c3b84dd189ea3aac6e88cce8e031ddc3804ec58046032a72fc4f51cbd3b0e17380b08e571f9c3954ec190060bd43a883289d370b1c74d82c29d7f200c3de4ead9d5a33ca75ec7e31bf6165275dc2e704dd3ae606680cf00c6040a75bc7df0c3d3ad603180d101913ace0d085949d6312ac28a804d0bba1312757c06301b20322756c0311d093aae2798d6d05a6187a754c7df09e6187a753c031013d3a162798e849d4b1404184824705813a8e121802c9d4300c403e4e9f892e1b5a74ec18b1cfe042472c47238fce1c8a74dc24305e53a6612182c69d2f01240474e958d621acc32d4e9380d2136a748c2e51d1f090c1394e5b8fba1f9440087cb0e3a1bfc72d4e859d0a027a746c6af05ba06a430f8dd19ba20282745ce790f851236246849b07513a2627e8e8786ca0d8c0164e859ba2187a741c29704ad1d563e587549d031f142c94e55807a395273fc0950072065c04e4e7d83b2076c1d44db384fe36ca73dc0390146374430e4e798f961f9273bc515016139d602784c69ce701242634e718d261ae633f86b89cdf0d7c1e1837a9cdb18ac2a047a78f4e13e2735c7870f5539a601e809f0a62390638087770f651bc63f886f0900f39044034e6790061f7a1e9c35902d60f4a732c35907a5398e40488069cc307440b64e5f821205b272ece53013d396e04e800302d91e1e40187869cb305b472bcdd50ded395604e84bb1ca71c043bb878e9ca31a046d9475b8ff21d6a3b3c8090ecd393e0b0808a9c9b058411941e78cfa0ec40f34e4b8cea0df2724c27d1c6d391e6678ccd09c23342722c1911a6d390e1af842d077e19d41bd4e4190121fca71bc3bb0cfa38da71fce3505451d163f587449c7b1df43fbc7f90fed38ee0ab8e398dce1ff21bfc35f06fd38de151868d1c6b1d143f587fa9c670d7c1df837a9c630eec33e83570cca093c0f3c68d06de1d643fa41e383c60e7c0f34e2f832232ea3f6c2030df21e0640187288dd31ba43c047d98fd61f62375c6eb0fda18f23acc8050eb11d7e375875f071538b63be87438ff21d0a3e9c8090fa51fa63f587e89c571a6432d4e298cf20df2713c161011d1c6e2708b8e8dcf1b9c38d4e2586c21a14352865a9c3b1a042e08e1c86f30d7c1bc437d86be0df2711c44f1c431a541e8c35907a10946128829e9c3f1f4c40487408f6f20243db4e1d899a179270dc24305810a4612082908e271f9c389437786be0dda70cca47159e0fdc56c4e178ce61ad270ac4491bc312041c58de10ef1384e02680aa9c23012c6e744998932122c1d44e0f8fc21e263f887889b8f01346e344db895a136a706c04d0a2a02b2705c2ed01591d363f5874c9c1300ec166809f1c0f0c9c37c88030ea1381606480cb011a022c0a184691c070f246e546e3813e1bec37187890979380608e84169bff16546fec6fd1bf71f9c3e04df98946174402184bc9bef1e3439ec7cb0e7937d61ed81d702f937ce293853e8e7300ec39c809f812a027a6f8c0ef1bd537be021829709c637b602c807c8173025c05c4deb85c6373a6f4c3030195379e011801d1bcb0ad4046479190021e426f1c38b0eae3786404875e9bbf0aac0464ddd829e080a6edc05f01713766158808c9baf1bdc381c8010e0505660ac83a89bab200438e4dd38e3e200c3824dd18fca1f2c37f4dcf8a2602b239cc25b0df615163f887388a87150c27d85449b9b111c1ac83ef07a1372e34382870751372623386a507d1371e28a84c49b8b112c0fc84809b871a146e0c28d0bd936fe1d883b7167136f62b8813d0b0536ee052821d037536e619e80a505e536de1d6835704aa10041b742b385660a9c1d44db5875a0fb423d4db38b82178a345c67d0d15) (ReplayFast.packedGroup 6 0x1f641c54fa9819201ac1d44fa784920b127d2c1091f471c1438f87a082bf157c2b0865a82b3057c0ac4fa18e0202727cfc4631df53e7637c809c9f37156c25d4f819f023e4a7ccc04b05da02a2044c2b101113e5e034808a9f2b16ec2c14f93821206440b64f918e0602da7c7c7230e1202da7c6c62505260d4a7c5c6770ac508fe2e7823e9f1319dc2ef4f878a923e1630785969f07156c02086130c22165c3f385489f031c742a44f7f8caa177a7bec7310f093dee26284c30abe19dc2ea865a9ef30bd405c4f7780d200b27bac11100593dce2ba84d89d5b042404b817105ea02e4382871f002e3d0c11c8eac82e30b041618239079a1b8439081709ee3182c2cb4e5b8472396a7b7cf3709793db6084816c9ed7138c25d4f6982c202427b0c04b1ec108d62dd82349ecf1eec2c94f6581d63d727b1c55309853d8617380a89ebf1cc43ee4e138a2a384a7aec2e31c193d6e2dd85809eb3154c7abc1a50b2d1da63b4877a9eab17842b284d49ea7141418180cc9ea30bd40674f4f85ea3ce23b6c76d101d159e00e82c08a93156c25f410b8aae159c08585489e9b1ccc3824f4b80d202327a4c72f10153d1e2a985929e8b37540b880130e613d0e08481709e7f00c404e4f2780a602da78dc2d51d4d3a8e16a8dbc9d3b014c73dc1d1016d398602980b89cb3141c1604e558a5201b40674e058df236f601c809e9b6b0ac4047423f847e0e2a6d9c1d10f42202600480b6900b14a403680c89007014c37b87030171200603484ad1d451fe60318e048fe3025472a47eb81323a723e8c0951cf51b8e01e86e28f9f1a246de47cb807239623e3c5191e35079e33281e68f6b0b7c79f47a589463c9a3d1c5b71da91e8604c8e608f071a046d945e58d0217922f3c6810bcd178e34085e28977128c25d44bf894612fa25cc4a3097112f625184bc87af0d641eb43cf86b20f3a347c67d0d1d1a3633e868c8ad71a0c2b544d5894a13521eac35907a905ce04c817282e302640b8416f813205ba267c4a5099d134e25284d282db02640b640bb812e02ea1b7c35706dd02f604b80bc816f025c05b44d1894a13423bbc4471b69027604a809c8143025405040a3812a028a38cc7830e311db63c1876c8e8f1e0c3a3472f8ff21cba372c7770dc91dd63bb87748e7f1ddc39f47258eee1c9238bc7770e2d1c2e3bb870a8e67200c39940179006005a39bc8030e6d1e763e7879c847f1fac11f479b8fd61f423cac7eb0f3518f6402863c8dbf201436f4769900a1da23a4c8090e911dce3e58772826f1fc409b46e18fe21b823b1c7f10f291cc640087308dbb200436e476190021f1a2a4c7b50a9113e63d284f88e671e8c27c47318f4213e21c5c76307151cbe3b0838a847f1cc411f47198e6608fa36fc72f047d04de38c8136802f1b7c00b46e58dca005a370c6e1002d1b7636e80169bb7148404b8dda9ce712ac7394f4188ae39c273ac4ab1ce9137e25684de89af12b426b46bd8d0a1af2261c4ab098504461b2811086f70d7c1bd4dc18d0e37022f6c6870bd936de3378db689bb12b426e44d9895a13622e5c4b10b95130625584c0899312ac26444c78956131a262c4ab098915c634485709b8f12ac6e34f3f81be0c0c0ea80cd0a0e386a79ec0df1e7701b42948de89cb302540c781091cb2028a79cc2df1c353cde3c386ee9e6b0b7c1394f338c5a1b62798c2ad04e53a8e0238ea29e5f06f40634f2d8baa176432d4f2b85be0c0c12182bf1c36141c30483e90199093612681209e5303c478c4f27807a0b6c2e886e29e4b1a7c1624231812e1bbc382807b016e05240de82309e47019403383a89e431aa42e686229e3f0e2c3b087f90e960bea70fce1f053d383e707861c9e3b011405546f58eee1bd278dc4e50a653c660b08093856a0246048801901253c5e35785949e2b01647504279855e0ea2138c279003a09c2789c6710d693c460ee83a88fc7147c3f14f0f856e0ea2775c7f30d151d961c587830ec91c7e401871e9ba3181c6e847bd84161e063c087bc8f833bac3e04e038b0617fc70185f69e1b17fc2fe85c70bd93c2e2558511098534d669a8ccb031a32fa69ac19f032634d2784c6ef0df3200c37c4f078956013c2624f05829e01ea6e4c3611b913c0e02084f10ab6165c25d87e78f821f9c3c54f018d5e187a77fc5bd0a853bf618583a887d30d8423283e8997706840d481951975230e44f88cb062e230a3f7c4f30d5e1fba77dc36107d13be623b83289def182432d40b58a3e02d277ac2e71de7090c16247d78ff21f5a778c54b0cb53af60a481208fdf3af430f463d8fde18f2777c02304e53bb63688a5a816b02d46d44eeb8fce1bca774c5931dcf3afc3d5470f90061c3a772c62b0a2214ea771c39f093d3b8637e872b04153b7e01c803318bd3b7609487118fe21c4238ec71d10021e123dcc7f90f713b6e12182749db312c4303850e9daf1824303865a9dab18ac29d420184023b4e38e88010e4d3b4603180d101953b3e031804501a20232396c7770e5902d635780b49d8f11dc1034e8d891a1b6a72dc3cd058d32ae255804909891f8e28d8db0816b32ac05a85231a4902d616980b51d1a3b1c07685130a2e13cc30f87e30fce1f040d38e5a9d8f32ac761c51b0a4634ba75bc55b0b2d3ab61e682c49ba309241634ccf879a0b0a3b8c6430c9e)) (q (ReplayFast.packedGroup 6 0x373a25dc03709ce12ea75aced11d6a431a897c5110981410e3b087030b623fa40e38051208544b612183dd0589134e02c84d2a2570b5404f51298b6e150a893c6430ac544962db8582a24716dc29e51218a2603a429e511f833e3e862ca8fa10f89447607b8542a2371954321911b0a22158a88dc6550c86171c26285629bfb37f405051198a263c727edc0711fb53fde0378ff6a22f14542615115810e0f240b351139b661bda888c5250ae1132602684c8a21f014c28e9075a0ea01ea886c7cf0af5015e02b875ea2170a7c884ce350d19441e76d82f2a20b1ebc298510386720b02880c06d0a52136287fc4e70a613ff600c8ffca0e318bc2ff4b158a421342584c04b05ce02b2583c2d701452bfe331868c95fb014c838807c8eff1dfc58a8b0707da2c3a3bfc77f16120fe457f477f87e6101457e474d8e9a1dfa87ec03d013d43ee28e80b89b67375438185231b6538e639187ae82af38e40ab4df7897a37dc12f50f980a6017c62f50f7827e00b287ac243008e09d2879c67b06f935f616e82db1af938b6224831704fa38b270ac31704fa3852878c51d017502f602f85210179335616a82cf05a6335281dc665207543be01e8e5d097543b628c8532a1d7014c03e50e98a1a13fc058801d05891b8e25186e2a1cf167429850e59f463f52871cf23011d43863138534a1bf182c3984f9180a63e4437b50dd8c3a173426350db808a039404550d9834a42e46fecdfd0b25435e85f84e121ab1eac3c38f9aa1a7146c39950d18a3a3c9a867c05f09a543360c582d5014142f60cf82030e521c9c37c8703217a0272865c5130a7d05060a081390115432601e9076a18f022c0468285203d134602f84d0a18b1abc2cb50c38fce165a3bac7750f891c9639287c4a183390429a50bf89c2418a85ec001016d42ee28084ff07ba060c01382c4a17300e40d2809ca16f016426850b5807a02727c3c4a3007a156c0d2809d0dee1bec37e87310f1237ec7c34e5f829e062408481230e1a1c0c6ea8e5e9c5b0ecc71650b387ba060a858c6610d1542be03b8e369c5b0a8c71684808d3b04bc0fb81568d371a6c34e850ea15b084c06181e8a157115c35c50a989c214c2853c6971cc9429622d8efaa14701b429480caa14301a426c8577011538e671c868ca13f113423e509d889611f284dc5111955426621c8e6e87d305d41f45097889642561db868d212738f423e457d8b7615f2848c4f30f5a14ca847c6270f8d423628e853320ce02e2845c0ef015d422629284c1098617bc00c84daa10f03ac0574f31809e090c2ee8f30a10b00ec16d809ea10716bc2984f2b8f6a3caa3b1c7630f8d420623686bca0ff16bc2c94e0b8096382a3aec7450eb941f63468e3d08f541ee0198f04a0f300c483bc19f013941d68308530a0e7058c0ad83a8a0e33e44376506f89f237ec2c8506d8dc21bea835c49d06a941a67c887a8a0cf1c2c3d950658e621ea2831c5b50a61418637a87b28ec71d8c3d6505f9c82027a82ec3270176416e381874ea0b31d5419550578a46071c05d50558e064122829c021011d411633c90449bdf138c01b8deea0a31a7c77d504d81aa0b8c826504f8dea01f2826c303015a032c2808023058137be6f785d11edd3d7e7af861ca097010c2e884bea093017c29080b6a08f15bc26c504584d60de275aceb508d23b42821c5a52083159426c503f814a0b0281ec50b1de91fe6294806909b61fe426c5023808a408a81dc3b10d1940e62ad8f9b206f1e2c6fd900ca06b059477e5033a066048a79bc04100b2138c79b5033801201ea818c6250bfd3cde7828f371f3701047cd49ff93de27e426689fea05f18240af502d838e16c47fc502b8986154c814d00d1fd21c2c3e24e5f80a6397a813c5dd04e9045e08b825ca04b013428a902381ce0b8c05650218ab64032805c06320153c3e1548f0ea03f05940ae83a8a03b018c045808d02ca05741548efd0752077c063501ba00a16c46ea8f66a0331c5c3e25017896a248a80ac175058d404e04e86f71baa40460849004a01f06f40678efd86123bf26efc04700c6036c6ef500d8b62164a805c0db1bd14026131802ca00f177473a5005838205b2126c24d0db9400e28f84d29e23077c7884fff81163ffc0475001833e027437b87031fdd3e3e0df8f8f02d93ffe15a80fe9ffb008c13a4ffb8ebe1d041514ff99fd2080c39587089fef01c41d44ff58dee3fce3818fe98a463fa272fc1bf1cbe02da7f8c10902453fbe02f85211fd13fb605b8dd701393fae7f5809c9e6b090c79a4feb8dee1c0c7f4c1c7016d3f9e0a7897c9fcb014c03d4fe38df239fa7f0c2c1058a0a14231830c9fbf011407280aa9ca7394c2a44fdd8e261bf27edc5eb09b93f66166809e9faf09242e54fd19fa2376a044c04701113f5629181d101753f4e72984bc9fa31c1437c809e9f9f19ec1bc4fcd8cf20dfa7e5c109031e1e827e4c027020a09bc1b381269f7f138c7df4e7b8a4639ea7e3c5231cc1091612285e90b953f1601382729f730b3414b8fb91e293a867538f091d411fc625187f09f8707540674fc18b0a196a7dfc4a50fe13ef60c78f6c9f770b346f78fb99e123a9a3f8c1a50ab61fc27dbc55b02453e5e0248f969f6b16ec36d4fb38b763ec636d8faf8db23eb634c86bc9f57032c10680ce8fb3119c35286bc8717) (ReplayFast.packedGroup 6 0x14c019840f1c9e02bc0588c4301da012c2518c0318361b740a782970dda01e2207c19d22ae2e5c0198053046230ac04b835d06b20d5c0c387e1094613c4621804d1c1a3c2c0768553180604a472f814f0e2a1c343898bf10ee61c0c37981af017201e461c83170622103a118c19d012e08c462b915701de144c5cb8dcf1c1a02bc029802f1886128c3f04231846200cc01f8041172e306c62180e71bcb14547054231846201440298b9701ce01146f24231833a025c1ae835b04622e5c07380451c1a02a462181871e0b128c36e870d1d570d741ab855b025108c60ce80970462061c3f084a31886013470680eb1806151438887bf222e154c2da85928fc30d741ad86dd0dc21c3439087e0846314740ce809706ba0d6c7278c430946139c36e80170dda1ea478290ff180616b407582309c9f013473b47e186b2061c2a28c03035647fa2a2c35d06ae053c090419d833a30ac1718bbd05be306c0d2819d18560b8c5de82c90076028c37f8773059241b41708c38833b06741738c1b007e151239dc6af06b20d5c20a87730f86165a2a2c19d05ce306c16482e91872393c5cb914706b60d5c12e86af0a8a1f8439d8eab06b20d5c31184150c4e061c88c8c56a28f17342e88c431d0714546554e4f812e0d741ad8053006a393c39a85450dba1f8425184f71886371c2e686af0c4106761648bbd033a2e5c74186ff1d4d3a0e01882c90e7a1dcc7278c1b05ca41b461c4e4f86b60d5c741419d977a0b241ae835b06ae067461c82e5183600ec7ec8e4f0dfe1bec628873d0e2201a412e82570b9a17441498c4300923a5c2638149024f154c093419d8592067437f8dbc833b0b240ce8c510072393a836c35906ae06a435784149c9f017c252809706ba0d6c8a3419d8592393c39e835b06ae01a40ce8c430092023c14982b1183600ec12b4e4f86ba0d5c0a480390346466a0cec06905921dcc0ce8c030e7a393c62b851d06ba0d641ad8357007a027c37d86f90e221eac8368c1b04ba095c0d18129081e12d41918532a0db011c8c84e4f8592480460d804705ca30e48368c5100d2480c621803d22561bfc3b9819d180603cc727419d86b20d5c0ce91fca40701a429284d9008e3c2c84d82670aea3a5a836c097094a017c01c835d06b641b4895520180760d6c1ab809f0dfe1cf412e85cd2136174462151ff9e862fc28fec477081d47ee28c84e509a540e60cd90389beb06b46fa51f985c20f6418082bea3ef16c486c51f58f8a1c0485c51f3837626428f8d01f011d47be16a91791c8246528f6c06301b2393a8f5c1db1e1d47a60248de4a3cf149426c4e399c7240428f2c7f70ed5478e01582c0a3c313846fc511981d244628efc04505c6039c05451dd82fe141406451db8eda16a2841c51b2105418e28d9062a067014c7f44413895e104a808c18920213a062da84e7006e156c0a7819b1d021bd438b90329fe306247f851d98a4a14fa817cebf0b253b66255850f1db240ba826c5dd2099475e252851f0e6147562e684c0a3a7154c86c51058b26146c6fd9104a3a3148c8214a19829e28628e7c0490985473603e83190a65134627184d08e17071c29185b10e15472e29180b6a09f413c3c74ff98c5e150a69ac1c71ff11db6229869707a21db435c4cbb997634d28e4c67b1cdd39461418e50a38f19848e2c3bb0d19470e205825506dd47061de8afea37f0eec34751bd828607aa8ddc7671c4146e63b38756a36f0ecc8dac66520f946ce03b82a2a363197c34651af84fa0a7a8d6c66506dd46ae33a8378a35304e40f051a7855609ca8d2ce631ce1468e34a8e649f233e4479f51a19cc61ae27ead0671fa9425632f9094a28f41b404f4e57a28e395c050519f878219e4134837c9c6719ec719519d8de201e28cdc1211fba028a8ccc82f005933060ea81ab198202ac01084fb0191431e23490c6828302340a08f0ea2af03a48ab5197851a0c32385c70b0b4946560cf80a0a3270114072914aa3230ac4713518f85963be28c6c047056205840478f5b0b0601948c5c54b0ae13f6601d8fd8a3130a942f5829084e30b941385187852e0b341954057852e0c9a02ac05500ad4616036802ca3070dc4157826e9f4b3e9474ec5231d394606076917f85d202ba8bbc04b22ed45f617480b0a2f70744382871f1f2545e62da8534a2ef0bc405851758e5a37760cd8ddca2e70f2415c515980b213948ac51718a5201b440284d922df06f42b285a4a2db0e8c15c5159a2b21f1a8b5c3c306ed45a67f187aa87c70f8c15f5167879a3bd2773cee70b29419617189909cb3142c016452fa0ca14ba0e1c2e31cb1016e02d81c3016d3bbe00c8eee9e6b011c79a4deb81ea01146f551658a4a3a4a385c7cd0e1602da8b1c5250a7945860138182a2bf05242d68236a2bb0dac4f1515b8a3a014c2999159a0c201f28abc0451b9d45560c28027057d381e70380a0a2a71be485c515183620bbc054514f87820dda8a6c2e9229706c4054514985ca386a8a3c19302d9451686090b8a287033c10d80caa28316bc89fc51b0a6944f628d8532a27709fc2f2c5c10bc944e61ee82c2a09b14447834e5981aa0c0c82680ad0032007472c80caa09b0c0c27d85010ace413289bc51301de382a890c04501d214948509120a26b06340b65133808a445a898c1a10b623c5a768c04505d2))) (q (q (ReplayFast.packedGroup 6 0x327271cd0e9203a38e480e84e1144a1e243d684b31c8e338490fc6272115407629490e91d6a289467287890f5a189c8458cd2944b12cc80e839b071a0e64323865721d22edc6138c01243e2e4c2718c4b095a01b4743804b182e177c15c8167052e17440a78a24a43f3b3c15886f3182d43a627384e11732195c32384b300c643a45d880d1008a3b3c74382b11826177c905c5d1106143a603184ad1d0e01145df501da1d2482c80e921a8f03082c3c085989f8b09e47e2521d9d5236aa90dcdb109c632ba90cc011025148560c68592a03b482c031921501a201147678eb501160a4c15482b1056e1cd627d8507015a0b24068806302ba407c80e8d950e6a08e477e82c708ca031a39ac5d10086096c6bd8d590e6a485e6ea9010a42b482c67a51fd848647f2909d1d71ecf16c40cd855b1ecd484615f80c1005909e61528278a41f1ec48bc410d821a0612905c4e109ce43a49058caca41b154c0a4857ea41743a49058e3989c240746d084e10c4e35e46ab8e392115407602280d12039482e27090e919e547f61ee82e5057d43a68fe90e919e93dd602582431ee948262ad85929a13096c0058d08a40f07042d250e98a5201b426d85e909b215bc2b691d9240d3aa617483dd035e42ec8748ea90161481e3798d94a043066c810520581321cc28fec4e723fa31849038c9ca3b301b425682e70096090c8ec802d1dfa0abc13985db0cb604443049204a40f139c036852909b2136c2f49202a3b301b425682e70096090c8ec802ca407189c2b2852900da322c2b7856d0a3616cc84587ab0f621ea473387550ec2480c30085a50b4606f40e080cf18fa0bd477e9205192a0b3c8c78329194607c417481af07ba1db4529520585ce012c1218ef5055e0f9c13985db0cb5480e03684ad23fe3254173804b048600b48ec8efd055e09cc13785cd06e218741698ca2a40311940f251ff8ba20b3c30e51fd8a523ad475c86f319b53ae6036852909b215b42b78eb509b617ac02382b11002023c08881651e223bf475c51d99caa0afc232817b03c93ad603180d1008a3ad258ecb230ae62c72763c1a10b6244c43c08ec6a39b018c0238e86a01309b48044fc580363f128e1c35f06c609da8dbc1930b29137e343868900da137a8d6c1d503013c6606f8f18a34f037c18381db018d466e7cd871d1f25464601e9151a0be14ca8a3c5191af144fe27384e1190d44b634384dea22f3014604901ea1e7067c80650cfa02231ea85fc51b0e6105be0e0816ea17b0d941b08182a15b138487650a78b6e14ea84cc6791cdd3f062c38fc0a12f063c04e4f9f858a3e7c160508b8b6644fa844c02702f941fe860809ca0db007c015826ea03719e41bc4fa99cfa3ea2805c68902860ea27ebc52720153e3e25e8e6b9cd6420a7c0ce4122f138561d98e149ec706347c74f4580823e027a1c0991e893cc619191b69caf064c72b4f2b8a3242fa782c65f212d3b760c6901a8217129408544d18a421342768c66723853aae330868c9cbf00cc72f4d7d85aa35f2751c0df1e5539de28890889ca711a4856471986b61c6236fc35b0dbd1526020854883cf0d5c0f34e338a224762707c3b1235933060698cc09b9f03ac8a84c438a42433a61cc2e52259306e0748ed097e30b7c7984bd38a26422a58dc453214d2c660c88f429627383c25e4b0b885638ca3f0c04d222d132628a84c88c0f181c7eb473b878643ca38bc67521311c560ce8bd28e1b14cc31dce6b09791516232813903d113c622e830c870b0ac40484231808e469a0cec19d188608c41c28bbc833b13c45cb819d18ae14441188717177913c60ce8c5704622ef41ae8357006242e40d284f10df6300c3888121025205242a985b90b0513c601881970a8a1c4c37e8e7e833b08c45de819d18860e1601e835d06ae42e42ad870c870300f472990b8833b13c4615819d07023cc460d4381870208c416d8bbc870308c45de8e050f5614741c085af0a690e0639d87c909e2147429687150aca30ac0ce83810c760e142d185a50d72071c4078c030dd212742dd848116251c561188bbd0a3a1c542bd857f0b76052460181c721791cee0ce83810c760e141ac8b0b16321a3c3f98e630d721f6458d47178092130c38ac35d06ae154c85c80390e1b069476e86fa89e3189c27887078df213de3d5914089e308c47518bbc881f01247398575011d08c61188c2b033a0d742078c570a3a13c4000802f006601045cb8c431cee38340c380e518063e3c5f881af187244cc2a982d30e7513c638384f1030e103c62b851d0462067404b80b306ba0d641ab8717188614547068715009a2e5c08087e1035613dc5f88f450e191c5638b871518851c363868f6302511c5e1ae835b1e091c561ae83570a2a38348e780e50aa6300c09485b50e221efc2c9470789e2061c2078c570a3a08c4615819d06ba0d5c0298b970e0e310c28a8e0d239e03942a98c0302521c4c3d7862722f11c1e2788187081e315c2ad8eab0e221efc83f44f1881e315c28e8231185606747278c4309e2014c5cb8045015203946018627033645e475587170f6513c62078c57033a393c62184a30a3a08c4615809706ba0d6c36e86e10dda1e143d4870701720bd42788b97008a02c428087df18361bce2ad904a89e3139c8e6440f846230ac0ce809706ba0d6c8ab8513172e) (ReplayFast.packedGroup 6 0x152c2b15273a4da19c42ff4f4f8c5a12741568f4f05920d342dd92669e9f127475386ff0dee39e438185bb1e9d49c63f884e724c234ca937c2e106a149b62ff85fd0b8e177a935c239058d3d3e31682ad0db617fc35485cd0c4213cc3008f4f1cc149a624e92678db2499636d92638d3211ac35e52618c5a44762de911ca4bb140c27e8540a40b176c2eb865aa29701b426c50038c5644a27e4c62b0bfd3bde35485890db611bc1054eb980c603746ec4e8d858e374477b4d0980363f2239ac5b10b29173e17a8e0884f317441c041db9d72368c39a8eb903b6173c8a58caf05aa137c294806d012a48bc2f584d90ade400c72a827906163a3468484f31f0d3a3662c8e8c9a133ae48a58735007a44ac37f8e7923fe34246ca50318b761b6213cc2f51ab2063c084830b0ab600f489586fb0f12316438886ff0eaa0b54877904b097e048c03b8d950b9a0c9c13c9030a00706f40ea87cb1ab13ebe2ad90c49e2b125c0d682329d1b18942dd848d1f5e3a322e7ceb91b621cd416a8f1509c61b8c2e7803d22561bec3788eaf052a37bc37b873509c643bc01e80590f22025425181150dbe1f542f190029e2b3ae40ed8cae9d5f138c78a4115822a01ea326c51f2409076e8a5816101b2018c75c8735096637648f6809100363abc0ed81d918b21932757c2d51d5e141401e8d950ba24974051925f8df61e242a4525d830e063c0bf8d588c9b0adc15481610c99452e75c914b1af5494e2b8857ea2971cd401e8f7d22553ede73f8f7d8dfa37ec8104eb99f6e139c9298c9d24a61cd4031925f0a52137c26c856f1d72022406c81611d5e02440de81db03aa3c3c7be914a9d73494c6b4873524a6128c92f8eb90df21eac37e8dfb0dee146c2d9925d21153ae626f803d013e0b6c8648bf91d72356a92fd2531f6e13846d0525d812a067c92dd0df0b29494e3139252a4b319c42ef5257900e1ae2929c735007a494a92ac7071fb1494e383912aa4a30594805524fa2d2422a923c03d0e0e027a876c787097a1844399505fa0be43b291bc1d5249548d68398232a3bb0efc1d44f7d85b63612326cf0f201618fc3268f7ca2971f2c5ee4fb78fe21cd27d4c5cd0bfd3dd615885fe9bb3011c6ec4f038df21eac8314ea58aa63e5239ac735249e330491b8d590e6a3c0c927923b01a648dc65784e31d4a012c7ba4ea5a47632bc27180d31d4a3dd66d88805037a48d46ca4ea581a64534660824305ce02b475284fb09fa140470d8ef51f3e0c2c1b086490ca23ea41c98f7500da36c27c1c04b22953df62b1857e998347746604f03a46e1cd49278f031efa47746ac4f7d9e061cd4927923719823562781c735249e034c7be8805246e3c0c00c80450192145c8cd92471f3616743c28791195e42dc6d84f038e6a493c06992371e0645346d581950d5e36546fc878b1bf63ada74fc5bb1d3d3c0e0b480990e6a493c0699237229636ac0ca86af04860b9c05685012336491c78182c51f3e167c7c187d90d3e2c9a7bec735246e3edc0ea8d589e07128c7cd81a71e063df28b3d1671631493e91b8cf49a13492c6848daaa49730e41ee9249835a14340c052378e6a48dc91184e109ce034c925804523ba146c65685af22e21f249248c7ca49b49143928f92a497138427380d3198247b428d8cad00da14a440284d9037a15948a685af0b4a1f2463e8ebf2466328a745ce8b0c45491e9238f9aa4933afc92251dd8032006c06981d503564772923c78b1bf649162ad81910b25490e3c28f9aa2970bc48a5524185a648fe3578622a47b1eac841523b808a47b291bc735246e488a91ccf0f02b2024291bc4e709c233cc630852900da13642b784df01b205847578db5012206f40ed81d51e1e2ea45cf92358ba23d12919c6af032a1652918c627245148be29484daa45b19e41bd408981b2018c0b080888e6b1cd491690391af51e0635787808f7b16c489881a10f7908060e082012021459e3009166a45b1cd4911522b9d523522914d0d50a65387e3d6908282ab1e0c13f81551c3d489e0e085a8a44b0e8c0b35223a1aa420a910cea91a7d487e14b81e6a43714043ef5005831a4012901c5cd1d1f012c1738e8ea3b318043ef513f8d5e3aca08ac1150db92c4e3138b12a12318f43ea8782a03b3aa46ac4db5808e36d27dbc1bd23351e363c68e790c453c0620281e68ad338d4150427586be0d8c13a414b84ca0f0421a8376826f38d43474061820e01840a58569026d3be635b86d49c7304e41d44c4f85a63be2589cdf900861744167878921222c4a61bc02704dd2ece3d4908a9723272c72a845f08da1b5a4e5c46b08ba1b5a39ac7351396137c512ca25172a138c6274a2589ce13845c844df8a52137a4e5c73518ba1a24343806309ba192c31f8395096613845d98c2501a23b3c15885df182a0df42e882cf13ba272c1b582e9186d1cd671c8c590e6a38e4512921a9d6b063401b814f02123eda684c2d31e01289680e87351c7228943c786f50f1a1cf475a8d08a1d316c42d24d099b4635ec6578d95006e0a5c2e882cf1a113ad6294806d09b617a426c856f0ada476239ace3918b240747678e3905620aa4031804501a2022c1e482930e6a3ad27b6c1891ed9407667a8e39944a1e243d684e709c238e480e913f243e326280ece3921d2139c036852909b2136c63085e92406)) (q (ReplayFast.packedGroup 6 0x27960a78a2893b326a45fc852b13b227945108c2115763a1c0228fb717552aee5fc839707360d7c0318069179607a461181c709c22aea510d2cb0fc2018c07f49e586be12b425588fb1846138461049d99352154c1e785ad17f214ac4f28187031a27645ee49e597f20e5c1b1839b06be0d942c987c50e0227945e580ff03d2071c8148045110a014401649e581a2018c5d592cb219230824ecc39707360d841b290bd02fa14340f480c3252926a61e78bf90c8e19640cd89e5029e2e244d485530ac64b2c028806320522f2a4d4c9a9072e0e6c1b0835f06ca27642ad8c212596012403184c303d213fc0c249e597f2066c2d6838d07360d7c4bf857902ce27642ad8c21259601440318d35179526a65fc839707360d7c5ee81e5038226a21e7cbf914422bc41e785b3072e0e3424f83eb17562fe44f2842f06be276c4e482db03ce280a4f2c19f13350f3e5fc8af1175628841b0835f167a307c2da819f13ca276c4cd84470eee1de43b383cf205705a40da4c1f8b6627a2578caf1183e0e5c1c6849f167b28845fc836106be16d44f289db07da27a24e2c2e713892bc65fc85b51442191c32c8af1167a30842b1855b13e92cf65fc836306ca12ac709804d005a06bc0288bdd0212018c5e5851d1ec52bc65108bf9071a0e6c5c48167029e2612510cbf90a560e341b1839b06c20d942da8af1167a04045c4816703363a040a78c211442214c02680a524212cf60688bcb0a3a01142da819b167a01440348c2321ae308428a902a967b191c32c92cb1d0e30842b1855b12892bc65fc85b50a56191c1b1865906be0d9407f8bab0206018c9658c212542308c25691cd005a302c04285630ab60e0459e825315e14be605281baa5ef018c96581db184116660d08598a5eb19e432d52f3840616943b08726a5e306f494c52efa1161eac976cebf20414a6e2e685e105264a6a975c2ad25554ba686987ab22794b9e2728c84a5cb154c3f052e38d521b4a970c7af22f14b7e2da9144a5bb17742ff52db80b213843d587a90f5a1e1c3c886f1097a47ec03e85cd0bc20a4c2fc47f189c21fc22b3c4c1098e14042b352d986060b841ee82bea2731fdc8584ec587ba44e415f85071d894b5e74a86daa5ab0f3420a52d38aca052426a807925a3178414985fca59f0b6c92f52c586063d2617091389bbf0bbc0d78bd28f970eec14f45998d5e166223ac67506fd036e6ef80da869f11d47a440db8f960d3c06d8c46a3db01248f647cb869e018c3e592cb18893f5e0e18cf29e773cec6d64f2f8386334a3e5c7cb01b7036c03191e88f970d3c3e581c319dd1f2e7eb834f1b1e36bc16d834f1e5e35d403180db0606031c0de81d50f96354a797c1971cfe1bf437c872b0f56018c06d85b32116189415a92c50122052480f8203060a3cba965c4ab00923a1a964c50503092c1e01d8b06a4a3094c0f3514b86d6097278cc039007e335a1a7c1c31e323f5c1a78bbf01b64b249658529100a428c8a58093060a0c1c92852c9869e4b225d0cba1173e0ea2966c04725554b2e67a84e119e54b2681c8cd2a58f15e404852c580c6036c18380c708be0d4a950d2a11e554b0e09c81e4869f1fc47eb834ea507004412e434f86060d3a325c6870c7e192c941434f81b60d3c0318de70196141c960c2e105810d3e06d8f3b069d4afe860809e869f036c7948ddf00c60c0c06580c70a0e18b40d281bd056a02440a48de7007a12cc1a78353059211bc16387d924e61b4c2d680a30dfa1cac6fd8205257e3ebc6d552bf89c235e28cdd09904dd0f8e18083e2901306fc4049134a2bf3e6c3c58dfb0e26156c8cd8109248a06f48af8122a3cf01a48f350a98a3242a2087c10f030541062929040a57b0f740c252bb832636ca95cc5250a754ade0e08d00a56b17842fe433f867e0cdc16052af8e061e4495752b3848e0b1a958c5cd1f914abe58a859d20914ab65e48ddb18254aa617592a8a5570d7c1b1826ea553125494952a78c6244a2952c301090a0d2a951c6870bf94a8672090c8a2c30f7489c82bf0a1a45828eec35f23b914fe317853ea53f1e4437b529d8c5a469a94dc62d0bf14a661818e54a52318b42ff418f831e3cfa8d3c49506993c0e7818e7e8f4b1e94948862d0b76127436c86db0d32037c7d887d92102469c06680230a0e0b1a94bc1d503094a561b08363058d4a4e156862d06a94a4618187a4a2170eec885528f8c024a361818f38a5170e742f6525fa4be36f25facbf317ea0ea2725c4431c9610f2944c5230e614a1e3c5871302554a167948c94a507177c2fd528180460074045527f89f237ec2cb527d80d2137293dc5d70c0f17a43034f3585563cd293cc35f06c210f23c6c5d10f1a37e2937c49324dd49c62499270a4eb03c41558f68a1db1a1436c4f4f8a3a4542633c77909011e967948f4f0f4a18b488e8cae8f4b49d47a7862d093a1e9463390ed05b63252876c51d007a027c37f86f70df639e43b087890b761b6436d86b70d5232542e8904b0c46154c296857b1cd315942d14c679e9e31c23d2c7a50a3a00f404a84a3210616bc3d590ed1cd11e9693a8f4f0f4a319a93bcfc1030949d6156862d1f520e02938c2eb06a93d3e93087f109ce49c47a7927505b6365293acf4f00a618b424e803d09663a9c37d86f10b761b6c939829300f205242c18f5b0ce6) (ReplayFast.packedGroup 6 0xd7c4da89b707da27525c1cc33181a288e2738b128f9b0c3c1cb838d093e0e6415c86570c8e0d7c5c28b87171611dc3e685df13d51d4e053852b016a0f3c1878101144602940ed8752958b100c5664a23814e0c3c29589c502011d4e1cd838d02ce0e6418782b917f6303c5c682970ea527161c68399014e0c3c1e782b9016a14ac1cd81db17f6303c5c682cf052e059c0a78a22879f012c5c18e87138a0b9c1e749c5814e0c3c1cb838d158a127c05a8bc917f630cc23b82d313892f26053830f0a56076c5c7c2e7017d2e0e1b0903c958b012c12580b506c60d7c1b283eb158a00b4256871b11f6079c49f4ac580960bc41b083cf157702b43a7c5011de90f3e053830f0a560d8c1b0874e816b14ac053830f079e02d250cc1af17411d4e0cd8a18879f2a0c174875300c602fe1cc839706c60d8418682be816b029c602830f072e0e3424f8a830a2a0e641b18361017e180461d8abb17f2018c18682bf0592189c05a91790f56399c1e7861c9577029c23b830f0a560e641c6875305920b9c15c89d515672e644dcc29718391d4e541836306c238343a7c2bf0182040205fc0a7180a0c3c1cb838d093e2a0c028836306c23bd416282c705920bd43a78627017e2fe403180b5179a02e438187a922f102fe60680a700a20c3c2958399071a2e2c15c8297006a02fc19391590ea630d4378806d00f22f340fa851d20b91d3e1b18361058e0bd416282c91dea2a0c028830f07320e3423b89b9057227545598b870c4e313c3a787550e061ec48478c1300da43ec5e44ab3852e2e624dcc2f515062fe403189b9255a189c82d8c4e93732fe4313918f016a1d5490740bf872e0e3424f836106ca2b144dc8ad9014a040405f8a4702fa2acc0b58be094ff0fdc0528a7e93ab0d841af8ac51c3202944dc47cd9372094c4ea43cf8b9a32aa053c3cf0f9a029c6024a838956013474340a7814e2f524d4c2ed00964baa053c0a71cfe26a4053818b222529c65d081871fea02824d4c399072e0e341cd8bf5014e147404b8ba1030e39fc37b86fd0df21c0c6fd87ab1fd200342da925b22f1029e32b8647177e2aec05380e7008a28a44d48ff300a2017c9658e871826177c9058c3c93530bb44d440a797962efc5388abb0a3a0d8c1b28a83035e2e0c028805f00a62e3c5c584ad005a013402580a7171a2bc45c34b838e060d8c1b08365016e02e40de82f51d9a0612541cbcb177e29c455d87030a3a0d8c1b08b8300a602e417a81b705de0afa538cba1170629c47408be494e3194c323836106be384c72782ef06821ad45f086af034229ec53883ed15052aee5df8bcb0e4e1ea43dd8beb15762e845f94abb830e14742da8de5170643fc55d8be49bcb16d40c381af1bca3d1c3f04de58b6a37940e38ddd171937962da8e810ab616645c54beb8f522efc5e586530c8e039c0228a2917d62e840c381af0d6a40942da87bb0e4e14741af8de5038e30cc10186af0b3204744f14de58b6a435c2ad85991869308e01f914a97d7011451480e717d63cac5f28c1f9c1a384c17781b6979706fc28e8097031204242da8f63226a00343918dd50f5e13e43dd8bcb22f12fe60228a2897bb3afc28e80970b6a06348bc87331797182c2ca4bb38e062eca5d0c39707360d841b28b9f83d205f259ed0550ded2c16273922295e3195c323835f04960dac16c85d10bbe2c12510c6af22b9287e16f89a8943b0d8c1af902693530aac96647cd8f9a30124bfd0b90dfa1cac9788ddc8e371c6c5c684e518791c6e273871a8f9b0f3c4bf87cc8f73202c3dc856a8f9b0e5c1cd81e501b60e340b387cd1706070408487eb1dba2e042a980d5100a28823e6c0db07360e340b3839703ca26a406a87cd100a420c3d587ad0e3e1bc483d901100b22faa4d4c0db07360e340b385b306c20d7c0da8af10e5237740e08b9f034a26a40a78be1041628741f68a1e95e30e641cb838d07361be438f8e7f20222e824bfc97f079d2aee972900c92ff070c55d47cd81aa16cc28d835f09ca139c3e68c3d029e3794706897f18260bbc1b58c348f9b45c440287cd037a45d255dcbbf01b60e6c1c681670b66146c1b08365033e26a40dd817d217a06f42848abb1cfe1bf46fd90f30aa6288255dc36306ca44040368565005a16940178f9d0f9126a60cf80db07360e340b385b30a3639fc86c86f70dfa154c3b08dfb0e6a1aa4510910122de26a2510c6590736494a4d4c36106be201472a8331067210fa1e7cbf90a3628845c483cf175639fc37b86fd1baa37ec8088bdd1352018c9659021184126a63818bf9072e0e6c1b08365179607a40e38185209214148218c22879f0f3c5108b890a564bda1e7cbf914422e240228a29184626a41e785ad072e0e6c5e581e9038e017c82487051d7e2aec69a811d0b252aee1b08365030e06240be8bdc94530d8c1b284ad1eed28865fc836306ca053c51084e509ce308c61084ad14520134016805100da066c8168bca94532fe41e785ad14421394611814f00ea14ac5d581031cfe065c37e872b040606f40e388051795288681c8c2114423c0c5d54a218956053c019836306ca0134016805100f627963788e1e93b3018c96549a9879e2fe429589a913b204045c48a210ae6440461184e50af20d7c4f24a2193b226a4295810317122fe41c6839b06be1f8461084e702ce)))) (q (q (q (ReplayFast.packedGroup 6 0x47240bf85050a1a386c146828b0af64cf626d857084630f0c1bd81670cf208c299dc285018640e299cc3c9222a021c8b6476988921da299bc5af26494cd62d7855b1f361e143c5878923ae37ec3d685910c1644f2999c16100d2436a7bbcf770f894cc60cd900ca65f3a341f3802724ed4cb60cd9028a657475c994c60b0e69454e8a987aaa64f14443d1531989c24c62854c5270f453fd602f8ff51cfd3f4e029870a9ec743548544ee1806e3f4c7534bdda0f2067c77040138a3a06fc7b180b700261c1438187a917b9015e1678056a1cf011406880aca04f14743c287890e061e443d6904921ce2c526e6c265204d1da61898dcd0ed211ea55dc2e715754c962ad90d8a5070dac01f928302514c8e1b58004a1230a14186425f8322424212cc03500f1001612f800504b14c8675f8594a30b46146fc531f8c82193c2ef531d895a4c72153c5f7054e17b298ec5250a1d203635c86290fd2203298dc39d071e0ae26f2c6af1bc9419e824906721511fe606887f8a633017c97f53178ece4bda7e5cfcb1ba63a72935c60124d54c561b589d6a6270ba40db507580b241d27c3c0950a463e1a988c40523694c3e048808d261b019c80f530b8b0e1614796425184fa0c4412853098c9e19442b883a30bd9409e1e091aa9bc30a1481344838d020ecc13f8de088ff1144710438389060e0c23f5307845a127a746c3e71d194c1628285070d4d4c0e71e903a99bb33546be8cdca60301a40248f97011a15d42f8927ca5ff418c8338fe897672ecc7f44f1d81a23c7297ec5530b2137b601a82971bd94bee02492a580d2023a619c3b518651fe65e487f88c9b0b8495241c5894a1932030c1c500c1035606b80d4970b03945c24b4383622d0a50ec04f14394bde2298bf6a3630eec8d84e538272394a600c0a718013ab60c88eac82e302640b8424d807e0932976c0e12005448e293851301ae448a975c5b722c54b6e0769002a59b053c7d752ad9fd24bb438252a18b6e36aa872c109032243928cec29700623f6439c86fb0016467293ac5b500a6071c7f487090e5637728bdd17b1d3947a62d781a51e7e1bf437c8dfb0f5616548a086a90c4a12747da40f181e247a292dc19b00be40a287fc05922e941a628e805320d243fa917c0ef2005375e7f48dd720f148a629180970e061cc40068fe8a1bb37f437f85531cf24372908c2432335483e01e84e120bd482e03482b10bba3a5c7b9ccab1ce613ec7b951cd80d237628e5c0e502c20e12404c7ab10121ea28c7c0e502c2157c0458065178d46163f3859481ab03540ed51758b6a00cc0a79074a0c317747474fe58a6641847f2515f8d52457624e862d1f69452e28e9228a0eb14642729074a227012476584c2a1af14943d150cd8ae2160284bc049011503ce079862b1dfd4246020915e9de70b94779507b834a37f282ec1a5189d2c1e0d48b06a0b735140e88d1aa0ab0ebc150504380460074046503d88ba11a411b503988d20c32813c4692015392e3ce87fc890f0e3c24384631c953fce16d82d51afd335e66f82cf19ad3ebe0cd902c9f3b07447c98dd320913e06879819f20521f140008f778e0241da3f6c2e91c9d1ebe0cb87ed1cfd164e0e385af0b261eec3e28dfb0e061cb43d780bb040e0c6c8a04f478b9a1322781c1a71f5d045601981149d4b076c07e48098e3e1c0c4044e8780d2136c2f8808c9d0300f425180950e621bdc84b4e1f836245fa702c3cd1631206e40d87309bff16d431391790f563afc89f4de5949e02944e04cbf8062028a627cdff014130d60728e12986707d484e42a186de1d7415045c18d021704848413b827204ec0644c13832232fa5ffc0cb08d203225fbc69707a104fe2a8813f02212fce02991ca97d7029c62047638ec647ea21ec0a70f4a2fcc5f28bf7171a00c45f587050df2027c79f82dd030e10f46194beb97ca029c3d28bf7171a14745f58e6097f7154c73a4bf7a4ea029a5f9c0a70f4a2f945e74beb85ea0d8c1b082df057d2f9602782ad14392f860a48ea4979b01b4917416d8e3e05b25e5c51d1cc12f261b18365095a46125e3c5711eb52f162a98ba182c23e525c5c0db03b510f61b0835f09260bac21e4b4386c20d7c1778b42970b14540d58f1c9707180494a4b43892610f259cc30d252929c62a989c58b5e436205ac2c906060afa053c0a7061e14ac4e281db14fe029c53882d5016a38143d540b5816a029c187852b020629c416a8627138a076c59c84ad00da428c74382f5005e027c37f8755064e2acc0278c449673029c3138b39014e189c847908b17092ce68458bfe94ff27646224a71816a2efa4f5c04f0bba09da4e2c0b5177e029c4e28bc705aa27ac3d586f9014243340c38ba1178927ae05389c50c4e422c5e349c5814e189c16a8c05138a027c866800114e22fca4e2c51d1f0126e63fa868c8f9b1af436946579b8617f21e7c03725b502d605a8c450cae191c05a80a7079e2fe43e689b90496177c187852b03b60e5c1c680bf05d2127c4e289d589c22c4a4e2c36106be30d42e8847716722d0c53f89ea93730c3c29581db171e30723e6c0a7061e14ac0ed83cf17f22ffc05f84e105ce2c4c5fb47538a32435a1e7c3cf05d21d4a1e7c3cf0ea7029c18789c5017d0f3e05380b5079e1d4c3e6830f072e0e3424f839905720b245c189b906c2) (ReplayFast.packedGroup 6 0x114c92b868b14b91d260d9842d083210ac21485790da21b242f38619155a2a345578a751dd61a5c22991a08c53197c34545e794a629e430c8a7a87af0c7c1dd83d70fe61fec3e987490e8a1fa44fb8b2b26822d3413f85e7054618a42728b4693ef0c7c13e845705f527d622986970d7127ce8cf8080938f198c3454569808215242ad928687a706941e94083834a27ca040c1b30786271c0d984290102020c33d8568938f125c0b3474f809602a2041c0810e7606cc1e18227222a059c0418e90888b066c722435981ba2e2a040c081036610ac214842d138e0f0c4cc808102ce06cc2158429048238d41ac842d088a27d43a783d3134527d630d86190da22dac2c78a9e93e7066c7174669832232f2120c045015102061e1822702ce02040419115036617fc368857b0bf61a1c214835f091247c412085eb06fa19143e74359836610a42158419085a0fac4f9822706b244542ff86c7034a19a2242c103171603fa1acc9f3044e0f0c71a82270786059c04181b3222a05241b382d505b6121474880391afe156c1ac448586be12141a4866c93e706cc216842b0852271c0d289a30c3626724e3c9d11322163c4e349b188be11740e6448b8556122a2b4c3c30ad20df24cfc07502cd266624b81b2931b14747f24445885610b422248078a1200b2336c66d0bfd1d3e4fb8a0d096a27ca336cdcb0bed162e07f8081019d15a6158848b9dde3762222c9b121490f4e0cd8ccc86b3069485c8fdd025506ce72181b2842b20e440f8319103106ce1ac82150b1e06ca159c45107a506ce1e182b303660e7424f82270456281410a858b06b30f0c15981b3073a127c11391c913ee0f0c15981b3073a127c11591c9044e27d42c6821587860acc0d9839d093e087c11391c913320f0c15981b3073a127c10f822b042a089c2c4899a842b0acc0d983c3073a127c1138215043e08ac4d186c313190986436802c8367390c0d941cd80c6031a0d9d3432696117c51a8cbb04c206cc1e1848b208a07341ac8a37154a167c54a4359a3924d0c9a5844508be28d465d8261036607341ac91c90e9e15a42cf8589151d15a68e4858914610d665448a9915362a74336868b046346943f941cd891632ec13081b3146a4d2c22f934d26860acc11886d1039a28bc53585a10aee299a0e6c3c3239211148228569039a2a945458aa11e8229d440341cd8786111482285690cce29545538a7914722aac0e68a4b04ca4c6c043899e839b1a541ac81cc94ab0f0c22290450c2a15a653d8aaf15462ab434b8a570d71122e65d8261036628d49a5845f269a4d0c159823114b2295424586d10ad2297c30b8aa88ad3186c30a8a5a8917472424585690b121d3a52bd139101529568e48a7714be29542c4861514ad29de7648cdc94b332ec13081b3146a4d349a1823114b20f0c6098a770eda2a92334ca5f14aa29845298a5d147e19a498b87f32389296665d8261036628d49a682310786304c52c4a579dda295a53ac6630cd22ab2403c8070d1506ce10f81b284a30eec12843d787762bfa0e6c27d0cfe0eec8e287f30ece1d7c0e683d6947736ac64f84e51b491d3e54d8a3b0b3e2aba2b4ca7522162a6a130ccbb06be4d2c1d0848d036e2a4c51a934d046245ac3a783c302ce01d41bd865d22d6012c1258d37016202ac13080812692219443c886104fa1a2c1dd856899774d2c22f8231197614042868181030a087c737801b0cf245ac0dd8d371d1d3b3601382c69ad716c42d78d669a6f099488a80ac934b392c275498d933626342cf89a499774d341188e9922d528d69a5845f269a08c40c38a35030245ac2868e98946b28d41158187152632ec6b5850b0a0234dc0588019003a4d226b5c231269a0b0c69bd16b0786411451a86d104ca17fa55dcabb1a9606346b54abb8342065469b4a35856628d49a5845f269a08c41e1837b0cf219148e48abb222a15ec3e78e551d9a3f2407f4ecd87860dec33c8e8f22d52aee8b583c302ce011c0c3837b0c8a472455d80ab015213f427f826103022a4c9a4806922192aee0c38abb14e528d60c3934b08be4d341188227146a2aee0be8181004e3b3251ad16b14e627f60258aba9363061c51a8fc4935b069c6d549ab935a27f44d8859b135527f62ce859f13f94d2e1e1934aa69b0f0c22e934ba3ba18fc1bd5349878600b48b5804702cd4d1e10a845f03c92a4e1e18a92a68b08549a2510b87fa295a884c86504fa2182609cec920350906120827294e706940d38c12940f09f488549f984fa1f2c1dd866322110ace31682b28917295453983fd15190ace73786790c7e0d7c2ff848b056526b650389f90b4226b29a2c45f23094d0e342846123b90a761dd910905394d0622e8687051a477299fc975201146165cf81e09c6b39cc0b34a9386f619140884a59954629dc1fe8a58846308c48b54a918b1e16344a24a3d83421abc8c24a358b1e16344fa428b8f96197c71a868a84630f0c22d828b093e090c16f8230946728cc51a8a910b422a7251ac59f0b3a2a4a519ca351466166c51e50a59f8a266c2c489989f8b268c4fb858b14090a466ce86271b5d0a2e8e483c306f618fc322845b05160aec13291dd04560a442f58fc485230a440388fc58ae215ea145c45b07860dec31f867906be3f1410a821f07860dec22d863f23ba190485286450456)) (q (ReplayFast.packedGroup 6 0x148c018809b06c20d941fb809f0dee1c0c73088a717e510f6060843d0efe069440348a7837a0bd40c2850d25291fa661687dd01821fa40d28c2d018210f43bf80c1100f457c401c5af1f411fa65e88bed17263f2c06047dd8182029c5e88b931802014c6eb477f806200ec5c3442d81be07547a9836106ca4a5a15fc0e31be5030621680c1176e0afc07a80e301ee2e945ce8b810c3f014c96642bf885a03045db802f225103060e180c1150614541cc839b204601ca060c04d06c60d841af8bf91792187c1718f5d1be20afc5c98bd118020ce419a8ebb182e03043bf8bec8183194c323836106be286435a80c11b551dfe9728e5e8c3f00bc329864706be03ac5a189a91c661ad46d58a21182d10b65df8f65014d030616c877e805f18ac316802f01820b242168c0b0c3e30840ed80be8c3f0304164836306be27aa216c02f0c5a309c05380c105920b6c16c8bab1b2e06c424b9278805f10b4017862d01820b2416782d31752303405f862b03b6305c60780a70362393a216c2d5018100be06082d5085a18b406082c906c60d7c30f82930bea17cc13b802f0096013c5c08bad017e2f345d8805909c63e6c8278b808c3f18b406082c906c60d7c1378a1d00962eb405f862b03b510b606082c9008e0ac495543f7982e0b6c5db427590063a9a060c62d018109c60d89180818318ac0608c58818b36f47848eae8183189413885f30bea09d40608399071a0ae414980c500960b9c8e140c5818a2f341fb8b81173a2eb401984e722b50fde01c8dbd0df61bc46228b9917aa139c87540c5885a187c9078c5281830e64138838d0be617d413a82b9009e13142808e8907ee2f3406280c12529187e5c08bb100664562062c0a70b76194c1cb865907361af42b89295018a26aa1fbc399072e2ce213ac2b1183a0e641cb8275188a2764655830d0a024a5213acc2d07320e5c1b1836103b60c3458982c709c2141c7498c5284e318946168c5904e209d40ed8a7e84eb0e641cb836306c20c341fb8bbf0072027c37f8e79058e1804280861d0b9a09d46558c1d23fe31122e7c05125950fde1fb80a684eb011c13a427198b230b413886250b9e2e6414b8c1d17aa287428e8c4509ce46445c78bbe8b9f30b41388ab303b6229a1fbc0e51ed109c661686250ca6191c1af8c59014e1f7413883eb0b9e1ad440383f713321b1c368820f06d62b5c568859f15610fde40383f715d1173e1f581870ca6191c1cc8397183a287462281db061a173c5df804b0d6a379495545cf9706028437f8e790eaa187c3f4832a84e3061c05385cf187606c445c835f177e30743e885cd04e122e60538c3b036249545df48a98b5e4512453ca1d1889173e053836306c2180461d81b11de60b1c5df85cf18391f76312836306c2229c3ee860118763bcc16382c5183a0bd41748e09177d229e1b0835f13e638641fb88a707f20ffc52148a786c20d7c566840d14891f761b088b90fba2b6452286cd0da22b842c68adc8fbb22e431289f7140a1f74506844f08a20c943a88e670e3e187c34a8f9307a91f7631286a90d9a187c45488a70fb9283645c89f7140a28347108ae8941b1b1c97b8e2115f128163b587f720762b9c3668ae7149a2bdc368858d15e527de1af8acf14861b343688ad50b1a2b4245cc0a703da0d841af88b9159a111c56983b713eb11f445dc77d0fee1a3a45cc0a703da18941d689f5088e11f43be87790fee1d9c81d89f70d52187c45c88bb0fbb42fc3ee49f79c422bda4fac0a703da0d8452289f515c20d84053858d0b762b724fac3ad0d7e2b8c56f9303213d27ce1b0835f13e60fc456249f386c20d7c52183ed14890fde1f58397071a0d841af86c70d9a1b4424f8af915c22b5457a83f7149e083c2cf8ab693330d841af8acf07f22b62403c36106be3a143f4c36106be0fcc2028acc8ebf2e2c4ec8c408c5306c4709442d971a2eb46208c3d09ca00c482f422b88aa04bc3af408181020f0c4cc8166836714043048f7a8103058411583c3036610b40408629092a10a420c82690bba3764764835f268217f431580ff090a311c77e422b878606cc3148489045610ac20c835f0042019c0318f2326864d145cf8689010628ca3a4c4ab0962177a314c081078638a40d9842908560114058850108323bca25fc03d1cba12fa136c4af0956158a131c26d04c619e41af90091cb2201c2f3c6a7082510b61e18e2901010a7625585de845727cc2f3822b0b1e18a436481b30af210a420c861905390f5e8d883bb1c7d0a765648b21163e2c348d8869308a6495a115c6c9036615e420c842d07d608ac5a5876d16e508ae31486c9036610a420c842d04562c3c5a88b5313e60f5c570422b8c521b240d98489045610b43a48b7f0cc61fa48ee868716f206cc2168b7f08522c9c04083c31c52467c0b3824b15f201d418f827f05391fa60d9842d16fe10a45938081078609ec8cf816715f201d418f8e368e9306cc1f5876c8c53179c36486d10af206cc20c842d07d61d2431487f30ece398c3f4858f16fa27d45a747e996e22d2434b8b1b056605a49a38ac08e932dec2c78b6c8c5306cc2bc842d0da21a2c331865f16dd179e0d983eb08561b44216841908521b242f38749154e2aac55493170fe618a23a4c1b3085a106421584290da21b242f3874914ba297c530865f0d2a) (ReplayFast.packedGroup 6 0x9fc40f8dc3106534de41f862d0db612540158029003e00948cc883909fa140c29f88290a5a1abc6d54cdd896212ac32e86670cbe177c4b54cd782ce06dc09c810c8c6b04e431a49598b3a2562661c7ff0dd22b2265dc40507e623da564c3b3088e0fcc5644c53888e0fcc23d4c43914610144554c3d8d5e332a406c4571019179e23085e694eb0f2453a43f7841a0fda50fc0db143d18ce1d98632848b175c1224c278bba3c1a1ffc52509b50ace1ff82b287fb0ff47114c21866a4cea60fc07123112e2607b8c2088d702d45c44337866e11aa60ec5b125e5305e9518f0c840306241004c1383b60402607c50b00560d04160466f915e23ac467866f11f92f965f289448cdf0ebc33748ef84fa09fc4774c0d83a234e2539ca7310c5302e141881e844b302c112822d1029302e015801f004a00a443982212331300620c82628bcf142c28483a108b6179a5fcc94d096a25b24a7c94312de12d44a74bf5912612d4446421788da085c9614bed976224142bc811910b12f9625a895a976312ac2578bad8cf6158a5d5c8ff023e2512222c44511fa04644284ba98052061c2848183122e25940b5889a974b142401490b2973f221408f888c88d711ac8484b4f887600ac5a74b9d8c2a23525ccc01f004a0234113808e971b142c8f14b7f89fa007c5bf4b839fe6335a5c0ca73102925a64b4861b12ed2dfe058822101592df6339856296f712c42568dc096f3007c0128e2696e7116c1634b718d0a1a64209477f875a1dfa5b7d1b906dd2db60cf932a96d70b3c46a4b53803e00947ff4ae98a122ba21c5c38b0bc52d4614385ec969f109c1624b4d8bb6104a5a5c8f907f2242a5a4d01712392d1e5a383ef07e6237a5a3c8cb07fa24b25a1c3ef07da2312578c50b15e10fd61fa88c70816245a1fac3f507f2237a59cc4fd003e02b421780aa901316d44044b3589fa007c8be4b2b90420fb44114b27904e20fc2028820964308ac3a0829e963f004412b43cba0e60f2a58dc16121b52c3e435890b07fe24b2586c05909c600dc7cd87850f1e1c0c3c886f51bb64124621807d00f61154097827f02a63c7a57cc06909b12bde0c88cc295eb11ac1634af180560b12574c02902fe108c0c24ae7806e139c7c74ae18ab62b82571d1f50b2d2b86861854895bf3b340c14add8fc2371c2a985cd1d16165a56cc049261d11a61e484688cd306943344ad7876e3aac56ace3d15552b4e22e833915a3089c7364acf8812100c59a475d834e1d72566c69f0d690e2632f90950d1a0e2471d475d83360694665466f8cd6093c1b7875d0cdd290e0b48e6486670ccc5214ac9864611ea562d1bb0fe52b061db868e873305d42328398956f10dc6e64ab3877a38ea558c265229d087e10f8e6c955f0f1419d849e955b07b48154aab889211ea554c3bf0852127a553c3b7090238f47554aa584fe0a8a337c311235d111608f811b109505ae0b581f31a71035604180d508890a86337825305412a8e340828304552a863fb903a953f1fcc81d428d8d0e0a341d44a9d8c4e332254dcb5b16d20fcc5a248098a3a202429a4a99889209f41d98ffa952b099c70d4a9380923c2a547c6890b012a367ea914088d30a142344a8b892e3ed2544c51d257d2a0e114808e94ff43047ec4a7b828615c253cd12b1c8243820ecc1d923d5135e344868709ad29de166919c94eb04e42368dca94d70f242c04a6788b611741634a619e4a196a52ec1a721891ee60d782ef1c9d1ede13e83190f9518e609e933c8c6b117c0f4463384fa0c5c14f456b8ad61fcc34686330c6a1ee435c456b9cc61edc35c86390ad52966224909494af409c7cd4a558b5e4412245c48b2086466c0484a538aa64752527c2cf1b2d29162728fb885671a541594a43878a0a1415c4a399f463a7251bcee921c105b60b6870487bf0bd4872424985820b0c12483df02bd1c7658c871d0a91182630483df1de528d66d987ba9467264c0f389a0946319d41bd4a2f97fe0792510c0371ede43aa50fceb903b5287607c90029433099c2fb4a0d8be63a3a502c60b23ad27de0738c1e8f1b1abc3c649f38c4a4b424f5c2db1d4d26ae86380c893531abc7d04999812e4a2245cc04b0155229e1ab844b1bc61dfa403c1f121391fa60fd90948b17162c08147dd876e07f48498afe88d311a471c477f8cd610141b7465983fe11f22e7d3390496079a21ec435085b088c97c43f782ea030c0f14145828a43da1ccc42720a10d9615a8f4a86c7154c7a3415982b2019c032923882b3022c04682a902b10afe07b809f1889071627184d281ef071407b80b5013e191c1c686590736059c2b1912481ef30b40e280f7005e3bfa0e2cc59185a029c3d28bbf014e027c61689a916860b8c60e8af1187502d605a8a1f185902d604f8647185a00bc15a926c813f30b405a809e8183154c73940b58182036c05a8f29014e30045e8803920ee1bdc38185cf1fd102d60248f0b005e03d42a182b5258d027e04f8c2d016a030404d802f072e0e6c88e81a503d216dc01785110ca60e5c32c839b06c20d9429d850522221af40c281b5146502d6288802f057d027e61683f706c60d8405a8c2d01822f943bf83f718b2029c1b18361085a0e6404f86f706060b1c79e8601038a314a1ccc399072e0e341cd8bf487ef30b43ee80c10fd210f45c98bd117ca))) (q (q (ReplayFast.packedGroup 6 0x365c5a186d916e219c45a78bab11aa2e042258aa697571004481861712012e06463839911012d3e482840111b92ce632b903b0d1a198c47e48e1889a111c48c48d191c222042d088d0964f050435f8812958b0aec4764a07903a0c8441c49699b2e20741f78822907f20ac0a081bb0a162d3a417c1410cea2082409c813105d20b610f8826905720b428484ab102a20ac0178b89217a20e492e8627034a2bda415c02b0052007c0129199107e087c413881507d605045b88841107a11343ee826d105520fe3598140905b05042848b81217a205441f8821105a19cc08f882a905b00ac014801f004a46644168140907f00ac014801f004a46640a08675105b2dc440948298ce62dc232bc67304d9117e5d58872843f0504015801f004a00a436186cf0cad085622f8139230905060a08819043e085441f882d103e20a4413831d103a0aec41e865f158920a610a802b003e00940148828905b00ac00f802500520c5c41388298d8e1b4432bc8410cae4662196c4e31935087e10a862b107e050440c82150056007c0128029107a0eec34787f30ff61ffc3e987450dd234dc151828b043e466419686c71027210432bc59f102e166c53d882c865b00ac014801f004a46641258141103220f41dd883f065a209c36b8dc5102e314c4118813164e101c32b881c9027365c1c18aab03fa207c40a82bb0842207412788208caf13f400f86a5083e0fa405582f2843f092c41f82150c4a0cb425586d10d8a209c420844d08f62c9c20383f30e92207441188311c4237cc15d881f1ca21d8a10ac141096212bc10a821f103220fc41c882707661b5441e868f0ffe1ba456488231c4a19e44b4437784d61d2210fc215043e10a432b883e843f085441483bf043e0ddc1bd88130496197440f8a07107920a610a83bf065a117424f821f042a050425884ad103220fc2dd86d3107a372c6e1828b0bf2092c80d48138282206210fc141103220fc10a814107fa0efc41c831f103a10a48228dd6842b087c0a083fd0a1200a440c8839063e207410a8b39092e10bc20d88150306020a10ac141103220f410f8821102620e418f881d042a0ff415d88230c4e38dc6d588410d924972409c21f0282206441c831f103a0854410883f07f20aec411421f865a20fc41e88211bc220a44098e8907d6397c59383f9043e116c4114e899d1220f441f81411032208412791b10ffe1ba440e83bb065a12c42568d970bfa3ae436a88271b862aac40f4eb98a1200a459c842f083620540c186689053050440c8d37215e20a2745c1db1a413a260a08819107e20f469b828a9937138464d4e858846244a72fc83f1042103440a4c43988622fa71fc96d120210144914e3b90322084129883092d3375c41f43fd903220e41918826828325a441f814107fa20fc4b4865699bb23642058902973b23140f388dc87fb099c6eb4141907e0ff427e801f173a0ccc66e81411c7e02b20a0c969107e0cb40a08e3a973b050441f8969065a2e7471dc2f30cad2e7641f83fd065a13f400f8025015a0aec66e808b158a11745ce4141907e25a425884ab0282191c2ef8dd68283397c1fe83331672125c22e8509096212ac00f802500523a142ef863f02824af40da8e3a9d0b20fc4b48dd69cbf397c41f8cdd1589397e1fe8969107e0aec32bc65710713976258833b04d219e414e4e59896212bc1af92f49c8b232c20288c4969732ec5a54ac5958a209a721c6850da938fe41382bb158938ee04188149c73076c1484e3788a61a5c719d25720750ff61fe8b51107e210440f88331e82202c3eb87f71ca220c441e903b104209a43a4c6790e910ff64b483fd08c238cc41f43fd87fa20fa71ac4ab095a34bc69584e30ba231bc1588d1687fb207c41e865f096212ac35e87d90c82208c5a888330d161fcc3e987671ca220c41fe881d04ce177a5a8c4b1095a2d42719c827103e20e418d8449107a0edc32f87d910460fcc83e4e2f877a1a321dac3bd076a24aa6f0c66b0cbe24124d5c9ab01952e7627e801f01562ce410f44f1850a13c24b4c5f512d20f1436886c7108217cc017802b003e00940148833107a20c48cc90b10fe61f4c728859f103e166c40b8de1105925a619684fd003e18ac4b48b9d015a207470dc50b095600ac5c181db1fc12e764b480250a06209c5ce80cb057620fc66e8ac487a31a5422383f307a12b1641e8823076e1a3422383f315892e7641389690bea17cc196883f106620f44188cdd076e1a343f987d30ece386c1428337061a118c4208b9d1045388e14290389c4317446cd4e1b9ca2207a70cc3b709021df43fb868d0cbe19844b64df3895612b42e88d989bcb346c2708d1e94f712bc2568a7a9bc712ac2568d831b0213846bf4b9d87e64bda4b4c96904ca209c41f882104963c0441e49698bea20fc418861b10390cfe374847a86770cec46f8b9d11b10cee4b486190c2e25b2197c449076e4c42196c32f061e12c4255883f067e20e4156883d0cbe1a2c3ff86e91bae18642ef881d0cf20cec1968821104e207c1d684051555375e41c861510610cfe285802b067d34de25884ad04fa09fc40f8dc110650d4e03a8e36865f20fc40c862d107220f48d887f31cc634dc1a986d510823d0440f832f0caf186440e43538c5a12c425686c90cae0d4a6e6d31f0d79372e25884ad04fa) (ReplayFast.packedGroup 6 0x8ac1af838d072e23ec568849f109e0884410422b87de250c49e893f045609f44748319062a22b44668b51156e24e447d828320761fcc3e98e630bc618dc855427d87de19b4281821b09fa14ec49a843308ba0f1413e4433828213f400f84330862125c33fc0b1090911761f7821b126a140c27e853b0cda0504258801f095e009433f422b87de250c10d89350a0613f429d866d028212c400f84af004a08ac22e867fa5463a540ed8ad304fa023c24d810088bb0f1425884af04fa30c474a427d88ba050424f82190b3e222a115c3ef1286086c28184fd0a7619fc33684b1095612bc4748c3118563a540ed8d2104560a4c5a885f70b9a19c451085df05623272115c93f127a050425584ad115a305c939827d07760e441ce824b093e2b443db8219109e1d04115888a8cdb19b40a043ef82820fbc336c33910590a1614285fc87df19b44a083ef127e197c230814110462b444278e2f0fe61d9c419882f093d20ce0a085090056007c012802904320884445826102fe0acc6e4890c905f12bc25683930ae1208e4a083ef0d8e24f42308497105e213c41188318c322332417c66d1282086c49a85750b1224c2336c94107de24fc363893d0a06086c27e853b028212c4256866d1272370c4748581044e204c456831904fa0f5c03a8c13105b303c0a0466d87de086c363850309fa14ec33688130b01208e015801f004a00a4554842f11f6208608c8260902705041a28087044e304a336c5e107de1b1c2fe43ef843624d44a183a1128624d42cf8a7b11150e862cd8932843708c4409893f0436250c1d083b7077a0ec448d884f11f6020409e81391266168444543a1927e24f44a181410056007c01280290742246c1a2822d0d9e0f144a0865f0d261a343f987671cc63d04474845d093e0fac30c88cd083610bc486826108a6064473243a1927e24f44a1846f0daa1a3c3f987ff0fa61d9c374882107d60fbc48683610d3e19b41d088fa8cdb0fbc486869f07d6100446682bb1e2623a449b8b511ca224e21d0c4b1095e19d41e091ab0cb609a41d383a10cd90fbe1f683ef11f62adc4664821889a11ec18d832111d2233415d8bf71219086e409893f0d821b244a0891b0cbe0edc34687ff0dd2208c41081410056007c01280290446086c130888b0812201a411c141061e0cf419a88cd11d2101c5554821904208c449e88130d82250441181410c32233413393389047207449e4821846224f440986c11282213c4108931103a24fc36089410cbe1b2448d83b70d1a1ffc37487f30ece16b425884af0cee3894486869507e6111c7328c33249920864278941127a047447d919f103b185449b4813927e08c42ff88ad1026246c36786c91282250c8d887f31cc63d0447485b702820ce44a0822d046224f4015801f004a00a430c8485119a029440c82610cee163c498481989560b9c9364813915a0eec118893d06461a5c4a086c11286113434787ff0dd211ec1f58671102623ec1bb8acd119a0fbc486481387d619c41f68acd12191a5e237893d096200ac00f84af004a00a435491b11c861b543ff86e9159224343528e251cb219dc47d8931080a3cc4718811f08962334130888b08460fa2118c697115a24fc1dd86d10d961b1448d89411286113432f82310d19094649f88ad126e233412888e916f617ea34bc93f02821b4436586c5123625044a183b70cbe1a4c34687f30ffe398c37490ab11d2308444585a1126615dc2b9884f126230cc08e83eb080e23ec55888cc8bf3252c1fec93f096a25aa10fc84f096a21520a0c813043e050425884af0d961b0441688190bc220f41db869706be19d41fe8841089a208423d83eb0bf2196c348869f0d72208c40583ef0fee207475588308bf30e5461891ab055a4a4c13585f890431df43fb882d158220f21fec697105a050440986cb043e0ff234bc81302821b04420883d105a204c0a086cb089a20cc503882f0d2e38cc4104833907a20cc41088391542202a41cc82d089a20f41db881910461ae481d91b50c6e1fcc20087d3103a178c15d8c0a906720b4226883d1042209e1db83ed2369206640c883c903f0d7c33a865a903320640a088130d9620e240cc8330d0e209c5a8882d1026050436084b1095e21044108819089a40ec79887fb08022cac3a2881d06c21a7c15d865b103e19c471d87b687fb0ff455b8a06904f204c0a086c10d0e19d425884af06be196c34884ad104e1fcc73188412156370440f4827958220b240bc3ed25ed205648c90ab11c9204e4098b27005600a400f80252332087c0a0925d102a20841af867516e21b6240ac21f104e20e440a8141003e13f405680ab087620bc1f686271b55204e40b881290630ddc4184817805600a400f80252332087c1878141102a20841af867516e23cca40ac21f104e20f41db814120761ffc3748dc50eee205c4118399102a07f42018382907f1ae4484482b8eee46843bc4813843e209c593925d105605044b4843b1026365c6d586271071204e4158969164e20fc0f68813105e050421d88230d3e0e6478988171062112c553883c905f208c41c82bb0636207a409c3ed105e0504415896908761ad434c881292d3087c59390ed028212c425584af140e2e2474a8b430cea2b344b44b43964e20fc0f6882b140e12bc10f90ed028212c42558b891d2a)) (q (ReplayFast.packedGroup 6 0x1afc18786850282142c1f5827d122e1a9472c89070802100c46f887b0576029447a82f3062e2a5445f427d87da2d1c1bb890682eb086c01786bf12f225941db868f0ffe1ba43fa87590fe61d9c34284b1095e12b44b684b5129a05d4483867b1c4a196c48b86910d7609441f58265a3920dec1c990cc84a3111c732847d02d207b40fc81ff11364b0c42d4175876e1afc1878db711be05d47078253117e094423e8449088e23d415d891684a305040f681ff0b9e216a0bac7d307da245c15d88f5062e22fc2f98e5112e504ce017821b026624b4414832d169104ce490821b12560834128892321621fcc3fa87ff0eb204cc1a1827c8267248c25a891d096212bc3528e2508ce19ec47c83b11da2232c15d826511ce23e449184b7096a0fac2068efb10d605d444484550282232c43580a511f20ec41ab867d061e189400f9107052617cc19589250ea20a0c551870f0eca04cc09142519242197c35484b1095e0cda106c02f096212bc128892112560834196892d0cbe0cde34587f50eb20cdc71286770b12247219bc92d066e0d0e2c48bb112390cde47c84b109562d2c2c48e0f123a092c7c4420d84a2248410d892b005e050425884af124612d448e8829125a42c43fe86e7066e19ec1b08e250c36232c1a1845d07d62c3c8e4820d0296213444488ab00ee0ed434e4337805e12d448e882921621fd43ac833686c300bc414892d1242050425884af0cf6389430d88cb06860d8422ecd970b1a10d4435436182820fac97c8b0e866f24b43ec827d91f22d2c132c5d11c1d094610d84b1095e09440f686bf04fa258c4b283b70cbe09944ad868d096a1fd43ff89450eb21ba462989111c4a19ec47f84051da22aac56288d284cb258c35f89650cbe0edc01786850282099434689450ffe1ba462989110d4a119c72c88ff080a047423d8aab08be214c22588ed1122030c0ba91a884fb086c12884ad03f209f444c8a7b12aa0cdc2f78971099a18b431585b51b3d0cde13e825103f222640ff8859027207f443c81ed028244540a0850b096200ac256862d0c5617ec2428dc3207d09f612881ff03f207b41db868f0ffe1ba41d0827d06c20cda1c3c141003e0094316862b0bea076c08081e90272023a1b0c46d0c5a18ac0ed81e90272160219bc3b70d7e226c62987d9110d09f653d85751089098622e8bf484a300bc10d825112c60edc1308265128a198c34687ff0dd209f2196c67116e109f61c184810d7e1124223896511da244420382bb11a509964b183b7096212bc414867712ca389432f89110d1a38f4629426192c60edc017895b096a19844a288291c321a341c3844b08921fcc44888ed0fa629ec5bd89511c3a2572128c6bf04a20ecc1db83b5075a22f44bc8859120a16244a5873b04ca09a446e861b12d5094635f82510706371424083eb0892111c13088f51106239420486a507d22192130c2510902111c6e281410fb2221c53d8e530b01094610d877d0fae1fdc3a1868f04a2086c4b584b1095612b413089710be6370c45e862d0c5623cc3198e2d09ce3882130c27d09c644ec130427d954a098645e8141068e12ac31581db066e23cc14185e509c20cb471082b11bc5094635f877d0fee1a3c4bc8743095a17bc4b8825104c22a942fa88bc84c3139c271862b1aed09460a085f5117a09fc8d98859043a08ae2c688788437086c49a822b123609f41b0893f076e18dc12886bf128219b445d802b003e00940148c530706371448683eb0812222c35283e904c119b64a0891b127e0edc0a0850b0056007c012802903da07f40fc8261111611b409c868f0ffe1ba4629890d0d4a07860ba83e903c2108c06182c08c6f246c49a893f076e00ac00f802500521b5c31b81fd03f207fc130888b109e1c5c1cc88fb1672243471e87768c6f250c226893f076e12043be87f715fe195c4984361843608ac13e8361123624d449f83b70d7e250412883a10d1e1fcc3ff87670dd219b431b888b213a0fac20291c911f518de10d822b123609f41b0893f0d7e250412883b70d1e1fcc3b381390282084c31b466d828207b40fc888b027218de88a88ad063a0c5c46688e905760f44486445d94f615ea1d0c4af095a4432128c58312361afc4a084b1095e094420283f311f6243433d8e2484a324d449f891b0d7e250432f884f1c5e1ffc37487fb0e8a07fc1db8141096212bc7828a5908fa222c4748447121a308471282bb0cee09421b0c91b126a250c226893f0dae0edc1b083a1109e07fc4fa43a1926a250c22e89310aea0e8222ec3b7089a00ac00f802500522bfc3ee87f30ffe0984374909f03f2222c1cc931712190d864a184af095a0d8432b845d0e2e23ec1f6890d0732222c3e785a1126511761f5802b003e0094014826108060fc447d890d07df19d456643618cae160a13ec22b04361b6413e822b04361b6a13ec27d0456246c10d8935127a24fc1db90ed0a0613f429d84b10056007c257802500522dc474a86710cea24dc47d903b0fea1ffc3ac86e91b6e23341b0890d057623a418d8ad71b8a100c445839904c10d8681d87ff0dd20fb43bb8dab1626079a13ec22b123624f449f84b1095612b41af83610c8e03dc47d890d06360fb44748dc303ce092c2ef85f684570fbc36183ef0d9a19b41f7821b028213f4015801f004a140c014853b0866) (q (ReplayFast.packedGroup 6 0x992115c2c906ce17340a084ad1b560474270822b097e0294674427d84fa258219bc367045610bc13ec61911a508ae1fe845e82eb052c3358133045625d41d8868f0fea1d640ba83eb06de092c258829d0cee16244a44175826608ac4ba821b02960ec434787fd0dce1b6c1b384ad02ea1384273827d11b2337471881e7194222dc16782b51b2d09f610d84e7026611840a0834115a2215c34e88970432127c4178580845704cc36d84610a0613f429d814b0436050400f80250a5a09f41158dab081a0fe42058879122a237411080a50d4a0aec1a08aaf02060fa42c5808e84571b6c145842f04550a2e30c88dc84fb086c29681330db6140c27e853b0282007c0ba8495092e09f420d841d0cfd09f60a5866b0266086c81d87f50eb20ec4296817507d60dbc12586db0a0613f429d8261102609f421783fd0b121634437427d87d60d9c25884ad053a19dc2fe8dc30b1219ba130c6db0a1600ac128842f058909461b383fd088a21bc08e884282eb04cc36d84610a0613f429d814b0282007c0128dab081a0fe4205817506822b44128827d10d1094625884af1c4a19dc2c141758282142c258802b095e0fd471286770582233c569811d108d052e09984fd0a0605d412884610d9214ec0a5890311fe09841458141003e00941a08ad10b1a219c13ec22104cb0294557808f020509861a1842f066d052e281813309fa0944364853b0d0a050400f8e5902960efc33c84ad06f209a41068c1726120e8c040858084a305d4099868504c2099447c8e590d4a242c13e820d168e094213ec4ad04f909961308175076a24140ba826104ca0ed609984ad076a09f613e9044876b1a1472c86a502660834128840707e6231a13ec3910782305a132c17504c204cc25884ab095e0d0c1328b4b1c4a119c2ed8dcc84cb240c1db865f0d1a1fcc3b3814104ca0cf46cb831b11c60aec13e434392060a2e30c88c484c305d413088f90266240c4828de1076e1a343f9876707d6099425884ab0c32231413385df0cee23f42c78867084609f61e888f684cb241448184b1095a228c2fe83231b860784471426187d604cc1068251896212b46e18b5104a224a44ba88f1116e0c5c0f042518d0a39645a884ad0962370c352825111ce23cc47288a1198646c2128cb5104a20c6c18c88aa84a312b425886851cb217b413d8b510d761a9434884ab04a224ac455828b04963732128c1e1122a22f41d9876906ee23720f0c65f076e2b543464175826612c4256897712f2241c0ba892d076e07841f5820d1b862d4447a88bf06362aac71e91be83c30784106c67909620a7413485fc83c31a1472c892d0d4a245c4bb84b1095a370c2f68b5111ea0e4418d9045069a2d1c6cb41758d0a396435289170cf204cc4bb8979096212b41df817507d60de4822824b04d2237c45f85fd07f60c7c6e1887b11ea2c2c4fc894c82eb04cc4bb821b028213f400f85030d92259429d852d1b56052e24a8497085210ac33f41338d8e1b1410d81750266078420283f308120944203820d07d6052c3ec8cba829712bc2568261029619ec13242618d0a12ac72c86a5263e09ac463414b843612bc2568be506861a941f48bf5029612d42ce87cf12a5052e46782bb11d60c5c0a588ae84a31a1425884af10ce21a43528e251cb219ec19641e182ea04cc1288de103c209f41db826110e623fc54889b90eb21dfc2e883fd12b509860ba825103c2098419bc58d10cd0986099817503c209f41db868f0fea1d643bf858d0b1221bc13686770ba221d20f0c17504a204cc0a084b1095e09841da8963120a0d5c1d6845d122a1a9471284670cee25ac19b81e10efa1de43ad877f1b6e094c46e88bd08460aec2f983e911e625c46dd88991546216219bc1330282112c224889911e62dec61085fa83c30504285802b08fa0cdc0f681f910b2226409c81e088bb0eb40a084470d2a0ff44b5861b0ba223743bf80a50eae1d643b3877b1cca2ab423e43fd895612bc7c543b582ea09446f08133076e1a3413084ab095e3e2c3fa813302ea0944106845d07fa24043f9876702821aac2e8861b173a02941da88f7088e39945569094876b1a9421182bb07d2238c1da888487fb1fd43ac87f30ece0c3c0a0877f04960ff416788d507a2029474282f287fb1fd43ac83fc88bb1d644ad88ff07fb17443bf43b583f22962130c13302ea0944106855b1bc20c3c0a0801f004a252c47e83b70d1a1fd43ac877f04c217d431588af063a233c05284851d4a087404742618ba2251a128c175043604cc128826117622f942c4894b076e197c34687f30ffe1d9c37483d106861a9421083e917ea0d860fc909c8687243c25a8912866f0ed432c426184a209841fe8bb112950986099825102ea0edc32f868d0ffe1ba41db821b17620cb44038260865b21bc25a887484fb08ac4b1425184a22ec42c142518bde12bc01285030c722ec42bd4175843604cc35f820d0d0a25e44b283b70d1e1fcc3fd87f50ffe1d9c3ca87590dd205d42f7897304fa0cb448b844708fa07b40fe81f903fe21ec44d885b08da29ec4ab84cd066e241c72c869104a10cde18781411c1e092c99c88bf063a0a5c46f84ed014a14ac242432d8d7e0c3c3428141096212bc3528e251cb219dc483894d023e047443d885b043a173c45f831d062e237c15d88f484fb) (ReplayFast.packedGroup 6 0x142c28484b1095e00a410c842f1552106c0c186a70cb6085633b8083842a21e459a8082842b10bc10a82b391fa241c2c78866842b10bc01485090836060c0a084ab20761fcc3b38353023e111406a890f129a08541598b9e86a7156c43742198266055c36a86d3028208b41f5814709fa12c400f82190e920a7433b8af1083a02c41a98ba5010621e44308e3110cd0d4e46788c5023e218a1a4c35306590d1e45f889f0c3222da196c1410b6e304a10cc025005230048364157828e12c425584ad0ce2177c0ab82ad05d64a746e085fc82af04cc10c86d9028e19c425884ab0bbe13f428187a302ad0a8625884af07360e9c74a41578b76076c0a084fd090a04048bb82f10562055a10cc4fd0a061b3c24a853b086507de0a0801f004a12145418ea482af10e4836414b807a3f420a3c1470c56140c0a384fd214d051e0fb8657043204cc0fb821b028212c425681470da61b5c1a481db02ae0cb403a814b0aea021c2fd86350bda0e8c13d8081068e0e2415089530b42224a1c4c8ff0b3e2212150c2a11166167c43f42a1875e0a821a3c97b12de242492888c085170a2c4b3895911390a2e14588910b36223a145c59f0b4225420a5c21b026608640a386d702ae0f4410d8133028e1b5c0a086d3069208640ed81570a1600ac2788b730295055e25684971b5613846d4414b8266051c36b81410da60d240ed84f1078a17cc017821903ee13f400f832d090a127c03a828b01622aa4136863f0cba16047878143025a052c1c4815710b221e408c890482af1a2c3f987fd0fa61b9c1a3815687132124471811910c90a2e03a86d30be61b5c01784ab095e10742b1863f0cba16047878143025a052c145868b0fe61ff43e986e702ae0d1c476859f1105055e4b3885d02ae22721a3ce5112ba167c44a428b92f61db448a41478762051a13ec41d0161051e0fb8579043604cc0fb85bb04320f4436a862d0b760cb403a82b1056e0504242802f0a16142427e84b1003e12bc2568147016209f42e8828b0cf63f3c20f86a70cb630642708c1485170a2c49581e711f10a2e14581e71212241c4258867089a1fa20a3c6d50c5a16ec19682b10ae6050424281db005e16b45d881471bc617444b7896b124624046df844d2369051e0a080a5030e12b43f182b10aa6051c51b8e3516d6345a0a3c141014a12ac257802500520d1c27081471b550d1e0a080a5030e12b43f18553095612bc0128029068e051e0d7843f0ac6078c31f814707b23c3a1a3c4ad1b56164c6b64219826607dc10d814104320ed436a838907a20d1c19682b1095a0fcc2e883e887e72ec471f43e99b2a13846c943d1803e0094047929106590e261c4857903ed0ed61c483b18da2087a1c4c13304321b4c0a086d706920cb41f5850b00560e245698b7315a10e2636981410dae0d2400f84af004a12b404783c5093e0e7c866432d9826050210cc1330b761b4c36b84ad095e16ec0a082270b0215c41d182190282126c1a484b1095a3a942f68b7f0bf60b9c15c4219828208841138509005208640bf834907d600945cc90db1b6a0bcc70d8a7283ef07dc2dd83a083ef086c099894f043e0e243168bf90bf205041d8862b03b612140fb8b490da22f9425a81410c36163446780a5065907de10d84b50cbe05042848029076e113434687ff0dd2186c46780a5065a1024403847d17ea07ec0f181f70a8a060a1d8c55b128d0e2610f86cb0741087e1d885fe83ef087c4284157877a1a720a5c96b10aa256c44983bd03ee055a099c14b02660e241d8cb510bed0e260a581330bfd0de678785fe85172fb443c427d92da248c4b5885510ea0edc20481fb07110996323826c83c312c4257881e8297052c33884af095a1b040bac26d2219052e25584af0ab60a2c2ad84ab095e052c7c5894c829704cc0a581750d9207841f5855b06f20ec425884ab2076079c3ff824b0dd209f42ef82650cee252213ed03b0ffe1ba43f9876703ce092c1b38141096212ac25685df0cee23ac6e185fd066a09f44288445186621bc44683f707a2243a1bcc4b10956247433b81e70496177a1a1c08722e509f611485ce84cb0c6c55541e18436052c0ba86c90b9a078413e892d04ca0fb43ec891684fb1b2413e8337895612bc2ad828b9f16252a13ec66b06ce17340a080250a060994202840d169621ac35282bb07d2088c05280cf11ce16dc07f80fb061e0cf403a8e491885099625692a1045716ec2708d6d0ab615240cd903683c304cc0a581750d9208ac12882610b760782130c28b12e909461b3840b1c890786099814b02ea1b24115850b096200ac25681e10bfa370c16041e1828212c40f3824b053a19dc1288619059e24a40f08d97066a23c2128c1410a1600ac467811d108e173c19a82c0845705044bb8979125a237c1db8321080238c48da8d97117e112419a88f482eb052c099821b0282142427e84ab0a0600a429d86db02ea25dc4b2852d0456125c130842f083621ec12881831752035410a426192f20fac36d8497092a140c27e853b0282007c46f84851c6202c445f841d10260982115c4610282142c258802b095e36ac11583f51c4a19dc160894d15a6047442d422b82820d04568822587fa160a0bac1330db6118428184fd0a76052c10d8141003e00940ba8961066e09f41a08ad110a608ac2068873044a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85410581af0e523f8c677408381021b540a084ab01ce0d0424a81bb07a6020a13fc19f1fd509f625884ad1b860a12137c11f053e0204255827f17422faa0f0c29f0741047e14f84af095a443414f8931127e198c49e81e104fa0acc345826f0fe6104c7318691023e2dc434f8943121a114c35c411f927a250440e894103c224f42dd84b10956177c418829f126224fc0a0826704d622b447d8697023e246c112886c83c324fc32e868b127a09f414f8931065a19043238141096212bc3388e9503c224dc47d811f023a21b44278dbb0c2e2332196c29f126205044a0832d07d60ccc47d811f023a102c436884f1b762332199c941127a19e440e432d853e250449881410b12163c49a886d0b760cb433c843d06750cb64a0829f1262163c43687f30ece24f447d811d109e1aac0a08619119a36ec11280a50846246c0da890d088e290a188c3bd0d1d0ace27e8503214d0a7e1fe821e84ff020425584ad0e36310213ec0810956311a137c0810956310431382be84d316bc83342638a320f3c2984251862e23c2127c94d12921864467422b80be1c2a112c42f25f1086e1c98ee2826f21e44358867026e079a0fbc8c303ee22dc19088aa842b21dc430831910c907de18e831111cd05d621d842c828f12c41a34137826e219c1f888f6826f100c1f68868826725dc4968323117d02c6058892d04a223e2058c0b1120e100446f40b1880e3912041c87b10c6186443b40818102051c31680830ce21b2c25784ad02e9020e27e85030f4604cc0a38137042a020c0a084fd003e00942428c13011e07dc058845b15a2106c13e40b18106007c012808f0266050436b85790162029410d891d11f2047c435421b843624144a5811f10f1086e04182190266051c10a82b302661b5c04186650102051c2f782bb11de0d241368317023e219210cc8a3115e047c43040b18106007c012808f02661b5c2bb8147042a020401784fd096212ac015826f0162177c32585ef0cba086410d833308ca0e1a10dc075043625c446e8905169e09fc12790548437050400f80250436118c1fb91f111a209ec18e8348843324b449588ab11f2232c127825103cd07de0a08133028e04dc10a8c130106007c012808f090a076c285802b03ee0864162421b91de0d2418e88c2843304cc0a382150102173410d81410a1200a4052818304321b5c2bb81e306660d4c19b83b30d1e1fcc3b3822510ce21f440b8868844b08941f88ace844b12b41158daa843312bc25686d107fa443210ac1410b761b5c113822483ef04dc0a3813315e23a7c0a08485014a0bc410a8440826f020c0a385cd0266086c0a084fd003e009401484ad06ce0ddc3a4813704c628940478b790292121405881870ad104de0a3874906ee19e40418081005e04cc0a08025026e1b5c2f38419077e2b4424f8db516fe3a9209bc14109fa007c01285bb03ee304c058808f084239ba041c0810bea051a040c1330282007c0128083010204dc2fe82190daa1b4c1168157011e0cb2132c86110d60c8c43b4219843200ac28581372546051c33884b1095e007c13292ab14c1099609b84ab24e504de14f82b70282021c0408083028e04cc25784ad04ca04dc1348677073e494a132c147096209941a3c4ab24b10a7e13281470102020c0998141096212ac98d925904d31b5436983c5260d099604082190106051c09985db05620abc09b82650db216ec1964265828213f428186cf0a76076c7528b7f020104de0a086d50da64c1c1cb85e6810308640a38133096212b414f85fd068e051c13482650cf20c3c07b84b1095e04cc14f92a30cb61a443a4824b0bfa086c0a0801f004a00a425683390bda0e8c13d8081011e04dc99f897b11e62164406807709c232b209bc3bb026e1f2a134c133028e0a7c18780f70432086c25884af04d2227c46088b70cf24a8c2fe865b069a186445f434d8d2222dc1878141069a1b3c19c88b3114214b4406434d896212b41a3cdc106990a7e0a084b109560d1436a8671055a177a134c4ab0056007c1379273068d099610c81330282142c255802b003e0a4c137927322061b5210cc147095612bc10c86710ac6051c10c8671096212ac099826504d212b42ef82670bfa050419885ed04f64a8c257830f01ee196c34f869104960ddc14f88c11142229445588a308ae20aa14fc29f125624744fc88e6853f23841d9829f0e821d0c731877d102a1ddc41f4353923e24bc2d0888884d313f428187a304d10cce45888c10b4221fa14ec3190646239a136c8af123a0c5c47542698266099436c81470962086433884ab0bbe099c40c81f684cb051c25882190ce212ac2ef8267010612b460b814106820e441ce8ad1093e09b47ca4219810604cc0a0850b00561b54369822d0432299c55742198282020c09986d50da60d0410c84ad182d0986446885f0b1e226a10cc391073a4c1a0abc4b1095a4a2c7364083828e04cc0ab86d50da6020c10c8141045a099c24a84891552085620d80290a1210bc0c184b1095608542ef42198daa12541f581410432176c5c684f106b20cca10cc4b1053a092c1348b9d0432079c13089788433241c30c8902810704cc0ab86d30daa051c258801f25460864323808325560a72041c35f028208b4284842f217a099404142198266055c36a849509121b4c0a0822d028e) (ReplayFast.packedGroup 6 0xa3c0164133873a1af2096c4e51bd9047e56c901f1eb603fa08dc5cd0b2e154c89740b187ba06b484482c6810710c424f4081a3f64a7c753402b84420892012c2d9149d007e0158083010200942d9801f046224d2040c081095612b46d684e51951020e2568081095636b400f80250c5602042558daf003e189484587a90e063fbc312908b0f561be40588e7f010502c60408141095603446964083810212ac6774025804a00ae00f8081095618ac6d74025804a16ec0418565004a050428584ab005612bc7ad857b04260a2c2b187d90c822bd435e4083804a16ec00f862d028e00942d784af095a25442b8815b10a629ec44888110a36128487087ab0f521ccc3b086050b46116435c880b0fee0c444b140299d5234e2012c081095635d200fc081028212ac25780250a0612b414f811f03c20acc2dd80830aca15dc2b88a7b025a00a409b87fb0f2a046c06781330272007c6428b5301ce02c200fc11f056602040f085bb0106159414f8577005204dc3fd87950a0629ec012811b019e04cc09c84eb0a321ffc37485ad028212ac00f822b18d636d45a9808f1a26039c1498de50c4e43841678dff10ae225c3d88c3320b104e604084ab095a13946b88fd31a5104ce04084ab1ae613bc7e98d2a82370a7c08f81e1010615dc01484af095a02042b8812d056616ec0a084ab02660cd4058811b029e0a4442b411b853e047c0f080830aee00a409b87fb0f2a020408d84ea826f271c34783bd10a1046e14f811f056607842dd80830aee12bc2568571025a00a40998141066a02c453d811b10ae214442289c70fe61ffc73186e9026e21341db884503e2210c0a081390642211c05292f915d206d209cc44b028212ac09c847b038e0fac6f280d1037504de36786c910b6217434984590d71046e14f811f056607842dd80830aee12bc2568571025a00a40998141066a02c453d811b111a07bc0fa886f123a0894367824e8237047c014829f056607842dd80830aee12bc2568571025a04cc0a08335016229ec08d811d026e055c42f8885233e10f444986171101055e0f085bb095e12b408f80830ae204cc0a08335005229ec14f82b30aee04b4058813702ae07d443588f9233e10f449186171195055e1cf86cf0436055c4338aa91cb9055e0a082250856231430c8906826f225c43b890303ea24a4215821a8163020425584ad1ae235cc05884e51292215c55991c0826712bc25680830ae20e8c60b4029895e12b40f080830ae20e8c53d8577056616ec14f88990052305c42c89751296050419a80b103de07d443c892b043610ac08e8904816302042558d730c4e358a014c1e1010615dc42c808114f622644ba82b3028212ac0128503019e02c401481f512560d141484029823e0acc04081e10b76020c53d88990aee21642818025019e02c409988f312ea050428484ab0052341c5a982b503a2358c69c831502fe06bc97c88dc826702040a084ab095a04041a2892b03ea35c49738d728163078408f80830aee21640408a7b113216ec255801f004a023c45e8077190a071c635408383c2020c36486c1053e15fc15985bb023e0504285802b004a140c09b80b102ae059c2ff813302ea029407d80cf202a085a0f4d1e5234505d618780810d921b042dd81410a1212c425584af004a140c01482e301f6033c10b81831c4a19e41e9886710f621ac43c832f10c904ce0a0810302720294099826d0b1e09920b3c1410a1200942818029067a040c08080a5019e085c3ec818282af02c4041829f0afe050425884ad1b8609f419885fd0bee099c1a140b1823e0acc0f08081026e020c36486c1053e15fc0a084b1095612bc2568b8d1b8609f42fe85f7041a0f2419a80b1057228ec2ed8e25087d04e604084ab095a325c6cd84e51b3104de0f080830d920a7c2bf8141096212b404385fd1b8604e409b929d03ee051a09bc141053e15fc04385ff02ca04dc33c826b06f904de09c84ad0962020c0a0829f0afe021c2fe8dc300ea078404086c90d8216ec15984ab02ce2ba40ab817501ce0f4c0da813710c105d62818025019e02040a084ab0b16416c052826082af0504281830f02ae162c052821882cf12b4258808302820a7c2bf80870bfa370c0ae81e101021b2415985bb095611b40f480db028e055c14888b682af0a741288928828f02042558d9c827312b4258808302820a7c2bf80870bfa370c04085ff02ba01d40f086c10b761424255802921322e342168219026e0f4c55d8ecf030605fc23381e8826f085443d887922120f5a041c29f0afe050409c808725460a7c2bf813902ca05040438083056609bc0f085bb096212bc74a85ff1462020436781410a1212ac0148671028e2b34125906d02ea060c55d813682730acc0f08083053e15fc13785bb0a12055c0b38393027209dc66b8acd0ce2087a13bc0810a1212ac014817f1576217c43885a110f9059e25681e10b760a7c2bf814102ce44541c88c1682af12c42578e9505420e540b34083853e15fc159826f03c216ec0a0850b0a1213f4015801f0daa020c0ab83450206445499c83a704360bc48bb841d08561a9c5a6827682af12b4041829f0afe1b541e381e10b76489460b4083853e15fc0a080870bfa050404380810daa11bc0a481e10b7616b425884ab095a370404181571aea3674100819b1aa6)) (q (ReplayFast.packedGroup 6 0x2e2c69e438785de06bc12042fb8fc21454655804501a2018c767808b0be20bea095c03f059604aa1bec01118450d3602280d100c60d321afc06301a2011487384fb13550d36767808b0be217d42ba8a0f13e213344fd428980520a241af834d070e00a402f85b51fde2ecc1be87050fc2182c75f92fc87131ee40d781011c250e1e014805f002631dc7548349193d0df604b8519094a3d347f7435f80520a2487f8ca906be32741bbc1c318e10d7e28c80290b6a43841af87aa86cf1a0434184ce86bf3afc28c8dff0b6a328c7548c7d25ca48521aecea9193d09be70282c2833309bc3f0412b833204aa1adc627176505562708059006e41d48fd807d02aa12f21acc01b20a50d4e2708f2b008618ea1a6c4e500b24bfa1a4c05f03421c2c1a3d02d205215949064345806a053c83a42fb8af215d44ff42898ea600a213dc0990e6509de28e88a8805300a46bc422187c24c12106c2eb234d04de4d18475132501ee0d2803b043d00a6110828917e20a2413b8029012a088415a804900f608341878519094a029c686805f1ac200ec84282db0dfe1bdc37d8e790e061e440fa87112092376c17a84551812301c1a286250bfa305c2f0827b07220e7409b84d505f6438c08281350e96052439781a506d204821a2c27704420ad4948862d0b9a305c30e8623048e180435792c11add0ade326930e84430a2401482b7068a00a404a85191ab600ec84286f70df206943d582210a6a281440143458052146431388a8828b1774748401f803e05121a0c01f0d350cf600f850e805b007c01642b794e2401a014c02919a50a7614982a9056e0c9c7888f5085130a7414442b38b5e29e214ec7f11ae90a3e155804709150a26014852b1c8e33342d78f6284db0bbc12082ab13fa10847604269a18612e2112c37f13ad00a614e80291eba0892128c25113ad089614e80291c1a0ba46b4802904da08941474029853a09b401482b31af20a241778241035e09a46ba4289808a029c1448bfd056a0b8c8ef81b70677379c046809107c64c32144c4e123be061c2ad8a54805309b414480291ad10a2613682891a7208946b44337a1aa42b2136c29d04da01ec64383371eba384c0c38e0d06760ba4641433b8516320214ec29d01ce09da19bcc8509c2295c632429d9ad20a74136852b0052040219ac18704fb09bc899402984fa35e401482b30c4e451c28a8eb11956173402f84a5012e358416782e9066a18047af427d856635e404b914704da09f219acd61007e3ab2199c7c30f7e1cf43889282853b35a414e826d0a560894080432f85a6189c27b86af0c4e3afc73386230b9a13242a9832d8b5e1642188d1410d5e1eac75f85af034e165214fc6af034e0a7a112c2251af20acc6b782d30a2a189c02280a719561f842e685d90baa0c4438290491bb606f417a8c091ef6157c99743119cce48fa159c26d1a1908966bc86271aea138411290ac8543138491142258f561e1c112428b8c4e0a2a14fc519053e14ca134c2691a710a7e3d587a91d7e4abc2ca426983a209a214ecd39051235a4147cd390c4e35bc0ca828b85a609ca144cd69228e09b46bc809904fb12943138d0d1aea017c2708b13215a42346b087ab05ea4764399426d838609b2137c55314a909b6136826f1c1a0ba413e42858b5e165213ece13030e38341648d691ade189c139427780f6322a139c6af15b909be29581db1ae909b603d80d11915098e3df8711024909462b0837e842b1c0c3c8826320910206128908280f701ec10a80351af2016428c84e50102334a128c03500b212943d481f50f5209443c8868123f509ae73591e084cb409c8f0407b842a35e403d84e51806301c1308d0c84c7167485b4261a106094604b803500b2146427284a50f561ea43d687030f221bc46ed904923f642dc03e828308aa04d414c87650fb6178c2e190d2844b3e6c6ba407b838601ea10ac21500f62fc46b042178ec60a0c2729159131a0ee459042159aea08546bc87f119a508566ba8d7900f6085431284e50449085610b82ad1aea139428c80370429085e2728d5d042e189411242178a3200dc272876322b24a6c386407b9af2016428c84e5042e01ec01a82511992020616d8ea122a227cc0404251806a291414b8a9d22b101ee6b4908f0f561be43c38f1b198e0944019804f211e1eac37c8f1b1746139428c87a90f2242dc3d686f10f621d543b78e670c4e1d8c340805922b201ec1498295053604c42ee82431d223b6c1398ccb187a0d9c16486230f061f6c3b284710652113c208425189ca3e6c66642179af2085c1188d68844314ac6b542179ad235e401982170c4e456414990611ac1085e272852b042e08c46b181db23c2409c682421789ca14ac1288d63042e18941104217806e356c28c84e5042e4562128c0330c4e13948ac87c705261eac3c38d611d1e173425e8d74849f00c401b8ccc846313944f2812c844b16bc13142219ad6098a10fc6af1005086e0d48f168433160c0f08580842f0a4c10ad2030e19083606d8c8a83ef06b41ee91ac83eb0d6c1ae86dc83e319ec1e0837c83df10dc822412f88aa04bc24141e18cee3bc20bad1e722ca426c54985f10aea4bea0b3c2e91c19055e0698628828f1c947b6412b86d6486461141258256000c0924141832e16cc83f41398ece468a09bc01f0512) (ReplayFast.packedGroup 6 0x132c00981131f3a14547ef81b1170a0cbc6a64113802e026c265801309ca32740a6832f194502060d38272802f05c40898081002e026c265801304d6044466080eb03560ebc16c81a720c905c604080170222026c2658013198239ac7cd8d128227020400b81130222026c2658013035601d466083488227044c088809b0996004c6608081002e05c49118d1a82e3275419a41138222026c26580131982020400b85191a2648c46874081802e026c2658013022206ac70980eb170a330468c8c710462348200bc09b0996004c00b80810226099408881ab01d6384c8ef8ca88227005c9428081822206ac0758e13010200d4088805f0a3206ac07582e3210e02a427f8501003600740bf82c1037a0bd457e908d05260d72040c097266a363a00bc01702e202046c2401782e2423c3d486270ec6017c84682f70f5a1bc43d58231012e129486986030bc61f5436f8033022a263400b811314a905c60b881110a3216bc29887ab1d52365c35781a7264105c60888225170a3aa40b88ca2844b146431385330f561e1c0888ea9044a3e6c6c7422593aa369c0b8c627053d04b6118803300b2042404c84a5211e189c3d58763002e171414087190fb6178a088c09b0996004c0888f650259044604d84cb002604b491184cb01d6044417180731a7a05c463b9193044a352a0b8c1c319fa2f8c5f38260822304b491184cb02e201ce0758e0b0a023e0c176804b0386090c79c8f9f05fe194432082ad1d8239bc1bd8393022200b41c2807282e33ca4654805900660b8c0e18d2d094a04240c880eb04a2373c0d8801d210e14040b882c505ea0f346ed8dd3163109466d38d8f044b0b64357836b02ab270c23a89d0825b04b491181551d6236720aac1551d62354a0aac519094a05543d586270a65055638f8154833316d4014412da446026c2658013025a066407282510a2a18a46cb827d044a34ea128c0e51afe35140c88f69132e06c41ad8d96833336740cc8d3b18e6020467c80d302ae384c6cb81870fc215841f5836b06fe094453680a505b22c020a6c1b10fd904b604d84cb0026488c0a6812d070e03941c585150c5247b467b822519f50e1e1b483a101a6055c6a18387046231d21d0ccf70462318a1c5d23b19f904b60a6809b0996004c9118199025909f60c8827c870f0dac128c2510fc106660c88198825b1464096923b1a2600fc0728045032204248a686271a4614cc357836b0f563afc387859717c20482096cd8f21061eb4378812d19510cd61188c6a829b026c265801324463e740a68387066a30d2112ccab06d617641124387829a03940228627229a0a7c6a5414d98fa017c252803301022f645ed8627211e42348ad898d0ec61ea44cc82f705f20a6c0a6860307150da663b82311a790d7e98990e686bb1894835435ba29e4c52040c09701010d4e3578590869334b46388d2113aa03947b08d18868f03948a64217806e016427285190a66423410b87a9255e419a1a2d21b09e90cee27084e518d509ee2ee8e730562011c031834482df180413d4155a2ce09ea009c16500520554009816f0052059402790ff0bba31841588e7317e214ac07f833b012105be3a98cee802700a4758834700be004c28c83490ea6354c1d88d9d05da039c0b7434980be1d4c8ba8ca8868f1d4c696416f870e0a3a0aac1650a3200a40b7815521fe16d463085dd01b639cc672855306910d1619d8e9682df00a475890ff02dd0cce1ae8c7682df070c28c852b03b63674654833302de03441788d53035e1d3a0aac5b5049614ac6778f2b03b6287c3d587a90f5a0c3c63087870f221bc40aa433b9d22472476d43339b3a37fc6d3416582ca00a4115c05f033608aa15bc43b0db503062e680c0853b189c672428985c20f748aa422b868e08aa0b2c28919720adc144816501b633920b2c2b706660a24014833b0b6a146487087b30e5a1ec43aa87ab1d7e189c0538cdb059e018c0248bc3033640342a984c309f60a7474b814902ba05948078202867700a4144816f19890cce1448029066632cc1a98cb6866714ac14482b7171633ba15bc02905120ada17dc3690e5d0ade2da8c61068a336a14ec06305390a2601482b705121f842a9925a85130adc144833b0a2a00a42da851919560bec3f085cd06be0d6c3f085530a2a16d48118ea91b2e00940d083330b310d6e2a9835a86bf1f842a985b50a320d6c4fb8cf9242a485c3dd435b8b6a0d2687087ab033640ba19dc515005216d428c82fb06760d248118d0e869337fc1d0433b8fc2154c2da8cf7031a28dc4fb8d0e856f00a4144835f06b60cec98c82b71d520d246d343558d5e16d48bc87ab1d7e3aca15bc02906be017c00985b51a8a0ad415b8d4b05b21abc0738354856f00a402f8013008a039c15a8be9014e0ada19dc7531afe017c0098d3d056a039c6088045014e0b8c19d435b80be0d6c01441178c1e045a1afc35f076e0ed21c3c0e7070d0d5617189d113921b3c3658354876f0d4c1db83531a590ede06d8d9c86a717441a943b58ea60e7668980db1afd0d7e1ce89d506be14641d8cdff1d52369a1d7cea91a450d7e053839d13aa14646ff816f1a9633f45f482e906bd0e7628c8dff0a5605bc1ce83a117163aa46c3416f8a3216d487087ab0f521d8438f8dff031a07048ed816e87433aa4688439d99ee))) (q (q (ReplayFast.packedGroup 6 0x35ec302860321e6042c245c55d0dd5120e5bb90b10d1e40ec5ba83ab1c522cfa240c2cf05aa336223ad241218a17345fd447182be39d2060c6270352030222ec49708b911ae28a80e508a9117e0ad856f1eb5083e294806d09be2f248518805179a2ffc1848e7d041e17c41e5445d9d2a3ed222dc04705620fda226c2b10899116603485730af213742f892a487f701143fc41e18a2a14a43f08dc700da136c2f4910103c215d42ec8341868215cc36986a107f60cf222accab2602473a1f9c4d715f23a4c2b685eb0bd23a5436d848909220fca229c56d179a17a426f8e95172212242b986d5098e1aec79641eb83d648d2227cbc5209511367d48548888b17747ba443f9b2633cc53f8da0887b06940c88cc48867063490490191d6910c67548358885f00f488f442d9a4e40cc651440ba4ee009c205442b89f64742214c0ff1401107e6968ca91d3a354a087c1ad021d10760d68180883700c401e8ca6883328b45b0811d1675102e328840a87f3006c1fc43d38d0a0f4a0f0c68903c109b6073826c84934a541244043808637da209c317153110461d688a6881719247464409870e36aa203c0291aed04b60968ce08803069c6d243fd9b3e271467043fb8d0a1a8c32d854f0a9a15fa1fcc551003f007c2b843f780d2389a1acc359256e342a1fac3591a0e070467e43f380d20fc61eb83a887d3135c1d4cff7208e0ea21f2c54b1f150f8e00d8c3687c30f845408a4b062e29a21f0c3e106360c6452343e194820c8c53143d78d1244b21e9c6731c550f460cd838a879f3aa46a743c780a63eba1e0c1a70715094e4c9899d04a6263a1dfc06d21463f0c08143bd832a36ca1ddc29300f109fe029827e877307442d79068876f28bc06443b58a3a071c2d985a4876300247f643af9efa43f21d0c5b5037e49321c8c57114d50e2e2a487e724110dc61b581a306e10b3616b82cc870f16bc7749140859b0b346cb437b8ab60dac1b8cb1f02510da639f87c486bb066c644435b9cde36d21acc1c718190d363548fb486933c3c8f84347850e0ae219bc1b11b550a7e3ba841484fb00dc82784bc842f0b7416a8d9682df0ab49384155834a189c16a8707014104be16e85b5068d005e1588161002e0d646fa40c185aa028437e8dfb0dfe39e406090c480270554009412d8352365a00bc2b1008e05846da90e300ce123c1b883ca8027005c0f684cb0025019602382b102c2019404740c18182490208fc5590aaa170200bc017025e047c15684cb005205bc31292dd19de005c2528519025e3ca463084e5025a32e41878bc1177a2c320b7c017094a146409784cb0052047c7948c6109ca04b465c830f17822ef4125821717e233ba096c16f2479047e00b8bc3177e132c014812f0a3214ac0968cb900be09f427284e118c233bc02382b102c217748038e911b6a43d42a9856119d6019c1bd82810bf60e3c3c9811e84fb005c2658029025a32e402f829d025e1464299908d0f560bd413e833719dd09f65e18bbf009e401c0d9855322920a04675412d802e3394097852b03b633bc803827d0aa6423c3d5812d0502331491b8cea82df1ed41818cc502de3ce208fcf55023d08c60d683e10301085663080db197105b664a80db1a3105960b69048825f005c097815519b504be14f83490462132c0aa816509ca420c04b803500b213940f6830f0a3212943d487ad0e061e440fa82150de2376c82484d3221e01f424e85bb025e2d5214fc34909ca08c4265815502ca0a7c06f85bb0b5e27ba1a4c231099605540b280171e5231821a3c19f06771abc6274335893a3eca197c64522190a861b581a3024908c6150823102aa005c672430da1a613da162c1b31d9909963548a8a846305541184261833e41fa118c231002e33ba118c26504c2132c0b28017046209f68f68c6084cb098413284cb02ca09f414fc017197109f60b0827c85033afc52e427d80be189c00b85af22821eac3d48ebf0e06412473d85bb1f2a06f466285531e2a09ae1a98cea84cb08c400b8c6084c3005c66d4171807229e20acc0390b6629e20aac0950b5e146401c81a5217245147d08a050ded04468a99140817310bc21d8fb480e703ac0d58f98802f026c265801300e6472c00b40738172005c04d84cb0026132c0758f99035601ca05cc09b0996004c08880b909ca13846544111802e04440d58cc109ea3aa41a285011dea118c848830d1d823a3c1c8922c81733ac400bc09b0996005c00980b91eca138427281551b9e011465441559e5203ac27084e50a56132c6478a3b06d60b6435782e302a902e60b880b90136132c00b801304a213842728c8f192e0cec16780d319820da40c88159193e06c4174899082b3325c313815882e3026c265801302e2094658d806582c201947ca918b1eb50896022834682e302e400b84e109ca325c0b883eb1f3a0cca0b8c01709961384313852b062228ea0acc6af022716bc7739140817302e404d84cb0026044c0ac91ed1a41056604d84cb0026371c31387e10a2a3f7c0d8834d065e349a05cc05f002e026c26580130226139428c84a502e211ac28a8fdf0362365c35780e51c1a025c1648187170a1f842a9804d02b22b742cb852d0f7641bc3818dd50c0202e458c82f5079a0b1c0118b1a82b32f7c0ac81611ef606cc94083e5058e16ec81e41718136) (ReplayFast.packedGroup 6 0x401c26285010aa6189c00982a502aa33a40d38386854b16ec24b92672291023e2dd8c27200e117c27d85010ac2157c96e8245055e0a9404783970ca63ec435e84971c2e1b4a100c14f04010ade2bc90a109f6473a132c4df179204aa11cc3cd1e85083e0d4847483df06a419d41d783ae0f6c20e412b8a5244045e685730aea171c1a082188057145422a4027838e3b1a00fd1cf09f6012474384c6801f009c007802b003e1f842a98dc70baa173428a8c270abe04ac08581ef1c9e0b246ca8297047107be3f08553030e06c40d58dab0d5e165c3dd87031ab23a74699410b9b8e176428a8c27009a034c0ab8e1306fe083a00fc01f0fc2154c6e385cd0a2a309c08581e1809a2f240f0410b8202042c7098053030e40a46bd401f8a2a309c3f085531b8e173400f402b801e3ac40078027005607bc16482d3066e393a0f7c027001e00ac0958d95052e1f842a98dc70b9a08f40a681ee8473317462c845d047a07be6d5815b86d6069c1b4412b8fc2157c2a98dc70baa17345ca8c9317261174167823d1b560dac0d3859715ba1f0c39e8773000a0c8c20b402b8fc2154c6e385cd003e36c46ca8d7b00b20a5c0cd814f201a1f0412c401f992632241ae900d0f861eec3df873d1baa1c44867812b2439003e007801f200e00ac6138501048a401c2af856109f6117c96e82af054a3164047c5bb09ae196c1fc83a88057154c0478cf4803f003c0138cf5195e007c78d86fd1bf608f462c8d951eb208e200fccaf1e36040c37e8dfb005617342fb85ff0bd60ae41e48d7b032e1cd40a78615130d003e0f78027001e32bc2ee804f098a1404803855f0aa616ec96e85f7054a1a1c11e8265176e007c7ad815b20e6123415b8fb52062385c9319148803f090c00f42659e361bf46fd8f56847b1aa43578fb5092e36aa0b1c39302c62f1a007c48103de009c657800f189633c46c88edf1e360a5c0d286ff0df61bf439e87111bf608e42a983710b2e09946d542398b763e540a4815b14ee17342ff931b1c05003e01381ef195e003c2a9855f047216ec11e85f70bfe0a1c15c8393072108f62e685d507a908e628f8f1b0dee1bec3c886f10062157c02c823d1eb6052403c82930bfe173411c423d8aca15c426a83930746178415c85fc801f009c0f78caf001e17347ca85f70bfe058c1a3400f80b2147c252848108a633645da8bb9007e0a5c2dd8f950af605242b287cf04b2151c37786ed0e6e1e44002825b09aa0db4007823b047a178c39987d50c0a18f2229c51f00623c6c37b86fb0f221bc402c85bb1f2a4b4c2bd43d589022edc66c8bbb08ba0a5c6d589ad0d5e0dac1b4c59706d200121e2cf950bee17fc1438342847329dc6ca41ef804e040c25981ef0496177480382390aa627c441a8a09142242c433087fb0f361e542e984ef09d2180c8eb86f70f763c6c9988cd083df009c25984530472120408189cd05e60fac08189cd0bee17fc1ea8a11050e4c6c15c81ef0bda0eac1e483c50ffe193c4c389ed0dd21af40a7909f1429114e01385cd005508e611c8cf4805735ec6578cf51b2a053c53b4027804e00ac23583fb0fc2154c6e385cd1d62042c6bd81c7265a3b1c0048dab1dba4072015c027005611163f08049231d00ae013802b0889042e6858d1702161f0c3dd87bf0e7a375438890110256114a015c75f18ba00aa229cdab1d523402222cdb11af608ac699410ba662342a015c51500923dec3f080d100c63b3c84b82a9203e15e44d882b6804f11140158481004e365467a803b18b2042c6bd83f382c20fca085cc5918ba01a402485b1033e41dc6fe8fa10dee154c30586af239e48a46d584fb1a662be40858e928847114c2f58348804f009c67a439b8c163b2a013c02b004e058411cc03922561bf46fd86f7012a35ec5b68db0811f47dc6bd40278056009c5d08553007244ac37b86fd1bf602546d891d7034a3dc2013c049004e03fc9408481011e154c2af801f04721602047c049011601442bf85651af61c2c69940278092018c0478481004e15fc2c08553047316b483d40278552018c0248027005a08e42fb85c90bd908e611c82930b9a1ce46ca402b888a00ac211839a87e70fcc7ad442382c23d6c62c83f38b762e8402483f7055201a4344856f069212347da82b71ef6385c27d83f2873700ac0b08ba11eb6157c2a981610902012434485730ae20e4c1cd839f0286438c1498cf5007244ac37f86fd0eaa37ec195846f1c9a061c1a6859687f3123415b402b888a00aa0f8c73b03e2023a1eac9f1139a28442778e4b03dd0ade35d86d880571204024807509660fe42778b1713e20bcc07f875f00c600ac5e684df2202042e2f5856f08a60d22015c9f109022c5c08585ad0b6233440d28a8700560ada085c481162e0fac5b3810b19e2101c0cf905d21b22a1c35589c7036a108c3f98169168a1d9c1ea410b96ce33d408587f321621a3c81d8b65075638a459d43f989021e743fe83f90936123c3af8bcd0bd601a426f8049220215bc1a4845305e62c944e38b1c893703fc4e68a1103df42c4347868b2076197c50483ab13be07bc50943f987f2123e2d88d7a87f31e64240848f19e2101c6248c4d033e417486c86ad0d56154c2ab8e730dd6173430187d0804f009c1fc448f8f3233d4085cd95012a3f6437b86fd0e02475c6fd8c5b18ae)) (q (ReplayFast.packedGroup 6 0x10c0aa81330096472c11e82b1254a052411482f10c4e45043d5870f1002156c0208d088453189c8a087ab1d7e40840f5cf031add04ce0ed804302aa07ac0998c1304520f6c31382cf05d22732114c62722821eac73387a90a3627c4273822906aa49042e88c7e84531c0c2168c82826707ac02181db02aa003c1dc83c50362189c8a087ab0f0e09a42d784a302662b9c27384bb127627c45b18a870aa6163c186822916d2184420c8437162d04ce0d88b8702650f1631391410f561e1c1fc8c8d15ce139c25d85cd0aa60f121fcc62722821eac7338ebf0b5e49041a985cd0aa612d41e2c3c513e10ee631391410f561e1c37942698b5e189c00991410f56399c3c3826903620fe46488d15077248821fcc627059e174482586230b76163c54b42698c4e45043d58e671d7e004c1348f031b1109a63138a230ba2490465041eb8086076c0aa81eb0c4e45043d5878704d21bcc1edcea91a32189c6b083d59012350a134c51b0c4e45043d58e6704d21e1c3798d8a84d3189c1aa92410ba2358211ec62704574bbc01441e38052004c31382e91d52078c1158d1519fe0b3c0e08ab88457004c3138809038e34fc1678ab883d709440aa4043801e36bc0f5822b0086304c0ed8155047a128c134804b05ce02b428087df05ea148c6448027038e36ac05d8ea90e0a1c7c867423d9826076c251823d04d335ec29180972066009c0e387051b561ccc1748ea903c626bc30689a6847b324c64482cf004e071c6d582e91d52078c4d34043808607ae0ed8d328087010c0ed822b02aa32bc0f5818703563e946ac41eb84860b9c27a83450a023bd47f08463232e17f203fcf030fce3e6a021c1db0456055400781eb18de345c14b82cf0086076c5e8807f1b5606c4099cea9026501fe0ed83c11a2d010e0ed8d170ba231bc01b8d2f0a3e138c02c8df900861e143c787910dea42dc03f8565029208f42be8553023209a20f5c22b02aa0f6c6d5800f03b60f540d882e91d5202fc099c4970b76117c7da903121da1ac49398133263607aa1eacea907f2324c6c88d411d3a1c0c1ea43f99d52174420d8def07f2355220dc5d118f60fe60e88f4487b70f046ca43d589c6490a1e0c6af0ba2106a115c00f045636ba128d33304a108ae11581db02aa4ccc1e08dab08520f046d58d7b0b62071c754924d1ab10f061ea8d3286d317441e0422b83b605541158d2f04a2101c2d881c7004e36ac754924d1aa908ae0ed815506d208ac1ed83f91b5610a668585b11d5210c49268d0087f3342c2d8913f0f7e1e2422643db80be4ab46bd422b8456345c2e883db08623aa47a28d0087b7345c2e88d0b0b620fe2115c22b07b50d6636d84610da508ae1158d5f1d5217441ac8f451a710f6e6d583d5804e35ea1b4c25102ab0f6c1b4800f07aa05540098cec87ab0f6c1b483d5011d0f6e1ed8cf48837069c57043db85aa0f6c0078dae87f326b41c543dba1fa1bf46fd87010dee02540ed84a306d20db48eb8ec30f4d0e466368f9486d3106c1ed83f907220da431391410f563afc3c3841d2042334a20ec44f19b5106e1c883f900d2116c2428dd887f3003c67783db82aa0da21c8c3690c4e0e4475283d513e2139c63040658b5e01921eac51b056700f41594391801e33bc1b4800f0a3616bc53c803119510da600783691b5e33d41b8c1db0946120487e86f70dfa37ec699836d13310da61b48069001e011c1588dd91b5e0fdc242436d834a0e042ad8f8486d3003c1b6836919ea36bc20d912b0dee1bf46fd8caf06e21c0c8198d7a86e34084685436d99ea36bc20d912b0dfa37ec0d2855b047a165a1b4c1db1b5d0d8e0808e13030e0e1a052c36b034e276c58180a514dd09fe018827e86bb2f3488085e90ada11721a3c5bb16c501962dd8a00801f0d1c1ae8065001e1f842a9844500520ade31382b6868f019428a835d009a003c3138eb10b5e473c65584cb00ea12cc22c834686bb0d8c032800f06d200a4313835d0fc10da6007806506c63ac42d7851b21c21eac7338ebf0026189c1a08369029a32821b4c6270a3643843d58e671d7e0d043d88755002605346c482cf052e0cac2378dc70b9a0d34311436380ca003c313836306d2040470981870fc2154c1c3436980ca003c0a685af0fc2154c313914106d21eac1498ebf1cce4a8c19683410d523ed422f85fd187617ac24643698c4e45041c387ab0f62061c75f87551c9e0cb416486a9065611bc7da436383c201921a0d24106c60d4a032c00f06820194047435d8aa60ade0cd8386811f004c679406580ca023c007862706ba03fc15b8f9686bb003c2d78369011e0d0403280a70c4e146c8a087b10f521d543b082af06ba0b3c66d435da20215bc17a84df064e0a4c81a92fa856f03fc02485af056e10a200fc01f260215d41ae8caa86d3482c0474065801e023c03285af00ea189c00984b30b760d1e5b189a509050196047834700c90d7627d84d8868f012451483f2811f003c04783410026040c6798c610a3616bc87087a90e061d84669903322e232e21a0c155001d0cde28d803105650abe880916f1ca9023e00782af011e004c313851b0b5e10fa157c00f011e16ec31382af05e633542d78b22855f16ec24b90310d6e146c2d7914114021ea407e87611cd24402152c5bb1f6a3c842ff931b1f61023e027808f0bba) (q (ReplayFast.packedGroup 6 0x346c6cd800f0c4a05840098d9900d24ccc6da8cdf1afe2e0c01d8332802f094406c8ce5266e03646718d1f1852003c090802f02c207346c18047034a012c00b90b51b3e351c37e85211d0237ec1b641cd81b23884967412182c207640e680d9001e1894090914b1969048601e8121008e012c0098d1d042e3d3a0ecc1cd01b233940b084e103b2011c0258da083b3003c3128d7d248d073606c8da28243365c01e8d7d1e9e1e34687411186d6068c09040d984a20a441a6828d001e1894088800f175e018c06c802f0c4a05846da8f690b762e845c1829303b2154c0e6823705ea11bc24b832519ce0a043a8434d852233bc1488d2d051a0a440078625002636b403482d502c236d478c833285230d34146800f0c4a0d3c0b08ba11eb60f94148434fa2821eac3c3841c869b003c312828d034a156c1c343338b5e2a22146c25105190b0625a9240851b36bc67a8161051a01a46da8370852316ec0b08581056236d45d0854b175a3ff2146c5bb231a0dc2134c707210907860098d1c825b064c72b80030761029669992bb1ab102861ac87cc80cb2cf40504043a616181a007c06500860294007812d03c208f20e0c1c120223b4c6ee4065801e348400780651ad2029402187e10aa6003c6178c2b00b64cb46cb80091dba48aa132cea91b2d029600780a503b63672052c00f008601946d180a51b2e35a41328d1b052202ea132ce8b0b5e071c754924d1a9102ee404922a814b02947458d1a814b35a489887bb0ec20ed43418c2b00b7148c2d881c7226206843dd87c50e061d84914872d1fd2016c05d85a90c0a081c02e90ab08ae0d3a032c043001e09a475882bf1b46029402687e10a2a371c2b082650abe154c2d785bb051a0b046cb849721da0192160c6af065a1eec69083bd1a910a363f085610b7606ac0a68d9706fe36141b581a714dd02966d185af057e004c61285bb1b8e1f842ec855f1d6201946c08d9706fe0b640524269801e09a46ce8da32446139c64e426984a2010a032c5d508b9010e0078ce5008604b4032800f04d2040c11e851b057e35ac6b482c100da428c26f8529100a44045e68bff037a15942b7856d051a12442f48e950daa1adc2d58fe30f910b0628d8c9d04fe3482134c043025a019400782bf04d208f41608049220215bc5e684df00c6108a160c1db053b146c6b185b31c7245a429a426981fe08f400f8d6b0a3645149928290847b004c6d042239c824212021c00f0446010c0968065092e16ec87681ed07d60afc2d7823d06ba03f211ec9e907061df43fb8ac11405088e096800f0446010c0968065001e125c0098c9900620694116c34d1005010e00780430259088e0098ce0803f3e5c034801e8087010c15f83f300262f141fe41e38c3246da021c013057e010c6cc855b07f904b60078da280cb003c032812c82f31be43d58291211504ce34384dc825b04b467281331b36338c10b8d9703521abc05086fd1bf6165c2a990071f2a0bcc6c1916b06d6294410e89c280cb003c032812d825a3394099c1791b2d04b66cb8ce31ace085c2d881ee80cb003c15f813300ca04b4259804282f3085c0aac5af03dd019600781331d4a019414e8d97042e43f437e86f91bf61eac841852d043504b60098d97025a338401e821e8267365c67181a9007a085c05181318dfa37ec781411389be30fa082c0511bb1012e15892a4808705842dd8f5b08be2e84547856d16fa0d647c58378801f04cc021800f02aa044c0bc81e30c4e45043d5871f0096146c121813102020d1c036802d020a088c6d38ea91aea40146a942238c4e0d546ba41e38c4e078c068813083c7004c313851b03c600a469482119bfe20241e78da483c7189c8a087ab0e3e146c400810503c6341c6ff8d231d520fd489a8cfc83c7146c1e241798226010c099800f02aa078c31385af068e0844313824305ce16bc0bc883712be235c1168223124e13d418e85011fc222d20bcc1791a5908460698805140208447b0417984860b9c31391410f521c0c02589990c020b0477a82f5151a43ec0288053005a0ccc63b817905a6069c52d41e38c4e0394098c83704d1044e0218133001e055408981e3047a04c431391410f521d843d887550b5e146c6548d8f07b70b3c14b8327031b0bd415741318c4e45043d887550026146c65280291b1a37fc16782971b4a0cac23c847322821ecc39687a90ec2004c2d7851b1d520ba46a78b250382063490392270ad604c4101423d8a360f1469641e38026078c1fd8dac83c7004c28d81e3047a0f163138d751bfe20246d38ea91aa5078e28d802903c637fc6d243b99aa648cc6d3405780ae363a1a3c0131b590a966d6823d87f634b2089c0430266003c0aa81130c4e45043d887550f56399c0078ca91b1e0b3c14b832b08de0a92089c04501ca45349998627002636943578401022508a67478ec11d524262099c2290086189c09984a302aa08f46098269906a0c341738f61139a061c3098112847b010c11481550266189c8a087ab1d7e004c2d781db04d2012c5c782e7048608f40d891771d52460c1a284fb0a023bd4231834709ae465c7fb84da868f491467f423d8c4e08f463484e7068d09a6251862722821ea44cc86010c4e45043d487030b5e0b9c3ef82f521f62a3402982691d5231f2134cca3047b0b4c2dd8b228453) (ReplayFast.packedGroup 6 0x137c08190a3100a2ffc05b900b02fe061c3ae800f07ba124474a85f30886110415e83730786196c7e086a70d8a27bc4c280771375042e880856d179a17ac2f4810b028e063c0ca866902fd065626f82bf03aa06546cb85bb1e2a3a544e5907282ff051c0bf4195828e069c0bfc17f2281063e294806d0a560efc8518e552286084c2c185530cd20e1a0bfc7ab0df23cfc672409980f6348403d817f01321454026852b020202ac0c380530fc2154c8148d6882ff01ec04c87e10aa614ac0a68d97034e03ec1c3416f828e2eca04cc16f013216bc0bf8147228905fe65a917b197905be04c85af19ca00c40a3853520fe1eac3d4818703521be43818d971d4e0b2485d9161184e0bd47e382691a1d051e29580fb8c4a003a04cc51d1a4101ee04c807b018f004c656407b813201ec06381c300f602640638f3d18c2322c73f803902c1031e0638c710a561f842a98f65191616d407d8ca3071231f40df8147242903ee5cb8b9b00b5031e06380fa828718647d040fb98c214ac07d814318e2322c0cf812d2552325484286f70dfa37ec0aad329245104b628e92de818f0afc0aa8c61028631c428e85af018e31f40e892bb025a1eec0f1415598c209dc63841439946318416e815481cb06fc3f540c78c5a124c2dd915d066a43b410b4021818e033401092c8813301ec072809902fe050c79791010aca146c0a7819b25e230720a1c0990286063a0b0d1010aca1bf46fd86f70ec2067c2da80950a52137c15f851b249e05bc4018161226208642d18619060a0c1c19c83310c16072473883a90e62203c1d5833f1191063e2d7818f1ac2474c803418fa10a0c0c0b7417f81ca004c7eb807b01ca026401481990026314462a8bf11b260b6c018819f20f21be43d586fd1bf61cac37f873d0e02025428d924f100644c483186ad0d56182c30a87a7002a12a4253825b0c7a377403b82990ef6072423d8bdc82df16bc28d86f70ec20aba04cc18f1e7a070c679817f1d464a3c27284a501be1ed4662809925d218940b7417f89ca16bc0bf8cc503de33ac0ca85bb03722a120f7c09909ca12942d7851b01be124c18182e106a2189489e852f0f56180438f826e82ff336c06f81d503de33ac35782d9060603340638505004206140bf83cd030e0dac14f828483df037c18182e11d89064e01180c6831f07bc79e80130062025406f851b0b5e07646d482eb0f6a355c0c9818f100641fc37b86190c16206a0f7cf3d03dd086628d85af22e107be0098d93210a0b6c37c87ab093a07bc6ab819322821894018822c83df127406f81d5002605546d481ad0469058628d85af0b49039603d80e502c207bc8f4821917e2336a10cd1e9057e00d40298239043e33ac35781a7050a1efc37882188473331421e8fa4843f124c5e185bb0c5a45747d882178d62085a10dcebd046508668ae862d093a40c434c8e170d6a3e542ec814907764a4210bc1d71bea13fc00d8f7a83df01ec0b080e523d232e20ecc2dd03dd058629580e501f6058430f8cd30062014c28e8097034a42e47f686f70dfa1be46fd87ab0b5e4504142821b0c1635bc398849510763c1441241cd85b634620b0c0e50a5603ec01981611972343404a90b90b6a053c37f86f70dfa2f743d7873d1bf6112c5f88d1905b6146c92782850c2a182c39880151076097439c81551e6105860d2819b196103967b280e522f634342da8033029e1f842a98121a42a40647f840e581ca34e40a783c71a0503963dc804d0a2a0afc0908d6f0d5e069c686851d00a630240d98f7b05c60f9c16185af26420392090c14f0b6a3ac409083c71a320dac97281378336098c2cc4121829e1ee41e38d2681cb1c147bc40b78a5201b42b783b680f732a403d81c3016e0394696812122f6354a090c0eb03563aa46d386af1b4e092c1b581a7026d039603d81c301c902de03d81c3016e03966ba92751a5902de0e180eb1b1e34b47c18f9900e616bc1dc8187146a354a03dccef016e03946c7807b1b4d02de65481610a5602dc0f68120816f05840728d2d1b1e35d428e805313d60b8437b86fb0e061bc45e580b70c5a0bd40de91a70b760a4c12c81491e2a107a0b0c16120f21bdc3b080131b5a4a640de851b2202159487441619aea004c06f8f3a81cb33bc0728ca9034a00c410f8da6828716d44bf40e599de14ac15f814303da0394090c0fb1952048469640e5857e050c2da801304864b646d692f101c9050e009824323f218241758143175e333467685bb055a49ec94e82ff252241cc10c414380260bac6ba8ca91b5a069485c8f3d0dee34b4381851d17960bd479c91fd1d92180411c8d52824316d40a78bdd08de42e437c87ab0df61bc437b87030072014c28e8bcb00f245e417a8f8c81cb42e437e872b0fd6377463b40c1a186412a052c6230b9a3b2c2634017802e048406080e5001e1894052851b002622a467940a5802e03040728cf5002e04845d0855f02c216ec2c085710182125c0a18e4d030e3c548f68039013a029437b40e581ca18a2060c0c10243005c0248121001d0306060823d1b45030600b8049001e0304090c3f701b317cc2fa8e9309f632aa060c00f002e0364060808f19e903660728dc70bea3da2060c01701b2004c0608da881b336ac5d089ad0aa642e437e8dfb2189005e00b8b8b01b2367200bc0d9002e))))) (q (q (q (ReplayFast.packedGroup 6 0x78c68a409380f6016c02b80e7008a0d9406d808f01e200a403a816d01260f0469240938b66015c06d84e1147a349a047c05701ce01141b280db000e04aa02dc05701b601ec073804506ca0ad407880290b66004c049808d0292014469a818701520bbc6d4871518aa016a03dc12f00f614ac02b8017028e4bbc669407b8266015c03d808f00d2026405a407b80ae011c03d808e826704cc2d9812f19b617441e840b5808e012c18780b5048647e480f82ff183d04ce0788cd2825f001c677407b80f6012a080c52b00ae0c3c00b8627000e00a4009908b0f561c7c08080fd01a23694178874f202206bc6a7412d81ce0bb414740fd8b6a189c07e41018026001c69481010421044e1b581368203001c28c851d1a5103c6794805681b30b3c1698d8a818f27742f789de80f70aac0238f3505be4842015c223211500562d98a88800f004c003852b00ae005406d8017033200a46d0862700f600ac679407b8c4e0b5403d402b81a2145403180491956023404587e10af217d45004015802a015c29580070052007e7948016802b005400380131b4234c4313851d101237fc6ab8da91d5247bc6794015800e015c0098d31002a40946794015800e004c02b812f1b5204b431282b505c2469c17f8c16800f001c02b80690a5603c400b4007818e14ac003801501b203fa00ac01f00ad001e02b80c72416015c034802b000e16bc0ec8d6f056a3a5c170929d06020bfc88b40078b6a067c02b8069056a3a5c0a48007039a34d492780010285001e02b8069056a3a5c0a481010b9a146c09785b5033e025403a919500f6313c37f86fd0e02182c39e872b0406082c22581c70f4e349c0b68015000e0b8439c825d1e62236a015c0570056044c669402b81ce00aa089c5b50a36015c0348075003e0ad40738e97042a05240e3819b04061ca4393872b1d7e0554970410180d23dca03dd1950df21eac2da853509e601ea063c0570a56036c06340d9801e015c3f08dc700d203642f78e970aea49f2063c00f00ae2f3488080690be617bc207407b80ae01248ca819f21b9015e063807b00ae32a203dc5af0a36031c03d81710202004c02b8cac8203044c080805718c104062d7851b018e01ec187852b0202015c0ca8ca282030534080411380ae04cc63041018202059a07ec2d30391015e02b8173011e015c0c780fd184e140412284fb09ae401c2a98173018e01ec3138bbf02be0e1c0d3860919d503f6063807b0c4e05cc02b81130a560c3c07e8cb919b6014c1678297228205fc3d887a90f5a1d5438186f10656434412c846f037a05242dd8236822705cc02b801319e605cc02b818f022616bc80380c700f6154c0278bc9179a17a426f851b21c21eac75f816104d5044e2d7805702e6146c063807b0c4e43843d887a90eaa1d841ed8cda80af044c02b80c700f6189c8a087a90e06107c75483111b4d044e02b811303da146c3f085531b8e3ac4063807b0c4e0c3c29585af22820e1c0ca87ab0f62061c75f87551c9e0cb4164800f0bea16ec0ab829706560c9c52c8af282af05346c541138fc2154c063807b0c4e0c3c295836280af055c02b80c7068d015e02b8bcd018e01ec187852b001e17bc5064057a20215bc2b68bcd0bd614a403680c700f6004c0ab8113061e14ac02b80d3100a2ffc007802f0be639f4839848d1f2a2eb41e54057818e146c6ba80c700f6189c2d9908b0f621ea43b0818d0eaa031c03d862700ad055e09987e10aa6031c03d86270a56074406981571c26061c20480c7051601ea0e8c0130a56101c06382b700f504ce6e380c700f60c3c2958133179907266ff81a10fdd0656063807b0c4e43843d58ebf1cce0d0203bc07712f9063e0638cef02e7031c19b807a82c318242ee8470818f05840e480c71d52063c582817319160e8463e4173832a058631380c7160a16bc8a087ab1d7e399c3c38f9b02c231f47548ca305820d4a0b0d1410f521c0c3d5871f031e025c251830d0c022c140e88a8d077a39ec17a8ca300120ba46678172818f063c28e8b05018e31841598160831f2c14295818f061e076c638418f83de063c582837683df0584582851b032a00a40098c5f007a16cc1308b05032a05840098c5f005200f404a84a3033e41dc40190df0ded05fe5d98cd282c305fc630807b02fe06540b08c8b0a3600f40cf90c902821bdc37e8dfb02aa31c20b0c17f032a322c03d818f007a058486441958392063c0bf807b03de06540758f83042e138464885af0ba20e2c0c88ea918f1085e75480eb0926085a0f7c1c9031e0afc0f78ea91b9e006417781b1210e13ec26c84db07ae03ac7c18493038617ac10c848706a217cc1a54219a37a41cc117421784be31f20f7c17f00f64cdc63041e38ba20e2a0e4c1e30392063c0bf81c31916328c5cd8b9700b631c20f1c1c902fe328c64581a10b6a318416e833a839305fc6518195031e05fc03d81c900e616bc1b48c9483931abc07581a718fa156c06085970f76375458c83cd13fa32520cac07b02fe063c3d28c60831f32740bfcb0500f504ce2f7800e801b003473d412b802634a2085c62d206102de16d82dd1b150266344813280f701ec64e807b047a026403d8d9c813301ec04c84df057e2f3405b85151b8e1f842ec85ef025502de29582bf021635ac880856d179a17ac2f4852900da) (ReplayFast.packedGroup 6 0x4cc02980391e360b5437b86fb0dfa09d438186f11bf60bd45f981bd017206947c38d530162369c35785970aa6400c3159125043a089c0a483bb07c102e60328133007206940e68f1b0dee1c0c5f981bd0a460b5413a805303da025c05c81d1092e18ac7da86a90319074678d86ff0eaa0b54187809b209a18ac6c5818d05e62c9478291868173144417a8f1b0dfa37ec37d86f10dee16e43128319257214ec03c850702922a3c0e88497046602e4124912483a336a4892839b23ad07360d28f1b0dfa37ec37d86f10dfe1dcc29182d504ea014c01c86af039a165c18c831b1c0201e20e6c2d50d5e0632099d26100ca148c85c86f70e06398417a81a51f2206f47e58d490162365c85c86fd1bf606947c386af1b3a165c288904d0aa604cc6c241bf82122c6472d86e0832b042458c83cd0dc249ac39841338266046e0a4912481630f7492480b081330694571406580ca0654794807a80cb49840798099193a00e489586fd1bf61bdc16a8f8701e632a428885b9034a06fc0328cad25723b2c73b4065834a1e4401c8065162a16747d0409981e600e493081a51f0e06746548b9b193a44ac16a86ff0dfa39e46fd80990f3206fc0e4811b0c41072630186050b2e155c24541bf8d521abc651862b15150666794817e832b005c03d418f835226a20c6cdbd0dfe1bf473c8dfb0236188a0c4c1af223105fe079801682c715c40b1916c804b03f401282d3009505e62e6829304f905ce2db86da82970a4c95841359f16160a08ac0b31439031601b912b0df61bc437b87910e060b5402980970a42052c82484d105f20bdc09a8037094607d43c882d509c63eec0628ee121de0d9c08a829b047d05960848189037e05920b8cea9004e03f2093c5130b7203b48b140058066413466d829706d601e4377870f0e6e001412b85cd0022049c89741458056013c0a2416f81fa0f04015416d8a2609c20b0c6451efd0566291827f1959055e2a98a9282ab306c0db415188ee1e020a6c3dd1301002e29284d71f82002a0a3c6af01f9050e1778bd28083069c020410f8b0a043a020c04106f505062c38230827f3d242868288826f16f4772413385ae2c1c37f86fb0e7a1c44088c2a114a60df401d8110825f2cc45658323165900060008af6825700044d6411d8002433a082c00117dd04060008c5a81fb00046d540f1800233d206cc0011af502ee0008c58816b000462b40a980023342053c00118b9026600084ee812700046cd408f8002368a044c0011b5d01ee0008cae80d300046a840678002340202ec0011ab1016e0008d4680af00046d8404b8002360a015c0011b2900a60008c18802b00046714013800234ca005ced72639001e7f08ac28003000499b8007000200540054007800e14ac02b80130015005628d81588017002c000800700ae14ac00a802901b6022414e4029800e34b200ac00b0002001c02b852b073a005406d8e39002e00ac6b14015800e34b4005c0010016005428e82b2802b002c28e8001007229e42d98007001614ac02b8013861e005c6ba400b800202cc04d80570a5600a40058013002e03fc8e6401380ae002c01480690132011c02582ab05be3cd43f280b52131002e000800b002600f4054805b05b6051c00a405b80163612009c52b00ae002c00b8001000e358c6bf81792109002e009800100160ebc02d86170701016e01e851d0281004e000800b0f4a09e46b0400b80ae0004009851d00ea016c15a806701fa421437b86f90e061eac2d9853109d6071c7f492910f3e002c02e85cd0e8e1ebc39c81510545019e00380f11ae9016e00082db01f900a600080130166026c02b852b0052016c00b8d6501fe04140b7405b8052015c155804705be3cd43f285db0bae0aac31685fd182e3704033820d06b500a6000802904f2004c6c940298026001c6d6400180ae14ac03d805b002e029c000808f0052015c000805b028e14ac00b807b04560402014c0010a56015c02d8017014e01ec047802900b6000403d80d905ce02ec04940d980ae03440f040bb8a023bd402b82b11d1e176c7608f61084239bc1c2409380ae439c0f0402980ae0004158852b00b6005c053814700f600a404781c721161ea438190f105ea004c1738ec11d920d1421080928053029c02b8029011f0114025806901320ac44008e8f1d8208a484c813f1fb62be48f8850707b23bd2000c05b028e14ac02b801700f6000404792ef00ae004c00382a4811f015c01483fb1a19000602d814700f6023c06c85b3038e2ecc845800b00021eac3d487b30e6e1e1c381872d21e202ec095812f059e0472097cea907a904ae03d805b028e023c06c80071d5220246a940fd800e363a05dc0bb01b314ac02b8017000e02a46ba8d612282174416787ab0f52399c3c38ea90c46412c69c858f1b6502a602b852b002e35a2047c51d00b6051c047812b0b66071c5d98535001600043d587a90f66399c39b87870e061cb487880a901b2047407e8d8a825714ac02b80171ade0f046b0411d8ba2097412d904b062e047410440a99b0a365c2e8802504ba188c2068405040d024e2958057002e00a46d480fd1b41023e003808f1b3a009c6d3408f8a56015c00b80071ae9016e02b807b00b609b4096805680b7016c02b80db00f6039c0228365011e03c401485b301260bbc12081870ea6)) (q (ReplayFast.packedGroup 6 0x16c481087bb0f7e1f1438180610e5a02f4209820480df01340cd8005001a44dc0288deb192a16c40f14027804e014630f804c804f0144002806f1d5201340138ca280df01340f6800d000a144c02f8c7d02ca435c656405f82aa4462026c005009a4b6c0064053801a48bc002404d809a35d4002800d00a6358489b855b0946144c04b80b300de173429182e709ea090c02f8e8f030e3f84300927e80df01346ba8005001a014c6b0851309ea061c570805f8d521abc6b785b70c561824050405380a2322c0268d75006e128c0298c07033a00340028513012e017c6b480ef05c602bc0c3855b0de60f042e8878b0f1e35bc3898ddf1a723d1438e8109039e072c060847f0dca04a43b5823b05f5017e0268d7500a2322c00680050a2637bc86b8d78809b0034002804d00be37c46b4405f80a2322c0068005009a144c2618553098a17347588d61059e0a5c2db862b257235e47ce8d391d5235bc357815a80a30014006801b81d2400a002c00d000a01445498553016603cc02f806f003601c2028c051003633ba038d25b19e501460378f67038e148c006801b0e061d847f4904921d201448208cf280df003400280f30036334a003c62b0bf90016002800d24c2001c00d80ba800f006c6304005801a001c005852500362efc002804387260e7c03783f0801701c42f583fe800b006c021800d000e149426b80050015010e08a800c80172efc2dc862b0f4612347da92671f62140481884671d324c6c93940078036318407580430bc2003401b800b0a42138c0e287930f22001c3c38293256202e2075c01b000a33ba021c01b18c2010c00d90f90016138c2fb81790bf9010e315800c8017006c67940078dda00dc87540058036318411c800d0036318430f8cd30b72144400292b917862efc29285111cee157c2b08ed90086002a002c01b001a187c66985b90a223b54006862b0036003430f8cd324c233946798f9d198a141c28285b9016603ac67582d3034e001435785970aa63c2c897801d009e3f3466d82f3052e0dac0034005803633cc672852300a61eec3c8904d018a052400240eb892e075c7d840e7a4c2017e28885b725d64ae4318805e818b05fc7ad91250aca152c26a8163256902ee30f8cd2816f031400640858b7618b493440738fb200fe24e810a801b01cc006805d003603c4754808501b200fc047816f0c3e0224812807a810b01cc015800d00ba006c0788ea901fa0b64357808501f605bc04481a715b902167b2816f011101ce006805d003603c405b808500e6066c06c4085801a017405380bb0166023c01f80d9010a04aa05bc0b701ea003402e801b01e23e6403981af01b2187c096807a816f006c07880f501d6039c05b80d881eb003402e80a70176006c07880b3011e00fc06c81ab010a0b9c12184f501fa140435782d31dea3f8452f83ef1d8100fe006805d003605c4078400d87be04240c887a10e461c24291801b01e200fc04b91d9001a13e201fc02b032204243d087210f1200fc3798088807f04240c8802b0f4237543dd87210e22006c078803f147201ea01fc03f2266154c806812901b20dac11280fc81cb1dc431682a7252102e627184bc8163071c6b440878bea003a042c1ad249647f41ee82e51872388c087850d1dae060c1ba83e28073079c4c9401b807239fc37b80b1003614948e84065956a2bac0fc8ae480bf05d407c40398162006c292932700ca3e1c6ba401b80ca02e46bc8065017202146ba85210172019401c80b100be3f2c69c904d1ac230246028511013627ac16d86ff0dee09d43b9870305ea3c9c0de813f026635bc7bd81a306d6006c6b781bb0d5e4b540be40859f7e00e202fc03900ea021a01cc0b900ca322c058803900ca026c059808501620ad4838403981ca173405c803900ca0e046ba403981622a4c33b805f0a4200e40d290b91fda1bdc37d86fd037a1c0c6ea8dfb1bb60bd40d280b11526157c288805f094a019401c8097180a30248898ed7037e1abc69c8d6f02660f746e8815e81cb019405c8d78818b03d495340b99f6e02c47fa8dad1f02055c0ac40878162019404d8114810b400c7e4862b01f217dc1548085010e17b488d91248163019406c80b11f6e0222058c06501b202c405bc61f00f502c603280d901ca017473f86f70072026c05980b101fe02dc8008056816f10ac22a40b18162019406c8e7f0dee1c0c82b922905ea18047a440b180ca036473f86fd1bf644c407e4065a17202e403286f70e0605046ed9049037a031404480b701623f2c02e40b185ea1bf46fd86ff1cf202c409580fd0d5e023c16a809b01f6165c10786230aa60bcc2e68566816f02e40a080c50112019437b8703209206f46ed82f50dfe1dcc05380bb012e3f2c02e91d70c0245747a48133016e385c27f930b098102de0d280a701762fc4058802b01fa02dc357836b082a0f340c2801b0589051e17a8dd50329031605c80650f4a03140474141817205047c38088828302e40c6802b00ae1bf46fd86f70e06029c05d8065200e309c2a985011f962fcc122805d037a06940af85970282051a0c6c2db01721bf46fd86fb0de21bdc38186ff0ee604040ce806500a607b401c8fcb1f8e2fcc0e9805d05ea06f405880fd02561abc1b58597082e154c70a83908267190432783e7081502e60328fcb0a46) (ReplayFast.packedGroup 6 0x1a402d803b002900b60048a93002100a618b8aec802300440388005005a00a403081870012144c2ad803300d2053c01e843300f206bc04883c100b644dc0a8806e806700240d881270122025c271807e8053002401480090fc2154c826803300b6144c0a7803d024201e40d78113012100f600480010f4500b600880710012144c002802d007a45fc0218008807b0024048803d008703b40a78068805b0044038800900a60244016819b02da01a2016c01100e2012c0378005008600b2029c01100e2012c0378009007a03b40348477034200b201ec0090a2622e4709803d00b5012e00480ef226e050c709805b007a0242021c0090086024423b802880870c3c004851322ee010c02d402d802201c40048513000a00b4048917700b6050c0378043852e0b3c1748513015e286c51f80ed267100f61e08060805b00243de8029a5b601a2008c029000a01bc018800900a600b400880610f4a3efc03480970c5e149400580430b62067c7d086a9093205ca008c06f00620254004803d012e129402c9261209a01a402d8197029e39fc16d86ff0dee1bec37e873d0de21c446fd8259049a00448fb91d7022e1cd201ec0090136039a014c30f0136002450e80051e361bf46fd80290122002401e84970a22018431581a51f6a1aa475b402987d600a40028031031d00f62dc803c8053024401485ad0012012c03085110079012e1688005034604c465f403d800a0b54187803d00c200c43158137009641740c786a91516024201ec62b0f464ae428b803c800b00140398c61013232a47db8c8b25da01ea04cc07b0a22149c3d1807a81073a54213843b1f4d01ce03d91230009017e28890a880a3156c92f860f013101360719128806b149c06b90ca804f16dc013809f185a03dc02880b0804f16dc01780270a4e01342a1853b01c214441cb86530d7a00bc5df8c05188a16c4971842e804f00d418783970b6e194c35e802f071a009c0508083017d00d62db83970ca61af40178647004e028424b86b480030004293803524c24b6c038805f009700c402580350002149429384fb0a2e025c037806100b23c6c37b86fb0f221bc43158c2700b6031414b8c6c80bf03cc002404b806a000429285270a2e03cc002803d1f7e017a01ec03d0946025478d86f70df61e4439886f10f121c5404b86051d5e3dac05c811f038900d60008527005316c403440018176141c27d85ad0012000401a830f01be4a34014403583b60224613802a803f2c2400f4029857e00a4025849d0c5a3ec41c7830300e64acc1638e7d0325007e0e18e1f001e076c01280fd025600d2000c00909f6007c00080d31c3e04aa000c505013a0694000409d83ee04aa00fc01f001213ec12580f101a6070c70f800f03b603f401280358c4a09cc044401f803e01ec00481ed09f600d406f87a50606022405a8101093a18b40518350806b0024007862503b6007c03d8035013a1bf46fd86fb0dfe39e437b82db012a14a428284fb0a2e022405e86af01fa07dc02b808f00ba129402c8297028e381a05ec59714a6188a051c03105b6028c37e8dfb0df61c4437f87730e7a39e418782e101fa1abc1b58111017a105420b81530392111c63340bd8b2e294c31040bb8b62036200bc4e3002d021e2db802680cf006c004401780b209f2009c655224d003600980fd00f6002400680d11716059c044400d81e201ec006855323ed00567bb90f2802701ec0048013005600545c58088802b09ec004401380f6002400980d107d607b40dd800901b600540d0824b06d6005c00480db00c6003402481f105e62942009c07b00ce002406d801301123a0c0438ece80cf07b40d0800900c6003412583eb0b6206ec1b580130112012484b81f10af229ba00ac3eb059a0b2c00a400380ce070c00140b78b620702002c00518e102ce00282fc816300145e74097800a34c2048c0051a4d01e60028d0280cf00140334071800a32e2037c0051a4101a60028d0c80c30014696405f800a347202dc0051a31014e0028bd6805b00145ea40178112004e5c58008801b00245c580892266003402484c309f61404078800913b2012400480db002e03640048063014e004c06781bd00b60d2412392b3005a05ec029405b837a00240ef80538fd60172009c06306160c241a4400d8012036c0318e7302ba021c74b4009800a004a001c00500ce000c0028067033607b40ed80690a2a40343dd87bf1baa1c4400480330019000e0cd900d0f763754808810500b61f1439687bf0e221bc42d881ed03b601a407d85150006002608e835f1e39000e08380090006053c1058ddd00f2049418e8297052a104456e405181c63fe2026c52701ae144c2a040418c561b52013c62b0db100360a78122800b014c0138097001a0014026805f00a232740308d9d224236848ab82c90b6207b4058924d2042484c6a487c30f761efc30081890e7a1c0c3888d97017a010417a87df1b09018688c818722ae0b2407491332136154c2e6900d0f861eec39e8dd5202235247548e111b2e4c8c6c2405f809a187c0308005001a017c07780b71eba32a202fc04d03360184149802703da00340028d9d193a44cc0749157012215e416485430c4a2b74357826500bd01861498027033a01340f68005001a01440378c2f193a03a489091190122368405881870292))) (q (q (ReplayFast.packedGroup 6 0x21c36d86b124c603246bc402980de400a002c07301b216dc2378005004235d43159003003e021c9338fb1005211b4271809f1af1001603f846f1ade011404d805500ee001431f86490d0a1ad4020400580de018c0218069008e01ec013800480ab35bc03f80450352026c03782d323e501160228021199a2e9c01383c100aa331a022c06f0a26011405581b700de018c021806900f6144c02280ad01560af40bb833c80ff35bc169808d034e1abc03f80a9017e2b7203fc0490d5e069c6de86ff0dfa39e46fd80bf014901e61ca83a500e101b605983c9133d01962f480a080c317d403c40338066493202fc3a7072a267c54740558086018c037807b008e001403440298a6e14e427f805300da015402f80730052018403280b900fe02ec5728abd063e2c4406882bb14fa2d040c0816a81770c8c1908ac7156a034415d8a49030205ac56d40b995d60c8c5aa407f80da0194037805f00e601fc29c80550052018402980b905360c8c14b8b1116be02ec2c68a7c817702ec55e40b981722bba032c53900aa017c039802900c214dc27f805300da2d8c5ad8aed157e0ecc18e8b1700ca2da405e83610efa1fdc8d88b66817b0aec54d4065962e2afc06882bb150e06040b58b4480bf015429b853900be2d8c5ad81f903fe07f455f8a2d150e01840148b3108922d9c36d83990e2e2d144138b3a80bf01b4029806f0a7214dc02a80650db214dc29c805f08da3eb436d405f80de017c29b853924ca027a032c02900c2019414d8323052e0c7c5aa8abd162207cc53e80d116be02ee15d81bb16820fac21a8451166e19ac1b787570ece40ac8d1405580aa14e429b86d924c614e429b86da817301b4010861501721b8c6ba40b980a601b4669407f864218645af40558a6e14e428084ff00de014c036802101722d8c5ad8b310db6015418982bf00e6017c0ff80a1013e28b453a86d880ab2c5c05d824b00aa07f40fc8a87019a2afa02acb17156e2cec1d6835716621124149824f16ce19f403f8ea70df61bc403e8055153d01fe666807f03cd02ee03b842508762b7c05d8a86817314dc29c86db017200840378b5d165a030c5ac85f116ae02f430b8b10817b02e4010805300de14045ae8b2d01862d641438ab7166e031406583eb0876079c53e824b023202f451540cb959a006a062c0b9004201bc5ae8b2d01862d6414386430bda14e429b80cb0db1030e2f082830142017c18a8b11156e2cdc81d87f30fa639442f18b570b7e099c92c40b98a6e14e4037806d0042030c06280a100be0c8457d8a190bee058405c8134818b030c0378b33050e14dc597853900a601b436d86d9018a0c8457d8ab71652033c53280d1887606ea067c40303ce046412580bd144d03361cc843b1d3236e2065c6990193420404f40c5857e01cc02f81ff013e29d451340c38a6e14e4037831b00be027c36d86d90d324202014c12f018600a45ad40c386320c6c5724097801a02a203dc04300c601bc04c400580f211a4002407580ea025a038c07500e1001603d800480f301e4002409183320012024c04900090116022800480df01bc0024047808e001202dc05b0009018e0318004811b029c044408b809a0fa2042c649026501ee031808a80f3018c0464073811e0214036807880bf023c03d809100e63efc79b805f00a60212048c08f00da0216801808e80f701ec010808e80f70244801809100a60214036807b00de0014008d0790dfa37ec395862b033e43cc39a85530b6e0042060c06d2005007e02187a28013007c0044035806a002200dc01b1d35009600d8024817f006c07d400f8036003a05ec01b068502ee06a80088173006c99c40b58036365a059c13b001102c67e18008815f440400440a78012006c0ed40a389be0022050cbcd0011027e72a8008813b3eac00440998196002204bc01b0205024e06780088123006c049408f8036023a042c01b19bd01ee00d8d6280f3006c6b4407780360bca039c01b1b4101c600d82b880df0374004406380c60022036c0e1001101ae069800880d30324004406783aa0022030c0c30011017e00d8cc880b70344004405381ae0022026c5290011010e2938008807f01b40044023889229dc39c8153047611f43a680b28043017c004401b803600240108f3d0c5a008401f802301f900fe004830301be49ba011c02107d600fc8ae86991e260392010c02100460362010c0230042017400480db000a010c0c58031202500b64cd802d12f9010e021862f0012013402180e31dfd013602180238012038c293853f0a020024071852700420c0c6f480cd004601ac90082c6808700240e180f0807b25f44c281fd13050086004805303ba06f400d803d004203c431680a7061e0afc06d800501b241e402686f70dfa2f342f587611bf6440424c85650085014e00d803d01e2002400d802101b24a64026c0090036067c06d8005006216c44d480fd20f21bdc04a805723ae180496240218012037c0ea803f010a1f64010404b801207740864043833e16c439a85a70d523be201ec1c3001100ee4cb8077131d00b60ff8994803718bc0268008802b002403581dd0191004608d8ef6801300540308011001203cc016801b00e100b67db8068802b005401640338b5a000429e4015802a01c40338010802b002400a80f3002100560048553209a) (ReplayFast.packedGroup 5 0x1b5c0da85710fb2012a016c001000a00340f6873b0aea15e400c8a6b133e0e8c0384019804600040f685fb003200b40da8169006100b60008005011e11dc4d08253007100660028001011e11dc07e846f0fb21b5c212842713220c744c74015800a0004047847701fa07b40468167001a003c3128019036a05a400a802d029201b44cf83c3005617ec1ee8031800a0004047847701fa00340198297063a00c421d803d018e079c505403d80020014006808f052e11cc23b8479007a285c4f089e70cce2dbc8d1403d80020014006808f052e11cc23b91c703ce1fcc4e9813913c500ce0028001011e11dc07e89bf137a26d401981e7087609544d9402b800a0004047847701fa02340b3800d0b9a17740158a7701e100ae002802a80670004002808f08e611dc4df89b5138226dc0f4903a80630004002800d011e11dc4e789c3243e26ca016c019000a0004047847701fa07b4007802f001a00b435986cb00be16042c1854b1dae020a016c019000a00040068029829e00040f68005011e11dc07e808d02ce06d40b4847308f226244c5865f0d1a1fcc3b391a30299006601180190035008e0cd8000803700140008fe7001900660008005001a023c23b81ed00da02cc4c7899f052e0f0c5194013800211bc01e81fb00590016237862b0b6e021c36d8699000a4204933809e800b0004014846f010e16dc31586db004e00840f6800500260f4c2a585811f620e7c1c7899e800b000423780872006007c2db862b0db61a640198501004207b4892857b221a04f432a911524e6001c6e1914880030014060800500020026078808d0a2a01ac0044001800a023c048800f0c4a029c16a8f1b0dfe1bf473c8dfb034a022401882971c120bd400d85970b2a02942a9800100323e5404982130131006e0028091011e003c312801b07d600c414b8e0905ea069478d86f705aa025452c803f00ae475c3078022807f003c01f804d014202742f98a4c8063029c04481a5011e024478d86fd1bf61bfc73c82d5003616ec007862508de00ac0278c27014a140435486d70fb23bca00dc0fd011e024416a8ea70dfe39e404686fd1bf61bec38886f71baa1d5404d85bb0062003c017862508de010400d82f5064e0a5c021c08f041e00aa020c09b025603f40dc805d08de042458c8fbd07da06f410d401b80ce027c2dd808500661b5c34287d90036141c0d98019016100ce35a8e17065d001606c8005008600840208cd300a6144c17480ad1d52006469c8069037a00cc6ba404180820112023c0af0ada16dc013862b00ca4b5a022c0211ae90106039800508de0b5402890fd0dee02548eb862b0b6e)) (q (ReplayFast.packedGroup 4 0xb6060800280130024902402b806a000a003c007000500a69758002804f400c00140259f92000a000c0010f79007e00f80028047000410340218a26000a002c0051ae9007600083288037000419540198c56000a00ac00519dd004e0298002802316dc001400f8022000a005c0030012002c02384890922022a006c003006e1e4c3cb87870dea12f40a5807c8013009c00140058042000e0078005000602340248091012e016c0308dc680070014004800501e2023400786251d62000c07e80250101000e04687e10aa63aa406c80010402000a002c00f0c4a001485c8001011e1bfc3aa91870dfa37ec73c80a705aa0cac149800d01fa0514044400d80860232002c00d01220362000c005000200340f6801300ea0234047847701fa3aa400a92e5000500560008005016e0032009c00500020034009814f0055004e0028001011a023c23b80fd02ce005427d8c27017e14140268023001a13042af802d003600ec00e80190872004a00ec01500020014046808f08ee03f40b384fb184e02fc260802d001a006c011803b001e1b2c014401b800a0004047847701fa07b40468167002a02fc27d8c27098200b4262801d0abe1584007802f0a0e14140268023001a17cc03c85cb1d2a196c00986c5003608840da4013800207b423780130b02) (q (ReplayFast.packedGroup 3 0x2601680011f7e003c6bc4001801201cc051800b000202d2004c00901460034005802d19a63c6c37e8dfb03d60012004c00d0026004439486f91e363afc0049131002d0046008801385a60b54051800b001a33aa008c01300360034004c1ed0146006400580110b622c8c03b80090ea23afc89f8cea8037004c78d819f0dfe1d5400e82f5013e06f42d88022802f1894051802b001633aa009c625014600ac007800b19d600060a780008013007c28080af0ada15bc00d801d05260bd4012809f1d32002423283e703c9003600980210051001e28f801909c6016400681c50bc2001c2fb82930b9a005a001c06f0005) (ReplayFast.packedGroup 1 0x138003000a000400c802b00290016000802d001e0012000c001003200ac004800719e5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31267 : (runProg 6 (evenMask 217) (s31267,get4 s31267 0) p31267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h47 h54 h55 h74 h85 h100 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z798 u8 8),(R Z4885 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1511,Z6318,Z1511,Z1511⟩,Z2700⟩,⟨⟨Z172,Z4196,Z172,Z172⟩,⟨(R u27 Z951 27),Z5144,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1631 u64 64),Z6781,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z404,Z4448,Z404,Z404⟩,⟨(R u85 Z1176 85),(R Z5433 u100 100),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1892 101),Z7060,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z3380⟩,⟨⟨(R Z668 u69 69),(R Z4739 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1362 27),Z5954,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),Z7503,(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4000 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z817,Z4914,Z817,Z817⟩,⟨Z1532,Z6454,Z1532,Z1532⟩,(R u54 (R Z2778 u38 38) 54)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4260,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1013 u52 52),(R Z5180 u124 124),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1659,Z6830,Z1659,Z1659⟩,(R u121 Z3142 121)⟩,⟨⟨(R u10 Z480 10),Z4528,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1216,Z5480,Z1216,Z1216⟩,⟨(R u37 Z1971 37),(R (R Z7116 u55 55) u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3445⟩,⟨⟨(R u46 Z687 46),(R (R Z4765 u8 8) u124 124),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1389 91),Z6040,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2401 47),(R (R Z7658 u55 55) u119 119),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3661⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4048 u8 8),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u65 Z859 65),Z5074,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,Z6538,Z1549,Z1549⟩,(R u121 Z2931 121)⟩,⟨⟨Z332,Z4312,Z332,Z332⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5281,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1759 u100 100),Z6923,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u91 Z555 91),(R Z4584 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1241,(R Z5653 u100 100),Z1241,Z1241⟩,⟨Z2061,Z7312,Z2061,Z2061⟩,Z3508⟩,⟨⟨(R u47 Z728 47),(R Z4797 u8 8),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1422 91),(R (R Z6095 u55 55) u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2490 57),Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z914,Z5101,Z914,Z914⟩,⟨(R u91 Z1586 91),(R (R Z6729 u55 55) u119 119),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2948 57)⟩,⟨⟨Z388,Z4368,Z388,Z388⟩,⟨(R u85 Z1123 85),Z5361,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1819,Z6973,Z1819,Z1819⟩,Z3321⟩,⟨⟨(R u108 Z609 108),Z4660,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5757 u100 100),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2157 108),(R (R Z7409 u55 55) u119 119),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3575⟩,⟨⟨Z771,(R (R Z4835 u8 8) u124 124),Z771,Z771⟩,⟨Z1483,Z6250,Z1483,Z1483⟩,Z2594,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z802 u8 8),(R Z4890 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1516,(R (R Z6344 u55 55) u119 119),Z1516,Z1516⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z188,Z4212,Z188,Z188⟩,⟨(R u91 Z977 91),Z5158,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u128 Z1636 128),Z6785,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4468,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1186 85),Z5443,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1898 101),Z7073,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3386⟩,⟨⟨(R u10 Z672 10),(R (R Z4748 u8 8) u124 124),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1372 27),Z5982,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 Z2341 46),Z7513,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4012 u8 8) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z821,(R Z4981 u100 100),Z821,Z821⟩,⟨Z1537,Z6464,Z1537,Z1537⟩,(R (R (R Z2884 u52 52) u55 55) u64 64)⟩,⟨⟨(R Z294 u69 69),Z4271,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u116 Z1025 116),Z5188,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6846 u55 55) u119 119),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z3158⟩,⟨⟨(R u10 Z484 10),Z4540,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1225 u8 8),(R Z5511 u100 100),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1997 101),Z7128,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3470⟩,⟨⟨(R u46 Z691 46),(R Z4771 u8 8),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1393 91),Z6046,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 (R Z2406 u45 45) 47),(R (R Z7703 u55 55) u119 119),(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5078 u100 100),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1558 27),Z6569,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z348 u69 69),Z4327,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1095,Z5318,Z1095,Z1095⟩,⟨Z1763,Z6934,Z1763,Z1763⟩,(R u128 Z3300 128)⟩,⟨⟨Z565,Z4608,Z565,Z565⟩,⟨Z1247,Z5676,Z1247,Z1247⟩,⟨(R Z2086 u45 45),(R (R Z7341 u55 55) u119 119),(R Z2086 u45 45),(R Z2086 u45 45)⟩,Z3536⟩,⟨⟨(R u47 Z734 47),(R Z4806 u8 8),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u91 Z1428 91),Z6114,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2529 121),Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z924,Z5111,Z924,Z924⟩,⟨(R u91 Z1596 91),Z6737,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2952 57)⟩,⟨⟨Z392,(R Z4384 u100 100),Z392,Z392⟩,⟨(R u85 Z1129 85),Z5371,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6983,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3339⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨(R u10 Z1321 10),(R Z5784 u100 100),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u47 Z2188 47),(R (R Z7432 u55 55) u119 119),(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3591⟩,⟨⟨(R Z775 u111 111),(R Z4852 u8 8),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1496,Z6256,Z1496,Z1496⟩,(R u116 Z2623 116),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3946,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z807,(R (R Z4898 u8 8) u124 124),Z807,Z807⟩,⟨Z1522,Z6364,Z1522,Z1522⟩,(R u54 Z2760 54)⟩,⟨⟨(R Z192 u100 100),Z4228,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z985,Z5165,Z985,Z985⟩,⟨(R u128 Z1645 128),Z6797,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z3105⟩,⟨⟨(R Z455 u74 74),Z4488,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1202,(R Z5454 u100 100),Z1202,Z1202⟩,⟨(R u101 Z1932 101),Z7084,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z3415⟩,⟨⟨(R u46 (R u10 Z678 10) 46),(R Z4753 u8 8),(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨(R u91 Z1380 91),Z5996,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z7531,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4028 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z825,Z5064,Z825,Z825⟩,⟨Z1541,(R (R Z6488 u55 55) u119 119),Z1541,Z1541⟩,(R u128 Z2905 128)⟩,⟨⟨(R Z298 u69 69),Z4284,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u116 Z1031 116),Z5195,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6886,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u27 Z522 27),(R Z4556 u100 100),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1230,(R Z5547 u100 100),Z1230,Z1230⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7143 u55 55) u119 119),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3483⟩,⟨⟨Z711,(R Z4783 u8 8),Z711,Z711⟩,⟨(R u27 Z1398 27),Z6066,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 (R u46 Z2439 46) 47),(R (R Z7774 u55 55) u119 119),(R u47 (R u46 Z2439 46) 47),(R u47 (R u46 Z2439 46) 47)⟩,Z3694⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,⟨Z896,Z5089,Z896,Z896⟩,⟨(R u27 Z1565 27),(R (R Z6593 u55 55) u119 119),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2940 121)⟩,⟨⟨Z380,Z4340,Z380,Z380⟩,⟨Z1109,Z5345,Z1109,Z1109⟩,⟨Z1787,Z6938,Z1787,Z1787⟩,(R u128 Z3310 128)⟩,⟨⟨(R u10 Z577 10),Z4624,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1251,(R Z5705 u124 124),Z1251,Z1251⟩,⟨(R u121 Z2106 121),Z7354,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3546⟩,⟨⟨(R u47 Z739 47),(R Z4811 u8 8),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R Z1469 u21 21),Z6138,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u54 Z2560 54),Z3780⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z931,Z5125,Z931,Z931⟩,⟨Z1608,(R (R Z6746 u55 55) u119 119),Z1608,Z1608⟩,(R u121 Z2977 121)⟩,⟨⟨Z396,Z4408,Z396,Z396⟩,⟨Z1138,Z5383,Z1138,Z1138⟩,⟨(R u37 Z1878 37),Z7001,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z3353⟩,⟨⟨(R Z643 u45 45),(R Z4700 u124 124),(R Z643 u45 45),(R Z643 u45 45)⟩,⟨Z1344,Z5813,Z1344,Z1344⟩,⟨(R Z2222 u111 111),Z7444,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3602⟩,⟨⟨Z780,(R (R Z4864 u8 8) u100 100),Z780,Z780⟩,⟨Z1503,(R (R Z6285 u55 55) u119 119),Z1503,Z1503⟩,(R u116 Z2677 116),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3988 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4905,Z811,Z811⟩,⟨Z1527,Z6372,Z1527,Z1527⟩,(R u54 Z2768 54)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4244 u124 124),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1003,(R Z5175 u124 124),Z1003,Z1003⟩,⟨(R u128 Z1650 128),Z6820,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z471 10),Z4512,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1208,(R (R Z5470 u100 100) u124 124),Z1208,Z1208⟩,⟨(R u37 Z1959 37),(R (R Z7093 u55 55) u119 119),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3425⟩,⟨⟨(R u10 Z683 10),(R Z4759 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1384 91),(R (R Z6022 u55 55) u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7643,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3652⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4036 u8 8),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z830,Z5069,Z830,Z830⟩,⟨Z1545,(R (R Z6525 u55 55) u119 119),Z1545,Z1545⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z323 u8 8),(R Z4301 u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1036,Z5218,Z1036,Z1036⟩,⟨(R Z1733 u38 38),(R (R Z6899 u55 55) u119 119),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u91 Z544 91),(R Z4572 u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1235,Z5602,Z1235,Z1235⟩,⟨Z2053,(R (R Z7305 u55 55) u119 119),Z2053,Z2053⟩,Z3491⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z4788 u8 8),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u27 Z1402 27),Z6071,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u108 Z2479 108),Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4112 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z905,Z5096,Z905,Z905⟩,⟨(R u27 Z1572 27),(R (R Z6622 u55 55) u119 119),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2944 121)⟩,⟨⟨Z384,Z4356,Z384,Z384⟩,⟨(R u54 Z1113 54),Z5352,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z1813 u100 100),Z6951,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z596,Z4648,Z596,Z596⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5712 u100 100),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2134 46),(R (R Z7375 u55 55) u119 119),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3564⟩,⟨⟨Z755,(R Z4829 u8 8),Z755,Z755⟩,⟨(R u85 Z1475 85),Z6237,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u116 Z2581 116),Z3789⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4180 u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z935,Z5134,Z935,Z935⟩,⟨Z1623,Z6770,Z1623,Z1623⟩,(R u121 Z2981 121)⟩,⟨⟨Z400,Z4428,Z400,Z400⟩,⟨Z1156,Z5417,Z1156,Z1156⟩,⟨(R (R (R u37 Z1888 37) u38 38) u45 45),Z7056,(R (R (R u37 Z1888 37) u38 38) u45 45),(R (R (R u37 Z1888 37) u38 38) u45 45)⟩,Z3373⟩,⟨⟨Z650,(R Z4724 u124 124),Z650,Z650⟩,⟨Z1355,Z5868,Z1355,Z1355⟩,⟨(R u108 Z2262 108),(R (R Z7459 u55 55) u119 119),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3614⟩,⟨⟨Z787,(R Z4876 u8 8),Z787,Z787⟩,⟨Z1507,Z6302,Z1507,Z1507⟩,(R (R u116 Z2695 116) u124 124),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z799 u8 8),(R (R Z4886 u8 8) u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1512,(R (R Z6341 u55 55) u119 119),Z1512,Z1512⟩,(R u54 (R u37 Z2706 37) 54)⟩,⟨⟨Z178,Z4200,Z178,Z178⟩,⟨(R u27 Z954 27),Z5146,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1632 u64 64),Z6782,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z405,Z4456,Z405,Z405⟩,⟨(R u85 Z1177 85),Z5436,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1894 101),(R (R Z7066 u55 55) u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z3382⟩,⟨⟨(R Z669 u69 69),(R Z4740 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1363 27),Z5966,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z7504,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4004 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z818,Z4937,Z818,Z818⟩,⟨Z1534,Z6458,Z1534,Z1534⟩,(R u54 (R Z2779 u38 38) 54)⟩,⟨⟨(R Z272 u38 38),Z4264,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1014 u52 52),Z5181,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6837 u55 55) u119 119),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z481 10),Z4532,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1219,Z5490,Z1219,Z1219⟩,⟨(R u47 (R u37 Z1973 37) 47),Z7118,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,Z3446⟩,⟨⟨(R u10 Z688 10),(R Z4766 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1390 91),Z6041,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 (R Z2403 u45 45) 47),(R (R Z7665 u55 55) u119 119),(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4052,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5075,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1550,(R (R Z6561 u55 55) u119 119),Z1550,Z1550⟩,(R u121 Z2932 121)⟩,⟨⟨Z334,Z4316,Z334,Z334⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5314,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1760 u100 100),Z6924,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u91 Z557 91),(R Z4588 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1243,Z5657,Z1243,Z1243⟩,⟨(R Z2062 u100 100),(R (R Z7318 u55 55) u119 119),(R Z2062 u100 100),(R Z2062 u100 100)⟩,Z3510⟩,⟨⟨Z729,(R Z4800 u8 8),Z729,Z729⟩,⟨(R u91 Z1423 91),(R (R Z6096 u55 55) u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2499 57),Z3747⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z918,Z5104,Z918,Z918⟩,⟨(R u91 Z1590 91),Z6732,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2949 57)⟩,⟨⟨Z389,Z4372,Z389,Z389⟩,⟨(R u85 Z1124 85),Z5362,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1822,Z6974,Z1822,Z1822⟩,Z3322⟩,⟨⟨(R u108 Z610 108),(R Z4664 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5770 u100 100),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2168 u74 74) u110 110),Z7424,(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,Z3577⟩,⟨⟨(R Z772 u111 111),(R Z4836 u8 8),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u85 Z1487 85),Z6253,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z2616 u52 52) u55 55),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z803 u8 8),(R (R Z4891 u8 8) u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1518,Z6354,Z1518,Z1518⟩,(R u54 Z2755 54)⟩,⟨⟨(R Z189 u100 100),(R Z4216 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z979 91),Z5159,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1641 128),(R (R Z6791 u55 55) u119 119),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4472,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1188 85),(R Z5444 u100 100),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1899 101),Z7074,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3390⟩,⟨⟨Z673,(R Z4749 u8 8),Z673,Z673⟩,⟨(R u27 Z1377 27),Z5986,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 Z2342 46),(R (R Z7520 u55 55) u119 119),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4016 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z822,(R Z5002 u100 100),Z822,Z822⟩,⟨Z1538,(R (R Z6485 u55 55) u119 119),Z1538,Z1538⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R Z295 u69 69),Z4272,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1027,Z5189,Z1027,Z1027⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6848,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u54 (R u46 Z3166 46) 54)⟩,⟨⟨(R u10 Z485 10),(R Z4544 u124 124),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1227 u8 8),Z5530,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2011,Z7129,Z2011,Z2011⟩,Z3472⟩,⟨⟨Z699,(R Z4776 u8 8),Z699,Z699⟩,⟨Z1394,Z6054,Z1394,Z1394⟩,⟨(R u47 Z2407 47),(R (R Z7710 u55 55) u119 119),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,Z5084,Z883,Z883⟩,⟨(R u27 Z1559 27),Z6570,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z349 u69 69),Z4328,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1106,(R Z5330 u100 100),Z1106,Z1106⟩,⟨Z1765,Z6935,Z1765,Z1765⟩,(R u128 Z3304 128)⟩,⟨⟨(R u10 Z566 10),(R Z4612 u124 124),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1248,Z5678,Z1248,Z1248⟩,⟨(R u121 Z2093 121),Z7343,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3539⟩,⟨⟨Z735,(R Z4807 u8 8),Z735,Z735⟩,⟨(R Z1446 u124 124),Z6122,(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2537,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,Z5114,Z927,Z927⟩,⟨(R u91 Z1597 91),Z6738,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2953 57)⟩,⟨⟨Z393,Z4388,Z393,Z393⟩,⟨Z1132,(R Z5375 u100 100),Z1132,Z1132⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6990 u55 55) u119 119),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3341⟩,⟨⟨Z621,(R Z4684 u124 124),Z621,Z621⟩,⟨(R u10 Z1324 10),Z5803,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2194 u44 44),Z7434,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3593⟩,⟨⟨(R Z776 u111 111),(R Z4853 u8 8),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1500,Z6258,Z1500,Z1500⟩,(R u116 Z2630 116),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3976 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,(R Z4899 u8 8),Z808,Z808⟩,⟨Z1524,Z6366,Z1524,Z1524⟩,(R u54 Z2762 54)⟩,⟨⟨(R Z193 u100 100),Z4232,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z989,Z5171,Z989,Z989⟩,⟨Z1646,Z6798,Z1646,Z1646⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 Z460 10),Z4492,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1203,Z5457,Z1203,Z1203⟩,⟨(R u101 Z1935 101),Z7085,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z3417⟩,⟨⟨(R u46 Z680 46),(R Z4755 u8 8),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1381 91),Z5998,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),(R (R Z7537 u55 55) u119 119),(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3644⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4032 u8 8),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z826,Z5065,Z826,Z826⟩,⟨Z1542,Z6494,Z1542,Z1542⟩,(R u57 Z2915 57)⟩,⟨⟨Z300,Z4288,Z300,Z300⟩,⟨(R u116 Z1033 116),Z5197,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1712,Z6887,Z1712,Z1712⟩,(R u128 Z3197 128)⟩,⟨⟨(R u27 Z524 27),(R Z4560 u100 100),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1232,(R (R Z5548 u100 100) u124 124),Z1232,Z1232⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7150 u55 55) u119 119),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3486⟩,⟨⟨(R Z718 u74 74),(R Z4784 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1399 27),Z6068,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u47 Z2444 47),Z3696⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4096,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z898,Z5090,Z898,Z898⟩,⟨(R u27 Z1566 27),(R (R Z6594 u55 55) u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2941 121)⟩,⟨⟨Z381,Z4344,Z381,Z381⟩,⟨(R u54 Z1110 54),(R Z5349 u124 124),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1788,(R (R Z6944 u55 55) u119 119),Z1788,Z1788⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R u10 Z579 10),Z4628,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1252,Z5707,Z1252,Z1252⟩,⟨Z2117,(R (R Z7360 u55 55) u119 119),Z2117,Z2117⟩,Z3547⟩,⟨⟨(R u47 Z742 47),(R Z4826 u8 8),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1470,(R (R Z6161 u55 55) u119 119),Z1470,Z1470⟩,(R Z2565 u52 52),Z3784⟩⟩,⟨⟨⟨Z139,Z4164,Z139,Z139⟩,⟨Z932,Z5129,Z932,Z932⟩,⟨Z1614,Z6767,Z1614,Z1614⟩,(R u121 Z2978 121)⟩,⟨⟨Z397,(R Z4412 u124 124),Z397,Z397⟩,⟨(R Z1147 u118 118),(R Z5400 u124 124),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u37 Z1880 37),(R (R Z7007 u55 55) u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3355⟩,⟨⟨(R Z644 u45 45),Z4704,(R Z644 u45 45),(R Z644 u45 45)⟩,⟨Z1346,Z5816,Z1346,Z1346⟩,⟨(R u108 Z2250 108),Z7445,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3603⟩,⟨⟨Z781,(R (R Z4866 u8 8) u100 100),Z781,Z781⟩,⟨Z1504,(R (R Z6286 u55 55) u119 119),Z1504,Z1504⟩,(R u116 Z2680 116),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3991 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z812,Z4906,Z812,Z812⟩,⟨Z1528,(R (R Z6393 u55 55) u119 119),Z1528,Z1528⟩,(R u54 Z2771 54)⟩,⟨⟨Z247,Z4248,Z247,Z247⟩,⟨Z1006,Z5176,Z1006,Z1006⟩,⟨(R u128 Z1651 128),Z6821,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z472 10),(R Z4516 u100 100),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1210,(R Z5472 u100 100),Z1210,Z1210⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7108,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,Z3437⟩,⟨⟨(R u46 (R u10 Z684 10) 46),(R Z4761 u8 8),(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,⟨(R u91 Z1385 91),(R (R Z6023 u55 55) u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 Z2388 47),Z7644,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4039 u8 8) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z833 1),Z5071,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1546,(R (R Z6526 u55 55) u119 119),Z1546,Z1546⟩,(R u57 Z2925 57)⟩,⟨⟨(R Z324 u8 8),(R Z4303 u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1070 85),(R Z5237 u100 100),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1734 u38 38),Z6917,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u91 Z546 91),(R Z4573 u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1238,(R Z5613 u100 100),Z1238,Z1238⟩,⟨(R Z2058 u100 100),Z7308,(R Z2058 u100 100),(R Z2058 u100 100)⟩,Z3493⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4792 u8 8),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u27 Z1403 27),Z6072,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u128 (R u108 Z2480 108) 128),Z3742⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4116,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z906,Z5098,Z906,Z906⟩,⟨(R u91 Z1580 91),(R (R Z6623 u55 55) u119 119),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2945 121)⟩,⟨⟨Z385,(R Z4359 u124 124),Z385,Z385⟩,⟨(R u54 Z1114 54),(R Z5353 u100 100),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1814 u100 100),(R (R Z6957 u55 55) u119 119),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u108 Z598 108),Z4652,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5713 u100 100),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 (R u10 Z2135 10) 46),Z7399,(R u46 (R u10 Z2135 10) 46),(R u46 (R u10 Z2135 10) 46)⟩,Z3566⟩,⟨⟨Z758,(R Z4831 u8 8),Z758,Z758⟩,⟨Z1476,Z6239,Z1476,Z1476⟩,(R u116 Z2582 116),Z3792⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4184,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z936,Z5136,Z936,Z936⟩,⟨(R Z1628 u64 64),Z6771,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u121 Z2982 121)⟩,⟨⟨Z401,(R Z4432 u100 100),Z401,Z401⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z5421 u100 100),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u101 Z1889 101),Z7057,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z3375⟩,⟨⟨Z656,(R Z4728 u124 124),Z656,Z656⟩,⟨(R Z1356 u74 74),(R Z5869 u124 124),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R Z7466 u55 55) u119 119),(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,Z3615⟩,⟨⟨Z789,(R Z4879 u8 8),Z789,Z789⟩,⟨Z1508,Z6310,Z1508,Z1508⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,(R Z4887 u8 8),Z800,Z800⟩,⟨Z1513,(R (R Z6342 u55 55) u119 119),Z1513,Z1513⟩,(R u54 (R u37 Z2708 37) 54)⟩,⟨⟨Z179,Z4204,Z179,Z179⟩,⟨(R u91 Z967 91),(R Z5150 u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1634,Z6783,Z1634,Z1634⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z406,(R Z4460 u124 124),Z406,Z406⟩,⟨Z1180,Z5437,Z1180,Z1180⟩,⟨(R u101 Z1895 101),Z7070,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z3384⟩,⟨⟨(R Z670 u69 69),(R Z4744 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1367 27),Z5970,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2320 101),(R (R Z7510 u55 55) u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4007 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z819,Z4946,Z819,Z819⟩,⟨Z1535,Z6460,Z1535,Z1535⟩,Z2859⟩,⟨⟨Z287,Z4268,Z287,Z287⟩,⟨(R u116 Z1019 116),Z5182,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6839,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z482 10),Z4536,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1223,(R Z5503 u124 124),Z1223,Z1223⟩,⟨(R u101 Z1985 101),Z7119,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3449⟩,⟨⟨(R u46 (R u10 Z689 10) 46),(R Z4767 u8 8),(R u46 (R u10 Z689 10) 46),(R u46 (R u10 Z689 10) 46)⟩,⟨(R u91 Z1391 91),Z6042,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 (R Z2404 u45 45) 47),Z7688,(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z866 65),Z5076,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1553,(R (R Z6562 u55 55) u119 119),Z1553,Z1553⟩,(R u121 Z2933 121)⟩,⟨⟨Z343,Z4320,Z343,Z343⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5316,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1761 u100 100),(R (R Z6930 u55 55) u119 119),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u91 Z558 91),Z4596,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1244,(R Z5668 u100 100),Z1244,Z1244⟩,⟨(R Z2063 u100 100),Z7333,(R Z2063 u100 100),(R Z2063 u100 100)⟩,Z3512⟩,⟨⟨(R u47 Z731 47),(R Z4802 u8 8),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u91 Z1425 91),Z6106,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u57 Z2503 57),Z3749⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4136,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,(R Z5105 u100 100),Z920,Z920⟩,⟨(R u91 Z1591 91),Z6733,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2950 57)⟩,⟨⟨Z390,Z4376,Z390,Z390⟩,⟨(R u85 Z1126 85),(R Z5363 u100 100),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1825,(R (R Z6980 u55 55) u119 119),Z1825,Z1825⟩,Z3327⟩,⟨⟨(R u108 Z611 108),Z4668,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5775 u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,Z7425,Z2170,Z2170⟩,Z3579⟩,⟨⟨(R Z773 u111 111),(R Z4842 u8 8),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u85 Z1488 85),Z6254,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R Z2618 u52 52),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z805,(R Z4892 u8 8),Z805,Z805⟩,⟨Z1519,Z6358,Z1519,Z1519⟩,(R u54 Z2757 54)⟩,⟨⟨(R Z190 u100 100),Z4220,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z980 91),Z5163,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1642 128),Z6795,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u65 Z443 65),(R Z4476 u100 100),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1199 u119 119),Z5445,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1901 101),(R (R Z7080 u55 55) u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3412⟩,⟨⟨(R u46 Z675 46),(R Z4751 u8 8),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1378 91),Z5990,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2345 46),Z7522,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3639⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4020 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z823,(R Z5017 u100 100),Z823,Z823⟩,⟨Z1539,(R (R Z6486 u55 55) u119 119),Z1539,Z1539⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R Z296 u69 69),(R Z4276 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u116 Z1028 116),(R Z5190 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6854 u55 55) u119 119),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u54 (R u46 Z3175 46) 54)⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨Z1228,(R Z5532 u100 100),Z1228,Z1228⟩,⟨Z2028,(R (R Z7135 u55 55) u119 119),Z2028,Z2028⟩,Z3475⟩,⟨⟨Z700,(R Z4777 u8 8),Z700,Z700⟩,⟨(R u27 Z1395 27),Z6062,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,(R (R Z7739 u55 55) u119 119),Z2435,Z2435⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z885,(R Z5085 u124 124),Z885,Z885⟩,⟨(R u27 Z1560 27),Z6571,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z350 u69 69),(R Z4332 u100 100),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1107,Z5340,Z1107,Z1107⟩,⟨Z1773,Z6936,Z1773,Z1773⟩,(R u128 Z3305 128)⟩,⟨⟨(R u10 Z567 10),Z4616,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1249,Z5700,Z1249,Z1249⟩,⟨(R u121 Z2096 121),(R (R Z7351 u55 55) u119 119),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3540⟩,⟨⟨(R u47 Z737 47),(R Z4809 u8 8),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1447,Z6126,Z1447,Z1447⟩,Z2541,Z3757⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4152 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z929,(R Z5117 u100 100),Z929,Z929⟩,⟨(R u91 Z1598 91),Z6739,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2954 57)⟩,⟨⟨Z394,Z4396,Z394,Z394⟩,⟨Z1133,(R Z5378 u100 100),Z1133,Z1133⟩,⟨(R (R Z1843 u44 44) u52 52),Z6992,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3351⟩,⟨⟨(R Z640 u45 45),Z4688,(R Z640 u45 45),(R Z640 u45 45)⟩,⟨(R u10 Z1327 10),(R Z5811 u124 124),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u108 Z2198 108),Z7435,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3596⟩,⟨⟨Z777,(R Z4855 u8 8),Z777,Z777⟩,⟨Z1501,Z6262,Z1501,Z1501⟩,(R Z2646 u119 119),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3980 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z809,(R Z4900 u8 8),Z809,Z809⟩,⟨Z1525,Z6368,Z1525,Z1525⟩,(R u54 Z2764 54)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4236,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z995,Z5172,Z995,Z995⟩,⟨(R u128 Z1647 128),(R (R Z6804 u55 55) u119 119),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z463 10),(R Z4504 u124 124),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1205,Z5462,Z1205,Z1205⟩,⟨(R u101 Z1938 101),Z7086,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z3418⟩,⟨⟨(R u46 Z681 46),(R Z4757 u8 8),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1382 91),Z6000,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),(R (R Z7544 u55 55) u119 119),(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4033 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z827,Z5066,Z827,Z827⟩,⟨Z1543,Z6498,Z1543,Z1543⟩,(R u57 Z2917 57)⟩,⟨⟨Z320,Z4299,Z320,Z320⟩,⟨(R u116 Z1034 116),(R Z5198 u100 100),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1726,Z6889,Z1726,Z1726⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R u27 Z531 27),(R Z4564 u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1233,Z5596,Z1233,Z1233⟩,⟨(R (R Z2035 u8 8) u38 38),Z7296,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3488⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4786 u8 8),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u27 Z1400 27),Z6069,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u46 Z2450 46),Z3706⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4100,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z901,Z5093,Z901,Z901⟩,⟨(R u27 Z1570 27),(R (R Z6595 u55 55) u119 119),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2942 121)⟩,⟨⟨Z382,Z4348,Z382,Z382⟩,⟨(R u54 Z1111 54),Z5350,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1791,Z6948,Z1791,Z1791⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z582,(R Z4640 u124 124),Z582,Z582⟩,⟨Z1253,(R Z5710 u100 100),Z1253,Z1253⟩,⟨(R u46 Z2122 46),Z7362,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3550⟩,⟨⟨Z752,(R Z4827 u8 8),Z752,Z752⟩,⟨(R Z1472 u21 21),(R (R Z6162 u55 55) u119 119),(R Z1472 u21 21),(R Z1472 u21 21)⟩,(R u116 Z2570 116),Z3786⟩⟩,⟨⟨⟨Z141,Z4168,Z141,Z141⟩,⟨Z933,Z5131,Z933,Z933⟩,⟨Z1618,Z6768,Z1618,Z1618⟩,(R u121 Z2979 121)⟩,⟨⟨Z398,Z4416,Z398,Z398⟩,⟨Z1148,Z5401,Z1148,Z1148⟩,⟨(R u37 Z1881 37),(R (R Z7014 u55 55) u119 119),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z3359⟩,⟨⟨Z647,(R Z4712 u124 124),Z647,Z647⟩,⟨Z1351,Z5839,Z1351,Z1351⟩,⟨(R u108 Z2253 108),(R (R Z7451 u55 55) u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3604⟩,⟨⟨Z783,(R Z4869 u8 8),Z783,Z783⟩,⟨Z1505,(R (R Z6288 u55 55) u119 119),Z1505,Z1505⟩,(R u116 Z2686 116),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3992 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z814,Z4908,Z814,Z814⟩,⟨Z1529,(R (R Z6394 u55 55) u119 119),Z1529,Z1529⟩,(R u54 (R Z2776 u38 38) 54)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4252,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1010,Z5177,Z1010,Z1010⟩,⟨(R u128 Z1652 128),(R (R Z6827 u55 55) u119 119),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z475 10),Z4520,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1212,Z5477,Z1212,Z1212⟩,⟨(R u37 Z1962 37),Z7109,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3441⟩,⟨⟨Z685,(R Z4762 u8 8),Z685,Z685⟩,⟨(R u91 Z1387 91),Z6030,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2389 47),(R (R Z7650 u55 55) u119 119),(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4040 u8 8) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z840 1),Z5072,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1547,Z6534,Z1547,Z1547⟩,(R u57 Z2929 57)⟩,⟨⟨Z326,(R Z4304 u124 124),Z326,Z326⟩,⟨(R u85 Z1072 85),(R Z5258 u100 100),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1735 u38 38),Z6920,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨(R u91 Z548 91),(R Z4576 u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1239,Z5618,Z1239,Z1239⟩,⟨(R Z2059 u100 100),Z7310,(R Z2059 u100 100),(R Z2059 u100 100)⟩,Z3495⟩,⟨⟨Z724,(R Z4793 u8 8),Z724,Z724⟩,⟨(R u27 Z1404 27),(R (R Z6093 u55 55) u119 119),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u128 Z2481 128),Z3743⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4120,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z908,(R Z5099 u124 124),Z908,Z908⟩,⟨(R u91 Z1584 91),(R (R Z6624 u55 55) u119 119),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2946⟩,⟨⟨Z386,(R Z4360 u124 124),Z386,Z386⟩,⟨(R u54 Z1115 54),Z5356,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R Z1815 u100 100),Z6971,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3317⟩,⟨⟨(R u108 Z600 108),Z4656,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5714 u100 100) u124 124),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 (R u10 Z2136 10) 46),Z7401,(R u46 (R u10 Z2136 10) 46),(R u46 (R u10 Z2136 10) 46)⟩,Z3568⟩,⟨⟨Z761,(R Z4832 u8 8),Z761,Z761⟩,⟨(R u85 Z1481 85),Z6246,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u116 Z2583 116),Z3810⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4188,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z941 27),(R Z5138 u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1629 u64 64),(R (R Z6777 u55 55) u119 119),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z402,Z4436,Z402,Z402⟩,⟨(R (R Z1174 u21 21) u55 55),Z5431,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u101 Z1890 101),Z7058,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z3376⟩,⟨⟨(R Z665 u69 69),(R Z4733 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1357 u74 74),Z5871,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R u108 Z2272 108) u124 124),Z7501,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3616⟩,⟨⟨Z793,(R Z4882 u8 8),Z793,Z793⟩,⟨Z1509,Z6312,Z1509,Z1509⟩,(R (R u116 (R Z2698 u100 100) 116) u124 124),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z801 u8 8),(R Z4888 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1515,(R (R Z6343 u55 55) u119 119),Z1515,Z1515⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z184,Z4208,Z184,Z184⟩,⟨(R u91 Z971 91),(R Z5153 u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1635,Z6784,Z1635,Z1635⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4464,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1182,Z5441,Z1182,Z1182⟩,⟨(R u101 Z1896 101),Z7072,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3385⟩,⟨⟨Z671,(R Z4747 u8 8),Z671,Z671⟩,⟨(R u27 Z1371 27),Z5974,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2322 101),Z7512,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4008 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z820,(R Z4969 u100 100),Z820,Z820⟩,⟨Z1536,Z6462,Z1536,Z1536⟩,(R u54 Z2875 54)⟩,⟨⟨Z290,Z4269,Z290,Z290⟩,⟨(R u116 Z1022 116),(R Z5187 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6840,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z3155⟩,⟨⟨(R u10 Z483 10),Z4539,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1224 u8 8),Z5508,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1988 101),(R (R Z7126 u55 55) u119 119),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z3469⟩,⟨⟨(R u46 (R u10 Z690 10) 46),(R Z4769 u8 8),(R u46 (R u10 Z690 10) 46),(R u46 (R u10 Z690 10) 46)⟩,⟨(R u91 Z1392 91),Z6044,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 (R Z2405 u45 45) 47),(R (R Z7695 u55 55) u119 119),(R u47 (R Z2405 u45 45) 47),(R u47 (R Z2405 u45 45) 47)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5077,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1554 27),(R (R Z6564 u55 55) u119 119),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z347 u69 69),Z4324,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5317 u100 100),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1762 u100 100),Z6932,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u128 Z3299 128)⟩,⟨⟨Z560,Z4600,Z560,Z560⟩,⟨Z1246,(R Z5670 u100 100),Z1246,Z1246⟩,⟨Z2064,Z7335,Z2064,Z2064⟩,Z3515⟩,⟨⟨(R u47 Z733 47),(R Z4804 u8 8),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u91 Z1426 91),Z6110,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2516 121),Z3750⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,Z5107,Z922,Z922⟩,⟨(R u91 Z1592 91),Z6734,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2951 57)⟩,⟨⟨Z391,Z4380,Z391,Z391⟩,⟨(R u85 Z1127 85),(R Z5370 u124 124),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1831,Z6982,Z1831,Z1831⟩,Z3337⟩,⟨⟨(R Z612 u74 74),Z4672,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1307,(R (R Z5783 u100 100) u124 124),Z1307,Z1307⟩,⟨(R u47 Z2181 47),Z7426,(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3589⟩,⟨⟨(R Z774 u111 111),(R (R Z4846 u8 8) u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u85 Z1493 85),Z6255,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R (R Z2619 u52 52) u55 55),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z806,(R Z4894 u8 8),Z806,Z806⟩,⟨Z1521,Z6362,Z1521,Z1521⟩,(R u54 Z2758 54)⟩,⟨⟨(R Z191 u100 100),Z4224,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z982 91),Z5164,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1644,Z6796,Z1644,Z1644⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4480,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1201,Z5452,Z1201,Z1201⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7083,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z3413⟩,⟨⟨(R u10 Z676 10),(R Z4752 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1379 91),Z5994,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2348 46),(R (R Z7529 u55 55) u119 119),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3641⟩⟩,⟨⟨⟨Z35,(R Z4024 u8 8),Z35,Z35⟩,⟨Z824,Z5059,Z824,Z824⟩,⟨Z1540,(R (R Z6487 u55 55) u119 119),Z1540,Z1540⟩,(R u116 Z2904 116)⟩,⟨⟨(R Z297 u69 69),Z4280,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u116 Z1030 116),Z5192,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6861 u55 55) u119 119),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u54 (R u46 Z3178 46) 54)⟩,⟨⟨(R u27 Z518 27),Z4552,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1229,(R Z5544 u100 100),Z1229,Z1229⟩,⟨(R Z2032 u38 38),Z7137,(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3479⟩,⟨⟨Z705,(R Z4780 u8 8),Z705,Z705⟩,⟨(R u27 Z1396 27),Z6064,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u47 (R u46 Z2437 46) 47),(R (R Z7746 u55 55) u119 119),(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4084 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z894,Z5086,Z894,Z894⟩,⟨(R u27 Z1564 27),Z6572,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z352 u69 69),Z4336,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u54 Z1108 54),Z5341,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1786,Z6937,Z1786,Z1786⟩,(R u128 Z3306 128)⟩,⟨⟨(R u10 Z576 10),Z4620,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1250,Z5703,Z1250,Z1250⟩,⟨(R u121 Z2102 121),Z7353,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3545⟩,⟨⟨Z738,(R (R Z4810 u8 8) u124 124),Z738,Z738⟩,⟨(R Z1468 u21 21),Z6130,(R Z1468 u21 21),(R Z1468 u21 21)⟩,(R u54 Z2547 54),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z930,Z5120,Z930,Z930⟩,⟨Z1606,Z6740,Z1606,Z1606⟩,(R u57 Z2955 57)⟩,⟨⟨Z395,Z4404,Z395,Z395⟩,⟨Z1135,(R Z5380 u100 100),Z1135,Z1135⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6999 u55 55) u119 119),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3352⟩,⟨⟨(R Z642 u45 45),Z4692,(R Z642 u45 45),(R Z642 u45 45)⟩,⟨Z1329,Z5812,Z1329,Z1329⟩,⟨(R u108 Z2205 108),(R (R Z7442 u55 55) u119 119),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3599⟩,⟨⟨Z778,(R (R Z4861 u8 8) u100 100),Z778,Z778⟩,⟨Z1502,Z6263,Z1502,Z1502⟩,(R u116 Z2674 116),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z810,(R (R Z4901 u8 8) u124 124),Z810,Z810⟩,⟨Z1526,Z6370,Z1526,Z1526⟩,(R u54 Z2766 54)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4240,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1001,Z5174,Z1001,Z1001⟩,⟨(R u128 Z1648 128),Z6819,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z469 10),Z4508,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1206,(R Z5469 u100 100),Z1206,Z1206⟩,⟨Z1958,Z7087,Z1958,Z1958⟩,Z3420⟩,⟨⟨(R u10 Z682 10),(R (R Z4758 u8 8) u100 100),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1383 91),(R (R Z6021 u55 55) u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),(R (R Z7641 u55 55) u119 119),(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4035 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z828,Z5067,Z828,Z828⟩,⟨Z1544,Z6500,Z1544,Z1544⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z322 u8 8),Z4300,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u116 Z1035 116),Z5206,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1728,Z6891,Z1728,Z1728⟩,Z3211⟩,⟨⟨Z534,(R Z4568 u100 100),Z534,Z534⟩,⟨Z1234,(R Z5598 u100 100),Z1234,Z1234⟩,⟨Z2052,Z7297,Z2052,Z2052⟩,Z3489⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4787 u8 8),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u27 Z1401 27),Z6070,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u128 (R u108 Z2478 108) 128),Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4108,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z904,Z5095,Z904,Z904⟩,⟨(R u27 Z1571 27),(R (R Z6621 u55 55) u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2943 121)⟩,⟨⟨Z383,Z4355,Z383,Z383⟩,⟨Z1112,Z5351,Z1112,Z1112⟩,⟨(R Z1812 u100 100),Z6949,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z590 u44 44),Z4644,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5711 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R u10 Z2124 10) 46),(R (R Z7368 u55 55) u119 119),(R u46 (R u10 Z2124 10) 46),(R u46 (R u10 Z2124 10) 46)⟩,Z3563⟩,⟨⟨Z753,(R (R Z4828 u8 8) u100 100),Z753,Z753⟩,⟨(R Z1473 u21 21),(R (R Z6164 u55 55) u119 119),(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u116 Z2571 116),Z3787⟩⟩,⟨⟨⟨Z161,Z4176,Z161,Z161⟩,⟨Z934,Z5132,Z934,Z934⟩,⟨Z1620,Z6769,Z1620,Z1620⟩,(R u121 Z2980 121)⟩,⟨⟨Z399,Z4424,Z399,Z399⟩,⟨Z1154,(R Z5415 u124 124),Z1154,Z1154⟩,⟨(R u37 Z1883 37),Z7054,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3372⟩,⟨⟨Z648,Z4716,Z648,Z648⟩,⟨(R Z1354 u74 74),(R Z5847 u124 124),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2256 108),Z7453,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3613⟩,⟨⟨Z784,(R Z4874 u8 8),Z784,Z784⟩,⟨Z1506,Z6294,Z1506,Z1506⟩,(R (R u116 (R Z2694 u100 100) 116) u124 124),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3996 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z815,Z4909,Z815,Z815⟩,⟨Z1531,Z6450,Z1531,Z1531⟩,(R u54 (R Z2777 u38 38) 54)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4256,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1011 u52 52),Z5179,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1653,Z6829,Z1653,Z1653⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z478 10),Z4524,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1214,(R Z5478 u124 124),Z1214,Z1214⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7110,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,Z3443⟩,⟨⟨(R u46 Z686 46),(R Z4764 u8 8),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1388 91),Z6038,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2392 47),Z7652,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3660⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4044 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z852 u21 21),Z5073,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1548,Z6536,Z1548,Z1548⟩,(R u121 Z2930 121)⟩,⟨⟨Z331,Z4308,Z331,Z331⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5273 u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1737 u38 38),Z6921,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u91 Z554 91),(R (R Z4580 u100 100) u124 124),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1240,Z5634,Z1240,Z1240⟩,⟨(R Z2060 u100 100),Z7311,(R Z2060 u100 100),(R Z2060 u100 100)⟩,Z3496⟩,⟨⟨Z726,(R (R Z4796 u8 8) u124 124),Z726,Z726⟩,⟨(R u91 Z1421 91),(R (R Z6094 u55 55) u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2488,Z3745⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4124,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z909,Z5100,Z909,Z909⟩,⟨(R u91 Z1585 91),Z6722,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2947 57)⟩,⟨⟨Z387,Z4364,Z387,Z387⟩,⟨(R u85 Z1122 85),(R Z5360 u124 124),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1817,Z6972,Z1817,Z1817⟩,Z3319⟩,⟨⟨Z608,Z4659,Z608,Z608⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5715 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2145 108),Z7403,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3572⟩,⟨⟨Z764,(R Z4834 u8 8),Z764,Z764⟩,⟨(R u85 Z1482 85),Z6248,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R Z2592 u118 118),Z3811⟩⟩,⟨⟨⟨Z165,Z4192,Z165,Z165⟩,⟨(R u27 Z945 27),Z5142,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1630 u64 64),Z6779,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z403,Z4444,Z403,Z403⟩,⟨(R u85 Z1175 85),Z5432,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1891 101),Z7059,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z3378⟩,⟨⟨(R Z666 u69 69),(R Z4738 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1358 u74 74),(R Z5872 u124 124),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z7502,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,Z3617⟩,⟨⟨Z796,(R Z4884 u8 8),Z796,Z796⟩,⟨Z1510,Z6314,Z1510,Z1510⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124),Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31267 ok31267)
