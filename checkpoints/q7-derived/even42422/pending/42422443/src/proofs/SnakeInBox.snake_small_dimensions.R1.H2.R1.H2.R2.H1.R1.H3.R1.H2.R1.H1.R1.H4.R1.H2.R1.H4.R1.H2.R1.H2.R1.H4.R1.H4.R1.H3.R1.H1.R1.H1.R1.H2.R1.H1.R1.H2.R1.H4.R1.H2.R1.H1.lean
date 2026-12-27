import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s41512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808625) (lf 8781587017975575740452) (lf 57349)) (node (lf 1008911880453062808) (lf 878304193461829676) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100906021021) (lf 9372080991117006307372) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821457) (lf 7674476113383164837896) (lf 17248821457) (lf 17248821457))) (node (node (lf 756688309476966532) (lf 3260687) (lf 140753461313646) (lf 756688309476966532)) (node (lf 101716168319113) (lf 1144037463741677664) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602263833815416992) (lf 806222407751811080) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129722712165) (lf 9445804897225986129928) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 7822230220957885309074) (lf 3195205) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030849709) (lf 102266661453876) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 9529876494) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171728) (lf 792721504877150222) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1946329101) (lf 3473785) (lf 1946329101) (lf 1946329101)) (node (lf 4362543157) (lf 6420241642551826022428) (lf 4362543157) (lf 4362543157)) (node (lf 15101255893) (lf 129754184122419) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 9445615752638705991700) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 116061638510497148659564608) (lf 13960085584) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 878304193998700596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 9150620984139798331438) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918533) (lf 792714907404632072) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 112161730035853) (lf 3408159) (lf 112161730035853) (lf 112161730035853)) (node (lf 3020201997) (lf 94568200896536) (lf 3020201997) (lf 3020201997)) (node (lf 7822338331541218279556) (lf 9127223304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104396091621) (lf 81373255860236) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642887) (lf 3293521) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 138550948364346) (lf 483379) (lf 483379)) (node (lf 16040714383) (lf 936847138716516372) (lf 16040714383) (lf 16040714383)) (node (lf 958563) (lf 11812323342) (lf 958563) (lf 958563))) (node (node (lf 34636831121423) (lf 13087522846) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711688377) (lf 9298167905236374257692) (lf 16711688377) (lf 16711688377)) (node (lf 16711950537) (lf 13154312260) (lf 16711950537) (lf 16711950537)) (node (lf 16980598971) (lf 6936714450018637217824) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000343173) (lf 141304224555201) (lf 7674737355146901635140) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 963877535526600768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 9298167925027583557696) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 792723703497785352) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1204243) (lf 3162411) (lf 1204243) (lf 1204243)) (node (lf 130304812884133) (lf 125354795368476) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486466154191170060422) (lf 846753699786547212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 8781388846397831544844) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 3391845) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916265447573) (lf 138552693194836) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 936847139521822752) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 8781587005880947834894) (lf 1859763) (lf 1859763))) (node (node (lf 10671546511) (lf 17047249022) (lf 10671546511) (lf 10671546511)) (node (lf 35738222026797) (lf 8486511172588747358248) (lf 35738222026797) (lf 35738222026797)) (node (lf 6107602973) (lf 13959299123) (lf 6107602973) (lf 6107602973)) (node (lf 141304224768237) (lf 107762877497376) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 8707800060372300988486) (lf 11208302727)) (node (lf 15503581351) (lf 139651400097918) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 9372063005305799114848) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720617126) (lf 8707745983091911983112) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 83417800140907063963435012) (lf 3359035) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11142328850567594819598) (lf 131952670539816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876635) (lf 1062947927746248716) (lf 876635) (lf 876635)) (node (lf 140203907735759) (lf 114358605185036) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550660253) (lf 3211631) (lf 12550660253) (lf 12550660253)) (node (lf 974871) (lf 136355548954736) (lf 974871) (lf 974871)) (node (lf 117112149942421) (lf 936838890433151012) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114389) (lf 7674584206371291693076) (lf 16712114389) (lf 16712114389))) (node (node (lf 10625756967207516225564) (lf 1080971123422527516) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810909) (lf 8412580083304722071596) (lf 68723570810909) (lf 68723570810909)) (node (lf 139653010866382) (lf 15972810803) (lf 139653010866382) (lf 139653010866382)) (node (lf 14093889002893308969022) (lf 891809494249029668) (lf 14093889002893308969022) (lf 14093889002893308969022))))) (node (node (node (node (lf 286727) (lf 70927023743041) (lf 9445804912619148918820) (lf 286727)) (node (lf 811043) (lf 1008913530458210348) (lf 811043) (lf 811043)) (node (lf 106115557073053) (lf 9297969756748374245422) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 9445363544462503018504) (lf 6913040483) (lf 6913040483))) (node (node (lf 900812294652502150) (lf 3391763) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 828755251310133384) (lf 1144039662764933220) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 811075) (lf 1112470480947937288) (lf 811075) (lf 811075)) (node (lf 62129722662957) (lf 6936615359831718608908) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1677910035) (lf 3342661) (lf 1677910035) (lf 1677910035)) (node (lf 106114751766697) (lf 126455917625396) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449731143) (lf 1071955127135223822) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107185) (lf 87970459942926) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805813389) (lf 3219847) (lf 10805813389) (lf 10805813389)) (node (lf 4362543145) (lf 8264952078723155656732) (lf 4362543145) (lf 4362543145)) (node (lf 15101255881) (lf 1112497972228702268) (lf 15101255881) (lf 15101255881)) (node (lf 1693423836756623416) (lf 8781541973183208931348) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 1089541) (lf 141304359002337) (lf 17181311104) (lf 1089541)) (node (lf 99517413499043) (lf 1026927929504596020) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341807) (lf 9297996781644673400884) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426148) (lf 7674512142180183867400) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1216014782356905990) (lf 3244321) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7315234829) (lf 126454038577176) (lf 7315234829) (lf 7315234829)) (node (lf 1630279) (lf 1112518859460280328) (lf 1630279) (lf 1630279)) (node (lf 139104396091565) (lf 6936696424625011425292) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13745439023113) (lf 3424599) (lf 13745439023113) (lf 13745439023113)) (node (lf 1532083) (lf 136352327729216) (lf 1532083) (lf 1532083)) (node (lf 184724396580942) (lf 9933086740) (lf 184724396580942) (lf 184724396580942)) (node (lf 811091) (lf 7305757407988951777294) (lf 811091) (lf 811091))) (node (node (lf 12819112095) (lf 13087703092) (lf 12819112095) (lf 12819112095)) (node (lf 9150449853405299277976) (lf 9150666010240467468316) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253227720) (lf 936857579513495603) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1144052860663447738) (lf 8707601881097975398432) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 11074117765) (lf 9482770506747171700960) (lf 9445624786226239815748) (lf 11074117765)) (node (lf 8412526040113757855876) (lf 1080971125838446656) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 9372026958916594040896) (lf 1581121) (lf 1581121)) (node (lf 1099008066820014244) (lf 882802293115224072) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1220755) (lf 3326251) (lf 1220755) (lf 1220755)) (node (lf 1062946280693858444) (lf 138548935098396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 110514274869385) (lf 891789696731340812) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897071) (lf 1062946278478807052) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893321) (lf 3359079) (lf 10268893321) (lf 10268893321)) (node (lf 134702859460757) (lf 138552827412566) (lf 134702859460757) (lf 134702859460757)) (node (lf 6107586579) (lf 10738393120) (lf 6107586579) (lf 6107586579)) (node (lf 8389599349) (lf 9445804900524521013262) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342749213) (lf 878307490654584856) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860085) (lf 8412499018511429255212) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402653) (lf 1062963868517138483) (lf 8389402653) (lf 8389402653)) (node (lf 141304224719037) (lf 7674737335355692335136) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 130855172161606) (lf 13355835527)) (node (lf 22542605918217) (lf 1117009268907638868) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557105825) (lf 9372063014101892137072) (lf 106115557105825) (lf 106115557105825)) (node (lf 893035) (lf 108860778528776) (lf 893035) (lf 893035))) (node (node (lf 83418980840616371656237060) (lf 3178813) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131404458762415) (lf 98967589650476) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925325) (lf 806225706689396750) (lf 1925325) (lf 1925325)) (node (lf 140203773452463) (lf 130851279847436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10604478610) (lf 3457393) (lf 10604478610) (lf 10604478610)) (node (lf 1515687) (lf 139654620758136) (lf 1515687) (lf 1515687)) (node (lf 134704470204565) (lf 16577232932) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 891809493175287828) (lf 16980549813) (lf 16980549813))) (node (node (lf 123705863954589) (lf 1008913529518686238) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919622172) (lf 954873083708735532) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139652339712158) (lf 17180917811) (lf 139652339712158) (lf 139652339712158)) (node (lf 141304358887615) (lf 1071953479344177188) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 9518817198302440767492) (lf 70926889590849) (lf 891820490170613828) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 1116999921515298860) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971885) (lf 8265006131814288850990) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 6936615357632695353352) (lf 15369789603) (lf 15369789603))) (node (node (lf 147337511018500) (lf 3227925) (lf 147337511018500) (lf 147337511018500)) (node (lf 7181033517) (lf 1144040762276560998) (lf 7181033517) (lf 7181033517)) (node (lf 1859779) (lf 846751500763291656) (lf 1859779) (lf 1859779)) (node (lf 13429734148749317144620) (lf 8781289767206029213708) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5838725143) (lf 3342663) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 139650057355316) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1712335) (lf 806234503185203220) (lf 1712335) (lf 1712335)) (node (lf 141303419347153) (lf 7231862345302922264590) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12684861581) (lf 3473789) (lf 12684861581) (lf 12684861581)) (node (lf 8120639529) (lf 1135017067730141212) (lf 8120639529) (lf 8120639529)) (node (lf 14430052505) (lf 12617441340) (lf 14430052505) (lf 14430052505)) (node (lf 1153058410315284664) (lf 8781587009179482718228) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4630585349) (lf 141304358904033) (lf 8781532987974186729532) (lf 4630585349)) (node (lf 125905692598437) (lf 1144021519816441908) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 8412724202890844700724) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681093) (lf 792721504474497032) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 96217938911367) (lf 3227941) (lf 96217938911367) (lf 96217938911367)) (node (lf 59927477723149) (lf 95667980976156) (lf 59927477723149) (lf 59927477723149)) (node (lf 12027736550504384708614) (lf 1153019920025387016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307497500845) (lf 87970325725196) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759285257) (lf 3195229) (lf 31337759285257) (lf 31337759285257)) (node (lf 33538930286613) (lf 15034024032) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579145) (lf 1112518860265586708) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 107761669537806) (lf 2007267) (lf 2007267))) (node (node (lf 105014166282383) (lf 14228676692) (lf 105014166282383) (lf 105014166282383)) (node (lf 11585104751533025091634) (lf 900814494077648926) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1117015867253129368) (lf 13289021510) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727732019261) (lf 1062946279820984352) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13221798021) (lf 9482770504547611443392) (lf 9445669822222513602628) (lf 13221798021)) (node (lf 6912598055) (lf 116561655914580) (lf 6912598055) (lf 6912598055)) (node (lf 11806492703664705601592) (lf 8412724220483030745172) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13208400242012121219110) (lf 1071953477465128968) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1728659) (lf 3424565) (lf 1728659) (lf 1728659)) (node (lf 1433647) (lf 126454441230366) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 936847138179645452) (lf 14027399365) (lf 14027399365)) (node (lf 110621361578709332567834702) (lf 107761535320076) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 101715094446217) (lf 3506535) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857885867424759956) (lf 136354475212896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 1153057305031344160) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 7231844334202947633172) (lf 8389566565) (lf 8389566565))) (node (node (lf 53330676293663) (lf 1080971123154092056) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 7084360466799689891884) (lf 35738221977645) (lf 35738221977645)) (node (lf 1567320846489042972) (lf 1071971067906097203) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 9445872513900345131196) (lf 114359947362336) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1122313) (lf 3195149) (lf 129756331606096) (lf 1122313)) (node (lf 10920724715757726105608) (lf 1080981571400237142) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 141300197695665) (lf 135799618560020) (lf 141300197695665) (lf 141300197695665)) (node (lf 1007723) (lf 8707800026287440527368) (lf 1007723) (lf 1007723))) (node (node (lf 86321931657349) (lf 3326269) (lf 86321931657349) (lf 86321931657349)) (node (lf 855780697969049742) (lf 116559775957036) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 128656686547138) (lf 96766553677838) (lf 128656686547138) (lf 128656686547138)) (node (lf 9372026984762097385646) (lf 6051198666989325418510) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1286173) (lf 3473779) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 8264843990133075312664) (lf 1466535) (lf 1466535)) (node (lf 12618104419007622332438) (lf 107764153450564) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 1071953478270435348) (lf 991351) (lf 991351))) (node (node (lf 123705863938201) (lf 109964250382376) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557187757) (lf 8412724198492798189612) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838113) (lf 5239505895649074839560) (lf 8657838113) (lf 8657838113)) (node (lf 17114816703) (lf 7305793448880598712356) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1597573) (lf 70926621089889) (lf 1071964475265761348) (lf 1597573)) (node (lf 55528894308389) (lf 1080971124630487086) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697964) (lf 9298167915131978907694) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876069) (lf 8781289765007005958152) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3408153) (lf 112711552966797) (lf 112711552966797)) (node (lf 1342130966965354530) (lf 1135043458626453624) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1459221259480481796) (lf 891811141637423112) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507057873125) (lf 6936642381429482881036) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10671546515) (lf 3342667) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564880040) (lf 125356808634426) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16040714439) (lf 135801498402836) (lf 16040714439) (lf 16040714439)) (node (lf 1153054011731837136) (lf 8781388847497343172622) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 103914386137229) (lf 3539327) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622745) (lf 9298113862040845713436) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 1112497972765573188) (lf 15101239449) (lf 15101239449)) (node (lf 8523833403) (lf 140747421515796) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483200005) (lf 141304224751841) (lf 114361826410556) (lf 2483200005)) (node (lf 99517413499013) (lf 1116999922454822970) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 8412724209487914467392) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 7674566185375712411656) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 113260302033030) (lf 3408169) (lf 113260302033030) (lf 113260302033030)) (node (lf 103915728511117) (lf 13423050780) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023044231) (lf 738667308125552652) (lf 127008023044231) (lf 127008023044231)) (node (lf 8855504637150434525356) (lf 6936714439023520940044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330428896601853558792) (lf 3342685) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93091568025198314593337364) (lf 16913072252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080978823360118984) (lf 135801498501152) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056419) (lf 108861181181966) (lf 2056419) (lf 2056419))) (node (node (lf 1302679) (lf 15436636262) (lf 1302679) (lf 1302679)) (node (lf 16845889723) (lf 9150368779262130241576) (lf 16845889723) (lf 16845889723)) (node (lf 6510305365) (lf 1112518863621029958) (lf 6510305365) (lf 6510305365)) (node (lf 8658067517) (lf 103364830920736) (lf 8658067517) (lf 8658067517)))) (node (node (node (lf 1543626759) (lf 3227907) (lf 8781713136357328388164) (lf 1543626759)) (node (lf 15503532199) (lf 126457260564582) (lf 15503532199) (lf 15503532199)) (node (lf 11806492703664571351072) (lf 9298185957018279116896) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 131407143297191) (lf 8781496930589865377800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004497941) (lf 3408183) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 117659019165736) (lf 7449600047) (lf 7449600047)) (node (lf 936859236700815496) (lf 12013633548) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090855) (lf 108861046964236) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805780617) (lf 3244397) (lf 10805780617) (lf 10805780617)) (node (lf 466983) (lf 138553766936676) (lf 466983) (lf 466983)) (node (lf 5704818709) (lf 846775147242684452) (lf 5704818709) (lf 5704818709)) (node (lf 7852564533) (lf 8707583860102396117012) (lf 7852564533) (lf 7852564533))) (node (node (lf 53330676293657) (lf 878296495806578716) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311917) (lf 7084387488397454164012) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101255839) (lf 15838576691) (lf 15101255839) (lf 15101255839)) (node (lf 1153060609204256956) (lf 130852622024736) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1188972293469052934) (lf 3326221) (lf 9445795929609149972560) (lf 1188972293469052934)) (node (lf 92919941079177) (lf 1035951072684589152) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933595545776) (lf 2023475) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040943843) (lf 130851011411976) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136316053) (lf 3440961) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 131952938975276) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480325) (lf 891811142040076302) (lf 15906480325) (lf 15906480325)) (node (lf 62129856946257) (lf 7674512145478718750734) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 33537319477261) (lf 3375481) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023615) (lf 9298023787849274884120) (lf 2023615) (lf 2023615)) (node (lf 1761479) (lf 1441843) (lf 1761479) (lf 1761479)) (node (lf 2040055) (lf 7674728321559367811092) (lf 2040055) (lf 2040055))) (node (node (lf 1008894837821505688) (lf 1116999921246863400) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 103916399665309) (lf 9150611975841031946284) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843361) (lf 792710509358055432) (lf 1843361) (lf 1843361)) (node (lf 70927023841401) (lf 7674737337554715590692) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 155653) (lf 70927023808609) (lf 129753378816036) (lf 155653)) (node (lf 1335331) (lf 878307491996762156) (lf 1335331) (lf 1335331)) (node (lf 106115557138605) (lf 6862999539014284247086) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101206689) (lf 76974940848136) (lf 15101206689) (lf 15101206689))) (node (node (lf 900803497552822404) (lf 3293455) (lf 9445804952201567518828) (lf 900803497552822404)) (node (lf 101716705222793) (lf 1080989267981631588) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 1112467182413004808) (lf 565315) (lf 565315)) (node (lf 68726792478821) (lf 5460875833932270125068) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822230218758660702340) (lf 3227973) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783081) (lf 105565196386356) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465223) (lf 12013649934) (lf 5436465223) (lf 5436465223)) (node (lf 1657395039200723024) (lf 6936696425724523053070) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 4093878293) (lf 3506553) (lf 4093878293) (lf 4093878293)) (node (lf 3825639465) (lf 900814493943431196) (lf 3825639465) (lf 3825639465)) (node (lf 14430150857) (lf 129754184212588) (lf 14430150857) (lf 14430150857)) (node (lf 1693423836756623476) (lf 7674737328758622568468) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 1597587) (lf 116061638510494949099438144) (lf 1071971072335528016) (lf 1597587)) (node (lf 95119098552483) (lf 878307492533633076) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592303) (lf 9298194936729743179822) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918501) (lf 6936642379230459625480) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 918828892453707908) (lf 3440927) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7315234853) (lf 13423018008) (lf 7315234853) (lf 7315234853)) (node (lf 8412634141899923931268) (lf 12013600776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057823949) (lf 8707529812508821061644) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7895918115861830975622) (lf 3342673) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417827) (lf 139650460008506) (lf 417827) (lf 417827)) (node (lf 1712209) (lf 1112503467102568468) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 1062946278613024782) (lf 958547) (lf 958547))) (node (node (lf 1288063580436160534) (lf 13087604776) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 12416524441) (lf 9371954881531346681884) (lf 12416524441) (lf 12416524441)) (node (lf 15101141145) (lf 16577495108) (lf 15101141145) (lf 15101141145)) (node (lf 17114816747) (lf 7231862355198526914592) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074084997) (lf 141303956250849) (lf 108864805060676) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 9371954901322555981888) (lf 12819226783) (lf 12819226783)) (node (lf 1062975421309026468) (lf 7674584199774221926408) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 126454307012636) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466157489704943750) (lf 846775145632071692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 9445471633052583362572) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10268893333) (lf 3424613) (lf 10268893333) (lf 10268893333)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933395) (lf 936836691409895456) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 129751902421006) (lf 1728691) (lf 1728691))) (node (node (lf 12819095695) (lf 878287699444989976) (lf 12819095695) (lf 12819095695)) (node (lf 35738222026781) (lf 8855464068462118993960) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389353501) (lf 13960110160) (lf 8389353501) (lf 8389353501)) (node (lf 141304224768189) (lf 8707745996286051516448) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 8781587036667273412678) (lf 13355786375)) (node (lf 15503515783) (lf 1008922877850550356) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744801) (lf 9372081019704308629600) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870067985174806694) (lf 8781532959386884407304) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980732527781374738436) (lf 3391803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 138549740404776) (lf 97318524477583) (lf 97318524477583)) (node (lf 1486246157188972610) (lf 1062926485860220940) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203907735727) (lf 8707800028486463782924) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12550643859) (lf 3285391) (lf 12550643859) (lf 12550643859)) (node (lf 93696104730989123072213014) (lf 138554572243056) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 11006271524) (lf 16443416773) (lf 16443416773)) (node (lf 16712114357) (lf 90169885884436) (lf 16712114357) (lf 16712114357))) (node (node (lf 10625756967207516209176) (lf 1116999920441557020) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570745373) (lf 9150449846254446313516) (lf 68723570745373) (lf 68723570745373)) (node (lf 123159665295518) (lf 15973376110) (lf 123159665295518) (lf 123159665295518)) (node (lf 141304358985967) (lf 936845490522816548) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 548871) (lf 70927023611969) (lf 891816092124102716) (lf 548871)) (node (lf 11208532131) (lf 1026927928967725100) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 7084387489496965791790) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181475939) (lf 5460875831733246869512) (lf 7181475939) (lf 7181475939))) (node (node (lf 900812294652502148) (lf 3490067) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 828759099802173576) (lf 1080990367493259366) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1614019) (lf 720650710592782344) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 7305550241306580729868) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080579607) (lf 3162439) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833321) (lf 131953475846196) (lf 132503030833321) (lf 132503030833321)) (node (lf 5302181903) (lf 1153019920428040206) (lf 5302181903) (lf 5302181903)) (node (lf 141303419363537) (lf 8707583856803861233678) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12684894365) (lf 3375485) (lf 12684894365) (lf 12684894365)) (node (lf 4362543129) (lf 7822257242551085383708) (lf 4362543129) (lf 4362543129)) (node (lf 16711950551) (lf 936852081955274803) (lf 16711950551) (lf 16711950551)) (node (lf 17249018101) (lf 9445624759837960749076) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 872488965) (lf 141304359002305) (lf 7305793462074738245692) (lf 872488965)) (node (lf 125906229436579) (lf 1080971125033140276) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341791) (lf 8265006135112823734324) (lf 4228341791) (lf 4228341791)) (node (lf 13134568224772871192612) (lf 81372987424776) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1216014783430647814) (lf 3277089) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 33538124849165) (lf 86871887822876) (lf 33538124849165) (lf 33538124849165)) (node (lf 12027736550504854511682) (lf 1071931485487259656) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507057627309) (lf 7231844329804901122060) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 18143619768329) (lf 3473751) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466531) (lf 138551351017536) (lf 1466531) (lf 1466531)) (node (lf 184725470322766) (lf 16577101844) (lf 184725470322766) (lf 184725470322766)) (node (lf 111830139851395718072385586) (lf 103363622961166) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1319071) (lf 13087752250) (lf 1319071) (lf 1319071)) (node (lf 1531963) (lf 9298239962830412316700) (lf 1531963) (lf 1531963)) (node (lf 1008923978503880856) (lf 936857586157355078) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2072701) (lf 8781388857392947822624) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 9482770506747171700928) (lf 114362363281476) (lf 13221601413)) (node (lf 1368103) (lf 1116999922857476160) (lf 1368103) (lf 1368103)) (node (lf 35738356260897) (lf 9298276011418640646208) (lf 35738356260897) (lf 35738356260897)) (node (lf 1892455) (lf 891809492369981448) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3440943) (lf 14161191059) (lf 14161191059)) (node (lf 1062952877965025420) (lf 139648446742556) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027399367) (lf 891811141905858572) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574767) (lf 7231970430594467725324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 88520954912905) (lf 3408231) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702322458773) (lf 125359358771296) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 16577200160) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 6051252713483388846100) (lf 8121131109) (lf 8121131109))) (node (node (lf 53328528793629) (lf 109964250251288) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064438813) (lf 9150368781461153497132) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389304349) (lf 1062963873282097232) (lf 8389304349) (lf 8389304349)) (node (lf 141304224653501) (lf 108862389141536) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355901063) (lf 3227913) (lf 140750776959046) (lf 13355901063)) (node (lf 31338833158153) (lf 1135023667417153620) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728433) (lf 9372081028500401651824) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449960547) (lf 8707754990291166740488) (lf 7449960547) (lf 7449960547))) (node (node (lf 86321931657363) (lf 3195197) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403519221903) (lf 102266124582956) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695939) (lf 1112470481350590478) (lf 1695939) (lf 1695939)) (node (lf 9372026984762366017742) (lf 140746884644876) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12483543196) (lf 3482023) (lf 12483543196) (lf 12483543196)) (node (lf 1515671) (lf 139654889193596) (lf 1515671) (lf 1515671)) (node (lf 1098995421161226388) (lf 1062947929356861476) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 936845489449074708) (lf 16443547861) (lf 16443547861))) (node (node (lf 106113677910169) (lf 1116999920575774750) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714816837451367415836) (lf 1080973873275338796) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843297) (lf 17181335680) (lf 1843297) (lf 1843297)) (node (lf 17249067199) (lf 7231970443788607258660) (lf 17249067199) (lf 17249067199))))) (node (node (node (node (lf 1106053) (lf 70926889525345) (lf 936856486444400708) (lf 1106053)) (node (lf 55528088969251) (lf 1135014320024813612) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905971869) (lf 8412580084404233699374) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772475619) (lf 7231763262812585050120) (lf 15772475619) (lf 15772475619))) (node (node (lf 147337511141389) (lf 3277077) (lf 147337511141389) (lf 147337511141389)) (node (lf 1342104577880981538) (lf 1117024662070427760) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1613893) (lf 846775145363636232) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314407980) (lf 9445372553860781031436) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10268893331) (lf 3162443) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320616) (lf 105565599039546) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040730831) (lf 738671710735466516) (lf 16040730831) (lf 16040730831)) (node (lf 141303419347121) (lf 7305649321597894688782) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521223348365) (lf 3359103) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120639513) (lf 8265096193911231774748) (lf 8120639513) (lf 8120639513)) (node (lf 16711868569) (lf 16577429564) (lf 16711868569) (lf 16711868569)) (node (lf 2056315) (lf 9445669795834234535956) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409392645) (lf 141304358904001) (lf 9445615774628938547260) (lf 1409392645)) (node (lf 99517145063557) (lf 878307492936286266) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341855) (lf 8855464075059188760628) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 6936696422425988169736) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 113811198697607) (lf 3309861) (lf 113811198697607) (lf 113811198697607)) (node (lf 103915728511141) (lf 98966515908636) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768159698950) (lf 1153057303420731400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127393965) (lf 8707583855704349605900) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31338296188937) (lf 3244381) (lf 31338296188937) (lf 31338296188937)) (node (lf 33538661720085) (lf 15302459492) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353737) (lf 1071938082557026324) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 8707745986390446866446) (lf 2007219) (lf 2007219))) (node (node (lf 10805829775) (lf 14362894422) (lf 10805829775) (lf 10805829775)) (node (lf 12819341499) (lf 900814494748737576) (lf 12819341499) (lf 12819341499)) (node (lf 1117015867118911640) (lf 13288529990) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615677) (lf 1071953479075741728) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 1105927) (lf 9482761497348356702400) (lf 129755526299716) (lf 1105927)) (node (lf 11342766243) (lf 117661167542358) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288241696) (lf 8855464092651374805076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13208400238163494748198) (lf 7231970428395444469768) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1220629) (lf 3473717) (lf 1220629) (lf 1220629)) (node (lf 3154436111) (lf 138549069316126) (lf 3154436111) (lf 3154436111)) (node (lf 114912455598217) (lf 936825696293617676) (lf 114912455598217) (lf 114912455598217)) (node (lf 110620845065368920025317422) (lf 8707745985290935238668) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268876937) (lf 3539303) (lf 10268876937) (lf 10268876937)) (node (lf 9002839869819446395028) (lf 138553498501216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933445) (lf 96768029515812) (lf 5704933445) (lf 5704933445)) (node (lf 8389566549) (lf 7305631310497920057364) (lf 8389566549) (lf 8389566549))) (node (node (lf 35736342732825) (lf 1116999920173121560) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 900818893063749676) (lf 35738221977629) (lf 35738221977629)) (node (lf 1567320846086340636) (lf 1071971072536854608) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 1153060609606975676) (lf 8707800039481580060704) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 9740061028098481635332) (lf 3244301) (lf 130855843250256) (lf 9740061028098481635332)) (node (lf 1333096278779019272) (lf 1117010368419266646) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 141300197695649) (lf 135802302988339) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 3350935) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071961176731410598) (lf 117659287601196) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432133) (lf 882783596854009870) (lf 14027432133) (lf 14027432133)) (node (lf 9372022478413690945710) (lf 792714907807285262) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888187405) (lf 3506547) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466519) (lf 900814493674995736) (lf 1466519) (lf 1466519)) (node (lf 1540295949585793046) (lf 107763951657028) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 1040503) (lf 7231970434992514236436) (lf 1040503) (lf 1040503))) (node (node (lf 123708011454621) (lf 1008913530189774888) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187741) (lf 9150593961442522431532) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010214945) (lf 5460866824533992112136) (lf 70925010214945) (lf 70925010214945)) (node (lf 17114718399) (lf 7674728330355460833316) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1204359) (lf 70926621089857) (lf 13288996934) (lf 1204359)) (node (lf 55528894341157) (lf 1116999921649516590) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401697948) (lf 9371954891426951331886) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930162520133) (lf 9445372551661757775880) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 94568470126724) (lf 3473689) (lf 94568470126724) (lf 94568470126724)) (node (lf 1342130966965370914) (lf 1144050657881211000) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 11953940565910645915652) (lf 936823494652878856) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 7231790286609372577804) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429642899) (lf 3178833) (lf 14429642899) (lf 14429642899)) (node (lf 1080969475564863656) (lf 126456320278586) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 13893165199) (lf 891794094777851924) (lf 13893165199) (lf 13893165199)) (node (lf 1085498367919390896) (lf 9445471634152094990350) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 846764701413179532) (lf 3309953) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 16711622837) (lf 8412724189696705167388) (lf 16711622837) (lf 16711622837)) (node (lf 16711852233) (lf 936856482619195460) (lf 16711852233) (lf 16711852233)) (node (lf 8255135803) (lf 8781713109969049321492) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630683653) (lf 141304224751809) (lf 129754989428796) (lf 4630683653)) (node (lf 125906229502117) (lf 1144021520219095098) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 8486511185782886891584) (lf 17114341567) (lf 17114341567)) (node (lf 130307497435301) (lf 87970057289736) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 113261375774854) (lf 3424553) (lf 113261375774854) (lf 113261375774854)) (node (lf 130304812916909) (lf 116558702215196) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466157489772093634) (lf 806234502648332300) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298240007368015970476) (lf 7305649320498383061004) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10330428900450345598984) (lf 3318163) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93091568007182266614972436) (lf 17047289982) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1080987069898670284) (lf 846764694902824992) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056403) (lf 8707754993589701623822) (lf 2056403) (lf 2056403))) (node (node (lf 12819095695) (lf 16107724912) (lf 12819095695) (lf 12819095695)) (node (lf 1126004373065261234) (lf 9297942731852075089960) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389402715) (lf 1071965570347876403) (lf 8389402715) (lf 8389402715)) (node (lf 8389566573) (lf 8707709967489032486944) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 9445795923012080205892) (lf 4764852231)) (node (lf 11745419427) (lf 131954818703472) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421873) (lf 9150666047623862812768) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365720846534) (lf 7305793433487435923464) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46731190542357) (lf 3424567) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468943) (lf 123156577386536) (lf 7449468943) (lf 7449468943)) (node (lf 745551) (lf 9396215820) (lf 745551) (lf 745551)) (node (lf 140203907735787) (lf 8707754992490189996044) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416458905) (lf 3260781) (lf 12416458905) (lf 12416458905)) (node (lf 466967) (lf 131956831289446) (lf 466967) (lf 466967)) (node (lf 7852433429) (lf 891811143516471332) (lf 7852433429) (lf 7852433429)) (node (lf 7852433461) (lf 9445453623052120358932) (lf 7852433461) (lf 7852433461))) (node (node (lf 10625612834976808796184) (lf 963877533110681628) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311901) (lf 9297996777246626889772) (lf 68723839311901) (lf 68723839311901)) (node (lf 17114603679) (lf 15839158380) (lf 17114603679) (lf 17114603679)) (node (lf 2089087) (lf 140748226822176) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1188972293469052932) (lf 3162383) (lf 9445804936808404729936) (lf 1188972293469052932)) (node (lf 97318121824393) (lf 1080987068958376032) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545760) (lf 135805658841139) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846282987) (lf 140746616209416) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136348821) (lf 3522881) (lf 117110136348821) (lf 117110136348821)) (node (lf 1071961176664227982) (lf 136350985551916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758931085) (lf 1112497969141694478) (lf 13758931085) (lf 13758931085)) (node (lf 70926084202577) (lf 81373390077966) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 2214830093) (lf 3408249) (lf 2214830093) (lf 2214830093)) (node (lf 1368215) (lf 7822176177757792567324) (lf 1368215) (lf 1368215)) (node (lf 1761431) (lf 1466544) (lf 1761431) (lf 1761431)) (node (lf 2089207) (lf 107762072190996) (lf 2089207) (lf 2089207))) (node (node (lf 8265006124671624773784) (lf 1135014319756378152) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100906021045) (lf 9371972904725949218860) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821457) (lf 6936606350433440595976) (lf 17248821457) (lf 17248821457)) (node (lf 70927023841393) (lf 108862657576996) (lf 70927023841393) (lf 70927023841393)))))) (node (node (node (node (node (lf 286725) (lf 70927023808577) (lf 130852890460196) (lf 286725)) (node (lf 303139) (lf 109964250415148) (lf 303139) (lf 303139)) (node (lf 106115557138589) (lf 7084360467899201519662) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821409) (lf 8707493781512778776584) (lf 17248821409) (lf 17248821409))) (node (node (lf 900812293645844612) (lf 3326223) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 828759099802173604) (lf 1117018065000661092) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 581699) (lf 666607515064238088) (lf 581699) (lf 581699)) (node (lf 59930565189677) (lf 5903597691702104670220) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 7822230220957683957892) (lf 3260741) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849705) (lf 13423247412) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449747535) (lf 9530433550) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363565) (lf 7231844330904412749838) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 4093878285) (lf 3539321) (lf 4093878285) (lf 4093878285)) (node (lf 3825639449) (lf 7822194192156302082076) (lf 3825639449) (lf 3825639449)) (node (lf 16711868629) (lf 1112496872717058108) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 108861583835156) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1597603) (lf 141304359002361) (lf 15839133804) (lf 1597603)) (node (lf 99517145063587) (lf 109964250480692) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592287) (lf 9298276001523035996206) (lf 4362592287) (lf 4362592287)) (node (lf 59930162274341) (lf 7231790284410349322248) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1171471) (lf 3490079) (lf 1171471) (lf 1171471)) (node (lf 4094009357) (lf 123155503644696) (lf 4094009357) (lf 4094009357)) (node (lf 8412670170696942895236) (lf 16577003528) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057823917) (lf 9445399575458545303564) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 3359063) (lf 1253401) (lf 1253401)) (node (lf 417811) (lf 13423345728) (lf 417811) (lf 417811)) (node (lf 62128917192783) (lf 9932529684) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007715) (lf 1071953477867782158) (lf 1007715) (lf 1007715))) (node (node (lf 10805829783) (lf 13087637548) (lf 10805829783) (lf 10805829783)) (node (lf 16711622825) (lf 8855464061865049227292) (lf 16711622825) (lf 16711622825)) (node (lf 16711950489) (lf 1062957271447273523) (lf 16711950489) (lf 16711950489)) (node (lf 17114816699) (lf 7674584212968361459744) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221568645) (lf 141303956250817) (lf 8707755023276515573828) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 1026927930309902400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 9150666030031676768320) (lf 17114325167) (lf 17114325167)) (node (lf 1099004218327990436) (lf 90169080578056) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10109185075051545919507) (lf 3244331) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 130304812884109) (lf 131951865233436) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912455614661) (lf 846753703746043916) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929839) (lf 882802293383659532) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 88520954929289) (lf 3457381) (lf 88520954929289) (lf 88520954929289)) (node (lf 103915996881045) (lf 125358687682646) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 10737836064) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 130851414065166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1318945) (lf 878296495538143256) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 7084333445201925619756) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389402709) (lf 13959618640) (lf 8389402709) (lf 8389402709)) (node (lf 139105067180221) (lf 8781532972581023940640) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 9445669823322025230406) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 1026937276360065108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 9150666049822886068324) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 9445615746041636225032) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371656237074) (lf 3440955) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131403519221927) (lf 139649252048936) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695949) (lf 1112518859728715788) (lf 1695949) (lf 1695949)) (node (lf 131407411994799) (lf 9445669791436188024844) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12550660243) (lf 3309935) (lf 12550660243) (lf 12550660243)) (node (lf 1515699) (lf 139654083887216) (lf 1515699) (lf 1515699)) (node (lf 14295802005) (lf 12013830180) (lf 14295802005) (lf 14295802005)) (node (lf 16980549861) (lf 8707601874500905631764) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357631641) (lf 1144021518205829148) (lf 88521357631641) (lf 88521357631641)) (node (lf 95507501207548606221221916) (lf 9298023798844391161900) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139653010866334) (lf 15972884590) (lf 139653010866334) (lf 139653010866334)) (node (lf 17249067259) (lf 11812503588) (lf 17249067259) (lf 17249067259))))) (node (node (node (node (lf 286739) (lf 70926889590897) (lf 12617908284) (lf 286739)) (node (lf 15235063971) (lf 1035935128222482476) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472861) (lf 9150422825756193669166) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 6051171642093026263048) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3522835) (lf 1155085) (lf 1155085)) (node (lf 828759099802157192) (lf 1117019164512288870) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1630403) (lf 806234502379896840) (lf 1630403) (lf 1630403)) (node (lf 68726792429613) (lf 78074720927756) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838675991) (lf 3211591) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607917) (lf 136351522422836) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731087) (lf 806232304161914900) (lf 7449731087) (lf 7449731087)) (node (lf 141303419363505) (lf 8781370833098833657870) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537312397) (lf 3391869) (lf 10537312397) (lf 10537312397)) (node (lf 8120705081) (lf 900825489059872796) (lf 8120705081) (lf 8120705081)) (node (lf 15101255833) (lf 12616958003) (lf 15101255833) (lf 15101255833)) (node (lf 16712114361) (lf 114359142055956) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1409359877) (lf 141304358969585) (lf 107764756545596) (lf 1409359877)) (node (lf 99517413531813) (lf 1116999922052169780) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 9298023803242437673012) (lf 8523341883) (lf 8523341883)) (node (lf 13134604253569890156580) (lf 8707529810309797806088) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1216014783430770703) (lf 3326241) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 59927477723173) (lf 92369446043676) (lf 59927477723173) (lf 59927477723173)) (node (lf 12027664488512300269574) (lf 1112519958971924488) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127590605) (lf 7305631306099873546252) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 18143619751945) (lf 3490135) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466515) (lf 139650862661696) (lf 1466515) (lf 1466515)) (node (lf 1513271053890756686) (lf 1062930883168067604) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023669) (lf 8781496933888400261134) (lf 2023669) (lf 2023669))) (node (node (lf 88521357582479) (lf 13087801408) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358203) (lf 9298275991627431346204) (lf 4228358203) (lf 4228358203)) (node (lf 1117015867253227672) (lf 1112503470458011718) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8658067579) (lf 9445471644047699640352) (lf 8658067579) (lf 8658067579)))) (node (node (node (lf 11074183301) (lf 9482770506747171569856) (lf 8707800059272789360708) (lf 11074183301)) (node (lf 3154452519) (lf 1135014321366990912) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567457) (lf 9372062987713613070400) (lf 70922862567457) (lf 70922862567457)) (node (lf 61029808365639) (lf 11812274184) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1237139) (lf 3375413) (lf 1237139) (lf 1237139)) (node (lf 1062952877763625100) (lf 123155906297886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912455614601) (lf 891789700019830796) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833839) (lf 103363488743436) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 101715631349909) (lf 3424615) (lf 101715631349909) (lf 101715631349909)) (node (lf 6936804533563976614036) (lf 126458870415456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 1112518861070893088) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 792721505279803412) (lf 8121131093) (lf 8121131093))) (node (node (lf 35736342749209) (lf 1008913529116033048) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 9371729710346070769708) (lf 68723570860077) (lf 68723570860077)) (node (lf 1567320846489043028) (lf 1062963869255565392) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 139104664527037) (lf 8707755003485306273824) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13356032135) (lf 3326217) (lf 8781713137456840015942) (lf 13356032135)) (node (lf 10920724715757726105608) (lf 1144030866671910996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 141300197728417) (lf 9372081032898448162936) (lf 141300197728417) (lf 141300197728417)) (node (lf 8255299691) (lf 8781541966586139164680) (lf 8255299691) (lf 8255299691))) (node (node (lf 99516071190675) (lf 3277117) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403384938639) (lf 105564659515436) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925327) (lf 806234502782550030) (lf 1925327) (lf 1925327)) (node (lf 8855513644349823500462) (lf 8781713105571002810380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12483526802) (lf 3391859) (lf 12483526802) (lf 12483526802)) (node (lf 2023609) (lf 7084252369413516525592) (lf 2023609) (lf 2023609)) (node (lf 1761367) (lf 1071946878650048548) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 11812372500) (lf 16443547829) (lf 16443547829))) (node (node (lf 123708011454623) (lf 878296496611885096) (lf 123708011454623) (lf 123708011454623)) (node (lf 95509714830349899516968988) (lf 1117002670294368300) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838161) (lf 17180917879) (lf 8657838161) (lf 8657838161)) (node (lf 17114816751) (lf 103365099356196) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 1204357) (lf 70926889525313) (lf 13154779204) (lf 1204357)) (node (lf 29140078370853) (lf 1144021519279570988) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905906333) (lf 9298023799943902789678) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 78074452492296) (lf 15504007331) (lf 15504007331))) (node (node (lf 1206988891270258692) (lf 3326229) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1342130966160048162) (lf 1135039060579942512) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1459221260487139394) (lf 882803942382665736) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13429788191944845590572) (lf 5903624713299868942348) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671562903) (lf 3195211) (lf 10671562903) (lf 10671562903)) (node (lf 1080961229026328744) (lf 13423296570) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027448463) (lf 96766955773972) (lf 14027448463) (lf 14027448463)) (node (lf 132507057660081) (lf 90169483231246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 103914654638229) (lf 3383707) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526453) (lf 8412670146501176623132) (lf 12953526453) (lf 12953526453)) (node (lf 15101239497) (lf 1071960072789655603) (lf 15101239497) (lf 15101239497)) (node (lf 8523849851) (lf 129752305074196) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483134469) (lf 141304358772929) (lf 108864268189756) (lf 2483134469)) (node (lf 125906229469349) (lf 109964250529850) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575611) (lf 9298023806540972556346) (lf 12953575611) (lf 12953575611)) (node (lf 125909316706469) (lf 7231844327605877866504) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 113811198828687) (lf 3326245) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390243469) (lf 102265050841116) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 806222408020246540) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298240007368016167116) (lf 9445453618654073847820) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330320810210796666888) (lf 3277149) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 64325524299797) (lf 16107765872) (lf 64325524299797) (lf 64325524299797)) (node (lf 8855446076609906966728) (lf 1071955127537877012) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056439) (lf 8781532962685419290638) (lf 2056439) (lf 2056439))) (node (node (lf 12819112095) (lf 15033983072) (lf 12819112095) (lf 12819112095)) (node (lf 138001528627387) (lf 8264916056523206393896) (lf 138001528627387) (lf 138001528627387)) (node (lf 745555) (lf 16577511494) (lf 745555) (lf 745555)) (node (lf 8658067565) (lf 7231970441589584003104) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 1006706695) (lf 3162371) (lf 130855037943876) (lf 1006706695)) (node (lf 11745435815) (lf 123158725681248) (lf 11745435815) (lf 11745435815)) (node (lf 11806492703664705601568) (lf 9298185950421209350228) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13208400242012120989734) (lf 7305757404690416893960) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 29138736029715) (lf 3522869) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 94569274638376) (lf 7449468967) (lf 7449468967)) (node (lf 13490495625) (lf 1112503466565697548) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332567638062) (lf 9445615748240659480588) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12416393365) (lf 3178861) (lf 12416393365) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 139653010145376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933397) (lf 96768030072868) (lf 5704933397) (lf 5704933397)) (node (lf 8389566517) (lf 7674566191972782178324) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528777241) (lf 1135014318682636312) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 8412526040109193527340) (lf 68723839311925) (lf 68723839311925)) (node (lf 1567320846488993820) (lf 1112519963803762768) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 1153060609606910140) (lf 8781587015776552484896) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1188963496369373188) (lf 3260685) (lf 140751448047696) (lf 1188963496369373188)) (node (lf 1333096278779002888) (lf 1135024766928781398) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 141300197630113) (lf 135802974158899) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726115) (lf 9445669789237164769288) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108525703317) (lf 3375425) (lf 117108525703317) (lf 117108525703317)) (node (lf 1071953480082833550) (lf 123156845821996) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906513101) (lf 882803942785318926) (lf 15906513101) (lf 15906513101)) (node (lf 1974385) (lf 7231790287708884205582) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477269) (lf 3539315) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564839) (lf 9297969744653746339864) (lf 1564839) (lf 1564839)) (node (lf 1761491) (lf 108863462883379) (lf 1761491) (lf 1761491)) (node (lf 974951) (lf 103364025614356) (lf 974951) (lf 974951))) (node (node (lf 123708011454617) (lf 1026927928699289640) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472891) (lf 9298167914032467279916) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843409) (lf 5903588682303826657288) (lf 1843409) (lf 1843409)) (node (lf 9445881521099734106302) (lf 107763145932836) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1335431) (lf 70926620958785) (lf 1062958375522631750) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 1135014320159031342) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298010295745849426076) (lf 9150611976940543574062) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930162520101) (lf 5903624711100845686792) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 112160656171140) (lf 3490073) (lf 112160656171140) (lf 112160656171140)) (node (lf 1417261) (lf 1144052856904466556) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 936847137911209992) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127639781) (lf 7305577262904345001996) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671546503) (lf 3211601) (lf 10671546503) (lf 10671546503)) (node (lf 1466419) (lf 131953878499386) (lf 1466419) (lf 1466419)) (node (lf 1958095) (lf 891794098066341908) (lf 1958095) (lf 1958095)) (node (lf 1153054011731607728) (lf 882802293517877262) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1302559) (lf 13087473688) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 8855446047466539712540) (lf 12953526441) (lf 12953526441)) (node (lf 14295834777) (lf 13153894451) (lf 14295834777) (lf 14295834777)) (node (lf 17114833147) (lf 9445795896623801139220) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630814725) (lf 141304224686305) (lf 130854501072956) (lf 4630814725)) (node (lf 125906229436549) (lf 109964250579008) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325103) (lf 8855446067257749012544) (lf 12819325103) (lf 12819325103)) (node (lf 134705543946405) (lf 8707583853505326350344) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 113261375897743) (lf 3457321) (lf 113261375897743) (lf 113261375897743)) (node (lf 130304007577741) (lf 117658213859356) (lf 130304007577741) (lf 130304007577741)) (node (lf 7896134315035445444742) (lf 96766418903052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298226494919463764140) (lf 7674584201973245181964) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330428900450345582600) (lf 3514795) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93091568025196665124454420) (lf 123159530176596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1080987069898670280) (lf 891800691847618592) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056371) (lf 8781541969884674048014) (lf 2056371) (lf 2056371))) (node (node (lf 1302671) (lf 16644595832) (lf 1302671) (lf 1302671)) (node (lf 1548349) (lf 9298023796645367906344) (lf 1548349) (lf 1548349)) (node (lf 6510305309) (lf 1071965574978715718) (lf 6510305309) (lf 6510305309)) (node (lf 8389500989) (lf 7305793446681575456800) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9445804930211334963268) (lf 9597689991)) (node (lf 15503515811) (lf 136352865214584) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744829) (lf 9298240000213807661152) (lf 141300197744829) (lf 141300197744829)) (node (lf 1108016365720846502) (lf 7674728314962298044424) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 46732801155093) (lf 3506487) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026049777679) (lf 125355600674856) (lf 61026049777679) (lf 61026049777679)) (node (lf 876623) (lf 16577036300) (lf 876623) (lf 876623)) (node (lf 140203907735783) (lf 8781541968785162420236) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12416393353) (lf 3309933) (lf 12416393353) (lf 12416393353)) (node (lf 516135) (lf 136354877866086) (lf 516135) (lf 516135)) (node (lf 14295916741) (lf 936838887815667748) (lf 14295916741) (lf 14295916741)) (node (lf 16980582645) (lf 792723704303091732) (lf 16980582645) (lf 16980582645))) (node (node (lf 10625756950164884652056) (lf 1008892084880957468) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33538661785629) (lf 900825490133614636) (lf 33538661785629) (lf 33538661785629)) (node (lf 17114521759) (lf 15838666860) (lf 17114521759) (lf 17114521759)) (node (lf 115457138711704186634747966) (lf 8781713116566119088160) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 92919001325701) (lf 3211535) (lf 130857722298476) (lf 92919001325701)) (node (lf 101716705222821) (lf 1117015865977405536) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933595480224) (lf 140754065293363) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1126030764565946594) (lf 8781713103371979554824) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 6641530511650192507012) (lf 3547567) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 138550008840236) (lf 97318524526761) (lf 97318524526761)) (node (lf 15906480269) (lf 936847138313863182) (lf 15906480269) (lf 15906480269)) (node (lf 70926084186193) (lf 8707529813608332689422) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 4093911069) (lf 3424633) (lf 4093911069) (lf 4093911069)) (node (lf 2023591) (lf 8264898035527627112476) (lf 2023591) (lf 2023591)) (node (lf 14430036119) (lf 1441911) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 8707745989688981749780) (lf 2023655) (lf 2023655))) (node (node (lf 1008911880453079196) (lf 878297596391964716) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 103916399599773) (lf 9298276000423524368428) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101206689) (lf 7231754255613330292744) (lf 15101206689) (lf 15101206689)) (node (lf 70927023841377) (lf 8707755005684329529380) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 155655) (lf 70927023743073) (lf 140748495257636) (lf 155655)) (node (lf 319523) (lf 963877534184423468) (lf 319523) (lf 319523)) (node (lf 139101174472885) (lf 9150395804158429397038) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345375905) (lf 8781280757807751200776) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7379454317793297612932) (lf 3358995) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 792726454291169416) (lf 1135032463510175844) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 680003) (lf 806225706286743560) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 6051171644292049518604) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957885309060) (lf 3293509) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607919) (lf 123157382692916) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465167) (lf 16577052686) (lf 5436465167) (lf 5436465167)) (node (lf 132507192107217) (lf 7305631307199385174030) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (node (lf 8120639541) (lf 8264916049926136627228) (lf 8120639541) (lf 8120639541)) (node (lf 14430150809) (lf 891816085010481203) (lf 14430150809) (lf 14430150809)) (node (lf 1693419988264583224) (lf 8707754996888236507156) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 873787397950718084) (lf 141304359002353) (lf 15973351534) (lf 873787397950718084)) (node (lf 125905424130211) (lf 1008913530995081268) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523358271) (lf 7084387492795500675124) (lf 8523358271) (lf 8523358271)) (node (lf 64328208785445) (lf 7305577260705321746440) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1215997190170861574) (lf 3211553) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7315365933) (lf 125354526933016) (lf 7315365933) (lf 7315365933)) (node (lf 8412670172895966150788) (lf 1062947927477813256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091597) (lf 792721504742932492) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 18143619768341) (lf 3408215) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482931) (lf 131954281152576) (lf 1482931) (lf 1482931)) (node (lf 1513271053890756686) (lf 12013699092) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1007699) (lf 7231970431693979353102) (lf 1007699) (lf 1007699))) (node (node (lf 10805829775) (lf 13087653934) (lf 10805829775) (lf 10805829775)) (node (lf 16711622809) (lf 9298185919634883772444) (lf 16711622809) (lf 16711622809)) (node (lf 16711753881) (lf 1062957272185798724) (lf 16711753881) (lf 16711753881)) (node (lf 16846250171) (lf 90170691190816) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000375941) (lf 141303419248833) (lf 8781541999571487998020) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 1035935129564659776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 9298239982621621616704) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 9445471630853560107016) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (node (lf 1062952877965025444) (lf 136349911810076) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13490512069) (lf 882803942651101196) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574823) (lf 11812306956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805780631) (lf 3539301) (lf 10805780631) (lf 10805780631)) (node (lf 134702859460773) (lf 136353804124246) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839151123) (lf 12013797408) (lf 5839151123) (lf 5839151123)) (node (lf 2007157) (lf 140747018862606) (lf 2007157) (lf 2007157))) (node (node (lf 18144022470681) (lf 878300893584719896) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504365) (lf 900815594528817196) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510256157) (lf 16577593424) (lf 6510256157) (lf 6510256157)) (node (lf 141304224719085) (lf 9445615759235775758368) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 129755660517446) (lf 11208351879)) (node (lf 1384489) (lf 1080980471888609364) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 9298276037806919712880) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449976939) (lf 7674737322161552801800) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371454885892) (lf 3506491) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015240155279) (lf 95669054717996) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679555) (lf 1153057303689166860) (lf 1679555) (lf 1679555)) (node (lf 140203773485231) (lf 129751768203276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 102265185861778) (lf 3441009) (lf 102265185861778) (lf 102265185861778)) (node (lf 1564857) (lf 138555109113976) (lf 1564857) (lf 1564857)) (node (lf 16443416725) (lf 11006828580) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 882802293920530452) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677910173) (lf 878296495940796446) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899919687708) (lf 9371810775139363586092) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 139653010800798) (lf 16577839214) (lf 139653010800798) (lf 139653010800798)) (node (lf 17249067247) (lf 1062946280089419812) (lf 17249067247) (lf 17249067247))))) (node (node (node (node (lf 548899) (lf 70926889590881) (lf 1062952877964492860) (lf 548899)) (node (lf 1351717) (lf 1080971124496269356) (lf 1351717) (lf 1351717)) (node (lf 103915996946589) (lf 9297996778346138517550) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772459235) (lf 792711608869699592) (lf 15772459235) (lf 15772459235))) (node (node (lf 147336437276676) (lf 3195157) (lf 147336437276676) (lf 147336437276676)) (node (lf 3959808045) (lf 1135033563021803622) (lf 3959808045) (lf 3959808045)) (node (lf 1728707) (lf 96766150467592) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 8707502790911056789516) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5838659603) (lf 3227975) (lf 5838659603) (lf 5838659603)) (node (lf 132504104607913) (lf 138550545711156) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027448519) (lf 738671706172063764) (lf 14027448519) (lf 14027448519)) (node (lf 132507191877809) (lf 9445453619753585475598) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (node (lf 3825541145) (lf 8265006121918684200988) (lf 3825541145) (lf 3825541145)) (node (lf 16711868617) (lf 12617932860) (lf 16711868617) (lf 16711868617)) (node (lf 17249018041) (lf 8707800032884510294036) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2483101701) (lf 141304358969537) (lf 8707746011679214305340) (lf 2483101701)) (node (lf 95119098552453) (lf 1135014320561684532) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 8265105214304626065460) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418382180388) (lf 8781316786604770230280) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 9961593105864873598982) (lf 3195173) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 59926403915789) (lf 94568469331996) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736546106338197510) (lf 1152996279987888136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590573) (lf 7674566187574735667212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31338296188949) (lf 3539287) (lf 31338296188949) (lf 31338296188949)) (node (lf 1482805) (lf 14228717652) (lf 1482805) (lf 1482805)) (node (lf 184725470445649) (lf 1062930883906732052) (lf 184725470445649) (lf 184725470445649)) (node (lf 2056437) (lf 7305793436785970806798) (lf 2056437) (lf 2056437))) (node (node (lf 10805829783) (lf 1638595) (lf 10805829783) (lf 10805829783)) (node (lf 8254890043) (lf 9372062967922403770396) (lf 8254890043) (lf 8254890043)) (node (lf 1117010369560772760) (lf 13288128563) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389615725) (lf 11812470816) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 13221666949) (lf 9482770506746634698944) (lf 8781587035567761784900) (lf 13221666949)) (node (lf 6912548903) (lf 1144021520621748288) (lf 6912548903) (lf 6912548903)) (node (lf 11806208975238779568160) (lf 9372081002112122585152) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 61029808136231) (lf 1062946278210371592) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161207443) (lf 3391797) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 125354929586206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512009) (lf 936825693676134412) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291503) (lf 8707709956493916209164) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805780629) (lf 3457383) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 131956428636256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 963886882651390098) (lf 1071944679626792992) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121131061) (lf 6936696429023057936404) (lf 8121131061) (lf 8121131061))) (node (node (lf 53328528793625) (lf 1026927927625547800) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 6862999537914772619308) (lf 68723570860061) (lf 68723570860061)) (node (lf 1567305452923551772) (lf 1112518864292118608) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 1153060609606975724) (lf 8781541979780278698016) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 7305658333200028598407) (lf 3178765) (lf 9445795924111591833670) (lf 7305658333200028598407)) (node (lf 1333096278779019300) (lf 1008923977362178134) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 106115288670369) (lf 135798813253640) (lf 106115288670369) (lf 106115288670369)) (node (lf 909419) (lf 114358336749576) (lf 909419) (lf 909419))) (node (node (lf 99516339626131) (lf 3309885) (lf 99516339626131) (lf 99516339626131)) (node (lf 131404458745999) (lf 13423181868) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925315) (lf 96766553120782) (lf 1925315) (lf 1925315)) (node (lf 9372026984762365821102) (lf 9445795892225754628108) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12483543186) (lf 3424627) (lf 12483543186) (lf 12483543186)) (node (lf 1564851) (lf 7822122132363240767512) (lf 1564851) (lf 1564851)) (node (lf 1540295949585891350) (lf 107763951239219) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16443416757) (lf 1062946279015677972) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677893785) (lf 878307491728326696) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187765) (lf 1135017068803883052) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510223393) (lf 17181892736) (lf 6510223393) (lf 6510223393)) (node (lf 140204578824383) (lf 8707709969688055742500) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335429) (lf 70926889394241) (lf 1062957276011003972) (lf 1335429)) (node (lf 55528357437477) (lf 1008913530592428078) (lf 55528357437477) (lf 55528357437477)) (node (lf 7084401006900703232156) (lf 9150593962542034059310) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8634112179769926238370) (lf 8707502788712033533960) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293049477) (lf 3375385) (lf 95118293049477) (lf 95118293049477)) (node (lf 1342130966965370924) (lf 1144046259834699888) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1459212463387459588) (lf 891787497708085256) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13429788193594314358828) (lf 792714907673067532) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14429659287) (lf 3244363) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564880044) (lf 123157785346106) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1695943) (lf 96766956331028) (lf 1695943) (lf 1695943)) (node (lf 141303419117745) (lf 8707601871202370748430) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 103914654638221) (lf 3441023) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622761) (lf 9150539909450900865052) (lf 12416622761) (lf 12416622761)) (node (lf 16711950549) (lf 891820490371940420) (lf 16711950549) (lf 16711950549)) (node (lf 8389615675) (lf 130851816718356) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 141304224751857) (lf 8781541995173441486908) (lf 4630618117)) (node (lf 125905424130181) (lf 1080971125435793466) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575599) (lf 8412724206189379584058) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079493) (lf 7305631303900850290696) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 95668115988614) (lf 3375401) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304007577765) (lf 105563585773596) (lf 130304007577765) (lf 130304007577765)) (node (lf 127007083520135) (lf 806225706555179020) (lf 127007083520135) (lf 127007083520135)) (node (lf 9298240007368016167084) (lf 792723703766220812) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330428900450345598996) (lf 3293533) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93091568025198314593337380) (lf 16644636792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008921229322191048) (lf 738678303241830432) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023603) (lf 9445615749340171108366) (lf 2023603) (lf 2023603))) (node (node (lf 10671546511) (lf 15302418532) (lf 10671546511) (lf 10671546511)) (node (lf 16845873339) (lf 6641611585233067819048) (lf 16845873339) (lf 16845873339)) (node (lf 1007707) (lf 1062958375723958342) (lf 1007707) (lf 1007707)) (node (lf 70926889492541) (lf 7305757417884556427296) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 140750642741316) (lf 4764803079)) (node (lf 11342766215) (lf 125357748936804) (lf 11342766215) (lf 11342766215)) (node (lf 11806492703664705568800) (lf 9150621006130030886998) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131407143526599) (lf 103363220307976) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46730922074131) (lf 3359031) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243471) (lf 95668786282536) (lf 4228243471) (lf 4228243471)) (node (lf 14027399305) (lf 9395658764) (lf 14027399305) (lf 14027399305)) (node (lf 110621361574202983892762670) (lf 7674737324360576057356) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 101715631349897) (lf 3195245) (lf 101715631349897) (lf 101715631349897)) (node (lf 516153) (lf 136354743648356) (lf 516153) (lf 516153)) (node (lf 7852433477) (lf 846766893926080548) (lf 7852433477) (lf 7852433477)) (node (lf 7852564565) (lf 87970862596116) (lf 7852564565) (lf 7852564565))) (node (node (lf 53330676293661) (lf 1144021517937393688) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221912093) (lf 9297969755648862617644) (lf 35738221912093) (lf 35738221912093)) (node (lf 17114603735) (lf 1153057308252569680) (lf 17114603735) (lf 17114603735)) (node (lf 1139548161054703804) (lf 129753110380576) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1188972292462395396) (lf 3293453) (lf 8781713142954398154832) (lf 1188972292462395396)) (node (lf 97318121824421) (lf 1026943873429831776) (lf 97318121824421) (lf 97318121824421)) (node (lf 7121298999747529801888) (lf 135803645329459) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846266603) (lf 129751499767816) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190661) (lf 3408193) (lf 99516071190661) (lf 99516071190661)) (node (lf 1071961176731410574) (lf 125355869110316) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432077) (lf 882783600276701198) (lf 14027432077) (lf 14027432077)) (node (lf 70926084202605) (lf 7305577264003856629774) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2214830101) (lf 3252619) (lf 2214830101) (lf 2214830101)) (node (lf 1564823) (lf 8265006119719660945432) (lf 1564823) (lf 1564823)) (node (lf 14430134471) (lf 108863463284806) (lf 14430134471) (lf 14430134471)) (node (lf 974935) (lf 7305793440084505690132) (lf 974935) (lf 974935))) (node (node (lf 864779649745649816) (lf 1080971124227833896) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103916399665325) (lf 8486529189186280128556) (lf 103916399665325) (lf 103916399665325)) (node (lf 2105569) (lf 6051162634893771505672) (lf 2105569) (lf 2105569)) (node (lf 2105473) (lf 8707745998485074772004) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597575) (lf 70926084087873) (lf 1071965574777389126) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1144021519413788718) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 9371972905825460846638) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 55531981545509) (lf 6051198663690790535176) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112161729912964) (lf 3522841) (lf 112161729912964) (lf 112161729912964)) (node (lf 4094009381) (lf 85772107743256) (lf 4094009381) (lf 4094009381)) (node (lf 8412670172896167502018) (lf 1112503466297262088) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104127639725) (lf 7674512144379207122956) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429708439) (lf 3244369) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 136351925076026) (lf 434227) (lf 434227)) (node (lf 1695887) (lf 936830091722645524) (lf 1695887) (lf 1695887)) (node (lf 1153054011597390000) (lf 891809492772634638) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 18144022421519) (lf 13087506460) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526425) (lf 9150593952646429409308) (lf 12953526425) (lf 12953526425)) (node (lf 16711852185) (lf 13154803780) (lf 16711852185) (lf 16711852185)) (node (lf 16980599019) (lf 792723705108398112) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9463472261) (lf 141304224686273) (lf 140750105870396) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 954870336271843392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 9150593972437638709312) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260036) (lf 8781370829800298774536) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 927837191354310790) (lf 3506473) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486430125394151096454) (lf 96766419460108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298240007367613317292) (lf 90169349013516) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520954929301) (lf 3375461) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447589) (lf 126458065109076) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069898653896) (lf 936836688792412192) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1859795) (lf 114358739402766) (lf 1859795) (lf 1859795))) (node (node (lf 1564831) (lf 16913031292) (lf 1564831) (lf 1564831)) (node (lf 35738222026805) (lf 8486457129393218813992) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389353557) (lf 1153030368271532102) (lf 8389353557) (lf 8389353557)) (node (lf 114852675792889672658419772) (lf 7674728328156437577760) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134560903) (lf 3326211) (lf 114362497499206) (lf 10134560903)) (node (lf 11745419399) (lf 138551888470140) (lf 11745419399) (lf 11745419399)) (node (lf 106115691323553) (lf 9298276029010826690656) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108012517094375590) (lf 107761266884616) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 46732801187861) (lf 3522871) (lf 46732801187861) (lf 46732801187861)) (node (lf 61027123585039) (lf 126455112319016) (lf 61027123585039) (lf 61027123585039)) (node (lf 745539) (lf 1062926485121556492) (lf 745539) (lf 745539)) (node (lf 132507192058031) (lf 9445624755439914237964) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6789122479188201341064) (lf 3342701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516119) (lf 138553901154406) (lf 516119) (lf 516119)) (node (lf 14295916693) (lf 936847139790258212) (lf 14295916693) (lf 14295916693)) (node (lf 16712114405) (lf 7231862348601457147924) (lf 16712114405) (lf 16712114405))) (node (node (lf 87046201075363972919820312) (lf 1008913529384468508) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723570810925) (lf 8265006130714777223212) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114456223) (lf 16577822828) (lf 17114456223) (lf 17114456223)) (node (lf 14093889002893577470014) (lf 882802294994272292) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 110512261243017) (lf 3244303) (lf 140753327095916) (lf 110512261243017)) (node (lf 97318121808009) (lf 1135030264486920288) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933327044768) (lf 806221308240166920) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941613) (lf 9445795890026731372552) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 3178821) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 98967723868206) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062963875027648652) (lf 1112503466699915278) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1657395039200723052) (lf 8781316789903305113614) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 33537050976269) (lf 3449251) (lf 33537050976269) (lf 33537050976269)) (node (lf 9076653869361316282518) (lf 8486258964412544385052) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134471) (lf 2023600) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 8781532965983954173972) (lf 2023639) (lf 2023639))) (node (node (lf 1008911880453079192) (lf 878300894926897196) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100906021037) (lf 9372062976718496792620) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821409) (lf 7305541231908302716936) (lf 17248821409) (lf 17248821409)) (node (lf 70927023841345) (lf 114360215797796) (lf 70927023841345) (lf 70927023841345)))))))
set_option maxRecDepth 524288 in
private def p41512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eac2e281bd1e0e11b4426858f0b0a2cba8f5cf0d0a06141428385eb09ca3cbc82387e7238b06f42f34f0d9e1a47128f4c70d0ddd479e2bc85e0a38b15e428285070bd6139c27285e30bc21f9c8e284fb1d22131c03484bca38b141428391c4a3cb06cc2f351e3836647863f385e69e1b3ef478647c38f861f243a251df85e21bca786c08d0a0a141c2f5852309ce13942f784ff0af2131c2f084bb097a1dec3f387eb04c601a40358f0d1a120dfc0ad91dd8f1e16c28edd1c7012147660a791d78aca03fa8eac2b30621474e3de82b1030a1a4c8e8d0a30125473e8d88936a39b118c239837ea3970cb41958026a38f428c3494fbda39a3ef427c8525238e472c3828b34a39b13e48e1c5030a0e17ac27285ed0bde3cdc82491c31f8d3ef627c85030a0e17ac27484e5238e472c38287e70bce1bac25a8f2f036617bc7de51cb8a0614142bc9046a3931f9c42451c789f2141428385eb09ca178c2f087e7238b3cd42f781b31f89470e2bc91c18366178a8dfc923127214a426d85cea2ff00dc8bf51bd802a46ee27e80a2a37300cc0b9808ea36f06b40d8837ea36b093c84351b38bde14ba8d8c93b12b946be27d80a2a35b014425246e189da178a36dc6e10db613c28d5c0c9004d46a602284d50949469e1d2828aa34b1e543b987fb0d961f728d1c32701e60e641a851a1829e07ea850c205214121ee43d898710cd467e0a7820092332464271519d920224728cdc037233302448cbc529232b21e44798922a32710ec23c514d812221cc03b886b92ee21aa4c9d14d1325464643e918f9312255a8c6c2db204d462e21d883308fd46262c685e887630c841d85187932a264a8c2c1f308f9460e8be8090a30321f4480c989120145fe047849722fb21e44798908a2f7243c4bb887ea2f3054c04148d192fe23428bbc0dd067123864ca88e08f131dc43c4517588860bc28b9c397051545c612c865e889f23dc227516b886e45aa1a7c765073a0c9c2038235069d45be06e8f7aa2db44dc19c516b84aa0c0c178516982b2020a88ec779223944e618f874f2271459e2bc85e2a2cb1d9435087cea2c710e423f51398ee20e1c89c5161829e03f28afc4450dc6095417d515d8ef20e9488e515b888a1bb28acc37506ce0a2a8abc39d08760c3c23c47918ef20e943c851558ef21e42492c7710e9a03c43c3914d1249453e8a78242a17709bc1b190bb116d43960d1836321ca228a46ac1851ee9218e43188d486730c7c19c5153a28a04e28a8c327080e0e543b4835091af1df446b514f8d421f528a6c99512f1450e1c88771228522f64b588bca2971aa43ea514991f225f64bf897ca28f1d943e9514590c2260a1aac32706a9450e1398787228322f44b58980a27f0c9c1ca8350a27b1aa4165513b87221dc418f874f042a44e63c38337226f233c4bd513583ba21c44c488a6a2671d94350863f0e721f3a898c7690fa523ee43188faa25f0aa47ac512d81021362895c92b129f25ac4a751298ef21d7c46b83690f21449e3bc876307361e42892c897026d22664678898a2470da41b387f50e72197246bc60d0cbd233e4c788ce90cb219446b8362a24323e445dc97f117525264ca8948a23f04dc1b190bb112d44763ae879092d325ac4b4511b8e7a0dfa88cc76d06a5445e3ce87cf05761f4a44ec12306fd2186430889ca22b0ca43bd87a50e89444e193834e86a70c9c1a9511182a6021a887c2a105463b22886cfe705523ada885c21704dd44264a48995116d441e15486690d2544164ca892485ef1e743fa42f585ea0dd417b510384160992449c963112544060d481a502da1f6619483bb0e6a0dfa1a6c32706991f563ec872f0fa931a63b287d70e721902324c7670fad190e3be825d0c2a1972240c6430e62192223ec48106ce11f2633c36706ea0a22622cc4518ce1ffc63450ff82e2060477b90fd835643ee0648168a1f3012c04e50f78ed618fa87ac3a3051543ce0c990f1808e0272877c47108c20dfa876c579097943ae16184fd0092027a874c959120725dc48150e7873a0a2c84cc37508f115ce3bb85729197012c84c42e185c20d8c46590e592fe236a25fc48d097d438e02584fb013d43861ce83a303fd437e15a809e851b09643304287850e0da414650dd84c2183432e50db930e230242dc09110e6216c4818498a1b321d486bc9631269435624186250931231e2418625007a126242ec85d118d434e33984f0a1a3052c07e50cf8e2a14ea866c03d0906126411090cb920e22ce49d88b2a193144c28a82fa9187262446150c78156429685288c2a18b145429c50a1806a428404850c38b7e1a52860c56f0e56249c85fc98f12d9242e4c3890aa17b0d8c46690bb932a235a85cc2d10dea0c5285bc27f010942d609681dca16723044c3886ea163016c05550af8a2614e2856c4dd052942ae43790a9930e21ea853c14506fd42964c4887ca147257449d8876a143087c458c87312ee22c229fc515017514f629e84e50a7d03c62a0856e81d703ac07880268de31474378509f8efa09641bf509d8a4202fa84dc227046e009a84cc4fb0945425e21281d108ad42563bd86e921270984331509184b212d432f508f8c1218a2846c381063e086c1e8833698af1dd43bb8c56a11701ac261508987020efc22850878c121942842c223045e009a3c1c7710f05) (q (ReplayFast.packedGroup 6 0x2636241927a93131484924498782fa49024bfc51d241d25de28e91e092eb147490849738eea46d24b8c77b224525be28b90ec92d71dd484346538eea194a32ac7750ca919463ba8650892f120c24b449b8906126a24ac4830929126624184988adf1ddc2b740f18eee03c23c2c7710f091e1e3b887868ae31ddc2b847df8ee61f7a3f0c7730fc11f763b987dc8967121425944ab890a12aa258c485096112be24284ae867b0c7c19e4337863e0cda19dc31f067512b624284ac92871084844493d8652482247ec51f23f9222647e8888913f23f444f491392fe244a446c97f111923ce4bf894290bf23cc42f48f191e623c2464c8f3119122d647988b4912b23cc44a488591e6221246dc98911b500464c48010915f2624457488b927a222a496c93d125925164b5894492db263c4b64857931e215a4a0c98f131924ee4c7894091c7263c47140c5932a031248bc93b133523be49d88ee90b325dc42c490f92ee243a46cc98711b121564c388548e5725d4395491592e61caa489c96f0e5523764b8872a89c7245c27148db922a138a46cc91309c50d8e46e8362911b236c1b1488791b20d8a062c8870189222e44580c491132234062485791120312008c8570021217e42f801090b32164008485590aa0042858c50b216146b602284a2a353122c8d451a5886246928b8c77d22e10bde3bd82f6a2af122c8d650dd9066455a849c77d21b90a363be828c8987123426144bb891a12ea845c48d21151fd63bd87f48a9f123c2a744a1891612821a8c32706a1197e3be865ea1231df484946638efa198a32dc77d0cb542363ac908c8cbb1df432e46618efa1982260c48d098112f624684bc8c2f124430b449f8916127a253c48b094d129624584a48947122c2514f498efe4242176c52105d91cde39b8f48a53714548f15299906e457262bc77118ad232e24588caa52f018c0a58041252b133c041529386fe05341a180fca5232404434528f8a3213c2946c51722cd4a2e1719102a5130b8c1bf4965927625928e0c51f2381084610880e0a50f0bac376528586fe019405b528382b20802938c14b24e14a062379274a4ff0134121527d80b61214434887d121a01d403b80a9015612b4086842f049a49ca93dc037055e189442d527990d221f403a80a9024a06740fc527580be49d293bc45f05d20c6293ac06106fd49c693880fea4e73c1c03a90bb871e42ea938c01b01014426884826ea4df43a4348526b806e49aa936c02b24d521b6479886ca4d714ac045c91d10e2023a044c0890026022a934c4db24cf1ef42e8526580ae3c1a85fc5f710a109261b1872b217e2362120c249002e0902176c06705da02ea931c7650fad49860db837ea4bf473c34a48df86c623f446f525d8042040a92dc48b09e612828fec1bd23f949664348871931221c292bc231050d49562fa853aa4a717d429a52518916014425150338f6a40ca4b1ca43149e200c5254935926a258c482524f834e02e2926c7bd0d25488e7ca855920a5230691188c0a49701740208080a4931fa417786eea45348a40af52478b1e1782922c7390cf6197c379524389ee14ea920c4db0f7248fe2f885d0a47b17c4620523b824a0cbc081494d92fe253291cc1fd03f20e7c23c496d92da1caa91bc047031a03240825235803605ba919c01d048548c600e823ea45f05bc00d80b8914b24f4452522d8f4205b2915c7ed0e89255e498891c911f255c4c4891c80f72624447407980f6000403c522986ee11da913c8751156078a912c0e7112325dc4485223930e23fa494c97f1251488612a82f287770ca41dd521f874e0dfa8f5c7e723d522b647988aca43b19ec33c8744a4370b4414b52198916011426a84a2a42f06f405e5215804613c2909c12501fd48463f985e6a41f1c2c906c7e70ddd482e064816ca4131e841dd520789221d12902c03f0139480e0c4816891d726244755201873e11da8ffc343020547f605c801b02d147ee27b91f9831202728fbc14b010547d600a809ca3e7017405d51f1837a02e28f7c5fb0a7523b64b188ec90f323cc43c48ab92c622aa498c989126147862ff91e0a3db435c2e851eb8bee179a8f2c17d0ba143fe01590fea3c7017405c51c38056024287fc4dd23b53f3e3bf877b0bd13f362728fbd8efe1dec2f04f4986e21d0432e4f3d8ef61e3c891495d8356178a292cf3d12ba149428285070bda470c2f58f4900d23d4e27384e5098e43b27a4c4e709ca3d242bc84c70bc212ec36e8b349e7b257428185ed20d53c3619782449e0f00ac03b4ead89ca02e24aecfbd0a06149428384dd1e1a47ac27d895d1e0e3ab479d91d31d153ab64ae8f0709f6140c292850509ba17ac27285ef1d5a06cc2f387e71dba474c8364ead9f9a474c7564f078a06141428385eb09ca40dc79485ef0fce47947db495d89f6140c29285050a0e13742f584e50bde25747458ead23c63b724aec5eb09ca25747838f3d02e206040de85e70fce43ec7c44f3d89ca024c0478029005600cc79e87e70bce06cc7a98e3700ba13548bc4f3d855241b2783cf071e7643fc597c2a90125257643b893b12ba17ac2728b2f1f9e41b479e846d0366178c15486910c32139c27280b903fe004c2c8858709492cbe2f584e50fce179c5978f3b03663f32597c2a909ca17ac3f385e10bce21dc49d895d0d26) (ReplayFast.packedGroup 6 0x19a4437887310e242a448588d910d649f485880a9095a499416b82d30222151413593a0a87b470c9598e22a8770aa476653a1a74215baa1cc03d11824352a1bd0a9283d50d600d80869e1b186478654339202125aa18c6730ddd46068c08498a85f06f487d52cb80964b2aa0bc76d282d50b6063837ea8570eec3d384f0a8531594081524b82a6492a865d0cb043d0b8621482e0a84f099c18a53538a124d4a97dd2fb093150969449423838202e2a10c9010931126e01e86250935507e02d850b015150762be84bca42700c424b921300e9506e2db85b5006212b403a810d2835484e2a89212a837125c24c84ad095e155c30490c0a8331c348e452cb819248dc96591aea82f08ec88954158cd2236a9f3c56527cd478e0e191e2a82719a414a541187560a629c3c16d270e05a2a07c063091a133c4b7540d801a0a52a05c7b50be21752a04c3870f09501e16d90b0a80b15e432e84c2a8072414484889310da5006a0080e2a7f700ec02b93faa803001c03a53ff8f4a11043fa53fd80aa00ec9fdd37f25224ca29fcc43f02d94fde16d90c725794ca601d9328a7eb147c0de91e2a7e70af404f53f180da197425d53ef8cf24bfa9f6c4fb09164f2e0de80b9017a13c400d82e7279605ba318c6310c6e1d129f5d2bd214a42c29f4c0c1075605b29f3c4c709414f8e02e928923c24f8a9f2c19d21f54f8e0a8924aa7c3011424584f909424c04278414982ba05241bf53d180ba4f449e953df85ce02da944c0b9251202ea9eed0d70b9d4f6e1cc8350a7b310f41dd53d780420304122832f01c14f560a993d380ba4a8a9e8c0b9017605440a0928988864a229e7c04300ba42da9e6c4f102da4f2e3d383baa79321a443892a0a78f08ac01353c584160dfa108c21110a94cee0b9933b26fd47fe0aa91fea78715bc25853c18cde0a529dfc52101714ef6032806706fd4e1627c9384a4c306ec93053bba6c213c29dcc24f221225ca9dbd20902dd4ed690485e8a767013c9d8c4f90aca12829d7c8df125e15bc07885b50b9d4eb60a89274a757030407153a9803a09129d3c865116e09ca9d2d21d25b14e8e0aa814306fd4e8646f892ea6f712349bd539f83ba4e764558880a423054c9085111808244429cdc04301054e660a0837ea72f01b41bf5395887e0eea9c9c5750a9d4e4605490ab011d4e3e33386c90d214e36060816ea7170b6c05653898ce64b629c3c43f12794e1631d9308a707015403a5381a6c6023a9bfc12d00e94df627e82c30092028a9bdc673251d4de627e82bd01414dde8be92a8a6eb224c43a5373873a0a129b8c0c901fa0894013536f81fa1dbc07f536d8366147c8f1536b8a420bb48db91e2a6d3148494f536782b24a8a9b2c09126c745f424c53618cee4d7e33a8744a6bb03f407f876f22254d6e0d58168a6b312bc168864b0dd94d5e15092bca6ab011427c863b056e09fc253824104861dbc00e80810296055c1a852bd8cde081495e53538cde236a9a8c48b09f213c29a7c8d70dd94d361338076a3af013c8eb534b84ce4992928c4f924a14d262bb80cb0a9d4d1e0108242a4a318ec928527fa4fe0d42083c4af22f642c2080c107002a04029a2d1c324b23c1a9a1c609049e19443ab894b127618a29a0c1a7257d4cfe0268243004203fa99ec43d12794cee92c808ea61319cc15b9308a67306042ac917ea66f240443592f7a5ee470a8ecc04f23b14cd629091e2a66742ac858533189aa020a997d1e101014cb63e38744a11321dc437885d21524222995c00901554bae022815925d54ca62ac8496a4f70adc93d532790fa21c4049531f90aa4c7a992c2bd21c54c8e3d586b4a643436c98fc86f01294c76028863b094d4c6e306865ca63318a44a288dca15b42b492253178a1a0b6c922531589ca13b435c5313a1660a52988d1b7017202f403282e706fd4c3e05c806506fd4c362b284a6a61719cc984c7090d714c1e021805d04fe4c160ac8080a607147c2f353018cee19d497fc55d0ac61d1293dc0430e1209fc18a927706360b9493d90a782ae429a97ec879011d4bee48588fea5f315f409152f7806e499497ac21709314bce2678084a5e301142b292d4a5df1d9c3e952ed80920ad404d52c580764b12975c4c900c6020a974c85d05294b9e3f385e0a5cb046408e8026a5c742a405452e18dea099c18c52df8ed615aa96ec01b01054b6e1028294a5b3147427852d78ed6190296ac4d509414b4e0318026a5a3161c25e52cf8af212ea966d29109314b2e07f876d04760e6488952c982b20222464c8c905294b1e93a8080a58b1a4487492a89193232448c50f989f643e2961c47503ed4b064b6894aa57f061c87d52bd85b60a5295dc2e707754ae61058026a56f15843a252b588ea1c3418c52b3830200cc04a52b18d264abe27085d0a55b061c90852ab8c6a18f43a252a98ab2126a953c7e7109d4a960a291e0a527013494952a3808609fc040528188be4a02950c02b011d4a7e17580baa53b0154054527ba5020202939c13f029a0dfa936c5190979492617585210179491602a80aaa483146c03480bea423032407f520f8bce48263d28441077547f601080fca3c309ec141837ea36b146c891c069017143b602a886f215202aa844c0ab00120a52843c02b24e5266e39a924490b700dc42d49958a0649b24c7c5030a55))) (q (ReplayFast.packedGroup 6 0x46d4029856d095a3feaa6dc90b0bfa13940d585e30ada15e4a7e8ffaa53f448c7ff84f71d7e549ca915123a53e3e9c89194daaa6f1a0446c55358302538c86c85cea2474a7c7d384e50a0e140c78a8ffb0366448aa70d0052a223fea94fd4e11ec64a7ca99d443123a54c64809328aa5f120c99c552d853a026aa70d29f29c154aea889006aa53401ca87c5f72a214a7e2818ffb0a0e3c540348505200a139494f8fe4a9c353840b8950f123a21c4a6b818d1d7d549e0b8819329ae3afaa75c17102ee05ec7b18ebf09f613dc7fa8fff285e3c5428394e1aa1e247448093291ec6246c854942f21f63c540ce929d29d6391402d940f1ff5536ea87891b2152536ca70819d03663c54054805b2a4b01547fd940f1c89548ea6b817b21fb43f47d35517aa2e2472941c475250554860568f14aa3f161425e551d81a2153aa8dc05b095d546615492b2aa2f21c4a8ac2a90121544e22182f2aa2315e4973550fa9b614a2a86c03728e5542e041808504aa0522a84d0d70ba94f2e0de93cb003e02e2a83c03f27e5541628a8536aa070ae4050550187460a228e3d1c7012953fe2348316a9fb016c25654fb81061354a7854f9926a174aa7bc497126a173a997c1a529ce49d499754f58296010422f846908de4d7493a80c7265d06ee0dd81b727c553ce8ca852ca9e34ca47fa54ef805653b602a924501523c1c03a842f0216093484354eba7ca02a2a74c91b0a51539e0a88341868203f2a72c66905315386a708ff509e613ec7ff8ebf0a52247443894e3257e3d8aa71c0330302023aa70c483257e3d8c99c93291d7e240c27b891f0a523ffaa6dc5ef1f4e536c295891d12024ca4a6fd46b1ec5537602b84aca9b717b480385ef1f4e120c0d58977257e40147b186f92672400c27e8ebea9b3467424b54d7806e023aa6ac05d00d239144ca8ffaa7e713f49f954d3899e021c2c984bca9a3449c11f46bf8e961e0a35bc6b709d21afaa67c0272396096c1bf5121a242115a3cfc79f09e14ec602784c72761533621887dca997004c00e8246a9930bbc0d880bc90b7120c42d54c78e9e1e1aa62c7990761530e0f9840508f55306034851b017552fe3ca87dca97b1d4c1c583d522ed52ee7eb87b51fb552e641384450dc60bda8a2c74d026e45143c254b789e646b2a5ac413234552ce06e813688a720441c687852292114aa58c5070a56516c05554af8ce61aea9dcc87310e2240c86a93b9093152b601a94ab855e0242a54c7090a421bb2a4ac52904d20434a4a54a7a896263aa52c2b50145528e0bd808b288552862f6949f8df6149aa4ec54f26bd526e02d80a8a93316ec3475497864a0042a4ac5ed291d524e485886b283552460c4946ea1bf012486f548f8dfe259ca46c94d12521944394856ea91713b437085e1088e1fd2a44c20704a20a52a43c205290b082410388b8a773015c434890d00ea01dc257838f2771520e4359212a9034b044b9541b80ae506aa3fc8bd11a54fe69fc90fa917309bc45c8628a8fb16e424b547b836607fa45cc93b11714dfe016937ea56f15a495b5479831a43eaa3bd44728eb00aca39c17b011d51c691d8528828f056c0a3837ea8df06ac0fc52e78a3a4b9aa36d2e310cd504646188710cd20aa40488005282205b2a35c18721f94d7e35f86b90f3e4d7a98fc2a1040a4c7aa34c85910e5519e28f924ea797147c9e5546588ea518e0d581fca15742ac98b5461840a0042a2ac4750635035626c80d528aa517e0c690f8a8bb4b8c48d545b910a248aa2cc8d91235515e48d90a92539515626c80d5207240d472b8f750a06015c016943d1f724dfca29c86b123e510aa1ec18921f122d645a895ea47721b4491500b924e15ba7dbc857110d254e3f385e481ab136481c8fb7002600a402780511d9a395c81a900d1eea3fb4242850300ae0a84102943d012221dc437887311662174854890b10aa21ac25780c324ca01d4127826b01aa08844a9866f0d920a524a9cd911b1a40f44b5936912a63cac46f82d724893ede26c900b1f6e1594253861920763b3481a8e570c76121402b802b1fda0a84102809110ee21bc43988b310aa21ac11080c1247601d2850c2a121413ede7db8ecd206a395c7ba944d80ae4cee015933a9f6f402c26c90391f6e364c81d8ecd1b1e40d48068e571eea3ee4242802b00ae5134959943d10ee21bc43988710dea22cc435891d00ea14a42f5944f1fda081442a80c101aa088430c84a70b364c042f686b5207e11d442881ab0fd6514649e816ea89f18ec15b84a726021ae2a26d0391cae40d46c78d93053a0a847f6863b094e4c040c086b90dea26527dbc5071f6d087e102821ea897243c48f534f8ce61c24175852105da4d3c35c544992ae1752a1fc51f0bc5402e26c9039201615942538619287d511e4389445923a510e2f78528a87f3b3481a8e5728761214281802b0cd2024443b886f10e246c446c891d0d2a16ec29453a1a362248429550a380561a448518090a6974654048500ba07250fc7669035201a395c7ba8fb92876140c9d0943d25663cac37c86fd10e640f481f886b05d64d2c95a4fb78a0614147db903720163ca4a20c1b324914c0e0d99302a87f50ec76690351cae3dd401992b300ae21cc435937ea87b14ac48e887128794e8681c85071d9a363481a8d911cae121402b802b2386) (q (ReplayFast.packedGroup 6 0x5766306865aabaf0a849ab90b3256556562879594abab141c02a852b2ba748ec03b55d180ba14faae7c7390fe957360d481f6ab97165404455c990ba0a62ae3c1970572026aae2c0cd034a05a2ae1c197013557061a2823eab7f063ca1750d9a1b2024aadec27f063556ee31c86330e8956e628f80b8ab6f53cca7155b588da11a438e55b3808a1292ad8c7bd0cce471aad7c50526524674a5055ad864210ac46f55ab83424a72ad4c5050df214b290ac3b72429569e28594fcab4b141429553598cce19b498c50d580b642a448593590155107601e90d5120e21748d88625040a0a8c33490cd29ca1a5419783ab0f561072ad1c4fd058a0282ad0c4f721bd556e2fa955aa5ab00fc27d92d4ab3f05e404a550b911e1a428f9c031092d478e8f991e32a15567601b8496a9fb242c854805b29fa02a4acdc56d2a45566602a94ef042e3c1aa44d48912d5565e17382e3028e46dc0ff5595899614daac9c057095d56460a381feab1f241c8d8868eab1b180429e558ba17a52f297ec5d125fa24e2ac4c12504011cfe39f87312b1213cc2b555898e7e1cc430684a30ad554762bf951cab0f13d42fd87110a6956160d991b4ab071234263896ea2e7090c123825922e55606246896eaaff1194189557d8f961adaa59c46504fa0c6a170c2e105310d6e1c294b2827b04440784135827a0d6c09a557b89ee48129cbc06b272d55e627d84a0aaef00cc0479195131d55d61bd828aaae706f40b7557180aa141c4378873215221ac05580a900ee54fc085842f049a55be1c7911eaadb012c253556b80aa141ca38d47100e916a626585a8a4bb013492e8246aad309bcab3d1410f0d16a62bc85a8a32f465c047528f891a4a3aab2c0550a0e4a7443d953eaac71824124556180d2146c25e555f873e11eaaaec93b12f5485690a816ca753004c9d4555b8a2214daaacd13706754e560b6939502d1555e02681032aab00841225553808a129aaa8c50b29f9553e54f8ab301ba2aeaaa6c5070a51552e1558094aa931d343c255478ece1f3aaa2cf151e6218947a15543a55601442534fe780aa51b403b4bdb85520a9481d4bd99fce3b225e7cbcf17ca2f5c1df8bda979f2f3c5ec83c917a12f3e1e283d5179d550601892cd2a7d403e07c900eaa7f00c403a553d806e0242a9dc507015554e6438891d0a5554d68be8094aa43015402d8dfea70300dc9c054eb9206126208dc11b004d403e3b783529fcf403c1558fe6a9c33afc3128ee6a9bf015405354d58a0e02b2a4dc05b0a1602baa16c5070a554ce68ce852aa5c71d3ca04529f806e460c24b4f538efa1dec3754e4b80b601547254c3180aa01da5c3c04d01f92776026810101fe0c9ca1648f7802a004c09145258a261c2c29a433d867a3fd427984fb1ffe3afc61885251f4e17bc4ee88f7123a14b428385031e2a3feca6a8f5291ef0cf47fa8c3111ed277619e8ff509e63ffc6188b8709f2400c27d8ebf09d2139437a86fd0df2401c8028fe50fce179c377819d05a20bac78a82a90a0e4c9c0564525867a3fd427c900309e63ffc94f90050df20cf47fa84fb1d7e51ac7b194e310e224742798fff13ba1494295529f867a3fd42798fff13ba17b480391e9835625da4eec33d1fea13ec75f946b1ec6538c8f489dd09f2400c43a90d7186217443de818b1fd947a619e8ff509f63afca358f6329c621c448e84f9200613cc7ff84db0a5a1bf437c81ab23d2401a4eecb871862277419e8ff509f63afca358f6329c621d486b84f9200617443da900703560cf47fa84f31ffe13e480184fb1d7e51ac7b194e310de448c8f4c9772009448e333850511b143f633386f923a530c619e8ff509f630c475f4c3780aa4b8c4374b87867a3fd427d8ebf170e30c60b8818129d643f47b14b898fce47a25c3c33d1fea13e480184fb1d7e2e1c298c53112392e1e5c385f7200d2e1e2f5833d1fea13e480184f31ffe1bf429748f789f2400c27d8ebf0a6321c4597433da2463ffc2fa929f1f4e0cf42f8900709ca23dc2988f15037a179c2f187e70af240142848ffa91ef448c7ff929f1f4e0cf42f8900729be16e499c886f215213d4801848311b2526c33387e7200914c6285850d29c10cf647b91231ffe537c2ac8f630aa6155c27b8ebf253e3e9c0bd933910ea435c455886f215221dc47791b1092613d424090031ace358c2e8853109b613842db80c9293630c430d86890e56218c19e9527075630dc0b79005033a1f9c0f0844d200d0cf67b180c91fda0cf40c78b89170e0fdc0b64c37875630dc0b7819d037a5482a93c3eb07d20e0419d4c37875605bc16d81bd1e2930c65cd8695031e0ac47f648f7a2463ffca6f85590aae13dc75f929f1f4e05ec24984f50902400c2e287b50f7a401c7f686010a621a1c3458b9b17e2102420783fd187230c461b833d119e23dc4a14531966214c45a75523833a178aa4dc4e50bce17840ce81bd0af23c54a4d8ffaa9bf448c7ff84f71d7e4a7c7d3817b2757120c8bf529fa53e136c99c887521ae21cc44891231ffe13dc75f803709ea400ca6f81ab257e3d8c2ac95350ba617ac3da87bd200e3fb4236818b03f605a409293aaa9bf13dc75f94db8302537a99cd1231ffe13dc75f803709ea5454801529fa2463ffc27b8ebf090613942fe93391ec64a7c437890b29b63c540d980b90bc6) (ReplayFast.packedGroup 6 0x13f4b49567989e659e2b2bc4392cad58d61c39634aa37142ca8d4799885a1e62ac3c5112b0d5b1e27b80a0a98f0e1ca6354c5885a5312a64c52129914f9e02793e6a4df49bc24c5615880a5852b19c4072c6555e60259578aadb13ecab6500f8732403aa5ac76929695b163af8790ad8713b435d56c186420c8cb5fc66f05312dae5b48b2d10222daab5ed2bf0a555aee234831aa4ff49fc12056b98cde362ab5bd28104015ace1908323054a19bcb55c09121660a62ae6c063099a42da95fd19d093136a6337885d1b15328601b82ab194202426c5c32106460a9414c4d878a22433a69ec5110bfa433a17cc43705f1328643b88b32d55326e3d3867c992f1434642c2db015525be2a896b4923300dc2418325064625bc02d850b10aa2164a34886f10fe0244858832309060c9442a88ff10be125c2e08291123125be6d78c85192e12344b78c79244a120c18e801b0026014ca348171030a05ec64d93971a8a5a646c64c9b9a4a36341a0c1550681325e2658dae991749cc07e4c85a44a34946e08c9b190a322c64b848300a6018ca34817b1a79326e283803709060c94191805b10aa51a447f891b1b16125a64bcc9b2b0236ba645cc851b82326c645805323ed322e28380371b0d32166e08c97244a322c6508c84992f141c01b8483064a0c8c02a885528d223fc48d8da899173704283803709060c941918c9710aa51a447f891b02f6322c6d4d1f31b17171c2944c979936014c02d80552b02325a650cdc1006e32842838d8789060c94191885910fe02a40ce92be9a3f01048fb814b030e4a9494095cc993736a464d817b030a06040b8803709060c941918d1f1b0e56742a885c72a9a2474008805b2d6e01049084d87864a0c8c47f885500b65adc06484cf1b0e5a5469e4d1f9b52326c0bd8185030205c469f8d1f1b16052c02080c92d6a03f42a88345253e0a846ae4c9b830205c401b8483064a0c8c650885510de219c47f891b0122567424c85c72a9a347c64d80c9242601dc02682171ab9328602a8ca09b53120c6d4946929ae489402a88711936321448e8507288651ac6454da9ad665ae4a868871123a59842678da8ad73120c8bf92250aa25adcb5a84cf1a795ade2678d1aad6b01040a592acad67120c02d9469864a0c8c01b946929ad456e8ad86eaac5b010cb1656b18352117c0fe5225806e0c9418f94e30ab24892ae0c04d2b814dde01b937729c55abe2f6852cad5b49cc5c356ab86460c7c01a8220a44b06049128872ad53141c241832506460154018852b10be248ab53c7110d755a9627d90dea35f012c8d756a3825a0382b50c4c9235958fe42e963ea96f134ca5b569f80ae54fab4ec5032b255a6e8ce8526ad33062c1d981a902cd4a96b4c8083254a0212b4cc06100be429c8f08088ad2f0fd420081f6ad2b06ac0c58168ad270b1404f569189ea1c5429c51f7808247dab47c14b254542de02190b6ad1b45f4959568b8292021ab44d5f3232a580a8b4c05d22d15a1e0209270ad0b018c94a56838a2e13c2867c4f5219d49e602a9278ad0303b40135207891e481ab3fc0532425500616186bc912b17bc0188559025a05dc8df886d112a5002b3ec18d285d542ea85898eacf723744a2862cacf3143c2628538acef1344465567580d2560ab39c5050df214aaa13c2d1284d59c638790aeacdf176c378530d809e4c3298ec4f9263959b602284c90941515e28394572885432e8658498acd74ca409b566982d6599e0b780c90335599626596638af216aab30c5072885597e288853aacbb180c29e565b80ba4da2b2cc5112bd5595e0f5955eacab0ffc99e5137ac6a44dc97152b9891a01b495c56538af6178ab28c759067159163a89644ac9f1dbc07c93daac9b0944364896aac970f6434687beac930e443c2564787be086c19b56458d1a1e5c1e687beac870e4caa456418c0614ea8e8d1d10d2958fe43b8090ac7b043409b563ba166504aa04c4510e9e5022b1cc7490f0958de3aa8338ac6b1d3c19b5633872a58c63b49112ac5f23841d8562d84fe090a761ceef05463b0ab15c7950fbd58a621e86eea22f1d7488b5409a2925022b13c507186f30dc9505625a30e1f72b11d1870fbd25064a0897a8dab143436a54ab806e52ac8be849a916322c411044538e92114a3ccc7990fbd4f260158055279201dab10c3970eda08d41a9561f887211ea856c86f215221dc42e90aca2430e24890826eac3b0e6c1a8561b87361d8c88950d58a164352476c8ed10e958661688318ac2f42ac95056158ede03ec89f56138e261f2c35d5611911e1a4ab07c2a9012958364da8026a4530e7c0f79228ac17069c0c49203013a006c7565609899614f28bcc04122f1581e204847cac0b569c48d5335834e4cd2b01c17b0125580614e92bcabff17b4adb55fd833a537aafdc069004d57e62be865906fd57de0c690f0abdb0124af655f589ee43caaf9c5ef0a5957c602482bf013d57be27786f2abdb0afc05150b582ee42d2ae9c0572ba557ae2fe8536aba7574c4c755e987320d32967c517259d1b5636a80aaaadf49141268055015200ac03a810b085e55baaf3c2eb29815166a2c8526abcb01640cf80a8abc7054c044546da8da01d2817ced3054a40baaf0c56b0b6548ce00992328dab220c4b286d4abbf1424ac955dd8a1e1334aedc063097d)))) (q (q (ReplayFast.packedGroup 6 0x530405887150e1206ec18f811d12320c44146831d161a1a8411a8de108322bfc58486cf08822c42586c49329821364586843f017a02dc14983fb29952c361908b14863b328448c831118f2047413e8277063a0dfc03281b7016d246608e8ca1298202c438987150e120c74187845b08ca11a46998d4518e202dc05d82930c3257646f08919220606dc63b837e823b02c40dd871519421c4c384811d062231cc0e28b0d00ce31d60d380b6961b0c446338289161a0e5c3fa82f70f4a1062639cc672db618646a28c7506d231ca63ac321063e0a2463a8397160104760dd80b10e121c5465096db0c321c4c22d846508d234cc6a28293023a019c05d4ca181621c2417182e7060e3282591c019004a08fa58fcb13163e48945914ca1ac7e351463c831d0316069c0a381f698eb120c0de8ca10172014c63a4ca1863e0a4c1fd840102f62aca638c31d0906004c00e805300ca019cae0823f28d20cfc0b98c7106fd324619f824098f703240b74c7582f651a2639c11d00ce2c2e0de851f017d0d3e0de80be8527139427686bc823b0c7401b8de118f20dfc08e8171011e21dc42e8caf1ab904760db80cd02d102c618e94a918ea02c41498315062e0e7408e84e509da4c5435d834f161631be21a893c96170c8418f8b00823b0c9418e8323006e120c05e80bb08720474029806706fe21646398c7a852702c463a831d29520b4417182e71942424c6a28b0b063611bc63782930ef6147c0594c6f927a31ba58dc76d22250a4e1908b1b05252c2e0dd831d29520b44650909305ce0b8c0588b0a98df32441dd4b0b86420c7c249829318de08d45808b0b16120eec36387a5162131be190831f051231bc1cb83bb1601328605896ab0d6d324639a87a7236e0dfc35d80651d5931be39787390c8902d608f84c2816746dc98740b198ea02c40598316816331d4058831b016711a46a240b1863a31d405a861905c65b6c1738321063e08d413e89a9160202c46378c7909ca13b4059837f0d76426c6a281132d2d02c617382e3016235b205acc75063a52a40dd86b72d9a1f343e58d33062e0b4417182e7192209f498a8c6f023e02d427a969129d6433a05ac037016a3512637c31d194202e205ac267063a02c405a811f035a46dc84f8c6e98f70c746a78c7b236d3246190831f1a6e0a241cb83a3160206ccb4b4c759b760c74a548321063e31d464886191b520b4418a831704ee08d413e8c79160210d4b599284992336ec18e94a918ea071435b8c910a2a433cb558315062e02f413e8439108211eab55c32105ce24f457582a51b19324635b87ab1b760c74a5481c503763242a54c2eb0a4219cca5493690dde0c5418b80bd023a111c1ce909e9b770c74b5586192d725b6c6dd8315062e02dc13e827708b632860328ca0ad735aac30c8dbb062a0c5c1ce845b18f25b6cb59c31d063e09dc11a837f13520474b594dbb863a36ecb1fc2d12c7d35b618f823504fa26a46b696b38232426ab1fcde10cde05ecb1f56ab890606f40bd946900a64c5405c54eb8b2a31e49af837f0232153a699c321063e34ca6ddc2eb0a4219cca549369062a0c5c05e811d073a116c84f4da9806e0c8419182930cde0a6ca7588c49adb0c74650cc7906fd31be2618c6e823f1dfc08f837e98fb10640b0841e98e72314b5c8c7298eb00dc6504c6f98de31dc63d8c7518fa1becae94d3f872a587a648c321063e00dc69f817b011e21dc42e88ef19225b546ca4ca19aae0a940bc8091194221dc6d48d6c9aaf0c8419180371b2a355c33782a12d55324628294772d723242655cdbb00ae32aab1fc321064600dc047887710ba0a6a69bc321064600dc69b8d4f0cde0a84b1f829a9abb357415096c0995f1414a3b8505195e1bec9354b0d863e3514234831105120e5c1d28b0316222c34912c8051bd1374618a8317073a0a2269fc0372072374469f82a52d7205ec9904b1d8eca191258dcb1d16461b1c58d50b39b1a35140bc926a9b5f00dcb599038923342cc48c8daea1671bec6f4429386420c8c01b8d95054a02448598292923300dc95f898e8c23045494441bb92325b3c30886f50e2a34040dd85011b8236340c2926a8c235b5c91296cf2da6124c0dd84eb09da1ae435d87651a4a017402080c9004e18449ea8644ad9f246468096d32dba1c5437a96cf0a025b7c234818b034e05640fb56dfadbe3702b70c17b27015b7e935817b1a895b76b6b96cf09da1ae435d86192d9a09fcb6dc323063e358c15090ccadb3135cb4856d792323402b6ac2a507d5328601b808f10ee23bc190831f055632841f586191a771eac35b41bba44a0c84191803700ba06ec05c80bb0cde0b4414d885d10ee0244a8682a5034e34eab69c4e512325b3c68056d1868a0902b67d22506420c8c02e81bb017202ec168866f0536217443b950d034e3512b66c321063e0c6c699c3f5080e2c020ddc05d0172596c18e8c7b037634ca865c03d219556c615895b0a63f00d498f5371809a4dc2b25c7512c955b2e2819442a9a7018ca69514587264512965d2cb2ad9528628294a0a80b145ca0253ed8a3e4fb289bc387226d591e3a89646ac732034b1c45a98bea16a2acfc02b2b3d539e02094e6a9870e54a6154a985d652a2b64c06b25f1031619280c491170c944454889864a222242bc32510ad4aa601d92a8ad27) (q (ReplayFast.packedGroup 6 0x40941548037012221c4b818faeaec301a4bb057738af2130c37485e0aebf1814baf5761836615e4bb08c74aee30e541bf576fa6da503c17790252036140c7d785ef0552466abb6c5f30a5d570e02495c2aa2701a428d84bf29820984a89576b8012504ab05c14f032603f2177c2ef1d8e480eb058015034e480abb4c66924dd570e15f95c2aecf1dfc3bd85e4aecb17b4297575f83665d7abb1c14f2e7306541a28100acd724bc44f966aa6b3015c018807729ba12bcb4f810d2e7119ae3359358aec3130c37485e4aebf1f9c2bc85e4aebb20ac17b569bad364ca20abc04302ae2c5234bc88f0d2d5d6e21b8478aea315645324e318ef216c2177d3f505de5d447185755806204b419981752eaa4332bacc49921d21a52babc0c7004d5d5600680e0aea33f44b3e97511cdd5d4e241890b28362362ba8d4031f195d3e0108b86ae9b199c28488d8ae97199c28488daae9324b409e50c18aae154c8605403806204b4994855902ee500ab9ec07500ee04941339556ae77157cb9e4e319dc20bbe9fa8ec705de38c48b9c505204d38c681282ef22e638c2b77c6f90cce1894b774e319c623ecc7cf86f926734ce44634e319c62510c48e8901118e47cc2ac967d1eb945ce81282ef22e63ecc37c852b123a2404994974aa2e738c4a2180310a3e012448e918f1202126430c90270df2199c44a973b00d245cc14e82bf249a4032b9dd67d1a2a345cba48f689c6338c472885050df217bc293891d12024ca4b3e8e20ae0724748d9510992e6093c099910885df393481282ef2e063ebab90c2d10de15c0e01884932e061204b9085f70bde2d2ab90d7030932240c48f96e923650bbe72690252e763ebc1779721123a46ccb92c5792e6a5ba2b90c031126224048f984990aa218642f788951eda5c84b92900c85df01a4024848d23964f0444a94431eda24741778901068647cc2a89236ae773934812973b1f5d5d2eb3e8f4cae93120c48e891b123e2404a499414ae775d1436085ef0a522254b9d967d1ed15cee3348031123a240424c91f3123e21ac48d890b11865ceca6e95932d3e1a24086974781e244aca4457458a06406aa84d3290ab205dca848904ae8715d43a242ef80d21484177857902860dfcba0c65909854d0e02b85030062247448d891f1202242c43591f30932564c9a18076ae7f4ca47ab573d81964e4ab9dc031123a240424c91f3123e21ac48d890b0a06574cb4f94dd2b2604acb9cc0f1225625cab9bc2672ba55cd62fb92e6a2e715e4261864322e55cce2a89556ae6315d4973572f87560fa2b96c0692e5715e426157298cce1a4ab93d67d1c5d5c960be9268a56305f495857238fda1ea2b90c049057e06641a2971f820a5c76010824681af035c42a571b831a482ab8cc94f1301262eb17898aae2f44142b7493fa11e25ac4a4893eae2b064404d5439a8725bc2b7ac1512de95c4e31290caae2318947d3570f87aa44dab86c20328255c2e4619412ae1303340135707a2821e12b82c32706560912b81c6251fc95c061168397081e0d3285fc7e7217d5bfe0cc809aadfb0a0413c837ea583186c96056fb831e05b2b7cc92d01e15bde08a837eadeb0d0c5c356f38282031c09156f18cd20a8c96d56ef854649bab76c66724dd5bae37c9026add31bf481456e7887a0bcab72c5dd10995b8e010823e85df070c1779240a783146c9e0522f8a3e06f491756df8c4a26da4afc8b50d2923c6478895eadbb00340735123a246246ab6dc0cd02dd5b5e8d88694adab0ec44718886ada703240c680fead9f03240c78b86aa2746d4a8994c0a3c7017401f91e2ad9b05e40f056c38be211340f056b982f205fc7aa56b385ce02f421c8316a78f08f49e356ab8482454418d5347802a4d1ab4bc3270656091ab46c27d068609029a6c053269a48caa11c065284548d60de9235213958fe1a2819529d553ce24684d9135d53ae234841ea623013498882412996091c13b827d03620cac0595311864e0d0c988837b2953019c944542585ce02f20d6c069236a06b494453c18efa1dfc03484c2a643069c0b5530f830a06047a7529185423fea0d8c2e7036202da942c5591ec548961938105190d47c6b469328a36f00dc8ced34b0a55070601b848311920a542e09320828701940e0857b018e050c09150b383023d5a756c77d098536ee10293c09b5f1394b614da98a1253726cac7130a3e0bac339920c9af30a9472b4d6d85423e9a6abc2a11ffd353e1a2925d0482049413380789a6f09f46484d33a7a6057428f805d284932be2e884db0a5132ae196832902d932862828f9698f3046408a8b8698ef0134120824704ce00845c38105024a154403c929123e531c663896d698e706f48da4c7181620a7401b809109060c8c192886f10aa014c58fc51f23e12c561408080961b03240c78b0c96230324586c04d068a0412058c0b11af10d3e290834e9613125c48cd19d0a5d06ee1238021029e2e1a08ec4db0ba102c6b6b8919088202c40dd87151232530408e87090dea35145848daf0a0a42ca584c4831b2a32ac0bc946895ff53cc0474919823a02c4389870905a20c141738307123218646d4491992320904893923315fe0c84a5c893d163d2bfe14991f092330c8418f8d57054a2bac5748aed127a586c57e8afb102237a2220c51f063b06cc05e411d9942) (ReplayFast.packedGroup 6 0x4a0495157df8cfe2f6abeecd8d1b220a741078037285a247448d891f120242a4435849929de1864b168e56a46301340a5827f24624a8abedc6670dee1a3abecc85b0c4a4a1494f57d78f6a1a3abcbc05527063c1c092826703ee5e5c188546d80aa51b2342ccff2f760aa442d82a90d0a00dc3129703067a401c048887723625f5480296418e1e144cb2057d58dee199c3da8692afa714cc38c4685806e120c283898d200e5f2437e942d123a246c4388901011e126424b86850b822362bddc67f09265eea891d1232ce55d3e1a2974eab33240448d891f093242a44359598802f008400b8104adf321a443e94ee92a35be44a857d1864e0ca420b57cf8a0e50b4a2d80acaf9b0324949574fae9e5702be5d1f11c514ee601b93b8af8f1bdc33397c6af931bf496156198c4a231c48388b310ba087eb789619043d5f1e3db817f238d5f161a19396af831bdcb9456ad887a5ab2b76c6f72dd94ee628593b8af6f470c92c9382af570b4418857a3af26470abcec2b32da15e3e48e918f2f694d9623497a2a65f18649b25183866640e2853c27f25913be63bc877b10a133fe67f918309ae5eaa67fcef90dea429c67f82a9006e54dcb81976899ff0aa401b867f19fe429e77c870d0dea460c85382a9006e4b0c13f90730cce49bc30c932f20720acc12083452f0347c47c6532f806e56c2961c5072339429e1548ef91e7e1c3437a9183006e3d14bc0861923e256c477d8f2b02960d1415994cb25453be68538ef9055254dcbb04ef9855200dc33f90a719ff124caa28499121221e48c1809502e25e3c67e8cff23e2061477c9039029601040649699265e4b0abc7c0370cfe124caa28499120e217445997811e2a5edc7a250a7a30611d413f95bd06320a74853978f08ea56f414e91f1253e25bc7c6578f85a200dcbd450a79e7e11d48c1827f06320b44ade82b3053a00dc8538499120e242442e8879012a3cac3348297079e5d62853c475230656f415980370c323cac8538f4524ef1be4ad850a788ea56f46838d03053a09fc18c804324ee0b9485392a3258e007412283432f1747c477d5183a3065e74bc784752f8a1c5c303978b05521c5c303867f0926120423a80371c8a1894463890910f202540b882012f825e663349758af175e6414e831b062e099c168978aaf8b26347ff578faf3a460cbc787171cde1c5c38682a920e642ac8e157938a1a01544378873215221ac05480ab2f2601d2bc7d79d23065e3aafcc51910a6213c3c787e9272e12f4afc84beaf7f5efc100578f85525e3abe1d3972b015e2e02a93c91e0e05c443381fd21525e2abc7c4752f86181cbcc91f11c56181c23a978eaf8747c401b8e6f1f1a470c02a804d10e64a7c435855100ea04949565799806e470c02a886f10e642a4435807500ee04941339798af831eac2e585c910a6167c62857bf822a07f2bcec2a92f395eae38b97aaaf3b460c23a8f3f0c0e47c477d978f829e061c10054eda5720dfa8c1c47523065efca7682af1c8a5f04386979ca9db5efc8c1978f006e2634a76578f8e1a00dc04888710a0e11d44c6978f1c895efe15497beaf8300dc283979d0dea50b4b54891d1242246c48f890112ca42a4435849929de1a14bc18de4af7f460c8f4820f006e53b2bdec3d515d153b6048887310d621bc85485072cfe378473c8de529d954de01b809110e224744378507090614a494f885b0b7254da8c1c67f0926460cbddd5450552216abdcc0372cfe3d128c1c2a9006e460c70a91f323e2154477d804d029e4ab22e1c90711fe24248d888d910f21a542e18094af6f19a496d821f05a2099c95a57b58cce1be434957b38cce1be434846d78fb61b5abd8c50d2f5f0b6c844d08901215eb630c8694af57181c29e57a98a0e024443b886f10ba42a49959412a9b3536429557a7927a482442757a5829e47f2a9ac1852a695e8e159831aab630614ad857a1833a4a32bcfc5bf11b154de283953728595e7602a829d006e4604168831304ce575403b86892599460602a80370a0e52c4922868923015e6e2a89432af3307fc18c9797833a0b44a6f5795833a07eabc9c10b085e5e4616e9086aeef00dcbbb46d78c961b5abc7c05510d221f478392452c33099cb0c55fd85a257f40ff578d85a25e2e0ce80a6af1313ac273853aaf0f05542b385b2af0b05ec91fc7b5247d5e0e3b987750da15b3e1a296ceaf031be4b765733806e1264ace86192e6559fe37c850523394d8e04a861926c54dae00d967e82af01740ab936aaeff099c1978240aefb0b44b7842ef85de4082bbdc46d031607eabbcc435122b0fd449e488b91162452bafd75f1f195dd60c087b5238d5dbe1d6824881af035c03a5761ae06216a8ffc04d23fd5d7e82f8fd1289a39ba9ebc0370c324f5c7c6574585922bda9ebc17327ad5c96248820d004d5c0e3128ffea36f17dc4a948f78af623da177c2ef2e0640948db96eb2e8a0aa4b925745ae8a5d7cb745725a53e00dc048886f10b61a04241919b0b7223628dbc2ef2e064094b9282a922e646dab92c2a90a4200dc9a1809110e2247429785eb2ec2406a9a5c505236d4d0e9a5898ea66f247448f933726855c0ebb782ef2e064094b7582ef2ede5c0c8b982ef204a0aa48db5703ae064094b9282a92ee95dde28193b8aeeb406c01b80910d82140c9dc8e4cae07))) (q (ReplayFast.packedGroup 6 0x371402a97a32f6e4ee499d8f0720e6049482f8f8d04ce555c2bc979d065e40e40bc8d352e6a41d20a1c143069e0aa418e80371c7659fc42d80911cf221bc438891d18ea39ec7a08e152fd614743f3870d05d61bbc33c86f1006e0c7471d809110e2247443a90d70c3232946518f492f32395a7a4d7fb2f3a09dc8b8926124813d0628e8c751cf655342f592e72b4e15e4734434f8286263472241438552050c7a097a71e920d3ca948037012221c448e887521ae4d2cbbb97990566530481a434f806e0244a94887310d6216c30c934d069d5e9e01b809126965ddca6090689e9300dc048934b2eee0c74a608fca9e83050c1549529006e0244438891d10ea435c9a597770d0a31d4bb68f471e823ce438687e70de2195c7a482b31e565e660bc85ef2a6f1ef46574f498e1a1f9c3788aef062a3d24b9a4685863a54dc7844143855254a401b809110e6240c43b885d10b618649a5898d063a0b44342979905c60bac1738de31bce3f64334829500124cec8a68f9704ce050abccc09110e621ac43b885d1a0234147848669052e0a5400482072676453403a8efb04ce04acbce9087075a3caaa94c037012221c448e934b2eee216c4c6831d200a5c447fd8c752a515db60488871123a21bc85485072f6e5da694e81cf2a9943de02683452f3a5704010820d21ee04120a1d1c702860dfab99c90b2bbe1dd433396198a125d4a983c90b10dd493e026851f017600740338245068649828e3c34302aa5cca8c0c46b062543b6bd193b8a013141c48e891b123e21c4854886b25424a740e393829bdf11ac18b4d358f6e11341f64c758dfa5db2460c5f725191a1601b8507230243b4048431d8d0a0c7402e8c750d0a0c74983868505a20c74b2d91c71a6a11d46f782a911824024b0c48c19182493ab0cc2a90d0a0c74b2d803730065862804c68505520c74b2d82d1006e148cc0197989bdf471c342831d2cb60b4469a80370dea1c5c15498032ed134d601b97ef0932241c42e900905525ffa5f5c18b03ed0c7634294410d0a37bc28a831d0d0a37bc28a8beb055219fc24982d105c60b9c927980108ea181c38b8ef92f4e09f417e80b30e661d0431f91f1262234d2bd3c7170c0e11d417393652f4d60065f591c72101493e34291c7006e5f1c24c89071212217443c809502e2402423a8607036607f2804d6f1201137be1548beb0d0a41cc01b8e7901225ddcbfe4beb97d611043424beb8552471c34282d105c60b9c5f585151182493c6f784750c0e3be4c0097a7af4e48bac00c2b3296602ccbe8819523e2349a6f7c0371bd637bc05991f104fa3e649b2814d068640fca9a9732a49f0b4434288c10a2a00dc33386f506020c1493786192466493a460c6850a2a00dc33391c72b2e5ffc303853b11820cf2bffc8c1200d565e37a87172fde49ba5f5c6850552471c33f808d0926600cc0298072ffe1364c0082b329662fac37c8dc71b86565ac03c2a90d0a600c33380370dea0c04182926f0c3248cca335805a69641d2c01c85b006e59fcb8158018a3e13fc9e5559788ea1814acb534b8df24d2a460c8c7118236ea890c42722415ff6ac29068afe3135c9e75799af8e1264483885d2de240128e3c6852882471c15497990d0a5ff428a831d1bce378c34297fd0a2a0b8c17380b306d647c47cb97cd830e5f32bccc2a9238e1a14bfe8515063a00dcb7686190d0a5ff417382e30a2a519c0d985fd00265d9cbf8827d05fa5a5c05951c7806e0aa48e386f72f8e1ed4bcc51c7855200dcbff9769006e5bb431291c71ff55ffeac28684aed35f1cbb457fdaffa510434257fdaffa41ccbfe82a90d0a561482f91c78a12471abfec2a90d0a5104bfe86851bc651eabfec6fd26955f063db97c0aff70acc69b57f98c325e72a3dc44105ce17e40d9976728ce019c28f947aafef093cab4c3912ad151ee0a380b308de51ea8e3c7b5006e120c33386f72f82471c4aa895911b2240cbfac5c1092d5fce3129758afe31454a3381b30bfa1104a118013003a019c91982e72e0a09141bf82ff073207fa8eac46923a95866b0c9000afdf189480357eda56645f495457e983564a32227c8cf089d5f8ea358e2aafa7189419e57c78c4a401210fc85d1166189410f57b9a24e0912b86c7b5220d57f61598312a7b706740b55367920a224c0744ded8eda4f6a6f4c063098133fe30c93468d0b4d9c154946b2fda1a14bc591f10e1e1b0401b88d5012a17f4b04853d1f0a135c9dc8e2a8d0b5fb49b382a928d61a141078cff006e57f4b8690811bd237b4bd18e7b04fe135c964570da3e200dc7cb97e31ee957f67a38efb1e8a5f1c7954f41af723d029b3c68505660aa4a358cff0cfe00dcbe997ed2e1a05c404a88731206126430c95fd2fd609fc9199366abfb57f49e4870f04ce4d92b86d7ed0d0a0acc23482a928d633fcbf4827f2b7a0c4437a870f05a247c401b8f971f3219a4b7687b50d2618644aa962d21b65c32bf4c037055211a434282b32fa65fa4a3597eaafdb5f4c154946b19fe00dc8f88f8d2f923e62be9c2a928d65e2aafec09510de42a415984692f6e4f24577812504ce4d9418897d32bf95fae8f88e2aafd3470c4378873215221acbcb57e7af26023abf2cca519460dfaa93c5530f7a1c0e33491c70e06259c4689527075e244a8cfc603233d5f8e37b95b0afc3) (q (ReplayFast.packedGroup 6 0x4a7c03886692a4e504c1e7907305a6417c26785191766534c8a18becac5f42bc0a1827f05660aa4af18037012221c448e886f25865f24283954d2cfe1bd42f5962f08d60c4c16897a8ac5f420428e940f29fa41aa9b1c2b3006e124c87b979d02e24d8aaf1c2a9028642bc13f885b0c325e74bc5536ba15e0acc0a1827f05520c7442d861924664dac9098fd0a6d70c741548143215e010c13f885b0c3200dc048887710ba0acc121820328260b449b592c32f921bd48c08fdaa6d70c7478450af85525f640a1936b055200dcbdd898d0122216c19e887710de19a48d890a92b2e549cbe390af099a3feca0f819d288b063c87d536b855251149b55527806e5ec2a22c037131a024478a8fff277321c42839444a6d70aa418e971110b54d36235831aa513133c9e7524f864e0cac11f521389ae42da8e3c19d283d46ae38b958c9bcb135caf14db189ae556a69bd79d0c324e040b890f69a030ba41bf4ca3acc218468ca950c84e7143405641438286340413985150bea06f4907922e84e70aa40a18d010a2a36c413980a7006e0acc6528ca32fd605ec1a2809510e6240c24c84970c32154469b94cb24ba184405c4db1814e0c7471d4d0184e6029c0a1831d006e0aa46518ca51c76385442d8091253e21dc437885d2152242c28885f51b6209f46804db1814e0c7471d929f028600dc048827310b621bcbf585f50a2221cc481890b215221dc42e8ca51946471c680c669079e39a426595810af24a349cb84470bc110a685886c92a350f3e285951b2aa2501caf29746870705b4068874484e7029c01b82a90cd2340431288c7040a50e4bac890712125c4c866885d10f209341c194e5012a09cc21483cf0f2e58bc45b4d01814e39124eec8c7120e2174bbe47038bea14f2053c143006e0aa442d80910c3221dc437887310ba21ac481934d014e14544ee8d011b623c1c1338703267634946958f852e663e5c38782eb05da4da405e83190026007403281c32eed340603484cb2b0127760a180a70a2a4d3401b82a9012221d4455887310d621dc477885d253e154442d861b0c4218644c6831d0906034c7a48d011b623c1cb9e89dd04ce0c9c1978343235605e469a94691bca1c3c17582ed017a0c640ce844908725b3408f847b0bd64b9a6f2c523006e3794a9351aba07a364c175924f017936c600480530a7e0b44a0949dd806e024443b929f10b621bc439886b1206154430c8f4913ba36c428a8d0102f223bcb9e832f0f7a0fac876c3ab211706f463d4db19b1a5ccc81a49dd8a2a00dc048887310d64a7c2a8885b0c3221dc42e94c105a25daca6082e705c61234026806923964da48da93c100ea5cf4092834313ba4a2408f80ef2116190c0134d01806e0244439886b253e154442d8619009a240c437887710ba0c746a38d4b1a8a34047e580572e7a0d0cb998fd905d60bb493080bc9a03123403494c105a2504c10191aa814f00dc154809110e621ac43790a9131a050c0538d0121da484c02a97b7267604ac6948d251f0a36c49dc52139df6513479c50ed806e4a7c2a8978b2f6e04942fa96649b63015428695ab2f2202aa680c87312061c0e18e973e814f4d3401b82a9012221cc435886f215221dc42e929f0aa2216c30c898d0286148c7a4870321da484c3fb87171a024dac289970d00aa4ee4b9e8db51b620d2c334973b0fce487437782d1014e0a5cbb8c19d075631eab86c0d3006e024443b88ef10b6186c310929f131a5c32680c037012221cc481886b10de42a498b8d012e663ce2909c98d006e0244876887310d64a7c2a8885b0c323d2443b88ef24265dfc02a93b92e7a40d4835832f2ee15dfe7958f471e7205e402b8d35065e5cf29b5d06927723d12876c31d006e35246a28f0921da3f2a381c03705520244439886b253e15449a6885b0c323d240a185230e06132cbd3977f0fee180402680d3006e0244439890310d621dc477929f0aa2216c30d86210c322634b86805526d65cf2b86c0371a023414b868f2aaeff132c7a4977f0cfe1f5479587bd16715e9e0a182a9269a5e9c90986012c114dae2bc95810b5603cc9b552138d8200dc048887310d64a7c2a8885b0c323d2443b91b12156484abd3c14305524d3401b809110e621ac94f855110b618647a4887723621c3c38b92132eff0154bbf973ca4273d1479597c11e8d1c0e01b809110e621ac94f855110b618647a4804d01a6240c43b88ef0c3618844c68523063a35246a28fb91e125e8c02a973d0192484c0b885530f7a1c0c3fb977fa24e16a2bbbcb8704895aae30c8af92d561a1c57e577182f234d2b86c1792a4d4d3601b82a9012221dc8d8898d02860cf49a68f150a2a4954acbc669006e1bd4b869596aa53136cbc2534d931a0cf46b18d67006e5e4c80293b90a261c3c7fd934b8bea3d062658534970f0c9cbb8434f806e5e741a295c10c32008424c8b871212049443693828287050c737814305520d3c79f8f4120e6148490bc2eb242d3d0601b831d1fa2263442d8619012221cc435834f1e7e199c7a082d1120621bc6e08dc5037a4904b0c905e9e930acc6a74f41812221cc435887710ba3ffc6e08dc5052e0a54004820726763c1c03a8f8d04ce04acbce9087075a40e203cd77f00f10d3e18e8fd1006e0244439886b10ee23bc94f855110b618644c68fff1b82) (ReplayFast.packedGroup 6 0x341c23496bb062e09544ee8345082e10f493996ce9a7704740758fd7162311a48cf411d823a34ec5889211194640e2908c18f0082120c0bd917f0aa24842918c93d0d6d42be0a996ce9b1b0a847fe4b119a76047401b84831b1a40e47dc8b1102e245fc9c0808f10de21c4854890b123a4a5ca1690351b2710a409e4b119b1e364c857827f162142be0a58041010242bcb5b4d8d9b1a3f440ca814b08d20804857827f1aad42be0a580412b9649c26c6cd8d031e42bc8d0c27f1ad942be020829d1ada0d14ae080211fcf054c07e4d8d853a06540a584691b1a07dc100827f033a17acaa6891b2152507c94b92909b1b052c23496bb03ee0c4437a819d05a25f3a69dc11d1a763cac1508f1504fe5e7430c96e09a77047414e8f091e560a8478a83452461246648c849883ab0204940831a823b00dc08e8d3b2072395c7958d8d1b22141c0ea8f49a702023c9e48871042e5be269dc11d1a76328c7378d5702f64e049e4861904ce5e7269dc11d006e120c70a82a11e2a05ec9c0808f22fe1864439855110d63d2263bcd3b195d07562838037201214a40ddc1cb03aa51b208ec29d006e047481c8e571f72364c6c78f2b1b1a36442838b11041e5be44388901011e05c463b86f50376099c9f28fe68377126430c804d215e090c10581ba98ef00dc2838d8d1b22083cb7c8871011e05c4480804d00aa50b4bee891f0042520a588c2a11fd906ee939845f0635050e2de88d8823b0a7401b811d041e0d140a18f091fa238ec6a48d450a0e5be44388901011e12640b8861918ed050e1a2829d01d600dc0ca963f08d2105cbe881430f9606ec3d08e151a0e31dc35095bb06360c5c06582772d5906ee0dd8e6f251621a448084970aa22c420ddc195068a00dc0dd861909322424481886d123e55348d0928b806e0d3c1338c30837701340dd4143841e0a7401b8e771bb237748388f4318ee141c30c94212df1047614e803713ba047424c938111fe242448190a910da247c0a18fd103f638ea148d42d0dea0a420a1c90910da23fc8548171053a00dc23481432f2e39ba08ec11d1ad9050e0ca846902853e969c185072a9a02a409285eb2f2904766ab8e470c3211a40ca829d006e3e940478871123a5534a1686f50d6e1eac3e5811d042e4f248d0c5ed1cf53e967238fa521730a847224fa58a0e1864150829d016200dc2418d67067a5be49858901200a125c2e0c66f0b82236a723c0eb1a670a8480149dd85423c52342c6f50e1256947a2462185423e92148cc31284e49120fdc0551862141ca1680ab04ce42e20a1c903123e23fc24185072a9a050c2de829111b1050e481891f2a9a17ac28388ff215202b40ce91a0823b00dc0478871123a04747238e430bda553208ec037011e21d486b887310d621bc85493c92706050c1338125033a0c4c0fd82d10bd60474922414380aa537c03b82d104ce0c4a075c68501d6050c0ae94d3006e27743108179012a21cc4818497118e5fc4942462181d6050c0ae95d105a21884a1c97f11fd9277634280eb02860574ae882e705a21454a698621006e02344ee8179012a21dc439885d1206231c9ea804100ba19fc1668d691aca504c4d293e304065d5a4eecd931b1e4f44a1c8fec8d0b050c0ae80eb063a148cbf889dc81d7534c0a1815d0c4200dc34280eb2b9a34cc9458179012a21dc437887310ba240c24c849725824f3c48590a926c54f3ea6991f11f094b06a698d332f154a2e8f88f749a67050c0ae80eb0f6309fc6f240eb8d0a534c310867f006e124c3d88179012a21cc4818499092e231caa29285006e534c04a887312061264be988c710de050c0ae898d01d63fea4c6c50b0a2217d4a7e40eb8082123403184cd2bba020cb388ab90c8603aa3d8c98d1fd91a16a698621063a3c2434287b123e23d5a3d8c31d02860574ae68fcb0a1609fc6a28d490c423ee4a698037090619a4699809510ee21bc439885d11de42a448588d91206546caa884970a8a4a2c16882db1fb21c3c18c84490f6212643ab92c129111ec63d883af07d14a2e14b97712935492e0ce8c7a9a6706147dc46859f7200dcb889535093105763108143063a00dca6986852cb6017469990391fa205e404a88731122240c24c97031b86371c021827f279e4f4c925812527ae5c94267815d0cb64a2c0a4926127bd34ce0a186852cb6534c01b898d2cfe379c6f18d3320091a16a698621028600dc3429597207205e404a887710de21cc42e90a91216240c24c84971e7e19a41e7940f20bd565e34294d3006e024443a887121ae2474bcc8037012221c448e86212cc23caa342c31d0d0a3f429d6c041010a4eb404446858d0a534e31097dea6d706fc4ba512b8c965c8209ed51b2aa2507c858825112d644ac09e53638cd20f3a944c43b0ddd42be24c84970c32154499f4d01ad7240e25f6c2e51a0118865f6867f028642bc31082a904fe4d8c9e784d72f012fb633f8143215e0acc31082a904fe4d8c944965b006e216cb3f96ab17da41a2857c2a910b6050c31090af0a2a00dc15497d3012221dc8d895972687135c29c50af855242bcbb049dd9fa257444ee8fa6a15f050c310965b055200dc4c6967f20092fb637a93428c430aa40a190af008609fc159936b2bc6216c30c92330486080cb179213006e0244437890b215221dc42e885b0c42))))) (q (q (q (ReplayFast.packedGroup 6 0x3d5a493c0c51f1a34a414e8c710e023d5c0bd94752702249c43786190a1642a44b44701818a34f47c640c5aa5e42e46518f5718e2031414e84692b7a0a847b140c599463d5c6948507006e38ac38089270a5205c446a85c708d203128b3c0b122cd17060588fa50e2a1c24389919f0dea466ca16891d006e240424b952f006e21c40478507090617047cb519f9df63cfc7a295af1e8d466ea978f8ca2cf54bc77d5101a81e3e1285cc2a51ee91c067158d290e013e9605880eb2a5e3e527a4c2a520712ece5d9821917a53d0628185289b67533c12f837e92df0da48804927806e3d22062c0c5092d1c0601b959912391a162818529069f140c01b891d1236247c438890110d64bdc99b8499092e5d4c3ab85530cd5031602a88ff1212240c854886d123e3e92058c03701620314342834f265e1c0438a84f500824a7c2a881531bca135c13f82832d2245e457784ed00360aec35a963102051c0663880370e02024494f887710de21cc42e90a91216240c24c896f1b8a3f44a07905f0a16546caa883cf2bca1824493496f806e0244438891d1b225984a078fca8e0325bc94f434f816200dc9978685018a02c40698037069e1c5427a85710122466c43786730a2617d457990d51cd115c638a84f518e200dc24197b7238601544378873253e42a4485886b22ce30c41c7857112d20adc2fa8af31f9636cc7fd855302f604ac3804af38a1e3d024b4c71509ea4c54985934b233d15c638a8603219e5824289919e869f1a1405880d3006e0244438891d069e39bcb3097e31c750d3e06980b1018a1a141a78037012221cc435886f121642a494f8c7101d6120cbdb805506c230c48b3838f1b8a417c2a9946b1fa204ac0bd8579262e15c415b8fff0e0309a4102931f217242b22b8caf315f215c4380896912550d3e01b809110e6240c24c886b10de42a494f8c7109061bd438492c320e639bc6e2850d2f465edc02a8c310aa60d3c1358269042604ac2668854a33f4c5c834519b8a8639e28b3c03718620e3c28595512b26507c8588777021a093c217974906c544061b382faa1730b5c7db4361806e5db41b049278ce243021a7c38f00aa4914054824d069d226e3ae87d28d8b44040b44361a53e00dc048887310d621bc854850723364b0c24197b7186234ec922838f06c204dc44d89690bda16e437f86c511b11a1606289270d0a341627a8db0924f02c494f80c50d0a00dc048886f10e6240c24c86190e2a13d469e8f090aa605ec435890b1c2a31c406984830a2217d429a84cb1e72015c93280750256341415b89271e29341668286b926161994b0c8f448d0b34140628c71016203ac01b8f3f01224a7c439887510e2240c86b891d093218643ab868528d63c240bd8553288646cc2f78505195e1eac35b82b705763c54795861f1fde1ecc48989670dfd252e0bd81851e05249e98f88571296249c85c511f832a43262348200a1734f0c078824f1b5225aa7f7c5ed0f7232ba723c89f026d37762fc966299f7263c281969d26b21b0cba945b3ac3616ca592c1b906fd2a8e67c8cfb0e89042615d957c818b02c40758037018a010408481531bba41c426b8de50106014c03190670a16391c7eb809115462bbc437830921522c940e680a89c8f180c29e870f06160c1483e82db178d37760758d912d0a419a6c9c14b2fc253d26c8c037012221cc481849910de242c854929f1b264b0a6a7d0a91216364a2a1c66f2a4d04260758f42818b02c40758037090603141078dd91bba3d0c73b97b7238601544378873253e21ac4818c3109320e3c3ab948510aa42b408482d305ae421a062c0b101a603ac01b84831bb237747a190031cee5edc8e18055024a21bc439929f215221ac4818551186212641c78269042621542a181091a7641c40628137099a142c2fa966520cd03162a180c5112d34ee8e180372eda55c2699c5f50a1e459a266d5ab1f6d0d3e085842f223d096e16892da81630a9405841d58082052c0ea411d8f721752058c29d006e047412d834f1a661c5427a8f2b0162395c0bd9381011e1864437930b262a42a481e9691099a501c81a40b19b220a7405884f5006e05ec9c093c90c32085c98597e7207934ce1a780eb20750d3e14e825b1a66047438a834f1a6f05ec9c08619262a5b62699c34f053a03ac24982a1200609fc69b434f84b6047414e803709060d3c27a80b11a6605ec8bf9381011e154430c930b161a42e401b93c9042e359cbc990049a67096c14e8037090638540bd917f2702023c2a8861910e621ac1508d4f1e290d3e12d80eb1cee3d0c1a7826702f64f221a7c0eb069e4f249c082170c325e74801434f853a03ac0b8834f1a652c460c380fc84b7096c588825b1f712c4608e80eb1a7a40ea4eec2a11fdd096e08e80eb13ba096c13f827b1a7606545884d3ba342096a588c29d029611a40fb82011c8e1c5427a83170886432417d85390ce64c2c26688d70bb61baa12dc29d04b60654588425b80820a746a38d4b1fae1c5418a831b08b6119496381411ada0dfc12d95c09623052c23496bb011214cc10049dd93ba05c40ca8e3b1e124f249c082670c32085cbce8fa693bb047469d89dd09ea0a7401b919f04ce2c4471d8c3110d2219c48090a90932186498593171fb1467e38a829d2d7638ec1a78d6c93bb1c5414e8f091a06) (q (ReplayFast.packedGroup 6 0x394c3de82a72f6a06f49178955017a0eac86d921aa91317bcb4d41c1a91208440e09493a1c60ae49f641c19ffe371c0e0548984224fd497690df2d4a13947c6904b1cde4ca4937c8ff121649bc0c881bd276a48ba9b3d367092d08461088ee1042212a49fa975e9c0321bc4398d57921623644358903283508461088d570a123804758543f923a246c48f88d91202524a912c1bd287d355e10886112a5e3d5a108d3f50422355c9128e02a8a74aac9c9c0d127254896750918380ae14248c14d5784223ac2644c91f131d0846108850927ea48946ab8e5f1912329471594278bde56da652c6f91ced322615b80510c764c7427c96970aa205ec6529577131e322448e93010bde24c435e938f8f561752652c63b056e0144b4b84f90dea3294a275225a7ea38ec01592251fae49ce154967ea44b08447e08d4b1a8e014427c944f0dea42cc4ca4e01aa663a82108c21127ea391475f8fa7289a3d8a108ce0104224894939928b9ada3ac2939d2251d6200bc2848091233a21dc437885d1216170cb4e522580ae14246ab8ea12307514c9bf4d578a1251da2e1c6c91b7508467e88ee11f1a38040bd802f00ae1214096947510ee21bc439885d10d6224403982110182355c2e19362a2ff21c4a3a4e01a1863804a44500b8f9611ac6f7919f10a60b8c1d282889c034fd47018509006a528a6a1d3f51c05334e1d5816e999f17cca4f41c18382412c310967d199e23247e94ccf999e334c27e82bd014206440b890391f1a00f4096833326522414449855901d1334e01e8f8f025a05dc2ac9329120a224c47e80e90322460a667d3f51ce2232627e82bd118b027c42cc013163d188682581c1244a38043108ee090af151c42b900a8c4f40e475780d32516350c43388ff19a6333c271c03d092e154c24c861f0c4e081433780570a12121403a8077026604ac1348859118a138c9b185b72edd216624b85530cde015c2848485121e2164a0d885711920b644434d43a516436c9b183ab037a599ca17462181a64e3c8768d4318e218848bf8171285d45fe284866f24e62434ac9864d1b52015c01e8485012a4c7c4378873021e236448185b72182125a876cc7100ae034c01e8509090a51d40bd886f10e64e048bf890b10d6240c313861f0aa6564c03a80770eea43b29c7c057007a14242428fd31b923734a3a817b270245fc43788730c4e187c2a9886b120601d403b90edaea604ac109866d11162152700c03d27ea38e4700817b21da0a8404a887710ba4d8c1d59596a1db4fd47008e3902f640e49e9887710ba0aac8769362a4df15b46d45225a09648949378f551d5e18848f8526fa4de500c74f526fa89a3e32912d3f51c020a84be550c3a7ea39ba2e1c3ab2ae5087e1998ab32bd22a7a0e0c21f284e07042e195532a69170e075967d1d790706a13821f0a1255c49c793f524de0a8c9fa8e030a2a189401e80d30cce142424293f5040a170c24d855103820b4429f80bd0036004c03390c32c1e05c407f922502aa4982861c667090a430aacbc0c92df555c6a13821f2cfa14249fa938f0c4a00f433384851c020abc048887710de21cc8d8974d12061a542df849aa18721dc43791b121865d32a13c21f284e412aaa9c4f72bed509e28a85f5037a50bc91785e7031e4822959c7b71a6d087e959821f2912509c7d35489a7ea38ea10fd3f5043e5224722954ba8063d8aa9ac0eb1d7d522628493f529124e3c937c4f70c4a00f428a82a30cce49bcb7686f523de39eaa44d48901d63a82a93c7b52fb55226284938f0c4a4fd415197ed1c05087e7ff94890a12087c9c7c8c711fe242cac982a3118e241c8d88625271e50e210fc625007a199c9fa8c9d05464aa496289070dea1bdc28f9423043e39d423894a921dd4ace7e0904b2566145427b93cb29fb0ae40c896c6a9eb4fd472f52b39ef63fd428a93f52566513476852b39bfa0abc959887710ba06f405e82d11b75537e1c8826ea9a71ef42ea54cf918e24144498625055a5d52a44d3f51ec238a4a13c625118e241c47f9439054646c4485938f2bbd50863b48354a7c70aa4049817127bf0324a085169808a13548b453d7891601148e553d589aa45e29e9c0352a954f4602284d525494f3e2f9852ca7931864aa953c39da20abc7fa4d3593fe086450548f191e234d29b1c2052d7d4d6615882af1fd54d361998220916305fc19988b101294cde44797b2a65f0ae4b7f52c785720c52960c51f28454a7e01e96ee963b124427384ef0d762c7435c52978086493a948c5ef1d614a2e14f9038a4e700dc24188711202236cbfa8094a4e30a841528fec97d7069c5f55211854235aa8cfc2bb233d184630896caa36703240814def85761c4c6f751a182de05a40c583baa33f1c4c9a65167867a556a6c6c2a91b190fd61fa816ca2372e3c5d087ff1745440639a911a8cfb1cc433e470185521c021b0c345009a0d8285cc05526fd3e9602992129a6f11341f449dd899634ccac081bf272d25a62b89346924f103c0814701854a27722e0c50d28d915c613e827706fd0d8624c84970c321544b8f40c581623e948b380c523e200dc04888731206126430c8c7101d60d847c684f50ae25fac26b85432ce23e5a1b0c3611b224404bf540c5a2ce17047d280b101890fce1f9816e818b54bc062829d1f1a249c71587011a6e) (ReplayFast.packedGroup 6 0x1ef45a94e53864e0cb4a144e01865248ba6fec2eb0a4219cc38486ec9b170dc41b7836506e65f926b0c033232d344e195832d091a4b4a64dc48d06560cb402092d28a4f06740b744ff81fe0e6408240a78382149c05384ff1db21be433393f51a26474cadf8e5489ff01a429395830cfe1b0427f8c9a9abb06748da4c9bab7e06f463d8c9b24821ce495d40a78382417c05390c29aaf03241db96fa814f029c7704cd582fa534a64dc51b091a06f463d8c9b09e1029e03493f52b06029c825452783824fd466a85050df2149c6ab8e27284e37fa6abc5270382335476c8d13805617bca8b95a899ab070482f852780d2560c2934cc581c60034a0948578c261972313c76d0e89149e9fa85270c4e215c6fe8e25237221c448e967290af4fd40758e028c4f189c7bd86270a4e1be428294271da1189e29393f5014e22547504527a7ea39bc770904b27ea029a0edc3bf03b50d3e30c80d511950706313821127ea38ec10881c101a60d3c66288570a8a0a947dc85271fae13e4986863b1ad9149e0698545053a00ac37c96730a4e265448f8fa702e221ac3104cc584223ac21a7c2110382034c28488571d6215147e08d491a8a05747eb834f0d0a14aca5085eb0dea3f6cb9d829d1ada0a947dc834502121f2c23586390c66106488a884e8a8b00ac02b8509090a4534048919d10de21cc485886b2d3a36a403a86c3021a0e3c46c81370a8a5c5c44b4cc1a5f6537242bcfd10423189c108464d831a026a108c8570422070428493f50c9a350c6608e7702f6510c27c891d261a21c431d808f006a3912660d673123a21c4462c2a92c05215e10893f50c9a350c3088e5e8c9b0844861428d851a5764321824289c7199c66042118c4e142427194770421149e157967e8423231427180570382034c284821109f24c3431d8ebf005e510c48e891b123e242c4358da900ea04ac42b421189c608440e085092886247448d8931231e242cb4e87750c9a3b9c66b92910a4e56fc76645278df2199c0be87bd0a4e174434785d5055a16d42db87572cf5330637c950a99730a7c96d48c589c6084428494771da1222631d84f92619138e0e095bf09c518860158345009a015c932807504ce04948fe95c089c7070481c86211dc2034c152959f10ee21746ae82a52b3e21cc435886f121621dc42e802b00ae142424284e31b5212bc9328075040a36ec3bb864f04d604ac42a82d90a8e3eda310d039041e3b84271c66f00ae142401582a52b3e21dc437887310ba242c4358d8b2b2601d43ba864f0256421c16c83ad052d08460e084e304220d86023932e8423138c33781c10a120d84310867f0062015c24294431d9e247448d891f040a2404008890b10d60c94108969c8c4319bc31086110cde14242429443123a246c48f918f11b621ac480890b2d3a1dd4337850923e616fc46297b5054632e4a0d4621841e00c42848ecf28861be448e95d31202099cbfc849886c3138c33784930382142424293f506c21884053888928ea31c4876886f10e635846ab462199aa188475e43618566015c770947522fa0d140188499092e0d8430c855102e25cf492c94d6911312147718dc91b9a3804a3a44e389c6189eb3e81c089c7070444486270c2219bc28484e319823314729944289c7034c689867f0cde1424a218ecf123a246c48f829f11862404485886b2d825a743ba84e28c4f19bc02b8509090a40e43138f49030a567ca34886f10e6242c46c886b1206564c3ba941a8c4f189c75e488991121844107866f0a12344c33f8ecf8062015c2429443123a246c48f8901121621ac8f984992d3a5a7c03b85570eea04ccba99485292d344e33785091a263b3c6608cc51ca659ca689c66f0a121214a21891d1236247c8c7890111b621ac8f985bf2a6a2312577c5bf2f69231666f8ce32ea5222633780570a12121481c8ee1030a51a4a6b886f10e6242c43589032b2608463ba9752838322247ab82111112070404c90e315de23147e14aef84222bbc5f4c19111f92bbe10888890382486c7d3809915de0a7c5f44aef842222240e0921b1f4e0264577833317d323147dd4aef8422486c04c90e309524fd426c8bd30ab20d543b78be881330ae428f88fd01324f2a0e0c1c111120844577929f29263f02577d21b11123e9a45ac8b50441222690d81c104224fd44448aef27ea344c73b88c589fa2312689c2bd1ced2bbe6898aef23063e549928f7a95df12a424984d928063e5427e82bd01422bbc14f949e9a27552c80193251fe9343e15c90e291134fd410881c12436343c4448e5f21c60ae468948898df2199c2428057131e55c448e891b123e3d8c6928d2911864d4c485886b005e081415194e52d3a36a403a80112a161e6c326854502562224311872a9a1f4fd46874857890a081442b80109ca7247448d9573123d344e9fa93ed0a3e394c47e45278df217bc3de978f0a4d343ea448d0f253e387a687c6f90cce14244c7929f123a246c48f8d0f1a2655ce480886b2ea5522637c8509291155c602b898f24764dfa937c47110a5486e10893f525da437cb5284e5243638ec7e0926f2e7d54d615397b4a4370844b5282b525da43ac25493f5243613647ca8aef054e527e0c88f74a437084486f84e52d4a4bb487581c127ea460c6528e770a1217bc293891d12024ca4729c66f0322))) (q (ReplayFast.packedGroup 6 0x2afc3cf81910fad5296803847508d61184b19883b1f4e24f42f78b1716aa2c1c5a894978f32264ca63415d8bee213c23a846b1f4e05747f65489a90a3afc7f29489200e1c3456286690bb206447f687bd054e4e843495489a90a3afc2ec833d0f6a17b4296891d1262463c2e884e10d260a7405082a703223fb2a42d485200652247fa82a9012621bc438891d292e3feca528fff0a3a176429585290dfa17ac80395a70fce471478a54a59fca0cf4a4fc4d12ce1525e80194891fea3f94a4b8fff0e1e59e2a4bc5d90a5614a437e85eb2a5552260758fe4a90b52147f294890576024c4378fe50e1219cc28e833d27964a3c78a90d51ff55226a428673067a269496c54859fca1c24339833d1ad2359414e930b295e1d9493887c5240e4b62953c5ff254d43ce246801f09163feca338ff51e2a43cc2fc95a6a1e70cf443788ff29ae4ca475f90f31ec5176619e85d91e2a141c7ff850d200a5214b388fe48a4b17ec29254858bb23c542858ffb0a0e132c7ff45d9a91201a4a4285d91ffe1414802936905de560c7fa45d9a9120cf426591b52a0a1764ab054899ff6142480285031ffe52243878fe4a9133fec2818fff0bea140c7ff8501067a14eaa42c50118e63fec28185091ffe4014383833d24a918562fa92ba84bb097430a865ea903024c43b88752362435c957d2af0d2951fe408970e84e30cdca3f8270a86f0e1406e833aa8231dd43049480a7db36bc37753d7809a0d14123534d8ff22caa30bc6750c2d4cbe2cd951ea5f75c2c43e52f78c625a82969c0bb088602e2859d2d321663ac2969c17702f63a82961c04304860e5cb7e92752e1106b628d81aca57713dcb2f51eb8a3a47aa94bc04929494a4601a92c2a437529cb4e521190e20aa404981712821342e014804f1a1547f6034851b097d2c460208327065a2c428e5d0a51b7546ee2839244a1a301048685183a1da00a28bed3f50189453615b8644a1db0ca41968d08a10f1474906500983124de2729c28b1ca53af6193832d008e582a729c32b064e01341224dbf89fa43ca6ded45b280d321e018803b190d36de195832d091a57ea6cbc87710ba35949ab8de29623052c5884d8b807e13f48fc441786520c9c15c84169ab713ec6a34d0b8296394a65bc37106ca32dc68582b70515351e0c492049a170cac193863b048932661b883650656326220bc469082d34260d5816e99f30ca419681a70316059a67ac94f11a533b626d95f2999717bc01d95330ab2136ca7b4ca78a0654ca64cc327051608fa5bbd0a52de12db65b681cf038e2e3a5b6cb7703962db2581cb0316260f245954c9589aa232a646c3c929c922d63a0873306560c9c15a80492d4a18fc12340b1916a1a52014cd7b1c02351c058802883771894599415d8bde3af2014c0291a05025e245804b239500a60ae802900b606ec04b429188d61f5a0ddc50706520cb465581710126460c437415d812e0a740ae82a9194e3eec908415d8a0e00ac80482910a5206ec95040298052025c65581711b160ca419685272c4d00a604b815d10de32ac0b8808f012600a401a829d1a263eec6ad415da152141c194832d22fa025ca0780530a4636dc9eb815d1b2d025e3a0873319b2421c04b803f1a262f54646805300b64f5c8e58db71ab6191cb6f8d96991b141c6654bd5856a3eea04bccd91956421c283832b065a06340c88ccb00a6016c02a8c99190e329c649848d004e012c0248097192a2f546464ccba152332a674c20500724d3265ac91b2b5102c68a68d7b1a8e38048768cd9016232ac0698329065a066c0b782bb02e646e443a88ab10e2247443790a9196a19cc384851d26a246e4438891d19d233d444a96cb1902503c67c4ce98e861ccc069856b0a3a46e443790a906ca0dcc28380ad283e0b4437785dd0fce176c674940f22aa057c2d64ce9a37221c448e887521ae22ac0b98dbf0bde32bca13881503c132d66748507015a507c65a82db1b7933a619483271a1217bc2828ccf03c2342c22487cb083132d63a083710a0e02a4029940499370a942a14c7f856e3eea551d43710dd02c60588aa318fe32046748cb5193633e42819443123a21c4b01829d05423eec6764c7f98fe141cb30817b123a246c43890a9011e0004665d0ed015132de19583270c76091a63fc507065231fc65b8cc72cc24f5c48d8053215246ea551c3291546141c0628c7f196e598464d891b199642a402d91bba49602a2551c7410e7a1ccc3a18c8119d232d402086111a262a8a058c0b123fa141c194945728ee46ea8feccf5196a122c27c94770a0a4e2468440b1a3fa33a40588cb4a3fb0ca465194572377492c65b514d9c02351c6bd82bd2a0e45348fe91bb057a541c44a91fca3770ca4196921b2376011c6749457033a059a90dc329065a0634674852728ad47f664085072a66321c8cbc047031a46ea8a6d507229a33d464a90ed28ad45368a685071a054536025848b2396014ca838329065a453464096611236460e854917d8a4e02a28a6c37106e6541c025848b239601bc02984fd229a510c48f886b26fe4f9c674514da1864a74876c19d06520cb40b750c3a152421e48d966097ab19fc3a08733064e083c19982ad0c4a191c5ea42918056141c437887310e242a4435891d05213eee13f92969e9321c4480886d25ed3b3e28194769d7b) (q (ReplayFast.packedGroup 6 0x5726aa895af8ada4b9a361c6c32b2543ce281803100ae3d04879891d1236247c480890b10d6125ca6e80770aa604341c7966b0add566e0628eccab3319cc17580bd0bb61bba083c05b0a16041aab9c515219d489ea3a817b244d55862e28494aa9740b40758ecc9e2b08b478a425384a6009aa9ac789158d54ae3a5878488631b2c40084310f0a264c3f055258cd2572242bc25b0ddd0cf628b9583098e0cf40368857259d512627a96a6a1a71dbc123485f86460c9442f48f78a42434a141c5ef2892510a13dc15925920a0c13d88f7036a06bc08f8e3123c123de96481592ece07fc940845f010623dc8f0551f881a1f52957c931231e4abaa8bc71729ed47b6463950b120a13848f6550b807a5fcaa82cc67063123464689650aa07264c97154fb84320262a7bc5fb25754eee24593baa85713dc6d8526ba8f25c6c0df95f128552f5e9d5938117ae49aaa78d41f28b63d02a6dcc7b288a483aa69c673299314749a854b38dde1bac130865ea9072404a4154a7887211e2a52c1811ac1526e2fc97e8a66f13cc8b6c4d12ab5443e99b95a8a21b015c8794d4f85464af229ac5110a692f5e6a7886e97a3022404280610291262e4c58bd107c60f746164bd193162f941f08bd093170f5c1ed83d317ad1efe3cb898b0f7d442e126910a9e2b0e5cb184c27a0fe5fbc82b445984aa3c5222ac327072e0dfa1abc45906ae11521e6c3df079a309a276c4ed0f513ae63a78c6ba2da4b8a624d10f221930a61e083d907a230a2622cc47188a31ac6244701a0761c041518eb8810f01142648063010d52663128098988f1f6c6234ebf900a3afa65bc051196d08460e28210963b122c58e54898f1a5e1a9a9c2b3296506b69e081aca59706349654633890a4d4a30bc6330c2d105e0cb8416a7f303249fc48b5a1d622d2a1bc75b286d04263898108a90b017cb795471872258e26a0c0291a81372e8c18dcaa4fb142c93e544f89f2513aa2ed6090dba1782a16c4c7029e15946ee53cb837a47aa956c04f029e1594956413da152242c09e534f899e45e2998c19d28f14c66283805528ba14a297bc05b0fce1474083c6ef0dd60b443258106a5eb0bb4a6480b2a5bb1214ba64b898a3a2e22297c871123a14ba968d6a12b6613949684617841a195c30b523b8a5648ec9c1419383264bb2942c91d0b7656a2939d36900d24d3a8b3c03110d6240c97a8c30a26b00acbb650f38a0651c2878d15b05e135960278d649acf13cc6b3500b85525eba803c045266140163da87bd207d400e00a92dc9ff7569c4374ff589ca526cacd95509fdb4a040ff4fe58dc611143fa4fa7802a006c0424f63886e110c0ff4c6d98d63114625cc6b18d9311e6258c4518d6311a625c80110121fec6254c6d902a31b2635c81b100a31aa623c8010ff2311a635c81118d53c56221811e9d7f1fe44018c409c8b0c0c1ce975a9acb13446b24d698332568a6b3c4d12bd535962b2925a8dcb1b9413088568c17182c98c4d6382e644d48dc48df8c3255b206bc02d01ad216602291ad09421dac307c60f0c811c7e28e86f30dda1f9c38f45558c1a4bfa2a5c67709da018cb3692f70a9612f219ec48b09e10cc6246968282bb429414d40a1a152246caf940998aaa3fd404c8fff09a2459a04cc0991d7e0284722815d200a0cc478a833d123a21c495085d982e223f219ec15d200a026475f80a11c8a0cc478a851f005649cc80185d9067a14a429594a11fca17ac37a900720164f2a198c02b24e6400c33785d905b64c5c844887f215249c4435891b1fca30c4a508267233e401a050c5551fea135419e85551fea011425091ad01323afc6b48d650aca3d8ca7180a106624c049a845558aaa3ffc04c8ebf006e0574802866f0bb20cf46b18d672a5e3d8ca358fa728e621bc439886b1206556c26584d71ff65d4c722455581323afc01b85d92a5e3d8ca3594a31f4d076e43e890d123a076a19ac6a50a710cc6438891d10de242c854815d200a147c28885171e2a3ffc7fd81db885250b2050c6190ed63d8c04c8ebf29c621c448e8877236221bc0ae9005067a400c32086670c1a556c9678fff1ff61be4ad4848529325d3204cc099067a064405082b91fc9026619e95f71fda076c78a88591fda076c78a851f02ba0cf404f8099163e06f491780672dce02f20edc33d290a2404878809f053a0274461807b03b63d8c0c1815d200a17646b18d6705b619bc14a8297000a00240068209040e0eac1d783ad015622040c4816f11563e9c00d92851c8a43ccb51812d033e0cd419880e311be155439552859ec64a14071812529f54a162a8928525aa3fd2a42c15d200a176443e82db280e549405541db833a3d8c0c1815d200a176419e8d631ace0b6c33780ad10fa220403d88c3120222ac0d58fa72d86401c878809f053a0a5c14a83af075a0014004800d040e076c097812711be17dc4cc87df0daa1bd495d8fff0df23f9415e900283b7076c07050f3825a076cb5150f19ec6012ca78415d82ba3f948788ebf02f6536c7d350f182e20cf487880a11ec60ae40c18fec82bb3f94a428ebf02ba3ffc30ac70f0c290576a428ebf1fca147419e815d200619cc9f9801909e105767f294851d7e522437a86fd200e1f9c28e867f02ba0cf42fb94a510a21d74a5385ef1f4e43cc3cf87d7032e540aa53c33d136a) (ReplayFast.packedGroup 6 0x59144a086be9d3709fc74d562d88da449ab15c3990ec6054c1a9877904ae100c1938e9b224e1174b7e55ef84ae101420385a315ad576627b80a2ab6b1894812523b8a0e48eaad1c2ef202d2e6e202840715ad2d065a08b9aa9533f045c3c1731ef52b2e13c967080fb2b2c193839904ae101c1f78405080601f45bf829302d610e408f85e096ab2d54566842b162d2d565a98b51162e2d543a487f90f7d2b2e12b83ef080a31442d18acb02a601f412b840708061adc1cc8b871f4e1cb418783531d37010c91980849597095c202873187de595c12b839902be03de1f7959680fb095c2018399159611a403e8345041658b40af407d84ae100c56584052b4611a403e873101ee3a6a398c25707322b2c23483ef0e62565c0af53bf86fa52a2398c07d06ea0df41cc832724ea02140a9837507320df419392751596095c2018405080e1adc183870900fa0fbc1a984cf0e62196c132802102d94dd60bd8f549597095c2038403080a0e6456586b706ea3e9c56bcad72c5d2b2e5658257080610141cc807d07de403c07c934702be07ac0b34acb84ae100c20283750732101c35b95a300fa19fc1f783bd02b211fc8c587f702a64dd4b3883530e8e42cc216cac9156a2b2c21687bea6eb010c74dc09921662ab45608217155d2e9e75581771d352df627384ef0d79153614985e684670604a71937501d101f612b840708061adc187854d00fa08cc143454d84ae101c20186b706ea0e641878fa7174e403c3b780f904f2057c2ce9251277e2df42a6856aa77f0a4c35b86bd0a6e19ccada4ba784ae100c2028399080e1adc1ba830f1f4e2e9cb174fa783ea211c23f4ba784ae101c20186b7061e0dd41cc8ba708fe211c56b4ba784ae101c0fa8ad697372e9c5ca85c517352df6273825284af0e645be825706ea59ec23b4c5588560ec2219c4332c552ebe27595ee9747468c29a48ed91da2e8c5cf4b939726203c5cb4b3d845a0a12571c803277d23b640787fd175d095e571843916fe2df412b88ed02d607bc23e85f7234523b6571843916fe095c62a81ef01e62cf4af480432cd623b4aec8fa70b221792b35cb7d18aa07bc2fb847cabb308b404f4fa79f4e05ba9dfc78318b3264c3cc4c5584ae2b8c628c43902d52d065a085c70b9231525a0cc510b96316256bc17115ae2d028d1c4e50bcd2b8e1cc8b7d08ee2b8c5c342f385e24efc179425f886e097c5c34ba38ff22e8a8a0c06d0a325d02765d05722fa3baa5d5c80f17552e864068ba096fb450412b8ecb2bb201fcb3591a301e61db4af482b516fa59fe9a3816eacd74bb4b8d95e8abb33b2c12b8399167a5c6c0b581eb02bd2cf61cc8b3c9d97095caec967b03363b2aab3d3f51d1a45f47984ecb873259ec8a0815f00fe593c1a8876d0ec657a476582572cd6083c17f9566acf7095c0f581ef02d559c610582429b0b06146c24ecb84ae3b2c0f5817102d53b2e0b88ecb2bd24bb48594ecb82e23b2a076c0ed02d959b61269568aacf2ab455d8ab1158e0934a6f83910e9a559a805c50d0cce402ab35cb7d268e059ab31cf7503023b32b2dc1811ee558e6a708ed09d9703b47655141a28257a412b95d981da03cc0b653ada3c24eb28a0d1410eda0d2c1cc82572bb258e4b2bc1eb02d558fe0c08f7aac7357640af827f2bd73e9c0b655d983de057c13f90b724660ad40cd4de99bd212f428c8642a8771de43bd8848a0671ee4819903a97432eb440c8ba0a2830e641a880ed23463b2e12b816c9783122c5dfc6a10c7d2dfe3bd843b170d2df61cc83510e5a0c9cb2b81eb21de082caf54b7b886e1df41308b86967b07bc572c0f302bd2b8e396814f06a12b868d4815e91db03cc0cd47d9854e3b2a12bc399086a095cb1c911289c7172c2e48a6284c703147984257886a0eacb278399064e1f64b2d955f08ee598cb1f893d24120eec39a872f22021e9c0b2857106a2092c07b92b92cd6095c1318b890bee138c5a0964f0bee1fdc107832f15aa2b844768b970b8a2e7a476c5f7089221142d385930bc2139494b84a1062a0a7415b8ae3207623b47734ae38f7a552a570c5f715af172c2e48b3c95ab537c3a4914089c717dcb2784e316fe2f042e38bbe89c7593c2fb8399041e138c18a823b15c62b7456b8ae515c21d4434386cf127d138e18687130e2e4bb493f861915c62b5481d9039207a40d4a1d84e295ab2b545bd85c516f92b561f18ad484af59ac1cc843507764404b2d84772cc658fc0b2872f06a203dc95c83270e6a15c43d387392412557c3ec825704ca59b4186870d2bb249fab36c4eb0dde196a8a0d1410f0559ae1cc8435077644043978351064e596c23b87350ae21e9c39c893d0fb20bfc12f830724fe095c24584e72ccb1aec31f5663ac72468ab2fc2b10f7a5202b2dc1eb03de58fe87d963e816f10d41dd406780ce0b8c05b563f873210d41a896398e5e0eea476c3e511da024ab17cb41157e171455d4b4195922d042e38b52ac33406437c9012924b0e44492560b8d9224faafdc7bd030615645cc55eb87320d440af876d2c591f6610587d884af03dcb40425384ae094aab7c87310d621bc854956eabc7569c43355df82b21354044529580c6056494a46e38dc60bca373c5e90dc21b9c22285fb0fe957762cc8abeaba312ec25e860d04c61d1498d867b251d572e85495230151)))) (q (q (ReplayFast.packedGroup 6 0xbec81d4acd957a1c5c38a873d0e661f3c2628abd0e2a09c414e8329064e2b4c195830f08320aa4566432b8e821ccc1958327047e0904028863e95a713145698270898b2af4ad08099098a0a8c1384ad3855232ea566c2a7198513165cd8abc860f00ac8ed42fb8f9e1062138ce01172a35ec56687410e7a1ccc1b7836505f62af438a87170e6e1fd48aa82711f761904a5b8ddb1bd61c645fb8bfb17f21b3c4028bc9060e2f82138cabd1af61c546ed8271172a0b6c68142719af60c2c1868301157a0bec566873706de1cf438b87f50e2a01c4262820f05661ccc39e87d106ca45546c78271172513163a087330c8252dc262871996420262262c3650e6645546098c1d183e20146f542fba3062e54262871919fa327466882fb1abe1ede9ab90a5262d0bee6bd8b9523061c6467e84c519a2327401587b7159a0dc41b782fb05b62b9a3dbc50d056e372c33397ae8e3313145ca8d7b159a1cf4399836f06ca0ca419387150e2e1fd48aa8719173201445ce8cd915a632046588b9f06020c341598c930fa21edc16d8c1518120efc6074b9f972a35ec9278305061e0b6c5e28bcd100a2f2a569cd7b0e322e645698619172a2e7433386f521452e766bd8b9b8e2a376a5cccd7b098a367c0628cd88e330dc41b2836f159a13141b98d032fca33646cb91c2898b35ec3a0873306e20dcc38c809700de22d45cc84c511961c543204b999af622d48c18d5f230633f438c8b950a1a025c02993f68e33460c6cf8d7b0e321c546e1471997362e645668b950dea1c64aa98ddb1a4e199c31292c497372e646bd8acd17361c64ad0809897371c548758d5e973335ec38b8dc295a70144569830b2d2d2e565668de296f700ac5bd809097271cf43998329064e301460583c90fae3052138c329064e2e541c482711812303c6128c23077e1d3c5c9427187120ca41938b9918423034603824f078a1d541384b9986520c9c408947f207e0f146014b95976e2ee4a3f8bba9727093c1384b8b8ff21ff460b4b7ba4b249925a6c0432e092d26193832d21a12d1e2b595fa964318946cf4b17938220144de4adba14a54ea566cacd15792b4e0289704959b1c3c6bd4abda306370a556c27f2bbd2aae58783bf1641239601880550a0e1a2429594b12476575448d824d071e42a488580a9116e1cc6217810b10c91c9e02a8507012244d4ab793448c1f18dc9dd45c980aa550212bc5ed0be23efa07bc6ed0fe903b612b84050c1e1cc203ec25701ee01f42c38b9a80fb01f41cc814f2232083cb10825703d6071407b80ed080a0fbc20383bd0b922b245638ab5155a2af455587490ee20e44190811108561e1cb368979156221945bd824f158517263938b170b922c82393c727159a1724569472788561c9c5a4879711c92b663a4956891cb3154472897d15b22d445a98adb07221d243c34ad988561c9c56c8b4716920e445a0c80f0f11183e12b8405080e03dc5a0807d0c1e2d3411e823501092d561548ec4969b095c20283ef003605b25a1c48b092219125a0c59d15ad2b86247848b0ad51a6634c8b9f17422e7234cc699175a204c5d4469990322eaa307c07d0732054c88c41678d32183a07bc16704ae01f407b962082cf07d412b840507de0e640b3815f0b4657aa565c17b030244ba4a0c48b09ce1aec32348e385420262470d2752205228621b830708fd03e647094c481db095c1f7959700fa169c12b8399223203b407c815e911b10ec417847e885b19cc9f64233a9522e9a07cc23d2c421de41938bd108ba449a076d62d04ad01f6076859f01da03e48078257080610141f7839900fa11a40af827f268e05b203ec0ed201e083c07c855100fa095c201840507de101c1de8399024a1afc216815f0b32161c0e281eb08da0cbc119888d16422b4c5a4842b0e4f04440d188a3114224a4471856f0e4e3152446c5c916962b3457a8b43162e2d443a5868d08561ddc08883210f2e2d541d88b7f11ca092c479888d0c520e443048adb04b22d32119cac1155e2b245638abf0d1a203c7ce82331ddd10b612b8405080603b480786bf01f20fbc20383bd073222a45bf815902d610e423f87f721662b045578ac9158e1d2c346842c9153010c56546bf8092026a0efc4e5087210ec2f440ed81da059e07b825681db095c2028403080e58bc1cc86bf02be077caf78257080a101c0768439172622a4346868b02ce2d02454d5ef04ae101c59c41679f4e314c2e58ba481db0e6412b95ef01da077c35f815f15c22e6c0b3868d0d161ed4454845d08b640a2454c257080a100c1cc86bf02be2e5c57080ed2bde01f44548ec51d2e3e9c2ac8c52915310142018b9708d63a6c7614167880a100c5cb840702ce3b147538e970ab205dc5cc4167880a0fbc5c5801502cd1afe35f825683bf095c0ef86bf83ea2e6a0efc0ed2bde01f412b8403080a0fbc203844907320494197815f15c258ac5cb8eb31da63a8c4a0803b0ab205dc5ca80e90d7e22442f588a927b6077a5cbc03f013525067598ed31d4615640bb8b84846700cc11940ed84ae10141f78399128207d45cb80ed02bd2e5e12b8405128207d4af78b9702a62ae40bd81811e9958be57e8aaf0b962bc25cbc1531727095c20283ef07322e2c00a816c9717100c193845b1d360d4c39691e117a125065cd82568d7f2e645c58b971726) (q (ReplayFast.packedGroup 6 0x13466e8cd92cc217bc48e891b29e22404854890b033a125485895512a36032463d855105a215b4325810323fe0ee4a42823511c20dfa762c063099e4e6a3f7c7ef28611fae30c8ec51b5e1fac2fb884f1e2b10e42f34ec5a552241486b85590f561f2c76681830baa17ac2ba81bf0fd61792761c32d01a256ea6f5c1a52db532566f5817d19293af665d88d70dd53ae60bf8f7a99833b647018cc11da1098e1318f209d670dd432f915a8cc3197c33086130fe6147437749278206249cb0d4ea98c8a0adc31f4e9b85d22e225e8c04509aa2f4274cc6a9106e1f5262ec3a318b93a563ce875d104a1f4267dc0dd19f53a461ce830f231538c6137835d08ad38061c980d91d7137ae9878c9503063a526edc7a10fad370e1548f8e992b370c0bd8c949b874c3c7544275ae0e09d26cbc05f2e11361e1c991531b0d363e28f91c4822f0e7c21b8ba906fe045c2f44d878e9a1e1a6b5c10b084a21926afc2512c15356641d8baa86b704341ad4d3f907a452a693c6af24c510462088f149a430e7418484789a2307bc9004d0b873a0c2423b4d0388461142201c395080611da67ec38d08ae4524a954c6baa72024a391c39310060434b1e8897113e44144c2856f0e461e12496c74f100631aa2b9d39709850d8e3bb8363125a15ca05fd3bd017d33ee1c2963697f72fec3978baa8e6309343984ce1821656b2668c03d29b1330e1ca840308f118be40686872c8645144c089450ab218ba09fc13f01d932ee37582610ddd32c627c863b0d7132560bb817d1d31324e27c84a0990f097432f8491004d32060ce8eb11dc217bc98c940f1c05318e211824d07124e9a390c5f1023918ae31587210c5d31860ac860309ae318404481ab21c214f41388c6324ea401c0ac81ab18c6135c0ac8603200614f40d581ff03f20224870830f18c209c493a91f70316468423c873b0e5e2114af04be7808a496a5f1cbe317cd318e30181ff087614442f34c618efe38c262ec2551751316e62d8c5d102230f2621c77f0efa12ea600cc6118c620446214bff8e1252ba5fec0df06712b961cc8ae497cb1a7435684f097c72ff45f287f917c52ff640287ff17f92f9e6008be710222ffa493c92701fd31b627784e7058a319661286ba98ab19a4151869098a730941608b7c989f0b049eb4c338f821f1c9034c258f8a1f3490345d3920a435c48391b103061ef42e98c2389c21a3a473c76906a1229627e95f6885703ccaf443b188560ec40d188a511cd114e21184529843185c9a48744983f141c86180a883f7240c48f890910da23fc85481fa983b17d46c34c17860202ea60ac4d504f717e413d4c1389aa303e245885925b1303616d82a327d5302e28e8bf69813199c28382a905b64224002800115b6504a603c0c924212f5616d953b17aa472a602c90b19f5300ebd596f097f720bc3fa4bf9881211ea5fbc8ff1206569c48f85eb1e812f8628884f097ab01548b3887f2a752f3601892cd18612f2e0368659097d2f2626a851f23c52f1603184cf216d2f0e33482a724992eee28987152b3255ca5dcc7c50e8925a60668968976f1474382920c975b02ec03283152d6615c21afc1d301b62044229835f22892eae1d091549753110cb7b4ba78eaa0f5419b4ba587361d8c93f961a913350dc44c835a9743104c8984b9f880a34fa5cec82b080e11e21a9c7632c3904863b1839b06a5046e090811a9737101c41d847897330c24b034b958eae50dc316894511a52e4e3de97b496eb154446f4b4d8a0e14147484b4788ea4a9a3a1c4c50e83105c6cf4719a29a1ad220bcabd04e217d495d8cd90bea35ec20b8ddb2ae6031220bc271082e35ec3a184f715a60dc4ad083650512131438c87410e6619fc3239553190e02645a38de30a2649525a3c27129ee09c43998365064e45546f586f72dda30cc6328bc3055a44ea45ac50f26951d0e6bd80eb19b11cf61538b74882f370c6bd8029063a33646bd8029098a3af420b88b5169a34446ac867f0e7a1ccc3a181890fae2d1a5a6cd7b0052105c6c78d7b005222d420b8b4d16eb08143128669118e542c8668907079254925a6c2a3054e35622a1c2a10a852c8616d803505424222573d0d510dd2b4e1388abd0a4f135c381406f8a4e342c0378ad31abe31fc7dd827f169a372c14e82b30c3240e433481850f7a4742569c06f0a4e4fd401a8cfd008a0ca45888d131a8236aca39886f2152492ca0f4acd8aa246a2293c06f27ea2b348768329065a00a46a08cfd1a4200cca39886f2152503c6d58527283d2b3613884f309a6025a262cabd09e61344288827124a50dce3f380b18bee479a037c4c500de334426884c500de334413884f3012f144429c406f89f645b427d804b23f2012c03793f521c622d49f982b91abe40e46e58c9d1a821cf4399836506e60c9ca2f87d71a42057c3de812d06662dd2037cacd012e0dc41b9806f17aa541c6af90e31b96081414e82b90cd240e4a2f8d21192a1ef401c83330c3202c2566c04b09f6027c15a82b9057a1cf439987d709f609c419396792072357c6e587bd161e0cccafb8d20898b00a4a1e8cd88657311c6368c4e85f707b405c42719af609c455e8715098a0bec19582a319c10cae1388abd0e2a0bec1578dda85f7131455e87330e2e1cf438a8271053a0ca41938acd1ad63384195830f054a) (ReplayFast.packedGroup 6 0x417475250a38916415c3089074a0bb00640118153031e355c9b79206a01f009400c801f004658327d3c76b1361084675a8ca71dc907562158eeb1f4e08440de81d49f4f24647a3829d0fe254f443790a90422507c0ce81d48423122c82b821109d63e9c37a902920ba1244807848d21225e247a6801f018a02e42ed90839f76420282ecfa70dea084427384eb2686007c108853f201e3d347d38919207e0a74449848b21063f1c7328f3720ba567c4378429a152242c21450839e9a41be0629028a01f3d3481482110916415c80782eb0189403e2459057003e14fc0624fed88f60da432f4fa7a0523e9c60b89ba8cc709643314fbb93721b1c4e04211842240a47d3c48b20ae10ac0628eea995f1da4122421191263f6c83a8f4d207e05e4814829d012621bc48584ef091613ac24693f5182e32bc8248e6504225a7482e864b250d32be0498873120600dc24c80eb195d305e00f84eb182d32be30c809310e2247443a90d709de139c24685ef0c2232bc991906e9e9b10ac7754ecb89ce006404f809d27e6581a640c4e70032027a519c87d290621fa1e4ca23079228ca215c01920524fcc81484e721be10aa5cfc5890bd11b2e1e083bf13fd10ae814889309ce006404f809d057240fc21581611e9a26ac4d68b9f1d9510ae8148c8109ce006404f82b9207e3e9c4d3809d13421b2c4d58fbb135a0c3418489bb134609342158ecb93520f24765442bac3610acb1989bd133a26fc3b8839128e2338667089849f7707341df8fec8d9740a464084e70032027c15c903f1f4e48243658fbb13593fb64ce842b13511b2e2738019013e0ae490489c1134e40fc27784eb061a10d44dd86ef127a1b2c4df87bd21053eee4d080250032007c275802303a20734b06918913393e9e2738019013e0ae404e82ff135a3d344d081cd133a10ac4d483bf07aa26acb2a89be9e9b139c00c809d02c226ac1e28ecb8faa26fa684c77d06f20df43bd91de99b3139c00c809f08120272640c8931fb531964d689bf07aa26a25ebc50b17ae535a48cc48d20d5224e814889309ce122c00c848d18ca023486f93f31902246426c4c81891612046138a5698cb40a4449848b1d9623825f0c4ef09ce0aec6324275872209d248cc4e71a8e3baa470c48b29e5224e81487f1112600648fd8eea9127180c27590cf063a41fa42cc0232d291fc624590568c1f13e4307464d8082193211cc2290472009a373c10d0726454c3c245cf85b65352284c4e910b110b60bf93d284e7062c47e41d5804605a41fe816e82eb05d466e86190c7618e40ea87f11d865a547588cd9240e56ec449842d05823a847688559255205dc47f89052152435c28484db0a02173c5f285eb0be224642ba8eeb037a4b9c1398ee88a133a8476892a911fe42a4758850904e63ba49c484f511c1142675081bd0a1110b61d983ab05823a84768819d234205a4758817108021564954890521ae246426d84e1085a3a34284c8e109ea4a6c5f093890dce1424774442d9da24aa447f90a9120e217464082db1dd23b1c470867308593206995829a9233173c2f585f10bde15d47758ee10dc25122373c51f0afe1b9c920489399ba336430c863b0c7207540ba87f1240e3a847688ec3123205bc758819d037a3a3495488ff215209cc774938909ea3b8464085ef29e23b62139ce8d05b609ca3f8c2c11da23a8401d8cdd19b219dc3e283b70ab24aa447f89052152224c86b87a90fca1fb43f88eeb12323ac485985f10b9e136c684816f2db6005401080c101c6039c096832f1c065bf411f4d099dd206740de938b1d1924660c587eb835605aa0bac1d51d4218ec76886191d9a05d42ac92a9030623fc482890b21ae1fac33b8d09241206ac48c85eb0bfe17543dc8eea9233363c2f291a31d1a15b419889189a13186431d8ed103aa3a8476687eb0cee4aa448290d7030615640ba81ab02de008c68487a90fca3bac08e8ee109ea2f82684c7ab17ca1f042ea85111dd617b47704cc18fc61ea23f5ccdd1d8605d46848ecd0c763b440ea8ea10ab2060c30c92a9120a435c0ba8cdd19823b8408e8eeb19b256ec1dd81d51d4218ec7688ec7056e1c4c3f54cc19a7a3b1a08ec5ed0239263676193949233554476c48b580464e1a0bacecd03aa3a8475881750c763b4430c88b51dc2156495485ef11c2241426d93dc91c33b84a998ed0916b3b340ea8ea11d6205d431d8ed10c3213d42ac92a9120a435c3908eeb0a2217ce38891ee885b13d415b87150d75075666e863b1da2336431c861903aa380c018946b1d6217cc45a8ee10932240c48f973b26c256ecb3094432d963a3428085051db23ba4246928f0fda2f94358842d05d63b1a45ac8b51db20754701863b1da218644708e8d006212644c688fe8a133b642848ed11c0600c4660856d0bea4892470c51509ea17cc92a48b589ea22d42f9c6190c763b440ea88e11dd61bd4a358eb11c0617cc38a8ec68be73b440188ed11dc217cc48c48e18dea380c01887110e0a3b8477485052d791256b6294d083ab337466c8153281e3b6424a85f918c23b8447085ed1dd63b1c15b827f0e260752470d36d1d1a337466c94f1033a3b1c7f6968e892b336466e973b2b7618e49b0863b1da23ac424a8ee109ea135c2fa85112b0e3bac2f88a5509e11256a078ed90c324fd47468eb102a6))) (q (ReplayFast.packedGroup 6 0x641238bbb934a2e9e9e19052963b2a5458e8a8295b3139c2758ad8963b009400c824709161a3476982a11fed2b66bc485a10a7127862458ad913c2139c00c830d013e04ec3ec89a495b304ec27784e70922122c00c801f09d612344f08ad922e2391418480bb0dda027c3ec871913f92b660ea813b091626ec54c89e109ce006400f848d20a6410c81686f720aa1e349b48b1d1e622b64aaf850b05a20bfc040809f1cbe19a41538ed10056422258ec4e72c812b66277849109d612343c68fed0dd92a6682986fd20951f6681782a90fb12a46541868d15292a36248848b004a0064240863f068e08fa539ced114e60aa44ec4a73891605ec7e042fb803e13ac17d4a3b8922123436f9090947334d410a82171451287e1279142943b287454e880b14fd287640b87ff150127ae4f58a99103a29fa50dca9b0ffe2a6244dc7a11135286680c82db1e390846b62821093f320444de49ef901e290a4f5c811102e29f24f0c48b202922860f681688277122c09d901491270da484c478d89de1244275848d1d651cce3bd879d240d1b1e1c08ba68d7313bc27586af9d220e7445086f28a7f03747af426d89b2168c04042118922122c012801929a205463af8644827708440a8813b091640b438a848b00324fcc768848b091a0a9413693f5182e1364502426d89161c644d28301134d09962d38080842313bc273813b02a2099410886b9057a0adc14e848b003e40b482a80991da206149e9887710ba4af458f8f3084cb122c6cf421189de139c0ea815104da1aec58e853f0276123cadd8265042114fe2458da2842307540a8826d163a084424ac02500321252147d6c5047d084627784e703aa054413686bb0f421234248865b0276122c0118bbb04221fc429f828f153628ec40c8a81205a41541e583c70d922794518816f143e110ca61453f951a2004548428f89161b1c82a421183aa05441368bbb09de139c35d87a1163a04ec5498a97146e20144018a4914f60a3c50c843706062c8ca61821113c109b6248848b1d521abc3af853f0f1a41741368719a0aa0b6c798426d9432286c4068a1c82a304ec0ea84ef09d61234384873302a21c6475e82651e9a14fc21d826c8e33054424587331b3e1234821813b205a13ac27787091ea6139c248801f00461ae498486b5053a0af4b1880991da2428c10893d310ee21bc47790a91d260ccc7bd87190cbe0dd449e8b1f02de471c7984719853a075427784eb22b61bb4375893d05fe224c51c88191495054624587331b3e04ec81684eb09de1c247a981d509ce124424683690cbe1bb494386eb05a23cc438c878d04ca1da435c9309053a0af417f82fd01323b441d490a3040a08446a893d3066642b47bd81511cbd1e3627784e70d760bfc29f471989de139c248848b240e1e7438c86ba8e6713ac27787091ea6139c248848b091a449c22d873306d20e943c6865f240e27ac375879d0e3127ae27384910916123c591864526bd1cce27784e7223a45543af86b488b70d94399915484db17e423d42658f3a451a09dc48b1b460aec273848b0032430c37a87150276027ca79848b20960264768956705424a4209dc2bb09de139c8618271184a1af43848715004a006486294d1047e0cfc107848d0922196c56c93f5091a124432d86f503aa122c09d8a9904ca41548218f31149a19bc02d82db100a1b5209dc071041e1234248865b03aa116c52e8a8d13f2093c1328a4b102e0e243ff8a7d04da2a6c2ed85890b4622fc4f58a7313a6218408881cd0275116e10781d50e9220441328a472fee27ba132c271004a007c23488a108b60994866c14925452b66245848d09b227c452e8a5914be093c56c50c583aa122c246827f2d8a0c3c26c8a3d14ba204452f50c38916367c5f048938032008c3ce920925de28e40818105148607c444950a58f3a1fc26a8c1d51aa2288a851c29d03aa2a0c8518a49214a2a4c4028a970f3a48248988a3914554296b0d875d1456481c3d08a38a1470c24b1989f7043228aa841c19d272141be01591c310e249f229fc53f152a2a4c4088a48a0bb007c27582ff01753d6e17b89ba9e9b3d3453e8a7f101a29ea7a6cf4d152a206454c4f4d9026203c5494f0f94aa297c4098a5a947307541df8a01146e202440d8a3b222e28e2749c7ab03aa27fc1f68a2b1aa3202440d8a31222e28b2613c79d0fe22a5c4028a9297772854507880114211fc63f8880910362a6a48cc9191012205454e4919952e1ffc54a48938bb6599a3f8ca4f1002292a29fc53f149a2034525453f9036205454c442b83aa0bde4de880d137d08460118171270d0756245905708563bac81481d51232084444990751fb63b3c73d41d58fe2075438a907e83ab075427390c50189075624682110fe2075427784e70922122c00f84eb09b241fc06287150d7614fc9698bbb13760bdc84890828fe340a47a680eb0fe1084648c87f1042240a400f801909ce122c27584d724265a4429b808322f212042cc8f99184e5d42108d3f520ea10ac7878d51042213ac0118e9300b65b2c60f891b033a242c0b795510ada4ed2787c7f127ea41ba6a8c211207e10ac4498eb5030a10ac4498eb520ea122c7e38bd727ea3c3a108d0750856224c1088eb509163f1c6a880292a5e41747ad4211a0ea224c21580290916428c76a8ce70422) (q (ReplayFast.packedGroup 6 0x488c04c8c531ee90fee1c28863113e591c67d835b140a0ef40e2842a86431f6c07b81d50b3e168451e40f783aa112407b87db0ffe167c50d82118b42297a07bc9bf03aa205c07b83fb064228743f88fe50e5e1e44108432187f603dc2cb842308b6168451d8a610b163f9439787930f4a16943c889f114a2295c4e58a53146a29641c4824f0ea604343bb854106421084ab1442383aa2054248848f091a5b143af91290b4a04ec48c8a6713ee2744545858b222a1d4c1c48775049e29c451b810d064210841e28865119a45dc8938a2a87f703dc1fd84230bb61684530442383aa205c248848d143a285c2ee842314de1ddc29f91270f2245c4513876114f20c7c1c08a6304a229542d389cd021a562a29fc1d504221fc21fdc0f703aa205c1fd87f1142e27a429f82118b9629dc09dc13b0421172e30c89f3004a0064893824529f6289a29fc42303aa205c248848d224e1e448b88a270ec229e418f838114c61dd41288a550b4e2734a5e810b2179116e0ea8815089f168452d43fb81ee074e2d089ae82771a944f640f987fa482207bc9f903a903660ea848b0276116c29f905301b21ed454e40d982760fec0ea853f0c8e27b407c89630ffe109c5178a8707020f4c07b89d503a60364227965081ef0fec0ea845b0a7e03dc2d2859f943a293c52687fd148514fe1fd875d01f205c409d84ef09ce13ac3ea92150f9d116e1fd912701ee116c29f8a4d07f603e40b8813b03aa1244245848f2066106c88a87610b9628fa22dc3fb0eba116c399453f8276122c4f780f902e20fec29f859f14d6171c5328a7e8a7f14fc4f549efa0a61ed40ea49eb81f205c44b18019004603f424589d5145e074c06c83d31ee65a547a84963a24e0fea3f8c7f1152a207c53f47f1902a205c53d47d1824257b41a9462d8ed21cca1fdc02301f205c40b680f902e204ec0ea801900461f443168a1b0f420fecaa38105147118b60ea80f70fa21fc407c81710276122c00c80231496292452787f9149a1e841fd95471446041451f874f01be1f548b283bd07fe18b452289fb1405249e49389628fa303dc0ea8491091e445454187d113d6292c4f78a4c8fa303e40b8813b09ce122c00c802307f61d9c08287d10fa92a0e07c817114cb008c2ed81689437286c40888051539291e3bd879d04e2481a51cc13b09161f5407c817109ce0064011816d0fa30ffc051969504650fee3b487a107f61f424fdc21b1ebd27d6011816c93db124424589f4851f009400c828f048d249e4938a81100a29f2493c81d10162a6a323c0f7135918b6522820f0922009400c848d14460914b1a917111a6291c4a286090c5903e64cf80f7027607542458025003203e429f8a4d0faa104c20a8647047e091c3b291332d8a1f3c8528a488c8f03dc29f8a4d02761f5420a8d51140503e607c853f8276075424587b520a503e64cf80f7027607542458025003203e44df87d50826105429f82470eca44cc61387ce8a7f04ec3ea841509162eec09d87d5082a320224ac76d0c8d0cde1518fde81f3267c07c8337092a14fc207961a8a7f1254517853f0f22122c00c80230ec229ac4f689d5124e45ba29fca2f0276273c54389fb043214fc0ea848b09d6169453f85930be23e8c0f285e28a7f14fc2cd8a5e8a7f27542458019004629ac493853e939f124424589ce892b04ec248848b092a27d63af863e892b083c0128019224e0914248848d0f2245c43b08a8f092a27b62d38a5e892b2a1c3048a6b145e2e544ea4337804a006419b8495224e091a4e7c75f0c8d0cde07c8a130276354207cc99f0276075424580250032123c3ea875d0f9e1e842098415182e34d41238a93101203e45418a2914ee282c94c85a5174e27d44e78199042a15ac7af80dd14c903e62098415004a00643ae8d35048e139c24580f9195e27fa07cc8090826105401280190eba34d412383bd07021d646a88a0f14024a644f68a39066e03e44664d5189ce122c00c8caf813e2e9a549c99f02761f542098415004a00643ae8d35048e1f3c3ce848b142a28c46578a890d122a4a69ac491091618fa657c75d02761f3c3ce899f0faa105450a80250916006454b9053253253440c893c2982f1d7409d87cf004a1f5420a879d03aa139c2458019103e202c50a8a9720a64a64a68809f27852d5601280190eca32ba591c4ef09d62c7621b92889527086c7fb4a738d0e282a4f0c18d031e11ecb0f84352ccd10ae186847c85ef10dc17840f782760754245802313c2336460b905301ee0bdc1f8813b13c203dc234848b20a6336421542f788d2122c204840d03e62d545088a13101e282207bc13b091603dc82989e119b20bdc204842b08121014245905319b20c3c59193c313490bde09d80f713c23364539830d05ed29ce09d848b20a6278466c8d3508572d544d240f793c203dc2068d5119b204ec245901508d20bde2458a7320a503de60b81d505ee13bc6a889e10856101460b8cd902760754248848b003e13ac2468a9515262c7472287f90c7e2a3405c8a970e5e45c48b5843b01ed39160ea8c171c8a3d32215c1d5182e3d3401181690856391654a8a930ff2176c54b442b982e10aa58ecb1d141d35466a889e09b3f006401180fd0b32041260bc9e1182e35462048d3580460fc61f8816c982f2eac3af912713c2336409d848b004a) (ReplayFast.packedGroup 6 0x9541c987850f2a114c4d3428789ce04d42758537004a006400f802309ae0d7c09d8449026a1c4422c8491091a45c410a8287041e10cc4d48235045a1a32219c13b0fee0e0436388cf12f610ca418c4e7026a13ac29b80250032007c01189f52c191d561c3955925c5114e4c984528dc713ac0d585e688b3124424587470e921d4431f8a8488671e144de434d8eaa1d245164135935e10cc09a87db0276009400c801f00460d34426835fac1a166c4f9434d826a10cc4d68427135e0d344ce848b091a1364038813b0fee085427784e7108616242ca89bd136626c43a4964306be1b9c4bc899f01a603748c389a9297e5c04b1086c10d7a1c6a219c1350f2a1f6c09d87f7092212348b88271004a006400f84eb00460e744228847137226f4b0687490f0625e48c3843308a626844d384590bc1114e36794cc826b04ec4fc813b026a270441881d9135e0d36245848d069907660128019003e008c0ec434d80fe136209ac6e3138204ec245848d105a20c48af89af09b201fc03880250032007c01189bd135a58344d3899d071a114c5a083bd07b20f544c189a5135221841168397069a034c09a46e3842a13ac00f80bb04aa1b8c4e041d9935a58340ec899c93f320cc4e049f7989226924f7c0f70bee5b92346c0f70fee26fc4dc89bd136e26b44d28749071a1a3430487852aba18a20a8c4ef09ce124424581510ebe08c4b324981891612344f746078c0e284c5398a0e8c0f2a443458689150d0c2e303978885fb0f7c89b4215842a26fc09d830505fa27ac47042fda7ea085413f848d092245c44df813b060a26ec27784e70916006418582fd134a027c35d868b20a60314773430b937226ec277848b003213ac4d386ed0d9241540628ee927e6120483e8687136d0c16273848b0032007c27587130e2e0c1418588e10176269404f827f174e12044db80c52c7108564df813b042a26f413288e10e2e2b62132c019003e099210ac9bf042a04ec4d187810e9222f4429884b0c0227dc4708071228522f64d18491091a1c3438b865b11c226e40388a1e842b04ec45e8215137922f600c801f108a2b64470826584ca021210ac13b08e211ac3fb89a30e9259244bc8981230e22f410a830d05fe26ec4d3824d234a450c4e08071106a5e2447042159346009400c848d134a085404c94df0486092c12788d7137108561078215042e26a458d89b693ef1244246824d049e269c84a89b893eb16744f9c5c5136127c61ea83c5144127be26c89eb8c025e220a8c491091605423b9c0390ee524be5a48d928e0324bc38046e3888a1b8a3adc75b17f927a621d8b9c93cb0e6c5cd49df8e1a2d1a1edc2bb2c250d7e1ed835e93ab13f4a0049d180c637a24e7d3f51cad0f361ec83cc8c8f202432347fd806e1262219c7fd0865273620a8d3e9397011cb6949639082547a497cc7f196d24663ae8d5889a7134c5f348cd8a322f2a458c43b2eb9228620b8d7082771eac09d488d89b6506a266c32509992196015927c90b30c9c96148179df257e2407c50b25ed152e274854a8fe300ec9b34773855622c23a9c0332ee91cae24194688e030144a2746a589aa4f82323c6f51895172e0bb8cca8b3f00b4b5145418a0a333a053c1c5014d14fe242974a89c705f4b61444f9622347a147cc7f24f50846248848d22e104ee0ea828f0276009400c801f004626f4407960c827726bc2d18211138203dc227813b135e3a44299848b0032007c246912c889f07547ad828f83a607542278f0f0b4e166c0ea844f051e449c513881314550a3e197813b01ee0e840ea8211089e172c4468779087611ec06c841717c2006401181030a82298c4e680dd09c61ed44ef8bf90a7e0a3c4e78f65043629da2a0c8130b8a299a227c0f7027608442278a811676166c2e28a6c889f0e848c58e91135e10ec2458019003e12342d3808117561364397870f0fe904ee07b844f0275116e10889c0889f07cc227413b89d604ec21d8f14827704ec22d83a110b211e229fca091026283a09dc1d5003211a409d93f30a8104ee0ea82110276172c22f845b17f604ec22d84ef09ce13ac246853f05fe1bb489486b508b6123409d84ef09d614fc17f86ed22520094184846900325ee4166453f8b3e14fa2e5ca9710262a022cfc45b224e0a3a2a0c7b90f6a40ea29fc4ef09ce04ec35d846908b60844011961b0a82482429f81e702dd14fe234821109de139c09d86bb08b6586c2a0920913e904ee234845b0422009400c802302760c341878b7d048632045d2853f03ce4edc2a0ca1514620f7c380453f93ea482450a89e507c61c0207bc0f71359116e07b89ad03aa26f440780250032007c011960d03aa203c1fd8171089f008c450442384a2269a1fdd00f03e6267a190c435072a0fbc23c4211842226fc0ea87f913790c7e1ca843507de11ea108c1d5063e0c8410881d50ff60c7c227832186421fec3fe8a7a86432a544038a7e863f075418f83210b4e16842cd89d50b1e29fc8938a6b14ea28bc08680dd070a03c449785f11c8d0c8652f831f827607543fe831f14ee04ec2d08a56863f1f6c275831f0b42491a18fc1d50ffa0c7c52a859714a10c7e3ca81d50ffa0c843b98a5501b215443a8813b04e21de40ea848b0032008c2d291270b16272c512810314a60c7c06e854107f61cac30f861b0f72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12344d7853304d908560ea80951006084648c89bc82a3051404a80250032007c011883f1056210441d89bb138258344de83910e9a10c457189a7135610dc48a4145812a124424589a3028a22c422c89c102a226ec7dd82110fee20ec4de874d0f0625e44a49187042a26dc3b28de31bce30cc31f421588b226e404a88b1138225ac1ae87e0842302540ea880122ba26f20a8c09511622704187883f253207544de89af100626d4299871c828b268c04a8491091a05441389171107e4a6435c81d5137a08440a28732842327045d7880322d60bec4da4151934604d45918151073a02542778491003e13ac246882b08fe519c8b5845282a313bc24884eb091a0c3c1818452828b02543b487650e5a0c3c248848d22e209c4012801911624374a5c86c1077a3364206840b184a091c6248a0d13fe27f44ec8a0b070e09443ad8cf512d504eeb75902481770dbc23b40958176006400f8095010202142ce89b1137e171405d80950032007c04080850b4626d207bd5f1201903b62dd88d8812b025405d8215092212344d189bf02762384388870b0cb626e412780ed01ee083c4d78533135a04ec3fb8ad5137a20b42d389c103b2448207bc48b090226dc8129499202903b605d89a31372093c4df813b0fee025410a848b108a26f456a9025202a083c3128481136d025607688e1012a03dc05d8019003e0214040826506b103e611d82fc81db02544f580f6812b025407683ef004610140b640ed812a0e5410a80ed028a0c2c07c4145a326116a076c095072a085423e847706ee03b414340f9817602544708019003e02040a280ec812b02ec04a8025003209140a88098812b186405d821509ce122c00c80f904220a7404a809d069a216c80a434d842a3b1a04ac0bb01f2084410a848b114218640b8840901ee1a341a68c6d1d8e0a7410a848b01290d3607c80bb042205c414e8619042a139c24584812be23b1c04ad015006e025443989030ff9084627784e70d762a3207cc0f9042a0d340ea845b042229947a6434d842a4034143834d137e26a41f0899e86b3168c429434d842a40342468c651a220dd4591902711ae344421d8662850f02ec2738019003e13ac04089810a722382108c1d501ee46147a641518176268c4d48219136d04d62778019003e13ac011848d1976321c37540f9937e02ec09d89eb04ca238205dc135137e03e405d815101f226fc09a821082a308c414340bb817603e433f89bf026a08540a882cf0421054605d80f90cfe08542738019058e027a05dc1510176095410a937282a30d340a8841901f219fc363434d826a26fc07c867f042a14dc108c9bb0d1626920a8c13501f2054410842fd8922122c24a421189de124430382350eda25020a8c3970176095410a8b3c81f304d427784e706b21ad435d80f902a20e5ca0b415189ce04d42778359137e04ec17e86b502a2212c07c9209079203e410a900c81f302ec09a89bf02760bf427784e706b21ad40a8884b088a1aec34682110fee095410a801f077a0bcc91089ef0fc603e41a6841b065219544de89a9133a38044cf434d8922123c193862681f303e4142840f069a0ef409d87f70922123c1b283a30e8a495c3b58071086626ac21087be886727245118a4b148210cc51f435985fa0844273801908ba1a1c1cb86c7013e0d6420f46c7842a14dc164819108350d660b889bf05fa1a1c1d28397042a122c4d283591352086c80b93811d911a1e05d8255042a0844142453789ce00641fe809d059111761088215058e11721e4c9f1079111762738019013e2f644d242fd8176095410a9373042326fc09d87f7026a083c1088151046208d44de89a505fa26a21acc9ad137a51fc4d442118a6e26fc09a84ef09ce1ad46e5845d06b20844343468d8ef21dec4254687841e04ec3fb8491091e26744d689b713720e2c3a8908f128e24ec4a2886312f62644363952b135226f43b1822d0ef21d144d287932c950d66277813509ce1ad429b80bb04aa085424583592b460be21acc20f137e04d44db821106b1117629b84ef026a139c35a8dcb0176085422e84370ca90d663a886c1027613bc0128019003e13ac01186eb137220bc41a908f137a583449f893b06b225ec5a046639f7626ea32ac25509de007c27582f324423d4c62e445d89d6007c29b84ef026a139c35a8dcb017611743bc8c5d0172095410a82f10f1a0bd222ec53709de04d427386b51b9626fc09d80bb04aa085400f884b0ef6111422e4537937e04ec09a89ea88bb31741794287936e1a1c4dd40bb826a13ac27780bb0dde11644df89c1134e26ec4dc87fb234a265c4a6897d2c9a26dc0a889bd25c626a411a876d168502ee09a89bf02760a1c41a882f2f1204ec3fb877b09d6007c05d848b004a006401189a7137658344de874908ba11644dc87e50d9209443c189791292593432a89b70a6e3d1482a8bf72ac114de248848f1ba61d142e28fa688bb13bc24884eb091a114a22cc491091a198a229d1710dd90a1e10a848b114226fc09d877b0922123c3f287450bee04d409d80250032007c01188532c1a1d844f94135937e04ec09a8601050d0dae1b5957488670374373435f88ba0b2a143c4e7026a13ac29b84d7050e20c409a813b0e22085409d87f7092212348b889b9135a26741ce884510660a2c22c89bd1382) (q (ReplayFast.packedGroup 6 0x83c01280230032007cb0687df133223ec4cb88bb13460c641c4909708ae09bc4d081d904962ea20ebc0250046006400f960d017626b404a8491091626f440e81d5028a26a419387690e662144389863f136e0c143a588bc828b02ec4d689bd071a2074971898511f6425c4a189a1135605844cf81d707a60d5a07ac3bf128640e481d88f50df2589206cc0bb135a036404a8265082a403404a80d904ca02ec0a281d504da3be407a81c5059e0bec6198095082a26ac3d081611bb6349c4d0875d136e109467e89bc85f70ca44d542cf817605140ea826d1df202541df82fb059e30cc19389a8859f025406c8265082a1f5c3ce8145012a03641328415059e083c1df80f5038a27044d48799296a10444cb8999133a268c45d88fb071638c2132c0bb028a07541368ef9012a1244245848f11421f0c61982fd0ed2376c13242fd84da123c05d814503aa3be404a8491091622843e1900d186603d40e280d9004a006436582fd0eba27b46ed82470612280217ec48f0176075477c80950922122c45087c3201a1b2c6198025003221443998765048e0bf41848a0b05fe109467e430987a22f64515868914510bfe500816113cd0bf651683d114210b2e16581610bcd0b2e4de89c11356525c4d4426d81ea05140ea8095104e1b8a10ac0fb15c10846213962312f1051605d8211135a05144da4211812a1d740a841ef882a452a07ac26d01ea05460f789b481eb03d405d80950922122c24781d502a2084477c88a10f850846108809482a303d413680950922123c0a883290f4208543a2415183aa03d404a8151042320dc4de41518422054411d8265a01a26941e089aa8423122c45041518176075477c809518660b2a07ac26d012a05440ea80f504ca0844248848f1a721f0a108c26d02a2075407a8265012a08444d2826d02a2075407a826501761e0404a8733227a2142108cd391d4e403461982b11f6105463c080bb012a249c1088733103220740a840f5812a036405d81d901ea52d44da89ad0fee02541c681d1136226a4aa489a10e9a25ec0b088cf13560efc19c963501a6083c0cd84150f9627da136c0950eba09b44de89b503aa02ec40e89ac84db036413682fb812a0a1e3b489a884db02543e4819b0eba26f406980950f8e1f243fb87650e8e02ec9718755070e25ec10788cf059e0ce41368a0b07a22912136c21b1349099613897891a8108ee05d89ac842302ec5218095124e29f4399881b04e229ea0a8c2711491036606c8cab004a008c00c801f2c1a05440f781d5012a124424784eb1f7a1f0a0f7c0bb135a025440f880b1376291c4e04151817626b404a87c90eba07540a2c81d1379036645a8094817703640a28095004a006400f8023136202ec0e281ef0422593c8a8839513d2267406989c102a2279423c89bd1082583439189b30b0626ba0a8c095042245440a893f8842302ec04a814513621d9c0a8848b0032123c01191610ad502ee04a814513621d9c0a880d9017607be0a8802307ea025205dc491091e07bc108874506ca02ea108c36d06f211da06cc151028a0254248848f09d60364420874313621d9c0f78fbd0e8907be011922c81b3025406c841704ca1d9c39989c1042213ac06c8417012a09943b3873303de075440189bd0b0a1782108c9b503df05144d8821103de036420b80950ece1ccc2ca8a608423054404a848b004a0064247830d061e09943b3856b1b3e101c8a7963283df07540a88095004607bc40083f5042108563bc89bc842305440a2809500460844534889b02d908462cb859514b907be0a28a670b2a296a0a8c0950032007c2758023081a07bc136823b0422258c0a88ecb042a530caaf847b02060e7404085952d222382108c211136908ee108823b012909b610881ef012a103423e823b908226d210ac40d086a10e4b33421184da084410a81ef012a0994b0a876715c208ec41d8287137a034c4ce89a9135626941c983c712590a1e04a840d18dd08ee3b38ae103aa278440183a11379084604a81450421085604a8145042a08464d880f581ea084210ac09503de1034143826d042a075440389ba842b025420681ef050e09b40a2883b042a0bfc4d8899d137626f44d39615072610c43a789a8842b025420681ef050e08ec17e826d0922123c17d847708060db41b28c33059e2d543a287a104290bf62068b990612342c17dc37906de30cc1af4287907e10aa136c095081a05144e0882b0f3a4bbc4d8423b89ce57dc11d42159376201c4d489ab18b20852132c145136108ee0a28095136208463b38ae083df08440f381ef038a02542068171028a26c41fd899d134226ecb0a876715c2042c4d480d3070a04dc44f8985042a1fdc40392ef0f3a270210ac09503aa4b8c41d89bc8423079c0f98095081a0514275883f13624bbc3ce85e682a30254420840d03e6258c765819a826b124424681350cb505160a280950922009400c848f003e008c0a881d504221dec3ce88b10476583413289bb042a20643a2875d1379099636080950f3a1dec248848f04e21b743a289b90eca1d743b489b7137a26a44b99719298d08ee04a82110bb626842eb89b3022205443ce877b028a124424782150e8a1d7449289bc842b105c06c421182a2075404a89c1042a26ec4008210842b054410a89b5028a099c2458019003e) (ReplayFast.packedGroup 6 0xd6601780570a061264aa088ff1212240c485886d123e5a74a6e949500ed0d5e7ee81c1280e3c2a06bcfaf1f960d5c06b85031d6235246a2802b06b20aa48ce906f0dfa3c249e58fda86b30d641ae40d78132035c7d7835b0dea352c3808fd686b7026406b8faf06b60d5c7d78fcb06bb263c48f886b123642a490d87750a06148c7588d451fb20704a778f0886b74e147eb43598df23f621abcfaf01325a9406b434d91961654ab64329805a0852185c0572152242ca9d912b2d39035e7e080d71f5e0c2c75880eb1fad0c2e06b8faf1f96148c18581c1018a3ac2185c30b1fb23ac4194864b1bfa0312194c0572d3a02ec486887112024a842e38496817f498405f42438a0612144c7891d048643ca06bcfc11f963ebc19480d701320d347ec86f91fad0d3601886f50a0612140148fd70dfa35246a58d451fb60ce478482150a5217ac121890d2b5e537219cc2b505d614845d64243920251f4a0a40d781320ad406b8fc0826f044409b81a281af00c4b9b80d6826f228c494856e81af140c4c7891b1216537448f886b2436012402b848500625af4a6c969f2ba618641c7810d049e090c1378203117e218406b813686533ebc27e90df01310bf60188503280e085443e82fd0a510c9628196bd29b2263c90d95d30c121d5c48f824f10d622e41c7969e864718ec35b430f840a0a8c33482e12de10b66461918f054636ec9b1863317860b643cd96d4861b140c24296730cce50fa185c02b00623aaa184d56d0aa213f48d786bd02e24e3a182c49905ff10a447f42fd920251f431942fb8062140c4c795d32d7a536490d891b123e1d5c2ac8609121621ac31494dd2d3e251c086838f1c8d0b5e00c84f911ed0b4e0c29266859f1bf43da85ed21fe14b2165c6fd2ec908863348205231e22bc4618695191a0882143c0550a0e00bcaea923b0a5652c4134826b123a246c8c788c3215202a4085842f110e0814151866929ca1a4c34887970ea218744b6848700221524a0a426d85b62b6c95e4265989e0754ae0423b8f824cb210ac0550a0e246c48f90a910d602ac0548c3127060b5c169810b21750846291820d83823f2a0f7c243048208343b7874483b3482442841d786460c9442a41d584b2235a0e9c8912db907265b681d1039a07245b84151a81605162a895b281d31ed437e80e90aa2051434984dd09c214b44ab85cc828b256c8d890d7124233b42e640e98dfa55b430c869718e903963ff880516cd000e074800301c904d6264854b0661022e045854081f30f841ee8afc81eb0e5c11a8b1a81bf00642228db281bb0e2c6b5912481b704142ce80fc81b305e415880928177140c7a0944b095d0256018923a804b03746c3402384aa1bb200fd0b327023ac477085cb1d41006600f81d3003226c40118271012a1d9c399823b01b22c5c0ea4019935e08ec00f85a10b12168c00c838b071a274a00cc095003200943b289b6804b08ec01180d903aa0254248848b004a20145df8a84804b008c13880950e6602ec54440198eae08ec011801f012a03d400c80df01ba270c4e989cd0f0e27144bd88cf2119006607a80d30c32008c00f8095004a006407c8a2d13a61da406d89e3139a104c4738355072e090a07cc23b01b20754402813501b2075411d880501f104d60118271012a271c31689d681f3036404a80db1382267c4d4879d174103d60118271012a03d44de80f9050e1cca07cc0d903aa08ec40289c081eb26f43ab823b004603640ea801f012a1e1c4bd8983119e21848469651077a11341e980f513b6273450340f58046036404a835b2296271205dc023012a12445e0402381b2075400f80bb012a006401180f9135a26ec4d480f51036176c4de89a10b2e1d742d289b10e66267408180dd039a17e468640f9812a0c9c3b4873301eb03640ea80bb135a26ec40489c081b3007c04a84ef0922123c27587f7107a20a411d80d90c961bac09a838d028a0c9c3b489bb13823eec21380f508a2379c61987450f261e843ee89ab132e0f044be89a52a5603e207ac8f912fa08ec07a8134828b007c04a8829138204d43fb81451352540c11d8427026a0e3406c864b003e0254414883d0fee26ec7dd89ab0fba4b8ca04872512f20f444a489a50ca2595421141458476109c09a87f713520e341df9408826b007c04a8839137903d61c687f70f11036600f8095105220f409a89b8803f025400c84e701b2027c04e841509d603d400f8e9903de1fdc41382cb01b203d400f809509ce006404e809f03de209c4e080bb135a105474c89bd0fee1aa43b494b5042a1f5c4ce89b10f260844b21401f804a008c00c801f2c1a02ec4d684e7013e027404a97891376207c0ea8ef9028a26a4a5a8411010223820a2c0950032139c04f809d082a05143ae80bb135a0254248848b091e22848068745077e1e844d540f5817626b404a801909ce036404f809d082a437c9f981d72c361f5474a875d1d3226a43fb89c11bb61f5cbc489bb084e26ac3c980f481b302ec04a8491091e03644d681d70ef21d740a881d5106e2094bc489bb13821d0c213874518661f0c3c987a1135603d44d4839b222609940ec40f981f226da132c27f11c10766247809503ae1d740a881d50ef2124441b97890e861f0c6198825138202ec4d689bb0e8a1e4c21387a1135603d44d4839b2226))) (q (ReplayFast.packedGroup 6 0x21acb4e94dd00ee1dd413485a1235e05c42d395ab03ae4eba2d3c8a51df516864528f7a8b33070487190548427027c2f780290a46124c65396cb007a136448e891b123e24044358499092e15441098217914a38aa109c619121613f415e8503090a015c886807729ba049410b8219042615b45e988550b5e1d8c0608779224e1c4ca4e4585a152501a2a5c4fd057a49ca2a4c55113950f4e0be8720807f0f4c01f867307ba532476845418bee2afa29fd39d09c514e63d582828a6f04b4886403f87a6027c29b8ec70132027c01f85ef204e405429c8f2100b60d7cb49900c8a734b5426a805d200e166459845379d8e02642f78e4d202a00bc8868125025a3db42b289ca8a67126424b87570aa6182a1e9c3d3007a02621e9c09f0a663b1c6538f6d2d96247448083d28a6714cc018803d1c8114ce726809f2d96247448084970aa217bc653910d024a3b1c4e58f6c89df015c886969d00ee04cc304824f1171139e3d985d0813f027c7e5438989aa01142734357876e13b206bc2a50125027e04f835701ae13bc29984d524a23ac47eb85370a7221f448e941f033a47ac7ed86fd071114e64388c0729c63d5a29bc35701ae13bc26a92511fae027c2998eb118123f62299d3f51e1113be06b93f5013e3ac42998f0901323f5c01a94ad055e21bc02d8485040a19a427788548a670d5c04f80d729a63ac49fa8099006a14cc78443898a060e2429645339ada024443b885d01324af47ec44eb8dfa13aa278cac928422aca277c0c12152436ca0f8299033a334a275c5ed15fd04de37c805b0a0659cca58891d12360b7c29f90a9121616d4a0f81370959139e2b28153235202248018235020508e66048fb28033006411c44958032365a248c01917c9123e00c92e48237006408d448d803249aa129c01904a5122e00c88f688f700649c4445d8032216222dc019278d116600c879e88af00649e6445380324e92228c01925b1111600c9370886f006436d44338032426a218c01909e110ae00c9084804f006401344278cce1be401a82af295a476c4378871250a4b72212d7d5111e5282211c4d524a1108602195c1003a054c0404415911e2f0a1f9c3f302d10f8606795ba86af3f041ab83e11f5d104e14f92bc881f016c13643e1a2fa035a1e4d0d50bda246c7a04357813e3ac21aad0db12164b6c895951a842342a44858ff4837719a414f8210813f035c7d7809f21c60ae4b52945f06aa02647ab833303750d5604f8faf21c60ae47dc41bb89aa4b540dd8b04813f3f2c06b8faf08223f0406b83551f5e0d5c1e485070736027c15a840f1f4257dc20484e90dea1bf44078fac813f00fc9f983c9013e193427284e90a0e2fdc1f087bd054e102457e86f5101e1f52207cf4b18164ca21e4c03f27e6103c15a8fa9007a302c1e4440f807e4fcc04f864d09ca103a1abc0d71f5e0d547e5835708230ae40c88b96881f3d64202cbf726510d5e01f93f306ae3ed47e18fc50df210121abc03f27e60d5c2018fd886af148c81d8fdd06ae19bc16d887d1186240465c93291f523d64206c2b50c99102e2ac932905ff0bfca6c4221866600e410282a7090a247448d88af282a0884485821d0b6e16d431194112a3510269d08bc2880b501c8c88bc28807501ca2d967287f719a428184850a52247448d88c3282a42a448582990b6e507caa8811107610fd690486f087934ca424b83c91eb10c26161863b06110f867da93291e9d0f7600c84fd27110f4e24b83c98aa2054c4e5435586aa3c221dfc6730e0a203a1c9c01909fa23da1c4c5ed1fb50d569fa80d781ae38ea108c95f19d106ee2b1835481af3f2c02b850301ae00bc10883931fb206ec75882af295a46749a2887710de21cc37a86fd04d209ac42e890b10d63f6ca6e8075021a0e2478487e706150e266a28d49014a0c3a0ddcfcb01ae08441c98fd91a8a352433f81bb1e120a1c37a86fd1fb60e6c7e08fd91a96083c281802907120e3433c867b0a5217ac97f87e725ce55b4abc86410b1e1d94424439b9816231a0ddc0d704223ebc0388523292619fc107848109b206ec7e043939f96035c1088faf0a4607046068f0887231864b6b438d805e015c242891b03ae0e2e48d838512161dd4b4e4377854600bc02b8503090a247448d891f282a0884485886b0b6a16dc311969d282201da1acc90d1e922442108c3591fae035c7d78fcb042219cc38483771e120e262818d491a8a0e1429485ed101e3f6a1bbc21101ae083c7d78fcb25160dda108c0d704223c247ec87b71d610dde2818dfd0c965a74486890f10e2247c8e185290bda365475a435f853e09b21accfaf06b24c947eb435d805e140c48d90a9121610a4858941f29ba574c16e82df06ed0d667eb80d7041e3ebc7e58503057a13f41c486c117fe4c2c33987090eca1864322860d1bfa3c241ae852b0a5217b41ac835e87133ebc15e852300e2136406b802f041e3f2c02b850304223c247ec8fc11a9235141c3898f0a52528421485eb1fb6219c47f807700ea126424b8267024a186410b8551176604242d943878a06121448e891b123e2404854890b10d642c4b4e888d0d9a2362108cfaf04223f621c2c02f00ae140c48d891f2152242c43590b1283e5a74a6e807704a210bc1bbc11104d643921b7c29f19d10d7e4078fc686bb246c1adc51d21a9) (q (ReplayFast.packedGroup 6 0x17bcaf9891d2be224c48c78f2b09df1a24149cb7519a9084e10985ef0c820a4a206d015194e3db21a6d37f1ef50a4e2f790550c16329ca7893e51f2d084e7988ca72d963bec48e891f120221ac1098e15081a3c82109c05723e6084ca9f4217807e068410b809f1dd23a346de96ca842f027c014821705260b0eb529024852717bc28182c326fa18ec98e81710aa20a0c8df94430f56221448d89d505260d34a038d0726010d367a2834d2b4d085e04f84ef042e414c2d08ca71f2a10348124217813e085ca8390152a0e4df4653818d1ed9085e04f8e5f194e085a305d055194e06347cb45a18bde385c73094f1194e0674a3c8e2c89df083c04f80570bde5b2c277891f10d64dfc2d0860b1e651a2eb5290268cab064435f4627ab7e4ed20d0c03f0342148c184cee903823b1a0d0c09f0a460c2433f862709f6068432a82ef29e9195629181c127ea398c65397268343189c27d83090cfe083c04f852300ae17bcb65891d1236247c480890b10d64dfc32a81a10a911956b3e8f7a8c4f0c2404f862721be4fd47264627a1be5bac281898f2ae2247448d8931231e242ca6e856d0c4e17bc32a86190d1259f4af88f748d131ef461185d68cab0d349124627a1be148c33f86272cfa3d9a313d0df05dd0c26313809f00521234184865521d6377c5e48e768cab43ac829448d89fa13ec829430980ae1234b65891d123e24c4435937f0caa17bc1844655acfa3e52184d31d061215946959300891b015c28f96cb123e21ac9bf848d1ef5189e04f85ef27ea083c2778ca72cfa38aa311cca71c4113be7a0891f10d6246c485891d120200c48f984990aae13ba273c57b17d90d563138e60860b0bbc7a142c986be40ea09ec13d123503c601e830501e106860e082ee81e3140c01e96bc818740a4226900c807f027c1aa803f018603c432a80990342140c16484e71c06135415186690c461424336868785a22e2477544e789ce3b42164c5ef0a060b246248af50cd219b42fb90288cab00fc061835501e219546068ee88cdb1bf43da96112be5198e30c8acc8cab0d5404f80f10bde00fc0618ec10c8336f4ad4462396ee42c22a3c1530192063c8eb4355807e030c04f80f101323a346a18e8d19b617bc242852300ae5b2c017891d1236247c763910d1186242c43581c1026604acb4e8077049e151a078c03f1dce030e04f835501e2030c27d8623013230343208d0f1826409a320c4fb18261902322c4fb0bde1ef40be9443050624742a893c9255d190660685ef1bc240f4a2f82211f2d18b633482a70095188e06180f1013e17bc1aa8099054619a49fa8f211a1e3cac26a804a818703c41aa80710a06121404f80990c4636846ce93f51e62016c80a8411205a0ab43de817d0c521bf437c905720aa16647bd80c310fa471c8f546298f7a17bcaf9891d1262463c958460d923a246c46190a929ca507c1d593da882b1054af94599831a03249c38ac889cf18942cc40f186aa00a4314805b01e213ec04c8ddf204a343c81d835f20fa135496a855d235a1dac22940f18c52027c306905309ce03c2305cc1f033a182a273c05b0bde166401e96cb29e202ec48e891b033e2404854890b092e42c4aa889512c9903c628195f3123642a4af290b11216016c2f784850b3200f405d8b092aa2187c0eb877504a203c4860892b0b6e253c27394588c1b17bc7fb8ca729e20674306462986aa4fd47a14627a7ea3cca0a4c2e90291112e281933886ab027c04c844b034239dc3118e5f0c3a395c0d085ef055a03a473d85031c9a30343348e790e1a1f9c1aa94428897027c04c844b1cee38543118e5f29263932311d4990b31112e04f85ef0a06121429180572d9600bc48e891b123e248c886890b10d622b4096813302565a74a6e80770eea09a422586230df20b6624281d705b1188e3ba88c30a8f075c187444b890a3d0c8128dd91f2a070483e8361249240ec102819d02fa00440f0854708963eda251c91d0aa2237c957404b8f7a012c27d95790946154430c925f19a918760c890f886ab0d5448d40c3866600e41518205115e230c4758011043a5bc41f680c318c5088628182212a990686b65891b215242c4485969d04a21dd428194dd123e21ac48e893128ae067c0d0805b0bde12140178c312706075c13581c7275d1836a3c8f648c1751e47be4607855a2e4a2ebc7bd23c912ae3ba8777095517360c6845781924fe422b45c58a3a3ef22ddc67111b5152602b8031221a5a7403b91090931139e3368650842704942a4403f813e00fc10995070132139c76885bb29a63ba22ddc04509f24fd4a838e8d19ba17bc01484d525e2324c8598551260216eca03887d1262230c2ea87ab2c021aea2ddc5030dea36f4af944e7a7ea3a3402d8cd719b6027c2f78503194e5b2c2cc803d29e23a8448e891b0c3e06740cf89311202242c24b84ad288a43ec8608ecd02e216dc27345b3802a50d21adc16907e6066a109c09f007e084c70196cb1236242cb4e864b0b663ba433987091bfa0d6c74645b3ad96246c85485230382501c74645af82e214e62a8853884270f7410945a7a9a6397a2ccd6cb007a4afa109c2bd013e148c04c82130b32169c73c8e5f1c2a016c687835f1cad169e29182bd0b3217bc281848500ae5b2c017910d123a246c48f812d026604ac49890a91216) (ReplayFast.packedGroup 6 0x3d0409285eb28dd085e0c4920305b2231c94f844b1212240c37e886d123e3d042f5946f024a5a7c10b8e1885b3480c70982d92ce60b2c2578f3485b300bc02b92030aea3bd46798cf7123a246c48f88c3121621acb4e807500ee093c098812904ce0ddc79382b908d20c6c18786f505b10dde48e918f19e6181c1bb433785920a6401c8575011a140c2548029240606247888ef126f200ec2ac8f1729b21be437e8f1923d23c6a164c08d095200a490180391e410a6604684a9287a00a201cc08d095200e401440e99f36541c717403981d200e414c818921f24de40e2805b0aea140c19b82c9013200f47ca93290ab223fca6c838788521902164ce611fee416420882c8866f071428184410062152420585031a5a34bc1c394a10a520cdc7ce45498a06152c7cd4441838a140c6d38ff720b236941ae94a10a52416c19bc5eb28c90a663608039031203a49bc81c50aea0a647ca813726510a660c490f926f2414a01cc039038a026419b929f05310cde201818921f2415201cc18901d243e42ba809900721b040e28299066e0fee320891a866f062487c8503059614ac37a82ff1a8e104427284e9020e48243f542ffa3d2399214cc137118d00e601781c500b6140c242838d131e14a42f59279118624042a48f7b0cd20a8c102803927d20a6209bc64111fd03a607482ff066e071402d8485026e00bc81396730df2246c90d81d70c1504de09b8fe8866f03a417f81c501320e34110c2cb0d0103a617f8189014a0cdc6ad91af1c820a740748c8f0aea38840e286c10d0e081411083fa866f0bfc19b8575081e100c728868b2031103e2018f70866f0bfc19b85751eba3f7c3458e40866f1b0433f8189038a15d420784411c920cdc1028b97058e0ef41fd86878bda1a068f490288883110422593291a8e1bd447f84e509d24352207c6871ecd0bfe340818905fe46bc14e9027081e0262320d0a91216044217fc6890d02140c80a86410062156499482ff204d1a263408189014a1a246ad91af053a03a60748e508d17351c99484e517ed1a06340902509f611ea340c68b038a15d428183dd202e3dbc2a5c54b265214ac29485ed0d011a2e3448d5b1c991a262ba868909ca13f4202cf6f080a405a344cd471c9914de4e78e1084a300b42f78536834717bc04f403980725182088d41f2162546caa8842f04a204440d1948d11451a1e7ae839b1ee11a0647f890b2d3a00c402b890910da01dc127953f0a0653740868429291d19161df90288c8315d47b64441a53e0e6c728425b84b61102313c18926b5188e47f93288c171dd41ae45af84021654b5a45a19e561cf404c4575811a12a4a3580288a9700c448e891b071a2404854890b05f647cc24c90b12a36155c6af45498bd600c48f9849924f216e434088da895f47a479b4217a3d2386a109c51d042d06862f59278827b00c4281852b2d7a04f4a6c40e99c82103c7074029807e140c04f8029034203a4161821319ba3b1c9fa827f270a3a3477386690a3a12bc30c863d0a9257cc37a86fd1dd65cd43f38575243a3af22a4c91d1236463c854941f033a47ac77586fd2fad12be9fa8e8d19ba140c01491a90aca15742b185512166487425795f30dfa3bac74d8bd0895f247448d89312152502c34390b084270b0c04f85ef007e06840748ed1194e5b2c750891b12163b1cab3851d29e255440ce856d04251036adf908b037a4ed21e7c2c12da10b0e04f803f034203a428182c300b6380cb6594571236247c0ce890b10d61474a6e937f0ada084c750434d8a3a084a161c03f034203a4281809f1d1a380c29080572d96246c48f890b10d653749bf856d1d423b1c17581bd0c4e48d2109cc7b0bd2511490440e98a06027c02485ef058603a415a821325da05c486f84e509d2510c13f891b124642a445690b105a20c4422481e3024a4a8c00e805f00c248cc11f88d716fe1bca109c0e9056a027c10982c30d82083c281834d235e05c4a218669013e016c2f7891d1236247c49888c32152242c435941f033a10343de82a719aa0f3c957440da8f218747ba937f1cad0d3602d85032886307c48e891b123e0674480890b10d6103472f9479069910362f78ca70a9251e471540e9813e084c161850301d2103427d95f1201a0a9c322440d8bde103499894f081d317bc28184af09f6438c14e80e91c9a03dc81496cb082a1f9c48d86f5061512be02d85ef0d82083cb65891d1236247c48090a9121621aca0f819d095e3924a3c8622895f15249bf94791ecd0b0e04f82c3056a12bc9fa96a51e62329c3268efa84bf007402f825f047d12beb5285ef0d82083c281852309b2510c48e891b123e2404485886b095e3cc42a48e14895f148486f936924920bac2748053166212bc32585db0de50b0e04f82c30a06510c48f886b1e42393402b937f2cfa3db2161d3f51e41084e04f82130a06152c1614213813e084c2f790eb20a6329ca7893311f29085e33d84308427140c04f8213042e3d0c2a5c67326fa18ec98e85af13a9085e109809f1e863cc49be8ca7031a3bea109c2132d4a409427d848a84274fd404f85ef0d82083c2819443123a246c48f8901121621ac109854b20a6152473b4213a1d6148cad141a1807e027c0d0821704263a3477485ef0c81084e04f82130b4217bc320868a8b4313ec2818f450df2)))) (q (q (ReplayFast.packedGroup 6 0x96254808b004a00fc04880990072335c66e8743038a140ca3d85f91d1a0aac774838b0a5214ac2f686f51dd60d7623a87e7101e214433d86790f165d0c97342ab80721d0ca3d8e8d005e335c66d8057038a0d7406e94a100ea3bac09282aa84f74ca413d42ab8e8651ec74685f903565dec1af8ecc850f1bf414340f18a3a569a06ec86710d610a46444091813212a4012803f011600e404884931c06559c1bb8ee701ba3ba43848673077e14741e48eea81bb00e470184932ace17e40ac83771dce016c0e280f10c3203741c28eeb0bda0aaa1c2c4932ace4fd4084835f2b35037628184930072380cab3805b19ae336c37a8713131e33447758921123615642f689172152242ca7880bb154a42c4aa8864f021a361c06e86cf10450dde01c929f07363ba2194c3bf0a3a0f2470442d9877205ba155c6fb169d09eea358ea08123009401c80911da213547014091811612a4012803f0e8600e413d8e02804b009430884a9013e022c012841728f60312012c0990542022c0128035012221c448e96cb05420b6401a809110e22474439886b10de242c43b885d011612a404f84c50a061214155832900ae4d14ac994dd00ea14ac8cc81d704d609a43ba810d0bda0ddc2e1948e86ef109c1874329a8f63852155c4c51829075626293d0804b00d4281832902f617bca398ecf15fe21bc72f86f521524fd4798805b272242c40ce837720a6075481682ab004907561688f3100b6121425482bb0e324c7c339851d01821bb40b4816f07e6100418981d50d6d00961bb9053006a0ca4a39886f21523b3c72f93f51e6242c4168850300b605ec9c8819d10ea435c4558877122e23bc2f78aff0dea1c648f5851d20ae0094a184377806a0ca4a398ecf1cbe4fd4798850300b605ec9c8819d10e22474213824320aa0cde8f5905686530a84254809f023a0b64798430b857653fa08ec74328f500963ed85ef023a1ee422684e31042078c1f6810b00490c167a386fb1e890b6601a8503012246741c3886e811700e40458ec68367121416c408b860a022c25481b2860b022ca97946b1ed906ce308809e826f4db47a2408b80723b1c09b90270132022c21390151c9a409476781b3054215120d9c4a91d9e027c281818129c65294abb886f0bd6242c2148da91e4215b428f81b30dc24d42045c099006a40540228d7b0a0612a426a8305013e35fc213947302f617bc812887501162bfc27c8c9321ae40a437a91ad0aa215742ea86310f561f942fb860f09da212442783b707721e3c23b4305a02a13548b48f21084e40949d995d71ed90b6646c890b0d850b262f7817b15fd0b0e01c8ee8826f04dc80a4299a796415a121c6fd279d04de10b81371af635fc79085210486409435286730a0612a47269477013e0a649568f6c8533140c0c094e3294a265443785ed0dea242c81487e72d3a192c3754243813200d428184a90cfe52b4157887710de21c442e890b123a090c72684d522d2142404f96890dea5ba4bbe90868487140c2549477059e4664a6e809f205217ac2b681b312a503b633480ed220d04de10b8137202a026428e8d7f1af6090c35290248487135402d85030a4619fca56850910de21c4854890b123a02aca0f82d1033a1c7c32584b30ada46dc81496e92d5d073e43794e2834319cc5db41458c32051209bce4d00b61b042818137005606840b892a1272221bc439887110d6247403a8529039e19020d0c1370d8200ac02d850309523b3c04f81a10a5217ac2f69279205221c40478641030a219c806807508da56220d0cecf0056016c28184851236247c1c690a903ae21ac6aa94ee826f04dc01c8503095200fc0e28ec91d6e32f465f83850a5217b43224137826e068472642218072380a0d0c171042e4a844ca886f0dea1bf418587e7205104de7268503095204dc0e29477005104de254809f28d612a404f8503026e00b410b8221055e0684a5642219aaa354ca71887110c9085e01c8ec6826f04dc0158d151a2e3d7415787268343466443881a0826f3a5c01cc039011a12a409b92ed031200a209bc08d095200a409b8d47042e362c272852304420a642ba84050609088610b81370532023425483370051085e04684a9005200e409b95c3053215d490181891a8e13a410b8f21038a140c19495c305b1085e78e850300b63d9c16482d1143219fc281900d0f7a060c2048ac90dea421c3ea4137826e00e404684a9058604f60c492ec826f023425482c3026e04f414c80390a46480c0c4937d060a3cca09bc03903124df40e2813d0532083c2ba8f6f1b06405c6c08e4f26520bf409b413d811a12a416182990072480c09e8221042e3c746778cf11e4a0c347074217838a3c74707803b042e090a110c5751de504f690181c5041e140c02d813d0592088450c8329a652156401d88ff29b21be432042218442247448093291c9235cc6b783288593148c05594b110fa1bf44809029265247a4b0c413d8aea103c2ba805b06ee0b443608e211ece0b2409e95f10dea1bf4274908720510ddea5886f90dfa40a48f48f70866f362c82942d98aea103c164c503201a102410bc6fd0d0100e619b82c9053200e404684a90052480c0c49379042e3cc47a188c71206247c7a085eb02b251ba10bc18926f2480c2ba82171e66385c77e93291212240c436891f2d3e) (q (ReplayFast.packedGroup 6 0x511c06c4061807201840128aad05190186254809f0052035c1548503288e024a02fd333237100e61468ad30052035c075802504fe19fc01c84a9051e0cdc0b882d92a9605e404f814b2d1e5a1c044801b00c2017c6c292930b2a5ac216cc2b321ed0a3e01480d7051a03ac01c82d9066e0a3c1ad8eb92a950a3e19b802901ae0a34075828e866f0b641468ad30052035c075802504fe010c01c850309520cdc04f930506b6552c158809310de42a485882d11b464a0418c86f518d50d6e146805b004a09fc15996bb23aa1bd416894b0866f0b6401480d7051a03ac9fa85030552024c437887121522474858941f04861c640ce833685b30d6c1464107830a041a146c28d004a0e2416c43bfa02a0d561778f2085b3100c16c8f6d0a0600a402d80332722067406b84eb205247ac604902685b312a416c809f051a45a479042d981ae00a428182d900b60d541218f6d205200cc9c8819d2be647acb7543558a6200a216cc0d70a0617bc16c8871123a14b479096eb27965ba216ccb2f00510a3680a828d01ae00a41548d90851f12a45c3809e851b035c0149015026f19fc29182ef04c5035e06b828f1bbe0d5409b802504fe460c26a856502a644442d9806100be47fc1bf81bf05b20a3209bd3f501ae04dc01483f500523e547a18033011e0d762c2886e86ab00a406b8355051f409406bc025084600941ae82b7051e00a41fd83bf01ae102e0c2902c81af0d7409b80290072559c81681db10e2035a1dfc02504fe10821aec3bf06b91026a35809e86bb10241478025005212a40bd818506b9102680a802909522f5ca6b88711e422474b65805d28ce027a147c02508460a3c0148181081200a48be8f7a88130a3c201c029069b06047b6428f826e1b04012828f08464fd401480392ace0d345eb8033011e21bc854871921610d367bd8bd72acd0a3e0128423202a078e014952f1ed904de2548029026e0a3c0f1817b013e009413f93f5018a577c1a641e383c604dc147907c83c7009420183890806009409b827f0952078c1bbd5df013d078e0e28137051e4fd401480390a063d0c02d81e32076066c7ca8bdb29c600cc43b939111de06748f5816b20fe0eac3dc8d3683c704dc9fa828f1e8600a428181e30066528a0f1c05b004a04dc159840323060a3c13f80430a0634c42f79443183e246c491819d2152242c45690b12aa21354168856d03c60ddc21b87ed051a12742ae81ee86ab4fd41aa4403805204dc9fa828f06ab031482941e384fe57f422483f303c604942d9428f804a108c1aa828f20aa0fee8be8028851f009401484a9051e05ec04f435586aa00a41fd93f5005245f479a43fb97ae41521adc0392acd0d561fd835b09520094147809f00b61c24b308c1f12360674854890b2162546c06482d106a90d6e1fd8025051e09fc0148bd700b61c2401282b70072140c7bd8da30066538c9c8886f033a42a428e90b105a20c4ca18835b0fda3b0c9a343fb89520094147809f27ea00a43088f3086bb0d7404f43f583023e5209bc137077e40921e4cd57256e2c321dfc42300490e6e0c088d48717061406b434d830a05ec0c0903b013e0d347be4325830a0604a358f72826f40542548325013e04dc0148bd7004a54bc0c28f6d06bb40341a6c14b2d9d0ca62e38f40826f12a4192809f026e00a499a8262864b40543088028820f5b3c80640298952041c0e28028851b514c8d442218ce61c1437541758fda266a045c2c10115041e083803902ea0a341cd82210d820fea0bac17507350a364c786fd1dd5085e97f87ed0bc105d610b8743044212a404f870d08ea181477c835c820f0ca41c582210d8200e40838cdf19c60a347a085ed07ea3bba083c025042e0adc110867306520e2c1078031064a1bd41cd8039020e05d498a83c8820f0d340128217056e088433983290716083c01883250dea0e6c254809f0072302c99491f30932147475285510c32041c0a7925d068a1adc3f69130869b08841df839a86530e2c1cd822100720ca41fa8eef0bda53c47a0819d123a246c480890b26525544751856d06990fd601c8ce50736085c3a1822109520d7404f43298736085c11084a9013e009401c86730e120ca4147c2b70e1219cc147827f0e5a1cd47a9945526ca1f4c6d7438b87360e2c01c8ce50736085c3a182210952027c281851d0bf20d7477785ed2c0a14a21aec5f90e1a0d721c5c2170442009401c8503270a19cc384838b0a3a17b486a94e88737085c11084a9013e00e4a208e8c85fb1fb408342c38aca5ce2146c03100ae00941078503090a247448f8901071a0fd443591f3093202ec03b85570aa65042110c03904423ba2139c18b076e05aa110c2210952027c01c82731d1a100c77342738072140c77386f90a5624748c78bc304e63b32110c2c3073612a404f8025041e00e42818221042e335c746828d19b60bf4768428d99ae337415b820f09f20144928863b263a4c342c1859b051a315c7508701005a1bd410a852a8443088410b8159004a00e415b827f254605d49194405802a55521fac03112020e348f985330b72236a1f6c67708610e6e01c91830952027ca3d8ec6871b16dc2dd438b877e3b521c3c631093d0e1627c921886ef14742f443558c9651141fa816e855739649fa8f2c81231814941408b8e0a55f201fc0c506a9) (ReplayFast.packedGroup 6 0x362ca0782e08477146462188cd0e0a18148e6823b102d0b86170803920350bee8f4906a85c300e4a698ed922fa410a161c0391db1097e13f804304be4332155c04509aa1574649426185d2117c18b42218bfe14743398705210e1f9c11082611ec60bc2146c18b29d50a16247837e83a70ccc216877303a621ca137c253050909961608c90843b1acc108c4592261078ea2886b683b723fc2f58210839704740b741b38a3a50c40a1d2092cd1043e2f887ad0ba103c60da89748073534c01c80a5004a043c0a180f1004a22947704143818a412a08ed209286103c60878709007219cc012904b1f1a1474078410f804a408201cc025023a19fc01c80250952050c8108f3f209614849fa8dfd1cde13643258057021e40e40c294d710de242c258856d0819043e0128f3f204212a46fe825d27ea39bc02b864b05d637146e086c1090a0aec132944101323f441ac8205054205eca86959309622dec5e3931f10ee1374134826b021e217417041438cfe00e4012919b209504de468821c823b0b5c79f411180524bbc98e410d8f3a20a43e940278192009a078d0d50c4500fe87886ec807300e47a180f109fa19cc01c803f0a2610c2078ce8d007300e429084a9021a0bac078870f05da02f477384f70a7610c433c865f2cdd043601c902481e3009483840d9809a46ca01cc39300720094770403f804a3cfa01cc4f5091500a633982c119610096242850300520364015810d0222047401480f1030a06040b884a901b2140ca3b809f007e00e401285231f2a494498e84f901aa16542ce90c8823b00a41a680f0821b043415486692a2a46640a1886e822312a406c8503005251dc04f803f004a22240788185055640ea078c10d01b103760ce91ea81b300a406c80dd123a21c49f1811081bb036407880390239036601480d90396076c06e8137007e00e401288890365072e06e80f10072078c73e40dd81e204dc06c803f007200a40128111131e1bd406e94e310de10a465687011cf90446014891d123621c485494e301b203c401c94071c5d03c613786c101b200a4281828d0a5203c4a8c80dd05524f8c049887d121a507c0e5811081e3140c14685290bd60364078886e8557053c161428d923a21c413780d900520aa4a8a8093000a05c4306426f804a04dc01f9385007203640148503036621f448e941f0a5206742f691eb1cfd078e01f888900490476b398e7881b300fc09b84c50a0612a406c826f00723852083d441013d03660838137007e00e40148025123a21c40f180d919063864a7186670df2382c8e9814b1c2103660f1891d10e2041c09b802929c60a3406c82a901264d0408e40d98052148c254809f03820364155428d851a21c401494e3020e03740ca93de851b04dc01c8523038239e20f1c91d10e2041c01c80290952078ca7182a91c16580c20441e3826e12a4a20809f123a21c401488c5020f00fc09b84c50072140c2548107123a078c70b826fa886093ea3d809e83c700fc012898f0dea04dc15b8cb1263a140c29485eb098a00e425494430bda027c0f184751df21c020f1ccb32601041e01f8025007200a44388107036721c4a718e2d1952052c1c5903a82970324262805105660d141e497250c6a532a083c025007e13e431d802929c6041c01f41378072393208ec039005206147114107a61a037601c8e2a81773d4c5d6406181d639da01fc137007e00a4012850328ee04340b880bb020e0acc030862110ce03743204107826e04342548503005251dc04f8025020e018601f8137021a01841ad40bb805200fc09b810d00c212a42819477064a027a030c503005251dc015805b090a2f5c08e890b03ae12ac030830d0c81018603080ba826f00fc01c8e5f014a00a4062802917ae0614a9780391c420cdc806411d805223fc48d83292b390436014802b00ae00941078503254226544378873121621aca6e95931e0e01d4127838f021a09bc45b8949220a15bc39485b50366194201fc03f04c600a201fc137007e12a4281802928ee047404f403f851a04dc01480eb006e121401f805700c23d0405d885f12450186014850300c20094107861105f616f42e385ed2b3a23fc484890b036621b4a6e959324ca5a7c086824f291d00fe09b803f029600a40c2952f0072382c19b8e10829704dc2ec803f895200a4308809f01d61d0c0a5947b007d052e01484850a06535c43793ab10e224747a085b911b219942f685eb121612ac9c086190aa61d5c2548611013e54bc01c802518e20adc0a5947b1c16320c70d8e192d1a2e2427392e682970094107866a826f04dc014814b081600a40f18503254221c448e85290bd621bc09b84a928ee027c281890b29ba15b48e08f1c83c70a3409bc137029600a40c2900c826f00a409b80390a4601840f182ef1c2d078e01484850a06535c43793ab10e224747a085b911b200dc48584ab10e6240c012820f18e219c42994107829e041a0a5c14b03c60d6c01484a902f6027c147802486b758fc01441e383c60cde014802509521844147809e8177015c01480bb0eea1a12147c14f2d9d052e0a59014851b00e472f414b8052009425493ab0aa2184404f976303c50186281802929ae21bc48584ab10e22474439890310d64e049d580570e56301201cc039004a0a3413f84a906ee01840bd802881af))) (q (ReplayFast.packedGroup 6 0x5840d9900c885700bc00b832784820686355937a802f0d3400b41579b6e055a00bc0170a3219cc0d0832701de0d921e4cb2716522004596436581b605bc1dc836e864f045c0d086730a32036c8ac802f009a091401087f30dde10f40b741a1805e045c19380170a3219cc7a9836503420d0c0779397079104360868cbb08430bcc377410d93d204340ff401980321ada1e4c16f003248c21e2c3690416008c1224365822e005c1b281a087030bb40594365805e0c9c28c86731ea60d0c9cb80fb01de0d2c02692b90032498435b82f118421e74a18432786e20c9a114ccbb05e21bba0d0c017030e06820d9cb0315560f141ea8b00834300bc08b81a1236a032402692b905e206ca0d0c02f022e032402692b9064e14643398f532746146401781170192013495c832701b208a40d0432786ca394a114d1a727524cba0d0c519005e005c08b80c9009a4ae411482f1286219cc01f81a10fda176c3f385dd084210ac13cc4b70b610686017811705e214643398f53048209e40d0960684f30ea45924229802e058491740c7829e07da00bc0170ce6146406d90fa80470dac011828a802f00bc00b85190ce63d4c1a18327272e013401382290791005e00b802f0a3219cc7a98381009a10dc13c8281018e0dfc1968fe6818f018c0634437809a5c141228021041603f4b7a9398870314643398f53005e0e040269705086d0dd6231975b087650c2192d7a50489005e1b38375005e045c1a6801681b7111c22186ee802f013414593a9048a008400b80fd01b60c9222fc5950b0249b20a0c5950979048e7a98d2108e64734011d09f0045031e063857d028231e40914381805e013408b80c901fa4ae487a433b958a2acc5608ab70eb20e0419d88d3119e25144bd908f158619648d38ac7103654d221bc2450042082c24544279dca3e4c9bb905088431adc977925c839714640e544099d8a00ba1f2c55f2b750c4e3f385ff10a107ce28c86eb096a17a20e5c02f056e0f9208bc5190ce61c247a98743005e0adc23d811728d647a40d581cb0c721ab40f984291d860d4c89f87ed06561bac3d485e9207e058c25a845f05d306140c18ea483e706ac28c8f5302d205bc904836f23460ee40f981e388960c6a0e5c6730e123d4c0e58313086d045e23d85190ce61c247a98743005e045c0cd81e30d5a26343f687a905d20594201c5790bd10ba601785190e86045c0cd81e30e12108401782e90a3219cc3848f53022e066c3a181e3131a1fb465d816903720dfc225847b0d5a325415b831b21de0e843848409158a2b24563880d207d078e15b8709081e109c2144117805e0ba428c86730e123d4c3a1804d01924ae40f183f5005e1d0c28c86730e123d4c17480c9009a4ae40f1844b056e08fc00e8116879b100c5e783cd185a0f1c61a411781921d0c28c831b062a045caaf81032ee612762ca9580822f14643f390ef022e06e4b64448f8192013495c83c909174e8c07e41e381920adcb4681e285d31c2417481bf0365078e59281e288db3bac062905688bf2e445c183d917190cae623832b188a191c4068c4c86270adc38483670626239c11a86b6886f0adc35b9151086e0c6a225c27d272e10ca220d2f906fd072e21486730e123d4c15b86b7048210dc17481a9039510de2b8893d1bd510a633987091ea60adc00a8021019a034411f82472b7609f42b88bed0fdd109e15b86b7081e239c13e934688430adc31c8235227e0c6a207d3870d6d102601782b7155e0f9455983df078e2b2449e8ab486271c241748312880711246148bce87f715c411f4313a86210ec18943f5af8a116a1f2c70905d250c421d8316823f047c9cb926c879303241a193f9270e4e5c22d86b6871721ec05543778b1e130a017c3dd005d0dbe904962907750b860da87f30bc900be017803920be00bc17094d320950b860178ee105ae00bc81042d7abce03120e3c7b909c611340ce8cd307d100be04c81c705c2393416b81c7005e0b8406285a6838f00bc16b81c706de17bc7d783772a5e0e2c6388d7d054234ea1c5d46b1df50dbe16b81c7005e0ddc249836f04c50ddea69901485873ebc2498ca304c5071e16b802f0586071c2f585ed018a534ca88905686df00d428382a12331071e161802f05ae00d41b782d1038d0dbe06287090a320b8433986ed0cb20dbc8cc829d1ba10dbe28394d31e610ca65a7880d16a10b5e63982c28477177426142198aee15f411d41c7806a081415091c32332071c43b402f858631cc01741c789ba4ba2017c2c305ae534c7688e8d0652543c02a802f1dd63ac42f688952cc2515cab58ea1123a247c0ce81c7039a23ac480886b22ce31eca22849900ee0eac766821907c90ca619485191dd617e42bc85ed2a464c62194c6052a210b5e1708e02858700e4161836f203600d401c82d705d61c241c594410bda027ca39817b10ea21c49c090d7123a3fbc1bb832887270aecabf42d780720b5c821438b834241aa1b7c03906de3b621bbc2bb20690dbe01c836f018a3c7c651952f013e51ac7b4436f8072534c82142e1a7ea0b821add3cb20d50d6626795da85c3503c170434d80c64d3a19bc14323450c962c3926c85c300e480d803920be0b8401c83251e710ca630c8c76864b026401c9507013e3b6401a850729450a7e7f0829f20190c3630c836e85c3) (q (ReplayFast.packedGroup 6 0x427c2b988cd0b1216440ff4123822a045c00c807d03ca439c00b802f0366031c9048122836740fc17481b3156e2b2411683d5156507968d391410b1e23320d9d03f05d2056e55b8ac907b22aba091d15906d600bc33980d9034205b400a8021048e11542bc9140822b00bc33986b509f201f428c8117002e2af48ac8023072e0e8c1d283690032439c107867f201a06cc90483bb0dde0cac39d872f05e20ba42b580690172058409140b596c62d844088b2680fb006428c802f00fa03940178017003202d428c811700fa04540ad81f103ca07ac9a3816f241215320adc02f0a32045c00b801900fa04540f5934726b502d605a802f0a32045c00b801900fa04540ad81e703d609049a3832102dd056e05a802f022e00640f6802f022e006403e843908f20e5419340b5805e146408b8017003201f408a815b016907ae03e81a58ce61aac228415b822e00bc28c8017003201f40d5811588fa32540cd8ab701863ee40728ac907aa2acc1a98ac710223f6a072c6a90d4e0844120407d8032005c08b851900fa039408a922903d607d41cf83752471045608b80e5002e006403e811503ca07c4946411f86de1e941dc8cbb220104560728117002e006403e811503fa16941cd8ab7158a2b1c40d9028822b039408b8017003201f455e8673022a056c08f40e5822e005c00c807d0a3200bc0d280e503ce0864bbc821c8433224c33986b70432330c1ca8374843310149d4816f06de1e9421a842081cb069400b80190a3200bc10780e522a2246412086b307362a7c5598ac7298e11644bd92ef119e50dc55d40e5834a045c00b80190a3200bc33986b50d6e13e414e80e503db05a40b583210809039603e80db03da11e41d080e507361a6208fc5191ea6036c1bf811f0b2245020d2c117002e006403e81ab0169044e65d91750ddd02d62fc81fe80ff12e413c407d88fa32540cd8ab701863eba00cc019016a005c03e807f02b232540cd8ab880fb0064031802f00864bca00cc0b50e0a045c28c8673003243d41d1915906e2008a00cc6c10cfe00bc1078117002e1fdc38280b5034a14643398f53043207ac2318473236a2af49cb8019105608a200cc6c10cfe00bc10787f70e0a069423181eb2452088400c811300f9088601786b70ce62af421542198d8219fc017820f022e005c3fb8705016a0694339821903e2079411094b504821acc94742218e0a214c42783530fd21f8c20291a0843300bc38286170a32086455e838284331b0433f802f041e045c00b87f70e0a02d40d285190ce63d4c55e860510a65efc22085932281069664a819b15822b147268faf20423db437f889512ce23cc3154123aa9e0cea05ad1e9016a005c017819b157a1c1430b8519070502d60178ec5005e1c1435b86730a323d4c00b81170886111405a822d045e0dac8ac8123034a0dc41e241a5a34e0cb2091c67304022af409140b5888a146400b8443005e1c143398f530c2e083c33f8221043206940f3846308e62af49cb80b506a6163c2029141113902d60e286c110920cb490487e30496450432c85830aee1d143a3838108be24fc05a8b5a88bf2c645538b5916ae2d2c567838f0ee233845a040b5927e2cfc5af8ad1155202d45ae438195ba24fc56f41a58a3219cc3828f5303fe214c06d81a50b1e1e3c8a08abd06fd086600b8221088a1464221802f0e0a19cc7a988cd065a0d4c9d4926d002e00bc2218617157a0862196c8531092079c904816f2db60cb48e64221888a146408b801708861c143398f530402118c2398abd0702088208fc8cd023d111600b860508871c1464a819b0bee2ae48e4859b15ad110642788530fd2487a21dc0152e390876017851908760874b3f443b805e10140b7439bacc60e6c0c18ea0870719cc7a987c70f820dbc1c144378a324ae40b7920906de1bbc1dc82f0823b14640b4816d257245d408e442bab8a05a4091840483f3316c0fc8c5f103631020fcc8151026203461f40e59f32415c8f88eea816b042c3174017816a053c05a8187002d031e5b580e5269a2ca200bc34d022e005c38280b5005e031c1a1842b03f2529c100442b805e031c1a18117085610dc036828b246510de28c83590cb20a2c22f933e8857068400b43598986162425f434b98322e2c60d43378a320c9636e8358818f0d3405a8187018d08ee28c86dd0475031e08b802f009a02d406391590649091659b87f91675082e4768ac8818f0cdc3398117005e013406c80b5002e1c14138820b048a439c063420b809a00841058c8a866f02d40da802f18f219cc08b80d9016a005c13883368203159c0804337809a032495c97cc81f7300475f8c5f0ffe30fa079c77f1d5902d61a680b481b314649e08d08816b005c017811701b20d0c05a806d0516068491940b5802e0364017834b04e202d41bc80f321f603bc07d816f07723082079c0b506f2005c06c802f069609c43398447087e482c07d928f0d4e1ea461040b5802e03640178343022e09c402685190ce602d48da8d0921f603bc07992b9088102d608b802f068602d428c86731a1209c41a1804d01924ae459240b584e21464a6082ed0dbe02d206cc017005e03640d094ca81b3045c215802f009a19cc21b80c9257243d406c849d066e114221bc117085600bc02680170e0a11f433980c908a24ae435390f5088a) (ReplayFast.packedGroup 6 0x2af47e682c1003e1a9c03e936b01b101f628c833f29965cac36e8c7d2345007e01780170582006455e8fcd0c2e146433986b70f9a1f143a2857f2282178c06d8b25005e005c04180190582022c03e83bd041e0cfc00f90288043005c00c8abd1f9a008407880cf01b314649cb85790bc608ec2f040cf805e0b0428c8265067e4384a65823b23cd01f689381e50481008601780170032022c04184fd157a3f3427c82c1077a185c28c820f0d6e1f343e2807d0e8a15fc8a085e305c206bc1bf8265067e119c87a82010b5a05c42a8801f1dd64eac82b401f803e2d3c5b0881d164d007e010881f10322ca200cc02f010613f455e8fcd09f2146430c86390d461ab406780d90af24b9c2f08bab0fda56ecb9d90290032007c12b40d98d5a1a8c0178017157a3f3416085190ce615e48a085e301b631f419f822b047a0a12067c02f01062af40678fcd0fda56ec2bf851912b9033e35185190ce632ec8d186ef260645d2041c02f0e86036428c86730e123d4c00b82c10c2e020c35b97fb0f9a1f143a2857f2282072c9cb837f093a033c2a74083805e1d0c06c85190ce61c247a980170396020c23293972f8615e42d1914106fe03bc3f685db2b76033c97c40ef88ca146433987091ea645041bf81b903e5020e28c87090e8600bc160831b010608d421440d988f600bc00b87430396146433987091ea60b0430b80d90d6e5fec3e687c50e8a15fc8a08b250bc5036601780170e86072c28c86730e123d4c16086170c72036423280ef0fda1d14761857f089615cc374831481df3d4c65d8b252345036601787430396146433987091ea60b0418d8083046e089c2b881190236178a065c031007600dc6f940c78a322334621803e810b3f6c82b85cb1f31020e28c86730e123d4c3a1802f0582072c0f1407fa68e48cc0a0854e80fb449c3c88240807f4e5ca0e837e80432d4489c8b0680330ca45a94017805e43ac0178519022e005c00c8043010a00fc017807f0d421c1423e8020807f146400c81170ce601f458e802f00c601fc01f407d8a3200bc00c8043010a020c03e408580c65a142c984cf0979020e017807f80864a5203ec07d005e006400b8c95033610246f680630086083c267808504622adc5578ab3158e0f4489c407d869a006201fc04308ee480458a40218e0a0cdc0914019802e0064351937a803300bc00b8639022e14643398021003200fc58e807d157a066c89f802303ce02048da80cb02dd01f608b8021007e19cc28c8b1d1a22006400b802f009a326403f9779018e01f203fc02f004200643398519022e00fc0268c99004601fc58e8f53002e0fd40178021003219cc28c8117007e013464c802300fe4ae458e8d111ea6005c11f8103003a0f9458e818708fa1f8c37787a902c20bca03fc0ef010100fe01085190ce63d4c0178017092200fc0b197231d8500fe08b802f002e0364041845b00d218e41a8836706d237b41a985190ce600840cd80cb00d21464339816f007e07a403f40d981b2005c08b85190ce600842488019079a05840b191b506ca032e904822881070064010802f022e013464c808301de00bc1a185190ce63d4c00b845b06ca4e5a041c0170196006406c83cd022e00bc02680830041036608b900c810719cc0648161236a10da03ec02f009a14643398f530d5a116406483e50205008600b80cb005e006403e80170c72008489f8117201a020c07c8b0f07c62ba2041cab3155e0f7c5644081802a5b8a010c017019601f400b80811bda00bc11e81170032020c806815b192a07dc01081650239020e08b801901064032040c1170032005c06580812019032e356937a80fb006408b802f009a326403e40c7868619cc28c8b1d08ee04fc7a992f5272e18e406389e902260432063c6730a322c747a983430ce64e5c23c845b01963304add40838106031c1eb83cb1625031e57583c315d9020e55a8aaf07822ada011d159073a008a040c98b022a2adc1e88ab280fb14643398f5327f2123a010c5190ce618e40d39321092257140b49209023e0054010808106a644fc03e4081847e0e941ce807d8656212c8144019802e1ac49bd401780fa00bc0218019002e045c0ab8083034207c406c822500c6020447383530a3203cc22e8337018e0c8462841a1834a00ba041c01702ae01f401780430032045c0d08247010607c40d986a708f506ce0178043048e008445481b30481020e03184cf0106164c4e841b3805e0a040d986c508f906ce0178519064a031a0d0c1a102ad031e06381b282af01f4031802f002e055c04088e7034a1ada040c04305020e6404041a580c6010c11692f282af146403e806301e600bc0218017022e19cc0d282470042103c0cd8157035610da0d2c02f00fa010c00b81a503da07c694a819a83db00bc11182810086146403180f30ce6125468996fd023e036c0b541a5805e01f406cc04300c64bca03ec0d900fa1a9c9bd407d80fa19cc28c8117002e2af48ac8023034a066c0d585f921c107ae1e481eb103620245b441eb96c220145b241a580fa19cc28c8117005e2af48ac8023072e036423d86b308764e1a06cc117003201f40f290e701b24824091c0c72051045657697bd15f9036600b81230336045408b801900fa4564873836b005e2af428c867301b206940d5816f002a0084123839708aa))))) (q (q (q (ReplayFast.packedGroup 6 0x55ea3a887521ae05ec2f7903120b249a4a3b414d804a410c08386c1004a055c1188fc1056e146c03481ad26225304237827d029a0d0c84983a906ee47f20d4ced10166088472f81a928ea21bc8548225040207a20d4c22f1cbe06a410ec21d254108c6015905324ee40b2117c523045e38d47128e631c2600cc00b8e610fb25f2417f422f8352089e9508871123a00ac29190551e623f0400b850700aa2f6c8299391059e06744bb846c8443089c1108e5f045b1414a3b422bab0a3f02113c025044e396caf38e62844f041c012947510ea22ac11382eb208608a62f79241033a42d47bd4227a8ea21d445585ef004a3dfc82382239aba42d2083c2232bce041a111c02504223f12059c0b31da2088c2f7817b161a5b3c0c795dc844b148c00b802b02f6009479890532086141c275950f08d9088e1478fc084433f0410cd585034907a67318f7f00e63cd2059c0b31da1062e8548cb4816702cc0c58f7b0a0a071411985ef1ac1062e0e28233004a148c0c581e91eee3dfc77a8e25002e141cb13802b1efa06742758579236e3e020f4ce5f1e6201ce2f7812d244e1124a718871123a21cc435886f215200cc02a8507237601ccaf982d125c1062e012818b1eee579c7bf418b804a4154175818b2982396a0c5d4e310ea22ac2f78025216a0674920904281673b443a180b3004a0acc0f482191f82062cac290451eee0aa40c08aae843308641108f7d18123bd2110d4e3043b21bc85482008433384c6048e6083d33f04b1f802504221d0c05981e8842356140d39249208d07a67bd802520aa07a4283949b1e5d07a6019905309d647a482b40b383ee3f0428280b32c7e07a4a71886f2152397c100d3171e6107de29180e483d33bd4b0b8e2481670094159815701661bd438981e9035a0cfcbfd86a1051907d63de8625093607d448384e12dad07d6a7c849a8237474c270811a83e722148e341178066045a0f8c19d236d07b62828f2482ff0ccc0bf80e083d300947bb95ff2091079ea07813e83cb563c95441e38faa355c3e741df804a41a20ecd02103a700940e5d40f203506cea07811e835f062c0fe40bf817e4872080c349020106a60c2965a834b009482140939546024a0d0cf21204e4af404c4175ab524654a5641658df22bfa0b0c0252035056e3be84c082af4f046cc41418062575209fc0251e7102de05b81d882470094833411f804a3b6208ec19523b1046e0c290d905a5033e0d483b3019d046637284c2822f05fc0e941158ab2174c9944113a5be434c2b541118fae192431e84a6821f0adc191410d855618c41c240f980625af2079c017204d03c623e80c3187903be26d92fc81670c2c17382e3057611a418d93530ae202cc03293151b5e10cc3e283e081cb005c82a40db84aa25bc14440d980aa0d7a067c18b02d502fe2fb9730817716dc087408b8a3a05d2042c18713c1020e28f840c80530dc40144081a9a60cf201cc777218100a61bd93be802f00e400b8029203500be141809e805300bc875802f056e00e400b808b010a00a43e387cb0e0a19cc041882b08e2020498a86eb28620974181927e810700bc15b8039002e022c01487050ce6020498a8f53010626241758dfd0636096405f4083805e4e140674029805e43ac06c8039002e022c042802f0ce602ec27c9385263a014431d80290a42116408892ef01ca1aa42038083048e4cd412e86ae805300e400b802f01764e1431d80d90116021401486a9070a020e31d8051111245441208247073a036c1b59159278900a69c2811100521ce43ce88930cbe020a05dc0170072022c077802f0176406a072c6a90482101c07240bb8a4219cc38482b705d602ea077c039002e033c80d40d9805e43aca6980d90072005c80d40db86da0df414540d98a3a19cc3848f53005e0adc01c80170116033c1758dfd0636096433080bf84fa02fa067c0170072008a040c039002e0204045d1831b55021601c8017011600e400b802f010a020604086a308f502060178017007214743398f531d7a1fb4add973b07ba18ec30c8080816b027c7e440b18bf24c0a045c7092035021635b82b72035020e17b86f081033b6482193771f0901fe1228b3880fb0b9412f40239db203148214017a81e005a010c51900c603cc26788cd2d15007e3e283b5083100660de83f2802f19cc947802f002e00840458083003201f400f847f0af2077a00cc02f002e020c55e82c10042006430b85190ce6008c03f80810d4e15e48a0828b048248cc1a380f30e8a0edcb9140818ce63d4c35b87cd177101fe16085190afe4504145807e804700bc00b802100320b0428c833f2996008c353857906b21b7463e85e880470084017801705820cfca65836d157a006430b85190d6e1f343e287450afe12f42ca951c804319cc94780190106146433986a300422c7401185f908fe20d405840238ce61464017801701062af40118b1d00320b0419f808107e6176c0de822880431464351802f0d5a18e40428373010645540109028810b14641b984fd003e005c356802f05820cfc20c85190ce61a8c7a98abd0c76186400c8085076e56ea042d73b2a3a165c0108085084d008605a8021102a206c5b3402196522034595401f8bf2006623d8083002e00bc00c808b0042007c03e847f087225d203ec39d04c9007e00c802f002e) (q (ReplayFast.packedGroup 6 0x233428c85f90af24b3c1708657028e085c6ee403f805e00fc025810700e6141ca3b80251dba3bb427c80d480e7141ca3b8523002e3b9a01fc02f007e01cc7ec8507004a0364a3b8edc81b301542838ee9005605ec9c884eb033a23048404073807e0154283802f004a01cc04f811f005605ec9c884eb033a47ac8354073805e00fc03980d90442089401580550a0e0264a5682af10de5f24854821d015108960158519098e310c7ab814b0aca19a415495151f72455c43b87bd0721088e15497c88443141ca3b40d99d62036428384c71d4202640278565094a186406e86fd048624748c78c5481b3146428384c718863a840a586691d9a0a9c33680dc80e7009406c809f00e63b6206cc02d00aa141c06c818100e64e44275821d833a23047ed40d981b23ac206ed50f1dd500fe3a1802f01ba3d1409f803f077a3a344a592a1056221c448e82cf2a1e3d1a01fcf2b0a323bec68384c7009e03240c788cd068200fa06ecf45004a3ce40698225013208740cd8f2b0f7a037210ec225043a0a7404c8e8d1e1252b42f7812d10e2358c48e819d059e47ac7a3421d898e2334111821d077a08941108e8d1e1252b42f7812d10ee489c550885d0892540460142258446034c33f822503363cac3de8ac90faa3c24113c5ef0a8108961078223077a0acc1104223830205dc7424221843a2abc2638e8d1e12538c2f7812d10e22bd4550891d0b4a16341678afb24da44dc0358ae515d108761548e8c805f50f40174219898e560c4658211a59e01b498d415d898e55e446584fb259e084c2aa402f8e8600bc0ae8d0f0a460094108821920da22947c4421989f6005c6dc8f87259615a42b084528423084483e88a51f2d084627d8523002e4f9c7ca41f7802e419a0aec04b01b2041e7ec8523002e3f5a06cc02d0bde04b4ab540d5810241f2025c5231e8a005c7a1402f8e86343c01785010a06141c06a80d9009613ec2e68efa8097141c281804b1e7103660598f38805f1d0c06a87bd054e041c06c809f034605f401784a32885036606c84fb029a4f9c7ab40d9805a012c04f81a304a20362025c4fb0662145c15387bd0cd215e426384bb119655e462186130c32158c2ae92ff0376114c3d185e11f5617ac025410789f64a5c0c68025020e3e147ab814d8bde131c3164107804a00b4059809f03460366096956b1e71035606a8d0f004a40d433f84fb098e0cc496788cb2af2184c96b40d59a1e009429184fb0e8602cc06a90371b1255e410993ef08a102ce27d84c70a2e15e44659579188618f42ae95d0804f009c72f40a185b619bc0b4816d033a0eac0ae85ce804f02cc01380a1240604f40c4937903ee041c799903b01b23fda083c6f9027a084410c8055020e06b48c8814c84333c9c0c1946b1de9084637c8189158a06ac0b4816b002a482404d809d23460a7418085ff084a2ac416d8f3683ef571c00a9694814302cc050802683d314140f0c6f90829028605081e11192414a0f0c1e91e62078402a835f205907a67e081e90df607dc0c685ef004a3cc40d688811156410c7bd9057216a08060ce88c083ef028404c848d252d078636080a103c2083c0fb86f50df608043378205035a0b6c43e88c305360eac0c882b920a646f40b6420183220ae47998f37114a1f2c084846b083e4464b10896f072507de0f48f05035a42a448d95a483d31414af9891b215206b479841e18142026424695f0835b01540b2c2db2a75028629186f9014207045f48165035a247428295f31f8106b68c788c30c0e40acbbe94c082cb2fa429181c102ca06a6639809e82cb1be428285ef2be62474491918f115a0534976818d178640ac1118f72829b2f0c7f54107854609b2050cf310df21414360871900aa54ec0508fc0816702cc72f40dd841e0ccc0c184f0816703740599054807f4fe401f40b381663cc40838025208636746d085792e6a0a1c82b4107820e037682a852301b9041e01380b3020e009482a904301323cc409b814d1f81055e15a80490192063487d971b27f24ae40dc83bb0e5e1ce4880863f2d1905363348507205a0a9c336950f20ad04de15a8654820f526c09e80251fe1037600b90528167009482195e720a9009e7688e5f020e009c05980dd029a3c447f58133830a585a072c5ef02f6059206ec0b304321414a3b8fc08167041c01385230166039404c905520a600ac9ac94ad10e2247409b82cf08da102c798805501ba4e42059c1070a4602cc7e080e520aa51d4438891d10ea435c0bd902d20a617bc93482430531041e72f8027020e04cc04c814d8f6e3cc2099c1070266089482a4133820e009c29180e5026504de2838f3082672e9c8e18871123a21bc82a9053059e42a47988fc120ae141c02a80a9033a25da083c027020e1414a3b80250456027c7f8866f0542470c43b885d04b5041e0fb905520a60694175810728ea21d4455817b0bde0294114924101a606740f081dd026604aca3a8871123a21dc42e88b300560ef404c8d9d1b420abc16782af040a5bc41878d03049a23e409b90a081670094108402781661d0c0d48ed11cbe009c0a6947510de42a4112820120a905360a68027205a061410e414d804e102c1134027829a08b40a680252086013429180690a36055c00b972d0c86009a0abd47510ea22ac0ab82eb213a067481684e30531) (ReplayFast.packedGroup 6 0x51ec2829477035102560088027004a3b642bc815b0b96020c7504011804e031477480270022031408f4011804e031474680270166526c24980110df63ac4236820128ad004602a85050062120c29596bd29b2050404a891d1236155c2ac8553071e42a494e953b02160b7402a8eb119b6521c26680108167009c059817501d600c429180251dba141437c80a729b2027c2ac93411d3905d60758b4d0062120c0128edd1992333474586f92ce65af4a6c891d224623948c78aee8167009c059817501d63ba20bac0eb0a46029c0add5851d6102ce01380eb1dd2009c0759673123642a4059413ba5f602aa08ec0a71dd1039615491da81ab1dfc0ad40b39dd206b4746404b887a0782013c02700963932040d6950161012e01381610096009c80a404bacea012a039c4f90cee4c041c3404b804e012c039861d21c6148c00b874301660b1a025c02700963c9408e80728097009c04080730c3a148c09d871b204a145c80687430f7a2d8c059804a810301cc87182c521d6403406a902680e701cc0408ec71e42141c0158523002e3ebc0bd96270592067481288c12dd1020601780731d8e00ac04081751e463c940728f0082eb00bc015813b059208e47d8402f8a0e07b2013c02f004e00fa0a6c0251cd900fe0128e68804f009c0179675007d033e0bd81811c3900fe01f80cf0c3a50f473c81211cae053471d41218a46005c73b410fa63a14e408740c7898e031a067c03f019e01cc7018e79024239dc37e950f1cf5048673b8e150a0e38ec154968880e71d0c039822a819f148c00b8e78807f04743a18e03007e048404080cf0bde38ea067cca50a0a56dc0678e2d18123852067c517288a06740ba80cf029505d6282852d123642a42e7817482130f6c084863726c105d670b81751c1907de3378b2081db014cac140db871a0ec201fc03f293632540cd80ed03ee1bec37c80db1cfe089c71e40db807e526c076850509f238ac01983310cca036c70a41f78a0a02040fb90fd1c66509c71141f79c7a509c71640ed807e32540cd8df50bde2afc0768ac50df617dc70440ed9bf6020470287bd159220f43ea40db9af25eba01fc04f0d82131c2b280ed094900be013802f01b659d401f41e187761e9c21840db807e036c08ec4c711961b0408e4133ab52255c66a411d898e03b6108958281b700fc28280db0266078401580ed023a1be493b82c91e05047601f80ed01023d0a076c03f01b604cc0f084a901da00fc06d8133023a078628281f71d0a3a2410f81e11d1d087e7448e8502fa131c9d9925103363a0c743812d043d07de0fb86f9098e08a20fbcee7098e494406a8ecc826700fc3a181218d8208aa08ec4c7023a49440fb411d826640ea06dc03f023a036c0908e8d0df214141118eb0824312a407640db807e036c0408ee681b7047401f802b0a0a131c09080db05923c2206dc6c1060a3d0c6f7919f24a2036a090c4c70f6e04849288098824300ac282866f035a0b6c3db887d211221c49509475159635340a58fa8823b0474090803e8457131c28b95830af217e49678c4300da197439c928d0bc206d43fa97c3028e4772090c4c70df212a411580ed8df2199c282802b055254548ed842510ee21bc43887bb0f5e46c44b2885d123a5e0cb60852d01da003c2448487052a5afc48988dd05aa265c4a787990ca61b4208ec03f098e0474090822b9d1a08a63378505035a0b6c44189650da6192c9674121898e11a437a86fb1dd63b9c30287cb27620aec928885302420a3208ec11d010313e404041f78f6e026208ec11d262e3d0a08ec87d10e2538c7ca80c9023900fe28285230e8600fc0fb86f90452438c27d829d057208aca1e82298a461d0c01f822903ed08ae04f81a3221e18a41a741b188d2069c5f58067028e06c400d969883ef07dc291947b038107de0fb932520cd07de0fb8ed8816348bc90480b08453029c12741f78a0a51eca3b809e807f00fc0fb8229004a3ce428286f9013e088e11195f2845350f408f41f7807e00946048f38807f00fc0fb80251e72027c112d6610447246c110d0a9035907de01281f7043b4c9476c41f7a87a3b6a01fc03f03ee51d201fc09f004a4ab401f81f7804a21bc85493171e71035602a835f013100fea718f84805f009c017967503be00bcaf38027005e00fca49811e807f00bc06a803f013e00ac0bd80d9004a0d6a06ad441004a5ff2025c4fb08b21924634956c807f0094af3852303ed00be013802f007e03540258ee90056009402a850720d217e4a168f9703025e849c84217813241ac15797c8820f4e3498f404b809600fc3a18107004a148c00b807320cd041e01580250a0e1d0c28e80731b6a041c33482a921121c3423a89df0fce0c4c16886ef0eba02fa083c22320d5033e2638c428097148c00b8025007e00bc3a180cf1db6339402540cf80aa00fc0178743004a141c2fc8217020e17b43da86fd0a5a247448d918f2152033c054819d2ece012c75d866905461a4a067c025042e041c37e80ce842f17e438684751df2012c76c40cf804a141c08385ed0a5a2474067918f17863b32067c5f9019d041e76f8ce70095033e0d596952ece09cc06892ab0566033c4b4969481ab009c01f80d51e8903be159974e81ab009406a8f3881b317b43da80ef09d503563a180738a32131c621804b898e))) (q (ReplayFast.packedGroup 6 0x2c628285ef0a5a2474461802521c60ae4b5280b11ffa104c81d40b18a0a17bc296891d231e24c401284ef206900fe0138025007e14142f7852d123642a408f82c90002321201fcf3b007e3a2a050c1f7013101860029312807f0aa4011402f80c6132496840238bde008a013d40f0021008e29796028023009c0178023007e01840088e3b0b960d84715409d85724da4009971480c300fc01780230022009c04e80611c0502762918017013a148c00b95bf031e0324a22819d018a37d47038df1183e0024050409d81960274a978e1d1942528a04ecdf50b9637ca01fd49b002200fa017c02700220274058802f1c7603742e58e2a81bb395c064818d270e05f409080b38f7a2b22017c0111cf202cc0138011013a02c471d802f01ba037c2e58e2281bf03a42ac80df1ced03a60f48e2c81bb17bca3c819d01ba14dc81d818b0b9d0376a3c819d0a0a05f406e40df8bde04ca06ec5ef288624744918931120222b40ee81251396154466a84971c2e000460f40b3804e0044011809d016238ec15e9197004a02cc2e58e26816702c401182bd232e19fc0138011013a38ec05985cb01d102ce05884fd066219d433280270022008c04e802f1c760af48cb85050b96510c7118e0b123a246c16d88c3120242a465c80ad2a76387c0ce800900a6000414d8499075618640b7940504ee4d1a017c025139e06a40178c731cda07a473540b1813a008c0088027016602c406f8e3b1c0605f42f78523002e543443a887121ae2474a9b8e768163009417580b129823952058c0b11c0605f42f782eb2a1a21d443890d7123a148c00b8025037a4904a9b8e6a8167008c00880270166037406fc0c51bf5037601380111c06037473c40b3813a00440138e3b004a147c0de9669241217a405985791bfd02ce28f81bd0bd202cc2bc814c816700dc28294a28163148c00b8df501d638f204ec0b1031206ac3f58169002a027490485f9234502c60138011004602c405940dd99363852059c025018a526c6ff402f89fa147c1f681bd17d248bc9ec80bc80473934008c02f01ba0044013802301663ebc2e58f6c8167148c249815b077d008e2918017005e037400880270166037c07990eb01f2042c9fe80231f3d042e0118f5c81f33c042e58ef281e703e427e81bd01e60cc207cc025013e172c7b440f38a3e01a42bc81192481037e7d985cb1ee102ce45280dc805f0044013802f016605842fc8025038a00c424187430af2450417080df0a0e0154b9a90290bda1714294956b2632247448d891f0216240485481d710d6125c24c953b18621544ada824d085e0e3c44c8363028e16b48938c2e81bf148c1aa40b38a460bbc012949b203a3c7c059901e805f00bc008852301e500be0088523002e009c06e9203005e00940e2803129363c7c6bb8d7500aa51ac7b4932911fe2424854886d253a54ec9c182df05ba04c409490e481bb004406e80271d8e037c29182ef0585037e29180171f5e45cca3b40dd80223b1c013952f004a0044a35949b1ed101fe3bd80de802303e400880dd004e2fa428f80252cfa06f491791b5017a482499e809f1b1e17a42e585f70b12162c03f8f8a81f3004490180dd8a46037400b80f91e86009c00880dd01f2055c0ba813d0a46005c249954509022ccca4d84d882af03e406e8011004e064c09f81ad0a46005c249836102ad06b604c80270062124c29180172a8a1264481891f0596241486b84811e1217bca218f4709b6175c79582a30bee0ae45f84193808e064cae385a081f3148c06e80170022009c07c815b035a3f5c2e58f94835b148c00b80252936419a07cc02700620374008815b035a03e410781e103e235146a481ed042a55342f5951083e300c42e596611a4a34a410a41ed9a8a35247ed8215059507860128031013e172cb308d1b1a3a08520d6c0270a46005c008813d0a0e00c402a80250926120c29194990132120424c8bcd0b922ccc47f826b04d2136485481d70af24a74a9d8b45021610bc1b140f98a0e00c4a4c809909325af407c88ff0dfa027c8548fdb0af207c494e415b8a0e00c4a3c819d2aca4a74092887d2f36272a07cc5070c4a231c2e488ff120642a448f976881bb0044013874301ba03e47a241418312518a07cc15b01f205020bacf090b963bea0a0cefb112a3c2207cc8a50282124c07c86192a8a0ad4b468047004a3ce46839479019206e40df94ec81f3141401880f92d79056ea359009028314140188efb0ab2536407cc6f91e850376013801101ba03e40a0815b114a3f642e58f9682b73f742e5945726623e6a0a0c0270022037407c8141044a3d5c994822111fd05064528fd728f20674a2b40f981663f642e5945726623e5a06ec03101ba050483e82bd1b7e03e20a0c0dd0062050415a90eb032607ec9948f948283008c04c40dd806202cc06e8099056a064c07cc1fb26523e5a06ec5070c4a231c2e48903024a247c29485eb292102ce28380310906199c37c96732246536407c96a9123a24842df918f12ca5ed4bc188e4812b09dcb38402380aa2f52008c5230022009c00b8023004a03ac833802700220b5c011c01100460094af38ed88047148c04a8011002e3b9c012802709263a3401180311d62336c66b9661042a0a1c06e4095804a009c249949b004500460088743012a02cc63981de8167) (q (ReplayFast.packedGroup 6 0xafc5c242658a4a0986274870b0bf61f9c4bf978d1745097e8e7940a80a31164028425d89d219ec33c92b7094d07ceae4891103e6179a12dc67b05f9096628e85cc84af502c0874145acbe051466a425580023dba09dc5110861000628682db20160aa400280010275094616d900b05520014b1d9602844b05cc112424f83ee0262126d30728e5092e16d822c848b483c63d4243a73e4a7211fc19d075659a211ec6252a4d08ee0c88200847305dc33386f70f6a502c49b893323622244bea868f0436000a0cbc19705725b1a088c1e3013200fc0ee40f1838a03c2028c051022107de28681f683eb0ab40fa41b199f206c2014c369005108be117847a846f1c1c00b41c782fa071a0f7d70503dd08d622c87ce84672f0c0c182a712aa256486d8891198908ae286822a82ff03ec17c834a821313e40844035806a05fa118c165063a0772117c4f5002d08b61c590b884570b6c8638d4e8453105c6634227a2f6501a005c00b1b85089600593748447002c680422180163ffa10fc00b193908760058dcc842f002c83b4215801641ca108c00b193d083e0058dce8403002c81c41fb80163b8a0f8c00b1fa907b60058dd283d3002c6e441e780163aba0f1c00b1f1907860058dd683bf002c6ea41dd801641c20ebc00b1ce10756005906083a7002c83c41cb80163f4a0d9c00b1f1d06b600590128353002c81141a5801639720d1c00b1b35064e005904c8317002c8204175801641420b2c00b209505860058fbe82b7002c7bc415780163e420a6c00b1c51052e0058e9e8293002c7c9413f8016348a099c00b1ea904c60058f6a8253002c8274123801639ca090c00b20f5047e00590208237002c737411980163f42087c00b20e9042e0058dc681f3002c83140f780163e0a079c00b1ccd037e0058ff881b7002c82f40d980163b5a06bc00b1b5903560059064817f002c73a40b1801638e2050c00b1fe5027e0058fe2810f002c721402780163d82012c00b2001008e0058ee080233cfc005c01127ea00440f3800b004a009a005c00b014a0314011402783960042005c0110016541c0d9400b804e002c091401f831e0b62005c011281e0584005801e80df02fc3e4884e80170094075800b2085016680687b9205100fe1568559030607d200fc011003e074a017d4e704dd007e00f8023005e004415a864d0022503c09e809f004a172c7c2402f8046004400f940f005e027c0d18099007e00449fa88c71206247cb3084111e5500fe3de82ad02fa47b2017c01102b217e4a4840238022503c00581a4804324c491f400b804e009480d8011281e002c291801702460044005852300de00fc02c802f00422ab4159827f27ea341c78482a9004a008c79c86fd0992233404380d71e8d0086017803f0022148c03793f50016005c15480a125d6026478480350cd252b40bd80d910ee3d1c42e8020814300449fa813f005f016401f80110a4601bc005801700e2141c050820f04fe0acc05884c900c6233493680d525d6021c01786190c7a164c33482a901ae163406d817b0bde19b4a408bf3176a1eec13a40db811a3f6ca5d85ed29022fd40f190b281af00443868149230102c602c80a1002209fc01f80250a0e19a41548aad013e19b401186f5056636d4835918102960b440588f8481430044a0780a08043132403180d524da14640228020814300fc01285230016005c6c680a1013e4ee4b0140a1807e148c0058017004a3634283801100de02646da80350cd2422410b82d1256a099c850861909aa1c3402292a50a1246b43f484e50ddd00863868021014102c6019908880b30044a0780588143142442b809880431fa42be802080b300449fa80251e72009481a801100b209fc01f8507004a002c06b80a1013e1bf417d4059807e009404685230016005c16680590dea40d401f85070016004406b809f04c236d40ea40a1807e0044158811b2bbe068a02cc08d0a46005c15482cd15f21c343ea900515f900868f08020807f004401f96a5036500fe00885230016005c00f84fb1825007e0d980108017002c9fa8010801702c4013803f01be148c00881d90016007c012801126aa4c947948e8b1e2606149e98877116613549d98385061a3bda00fc0df0022148c0ec803f0016009c012801126aa1414050821c8017037c008852303b200fc8c184f90016016407c8ceb003d016601f80df0016148c00881d901a600448c18d07003f0aec23484d5070a0434964801f03a9002e012800a803f588400f400b8a46004406f81d9007e0aec23493250a0a009c00586f52b7a028476c400b81be56941de81c5123642a448e88c30a0a19bc16d85cf01560024005805901b60a6a06fc02702c2009c01f813f004e027c28280f302f603dc06f82c92be6000448d90a902c903e6978801081ef14140fb40f3804e009400895071db103a608686a50f8a0d5a06fc5050dea043c04c403f8022148c013803f013e03760ec806f182900fe01f8027004a407c012803f004e4074012803f004e037479c86f90bde56a448e918f126213bc27d80f70bde56a448e88c3004a3f8495e829d235e064414f40dd804a00fc0138f1f004e302408f403f807e02c601381de807f00fc37c802702450186b018061211100fe013803f21c60ae428285ef004a14b448e8931231e02c479d84ef1e51) (ReplayFast.packedGroup 6 0x84c00b84c502ba4bfc9c9956d08a6550c30c875f18d2077428e801f03c605d40dd85eb283106ee0ba85eb0be202fc12080d482eb1ef40be82a7037609b40438869217104160648565009e1314acb818f288a10fc27f91d7020a06e45f693a307de0fdc1298310829f007c26a8017004613ecb528c0e80fb01f4b9a411589aa011422884a104264fba072c19b0faa2b22010c12d216a090c45384db0041022e29f941e80d70674045401f803e01ac059816480d7007c0598114805f0324020802e803f007c03580e50e1e4052072c165003f01ac08a801f0dea08dc387870b204a40a401b87b501c904560f9811e80d708bc0a79015029e01aca35801f023e05d48338115003d05d60ba901a839f31840ec4115822a21bca868fd682eb0aa4a9e811510dd00be0c796cf005d053e00f80a5018a410c0ba81f503f2180c289853b09d201ac0a7911f014a007c06281cf1cbe2b9c8e141f98462007a0fac01f02ea31841184175803e07cc0fa817503f221bc08a904283f307e4110cfc328ea39820fcc08d118a38d413b91c282eb007c052817502c2062c0d285f700560934ae441f583e6149c0b241f38502007a03ec57b00f9073e04687d882eb13640628b35153205d200fc01f28d601aa065c01703b901de0c3814f125e16bc227401f803e01ac03b95531da101de0b2801f8a3a007c00b823709ea495200fc01f019601da07fc7d508fa40a4061923c819701ac08f85f509ee011cb9d851d031a032422882592bb232ac0b68fbd243a0fdc2b39236816717d428e827880ef3b1c00fc01f00ee01acaa981dd00d6554c08c806b28f206e40df819d01920634aa98047082e022c065857922825cd407f82010faa05f405940ff81920d04085837e819701acaa980da81170154519941e80ef007c035955300ee02c406581d680ef06349fc80c902da022c03b40cb80d651e40dc818d27f20324aa98047082e032c07f808b042203cc2bc914127460dfc4e580fd068215441a18201010e05f40fa408ba81e022a07fc18d27f203240b69553023601de28e940f00ed032e03595530952032c08d808b831a4fe4064816d008e054c208864d25da4d741dd830106d2022a065c06b2aa6063425493f9019205b428e811b00ef481420884e90776482439c94b2803f008c0e78eb11dce01ac20b85f50b8a01dc00f8ed880ef17d4b9d851d0996088200fc06b0bea1c3c064803100aa147412d8115019607cc43388ff024a01dc4638499092e099c77580990c321544aab85f1009a007c8ff80ff224e44c404281f8844315e44ee92cf0bc2522432b922a839f008c38785271c05057e1cb826e80d708bc0af905302be3dec035822102be40540b285f90a3a590438784e92c12073a035c22100d600b40af81652952023c43a90d710de42a402a81152086132c1328d33033a30dc26d8fc1247e415a110c22102be4052120d5e3217108861208615044109060af8ed0839f410c86a81ce844305940afc15f04420a047b642218442057c12085f504e63db2120c15f1d4108860af81e2819f033c24b415faa5e08840358241293617d428e932911fe242c0af8273203609f6aa8856d12b9057e28e815f1db1090611085f50a3a01ac1208279899615e413c4241a7fa14740af8fca844301ac120949b0441090603582210bf2036c28e815e84434ff408c41958372594a0afd32911fe04f648595510ada142c02a95ca81971474af1969e80d701ac72f80cb00d60a0472640cb819601ac72640cb8196144c035870f1c0613dc92a41158bea144cad340cb80d6046a03ec7e70e1a14743778cbb17da43bc3c790be80d701ac80a806b01960592035c11500d6032c7b6406b822a01ac0658c611f5d01ae035807d022a032c0af906709ae04f4385958c827b46e443a90d702e604f20afc07d022a032c8128173237221bc854805b10ea435c26b85f5032a04f62ac940b2051045603e8281023d01f603e942b1d8e032e387852680fb076403e802308220444100407d80d6008c03e81b303aa00ec2ac849711fe241448590d72aa215b4b9a81d3082208041e9813d039501f60f1806b01b610443a182b521be1394274803b25da05c413f82010196126447f890b2a36192c08a86f5062a0c6c8ad8f5300f9032e13f861924660904951832f0ab204943f8406b8442503c0358e4909961c3c381406ba81e39dc13e940f019601ac710949905063902035c221019609f4a0784cb063a0a1470f94ab0aa215e42fa95810b5216ac03583a702bd0a1613e80cb29320264141c2af2fd908860b281dd0196120413e82832932023411082af2e890a0e13e8281814a031213ed40f1cbe503c73b827d0502032c13e940f1bee37cc3128df909961c3c141965d1be90a0e954890521ae15640bb940b2a1e3822065c0cb281e39320cac70b03290a0627b84cb012e4b3c36c845084f3517496740cf926a502a065c27d0e1e132cb2e827d2b9a397c13c827d2b9a033c04680cb1c56132cae6870f0ab239dc71d960f10de21d4ac090a921ae17d4029940b032a39ea13ed40f023509e613c95cd2b42380a13ccbc502350986a4c816481cb19a4072419584c214d2077c19501dd07ce28987e70bf607ca13bc2a91d5509d613392c684e71c3c95d413589f204d2136c9310f7a0a4c957426b831a03241f842698322)))) (q (q (ReplayFast.packedGroup 6 0x21740d0406381a6018c26780f502a64e6a069c0d301eb00947b640d381a642bc0e78041006e124c00f900d01ea407c7d9850b00b605e49c8819d01f103d607a900c81f314442fa824481eb326c02040d3a15e0104249801f0402326c0d44041804a010406990151aca52dc269855d15a63464288860f04a9034e0d6802501a604c2020c00b004a03e40ab812927aa01040a984d50aca006c04491a90206151c07a40f980164064005802501cb35947cb40d382a601041c493d509aa159400d808902be040a019d31722fe21f2012c00b004a00cc28780d30af217d469985e1088e0376265958100264b3c2bc850f18861cdc04597c30e7e3cf42d440c789964b3c2878c4304e21c5c06340cb8ab24aa4786800281174fc425e40338016022c0198fd9020a00cc065808b1c6e022c0058e3f06ba538a065c00b0066022c7ec80250066341404580011fad025e26b91aa808b011404c405f89e6134404b403381ca017c065802509a2009407280cb09e603740198055000236c404b87151cd500ce019947310de42a464b80e481d313cc6d840e581960374005802509e6134404b86f50e2a1c5c012813b0cca41f484082a90ea5032e06580e500be032c06e8025006651cc43790a910ee217400f90470a1a0b6c9ab931701563fc47d28e5a81bb032c06e9011006651cc43790a92162002c06580a51432037699b80248197029406291b910de42a406e8493003e032a06ec2812035032e8c690b0804b002c10a802501160462012d52f019600940d2805f281e062a02fc2db00bd009606580dd004a108c08d4025849e0092022c50d05b6431c9ab402581960374005808b03e207b40ef812302e60e1421184d5008a043430c80251926154408b8201026a1a941db80e901f2177c242805b020d032e065800b262e085206ec00b0116037410b81cb237221bc8548115262e075a08ac00b042e0b6c858940f03a903760008092817f15749c9408b8116002c08a82148127002c10a408ba66e0474a978603017e022c02a80dd012614f4aad90530dea199c09c86d50fb606ac8d14139aa5e002c052871881bb0474a97800b014a286406e411daa5e14440058d6720a904560458105a156538a076c4f52ab50396005905481bb022c2869245019721f443894e2818f25c4be140bf89a254bc30184cb2086538c2888ffa811702fc045811b01ba059205fcc61011602fc2688e5e817f022cb2c84f31cbd022e05280c50115024e38a965c811739348be81ce8103085c0e081d480fb079c08e81fa80eb08340f84071a8ce006c040406f87fa48ba028c07b11865034071400b803e002c02885131acd014600f851d001617e4a4d8051255a078ca71886f2b4e036a028c01f00160086a1e80228017007c99b811f003e053c08c8021003e053c00b800b040201bc03a805103ae0754a3a95830af221dc43a801b2e6a23bc45581d3054a071a028c01f029e002c100802102f60234158960310ee21d447788ab00e2007c0a780510efe5cd40f040518042007c0a7800b04020ac4b01887723621ef40bd808d098a01440cd804f021e01f433297ad04b901460a78017098a14745578ac90faa01f416684e900a101d6010808d003e053c037800b040205ec00b850b00ea075ca3a8c3710ee0674477966923d60eac0e9844d0f720a941f4407580b60084046801f029e01bc005820102f60ac43de9603012621dc439819d11de21acb3491eb07564acc1f480bf039a00ac03a406f803e053c0058201004205ec0468017098a503c03781d501ae0ac408a960309d221dc43a807d11de22ac06a8071a56608fc271406f803e13540228071029e002c100802102f6023400b84c500de083c10e81e9022a13a403e87d503a611343dc808b01ca06740cf80d30aca03240a996692352040c1d5832f01ea0c7c1f38bbd16f223a41c790a9027242c4398889680df05ec04682b10f7a580c049887710ea067447790d72cd20eac1f481d10289002e010801f029e032c00f814f098a0544005836d06f2031c06b400b82f6007c0a784c5020a01bc0f191b9001621d42a890d704ad002e00f84c500de0544005814f237221dc437887310ea46c443590d701da043cbc284db09be057430c8149098e42e4079415daf0a13843da82a90d2903b68dc887521ae00cc00f84c500de002c0bd814f033a03b4a94810e80df17dc3f3870d08d601bc03e40ed986e4e4407680f282a3002c0bd801f029e1474285815104223f3c0ce8c3682a3007c0a7810503c6016c005801f029e05420a4c4a5002a0aa40a44151a676046a0a4c16f02d20ff42008af115ee2bf4341979e8017007c005814f0195002e00f8547281e05ec0a784c5001603dc06b91b9022a0aa443a84e921ae01f406a85f10f6a502c33194808017007c2a3817b029e1474285805b001604fc7e780332105002e00f854709aa05ec0a78017098a0454274807d02ba002c0a496030be21ed443a948121ae18640a8415d803e131408a84e900fa05ec0a791b910ea435c0ae855104ad057600f84c5237221dc8d8811509d201f40a791a90c320aa433486950f6a043a010c01f029e008408c814f89e6527a010c01f029e008c30e820102fa007c27d8259002e14740ae877f041e084409f8fcf1f7a5cd40ce85eb004207820aec01f09f6114433c82590402) (q (ReplayFast.packedGroup 6 0x42cc2ac81e5281653844998043216e09fc4488903003a0034044400fa75a06fca6d40098006002c000800904520084768800f1db100862fa8511099615e4946808b0bc206fc019400f801e0134333850d0906009400185110bea009c47f802f11b616dc01080011d62335c01888672d3e126424b812b0c3600e41139550805f000443e890d253a067494685e31db215b4aa84027804a013428690a9253a067400185f50a220004699813d1db1005600080211d61003e00280011dcd002699b8002800b016c000804505b61434001871509ea000401085f51b62017c5799521015621f443f886b121e3ac476c850d0002380c66b8ed11202121401884992b265544b4f838d092e18240958038800700dc00f800302320054100800f005e0014a0781e30f7a19fc08f809305b6059408880db265254240ed90de800b003c0f1800301260024480932902c9000e00781e3002a080408c817d0126002c01782190cce001408d80db005a04b416d82a70012000c31985b904d900160028092802b003c08f80930822343c00a813300d6058200ac00f0322047c2088d0f0572024c286804902d205ac00a83b3014613947e7802702b601dc02a824a804f024c066802f0e8601b40a68009083a00c44808027093215c467f4049801e047c2088093033a014c03185510ab201240a6812500621702031c00f023e1044031806d812601ae99489010011014e08f8d0f012614340ad8077005a04b4a364049837206fc007811f082200bc15c87430126014c2ac813f029a0154018800904562404013849900921864bfd809506fd014e0078191023e1044031817700a62dba031c093029a00c4a19800880a7047c2088093025a018a007c11f001e0d84100400f801e05f408c400f805e1ef41de8598801b0494065400589aa001443e800d281e501c06d400d800a002643e82db0a1a4914029400585b600bc33380370042230c004800502310026023971b031a0eaca968296800b078c01b802f231e0b6c46196f100da01ec333850d001208043de82a70d2a504c14b96c10c320014006800f0406081c10483af075a50542da8099010e0cbc035408782ee039c07085590ab6049c09781a3049101ae0248247056a047a004c177006e00bc8c782db11865bc4036866700120a7432a80a1013e1564208806b010d01de0d284110359002601b80a5032205dc017918f05b6230cb78806d1202199c286800b28260a5c004800f04060eaca0a816d02d60054068819d015e22044558077057e044c5c0826905ea15642dc8411216a069203bc0a129324aa2036c66709f6232c30c806d0d2a1ef41008d0f2be2027a036c29d054e08ec8d7406b805a04b4001402f805e0772028c0c9031a01aa017c11f012600dca8382bd005e01440d29197029a018ea9880538cde0b6c286887d12c202aca0380ad00a603cc0ce85170af2130c36b804080a300dc15e9197004204640f182db0a1a01541164003918601ec00180e300a20304006829b07560f1c11d816c805f047c99280368043007c0108036803f008408f800b0bf206ac0c4802f0fd6007c9ff91a280430084030c4f7003d0086010805b80023b1a026c001008b002c774402180160114010800100b60134486890104f5016e0008ed8809b14442fc827c808b14442fc85792c124a342f081b5018d00960008e028043009499b80250002008201bc001004500960128164805f11d40a04025805e13dc01240338e7200dc06e402f803e00960008ed0803f06248fa862680030094b9d801f005600cc2fa800109ea1444017850d0276536c7de819d186e17040b88743024a115c0809360804b0004019802501da13447bd80a5004a03147b6401f803e00947158045014a031400f8e4c808b00cc6b2801f1cbd00ce01281e3003e00cc10f82112e760004017850d28d602c40bd82db0cde07dc0308087053a0a9402682011aae063cb678b0d288a56ec5588c5d03dd00ce017946b00660462020c5170805000600080412049000601780450002007c73b4045805e0104022805b28d600cc0e5405b808a51ac14080451aca007c020802f21560882022c041004a3e52020c001005f002c0179069012617d42888025099615e49678c432c1209c469985e1088e5f0c79e85b102aa3e5a01bc4cb2b0201b42888c430af217d469985e1088e1fd4be193a323b900be049802501ca024c2fa802f006e00ac28580550a2200940528041018a3dfc0bd9391033a536a020c0930bea00bc28890191ff6543201bc01f1cf100be0178093004a039482a402f814a03140128f7128d63eca00fc00b005e0854127802f004a078c00f802f006e09fc853815901de08040c28077030e5ad439a87790ef602442ca92ef0416078201bd40f006e1434017802501ee02d40a98040806f00bc012803702f601141289407036621f4211887129ae056a022c1530a1a00bc020c2db0cde018415296cf040100de02d850d005e0094099815305b65b3c1008185054a4c9c055402fa81e00bc00580251f2e00bc99b8c6109ae002c8bc805320aa41a47ec80370a1605ec9c8819d288a03e2017c01f09ae00bc3d8917900a60112017cdb109ea31840128f5704a23e5200fc04100c600bc249801f004a3dc42a18f5c805f047c0a98de5005e018c0208493003e0294938953d10ee) (ReplayFast.packedGroup 6 0xad463340298016480c00282ed0052139428d802e802b002c901800500ca06dc00a9369236a1394017d5f70091007e3a190ef06fe1e3c04588510f3a002c9178be9016d004e39687351df20a44a1d40058016007c38b8601000a004a00fc01f0016145490b40138016180438b80430a2a005400481bd245e2c7c47e8d8f009a02f40b184010026022c03f401d837a007200fc00b0bea018a00ec0bd05d6018a00ad42300150046005851f00a64b04004819b037a48bc58f806f1f9e0fe4009801d07f5003e025800a801b2ec45ee81cd16e5002e008800d1aca002caa9803700290036004800d003e000400785270021007e00780450022017ca01802e801f004400780330e1e002a007c00f00221c54005400f801e00f4008400f80a201140078009001a007c01785f1007615642ea893910f20044a1594e3002901460748010807700440b881812af60052007c01f0f6a003a01bc0c5005d00ce0058011006e00540198055003e17ec062806b00a100ce01d8037002a0aa4019803b0dee1ed43338001006e0c1c00a4055803e00f638b800a8077003c0088037002a01ac0764037806600f401d800e805b069c0d740019c9a00dc73b8001005a03ac72f402da66e00b2026c1bd0286363a01bc0371c9900060008e02806f307408d40018236012c01e805b0022015401b804d0e1e0a8c10280611cbe189439e943921960004168827480c3004402a803709ee527a013c00902e250bc013405980c20162028c0890a690026038800b00b234f42fe851100e2014400a82730011014602c85111ace01c402c8d3d00a200ba02cc071002100de048803700b1024601e805a80c748bc9ff8d8e80a7070ca12404b89ee14540de922f17d2012c05e404384e2017c3a04009ab42359c0318481001e065cafa803700a60024021406b89a201aa03bc51f0a220042028c31d001d00fe27e95f700a200f4901803e80a300f427e80510a2a59dc268833521c50146992811e809301dc03a403f80ee046201ec00b183a004201dc011006f002caa9803700764cdc024403b806e00ec687802e807700f40498095006e05dc15683332a2e4cdc01d88f12fa900deaa980950122025c01b803f29fa014204bc095012653f404b812d0ab200fc11c9517207d025eaa98044812b0264ad0800a809b0154ad0804c812701840064091a8560042045c78f24dd0226279802e810f097cbea407ba782035a01ac12d299e01ec216933b10e6001c448803480f703640fd8017061101de00881e327ea0594a01811a805b00b408d406d8402005c15a83392bce1c3426c87bd0faa2fba000c0010a6d01ae000826280c70004aa2405b8002385a02cc0011c3101560008e0e80a70004796405180023842026c0011c1901260008ef4808b000477d404380023bfa01ec0011e5500ee0008f36806f0004705403380023d12017c0011e6100b69fa8010804f08940bb814a802300040084025836603dc00b81c102ad00869ff922e803f00047a3401580023a32007c0011e8500360008f088017000479040058a2a490a001d72921d2125a000c0010006002cad0809900064cdc00680030002554c002800f2856414c73b93fd1f29003e00f80010006554c27b85f52856565400a8e5f1ef6003c821401580060004aa98015007a231c01089071f3246c411e4021800a05dc2ac93fd019e39ea00fc0010006545c005400d80063074005c005038a009400185f50042007c0008511205217c400a800b09ee029409d800d032200b42f3802f004e458c1b483a105b605fa017c23508b219f2013c00b004a000c00084f70bea003400281c50042007c0c8802d205217c401380fa805b17749ff816a804f0004001942b09ee002c01285f5001a15e47258005038a008400f8191004e40a42f880150a1a164c3e881c9083e106c054829d27fe21f488d918f02ee5f547b74027800a071401280030bea008400f8001205217c400584f7008e0664aec800d28f20324acb826b0bba0ffc1fb80fb0b2603f2010c0270006144400084f707da19fc2fa8005004a40a42f88d7b00160714052802d201a030c23e87b90276008462086750d3a1a7c34d8ba10fa6196c17a8c3917be03c461587471876304410d8d5e805b009c0c88000804f000c2fa8025000a00040168d69058a46bc013402da05217c40e2900d018611f40be8b8e804f000c000942b000a393480a94031ed9009600580050006000427b942b004a009c80a8d6509a2017c46595790dea1dac2a890251c9a3db4096802d0276059caf8918d04664032012c02f000635ec0058024805f000c000942b000a3934a018f6d008e0144a3c40278006561c2689014804b008480d401f80b203fa00ac00b0006005499b9054802b002c0008003002a007ca158e50803f002c00080032aa63e5c0018001002a002c002817700761564a158c1d2a2e39f40678e80802b000c00580050002554c9fe8f96801f001400185110bea0902006c5110276522c2f087a3086100260c1818915810016000801f1f5e001400080032aa6568400484d11eae3f04a7e8099007e3ee2004c001000613dcaad40059fae3ebc60e8002800300140048003000203a47684005802a016c00580011dd2000424982290006002404b8c6109ae00147738cdd1dd6199c37b87b50a2217d40ca800f1d42))) (q (ReplayFast.packedGroup 5 0x6c00b8029001613e428f81bd017e59a421893ff009a2e7c039401b8016003400187d5000a080400c801f27ea000400e802103f6072c0e9844d0f722b245959227003602141ca81250192013ca14401d8016000c2f5851f00390086005800500320464053851f037a02f41758214803f06140be81e68037002c0cd88fc8033002ca49801b056a001401f800d0402000c00f87d50031007e002803f03b9006e002803f03ba002c9fa800500060034100803f2406438c3ea8033031a00640b881650e86042c087811903c61564153808700da085200cc7bd090209845ac400d8016006404e800c8033002c0de8018801b001400680228033002c8da802c802346d4005400d80160034a20800b002200149fa80010032046406d80572676078a00cd5bf0015004e07580128023002caf3800d811a003400595bf037a1d0c00c801102d1006600581bd003656e2006c00b000606f4471801905ce0b8c00680690082573ca02400d8016238c00f800d1b1d007e0058003004100360058009003e001403a801905c60b9c0de80290a3e1d0c2f491890af616242c5837f08ca003418081ea8033002c0de851f0012000c9208b0b003e006c0b7816900324ffc20083fd17c6363c2c585e8805b002c002810b036200f200fc00b0006001400f8120804f002c01381bd040259a422682a50f725cba014c0290015007e0e080d4802b03ac00f40038016001400a8713000611d4302802d040200bc0ee400380160054389870d0006001401d8012802b002c01b800527ea0004021801502ca147c0de85f727964a3403a940329b6009200ac00b008600dc00180050e86069c23a860503fa00540338ef903fe061c0a382e7062e0a7415b81fb032647c40d94043806e000c005867f000a00249e5816501d601f200ac00b0e86069c23a860500ce005477c9590806f002c9e58036807b085400581c101b500de00580030e86002428f80bf0bee3ef4b3a80370212013201bc00b000a002403a8037003d00ee08c8037814e0852017c00b00061c3437a81a708ea18140ff800b034e0014011800b00ce1d0c9fa8001005656c40ef8077284a051a009c00503b9000e00594930016004c38686f52406001401f93f502ca00bc01b81370402000c639801e8007000401887bd03c608542ac82a7000500de009870d005e00140b2803f022208040c8803391fa002a017c00b2406001401f93f5008e063404d92ed06021204a60801f09b2098459940138bee004a014c07b0382077a009c00b2926004a00fc0810015005600593f505ce1184a8240138016001401f80130e864fd400a8029003e43bc1738319062e) (q (ReplayFast.packedGroup 4 0xc00a80b30006005426580208007005400195530009000e0038003000b002400c4003a8d6004c0018013000a51d4439886b24ca099c0bd801509ea002403b801f0be6008a001c005002e51d4439886b2d3e49940bd93812756154409282670c3251d4439890310ee23bc0bd800f0036555c197834500065f7c3de83eb0756002a00fc0172756154ca6b887310d65a7c1c7887521ae4e043ab861910de015c638867f0062120c05d812b004a000c1e7801f290e026442a861f111500960bd947510ea435c05d886f1216015c4c39593095a182401c400f802e0264463801a801300940098015002e54bc9fd800f0011009602c80172a5e001a00bc017266e0052001c0032019008e00190288017422c00540218006544c005401f800635f200dc003204900660018f6c802f000c80a40158006047a009c0032035004602e800a801b02e4005400980063a9a003c0031d8d00167d78003800a006401180050006005c00d801302c9000e004800b00064fd4000802b00360064002800d04020594111801100ea00540758025011e4e04a268035025a4cec439861901be001c4358891056e01e42cf4011802200760de800a8007000c002810f00160014a35800d00324fd400080830af201d4a3a887711de009a00dc009000a1d0c001800d0032) (ReplayFast.packedGroup 0 0x601dc000801d0019000600880008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41512 : (runProg 6 (evenMask 217) (s41512,get4 s41512 0) p41512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h46 h47 h52 h72 h77 h85 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u109 := (R u111 (R u101 (R u77 Z2317 77) 101) 111)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s41512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3269,Z7544,(R u1 Z3 1)⟩,⟨(R Z829 u72 72),Z4324,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1536,Z5508,Z1536,Z1536⟩,⟨(R u108 Z2478 108),Z6723,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3386,(R (R Z7851 u52 52) u116 116),(R Z188 u72 72)⟩,⟨Z1029,Z4672,Z1029,Z1029⟩,⟨Z1658,Z5958,Z1658,Z1658⟩,⟨Z2754,Z6883,Z2754,Z2754⟩⟩,⟨⟨Z508,Z3633,Z508,Z508⟩,⟨Z1231,(R (R Z4826 u8 8) u72 72),Z1231,Z1231⟩,⟨Z1958,(R (R Z6153 u52 52) u116 116),Z1958,Z1958⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7070 u24 24),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u46 Z689 46),Z3862,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u27 Z1395 27),Z5088,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2250 108),(R Z6481 u24 24),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3052,Z7256,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3287,(R (R (R Z7663 u24 24) u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z908,Z4424,Z908,Z908⟩,⟨(R u27 Z1554 27),Z5578,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2558,(R Z6752 u24 24),Z2558,Z2558⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3462,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u21 Z1101 21),(R (R Z4736 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1760,(R (R Z6013 u52 52) u116 116),Z1760,Z1760⟩,⟨Z2790,(R (R Z6913 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z558 91),Z3694,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4847 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2000 101),Z6202,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2916 57),(R (R (R Z7114 u24 24) u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z732,(R (R Z3984 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1427 91),Z5176,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2266 108),(R (R Z6555 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3138 121),Z7400,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3306,Z7733,(R u65 Z63 65)⟩,⟨Z931,Z4524,Z931,Z931⟩,⟨(R u91 Z1592 91),Z5736,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2589 u116 116),(R Z6794 u24 24),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z406,Z3517,Z406,Z406⟩,⟨Z1139,(R (R Z4762 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1815,Z6057,Z1815,Z1815⟩,⟨Z2806,Z6957,Z2806,Z2806⟩⟩,⟨⟨Z593,Z3776,Z593,Z593⟩,⟨Z1345,(R (R Z4874 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u57 Z2067 57),Z6318,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),Z7150,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u111 Z768 111),(R (R Z4048 u8 8) u72 72),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1502,Z5398,Z1502,Z1502⟩,⟨(R u46 Z2336 46),(R (R Z6613 u52 52) u116 116),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3186,(R (R Z7449 u52 52) u116 116),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,Z7773,(R u65 Z117 65)⟩,⟨(R u91 Z980 91),(R Z4588 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1641,Z5851,Z1641,Z1641⟩,⟨(R Z2645 u116 116),Z6845,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z480,Z3589,Z480,Z480⟩,⟨(R Z1173 u24 24),(R (R Z4795 u8 8) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z1885 37),Z6090,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2840,(R (R Z7012 u52 52) u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u77 Z647 77),Z3820,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u27 Z1376 27),(R (R Z4898 u8 8) u72 72),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2152,Z6371,Z2152,Z2152⟩,⟨(R u121 Z2975 121),Z7207,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4176,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1519,Z5458,Z1519,Z1519⟩,⟨(R u111 (R Z2429 u109 109) 111),(R (R Z6693 u52 52) u116 116),(R u111 (R Z2429 u109 109) 111),(R u111 (R Z2429 u109 109) 111)⟩,⟨(R Z3236 u47 47),(R Z7503 u24 24),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3273,Z7566,(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4344,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1540,Z5519,Z1540,Z1540⟩,⟨(R u57 Z2490 57),Z6730,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z192 u72 72),Z3403,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1039 u116 116),Z4692,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5964,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2766,Z6890,Z2766,Z2766⟩⟩,⟨⟨(R u27 Z515 27),Z3641,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1238,(R (R Z4833 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u37 Z1970 37),Z6162,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2889,(R (R Z7078 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨(R u77 Z699 77),Z3868,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u27 Z1399 27),Z5120,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2254 108),Z6500,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7263,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z35,Z3293,(R (R (R Z7684 u24 24) u52 52) u116 116),Z35⟩,⟨Z914,Z4448,Z914,Z914⟩,⟨(R u27 Z1564 27),Z5596,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2563 u52 52),Z6756,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3471,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1105 21),(R (R Z4746 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨Z2794,Z6935,Z2794,Z2794⟩⟩,⟨⟨Z567,Z3719,Z567,Z567⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4856 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6219 u52 52) u116 116),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2926 57),Z7119,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u77 Z753 77),(R (R Z4000 u8 8) u72 72),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1446,Z5187,Z1446,Z1446⟩,⟨(R u108 Z2270 108),Z6569,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3155 u109 109),Z7408,(R Z3155 u109 109),(R Z3155 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3311,Z7740,(R u65 Z67 65)⟩,⟨Z935,Z4540,Z935,Z935⟩,⟨Z1606,Z5749,Z1606,Z1606⟩,⟨(R Z2593 u116 116),(R Z6819 u24 24),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3525,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1144 u85 85),(R (R Z4766 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1848,Z6065,Z1848,Z1848⟩,⟨Z2813,(R Z6979 u24 24),Z2813,Z2813⟩⟩,⟨⟨(R u108 Z600 108),Z3784,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1352,(R (R Z4881 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u57 Z2083 57),(R (R Z6335 u52 52) u116 116),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2947 57),Z7172,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z780,Z4080,Z780,Z780⟩,⟨Z1507,Z5425,Z1507,Z1507⟩,⟨(R u46 Z2345 46),Z6617,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3197,Z7453,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R (R Z7792 u52 52) u116 116),(R u65 Z127 65)⟩,⟨Z992,Z4612,Z992,Z992⟩,⟨Z1646,Z5870,Z1646,Z1646⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6852 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z485,Z3598,Z485,Z485⟩,⟨Z1183,(R (R Z4800 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1892 101),Z6102,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2850,(R (R Z7032 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R (R u77 (R Z666 u69 69) 77) u109 109),Z3829,(R (R u77 (R Z666 u69 69) 77) u109 109),(R (R u77 (R Z666 u69 69) 77) u109 109)⟩,⟨(R u91 Z1380 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2163,(R (R Z6388 u52 52) u116 116),Z2163,Z2163⟩,⟨(R u121 Z2979 121),(R Z7229 u24 24),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z807,Z4228,Z807,Z807⟩,⟨Z1524,(R Z5464 u36 36),Z1524,Z1524⟩,⟨(R u111 (R Z2434 u109 109) 111),(R (R Z6697 u52 52) u116 116),(R u111 (R Z2434 u109 109) 111),(R u111 (R Z2434 u109 109) 111)⟩,⟨Z3246,(R Z7510 u24 24),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3277,(R Z7643 u24 24),(R (R u1 Z18 1) u5 5)⟩,⟨Z885,Z4360,Z885,Z885⟩,⟨Z1544,Z5535,Z1544,Z1544⟩,⟨(R u121 Z2523 121),Z6737,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3415,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1046 21),Z4708,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5985,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2776 u38 38),Z6899,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u27 Z531 27),Z3651,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1248 u72 72),(R (R Z4837 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6178,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,⟨Z2899,Z7085,Z2899,Z2899⟩⟩,⟨⟨(R u77 Z705 77),Z3877,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u27 Z1403 27),(R Z5155 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2258 108),(R (R Z6519 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z3100 u116 116),Z7270,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3298,Z7695,(R u1 Z39 1)⟩,⟨Z922,Z4468,Z922,Z922⟩,⟨(R u27 Z1571 27),Z5632,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2573,(R Z6781 u24 24),Z2573,Z2573⟩⟩,⟨⟨Z343,Z3491,Z343,Z343⟩,⟨Z1115,(R (R Z4754 u8 8) u72 72),Z1115,Z1115⟩,⟨(R Z1789 u36 36),Z6026,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2798,(R (R Z6942 u52 52) u116 116),Z2798,Z2798⟩⟩,⟨⟨Z579,Z3743,Z579,Z579⟩,⟨Z1319,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1319,Z1319⟩,⟨Z2049,Z6224,Z2049,Z2049⟩,⟨(R u121 Z2932 121),(R (R Z7133 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z758,(R (R Z4016 u8 8) u72 72),Z758,Z758⟩,⟨(R Z1470 u13 13),(R Z5212 u36 36),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u108 Z2274 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3167,(R Z7431 u24 24),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3315,Z7747,(R u65 Z71 65)⟩,⟨(R u27 Z954 27),(R Z4556 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1628 u24 24),Z5796,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2616 u52 52),(R Z6827 u24 24),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3566,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1148,(R (R Z4779 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u108 Z1855 108),Z6070,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2827,(R (R Z6997 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨Z605,Z3791,Z605,Z605⟩,⟨Z1356,(R (R Z4886 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2117,Z6348,Z2117,Z2117⟩,⟨(R u57 Z2951 57),Z7192,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z787,Z4108,Z787,Z787⟩,⟨Z1511,Z5432,Z1511,Z1511⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6621,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨Z3206,(R (R Z7464 u52 52) u116 116),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z141,Z3373,(R (R Z7812 u52 52) u116 116),Z141⟩,⟨(R Z1013 u52 52),Z4636,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1650,Z5886,Z1650,Z1650⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6860,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z496,Z3604,Z496,Z496⟩,⟨(R Z1195 u85 85),(R (R Z4804 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u109 109),(R Z6123 u24 24),(R (R u101 (R Z1904 u69 69) 101) u109 109),(R (R u101 (R Z1904 u69 69) 101) u109 109)⟩,⟨Z2857,Z7039,Z2857,Z2857⟩⟩,⟨⟨Z671,Z3839,Z671,Z671⟩,⟨(R u91 Z1384 91),Z4914,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2194 u44 44),(R Z6454 u24 24),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7236 u24 24),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z816,(R Z4276 u36 36),Z816,Z816⟩,⟨Z1528,Z5488,Z1528,Z1528⟩,⟨(R u46 Z2451 46),Z6713,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨(R u111 Z3253 111),Z7522,(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3281,(R Z7650 u24 24),(R u65 Z23 65)⟩,⟨Z898,Z4408,Z898,Z898⟩,⟨Z1548,Z5570,Z1548,Z1548⟩,⟨Z2541,Z6746,Z2541,Z2541⟩⟩,⟨⟨Z293,Z3433,Z293,Z293⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4724,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5994,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2780,Z6906,Z2780,Z2780⟩⟩,⟨⟨(R u91 Z550 91),Z3670,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1252 u72 72),(R (R Z4843 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1996 101),(R Z6188 u24 24),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2906 u116 116),Z7093,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z714,Z3886,Z714,Z714⟩,⟨(R u91 Z1423 91),Z5163,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2262 108),Z6536,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3118 57),(R (R Z7289 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3302,(R (R Z7708 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z926,Z4504,Z926,Z926⟩,⟨(R u91 Z1585 91),Z5732,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,Z6785,Z2585,Z2585⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3509,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1135,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1135,Z1135⟩,⟨Z1811,Z6045,Z1811,Z1811⟩,⟨Z2802,Z6948,Z2802,Z2802⟩⟩,⟨⟨(R Z589 u44 44),Z3749,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1330,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1330,Z1330⟩,⟨(R Z2060 u72 72),(R Z6304 u24 24),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2939 121),(R (R Z7141 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u111 (R u77 Z763 77) 111),(R (R Z4032 u8 8) u72 72),(R u111 (R u77 Z763 77) 111),(R u111 (R u77 Z763 77) 111)⟩,⟨(R u77 Z1489 77),Z5337,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u46 Z2330 46),Z6592,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u46 Z3174 46),(R (R Z7440 u52 52) u116 116),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3321,Z7766,(R u1 Z99 1)⟩,⟨(R u91 Z971 91),(R Z4572 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1632 u24 24),Z5841,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2639,Z6837,Z2639,Z2639⟩⟩,⟨⟨Z471,Z3574,Z471,Z471⟩,⟨(R u21 Z1163 21),(R (R Z4791 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z1867 u116 116),(R (R Z6086 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2833,(R (R Z7005 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u108 Z609 108),Z3813,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1364 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 Z2135 46),Z6358,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u57 Z2955 57),Z7199,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z796,Z4132,Z796,Z796⟩,⟨Z1515,Z5443,Z1515,Z1515⟩,⟨(R u111 Z2415 111),(R (R Z6689 u52 52) u116 116),(R u111 Z2415 111),(R u111 Z2415 111)⟩,⟨(R Z3210 u110 110),(R (R Z7484 u52 52) u116 116),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3380,Z7816,(R (R Z166 u8 8) u36 36)⟩,⟨Z1018,Z4656,Z1018,Z1018⟩,⟨Z1654,(R (R Z5938 u52 52) u116 116),Z1654,Z1654⟩,⟨(R u101 Z2738 101),(R (R Z6879 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z501,Z3616,Z501,Z501⟩,⟨Z1199,(R (R Z4809 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1937 101),Z6134,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2862,Z7045,Z2862,Z2862⟩⟩,⟨⟨Z685,Z3858,Z685,Z685⟩,⟨(R u91 Z1389 91),Z5010,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 (R u108 Z2201 108) 111),(R (R (R Z6477 u24 24) u52 52) u116 116),(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7249,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4304,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1532,Z5496,Z1532,Z1532⟩,⟨(R u111 (R u108 Z2468 108) 111),(R Z6719 u24 24),(R u111 (R u108 Z2468 108) 111),(R u111 (R u108 Z2468 108) 111)⟩,⟨Z3265,Z7531,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3270,(R (R Z7561 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z830,Z4328,Z830,Z830⟩,⟨Z1537,Z5509,Z1537,Z1537⟩,⟨(R u108 Z2479 108),(R (R Z6727 u52 52) u116 116),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3388,Z7852,(R Z189 u72 72)⟩,⟨Z1032,Z4680,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5960,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2758,Z6884,Z2758,Z2758⟩⟩,⟨⟨Z509,Z3635,Z509,Z509⟩,⟨Z1232,(R (R Z4827 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u37 Z1959 37),(R (R Z6154 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2884 u24 24) u52 52),Z7071,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u46 Z690 46),Z3863,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1396 27),(R Z5092 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2251 108),(R Z6483 u24 24),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7257,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3289,(R Z7665 u24 24),(R u65 Z32 65)⟩,⟨Z910,Z4428,Z910,Z910⟩,⟨(R u27 Z1558 27),Z5579,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2559,Z6753,Z2559,Z2559⟩⟩,⟨⟨(R Z298 u69 69),Z3463,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u21 Z1102 21),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1761,(R (R Z6014 u52 52) u116 116),Z1761,Z1761⟩,⟨Z2791,Z6914,Z2791,Z2791⟩⟩,⟨⟨Z560,Z3696,Z560,Z560⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4848 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2011,Z6204,Z2011,Z2011⟩,⟨(R u57 Z2917 57),(R Z7115 u24 24),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z747 u13 13) u47 47),(R (R Z3988 u8 8) u72 72),(R (R Z747 u13 13) u47 47),(R (R Z747 u13 13) u47 47)⟩,⟨(R u91 Z1428 91),Z5177,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2267 108),(R (R Z6556 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3142 121),Z7401,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3307,(R (R Z7737 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z932,Z4528,Z932,Z932⟩,⟨(R u91 Z1596 91),Z5737,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2590 u116 116),Z6798,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3519,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1140,(R (R Z4763 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1817,Z6058,Z1817,Z1817⟩,⟨Z2807,Z6958,Z2807,Z2807⟩⟩,⟨⟨(R u108 Z595 108),Z3778,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1347,(R (R Z4876 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u57 Z2074 57),Z6319,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2944 121),(R (R Z7167 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 Z770 111),Z4052,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1503,Z5404,Z1503,Z1503⟩,⟨(R u46 Z2339 46),(R (R Z6614 u52 52) u116 116),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3188,Z7450,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,Z7774,(R u65 Z118 65)⟩,⟨(R u91 Z982 91),Z4596,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1642,Z5852,Z1642,Z1642⟩,⟨Z2646,Z6846,Z2646,Z2646⟩⟩,⟨⟨Z481,Z3591,Z481,Z481⟩,⟨Z1180,(R (R Z4797 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6091,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2841,Z7013,Z2841,Z2841⟩⟩,⟨⟨(R u77 Z650 77),Z3823,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u27 Z1377 27),(R (R Z4899 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2157 108),(R (R Z6385 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2976 121),(R (R Z7211 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4180,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1520,Z5461,Z1520,Z1520⟩,⟨(R u111 (R Z2430 u109 109) 111),(R (R Z6694 u52 52) u116 116),(R u111 (R Z2430 u109 109) 111),(R u111 (R Z2430 u109 109) 111)⟩,⟨Z3239,(R Z7504 u24 24),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3274,(R Z7634 u24 24),(R u1 Z11 1)⟩,⟨(R u65 Z859 65),Z4348,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1541,Z5521,Z1541,Z1541⟩,⟨(R u57 Z2493 57),Z6731,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z193 u72 72),Z3408,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1040 u116 116),Z4696,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5969,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2768,Z6892,Z2768,Z2768⟩⟩,⟨⟨(R u27 Z518 27),Z3642,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1240,(R (R Z4834 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u37 Z1971 37),Z6166,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2893,Z7079,Z2893,Z2893⟩⟩,⟨⟨(R u77 Z700 77),Z3873,(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R u27 Z1400 27),Z5129,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2255 108),Z6501,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3090 108),Z7264,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3294,Z7688,(R u1 Z36 1)⟩,⟨Z918,Z4456,Z918,Z918⟩,⟨(R u27 Z1565 27),Z5601,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2564 u52 52),(R (R Z6760 u52 52) u116 116),(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3472,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1112,(R (R Z4751 u8 8) u72 72),Z1112,Z1112⟩,⟨(R Z1786 u36 36),Z6021,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2795,Z6936,Z2795,Z2795⟩⟩,⟨⟨Z570,Z3721,Z570,Z570⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4857 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z6220 u52 52) u116 116),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2929 57),(R (R Z7124 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u111 (R u77 Z754 77) 111),(R (R Z4004 u8 8) u72 72),(R u111 (R u77 Z754 77) 111),(R u111 (R u77 Z754 77) 111)⟩,⟨Z1447,Z5188,Z1447,Z1447⟩,⟨(R u108 Z2271 108),Z6570,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3158,Z7409,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3312,(R (R Z7744 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z936,Z4544,Z936,Z936⟩,⟨Z1609,Z5750,Z1609,Z1609⟩,⟨Z2594,(R Z6820 u24 24),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z441 65),Z3539,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1145 u85 85),(R (R Z4767 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z1849 108),Z6066,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2815,Z6982,Z2815,Z2815⟩⟩,⟨⟨Z602,Z3786,Z602,Z602⟩,⟨Z1353,(R (R Z4883 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u121 Z2093 121),(R (R Z6336 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),Z7188,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z781,(R Z4084 u36 36),Z781,Z781⟩,⟨Z1508,Z5428,Z1508,Z1508⟩,⟨(R u46 Z2348 46),Z6618,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3199,(R (R Z7457 u52 52) u116 116),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3353,(R (R Z7793 u52 52) u116 116),(R u65 Z129 65)⟩,⟨Z1003,Z4616,Z1003,Z1003⟩,⟨Z1647,Z5871,Z1647,Z1647⟩,⟨(R u37 Z2712 37),Z6853,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z486,Z3599,Z486,Z486⟩,⟨Z1184,(R (R Z4801 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1894 101),Z6104,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2853,(R (R Z7033 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u109 109),Z3830,(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R u77 (R Z668 u69 69) 77) u109 109)⟩,⟨(R u91 Z1381 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2168 u110 110),Z6390,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2980 121),(R Z7230 u24 24),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z809,Z4244,Z809,Z809⟩,⟨Z1525,(R Z5469 u36 36),Z1525,Z1525⟩,⟨Z2435,(R (R Z6698 u52 52) u116 116),Z2435,Z2435⟩,⟨(R u111 Z3247 111),Z7512,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3278,(R Z7644 u24 24),(R u65 Z19 65)⟩,⟨Z887,Z4364,Z887,Z887⟩,⟨Z1545,Z5536,Z1545,Z1545⟩,⟨(R u121 Z2525 121),Z6738,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3417,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4712,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨(R Z2777 u38 38),Z6900,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z541 91),Z3661,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1249,(R (R Z4838 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u101 Z1987 101),Z6179,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2900,Z7086,Z2900,Z2900⟩⟩,⟨⟨Z708,Z3880,Z708,Z708⟩,⟨(R u27 Z1404 27),Z5158,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2259 108),(R (R Z6520 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3105,Z7271,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3299,Z7696,(R u1 Z40 1)⟩,⟨Z923,Z4472,Z923,Z923⟩,⟨(R u27 Z1572 27),Z5639,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,Z6782,Z2574,Z2574⟩⟩,⟨⟨Z345,Z3495,Z345,Z345⟩,⟨Z1132,(R (R Z4755 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1791,Z6028,Z1791,Z1791⟩,⟨Z2799,Z6943,Z2799,Z2799⟩⟩,⟨⟨Z582,Z3745,Z582,Z582⟩,⟨Z1324,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1324,Z1324⟩,⟨Z2054,Z6225,Z2054,Z2054⟩,⟨(R u121 Z2934 121),Z7134,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u111 Z759 111),(R (R Z4020 u8 8) u72 72),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u77 Z1476 77),(R Z5317 u36 36),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u108 Z2275 108),(R (R Z6587 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u46 Z3168 46),(R Z7432 u24 24),(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩⟩,⟨⟨⟨Z88,Z3316,(R (R Z7763 u52 52) u116 116),Z88⟩,⟨(R u91 Z964 91),(R Z4560 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1629,Z5803,Z1629,Z1629⟩,⟨(R Z2618 u52 52),Z6829,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z459,Z3568,Z459,Z459⟩,⟨(R u21 Z1160 21),(R (R Z4782 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1857,Z6071,Z1857,Z1857⟩,⟨Z2829,Z6998,Z2829,Z2829⟩⟩,⟨⟨(R u108 Z606 108),Z3792,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1357,(R (R Z4887 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u46 Z2122 46),(R Z6353 u24 24),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z2952 57),Z7193,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z789,Z4112,Z789,Z789⟩,⟨Z1512,(R Z5433 u36 36),Z1512,Z1512⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6622,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R Z3207 u110 110),Z7465,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3375,(R (R Z7813 u52 52) u116 116),(R Z162 u8 8)⟩,⟨(R (R Z1014 u24 24) u52 52),Z4640,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1651,Z5910,Z1651,Z1651⟩,⟨(R u101 Z2729 101),Z6861,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z497,Z3613,Z497,Z497⟩,⟨(R Z1196 u85 85),(R (R Z4805 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1932 101),Z6129,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2858,(R Z7041 u24 24),Z2858,Z2858⟩⟩,⟨⟨Z682,Z3840,Z682,Z682⟩,⟨(R u91 Z1385 91),(R Z4956 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2195 u44 44) u47 47),(R Z6455 u24 24),(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7238,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z819,Z4288,Z819,Z819⟩,⟨Z1529,Z5491,Z1529,Z1529⟩,⟨Z2455,Z6714,Z2455,Z2455⟩,⟨(R u111 Z3257 111),Z7523,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3282,(R (R (R Z7656 u24 24) u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z901,Z4412,Z901,Z901⟩,⟨Z1549,Z5571,Z1549,Z1549⟩,⟨Z2547,Z6747,Z2547,Z2547⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3436,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4728,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1737 u38 38),Z5997,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2781,Z6907,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z554 91),Z3689,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1253 u72 72),(R (R Z4844 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z1997 101),Z6197,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2908 u116 116),Z7094,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z723 u110 110),Z3891,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u91 Z1424 91),Z5172,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2263 108),Z6539,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3124 57),Z7290,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3303,(R (R Z7727 u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z927,Z4512,Z927,Z927⟩,⟨(R u91 Z1586 91),Z5733,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2586,(R (R Z6789 u52 52) u116 116),Z2586,Z2586⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3510,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1136,(R (R Z4759 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1812,Z6046,Z1812,Z1812⟩,⟨Z2803,Z6950,Z2803,Z2803⟩⟩,⟨⟨(R Z590 u44 44),Z3756,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1331,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1331,Z1331⟩,⟨(R Z2061 u72 72),Z6305,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2940 121),Z7142,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 Z764 77),(R (R Z4036 u8 8) u72 72),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R Z1495 u85 85),Z5338,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 Z2332 46),Z6593,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u46 Z3175 46),Z7441,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3322,Z7767,(R u1 Z101 1)⟩,⟨(R u91 Z973 91),(R Z4576 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1634,Z5847,Z1634,Z1634⟩,⟨(R Z2641 u116 116),Z6839,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z472,Z3575,Z472,Z472⟩,⟨(R u21 Z1164 21),(R (R Z4792 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1879 37),(R (R Z6087 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2834,Z7006,Z2834,Z2834⟩⟩,⟨⟨(R u108 Z610 108),Z3814,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1365 27),(R (R Z4894 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 Z2136 46),Z6366,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u57 Z2956 57),Z7201,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4160,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1516,Z5452,Z1516,Z1516⟩,⟨(R u111 Z2418 111),(R (R Z6690 u52 52) u116 116),(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨Z3211,(R (R Z7485 u52 52) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3382,Z7817,(R (R Z167 u8 8) u36 36)⟩,⟨Z1021,Z4660,Z1021,Z1021⟩,⟨Z1655,Z5946,Z1655,Z1655⟩,⟨(R u101 Z2740 101),(R (R Z6880 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z504,Z3619,Z504,Z504⟩,⟨(R Z1200 u85 85),(R (R Z4810 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1938 101),Z6136,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2867,(R (R Z7049 u52 52) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R u46 Z686 46),Z3859,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1390 91),Z5079,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 (R u108 Z2203 108) 111),(R (R (R Z6478 u24 24) u52 52) u116 116),(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7253 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z826,Z4308,Z826,Z826⟩,⟨Z1533,Z5498,Z1533,Z1533⟩,⟨(R u111 Z2469 111),Z6720,(R u111 Z2469 111),(R u111 Z2469 111)⟩,⟨Z3266,(R (R Z7535 u52 52) u116 116),Z3266,Z3266⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3271,(R (R Z7562 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4332 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1538,Z5510,Z1538,Z1538⟩,⟨(R u108 Z2480 108),Z6728,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R Z190 u72 72),Z3390,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1037 u116 116),Z4684,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5961,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2760,Z6886,Z2760,Z2760⟩⟩,⟨⟨Z510,Z3637,Z510,Z510⟩,⟨Z1234,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1234,Z1234⟩,⟨(R u37 Z1961 37),(R (R Z6155 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2887,Z7072,Z2887,Z2887⟩⟩,⟨⟨(R u46 Z691 46),Z3864,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1397 27),Z5093,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2252 108),Z6496,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3074 u52 52),(R (R Z7261 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3291,(R (R (R Z7682 u24 24) u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z911,(R Z4432 u36 36),Z911,Z911⟩,⟨(R u27 Z1559 27),Z5584,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2560,Z6754,Z2560,Z2560⟩⟩,⟨⟨Z300,Z3465,Z300,Z300⟩,⟨(R u21 Z1103 21),(R (R Z4744 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1762,(R (R Z6016 u52 52) u116 116),Z1762,Z1762⟩,⟨Z2792,Z6916,Z2792,Z2792⟩⟩,⟨⟨Z565,Z3716,Z565,Z565⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2019,(R (R Z6217 u52 52) u116 116),Z2019,Z2019⟩,⟨(R u57 Z2923 57),(R Z7116 u24 24),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u77 Z751 77),(R (R Z3992 u8 8) u72 72),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u91 Z1429 91),Z5179,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2268 108),Z6557,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3144 121),Z7403,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3308,Z7738,(R u65 Z65 65)⟩,⟨Z933,Z4532,Z933,Z933⟩,⟨(R u91 Z1597 91),Z5747,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2591 u116 116),(R (R Z6802 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R Z429 u13 13),Z3521,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1141,(R (R Z4764 u8 8) u72 72),Z1141,Z1141⟩,⟨Z1845,Z6059,Z1845,Z1845⟩,⟨Z2810,(R Z6972 u24 24),Z2810,Z2810⟩⟩,⟨⟨Z596,Z3780,Z596,Z596⟩,⟨Z1350,(R (R Z4877 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u57 Z2076 57),(R (R Z6333 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2945 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z777,Z4064,Z777,Z777⟩,⟨Z1504,Z5420,Z1504,Z1504⟩,⟨(R u46 Z2341 46),(R (R Z6615 u52 52) u116 116),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3193,Z7451,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3341,Z7775,(R u65 Z125 65)⟩,⟨Z985,Z4600,Z985,Z985⟩,⟨Z1643,Z5857,Z1643,Z1643⟩,⟨Z2700,Z6847,Z2700,Z2700⟩⟩,⟨⟨Z482,Z3593,Z482,Z482⟩,⟨Z1181,(R (R Z4798 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1889 101),Z6092,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2845,Z7015,Z2845,Z2845⟩⟩,⟨⟨(R u77 Z656 77),Z3824,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u91 Z1378 91),(R (R Z4900 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2158 108),(R (R Z6386 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2977 121),Z7212,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z804,Z4188,Z804,Z804⟩,⟨Z1521,Z5462,Z1521,Z1521⟩,⟨(R u111 (R Z2431 u109 109) 111),(R (R Z6695 u52 52) u116 116),(R u111 (R Z2431 u109 109) 111),(R u111 (R Z2431 u109 109) 111)⟩,⟨(R u111 Z3240 111),(R (R (R Z7508 u24 24) u52 52) u116 116),(R u111 Z3240 111),(R u111 Z3240 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3275,(R (R (R Z7639 u24 24) u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z866 65),Z4352,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1542,Z5529,Z1542,Z1542⟩,⟨(R u121 Z2516 121),Z6734,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z247,Z3410,Z247,Z247⟩,⟨(R Z1041 u116 116),Z4700,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5974,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2771,(R (R Z6897 u52 52) u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u27 Z522 27),Z3644,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1242,(R (R Z4835 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u37 Z1974 37),Z6174,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2894,Z7080,Z2894,Z2894⟩⟩,⟨⟨(R u77 Z702 77),Z3874,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u27 Z1401 27),(R Z5138 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2256 108),(R (R Z6517 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3094 108),(R (R Z7268 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3295,(R (R Z7693 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z920,Z4460,Z920,Z920⟩,⟨(R u27 Z1566 27),Z5606,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2565 u52 52),Z6761,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3475,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1113,(R (R Z4752 u8 8) u72 72),Z1113,Z1113⟩,⟨(R Z1787 u36 36),Z6024,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2796,Z6937,Z2796,Z2796⟩⟩,⟨⟨Z576,Z3722,Z576,Z576⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4858 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6221,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2930 121),Z7126,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z755,(R (R Z4008 u8 8) u72 72),Z755,Z755⟩,⟨(R u21 Z1449 21),Z5190,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2272 108),Z6572,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u46 Z3161 46),Z7410,(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3313,Z7745,(R u65 Z69 65)⟩,⟨(R u27 Z941 27),Z4548,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1622,Z5751,Z1622,Z1622⟩,⟨Z2606,(R (R (R Z6825 u24 24) u52 52) u116 116),Z2606,Z2606⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3563,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1146 u85 85),(R (R Z4777 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1851,Z6067,Z1851,Z1851⟩,⟨Z2819,(R (R Z6988 u52 52) u116 116),Z2819,Z2819⟩⟩,⟨⟨Z603,Z3787,Z603,Z603⟩,⟨Z1354,(R (R Z4884 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u121 Z2100 121),Z6340,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2949 57),(R Z7190 u24 24),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z783,Z4096,Z783,Z783⟩,⟨Z1509,Z5430,Z1509,Z1509⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6619,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3202,Z7458,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,Z7794,(R u65 Z130 65)⟩,⟨(R Z1010 u24 24),Z4620,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1648,Z5872,Z1648,Z1648⟩,⟨(R u37 Z2714 37),Z6854,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z488,Z3602,Z488,Z488⟩,⟨Z1193,(R (R Z4802 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1896 101),Z6114,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2855,Z7034,Z2855,Z2855⟩⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),Z3835,(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R u77 (R Z669 u69 69) 77) u109 109)⟩,⟨(R u91 Z1382 91),Z4910,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2170,Z6393,Z2170,Z2170⟩,⟨(R u121 Z2981 121),(R (R (R Z7234 u24 24) u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z813,Z4256,Z813,Z813⟩,⟨Z1526,(R Z5470 u36 36),Z1526,Z1526⟩,⟨(R u46 Z2449 46),(R (R Z6699 u52 52) u116 116),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨(R u111 Z3251 111),(R (R Z7518 u52 52) u116 116),(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3279,(R (R (R Z7648 u24 24) u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z894,Z4368,Z894,Z894⟩,⟨Z1546,Z5540,Z1546,Z1546⟩,⟨(R u121 Z2529 121),(R (R Z6744 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3420,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4716,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5990,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z6902,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z544 91),Z3663,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1250 u72 72),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1988 101),(R Z6185 u24 24),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2901,(R (R Z7091 u52 52) u116 116),Z2901,Z2901⟩⟩,⟨⟨Z709,Z3881,Z709,Z709⟩,⟨(R u91 Z1421 91),Z5159,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2260 108),Z6525,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3106 57),(R (R Z7287 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3300,(R (R Z7701 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z924,(R Z4476 u36 36),Z924,Z924⟩,⟨(R u91 Z1580 91),Z5661,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2577,Z6783,Z2577,Z2577⟩⟩,⟨⟨Z346,Z3496,Z346,Z346⟩,⟨Z1133,(R (R Z4756 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨Z2800,Z6945,Z2800,Z2800⟩⟩,⟨⟨(R Z587 u44 44),Z3746,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1326,(R (R (R Z4864 u8 8) u36 36) u72 72),Z1326,Z1326⟩,⟨Z2058,Z6226,Z2058,Z2058⟩,⟨(R u121 Z2935 121),Z7135,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u111 Z760 111),(R (R Z4024 u8 8) u72 72),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1477,Z5320,Z1477,Z1477⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6588 u52 52) u116 116),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u46 Z3172 46),Z7434,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,(R (R Z7764 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R u91 Z967 91),(R Z4564 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1630 u24 24),Z5805,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2619 u52 52),Z6830,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z462,Z3570,Z462,Z462⟩,⟨(R u21 Z1161 21),(R (R Z4784 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u108 Z1859 108),Z6072,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2830,Z7000,Z2830,Z2830⟩⟩,⟨⟨(R u108 Z607 108),Z3810,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1358,(R (R Z4888 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u46 Z2124 46),(R Z6355 u24 24),(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u57 Z2953 57),Z7194,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z790,Z4116,Z790,Z790⟩,⟨Z1513,Z5437,Z1513,Z1513⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6624,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R Z3208 u110 110),Z7466,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3376,(R (R Z7814 u52 52) u116 116),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1015 u24 24) u52 52),Z4644,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z1652,Z5918,Z1652,Z1652⟩,⟨(R u101 Z2732 101),Z6862,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z498,Z3614,Z498,Z498⟩,⟨(R Z1197 u85 85),(R (R Z4806 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1934 101),Z6130,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2859,Z7043,Z2859,Z2859⟩⟩,⟨⟨Z683,Z3841,Z683,Z683⟩,⟨(R u91 Z1387 91),Z4989,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R u108 Z2197 108) 111),(R Z6457 u24 24),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7244 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z822,Z4292,Z822,Z822⟩,⟨Z1530,Z5492,Z1530,Z1530⟩,⟨(R u111 (R u108 Z2466 108) 111),Z6716,(R u111 (R u108 Z2466 108) 111),(R u111 (R u108 Z2466 108) 111)⟩,⟨Z3259,(R (R Z7527 u52 52) u116 116),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3283,(R Z7657 u24 24),(R u65 Z26 65)⟩,⟨Z904,Z4416,Z904,Z904⟩,⟨Z1551,Z5574,Z1551,Z1551⟩,⟨Z2548,Z6749,Z2548,Z2548⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3437,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1095,Z4732,Z1095,Z1095⟩,⟨Z1755,Z5998,Z1755,Z1755⟩,⟨Z2784,Z6908,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z555 91),Z3690,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1254,(R (R Z4845 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6199,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R Z2910 u116 116),(R Z7108 u24 24),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z724,(R (R Z3976 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1425 91),Z5174,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2264 108),(R (R Z6553 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3132 121),Z7291,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3304,(R (R Z7728 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z929,(R Z4516 u36 36),Z929,Z929⟩,⟨(R u91 Z1590 91),Z5734,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2587,Z6790,Z2587,Z2587⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3512,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1137,(R (R Z4760 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1813,(R Z6053 u24 24),Z1813,Z1813⟩,⟨Z2804,Z6951,Z2804,Z2804⟩⟩,⟨⟨(R Z591 u44 44),Z3763,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1332,(R (R Z4869 u8 8) u72 72),Z1332,Z1332⟩,⟨(R Z2062 u72 72),Z6313,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2941 121),Z7143,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u111 (R u77 Z765 77) 111),(R (R Z4040 u8 8) u72 72),(R u111 (R u77 Z765 77) 111),(R u111 (R u77 Z765 77) 111)⟩,⟨Z1500,Z5371,Z1500,Z1500⟩,⟨(R u46 Z2333 46),Z6594,(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨(R u46 Z3178 46),Z7444,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3326,Z7768,(R u65 Z115 65)⟩,⟨(R u91 Z977 91),(R Z4580 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1636,Z5848,Z1636,Z1636⟩,⟨(R Z2642 u116 116),Z6840,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z475,Z3578,Z475,Z475⟩,⟨Z1167,(R (R Z4793 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u37 Z1880 37),(R (R Z6088 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2837,Z7007,Z2837,Z2837⟩⟩,⟨⟨(R u108 Z611 108),Z3816,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1371 27),(R (R Z4895 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2145 108),Z6369,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2973 121),(R Z7203 u24 24),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4163,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1517,(R Z5454 u36 36),Z1517,Z1517⟩,⟨(R u111 Z2427 111),(R (R Z6691 u52 52) u116 116),(R u111 Z2427 111),(R u111 Z2427 111)⟩,⟨Z3233,Z7486,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z181,Z3384,(R (R Z7849 u52 52) u116 116),Z181⟩,⟨Z1026,Z4664,Z1026,Z1026⟩,⟨Z1656,Z5950,Z1656,Z1656⟩,⟨(R Z2748 u85 85),Z6881,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z506,Z3620,Z506,Z506⟩,⟨Z1228,(R (R Z4811 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u101 Z1941 101),Z6138,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2873,Z7050,Z2873,Z2873⟩⟩,⟨⟨(R u46 Z687 46),Z3860,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1391 91),Z5081,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2205 108),(R (R (R Z6479 u24 24) u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7254,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4316,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1534,Z5506,Z1534,Z1534⟩,⟨(R u111 Z2470 111),Z6721,(R u111 Z2470 111),(R u111 Z2470 111)⟩,⟨Z3267,Z7536,Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3272,(R (R Z7563 u52 52) u116 116),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4340,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1539,Z5518,Z1539,Z1539⟩,⟨Z2481,Z6729,Z2481,Z2481⟩⟩,⟨⟨Z191,Z3401,Z191,Z191⟩,⟨(R Z1038 u116 116),Z4688,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5962,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2764,Z6887,Z2764,Z2764⟩⟩,⟨⟨Z511,Z3639,Z511,Z511⟩,⟨Z1236,(R (R Z4831 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u37 Z1962 37),(R (R Z6156 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2888,Z7073,Z2888,Z2888⟩⟩,⟨⟨(R u77 Z698 77),Z3866,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1398 27),Z5095,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2253 108),Z6497,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7262,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3292,(R (R (R Z7683 u24 24) u52 52) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z4444,Z913,Z913⟩,⟨(R u27 Z1560 27),Z5587,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2561,Z6755,Z2561,Z2561⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3470,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1104 21),(R (R Z4745 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1763,Z6018,Z1763,Z1763⟩,⟨Z2793,(R Z6934 u24 24),Z2793,Z2793⟩⟩,⟨⟨Z566,Z3718,Z566,Z566⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4855 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6218 u52 52) u116 116),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u57 Z2924 57),Z7118,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u77 Z752 77),(R (R Z3996 u8 8) u72 72),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u91 Z1430 91),Z5181,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2269 108),Z6559,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3149 121),(R (R Z7407 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3310,Z7739,(R u65 Z66 65)⟩,⟨Z934,Z4536,Z934,Z934⟩,⟨(R u91 Z1598 91),Z5748,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2592,Z6805,Z2592,Z2592⟩⟩,⟨⟨(R u65 Z434 65),Z3524,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1143 u85 85),(R (R Z4765 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 Z1846 108),Z6062,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2811,(R (R (R Z6978 u24 24) u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨(R u108 Z598 108),Z3783,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1351,(R (R Z4880 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u57 Z2080 57),(R (R Z6334 u52 52) u116 116),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2946,(R (R Z7169 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z778,Z4072,Z778,Z778⟩,⟨Z1505,(R Z5421 u36 36),Z1505,Z1505⟩,⟨(R u46 Z2342 46),(R (R Z6616 u52 52) u116 116),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3195,Z7452,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R (R Z7791 u52 52) u116 116),(R u65 Z126 65)⟩,⟨Z989,Z4608,Z989,Z989⟩,⟨Z1644,Z5869,Z1644,Z1644⟩,⟨(R u37 Z2703 37),Z6848,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z484,Z3595,Z484,Z484⟩,⟨Z1182,(R (R Z4799 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1890 101),Z6100,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2847,(R (R Z7031 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z3828,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1379 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2159 108),(R (R Z6387 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2978 121),(R Z7228 u24 24),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z806,Z4196,Z806,Z806⟩,⟨Z1523,Z5463,Z1523,Z1523⟩,⟨(R u111 (R Z2432 u109 109) 111),(R (R Z6696 u52 52) u116 116),(R u111 (R Z2432 u109 109) 111),(R u111 (R Z2432 u109 109) 111)⟩,⟨(R u111 Z3245 111),(R Z7509 u24 24),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3276,(R Z7640 u24 24),(R u1 Z17 1)⟩,⟨Z883,Z4356,Z883,Z883⟩,⟨Z1543,Z5530,Z1543,Z1543⟩,⟨(R u121 Z2519 121),(R Z6736 u24 24),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3413,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1044 21),Z4704,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5981 u24 24),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2774 u38 38),Z6898,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u27 Z528 27),Z3645,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1245,(R (R Z4836 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u101 Z1985 101),Z6177,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2895,Z7081,Z2895,Z2895⟩⟩,⟨⟨(R u77 Z703 77),Z3875,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u27 Z1402 27),Z5141,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2257 108),(R (R Z6518 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3097 108),Z7269,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3297,Z7694,(R u1 Z38 1)⟩,⟨Z921,Z4464,Z921,Z921⟩,⟨(R u27 Z1570 27),Z5625,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2567 u52 52),Z6762,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3489,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1114,(R (R Z4753 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1788 u36 36),Z6025,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2797,Z6938,Z2797,Z2797⟩⟩,⟨⟨Z577,Z3724,Z577,Z577⟩,⟨Z1307,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1307,Z1307⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6223,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2931 121),Z7128,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u111 Z757 111),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u21 Z1456 21),Z5191,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2273 108),(R (R Z6585 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u46 Z3166 46),(R (R (R Z7430 u24 24) u52 52) u116 116),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3314,Z7746,(R u65 Z70 65)⟩,⟨(R u27 Z945 27),Z4552,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1627 u24 24),Z5752,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2613,(R Z6826 u24 24),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z447 65),Z3564,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1147,(R (R Z4778 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u108 Z1853 108),Z6069,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2824,Z6989,Z2824,Z2824⟩⟩,⟨⟨(R u108 Z604 108),Z3789,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1355,(R (R Z4885 u8 8) u72 72),Z1355,Z1355⟩,⟨(R Z2112 u109 109),Z6341,(R Z2112 u109 109),(R Z2112 u109 109)⟩,⟨(R u57 Z2950 57),Z7191,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z784,Z4100,Z784,Z784⟩,⟨Z1510,Z5431,Z1510,Z1510⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6620,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R Z3205 u110 110),Z7459,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨Z139,Z3372,Z7795,Z139⟩,⟨(R (R Z1011 u24 24) u52 52),Z4624,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1649,Z5874,Z1649,Z1649⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6859 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z491,Z3603,Z491,Z491⟩,⟨Z1194,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1899 101),(R Z6121 u24 24),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2856,Z7035,Z2856,Z2856⟩⟩,⟨⟨(R (R u77 (R Z670 u69 69) 77) u109 109),Z3837,(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R u77 (R Z670 u69 69) 77) u109 109)⟩,⟨(R u91 Z1383 91),Z4912,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2193 u44 44) u47 47),(R Z6453 u24 24),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u121 Z2982 121),(R Z7235 u24 24),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z815,Z4272,Z815,Z815⟩,⟨Z1527,(R Z5471 u36 36),Z1527,Z1527⟩,⟨(R u46 Z2450 46),(R (R Z6700 u52 52) u116 116),(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3252,Z7519,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3280,(R Z7649 u24 24),(R u65 Z22 65)⟩,⟨Z896,Z4396,Z896,Z896⟩,⟨Z1547,Z5569,Z1547,Z1547⟩,⟨Z2537,Z6745,Z2537,Z2537⟩⟩,⟨⟨Z290,Z3432,Z290,Z290⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4720,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5993,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2779 u38 38),(R Z6905 u24 24),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z548 91),Z3665,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1251 u72 72),(R (R Z4842 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u111 (R u101 Z1995 101) 111),(R Z6187 u24 24),(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,⟨Z2905,Z7092,Z2905,Z2905⟩⟩,⟨⟨Z711,Z3883,Z711,Z711⟩,⟨(R u91 Z1422 91),Z5162,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2261 108),Z6534,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3112 57),(R (R Z7288 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3301,Z7703,(R u1 Z42 1)⟩,⟨Z925,Z4500,Z925,Z925⟩,⟨(R u91 Z1584 91),Z5687,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,Z6784,Z2584,Z2584⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3508,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1134,(R (R Z4757 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1801,Z6034,Z1801,Z1801⟩,⟨Z2801,(R Z6947 u24 24),Z2801,Z2801⟩⟩,⟨⟨(R Z588 u44 44),Z3747,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1329,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1329,Z1329⟩,⟨(R Z2059 u72 72),Z6293,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2938 121),Z7136,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 Z761 77),(R (R Z4028 u8 8) u72 72),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u77 Z1483 77),Z5327,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6590,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3173,Z7435,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,(R (R Z7765 u52 52) u116 116),(R u1 Z92 1)⟩,⟨(R u91 Z970 91),(R Z4568 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1631 u24 24),Z5829,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2632,(R (R Z6835 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨Z463,Z3572,Z463,Z463⟩,⟨(R u21 Z1162 21),(R (R Z4785 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z1862 108),(R (R Z6085 u52 52) u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2832,Z7001,Z2832,Z2832⟩⟩,⟨⟨Z608,Z3811,Z608,Z608⟩,⟨(R u27 Z1363 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 Z2134 46),Z6357,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 Z2954 57),(R (R Z7198 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z793,Z4120,Z793,Z793⟩,⟨Z1514,Z5441,Z1514,Z1514⟩,⟨(R u111 Z2414 111),Z6628,(R u111 Z2414 111),(R u111 Z2414 111)⟩,⟨(R Z3209 u110 110),(R (R Z7483 u52 52) u116 116),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3378,Z7815,(R (R Z164 u8 8) u36 36)⟩,⟨Z1016,Z4652,Z1016,Z1016⟩,⟨Z1653,Z5922,Z1653,Z1653⟩,⟨(R u101 Z2734 101),(R (R Z6878 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z499,Z3615,Z499,Z499⟩,⟨(R Z1198 u85 85),(R (R Z4807 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1935 101),Z6131,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2861,Z7044,Z2861,Z2861⟩⟩,⟨⟨(R u46 Z684 46),Z3854,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1388 91),Z5005,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2198 108),(R Z6459 u24 24),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7248,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4300,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1531,Z5494,Z1531,Z1531⟩,⟨(R u111 (R u108 Z2467 108) 111),Z6717,(R u111 (R u108 Z2467 108) 111),(R u111 (R u108 Z2467 108) 111)⟩,⟨Z3264,Z7528,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3284,(R Z7658 u24 24),(R u65 Z27 65)⟩,⟨Z906,Z4420,Z906,Z906⟩,⟨Z1552,Z5576,Z1552,Z1552⟩,⟨Z2551,Z6750,Z2551,Z2551⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3439,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u21 Z1100 21),(R (R Z4733 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1759,Z6000,Z1759,Z1759⟩,⟨Z2788,Z6909,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z557 91),Z3691,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4846 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6201,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R Z2911 u116 116),(R Z7109 u24 24),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z729,(R (R Z3980 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1426 91),Z5175,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2265 108),(R (R Z6554 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3136 121),(R Z7399 u24 24),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3305,(R (R Z7729 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z930,Z4520,Z930,Z930⟩,⟨(R u91 Z1591 91),Z5735,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2588 u116 116),Z6791,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3514,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1138,(R (R Z4761 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1814,(R Z6055 u24 24),Z1814,Z1814⟩,⟨Z2805,(R (R Z6955 u52 52) u116 116),Z2805,Z2805⟩⟩,⟨⟨Z592,Z3775,Z592,Z592⟩,⟨Z1344,(R (R Z4871 u8 8) u72 72),Z1344,Z1344⟩,⟨(R Z2063 u72 72),Z6317,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2942 121),(R (R Z7148 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u111 (R u77 Z766 77) 111),(R (R Z4044 u8 8) u72 72),(R u111 (R u77 Z766 77) 111),(R u111 (R u77 Z766 77) 111)⟩,⟨Z1501,Z5385,Z1501,Z1501⟩,⟨(R u46 Z2335 46),Z6598,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3180,Z7445,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,(R (R Z7772 u52 52) u116 116),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),(R Z4584 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1640,Z5850,Z1640,Z1640⟩,⟨(R Z2644 u116 116),(R (R Z6844 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z478,Z3579,Z478,Z478⟩,⟨Z1168,(R (R Z4794 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u37 Z1882 37),Z6089,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2839,Z7008,Z2839,Z2839⟩⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,⟨(R u27 Z1372 27),(R (R Z4896 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2147 108),Z6370,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2974 121),Z7205,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z800,Z4164,Z800,Z800⟩,⟨Z1518,Z5457,Z1518,Z1518⟩,⟨(R u111 Z2428 111),(R (R Z6692 u52 52) u116 116),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R Z3234 u47 47),(R Z7502 u24 24),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨Z187,Z3385,(R (R Z7850 u52 52) u116 116),Z187⟩,⟨Z1027,Z4668,Z1027,Z1027⟩,⟨Z1657,Z5954,Z1657,Z1657⟩,⟨Z2753,Z6882,Z2753,Z2753⟩⟩,⟨⟨Z507,Z3632,Z507,Z507⟩,⟨Z1229,(R (R Z4813 u8 8) u72 72),Z1229,Z1229⟩,⟨(R Z1957 u110 110),Z6140,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R (R Z2881 u24 24) u52 52),Z7051,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z688,Z3861,Z688,Z688⟩,⟨(R u91 Z1393 91),Z5083,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 Z2207 111),(R (R (R Z6480 u24 24) u52 52) u116 116),(R u111 Z2207 111),(R u111 Z2207 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7255,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4320,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1535,Z5507,Z1535,Z1535⟩,⟨(R u111 Z2471 111),Z6722,(R u111 Z2471 111),(R u111 Z2471 111)⟩,⟨Z3268,(R (R Z7542 u52 52) u116 116),Z3268,Z3268⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41512 ok41512)
