import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s24287 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1597451) (lf 90119) (lf 90119)) (node (lf 8412526040113757855906) (lf 9372080991117006307372) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557105825) (lf 7674728317161321299980) (lf 106115557105825) (lf 106115557105825)) (lf 62129856716849)) (node (node (lf 1155085) (lf 1080971125033140276) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 806229005224329230) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7584096337) (lf 8707745992987516633114) (lf 7584096337) (lf 7584096337)) (lf 1693419988264583224)) (node (node (lf 10805780631) (lf 131955623329876) (lf 10805780631) (lf 10805780631)) (node (lf 16443154597) (lf 103366106071100) (lf 16443154597) (lf 16443154597)) (node (lf 69825498701911) (lf 107763951239216) (lf 69825498701911) (lf 69825498701911)) (lf 3178765)) (node (node (lf 87421577519247) (lf 8486511165991677591580) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311901) (lf 103363220307976) (lf 68723839311901) (lf 68723839311901)) (lf 15504023721) (lf 3260753))) (node (node (node (lf 1597575) (lf 12886040640) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 9372081013107238862932) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 90169483231246) (lf 1613893) (lf 1613893)) (lf 16175177937)) (node (node (lf 927828394254614662) (lf 138551552344184) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1071961176731410598) (lf 846775146571595802) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5704933445) (lf 107762877497376) (lf 5704933445) (lf 5704933445)) (lf 16846250171)) (node (node (lf 120407194837147) (lf 8264852999531353325596) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564839) (lf 130849870561350) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161129118) (lf 13959299142) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195163)) (node (node (lf 53328528793625) (lf 1144000075715772444) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138605) (lf 8707745983091911983112) (lf 106115557138605) (lf 106115557138605)) (lf 16846282987) (lf 3342687))) (node (node (node (lf 13221798021) (lf 16912572540) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 846775145363636232) (lf 97318121808009) (lf 97318121808009)) (node (lf 180325276237832) (lf 846754799969337358) (lf 180325276237832) (lf 180325276237832)) (lf 2056439)) (node (node (lf 12147957893) (lf 10469965852) (lf 12147957893) (lf 12147957893)) (node (lf 11215908654132681343016) (lf 1112518861070893088) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108007568553951382) (lf 8707800039481580060704) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14093884496544902529086)) (node (node (lf 2214830093) (lf 6420241642551826022428) (lf 2214830093) (lf 2214830093)) (node (lf 12416622761) (lf 7231754255613330292744) (lf 12416622761) (lf 12416622761)) (node (lf 1843361) (lf 936845484885590064) (lf 1843361) (lf 1843361)) (lf 3309873)) (node (node (lf 123708011454617) (lf 6862972514117985091624) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592303) (lf 84671790792716) (lf 4362592303) (lf 4362592303)) (lf 139104127590605) (lf 3309933))) (node (node (node (lf 2751668233) (lf 92367030124555) (lf 2751668233) (lf 2751668233)) (node (lf 33538124849165) (lf 806241099718197260) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925259) (lf 738675005982015514) (lf 1925259) (lf 1925259)) (lf 7852433461)) (node (node (lf 10671546515) (lf 11543707692) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 2023494) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 7231970443788607258660) (lf 14967070875) (lf 14967070875)) (lf 17114603713)) (node (node (lf 52229017165851) (lf 9297942725255005323292) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548349) (lf 87970057289736) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 8707863109667572662340) (lf 15906676901) (lf 15906676901)) (lf 3522881)) (node (node (lf 10773132750418941878306) (lf 9298023796645367906344) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 17114325167) (lf 7674584201973245181964) (lf 17114325167) (lf 17114325167)) (lf 69826438291503) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 13087506460) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 1135002771931463726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953526449) (lf 999876089399001100) (lf 12953526449) (lf 12953526449)) (lf 1657386792661942320)) (node (node (lf 1206988891270258698) (lf 1144021520219095098) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1433647) (lf 846775145766289422) (lf 1433647) (lf 1433647)) (node (lf 131955422773452) (lf 1062934181703106586) (lf 131955422773452) (lf 131955422773452)) (lf 8389615723)) (node (node (lf 1319065) (lf 138553498501216) (lf 1319065) (lf 1319065)) (node (lf 466967) (lf 999906881429028932) (lf 466967) (lf 466967)) (node (lf 69825364418591) (lf 129754184122416) (lf 69825364418591) (lf 69825364418591)) (lf 3293453)) (node (node (lf 122608365592731) (lf 9371954881531346681884) (lf 122608365592731) (lf 122608365592731)) (node (lf 95509714830349899919622172) (lf 122054918258696) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 131956832239784) (lf 3391829))) (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 9372081028500401651824) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276964839618) (lf 8707601871202370748430) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132507057660081)) (node (node (lf 1204243) (lf 95667712540696) (lf 1204243) (lf 1204243)) (node (lf 1071961176664227982) (lf 98416626024474) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1745107) (lf 130852622024736) (lf 1745107) (lf 1745107)) (lf 8389615725)) (node (node (lf 8043492070650799079562) (lf 9297870667660967264284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023591) (lf 1062963873282097232) (lf 2023591) (lf 2023591)) (node (lf 6510338129) (lf 122059750096976) (lf 6510338129) (lf 6510338129)) (lf 3211553)) (node (node (lf 53330676293657) (lf 9297933719155262193694) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472877) (lf 1062924286098456584) (lf 139101174472877) (lf 139101174472877)) (lf 68726792478765) (lf 3539297))) (node (node (node (lf 1543626759) (lf 1080949679992627228) (lf 1543626759) (lf 1543626759)) (node (lf 11342749833) (lf 74774777217032) (lf 11342749833) (lf 11342749833)) (node (lf 1679555) (lf 8781532962685419290638) (lf 1679555) (lf 1679555)) (lf 1859763)) (node (node (lf 954848893111255172) (lf 95668786282536) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 97318524526761) (lf 882803944261713956) (lf 97318524526761) (lf 97318524526761)) (node (lf 15034138836) (lf 107763145932836) (lf 15034138836) (lf 15034138836)) (lf 17114816735)) (node (node (lf 88521223397517) (lf 8412490002516081475612) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 8781280757807751200776) (lf 12416524441) (lf 12416524441)) (node (lf 15369789603) (lf 8707800048277673082928) (lf 15369789603) (lf 15369789603)) (lf 3359031)) (node (node (lf 1008911880453079196) (lf 6862999535715749363752) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341791) (lf 693631313126834188) (lf 4228341791) (lf 4228341791)) (lf 9298240007368016167084) (lf 3285391))) (node (node (node (lf 756688309476966532) (lf 783720902490964012) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915728511141) (lf 76970511982604) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027432077) (lf 114359544709146) (lf 14027432077) (lf 14027432077)) (lf 16443547861)) (node (node (lf 14429642887) (lf 131953073193006) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 16577593424) (lf 1532083) (lf 1532083)) (node (lf 8389402715) (lf 8781532974780047196196) (lf 8389402715) (lf 8389402715)) (lf 16175079617)) (node (node (lf 52229017165839) (lf 8412553052910864777244) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311931) (lf 7674566185375712411656) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307497435301) (lf 1062963868517138502) (lf 130307497435301) (lf 130307497435301)) (lf 3227973)) (node (node (lf 95119098552483) (lf 9371900844932887904296) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221944865) (lf 107761535320076) (lf 35738221944865) (lf 35738221944865)) (lf 132507192058031) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 11543863340) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 9298194943326812946490) (lf 6912598055) (lf 6912598055)) (node (lf 1597507) (lf 8707800028486463782924) (lf 1597507) (lf 1597507)) (lf 132507192107217)) (node (node (lf 918828892453707914) (lf 1135023667417153620) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318524477583) (lf 98415820718094) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 8781587012478017601562) (lf 1728595) (lf 1728595)) (lf 8255266875)) (node (node (lf 10805780617) (lf 138554572243056) (lf 10805780617) (lf 10805780617)) (node (lf 1515699) (lf 1112519962998456388) (lf 1515699) (lf 1515699)) (node (lf 140202833862871) (lf 114361826410556) (lf 140202833862871) (lf 140202833862871)) (lf 3260687)) (node (node (lf 8191075032088930599054) (lf 9298185919634883772444) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187757) (lf 792708305905909768) (lf 106115557187757) (lf 106115557187757)) (lf 1925227) (lf 3178845))) (node (node (node (lf 1122437) (lf 15436636262) (lf 1122437) (lf 1122437)) (node (lf 10920724715757726105608) (lf 806229004821676040) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412670172895966150788) (lf 9530032142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16174948529)) (node (node (lf 1269907) (lf 95667980976156) (lf 1269907) (lf 1269907)) (node (lf 62125695688749) (lf 1071955127940530202) (lf 62125695688749) (lf 62125695688749)) (node (lf 2007253) (lf 8781496943784004911136) (lf 2007253) (lf 2007253)) (lf 16980599021)) (node (node (lf 1286173) (lf 7084306414808068325404) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 1062971569863491678) (lf 3825639449) (lf 3825639449)) (node (lf 1585320401457250336) (lf 130856782774366) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227941)) (node (node (lf 10625756967207516225560) (lf 9298194927933650157598) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100905971869) (lf 8707863076682223829000) (lf 139100905971869) (lf 139100905971869)) (lf 68726792429613) (lf 3457381))) (node (node (node (lf 9597689991) (lf 1135014319085289502) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 1071955126732570632) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695939) (lf 8707800029585975410702) (lf 1695939) (lf 1695939)) (lf 8389599349)) (node (node (lf 954862087519273092) (lf 98967589650476) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 106114751766697) (lf 1112503468176310308) (lf 106114751766697) (lf 106114751766697)) (node (lf 15034122392) (lf 129753378816036) (lf 15034122392) (lf 15034122392)) (lf 140204578824415)) (node (node (lf 103914386186381) (lf 9297933718055750565916) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550665754) (lf 8707502788712033533960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 59930162274341) (lf 882808885755805756) (lf 59930162274341) (lf 59930162274341)) (lf 3391803)) (node (node (lf 11208532131) (lf 9297969753449839362088) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 6493974566855176880140) (lf 12953575611) (lf 12953575611)) (lf 9298240007367613317292) (lf 3482023))) (node (node (node (lf 92369178402950) (lf 1026927928967725100) (lf 92369178402950) (lf 92369178402950)) (node (lf 130304812916909) (lf 936825693676134412) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062963875027648652) (lf 7674638252865355120666) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1040503)) (node (node (lf 1261025489527685128) (lf 138550545711156) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 93091568025198314593337380) (lf 15973376110) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402653) (lf 1071946878650204196) (lf 8389402653) (lf 8389402653)) (lf 1144052859925168320)) (node (node (lf 88521357615247) (lf 9371783744745506291740) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064438813) (lf 6493992579054663139336) (lf 33539064438813) (lf 33539064438813)) (node (lf 13208400242012121219110) (lf 1071986461069115462) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424585)) (node (node (lf 99517413531813) (lf 1144006672785539112) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238511067168) (lf 129751768203276) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 9372026984762366017710) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 12080734260) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 1080980466855444564) (lf 15503532199) (lf 15503532199)) (node (lf 811075) (lf 7231817309306648477710) (lf 811075) (lf 811075)) (lf 16175194289)) (node (node (lf 1215988393071165446) (lf 125357412778084) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 131403519221903) (lf 1062947927880466446) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 738678304516898848) (lf 14698602707) (lf 14698602707)) (lf 16980598971)) (node (node (lf 32437673631771) (lf 6346391615862070296604) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 135803645329478) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 114362363281476) (lf 140202699579551) (lf 140202699579551)) (lf 3408153)) (node (node (lf 8191210140077751713934) (lf 1080949680529866780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665309) (lf 8781442887394336833544) (lf 103916399665309) (lf 103916399665309)) (lf 16040960235) (lf 3342685))) (node (node (node (lf 11074117765) (lf 16107724912) (lf 11074117765) (lf 11074117765)) (node (lf 11342766245) (lf 9127223304) (lf 11342766245) (lf 11342766245)) (node (lf 4765294601) (lf 130851414065166) (lf 4765294601) (lf 4765294601)) (lf 2023669)) (node (node (lf 14161240211) (lf 116558702215196) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 1112485875721568288) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104419007622332438) (lf 936836688792567840) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980484285)) (node (node (lf 33537051025421) (lf 8855193845887406506012) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120705081) (lf 5903588682303826657288) (lf 8120705081) (lf 8120705081)) (node (lf 15101321425) (lf 7674728336952530599984) (lf 15101321425) (lf 15101321425)) (lf 3457321)) (node (node (lf 106113677910169) (lf 7084324435803647606824) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298010295745849426076) (lf 7231763265011608305676) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13429788191944845590572) (lf 3457383))) (node (node (node (lf 11208351879) (lf 864783491727163403) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 806234502648332300) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794243) (lf 7674566195271317061658) (lf 1794243) (lf 1794243)) (lf 8389566565)) (node (node (lf 10268893331) (lf 117659287601196) (lf 10268893331) (lf 10268893331)) (node (lf 1080969475564880040) (lf 13154803780) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 745499) (lf 792723699068698660) (lf 745499) (lf 745499)) (lf 17114833121)) (node (node (lf 12684861581) (lf 8264925057125391384604) (lf 12684861581) (lf 12684861581)) (node (lf 855787295844221082) (lf 7231817306008113594376) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789637) (lf 999906875724578884) (lf 15369789637) (lf 15369789637)) (lf 3350935)) (node (node (lf 29140078370853) (lf 837761897721184296) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 8781370831999322030092) (lf 12819325103) (lf 12819325103)) (lf 62129856897071) (lf 3375481))) (node (node (node (lf 221195) (lf 1135014320024813612) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 999897532962947084) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 8707709964190497603610) (lf 16040845519) (lf 16040845519)) (lf 2023655)) (node (node (lf 1261038684137005064) (lf 12885884992) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12685090997) (lf 1112503468981616688) (lf 12685090997) (lf 12685090997)) (node (lf 1567320846489042972) (lf 8707863092075386617892) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 3514795)) (node (node (lf 122606352326807) (lf 954848890963263516) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977629) (lf 8191093033839028895752) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504007335) (lf 8781713150650979549278) (lf 15504007335) (lf 15504007335)) (lf 3293515)) (node (node (lf 125906229469349) (lf 8486457131592242069548) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575601) (lf 7674638245168773726220) (lf 12953575601) (lf 12953575601)) (lf 9372022478413690945710) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 10201686040) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 9297996778346138517550) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559217) (lf 8707745985290935238668) (lf 12953559217) (lf 12953559217)) (lf 62129722499121)) (node (node (lf 147336437276682) (lf 107214464286772) (lf 147336437276682) (lf 147336437276682)) (node (lf 1062952877965025420) (lf 806232303759261710) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184725470445649) (lf 8781532969282489057306) (lf 184725470445649) (lf 184725470445649)) (lf 206716307161144)) (node (node (lf 10268893321) (lf 138552693194836) (lf 10268893321) (lf 10268893321)) (node (lf 9002857885867424759972) (lf 1071960077420576828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690001951) (lf 11811733552) (lf 53332690001951) (lf 53332690001951)) (lf 3195149)) (node (node (lf 122606218076311) (lf 8855446047466539712540) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570810925) (lf 107761266884616) (lf 68723570810925) (lf 68723570810925)) (lf 16175128745) (lf 3293521))) (node (node (node (lf 1335435) (lf 13087801408) (lf 1335435) (lf 1335435)) (node (lf 15503515783) (lf 1135033558257041510) (lf 15503515783) (lf 15503515783)) (node (lf 6778691653) (lf 7231862345302922264590) (lf 6778691653) (lf 6778691653)) (lf 16175177905)) (node (node (lf 927837190347636870) (lf 1144052853146370172) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1071953480082833550) (lf 882803943590625306) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7852433477) (lf 10737991712) (lf 7852433477) (lf 7852433477)) (lf 16846119099)) (node (node (lf 102814874558611) (lf 8412426952121298173980) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564823) (lf 135805658841158) (lf 1564823) (lf 1564823)) (node (lf 9371954918370892693662) (lf 14898937926) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3277083)) (node (node (lf 53330676293663) (lf 9372080982320913285148) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138589) (lf 8781532959386884407304) (lf 106115557138589) (lf 106115557138589)) (lf 1941613) (lf 3375457))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (node (lf 11879653541) (lf 882803942382665736) (lf 11879653541) (lf 11879653541)) (node (lf 876635) (lf 7674728318260832927758) (lf 876635) (lf 876635)) (lf 2023651)) (node (node (lf 14295670937) (lf 138548935098396) (lf 14295670937) (lf 14295670937)) (node (lf 11216124826914795126824) (lf 12013830180) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430150809) (lf 8781587015776552484896) (lf 14430150809) (lf 14430150809)) (lf 14093884496544902398014)) (node (node (lf 4093911069) (lf 6862963500321660567580) (lf 4093911069) (lf 4093911069)) (node (lf 12416622745) (lf 630578719320277000) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 1062946276331012144) (lf 6913040483) (lf 6913040483)) (lf 3326257)) (node (node (lf 864779649745649816) (lf 7084333443002902364200) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592287) (lf 6493947545257412608012) (lf 4362592287) (lf 4362592287)) (lf 139104127590573) (lf 3342701))) (node (node (node (lf 1188972293469052934) (lf 92367030345768) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59927477723173) (lf 846775145632071692) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634058124478226382986) (lf 7674584209669826576410) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980549861)) (node (node (lf 14429642899) (lf 138550008840236) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 13959299123) (lf 417827) (lf 417827)) (node (lf 14698569883) (lf 8707709969688055742500) (lf 14698569883) (lf 14698569883)) (lf 16980517089)) (node (node (lf 18144022421519) (lf 9371729701549977747484) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 6493974564656153624584) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 8781650085962545086532) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 10773348923201055662114) (lf 9371810772940340330536) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17114325151) (lf 8707601870102859120652) (lf 17114325151) (lf 17114325151)) (lf 13503584177088541573222) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 10604339230) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 9372080992216517935150) (lf 1368103) (lf 1368103)) (node (lf 12953526433) (lf 1062926485121712140) (lf 12953526433) (lf 12953526433)) (lf 1657386792527724592)) (node (node (lf 774704907278172292) (lf 1026927930309902400) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060943) (lf 882803942785318926) (lf 61026184060943) (lf 61026184060943)) (node (lf 1080987069898670284) (lf 1071941381092065306) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8389615675)) (node (node (lf 12416393353) (lf 138553766936676) (lf 12416393353) (lf 12416393353)) (node (lf 516135) (lf 1112511166905303108) (lf 516135) (lf 516135)) (node (lf 12913288357932669026390) (lf 130853695766576) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3326221)) (node (node (lf 122606218043535) (lf 8486529180390187106332) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714816837451367415836) (lf 129751499767816) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15436906664) (lf 3359063))) (node (node (node (lf 1597603) (lf 15033524320) (lf 1597603) (lf 1597603)) (node (lf 31339370061861) (lf 806221308240166920) (lf 31339370061861) (lf 31339370061861)) (node (lf 954875284410613892) (lf 96766553096206) (lf 954875284410613892) (lf 954875284410613892)) (lf 1974481)) (node (node (lf 1812127763) (lf 86871887822876) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 936847139119169562) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 7231916398394055458848) (lf 14295916741) (lf 14295916741)) (lf 8389566573)) (node (node (lf 8043618172539944263818) (lf 6346436651858344083484) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023575) (lf 1112518864292118608) (lf 2023575) (lf 2023575)) (node (lf 6510338081) (lf 129756331606096) (lf 6510338081) (lf 6510338081)) (lf 3277089)) (node (node (lf 10625612834976808796184) (lf 9297942726354516951070) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472861) (lf 8191291192222633558024) (lf 139101174472861) (lf 139101174472861)) (lf 68727060930661) (lf 3342691))) (node (node (node (lf 2617368583) (lf 107212853674012) (lf 2617368583) (lf 2617368583)) (node (lf 12416589993) (lf 1112511162878771208) (lf 12416589993) (lf 12416589993)) (node (lf 1794253) (lf 999877188910628878) (lf 1794253) (lf 1794253)) (lf 1728691)) (node (node (lf 954862087519273106) (lf 105564391079976) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 106114751783085) (lf 1112496871106445348) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159665344664) (lf 11006427172) (lf 123159665344664) (lf 123159665344664)) (lf 17114718431)) (node (node (lf 103914654638235) (lf 8486276978811053899804) (lf 103914654638235) (lf 103914654638235)) (node (lf 864792845361676440) (lf 6051171642093026263048) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15504007331) (lf 8781587024572645507120) (lf 15504007331) (lf 15504007331)) (lf 3424567)) (node (node (lf 1008911880453079192) (lf 7084360464600666636328) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341883) (lf 7674539165976971395084) (lf 8523341883) (lf 8523341883)) (lf 8855504637150434525356) (lf 3309935))) (node (node (node (lf 83572078723204) (lf 878300894926897196) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318390243469) (lf 98415686500364) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480325) (lf 130852219371546) (lf 15906480325) (lf 15906480325)) (lf 16443547829)) (node (node (lf 7895918115861830975622) (lf 102266661453876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 14899634270) (lf 1466531) (lf 1466531)) (node (lf 6107602973) (lf 936838887815823396) (lf 6107602973) (lf 6107602973)) (lf 139654890127584)) (node (node (lf 52231030448159) (lf 8855274910680699322396) (lf 52231030448159) (lf 52231030448159)) (node (lf 33539064504365) (lf 8191075019440519381000) (lf 33539064504365) (lf 33539064504365)) (node (lf 134705543946405) (lf 1071971067906097222) (lf 134705543946405) (lf 134705543946405)) (lf 3342661)) (node (node (lf 99517145063587) (lf 1008898683561574440) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806208975238779568176) (lf 9395814412) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 140203907735727) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 13087637548) (lf 1138821) (lf 1138821)) (node (lf 11342766243) (lf 9298239979323086733370) (lf 11342766243) (lf 11342766243)) (node (lf 565315) (lf 8781587004781436207116) (lf 565315) (lf 565315)) (lf 132507192107185)) (node (node (lf 7527046286980775231620) (lf 1135024766928781398) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 78073312100366) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 8781650062872800903194) (lf 5839167571) (lf 5839167571)) (lf 17114833147)) (node (node (lf 12416458905) (lf 17046683768) (lf 12416458905) (lf 12416458905)) (node (lf 1564857) (lf 114354578571315) (lf 1564857) (lf 1564857)) (node (lf 140202833862815) (lf 122058407919676) (lf 140202833862815) (lf 140202833862815)) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 9371972895929856196636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187741) (lf 7674638242969750470664) (lf 106115557187741) (lf 106115557187741)) (lf 7449976939) (lf 3195229))) (node (node (node (lf 11074084997) (lf 16107044875) (lf 11074084997) (lf 11074084997)) (node (lf 10920724719606218145800) (lf 806232303356608520) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6912925767) (lf 114358739402766) (lf 6912925767) (lf 6912925767)) (lf 1007715)) (node (node (lf 1728659) (lf 98966515908636) (lf 1728659) (lf 1728659)) (node (lf 35737416622121) (lf 806234503990509600) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 7674728328156437577760) (lf 1761367) (lf 1761367)) (lf 16980598973)) (node (node (lf 18143888236557) (lf 7822176177757792567324) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639541) (lf 1071978769118249054) (lf 8120639541) (lf 8120639541)) (node (lf 15101321425) (lf 130857722298476) (lf 15101321425) (lf 15101321425)) (lf 3309861)) (node (node (lf 10625756967207516209176) (lf 9298239963929923944478) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905906333) (lf 8781650052977196253192) (lf 139100905906333) (lf 139100905906333)) (lf 13429788193594314408036) (lf 3359079))) (node (node (node (lf 10134560903) (lf 774711504212951080) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 806222408020246540) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 87971265249306) (lf 1794255) (lf 1794255)) (lf 8121131109)) (node (node (lf 2080579607) (lf 102266124582956) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827497320616) (lf 1071955128611618852) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1794139) (lf 130852890460196) (lf 1794139) (lf 1794139)) (lf 140203773386943)) (node (node (lf 10805813389) (lf 9371720694350722990108) (lf 10805813389) (lf 10805813389)) (node (lf 11585104751532957909018) (lf 6051225685288554807304) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13134604257418382426148) (lf 8781532987974186729532) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440955)) (node (node (lf 15235063971) (lf 7084387486198430908456) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 6936696424625011425292) (lf 12953575599) (lf 12953575599)) (lf 1957999) (lf 3359091))) (node (node (node (lf 92369178402948) (lf 1080958477897957420) (lf 92369178402948) (lf 92369178402948)) (node (lf 130304007577741) (lf 936847138179645452) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 8191147086930162090010) (lf 14966989007) (lf 14966989007)) (lf 974951)) (node (node (lf 1261038684137005078) (lf 105565599039546) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11363716799950966136882) (lf 882803945067020336) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389304349) (lf 8191291207615796346916) (lf 8389304349) (lf 8389304349)) (lf 139654084690112)) (node (node (lf 105014166282395) (lf 8265096193911231774748) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860077) (lf 6936714436824497684488) (lf 68723570860077) (lf 68723570860077)) (node (lf 13208400238163494748198) (lf 8707863116264642429008) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457353)) (node (node (lf 95119098552453) (lf 9372080988917983051816) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806208974138999439392) (lf 130851279847436) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 8855513644349823500462) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 13087703092) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 9298239993616737894484) (lf 11745419427) (lf 11745419427)) (node (lf 1614019) (lf 693632412638461966) (lf 1614019) (lf 1614019)) (lf 16175194289)) (node (node (lf 1215997189164187654) (lf 1135032463510175844) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 131403384938639) (lf 806234503587856410) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 7674584212968361459744) (lf 14698569875) (lf 14698569875)) (lf 17114816747)) (node (node (lf 85232590831888008332066826) (lf 6420178592157042720796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564851) (lf 122057803939910) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194702) (lf 122058944790596) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3490073)) (node (node (lf 1318945) (lf 9298239962830412316700) (lf 1318945) (lf 1318945)) (node (lf 103916399599773) (lf 7231970428395444469768) (lf 103916399599773) (lf 103916399599773)) (lf 15906726115) (lf 3162463))) (node (node (node (lf 13221601413) (lf 1138808) (lf 13221601413) (lf 13221601413)) (node (lf 11879653543) (lf 12013600776) (lf 11879653543) (lf 11879653543)) (node (lf 5436399625) (lf 7231916388498450808846) (lf 5436399625) (lf 5436399625)) (lf 2056437)) (node (node (lf 12147957907) (lf 123155772080156) (lf 12147957907) (lf 12147957907)) (node (lf 62125695672361) (lf 98417028677664) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967038163) (lf 1062937480237989920) (lf 14967038163) (lf 14967038163)) (lf 139104664527037)) (node (node (lf 1946378253) (lf 756690507358601244) (lf 1946378253) (lf 1946378253)) (node (lf 8120639529) (lf 6051162634893771505672) (lf 8120639529) (lf 8120639529)) (node (lf 15101321377) (lf 8191237171017337569328) (lf 15101321377) (lf 15101321377)) (lf 3359023)) (node (node (lf 123708011454623) (lf 7822194198753371848744) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808193998979228) (lf 639588117598289932) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13429788193594314358828) (lf 3178861))) (node (node (node (lf 747680011046158471) (lf 864783491928686632) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 33538393350157) (lf 1112479277309526028) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925315) (lf 8707583863400931000346) (lf 1925315) (lf 1925315)) (lf 8389566549)) (node (node (lf 10671562903) (lf 123156845821996) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564863656) (lf 16577495108) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6376087579) (lf 7674638258362913259556) (lf 6376087579) (lf 6376087579)) (lf 17114833089)) (node (node (lf 846764701413228684) (lf 8412499009715336232988) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1126004373065261234) (lf 7674539163777948139528) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789605) (lf 8191291225207982391364) (lf 15369789605) (lf 15369789605)) (lf 3375425)) (node (node (lf 55528357437477) (lf 9297996775047603634216) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 90169349013516) (lf 12819325087) (lf 12819325087)) (lf 69826572574767) (lf 3408249))) (node (node (node (lf 1155211) (lf 1080959577409585198) (lf 1155211) (lf 1155211)) (node (lf 130304812884109) (lf 1062947927746248716) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972559) (lf 882790194058133530) (lf 14966972559) (lf 14966972559)) (lf 2023639)) (node (node (lf 10805780631) (lf 138551351017536) (lf 10805780631) (lf 10805780631)) (node (lf 12416622757) (lf 1112518862144634928) (lf 12416622757) (lf 12416622757)) (node (lf 1567320846086340636) (lf 8781650068370359042084) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 3547567)) (node (node (lf 105014166282383) (lf 9298113862040845713436) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311925) (lf 8707601867903835865096) (lf 68723839311925) (lf 68723839311925)) (lf 16040911015) (lf 3342667)) (node (node (lf 125906229502117) (lf 954857687056285740) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575585) (lf 8707655913298387664908) (lf 12953575585) (lf 12953575585)) (lf 1974385) (lf 3441023))))) (node (node (node (node (node (lf 286727) (lf 13087473688) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 8855301942174068244526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559201) (lf 8781532961585907662860) (lf 12953559201) (lf 12953559201)) (lf 1657386792662171728)) (node (node (lf 147337511018506) (lf 1135009370007896122) (lf 147337511018506) (lf 147337511018506)) (node (lf 1062952877763625100) (lf 806234502782550030) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1080987069898670284) (lf 936833390257684506) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2056315)) (node (node (lf 10805780617) (lf 131956428636256) (lf 10805780617) (lf 10805780617)) (node (lf 516153) (lf 107764152582212) (lf 516153) (lf 516153)) (node (lf 69825498701855) (lf 114361021104176) (lf 69825498701855) (lf 69825498701855)) (lf 3244301)) (node (node (lf 105014032031887) (lf 1008892086491807772) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810909) (lf 9127378952) (lf 68723570810909) (lf 68723570810909)) (lf 16175112361) (lf 3342673))) (node (node (node (lf 1597579) (lf 14228217940) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 9372081023002843512934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221260487139394) (lf 738668408912248846) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16175177937)) (node (node (lf 927837191354310794) (lf 1144052856904466556) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1071961176731410574) (lf 1112496870435356698) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1531287650685304900) (lf 114359947362336) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 9372081034554964132026)) (node (node (lf 102815008776339) (lf 8855148809891132719132) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023615) (lf 999913478498795600) (lf 2023615) (lf 2023615)) (node (lf 9371950412022486253726) (lf 15838576710) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326235)) (node (node (lf 35736342732825) (lf 9297915704756752678942) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472885) (lf 936823494653034504) (lf 139101174472885) (lf 139101174472885)) (lf 62129722712165) (lf 3440993))) (node (node (node (lf 1006706695) (lf 17046790270) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 74771488727048) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486246157188874250) (lf 8191237152325639897102) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 2056419)) (node (node (lf 14295670941) (lf 139648446742556) (lf 14295670941) (lf 14295670941)) (node (lf 11216124835161333678124) (lf 806241101328810020) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101255833) (lf 96768029491236) (lf 15101255833) (lf 15101255833)) (lf 14093884494345342271550)) (node (node (lf 4093878285) (lf 7822194192156302082076) (lf 4093878285) (lf 4093878285)) (node (lf 12953526441) (lf 7674476113383164837896) (lf 12953526441) (lf 12953526441)) (node (lf 106993846205060452603936802) (lf 1071953475719970864) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3391797)) (node (node (lf 1008894837821505688) (lf 7822203205952626606120) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523358271) (lf 6936669403027247153164) (lf 8523358271) (lf 8523358271)) (lf 139104127393965) (lf 3162479))) (node (node (node (lf 92919001325703) (lf 1135014319756378152) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403915789) (lf 882803942651101196) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432133) (lf 107762474844186) (lf 14027432133) (lf 14027432133)) (lf 16980549845)) (node (node (lf 10671546503) (lf 139649520484396) (lf 10671546503) (lf 10671546503)) (node (lf 417811) (lf 13960110160) (lf 417811) (lf 417811)) (node (lf 16846119067) (lf 8191237164420267802660) (lf 16846119067) (lf 16846119067)) (lf 16980517057)) (node (node (lf 52229017165847) (lf 7822257242551085383708) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222026797) (lf 7231844327605877866504) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547813) (lf 8781713136357328388164) (lf 16443547813) (lf 16443547813)) (lf 3178821)) (node (node (lf 10773348927599370608674) (lf 8486457129393218813992) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1581121) (lf 96766418878476) (lf 1581121) (lf 1581121)) (lf 13503521126143666995246) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 13087522846) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 8855392020763685584954) (lf 3154452519) (lf 3154452519)) (node (lf 12953460897) (lf 1071933684510670860) (lf 12953460897) (lf 12953460897)) (lf 16175194349)) (node (node (lf 918820095354028164) (lf 116561319755860) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 61026049777679) (lf 1112496869630050318) (lf 61026049777679) (lf 61026049777679)) (node (lf 131956429430990) (lf 8191291202118238208026) (lf 131956429430990) (lf 131956429430990)) (lf 8523833435)) (node (node (lf 1253513) (lf 138553901154406) (lf 1253513) (lf 1253513)) (node (lf 516119) (lf 1062957276212330564) (lf 516119) (lf 516119)) (node (lf 12913153249393756520478) (lf 107764756545596) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3162383)) (node (node (lf 122608365592719) (lf 8855464061865049227292) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899516968988) (lf 130851011411976) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16108011688) (lf 3408215))) (node (node (node (lf 7158066364012550996100) (lf 15033983072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 1112466082901360648) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026932878448541828) (lf 103363622961166) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1974449)) (node (node (lf 5570256915) (lf 92369446043676) (lf 5570256915) (lf 5570256915)) (node (lf 26941189365801) (lf 999897533902471194) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443416773) (lf 7674638256163890004000) (lf 16443416773) (lf 16443416773)) (lf 8389500989)) (node (node (lf 8043618171440365453450) (lf 6641584557038233780252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361316282518) (lf 1071971072536854608) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332689952801) (lf 130855843250256) (lf 53332689952801) (lf 53332689952801)) (lf 3326241)) (node (node (lf 10625756950164884652056) (lf 8855392005370522796062) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103915996946589) (lf 8707800026287440527368) (lf 103915996946589) (lf 103915996946589)) (lf 62129722662957) (lf 3375461))) (node (node (node (lf 4764852231) (lf 878296495940796446) (lf 4764852231) (lf 4764852231)) (node (lf 11879653513) (lf 1062947927477813256) (lf 11879653513) (lf 11879653513)) (node (lf 1925325) (lf 1062927584633339918) (lf 1925325) (lf 1925325)) (lf 9224480056518695862450)) (node (node (lf 954862087250788484) (lf 123156577386536) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106114751783081) (lf 98417297113124) (lf 106114751783081) (lf 106114751783081)) (node (lf 14363033752) (lf 114360215797796) (lf 14363033752) (lf 14363033752)) (lf 17114718399)) (node (node (lf 10537361549) (lf 8855211860285916020764) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 78074452492296) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 8781650074967428808752) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473719)) (node (node (lf 1008911880453062808) (lf 8264952085320225423400) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341871) (lf 8707556834106585333772) (lf 8523341871) (lf 8523341871)) (lf 9298240007368015970476) (lf 3441009))) (node (node (node (lf 92368171745412) (lf 878304193461829676) (lf 92368171745412) (lf 92368171745412)) (node (lf 130304007577765) (lf 76973800472588) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758931085) (lf 6936768489915630878746) (lf 13758931085) (lf 13758931085)) (lf 16443416757)) (node (node (lf 1253401) (lf 105565196386356) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 15839158380) (lf 1466515) (lf 1466515)) (node (lf 8389402709) (lf 999889283538534436) (lf 8389402709) (lf 8389402709)) (lf 139654890127552)) (node (node (lf 52228882915351) (lf 837755300651417628) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064504349) (lf 8707583853505326350344) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074083391570215076) (lf 1062971565098647622) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)) (node (node (lf 99517413499043) (lf 9298167911833444024360) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806208975238779568160) (lf 114358605185036) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 140203773452463) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 11678081070) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 1135009369001230394) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 8781713105571002810380) (lf 581699) (lf 581699)) (lf 1974511)) (node (node (lf 1171471) (lf 1135030264486920288) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 135799216062478) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 90170691190816) (lf 14430150867) (lf 14430150867)) (lf 16980599019)) (node (node (lf 12416393353) (lf 6346382606463792283672) (lf 12416393353) (lf 12416393353)) (node (lf 1515687) (lf 114361222430790) (lf 1515687) (lf 1515687)) (node (lf 140202699612375) (lf 129754989428796) (lf 140202699612375) (lf 140202699612375)) (lf 3326223)) (node (node (lf 8191210140627843104910) (lf 1035913684256079900) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472891) (lf 8191147077034557440008) (lf 139101174472891) (lf 139101174472891)) (lf 7315742819) (lf 3277149))) (node (node (node (lf 13221568645) (lf 16107266160) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 806234502379896840) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504384708614) (lf 122055320911886) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1007699)) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 12013797408) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641470535) (lf 8707745996286051516448) (lf 52232641470535) (lf 52232641470535)) (lf 16980549869)) (node (node (lf 33537319477275) (lf 8264898035527627112476) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543145) (lf 1112519964743286878) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 8707709976285125509168) (lf 1843423) (lf 1843423)) (lf 3375401)) (node (node (lf 88521357631641) (lf 9372080983420424912926) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697964) (lf 8781713103371979554824) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13429734148749317144620) (lf 3408231))) (node (node (node (lf 11208302727) (lf 783718703467708456) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350181) (lf 806229005090111500) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925327) (lf 6936696432321592819738) (lf 1925327) (lf 1925327)) (lf 8121131093)) (node (node (lf 5838675991) (lf 105564659515436) (lf 5838675991) (lf 5838675991)) (node (lf 1080961229026328744) (lf 12013928496) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 778331) (lf 6936768495413189017636) (lf 778331) (lf 778331)) (lf 9408965512754617893054)) (node (node (lf 12684894365) (lf 6862972507520915324956) (lf 12684894365) (lf 12684894365)) (node (lf 105016045559963) (lf 84671522357256) (lf 105016045559963) (lf 105016045559963)) (node (lf 13134604253569890156580) (lf 1071960072789737532) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3522875)) (node (node (lf 1017911383462019235) (lf 7822257249148155150376) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575583) (lf 7231844329804901122060) (lf 12953575583) (lf 12953575583)) (lf 69826572574827) (lf 3391859))) (node (node (node (lf 106507) (lf 1080971124496269356) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 936825696293617676) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 8707655920994969059354) (lf 16040730831) (lf 16040730831)) (lf 974935)) (node (node (lf 1261038683667218440) (lf 138550948364346) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11363716797751741530148) (lf 1112496871911751728) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1567320846489043028) (lf 8707800041680603316260) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 138554573062336)) (node (node (lf 122606352326811) (lf 8412670146501176623132) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860061) (lf 7231862342004387381256) (lf 68723570860061) (lf 68723570860061)) (node (lf 13208400242012120989734) (lf 8781650092559614853200) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3162443)) (node (node (lf 125905692598437) (lf 7822257251347178405932) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421873) (lf 7231916387398939181068) (lf 106115691421873) (lf 106115691421873)) (lf 9372026984762365821102) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 12483387450) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 9372026969911710318676) (lf 15503515811) (lf 15503515811)) (node (lf 1728707) (lf 7674539167076483022862) (lf 1728707) (lf 1728707)) (lf 132507191877809)) (node (node (lf 1215997190170861578) (lf 1135033563021803622) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 131404458745999) (lf 12013748250) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 96767761055776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114816731)) (node (node (lf 85232590957989897477251082) (lf 6862900449926877265948) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466535) (lf 129754385449030) (lf 1466535) (lf 1466535)) (node (lf 8265145767599913156766) (lf 129755526299716) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522841)) (node (node (lf 35736342749213) (lf 9372026939125384740892) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021037) (lf 846751501434454024) (lf 139100906021037) (lf 139100906021037)) (lf 16846266603) (lf 3277151))) (node (node (node (lf 1351813) (lf 983107) (lf 1351813) (lf 1351813)) (node (lf 11342766217) (lf 16577003528) (lf 11342766217) (lf 11342766217)) (node (lf 5436383241) (lf 7674638246268285353998) (lf 5436383241) (lf 5436383241)) (lf 2007267)) (node (node (lf 12147990681) (lf 125354795368476) (lf 12147990681) (lf 12147990681)) (node (lf 62126769446957) (lf 936847139521822752) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134423) (lf 1071944679626948640) (lf 14430134423) (lf 14430134423)) (lf 1139548161054703804)) (node (node (lf 4093878299) (lf 9297915703657241051164) (lf 4093878299) (lf 4093878299)) (node (lf 8120639513) (lf 76974940848136) (lf 8120639513) (lf 8120639513)) (node (lf 1843409) (lf 8707746005082144538672) (lf 1843409) (lf 1843409)) (lf 3178801)) (node (node (lf 106113677893785) (lf 9371720700947792756776) (lf 106113677893785) (lf 106113677893785)) (node (lf 1564735) (lf 7674485122781442850828) (lf 1564735) (lf 1564735)) (lf 139104127639781) (lf 3195245))) (node (node (node (lf 1122313) (lf 1080956278874701864) (lf 1122313) (lf 1122313)) (node (lf 59927477755949) (lf 12013633548) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 90170288537626) (lf 1925339) (lf 1925339)) (lf 8389566517)) (node (node (lf 10268893319) (lf 125355869110316) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 573491) (lf 1466419) (lf 1466419)) (node (lf 14967070931) (lf 8707655926492527198244) (lf 14967070931) (lf 14967070931)) (lf 17114734817)) (node (node (lf 1302559) (lf 8855220867485170778140) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 8707556831907562078216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 8707800059272789360708) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 55528894308389) (lf 9371783751342576058408) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 6936714439023520940044) (lf 17114325179) (lf 17114325179)) (lf 69826438324327) (lf 3424633))) (node (node (node (lf 1171595) (lf 1135014320159031342) (lf 1171595) (lf 1171595)) (node (lf 846773498580074636) (lf 1112518859728715788) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714383) (lf 7674728324857902694426) (lf 16040714383) (lf 16040714383)) (lf 206716307161204)) (node (node (lf 10268893321) (lf 123159530176596) (lf 10268893321) (lf 10268893321)) (node (lf 12685058213) (lf 1112519961656279088) (lf 12685058213) (lf 12685058213)) (node (lf 1567320846488993820) (lf 8781713118765142343716) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3383707)) (node (node (lf 122606352326799) (lf 9371900838335818137628) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221912093) (lf 8781388844198808289288) (lf 35738221912093) (lf 35738221912093)) (lf 1108016365720846502) (lf 3178833)) (node (node (lf 125906229436549) (lf 9371900847131911159852) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 846753700457709580) (lf 106115557171377) (lf 106115557171377)) (lf 62129856946257) (lf 3473791))))) (node (node (node (node (node (lf 548871) (lf 10470121500) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 8855446057362144362542) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 936825693676290060) (lf 106115288670369) (lf 106115288670369)) (lf 1657386792662171696)) (node (node (lf 1206988891270258698) (lf 1135014320964337722) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8707709976289488437388) (lf 12013649934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159329751244) (lf 999883785980395546) (lf 123159329751244) (lf 123159329751244)) (lf 8523849851)) (node (node (lf 12416458905) (lf 15033368672) (lf 12416458905) (lf 12416458905)) (node (lf 466983) (lf 936856486645727300) (lf 466983) (lf 466983)) (node (lf 69825364451359) (lf 122057602613296) (lf 69825364451359) (lf 69825364451359)) (lf 3260685)) (node (node (lf 122606218076303) (lf 9298167905236374257692) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570745373) (lf 114358336749576) (lf 68723570745373) (lf 68723570745373)) (lf 16108011748) (lf 3375445))) (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1135039055815180400) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 7674584203072756809742) (lf 125908377247941) (lf 125908377247941)) (lf 16175177905)) (node (node (lf 7600842271574514024582) (lf 94568200896536) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715618958) (lf 84667093377050) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916741) (lf 129753110380576) (lf 14295916741) (lf 14295916741)) (lf 2072701)) (node (node (lf 6862900449933387776138) (lf 711654511084814364) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1368215) (lf 1112511167710609488) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 15972810822) (lf 1843297) (lf 1843297)) (lf 3178785)) (node (node (lf 53330676293661) (lf 8855211861385427648542) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557073053) (lf 999873890375745544) (lf 106115557073053) (lf 106115557073053)) (lf 68727060930667) (lf 3514795))) (node (node (node (lf 4764803079) (lf 17047249022) (lf 4764803079) (lf 4764803079)) (node (lf 12416524453) (lf 98415418064904) (lf 12416524453) (lf 12416524453)) (node (lf 1695949) (lf 8707745986390446866446) (lf 1695949) (lf 1695949)) (lf 2056371)) (node (node (lf 810733705035399300) (lf 95668115193886) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11216124835161333661736) (lf 846775147242684452) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101239449) (lf 103365099356196) (lf 15101239449) (lf 15101239449)) (lf 17114816751)) (node (node (lf 10805813403) (lf 8264916049926136627228) (lf 10805813403) (lf 10805813403)) (node (lf 12953526425) (lf 8707493781512778776584) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 8191291214212866113584) (lf 15504023779) (lf 15504023779)) (lf 3424565)) (node (node (lf 8265006124671624773784) (lf 9297942731852075089960) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228341807) (lf 7231817308207136849932) (lf 4228341807) (lf 4228341807)) (lf 9298240007368016167116) (lf 3211631))) (node (node (node (lf 92919001325701) (lf 1144021519011135528) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477723149) (lf 1112496869495832588) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906513101) (lf 10335338522) (lf 15906513101) (lf 15906513101)) (lf 16980549813)) (node (node (lf 14429708439) (lf 105564793733166) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 13959618640) (lf 1482931) (lf 1482931)) (node (lf 1126021967331868826) (lf 8707745998485074772004) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 16980385985)) (node (node (lf 34636831121423) (lf 8264979100320919928860) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026781) (lf 720650711867850760) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369543845) (lf 999913472794427462) (lf 15369543845) (lf 15369543845)) (lf 3195205)) (node (node (lf 10773348927599370633253) (lf 9298113868637915480104) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 35738222010401) (lf 103363488743436) (lf 35738222010401) (lf 35738222010401)) (lf 13503584177088541573166) (lf 3187075)))) (node (node (node (node (lf 9518817198302440800262) (lf 13087604776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 6912548903) (lf 9298113878533520130106) (lf 6912548903) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 8191291194421656813580) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16175194349)) (node (node (lf 918828891447050372) (lf 1135023663659057236) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11142328850567662002214) (lf 78070023610382) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 131956429430988) (lf 8707800036183045177370) (lf 131956429430988) (lf 131956429430988)) (lf 8523833403)) (node (node (lf 1515673) (lf 16107110512) (lf 1515673) (lf 1515673)) (node (lf 93696104730989123072213014) (lf 1071964475467087940) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12913288357932669026334) (lf 12617039932) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3211535)) (node (node (lf 7010483411371519295630) (lf 1026906485001322524) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187765) (lf 7231916385199915925512) (lf 106115557187765) (lf 106115557187765)) (lf 16107995304) (lf 3424599))) (node (node (node (lf 9463472261) (lf 15302418532) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218145828) (lf 1112467182413004808) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1026937276495052932) (lf 107761669537806) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16174948529)) (node (node (lf 1237139) (lf 94568469331996) (lf 1237139) (lf 1237139)) (node (lf 35737416622125) (lf 1062947928685772826) (lf 35737416622125) (lf 35737416622125)) (node (lf 1745093) (lf 8707655924293503942688) (lf 1745093) (lf 1745093)) (lf 14020088513050675347516)) (node (node (lf 8043618172539877081226) (lf 6862945485923151052828) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543157) (lf 1112519963803762768) (lf 4362543157) (lf 4362543157)) (node (lf 6510223393) (lf 129757271130206) (lf 6510223393) (lf 6510223393)) (lf 3195173)) (node (node (lf 10625756967207516225564) (lf 9298113863140357341214) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971885) (lf 8781587002582412951560) (lf 139100905971885) (lf 139100905971885)) (lf 68727060930605) (lf 3391845))) (node (node (node (lf 4765048839) (lf 783713201077731358) (lf 4765048839) (lf 4765048839)) (node (lf 12416524425) (lf 1112518859460280328) (lf 12416524425) (lf 12416524425)) (node (lf 1679499) (lf 1071934784022298638) (lf 1679499) (lf 1679499)) (lf 2007157)) (node (node (lf 954862087519223940) (lf 95669054717996) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 132504104607919) (lf 936847139790258212) (lf 132504104607919) (lf 132504104607919)) (node (lf 15034138776) (lf 122056797306916) (lf 15034138776) (lf 15034138776)) (lf 17114587327)) (node (node (lf 12684861595) (lf 774704905868115996) (lf 12684861595) (lf 12684861595)) (node (lf 11585104751533025091634) (lf 7674485120582419595272) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1876069) (lf 8781713125362212110384) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 6644080675) (lf 810740299956912168) (lf 6644080675) (lf 6644080675)) (node (lf 8523341855) (lf 87970325725196) (lf 8523341855) (lf 8523341855)) (lf 9298226494919463764140) (lf 3457393))) (node (node (node (lf 756688309476966532) (lf 954857688331354156) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915728511117) (lf 135799081844748) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480269) (lf 792718201510559770) (lf 15906480269) (lf 15906480269)) (lf 991351)) (node (node (lf 18143619768329) (lf 131953475846196) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 15972810803) (lf 1482805) (lf 1482805)) (node (lf 6510256157) (lf 1062939679261245476) (lf 6510256157) (lf 6510256157)) (lf 139654889996480)) (node (node (lf 52228882915343) (lf 9297996768450533867548) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860085) (lf 90169080578056) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 1071978764487606342) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 125906229436579) (lf 1134999473396580392) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806208975238779502624) (lf 122055186694156) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 9372026984762366017742) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 13087653934) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 9372080998813587701818) (lf 11342766215) (lf 11342766215)) (node (lf 680003) (lf 6493947546356924235790) (lf 680003) (lf 680003)) (lf 16175194321)) (node (node (lf 9961448981879698046982) (lf 1080989267981631588) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458762415) (lf 936847138313863182) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 7231862355198526914592) (lf 14698586323) (lf 14698586323)) (lf 16980599003)) (node (node (lf 1269787) (lf 8855220865286147522584) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 114357195898950) (lf 1515671) (lf 1515671)) (node (lf 140202699579599) (lf 13153910852) (lf 140202699579599) (lf 140202699579599)) (lf 3375385)) (node (node (lf 8191210140627843072142) (lf 9298194926834138529820) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665325) (lf 8707655911099364409352) (lf 103916399665325) (lf 103916399665325)) (lf 8255283307) (lf 3293533))) (node (node (node (lf 1155205) (lf 16107044931) (lf 1155205) (lf 1155205)) (node (lf 92919941079177) (lf 1112479277041090568) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436399685) (lf 129751902421006) (lf 5436399685) (lf 5436399685)) (lf 111830139851395718072385586)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 16577200160) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248672278) (lf 8781532972581023940640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980549821)) (node (node (lf 2214830107) (lf 8412471988117571960860) (lf 2214830107) (lf 2214830107)) (node (lf 4362543129) (lf 5239505895649074839560) (lf 4362543129) (lf 4362543129)) (node (lf 15101321377) (lf 882802288686039088) (lf 15101321377) (lf 15101321377)) (lf 3424553)) (node (node (lf 106113677910173) (lf 6420241649148895789096) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697948) (lf 78074720927756) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13429788193594314407980) (lf 3424615))) (node (node (node (lf 10134610055) (lf 878297596123529256) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 1112477078286237708) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695883) (lf 7231844337501482516506) (lf 1695883) (lf 1695883)) (lf 8121131061)) (node (node (lf 5838725143) (lf 116559775957036) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564880044) (lf 12617932860) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 745555) (lf 7231916400593078714404) (lf 745555) (lf 745555)) (lf 17114833137)) (node (node (lf 103914654638221) (lf 7822203199355556839452) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393243) (lf 6493947543058389352456) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906676963) (lf 936856480001867844) (lf 15906676963) (lf 15906676963)) (lf 3309885)) (node (node (lf 1351717) (lf 8264979106917989695528) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 7674566187574735667212) (lf 17114341567) (lf 17114341567)) (lf 69826572574823) (lf 3252619))) (node (node (node (lf 122891) (lf 107213927415852) (lf 122891) (lf 122891)) (node (lf 130304812884133) (lf 1112503466565697548) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448463) (lf 846761397039104026) (lf 14027448463) (lf 14027448463)) (lf 2089207)) (node (node (lf 10330428900450345598984) (lf 131954281152576) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916265447589) (lf 135801497763888) (lf 103916265447589) (lf 103916265447589)) (node (lf 1567305452923551772) (lf 8781587017975575740452) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 3162371)) (node (node (lf 88521357582479) (lf 8855392004271011168284) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977645) (lf 7674584199774221926408) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911075) (lf 8781713142954398154832) (lf 16040911075) (lf 16040911075)) (lf 3195211)) (node (node (lf 99517145063557) (lf 9297996777246626889772) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575613) (lf 792710504929165324) (lf 12953575613) (lf 12953575613)) (lf 9372026984762097385646) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 13087752250) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 1135023662652391508) (lf 11745419399) (lf 11745419399)) (node (lf 1859779) (lf 87970459942926) (lf 1859779) (lf 1859779)) (lf 1974509)) (node (node (lf 783713206178758790) (lf 1135039060579942512) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 855780697969049742) (lf 1112485875318915098) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 103364830920736) (lf 1744981) (lf 1744981)) (lf 17114816699)) (node (node (lf 102815008792731) (lf 7822131141761518780444) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466519) (lf 130853897093190) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194654) (lf 130855037943876) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3162395)) (node (node (lf 35736342749209) (lf 1134992876326813724) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021021) (lf 8191237149027105013768) (lf 139100906021021) (lf 139100906021021)) (lf 16040943843) (lf 3318163))) (node (node (node (lf 1613957) (lf 1597560) (lf 1613957) (lf 1613957)) (node (lf 101716705222821) (lf 1112485874110955528) (lf 101716705222821) (lf 101716705222821)) (node (lf 180325276237892) (lf 8191147080333092323342) (lf 180325276237892) (lf 180325276237892)) (lf 2007219)) (node (node (lf 14295474329) (lf 131951865233436) (lf 14295474329) (lf 14295474329)) (node (lf 62126769446953) (lf 1112511164489383968) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967038103) (lf 8191291205416773091360) (lf 14967038103) (lf 14967038103)) (lf 2089087)) (node (node (lf 33537319477261) (lf 9371702679952213475356) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 6493884492663606050824) (lf 12953526453) (lf 12953526453)) (node (lf 15101206689) (lf 8781532981377116962864) (lf 15101206689) (lf 15101206689)) (lf 3211569)) (node (node (lf 123708011454621) (lf 6641611585233067819048) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592315) (lf 5903651734897633214476) (lf 4362592315) (lf 4362592315)) (lf 139104396091565) (lf 3244397))) (node (node (node (lf 2751537159) (lf 1080971124227833896) (lf 2751537159) (lf 2751537159)) (node (lf 59926672416781) (lf 16577036300) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794187) (lf 7231862351899992031258) (lf 1794187) (lf 1794187)) (lf 7852564565)) (node (node (lf 14429659287) (lf 131952938975276) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 1466438) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 8781442902787499622436) (lf 16846151899) (lf 16846151899)) (lf 17114734785)) (node (node (lf 18144022454287) (lf 783712105122873372) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126003273486450842) (lf 6051252706886319079432) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15906676933) (lf 8781587035567761784900) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 55528894341157) (lf 864783495485456424) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 738667309400621068) (lf 12819226783) (lf 12819226783)) (lf 69826438324271) (lf 3449251))) (node (node (node (lf 1269899) (lf 1026927929504596020) (lf 1269899) (lf 1269899)) (node (lf 1062952877965025444) (lf 1071955127001006092) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1712209) (lf 8191237158922709663770) (lf 1712209) (lf 1712209)) (lf 1693419988264583224)) (node (node (lf 1253527) (lf 125358553464916) (lf 1253527) (lf 1253527)) (node (lf 16443220149) (lf 882808893070671932) (lf 16443220149) (lf 16443220149)) (node (lf 1826911) (lf 103365904662576) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 122608365609119) (lf 8412724189696705167388) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311917) (lf 96766150443016) (lf 68723839311917) (lf 68723839311917)) (lf 16175128805) (lf 3211601)) (node (node (lf 6641602578041397330052) (lf 8855446056262632734764) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557171361) (lf 882782497476739084) (lf 106115557171361) (lf 106115557171361)) (lf 62129856946225) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p24287 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72a712c49f09f5388e12e825b18151c2e3ac870a9c43185436385f48e571f243954e1f8fd21e4a70dc7b70fbe1fea70cc5350a41377e03d8dde9c2b050c27c4e0f883611b401d8567085937e603e8ddf80a20282639c44b088e31b633d86770a351c8e3e48722987f186c2fa4bc38d961482422c03500dd1ace35986b70c9921063d38084907712bc06440878d5a021a405c109095e02c401f80c89007185437a408784ce05142db8731010d1e5e29187968fc70fec205832c8faf112422787c185da0bac01647a78e6216da3a0c79f0e811dee0bb817b0659148e3cf87c08a3f11b40494359808210ba181c52308a6147a0f6c2e9072e0c0c1ac803d03da02c4016471b806a10ba37fc6870ce2176c360419d85d20672341c5410de9066618b8313033108962bd82248cff1dec22241bb8e161d643c2419d87b60d6208cc7d70dfd008e0ce84050fa6210440e81bb023206dc405883b00461a0a08cc82b108213c440340238ca219bc20287d3103a008c08c8807037a200c069833d0cfe1f8c3d3871b01e51a0e4208461089e01fc03d8c6d06de0dcc40c881104fa0a0c0fd861f0b8d06ee3e9881d00fe06fc0dd880710160dd408c8c6c83430a7c11085ee833b3274011c1a110820674011819b0db6065461f419d8342210437380239042008c0cd819d178601fc03e845f0322115c28d80e7031e0f6c1de84ff108a207441d86710d1e0ce436186830feb37e43fa4c178fd21ef25e1c07f033601f470a819d9042383c0d0819b00fe01ec405819d10820f0c0ad839f017e02f41b0881d1076209440c83390caa35fc3aec75d05e5008e0d080230db22102011c0231041065622f807f08ae01f4290851b097e06520d0cc170d4e066c230845f089e01fc22b807d105631cc5e18c3f1bbe200c0d0880b1c320f54207818f074e12fc408851b0dbe20d42e685af1a11377e61f8c73182e20ac6ef84c309da20926efc45f08ae377c1eb851a987f066c03f807d032230fa5e1cbc3100d31ce60b86a71042008c3774c1798e6305c4104c3f987e202a5e1c07f00f604dc0a08bc2982f1ba43708e1b033601fc03d880b108a20d441d8c170ce20f3c34386510d861fd43fc87f70fde1fac3a88e1f02b61f4c403881d06ea0d46170811906a1387e1b086af0b5e20441d38391100e207409b8e1d85c20d4270dc19b00fe01f470a4e1980fe01f470bc3170626063a639cc73033601fc03e880b1c2b14d40c84e138fee1fd2639c3e5033601fc03d815d0786383c0ce815b06c202f405f8819104a0cbc33082f30eba0faa61fc07f00fa305c639815f187d305e03f807d02c205a460b4e1189b605bc08d4025804a02123b3c7e90ecd36ce38f8700804b1c2c3ac876a8047066c03f80250046004c00d845700fa38440c8851907c6063c6d9882b0352200a708c80b034620aa707c80b033e200a706c10d00d51d1e3ef87468e9f1fdc3a74e0b8cde1a0a704c3df053d0676403819d1015381e2ab864c9c0b035c24984b89bd337a417942a59baa0a92701c11100d537ae16f86571bd5380608881c69bd719bc1998dea9bff04240634dfd87c217ca3c5c66f0caa364c3408df90f150bce16f82f2833b06744104dfb8fde1e2237cc66f0e361be43f186809bf31fdc3ec4df3867619bc6f947398fa21ce26fbcbcf026e2f026fac75f0fbb1f7c3ee47d380fe0ba43e94df384661a046f8c7390fa21f826f7c5bf050537b619d866f05be195c0ec8deb8d020bc46f4c7450fb506561ea818e8323064419181948ec31fa439446fb8df61d823e9c3d106b11ee63e887b88e331fbc38c47178e2e03ca37ec6fd0fa618da6f3cb430e2d1d763ae87458fde1d123a4c6fd0e920c3a39bc7df0e6d1ece3fb87b28f9f1f443e74de58c8e0cb26f1c6930c99378600d801300dd377e22f845700fe01f401280230036004c28e8db30372063a6eec437148d375e21e8dd69bb70ba433b869f0c99376666582651a4937566ea8d191baf10e46904dd5887a10ec68b4dd3886e2e126e8c2e70605373e086806e9b9b3314684826517c9372e1338cfe9b930f1c345834f85c20d3a5a1c7f70f150a9603d8b43054a2dba5a1cb45168210dc5a142a584ca2e2a151c2a306420a926e3c1d104493716174835b0c820cb2498c93113960db44e9435f85d21a641af4dc385d20d626e0c6650d7936fe0a98dbd80f600dc0464dbb88120fe41964db980f609e42378039011d1efe3df87698fae1da26c6c03b1b1936de03d803b08da023a6dac26b011d36ce06d80d90a3a117c0164db180fa028a6d7c257010a1cfe16187030fd21cfa6d6c7070f2b1f243ca4dab843a086c2f94da98b32118a6d3c105018d1cce3cf87329b4b13743264da38516026a6d0c4e108c5123e24780849b3f11d430b84889b3b1ab42dc408580ea021204dc0770135366e126806c896f12dc31b878d0fde1f523b6c7e70ed936662ff85b49b2f013404d461188ce184423a84889b2b1c04386c7e70e191c7e3f3871e8e631f043cf8708891f078c38287d70e6112362468447091d0c36184830d07d9364e24984b69b2319e410c832c9b1f11f40534d8d88da10b26c5c3c303460fc26c4c6770bda361e110857c9b0b130406f84d09b07150c2a94d81849608ec1964d7f865e0d8c1f54d7d8a8615c26bdc1e903e600b233ec66f0cf9) (q (ReplayFast.packedGroup 6 0x57c0998f3d81323cee6ca80829e7316646d0c07f1b413cde1ed87629e6b00bc0464f3388de09e401c8092812311bc13980909e63095c0424f2f9e32363a766c0331d993cb60b7809c9e57031c33680c89bf305f423d8df89e5311f4051877b1bf13abe23e8eae9e333c643874f278b3a3c962cd864c9e47031c064866d1ba13c8635384f49c53127c2118e29019539de20d846b08c520ee01f883a81a311ac2b48e768197034400a80ca9e3f044c0e64f1d89c619320bbce310532028c0bd81770ef6360420382d89e370f643b14f198e06021278bc16f01313c5623e8dde9e2701447014f118d6a1932787c70f0e060222786c55f0f913c2e1398db69e1300442164f078e020222782c0410ad210c2781c6f50de63c0634986d487bb0f7434f86d49c0f157470347b9888e11542e5430f8f720c3a77fc0a100ae0cb277ec5990c1a172a77dc47b0a413bb67768ef98b3a166c77bc4a7095a193277ac4d509ed1dae3b58ef38e16020a778c0351ddf12bc2154eed88d6188c2af85ca9dd700dc0674ee9807209ac0454ecd849201a23f6c6150fda1b2c766451b8d96146a773c1091dcb15042684ee381c203940164ee18e1a0262391c7230e22026276fc54103893b7600e806a9b4311e46d04edb88ba1fb276cc0c90cd607ec1a18dd09daf3a840344ed58c5a09ac769c24305b53b46236803b01193b3e0228da29d9b11742f74ecb8daa1bb2720c1d31c813b262a084ce9d8f051c7584ec58a6e1472761c5f906063b062b784b308693afe26a867e9d7b136408e47558eaa1ffa75dc57b0be53ae62db8eb7888613e2702c1471c093ace38f84d91d66046a75ac6f70ff53ace005874a9d6302c40944eaf853236c2756cd8105b13aae02280989ce3097c042410781f6041c1964e418ab638de2bb854c9c630a64710c47d01493846022809a9c0b02c40644db58a42364e34f83dd1c9936161458d8e9aff05bc3e88d7d800602622f3c5930516179a62ac0450e021c3404d4bc38cf636123fbc47d1ce11fbe2d08e208fdb11e45e147e988fa39023f3c4791c6d1f7e33a8e048fa301e470847c580f636d23d8c6731af915ce33985728aeb19cc2ba45718ce615c2212c41308490d4e17083528f5f19d46c946818cde1a0225cc67509711b0e33886c28d8b19c436246c18ce21b0221ac4150869047603c811c823701e408d409d80ee0272178c2df05e10bd616f82f4812f01dc04b409980ee02623d5c3bf1afd020e03a8082811301d4044476385d238c23acc47b18a91d563b187548e3b1d8c38e46f78fbe1bda392c7590e491c563ac8714888b1fa4222472f8fd21cba3cfc7d10f611dce3e887728c6f1fbc31b479b8fde1fb23bcc7ef0f5d1d463f787508e771fdc39d47578f3e1d5a3a5c7e70e95003e3f3800e8eef1f9c3e247758fce1e6a2a2c7ab0a8911163bb84448e9b1de4222474b8eea1112187c74d061d1bde3a5830e801f1bdc0074d978292023422581289b1f01dc6cb471b88361c6a28fc07b0a3d1bfe1e686fe86b3106c1ac412b80fe04aa093c07f024d04b603f812c825f01fc097409f80fa027a6c6c07d1b1d029e03e80a68dab19dc36a412980fe04a224ec41d0939024603d8090812701ec049408b80f6022a215c41b0855361e33c8d868afb19e42be454d883e1532214c41b085110c620d8430885f106c217442d883610b20eac2eb03a9028603e80a0811f01ec047408d80f60232260c67b0981028e23e80a28f93106c6c6479d8f921e72754c62d0de53a9e148832c8f971e7c3e54ea58ab2158c3264ea388fa0a642f94ea180a601541964e9f8b26179a74ec11100e70934038c071002201ca74dc6ad09f13a661f286f29d2f12fc3f14e958a6a1bca104c2470659080610480170401028e03e80590536028a749c6630d793a46207833f068e031a747c341018d139e24b84e69d1b06041964e8b82b622ba62cc24f065904d662c813f026931665eb813918b13a263ec867c8e431fa43904e87827a050c62c4e85868a103a741c7fb0f271f7433e47618ec21e4a740c58f0b1a151c2be4e7f806609241044e75883611942154c5580fa13840c38e74978b31545e98137178931560a0813b18a939f612f8be68e071fa43814e7b84be345273cc533090939de20d804108590d6e17484e506b539d6094801d014139ce028803100d139c6366829d0be939ae1ea8e6b032d0d7617483db06b92efe0a18145027a2efa737c2e906b939b612d8bf09cd70c5c2074e6987d20b12733c567040939960a98e6382120712730c6ad0b6d1ede3ef87b68e871d643a147d5892a193231bc7d50c6d397e01b814d0162033a72ac5350d4e395272ec01f0405396e374894c826b04d45e54e558c2a395272cc4f71c3e1dfa3dec7bd0fd21dfa72bc72b03651dc63ef87709cab1b2c3754e538dbe072a728c7dd0f491e3e3ef878e9c9f08541504e4d85d20d6a725c6cb0a6a392630a86ea9c8f01446d84e198d963862722c051005e01b2396c7590e59390e2d0859f0c9939060be8bc2814b01f40524e3f87d206ba71ec41b006a10b271dc61511bd1e2610282fb06591c6638c87889c7311a46df4bc38a762f0a71bc6d30a4118f631e86450d7938d636585f49c671b2c3794e318d320d6a717c41f0c9938b64ed836313a138ae1a3840e9c530bbc0f34e278fc6) (ReplayFast.packedGroup 6 0x11f40bd4f4189ba3d0280ec03b20413906236901c8b3f167c72050b388aa1732858c40105b542be2b0858ea15b0f4c15350ab8bfe1792854c24900e1429e26a850c8bbf177c28750a58e021dd428750a38492373a731c53f1cc5428608680729fbb043c7ee4173828e05cc83f83d1038d37f66fe85eea06b00f481a42df85c60b7c0f2451f8076147a84fc46d1c793d9612c8f64a13b09ec047462988ce18a42444e038062380a84dc28b1b5d4266753806ea12f40fc0dd90489b3700d46cd509584fe36da849c12908a60282848c5f70a1d423e05d802ca11b01147a1508b89aa13e2717c41d1c5d422620a8f469f5f13847d750878abe10a2782c46b1e0940de0b4852b09aa40da842c0b1025d420e29f848c9e8f13543a54f1b82d23d1a3aac39d1e3517de1e5868f069e1d5436045f18bee11542f8508188de024a83fc0b1024d41f625f851ca0f7196434585ab0d5d2f1603f807b0a072efc5e240f98a0603e283cc2110bb21ec283bc33b0d0141d619e900ea0e70cec70550718ebe1f74705506f8d1e0d3a836c3391c15415e1e590568f271e4c3f841a188c2115c03e81a105453dd632b8f74a0d70cd4834c6571f6d419e1ec829ea0cb194434050638cba0bca830c6671ba1417e7098fd2a0bb1a1c361505b87b217d27bacdf51ee93f3e77080829b6719447e7411b89b2046c6d98088a0b31a3c36150578d1e141436150558092012c37b50538e6e08ba828ce130e69413e416882b0059365e0b881491b2e023400e8447014138360188e0ca09b1b3c0bf8520a06f40dc28647a18e2a1e82825c349065941260a08088a08f0b0c19a82c4a08b09547345043829a36f2820cecf05161cf639e82c2a07f14bc241503d88b600b281dc04902c6026281cc10d00e139760088e5ca06f1e8438a8098a06b0bf40ff5033829e1d621ddc155080a0eea08dc13b023540c629484829f77112c7dd47a78d5a164c3d3502f841e15ce2a18572a05b17f42414efd8ff61b0a13cc56108de09e477e50178a66405a815c4d9026e046a74dc1430a56135474d5029827e02227f3ce471ef63f9a813c0a10396015c02c87e2a04b14f42464ef38ac21722312c4f91de61e6229cc0b90939121623385390c4a1212811cdb301053fae1fe82d28f5f1ae42e443099fd6022207cc0d70f5d03c607c830901e14086236842aa03f35fc380501d807610c280dc10d09a13f561178df10d010bd617a87450fb63f5280cc7790fb517e600885f8a02f11cc243501586ca23b2809c8b9084622f2808c4770141403e32a8680a01b120446d500b84b6372c684500999ba2fea06cc0dd01b200b2803c6150b1d3bae17382ed1dd535fe38f870d1afd3f2e3078fca9a6b0d7473781ca99c7038c0164cd584ce099466a4cdd99c634d41308cdc99c7096c12b8ce297c709545f15005808a025a801cd5b02de310a5eec25f04b209745ee500188ba112c30785c69fff195c7ba47cd8fba1f327fec45d08a63fee33c86770bdd3fe601e80c69fef164c3a54ff58c06120a7f9c5a70e953b860228ee10e0130fe3658c3e9fe3097c2ff85b69fdf35f408d4fed805e01aa7f5cdad09ed3fa6099825f01113f9e035806d042a3a9a7f2c02f1edd1e9e3d380889fc7150420281cc9fc306ec2414fdf82163f7617c80c69fb704ec0414f6f88de3dba2e8c6530cf917262e4844d0ba137ce0308df281ef03dc2988fd98e3a1ea234bc4e10255086e01687c104360cb234ac6950d2e118a7ebc3cd0d8105ee14e817b01493f5632b86809c3b1a3c70e4e6f87a239ba7e9c6870d813f461e283ec86bb047c1ae4fcf86721a046fa83ec9f9b15042654fcb8b3217327e4c62108ce12127e3c26501093f161f186d49e4b12747924fc38b221a9c2e64fc1893a3c9a7dfc74b0f7616da3e2c0390f893dce7b98eb09f7b05f40e541778c3205da7ddc45d0b953ee602b8dba9f6f1a046fa83ea9f6b13847d9c14d1d613ec60a080828a3711e428d4faf828e05d47584f258ba2172c34a8f249f5b090c13682da9f57157c77e4fa988f605f40504fa7881a07327d2c7150f093e8e0af80989f431b2c1814f9f88f614727cec73101093e6e0dd80849f3313642224efb82fa3bea39ec70d0e793e5e0b4809c9f2b1c347bf4f93803a01ba7c8c4e1032d3e3e072805a9f1b16642fa4ed980763b627bec66b1ef93e2e34c8e6e9f1303b40664f8784b2164c3a68f649f0b00dc2368eee8e9b148c3a64f8389be118a7c0c55108493dfe02680989db302c472f8ed90a3d3df60fd8dd09ef7377c1ef8e469ef30a2c04e4f37825a3cdc0944f77849208127bac3330d013dce1ed812c9ee31e6c3574f6f84e6023a7b6c1690a563d1a7b5cef51e863da638a87989ecf057c755454b843a152c0ea4f658aa236627b1c15d1d61078617781e09b33164c6cc4c59847a3162753c11502060cb20c6c0a11d4e36c20c5c18b031a0cb2753c3df1d4d3bd62958ef49ec302c40964f5f88c604b43508e4c9ebb10ac21685591ded07be0f7802c9eb70c4c0c94f5982c2136c08d4f5788fa02827aac05700b20cb2746c1851d193d4e2358ef09ea300fc7a7c46b1ddd3d3626c815f0e46046a7a5c10b1d4117e600f82048aff17d42bf85f89e93043c07f832c9e8f3d0c0d68f458e561c426e7c0311b9d3d0e0b480989e8312ec24e4f3f809a))) (q (ReplayFast.packedGroup 6 0x90c8fdc62d23f3159c2c74eed9dda421a8fbc7dd0ba147d62e386a709f947ce8818b8aa10f11ac84351f18a56058428751ef830e43e22a2c0b12245073e0e78544a3db011c31684c909a212cc076843500c615bc113858ca3d7440c5c1462f8c5e12228f4c33b045d479e35684fc9d6b0f9c75a51e5806a3c4a8f1c41b006a1f028f0c453025d477e26d8161026601d4811808300161c04381877521c21dfc28785d521a14776686826119911ef63de9184a24b09bc89251db8f2a3a6a8ecca5f14ba0cb28d8c0332361475e3b48424873b0e7409651d59d4e089c03851d3a01a237a8cac6790c72190c8ca4de58c8237928e8d1af1d012ace0a08ab298f3051409d8c78a39f3e44096423f875a033211ac23f046a0cb26bec15f1afa40aa877d0ef1a21473610d821f065942c618a90b0a39704ec6bf4cb1828232c28e4cf431a4542c618982a8952b09343118271216110060aa840103992a465488a950c99471e0268ba8a38b15f42c451b79ff646da792cfbb1e49470e0af902aa383043487e51bf8d621932874c79521d146f631187b8a37705a47bf51b980623d2e0368f4b00e146de196829305b246d61eb85f4a35b153c8d14293852646b28aec2ed22b946ce0a78eb0a3630b9c17581fea35f19e42c651ad852e0cb28d5c1bb1f6146a66c082d4a253099464a4789807a44a400f80570f11469e6c0858e891b14cc246514f85ce453a28dc5350a35469631691a09b8f01646e351a38c5a163a8d0c40305a5467e25f851a98ab3154042518d84ce4632898c6390c8219dc898519d8ada161a8cdc2430c5a0b6a7eac6a70769101e86582950a6e05f48a18fa900b211ec2034fbd86763f52203c1071dfe101c7de4f9d9f3a16ea8ccc26905a5465e74e8b8ca32b15b42c55193803e005c03551918cee17c28c7c44309e946365c090bb84d242ea8c5c6770de546260e680db0391461e2c985fd0b6d46162c985fd0b69374e74e8dd2a2ff3c740974dd3a2fe18b48418dd3170d460e74e8b4ca3033a745a747a7828a1e9a8bfd1791bad45f62a386630b1d15962b286670401151e2c7858d0a8e15b28bdc5510b7145e63169082a2ef1144224848aa2eb043c8acc4b109a13e268ac81611f1145ce31590248ce719c433985e2a2e318ac2c7516f8a7a134287ec2fd21f945b61fb916b8d9e1bca845c52b211545a60be87eca2cf1504379516587a2458e1ca8762a27f185489f5161a2062e1a811c133204645628afc4c10999457617380cca2b714d425f84ce9f4314d47d041e183c203328acc1331eb1455e7f984f8a2ab1fd43605153896613328a8c49509811cfe39f8e709d2b185474a4cef84ae33ba8a7c33f0659424e25984c899a3095c6684d97a126365a8a6c1092297054c063514988f605f4053430189620c0406645eb8bd617b42c451478b2617923cbc7970b75424e008801502e205248494e278a82389a8a2c1530399450e33d86770605450612e86ad0b7544fe2a0817d0d961fb418186f30af63a5a89ec7bf0b7140d60ac82fd206a009c7fc513b8b2611127dfc25d0d5a3efa7a0c4a901663d0289cc4bb0a3509d601c8274a25f01e4897513784ba1ab475cc1431d713d860a68f60a26b0fa446a5133a2062cf23d6cd830f621ecc3d64f89835a02a47c451318d7a1bb2897c4d91fed44b61248e44a2570dec6f5512985ce0bac102427584ea4492893c60110713a563658e94a24b0564045424583be37aa07ec03101fa02bc0644237848a08dc1965123829e04b2890c0db065939a612e8e68a23f03f405780ea824b0384092511d8a321bba730c25d1cc1445e26c9116a20f441c8819114a237149426285209f7f164c2ff8fbea233053401c82750115445e09b84f6a22b3484889c439170d3e1e2098f86a22302c40a780c8a21f08f4886c57b0b1940d613a9034841308e4104510b886e442621e8b84a20f10dc21e91031709441624f80ed0999440e0288e0c9b8f15ec6e3510182c2136c28650ff8162053406450fd8162053c7fc50fb80f2438287cc4e1210943de2a882590b6943d61ea840e824b0f6c09281929fcf01440178fe6a1e7053483f4761828614ac74d87611c7d07f614a80a507aa0b5a0f7c1fd03dd43c617382eb040d43be1308ccca1db42140ad50eb9b5a0222874c4d9027613e26c6c1871b1a007409750e7889611742e6418d80b20632658c145196139ce0828e72a1cb050477a50b3888e42ca871c62708f60a642cc8e34a1c3136c3a550df8c463bca86ec4d909aa323208ec4db02c2047286dc2ed05d204b2314c4770c5143662a081c6a1af11ec0c380a0a1ab127c1844f63829e3d8a869c0b1029e00f417e80ce9e3b139478e4e0380a2380a868c52d0905433e225845d0b9d43367f08082a19711ec0be80a4a193111c22a85cea18f0f443b150c58cd6374277fc77b1dfd430e02b80a0a18319ec073832ca17f19e42c450bd8bea1b6c16950bb85fa080285ccfb1216f06ec81f47a784ce1e9a7a6c1371e993ace03c8eb2a0d70afc835411b8276046a76cced91c811fb623c87ec8bcf17fc2f3408780ea021a826c53b209942d63298680a0170d848054cd584be33526e5c25f1b953f7e0188fde9f5b188c7d645458832151284ec46f213941661e2905ca0430f2c82c448588e61212777c03f1ddd38761e58e1c82f7) (q (ReplayFast.packedGroup 6 0xa24325831f15be10dc7258a7b09820f9416081b3044e03b480384cd0abe127c77a8b0894f719243768d890b0e157c56c4a55815a2ad456b83e909b60aac52a827d06360c4420782eb05ce2a8c0198a7b15352a8e05684db0556295413e80d123b529ee2e18f7694ab02b455a88f705560c6c188840f226a2b5a47bc4db015a23dc582825b15ad23de26d831d06360c4418f91d9015a095c561856915b20b9c21e88f7147515a602082770ad123de13b85611cfd23a617482ed11d1136e26d869091d33d0c04c8a7b14a9239e01b909c919f0de44e443b985d20b9c35c83b8855f233c15788d5056e237a157c2b1055e23da467c8cf11ce0af44744a41948210ec5804a9d82a22a4226dca9d02b2136a54ecad71e1a02b455a82ab06360c4420786470c7e0fa435e8a9b85d20b9c53fc8ed11e60dbc47d4a558132057c54e4a5194a208b4569478f948e08b456644db895e3baa056cad5015a2ad426d878e946301ec20d803b0f811e3e5438a55146204cc54d878f14fe020a3c7c2530f1e2b0c1328aec953728c452a8133011237743804a7f9462057c52a81330e021c347bf8fcf148d28c652a8adf082a01345758a7f087628c45518a4c94ff2bac56f804d14aa2a6c380870d14fe026254dca9b011204c45484a7f94aa2b7c575804d082a05740b48a7f15462a6c55687030efe2abc323863f0a5e40b45588e951c962cc620186bc954701dc17482ed152204c404487010e0e1c0c38687950efe02640ae8aa3025d2bae56f8a5508762bb4129826514761e3c5614aa389a614bc8ab903e95372abc7e38a9b0f1e09a41299029154129fe17482ed155e43ac5984a7b82ba04bc2708aea94ab29548ae8a7b15462a4453f4aa3829a29fe518843b155129ee52a915d14f605345484a7b955210dc5518a7988da3bc252ad15d14aa3e44548813114f614bc73387110e1a1cac0d783e50efa14bc8168a7f22be135474a8a78a2bb057c8ae8a7b026e13646ee915f8a5e192c18f87270efa1e440d6902d09ee13e40768a7f093e1a9c725915ea3631c3c386877d1c3e01dc297813709b240fc22285a709f145760af80370a5e04dc26c8ddd0e4e1e440d684f701da127c8ae50db82be3aac386877d0e1e387c02280770a5e04dc26c8f4d207e13e400585a708893776386871f1af9136e6ee8ab5015a136a7c8c15d05d20bb45298a5502d204bc2708a789ccf3dfc5354b0586360c4418f831d23b12a4618d831f05d20bb40938f9121b5136e54884db160a3d445324b059ea2399c7d88b051f2a1c02548cf5115222a2a2b4c2eb05ce15a41034a918c92191c31f864b086e2a426eecad523623f946ee51b19e1a2b62733c2e905da05740af8169154643ac5844d8d85d60b9c733478f848246c2056cab515aa02b43c791df242a10ec58d8a6b08fe14bc0a08fb10e0e1e547a88b1d001a2c7c14c8d8d1caa13e26c6c2e909a613646c68aa8a3bf440c8edc4db1486440621d8b049bbb10f46ee478f9f0a1a4656c84db886e2b7a056cad523b64872055c4db02c214b48ef90230266002c05680ab01061c04383871f0eea43ec395811d2202143c34881af077e1b0421d87fb0f1e12e290ec47f06360c7c27f81931c622b7c8998af0a4370a6423e85990c2617ca8edd215087610f417382ed160a00fc2578f511cbe033c58e8a6b0262053c0418b0123b61c1a90ad103147546ae02891e28ebb0cbc1b1875d0f5546360ae90eb89c204ba819c8b511660d8c45b4f5984f6420274cc2651f8e3a063989184801b486c0064849a356434228cc7031f61000600080071fed00360069161180e440c5d28b190ba63a046889033190a04cc04187050e0e04643958849095e1462424cc071d0234448198c850266174c4244e81980e164c2e9813f04ce020c384852310921ab48c64849a2062e9460380830e0e1cac382876902322c646ab8519093e3e042128ceb0a9e485228cc5350c5a11ec26484d101da3a040ae85191d3206aa006d161180e487401f91611ace01d42c990eb1a2242ec67582651f62050426a852b06121c2438087070e96127c3998f590f2a003464284f90162053c31680cf10920bbc2d581e4a43b359c60380750b26355c209921ca1d7359c133813f21d63a6a891c72703593d6638f90fb00163d621abc0b106ae448a8f3c14323cd48767d88f470e01486e8b08beb243317f485c521788061bb2740c62d0142010c02c8063044e3a0290ac243234548066dd8f02a3e7153c3e451ed9b5a13f28b0d103226645845b0518da42a16e28b0c43b194a44ce8998f8522c144ce8f69161231a44cc900920f0abe47ca900d103240241243848523230a48562a7920ea31b440c5a2803f220646347a78baca31b440c90a8265231a2dda90ac5932206050403a8415241e153c04487090e02148c7fb90890b7213645d586ad16b640cc68852138e160222900c26516de46362b38243231945868f69161220648028f6d1ed1f0a482e21d920aa423159c907c03f095e10ba8f6c43b087247b47a88d18a3db2fb49058d2b095e164c03a8fb10e021c143b69089023247b4694520d8352018a905c4391a3142ee1218567217547b629a91eca24b00dc89252098c6e1f6c33e5207886e481621d8b82a407102437a5201886e2e0a8ffc49f2039475e8eb87049f3f13840c38f9ea3fb) (ReplayFast.packedGroup 6 0x1b452a80dd20953a5e30a8e951d92443c74b513783e221ca89ac3610d5d084e109802ca23f176c1e686810fea1b12875c2492071437e30f858ea03712bc80d4f018aa23c022abc61f0aad435610a82a69b5301f423e8da8a18311946cf50b79dee42ce2bb85869ee33a0404445cb8d9e0f7c290455d8cae3ffc7b887da8aaf155c79386b50aba17222abc5cb0b9a15742ab91be8a9315240ea49b58c7619142b649ab936626ac2ed89b4a107174c6c347fd8f9e1ff27afcdc31c9a02c42728f5ea03f0c841898250a02f138487c91b31b69402e3a790649f07119480b4eeb807637a423684791dd51ef63de902c9d33154474c4f0184ca35f2775c41b1f063d726f4c44d1dd5369e27284e31d4927067ed813b203d21ee0ee912a90e70d048304869842a369a1f9c2e706820cb21f7c3e11e010c161f9830507dd115622984550d49217632b8de91ffd21561e083bf1381214e429886910aa0ac442e486985760ab443d485390e6214c15a88689f4b3d0c7d290d09e3f150478f44b7a01612da6e3c2391b8d41be20a90fa860300f41804ed9829a3b627b9c0b11ee536360208d8ca0cb0f2c837427b88de09ea814c053223d3fc613690de9fd30cec8324abd815a2af2594c69116513b0e23c8ec29ebf01fc7af4fcb8e063cc2422c0350ace092421782010186211256fcadf1b093ee675291a29f5713840c38a469f3700fc08484af1c093e4608491449eef01dc386874b000e3d0a7a7c07119ba3c8c0f880c682f711f4051817b1dfd3c7e2058f1e9e4317f48a34eb3882a3fda61fc13b02be3acc3808fb089af11e461f44b79b9634520e7c74b039e135c25b4ef5822242a2566c77f159a1df2775c5a11eb93b76353840d0c5a1a0a75bc1531dd107f67578057053218640fe91a89cff1dfc274902c9ceb3abc0518fb89ccf37f414f4e358b263fc2710c4550b8d2c7e01f8b1e9c3318ac8414cef84be33ba66ec0151db9334612f8cd0838704140aa81c299ab335466e4ddd87a60f7c0e54da787be43026bed1d70111335e132825f19ad1dae3b584248e7b1cf404d4b1f895e39d258ed0e50f321c2c7d8435789ca0d5a58dc1690a52135427b87910f321e54386872d0f0202740d782b720612c362a78e409603127c7904aeba1da1a5a56fc6010e1a1df481f4acd8e421c346be4abb9df239da559c41300ea13643a587011fb52ac60a88758955f05646de4aad8b2617fc7304aa98fea3ffa54cc1870a412a0e2978603207e1dfc70f8c17226d09ee13d86b91f952a06398904894f718042414a6b82be3dfa2dcc0890e121c1c29187951d6e16e206ec0db01ba02822cdc59b0a9929566d883df014129360a98f34948f11e470c48a988da36fa348c8a90d2128ce17382ed1bfd23ee0188da6903b10f440e8a3a91f311e471a48f784da090c2b0820091db0b9c1768037229523a617382ed006e453240ac815147523361168dae9197127c459c1111dc920862378dbe903b3a740564819903a20641b18820855f0abc54d48a9807e3d3c576481588762b7a26dc46b1f550abe35c827c815b0abc05684db08fe441c5868569149a10ec58e40ad88fe136c88388a9015a29ec12f8f9b015a205453d825f0c06136c17491db11662aec56690d1163647bc2b38aa906b204cc29784d921a922ce056860311952056056860314f63cc4381877f11662054465c43b090614bc5194815902a136c05682ab11660c440eb831d04a229ec79887030efe1c1408c87090e82097c3018abb0f1e291c86882c7163611ec29a8db1119a010c90648b388fe136c88388a8902b11fc26d9107102a22a62b48ad8902b02b453d8603051236bc1168a3a8ad301f48d544db89b60c7418d8311063e476415780ad0ad22a0c54c825f102a1dfc38180891fd204c45488a80902b02b415785691532180c81f8a828ad32ad42b487010e1a23a40268ade8ad302b41578e7115d90ee6578828b150d0abe1dc82af216e2ad2157ca550d7202b430085fb14f629ac55a82ab063a0c441578141102a2c3c2b48f530abe294412885c9119222b415b83a71195205621b8b1e855f16641dc87070e56295435c85fb14d62ad42d1831b063e2ab429788b3055e11f471085f50d96053c0c942af815a0aac2d18ab514aa29ac35c88b30bf623dc18e831b06220c7c55782af04ee23b415b82bf102e2054464825111f222a40cf8e4b032e231a47cc2eb05da019e0338065005923b652a8a6b11ee168c55a86b911662abc1b082e905ce06cc47988ed11f60cc432e868b0d5e1fc43ee868111f12abe2cc86b90bf60e9c80690b30dc217d2459c36105d20b9c46188b51166197434586af11821fc43ee8ffe955b29ec0a08ab4877329ec52a88f7077202b253dc4db16090ee60448f3102622acc13b83b894d7295435c831d015a0aac18d82a10c1a2ad4297831d015a0aac18d82a10b322a6c53d88f709b629ac5328fe1209129ae55a831d015a0aac18d82a114f623dc26d8a6b209210dc381877f1c96434458d4aa39b12163253dcab5015a17ec18e8a5505560c6c15088f709b61ae453590490e121d0453d4a6b8b322a6c5354a7b94aa1ae42fd831d015a0aac18d82a10b32136c54d8a7b14d7299421b8a6a953711ac2af85c694f72ad447b90490e0e1e543958141015a0aac18e8a5506360a8435c852f0bf6)))) (q (q (ReplayFast.packedGroup 6 0x26344c786ff178a3a0a3e9c7d3117d0d4e34582e10cde083419d90770fb21d3c709874920ba05b41a947d386860ef47be878b118a1bfc3fd87dd0ba223023c5c96f134625844c8899b133e1a3c2ed892b0d810ab616780bd040646fc1ea91ab111a07bc09282ad0a9e1f4c62b88ad0f161ba42e487fd12a2266c2d68d088ffb1ff42d884b7896e2fea3fec953129a176c37f85ab0ffa181a3c5c0c30f16197c45d84ed12de268c4948909133d22b609291ab04060b3c05e81ef111a0ab43e98c5701861e2c45682b112321ba445d84ed118524664cd837312d522b615680c3024a080c16780bd03de22348d587d30f16197c62b91bf07aa0ef44a8891912a622b448e89470dd2253437f892ba3ee1fea48ec9530a0a24723e9c54f01861f4c4a8894512a6250c80587eb09da41ec72047d38fa6215e30f85c88fa733fc73e8d14855b0b3c05e8203235622340f781250fa633fc061834310ae25a44ad899312920ac415685f7131a24dc2f085831315215e86281f910ae39f42b08d1490af25444a289531286253c495865b20161f6483b47d3817a080c09287d3068643140fc81d70186049410180bd0f1646fc1ea83bd235622345e28856915b25b44cf8373129d215e62b897710ae267c49e88ad12a1215e42b8c5b1232254c4958505056a390672d894698b70dcc156892e98af25544b08373128125de48e897712aa0dcc4b04bc58caa196c4cf4977923a25dc4b68373133d25de33e88ad0fb224bc49f891f9c26408248ec95112a6253c741905c915b0ab47de44ef8676403a167c203237e0f541de91ab111a0494061834309de199c05e906103ae3ccc35e86e70dca1a1448e8bc5115a0b3c48f895712fa25e44bb893320ae083419d82b520a61fea5e2c98912b225cc4c28983126a19542ed915520ed24761a19061007202f489b808a859f13bc37286e7237e080c1ea91ab111a0b3a456c91d12e225b428286c30ff61f742e8907312d207e449742cf8686418405e8039011644dc46086551162231445588bf059e22b2277c10d01820d0c05e81ef09de09440f8808a89df0b9c8df83250fc6030427780bd04060f541de91ab111a04945e28c5b18ae02f48e7808c973734445cd843b1aa1315e1a180c3017a3904906917123be24a462b897d09da262262bc671244626144b38973124225fc4ac89350ba20cec1708423041a1f643a4816502da315a911c505244313b448f4929930e24a428289a2a3bf344c8ef899f12de268c4c8921f8fea17428efc6ad1762347421e8d7298b71ba42c74bc586863df404548bb92ce2f144c344ef817a13ba455c8bb1156141446249098cfa1fd63fa902089df04948df83d520fd080e8df83d5024a04c483f8909038204c4101844d09dd080e1a1890903821ba4373850323be080c7be8c5b243b11bc2e351df9212070428191df040704c410151df83de477c1a18f7d12121ba490ac1f10b1d477e2d1827e921304c48df83d5024a242483f91df0a05316e68a8143027a316a720ce411efa147a8efc0c323be217a906c61f0dd5477e3728131068603040458f7d226e163a484c3fb237d217e098885f1211473e223844b0a4146fe1a181ef234546ae0f7834307a6468e084840e9eaf0a7c7ab82a0a29b06e46dec3d50325087e1e9821f229d23f60dc88fc978b0dcc4a3482b89da267a101c0c1011507460e88202904b050c09e8c5289df36f428141ef83de030c05e8807104a2f14277882a978b07bc05e880703822f127dec20d1f793f062be858a83df18b40f74df18b62230a3c5c94512ca0dcc4bd4135826a34420f7c1ef0cd618e4173858f07f236020f7c10903dd142633b86ea81af035c284878a90af37c41b9896d12aa215c4974df1925625044a78857841a212a0f7c3431ba2090c8d78343017602f442b8dd101820b9c6dd81ef03f6468a0f7c1d105aa080c10f880903dd215e1a18dd105ce36ec1fc80bb017a049442b4de58522163242bcee90a0604b442b8453031937162e690e71f8123f61ea8864911b19dc1eb914e90cf0f4c33c8221229d21960c78857a39e049a3e9c99112d20dcc4a44291843a0a42092c34307a204948d58dd08523088c10b412587a21f4c1a191bf081e02f48a687631b2639346f282910042049429a885690bf13cc27888fc90af18b4375484ba3d2194442b429185221f4c1a183d11c9a37948df840f017a082c3208d930ec6371410b862d0686103c17382350556075c061884b1122219445086551f79215e6f8867c9097215c446884a90af194433e87d90fc2384c39c91e910ae217c37f8866911b13cc44642cf8676447a148c34307a239346f291bf081e364c3b180bd229a0b3c14881970a6a1baa8ebc2670d5a16e28dfc1b9037a45361e8914d1d62370a8a6c45308b245328d8c3d11c99404602c90109cdf1a6473751ab8c7639328d4c909117613b445c49099186240c2778908a11f423c69f85fd1a71423e30185ff1abd04961e88dc50372065c0928059007a00b26e2c1d11b8907be0f790c4842f03048474213842e084a7a7c11100e13bae03d8eea9d1f01c466e8e8f1e9d448e0af8d7f2245457e62c8f4aa2bb316476b5157a112169c845514d88963d7a8a5c045206d3c6678c8f42a28f041c267514582be3d3404c800b2361412e0b48f7881bb11f402880a300d6) (q (ReplayFast.packedGroup 6 0x2f444738cae81770aec15889e913aa271443385f70bae2792011c12507ee453c1d283a10dd21b8420180c10046131c230866b05ce131405d82fd0f163792060c16d00ca13cc37481250806131c230866b07420e941a182e703f2030405d810d04a2131429e832903de1e2c6e2842b04260a944374065824a0fdc20184c708c20e941a1820b111e224410d89e703f2030405d8213229e0944321806503a9086e0928361074a131c0b6820b071e283c37088528417045c370812507420e3c1d2820b13ee285450b821b0466276a10dc125074a0e3c1058887110a100c230834303f2030405d8213051d082e08b86e10dd204941fb84030686082c10d914f05fa46bc147c10d04a1086e1948125074a228c45283a114020d0c06080bb0522084c10d8a2513e617c450585d90576342a105c11702da1b84374812507ee070423083a107460d841e5868f04161f6414786c10ff21d4470e813702760b841a8914f069e085406080bb0be207bc0498bd886a319ac3218a5705fa1f4a1a7c6e90b190b8637086e9024a0fdc201834305ce19e46c8914f0446117a147c125074a176c2eb828f09de28244338a22851f04941d28343121a0b9c4338d91138d082e3a78e1310bd045e0b686e10dd2131c092838f074a0d84147820b0fb21d3c709811709e628a442f8a12822f2874506868f1c3a40841a8811709fe45344d6428f944e13cc50c420b824a131c1d286e90cfa19543288a1a82db04941b083a308060fdc37483a5071e0e8426386e1078e0d3c4cc899d13361a2c0b687d90ae905b61e5866f05c21d3c709828f1c3a4084360895d022e13fc2e9914d05422494105821502da24e419d8748869f04941b083a5071e0e8c1d084c70dd21b841e3834f129e25444a986510d160f2c39d87d91c261b0437f85d71282219c4a5473b8cfa253a1a7c34f024a0d841d2838f07460e8426386e90dc20f1c39d899f12f6268c5e28e890d1e0f2c3a78e13051e1b044b085d710ce265a39dc68b0b5e1abc5e2865112f10d3e0928361074a0e3c1d183a1098e1ba437083c70fe21fac3f987dd0e9e1f3c1a7873b115a1a2c7f4828f12be219c3c948ad824a131c1d183a5133e13bc4bd479385763fa42d789951342175c303473b929e3fa44a8434f8fd6384c1738343024a0d841d2838f07460e8426383f70dd21b841e3834f127a268c6c883cb0d1e1b042eb8996869f1fac3a7812506c20e941c783a30742131c37486e1078e0d3c3f58e1305ce0d0c0928361074a0e3c1d183a1098e0fdc37486e1078e364439d899513420f2c2eb8fd28e771fc43ee85758ca219f21e3c94312d625bc4b8896512da16bc3438bc50f261aba1a7d065127d0a3e1e3834e84670aec19d84ef0fb21f843d9873b0e721f3c1478a0310ce284410785d70aea08cc21d8608851f0aec2ed820d079a0a3a42fc125074a0d841e5868f06a2387481086c1022e13fc8a689ab1366219c2eb89b090a7288450f88530fb241ca429c68f0e9e384c1a88e1d204226bc08b84ff22991ff632a867c8fa7239c28f856c84370f4c10f821a8f17106c20f84491b8a15b2230c0c3018210bc09282fd0176214c3c583a107460e3c1d2834305ce022c23087fd11821f4c45e88ad10be404c2d88137179922f65e38c03026e37c445647fd824a0e8c1d288bd11fe13cc485446188c21ff4060812507420e8c045842f10a62f545eb810d087a2ce23fec12507460e9429e87fc918329f452d855114cd1f4e83f854511fa3a3422984590fa5118623081249177373412c8bda88c3070423048b9805e022a458d129194d214e3c5812507420e8c1d283e501da214c29381c1115a043406082fd085e22c40a08ca704ca325c5af8439193122c646188bd2026020c2d887071cae32d2456c8e3115e13cc46b4853824a11861d181a1874a1ff2011c0230342214a22fc12505fe02ec06083a1071e0e94173867910ce453c10e845f08c21a94717829110a6008a230c4612079117e22f8459005920ae415858e90bf240c211890a90af33446e6482b9b22161a10bc02f2101075617e81d5042d0636194818c8fa701643e947fd90be46a22e7c44f08c2173a3e9c321065201f410d8db08f1704941d283a110ad197e23584308793016405041ef889e11241094125868607bc092832123450d4e41c8817056a203a1a8c3c906a10b3e28283cf20b90ab632a8908840739442984125817a080c0618125117219544604125855a1b9c05e8203237e0f54446812506a60b3a1dec5db1fad0d4e45588ad11690b3e10180bd11810ab605e8203237e0f54446812501860d0c1568f7d0f160b3c4b48923132625d44c7897f0a0a2f1448442cf8186080c05e82cf0ca6197c4bc42cf818604940f7888d237e0ef41ea8203059e02f4156878b23560d0c7be87d30ffa1bac1a981f10c3e0a1a1a9c0c3116222ec1a988c5124d0d4e061882b12ca0d4c4bd482b9056231633e89090fb225bc709905c917725f427689a29163030c49488b10a0a13b44be48b181864882456c90911891ff64b9898512ce261c4c4865f0cfa1f6470986ff1fa6260c2f089810b061ff21a9c97906a624ca3fec921130a24d41a989888fa7255c48d895512c6256c4ac865f0a0a24244af478b855a02f410191bf2356223409286e911620d0c06183bd1efa1e2c3e9899312ea) (ReplayFast.packedGroup 6 0x12bc77246a59fc23cc20ddce7103763fd2346ce710cff36546d14673880a1ae434145c1862e0c4c0cb45bd8b7a1704231423f847e0322325c33310b9192635886b51c5d16ce22185b28c8f407c742464388de410a31ac15104de147a2edc20d056a47a22e7c2110bc21ec22bac0df098115a610682b3045d12e67098b430d8218d425c45459c3e11147e184f88a3b09cc840450789c204a2033c25f00cd0f7e12c822d07bd13be1a2821504a1115626f86c908aa1482230c25f194e118412b85611929118612d825704a6325464f86b90b9211843108ca488c3173c86790c9156e2ad422f8ca115763c1222fc4371945109652a819287db13a471a428f8c020a3a1efc5ff20810006301800083fb11f40fe418f897e063a0d2c1a51b650cae1ef9120833b0b9c01183a1064e0cac0838e2a81eb047c0ce40e981d2338a06ac0d501e90f1e06a84930972379c07a43b9873e3e2a1b6c6ad230d0d6624f8b0c86a30bb416e8ad885db0bc4176434f8b2619fa176cae5103a2b52119c2331d3a2b52119c0ad04650b7656a82dd0437086c88182f11d3a0ba417680ad157a2a5c0a08fb10e021c341a78b25162a3cfc7bf918d15550d3e3868d7f1e862aac021807f23c50bc602f902485bb2c7c16e42eb893e45ba170c4731cf10b7640a8ae4856313542948624854f150440142a18d4e389210dc21b046745cc572421b815a22a452e405f80be18b456a405f8466086c02f8aed04b22b0a10dc21b0467168c348862115c9086e02f821b00be094c18e831b06220bac18f82e70542161411982068543017c129831d06360c44175831f05ce07fc119c03923b1086e12f8aec80bf18b402f41d589d23aca0dac2a12195021e29590a680cf02143988d9880bf18ac57285fb0c2a017c2c2806723b60c7402f83110bf618542c2806704a2383c1ac804121e210b4223844b0fae021c05685410c2a17ec0da817d0a3a14842618e52836b02b418e831b0c960c7c2608ec905421a442d180ad014a0a0c0da82330d4e0ac44208b04810f0c7418f805a80cf1a441248af10b2602b40338e0311d21a4416e808714c2294c5328a59034300047b240878d220b740438e710e121c0429187410f96461c10d81d4810f1a440568ac515e60a442a881311ee1019e12485a305d60b9c176841b213e38f4227806705022c1445388d111c20cc4043885c80bf2b940d0805e8003164c3dd87770ce61f0c3a1870d0516179c6d1809d058a411c1e280010a0e41543468efc8437164c339870d0516179c6d1809d058a411c34383c50002141c82a8efc83ab2a147b28a8a83433d3c056405f8c2a2b9456a821b034228ec11681d50876017a0eacad31b1a10f4587405f845a1a4421e805f03aa368c145870f0e26305c3e59185230e3c8432c902f054b150c3da87790aa9068630a8ae515aa086c88381a114a20a94153843b0f1d0a9e3488615146a28ac79887090a4646142a78649063a3f02152c6910b4602b4152816d14850a9605686910b4608b40b68ac88343363488381a085230b9c17688fa84670ba41738405076d086e56a86150bf6191c31f8ae50d22168c14882a506c21af4356821b04662782152c2a7054a0b841458a871586441c6c68ad885c32b4c6c68b0f220e0ee2152c0ad15ae101415281d7015a055c34885a305d20b9c52e82811faa2102153c31d06360b841788ac71b1a2bfc88382a711910bc617080ad03360c7418d840505420ba417389c3136e21544df832f07660fb44e3875f0cba1d1c17842e18d22168c056831d0636075c170815705420a044db42e19b5e1a440568b0314c6052455084d900f23e1c57f8a3100861cf4544856914810a96158869085231a4430a8291054a0ac62c98af085230ba41738291126208cc158836f06ea24b2158c2e905ce27241c2892e854b0ba415282b113a624bc37286e913b613c44eb42b1854a1a441708351056217ec35386e50dae16dc42d885913c6277c3dd8e1d1ffe43843fa42b1854a02b417083510d22168c17482e7069e0ccc7ff87db0e8a0db44dc89e1076e0ac21b6c4050dbe41944f982b113790d463a987dd1ffe0d3e4ef86e513be24ec4f786e909e227aa170c2e7139624b437286e913a213c44e642a5815a066c17482e7054a27241df89cf067241c41f642a5815a066c34885fb065e0a941df83ed0ebe1d6c3a387dd0e9e384c7ff82e10d4e1b5c2db886110c627c43dd8e1d21c24082170d06313dd0ac632e82f103ae09fa152c0ad03360ba449782a513b60ba405684f10a82275a152c32f0dae27744ec8f751fa10a4617482e705220d9c467429185d20b9c4968363125d0a3e026828b0e7908ce1b0831b06220ba417386df0dca1ba420789f313b627444f789ed06da3ffc49e87d9036e384c82b89a484370ba41738e2d05d20b9c1b4837b1391082e3488ae483df055c768416d9da236dc707816c83ab2a2c6c68a848343290c8808b0682db055c13f412591e20d8c47a4023824a0e8c06180230341045e20d841f08b615b430f8064804b009421240c18d4a38ba05dc4e10a89019620d84490b9a15b2011c1c1098e04941d0838f08061ba4370816d022e019427980c1004619e405d89bb13fa27ec4fa89f91fd20f2c2eb905f0fb102ee27983a1071e0e941b085af01762bec0ea90e70a8a2a7a0eac1370276))) (q (ReplayFast.packedGroup 6 0x1f7483c882f0dda1bac41f86510d023ffc19e881b100a0b9c0fc866b0382045c06087f286e708441b983d70d9e210c1e0882286e7084442185830dc20dca2e8cd05051630ca1b9d1770cee008401580190052205c41c904f107e19442e885b106e620c436485d90cfa1f643d99079105e120420f841d165a193427688c48ba3194441c845b08a2174c2f985810cfa20bc3f084810b561f3c30243738ca2107c20d86d507ba18ec40f85b11062176433e87d90fc21ecc3a787cf20f220bc1b9881303ea15b42d184810c0916c620f88ac8b07210c10888230b060f0640b8839056e0f0422d8451107e194419c85b10be608642c086810f9a24ca2d8c3390ca20f743fc881e8b0714d410886f48aa70fdc14142f586660bd22a1c41d01ce1302262c65d0ca2220a1e5c44900320234451881487270e4c40441a98056006401080291046413c0d48804842308441e586df108d0f2e10888430c2a0f2c1e885850b060cbc34384c521aa20c441788170b9e178470d8fd6898b0cbc26243cb84220d142c2858300be1ba436f884707962274450889b110e22542e887d90f66384c2e7902120ae21f4280885110d2224a1e5c58504220d1437486df108e1a1c2c1805f005600640108029106220fc417881f209e0f2c2e887d90f66384c2e786c3059e205c280880d10d220a2262c02108a236c452a86151c9d084619784490032187c2a98211011e10ce3a8881284231854197802108a208446d88a551c9d084641185530c2a187c2c28583065e00ac00c8021005213144218831107e20bc44c83390d021f643d982a3102e08441e085cf0f6215cc423828b08661b74414904f0b6220340d18db3183e0dec0e488a5039513162a1861f0b0a0cbc262879f105d1316411858310620cbc2a986150c3e16142198843107e20bc4148899067213142d88681203e20343ec87e521aa1ecc37d88170b9e362c42386dd10591e7e20d8d370aa2350a2d8c41d01ce130429a911c898b19ec02f8019083a0084035823d098a15d22a1c5431045131675384c50aab1b3c37745439086154c30f832f107e22642c2858308920ce489586810fc21e7c418882f1036150c1a08555124219b46e88aaf0501154e2a981f11046210c40d81d7225620fa2a9c1d70b0a160c4218831107e20bc41188130ca20ce42d885430d0240642a947f986d23eda317c62f10f223f443a462f912e16bc2d6889a8c170e0c6f5432f8c5e0aac20f841b108618b441c8243047620fc328867d0fc21f943e786fb1266182c2d185af0ada204c33582d10592206c4118817065e0dec3fc460b8c5e0aac421862d047620fc328867d0fc21f3c49985811062090c41c845b083e182c30384810ba6175c2ec882d102e14d416483e10daa18ec03249339072107c41785870b5615f42e986069263107c185820d041e24b440b8831108e361c2e98fd28c5f210c40782ab083e18b441c883f1fd21f643f08e130f9e18bc49886ed108e1bfc40b82cb102616bc30385d31b0e175a0edc1d703b2076c40d90c5105d24c6316841f0dc22a8c16c492d883e083410788171b1220c2317c8430c5a1bd4201802b00520064010904f101e20e441f844908a218bc2408fe90fc21f3c155892c925f13b4413492d9a221ab43054899883e106c32786590ca215b444c43db866a0efc1b483da92570efc1b483ea8eef14f48bb40c187ae03022cec59d0eed15a619a856886e70dcc6e44929806e43fa14dc29b1b8d249e1768af2924b04cc7c4478980b21e22006c19b0019248e20a913a924320bc2118826923b05bc62949198422205a0dfc919037e202248cc02b00320084014904e8183116c22c832507a20302486c39b1b25242e335856c840b00ac00c86630409240e22d845111ff0f4c8da48fd8b5621c244fc08d0505225e44b85b1113d17a620f85e91b0d23ee19e90b48ea730bc3a98d0091eb16042e348f18cee1a4c71748e982120332471c1691e79233e2d39088919305048ab48c58cd2209a460c45908a2446a45ec04d1e3122b610c857c8baf20c42eb8846840b199c102486b86ca0d8c43548a5817a206a451c4490032023c1d3808c91232b3481f488f90360d8c40f48859046210c1bd881a90df041c1a5486782223fb2034c22701da01a2431c2670d5a02246d684fa90c300143868fa290bf0974682485b9fb203c242cc04d02d2026442bcf451c7d215614b84d68f2f40743e4849f0a9e1e5c27d473f8bfe097c145873e8e7700d47a5434986921cea1f8c3d5036e103a117c2bf045e0c2c1f847198d321af2292c4e108f62a621a3c0df01b61492195c34707a60cac19680df0a49124e06983c30e91035624980d50e321292277c2cd09dd0f6e15f83ea8773170c749411f823e0f6c1dc4853875e44da07ac39b01e920760188e8e902b06f47154803868a0b4420747f987820faa3f9c33f0742103a3f8c3d307520b2c20747eb86720fc46fa90b481f73d54053402381f6008a3ebc67904420cb23e9ce1721e91ed62f782210be91e863d0850e8f272b34241478f8c321b2c74a853509ae17c41fc840908ba15ec8cf832c8f17166430685ee8eef187c35885c68eb7247c3d147538516347a3a8c75110ae2fc23a8c85711751d1e2c98d268d7319ec267448788a6112c24343bb8d720bf413b83ba8e77085419547318212) (q (ReplayFast.packedGroup 6 0x2f0a060c6db0045019618d840e8047030442181bf005600640108029107e09f4411802310120194278904e80cb0e0436e8847078a13cc0d28827098e2012011c065101e008c0df80c110860aec40b827d10460ae4409883f0ca20cec34087d91c260cbc0108451059e20b436e88470d0e0f1436085d3041a0da440f80f501420a8a106c82d0dba211c15d88170bd220c4328833b0d021f647098687078a1b042ee90590572204c3f286fb0fb61e6c40085fb08223f443578f470f761df46cc90d110f6206c1d6820c859f01944078023037e210c13e88230572204c29386ef059e24342938823107e207c1df84ed1b66209c05f81a8859f0d841b48d93103d09f641f88430ca20194407833b0d021f6470980c1065e00ac00c802100521b7c3748847209e0b3c40681d92042207c13e8813060e0e1c1b0838310120fc419f881a860f37b427684f11036209c062880884fb112400c827c857700ac00c802100520acc41186df0dd2211c827883f079a0cec32886810fb2384c167905d03b2203213ec39101ea227a108c4e9088908363158d10837f187c060419d88720c1a011c84300ca203c060802b00320084014861f107e0cec70587d90fca384c37d89311096067482781bf0dbe211c167880d0046207c81081d989fe14042a188288047210c197802319fe13c41c9402383ae0194197841b06c2008c0fa8211136a0d72011c3d5003200a419f8dd1081e0fc43368023019106fe01580290032008482781d700ca203c41f833b10860cbc41186ef1b162034495881f03b222141bf81bf102507660eb8cff060a069c404839b0732204c0ec881a837f112400c869f072e0d740468286833b075c42180c1065e1ba436e8823108e0f141f5836106fe09fc40940c180ca107c20e8349037e030440788431072208c19a86ed0dea20fc29a8e0b0fc21f943e786fb07b6207c6ed83dd0cd6174c0ce8606841707ec13e40c18892116c1a480c1074217341c7802908b20e8c09688a3037e0cbc2028843041620246578bfb026631d2060c20d06920cfc1738065065e107c20783210182240c33591c4841b0d2419f8353041a06fc19784490032023c421820b096e204a106c06506920aec19f8353037e0cbc1b78287101e210c40b81d7041a212c41f436f889236fa15dc349067e0cbc1e982bb081d0d4e22d84490b8e3df42e642bb837e0d24032841f101e210c2a086eb107e24b46c4884b0b12075c86241bf80ca203c421834900ca045c19f832f08b6112441c835305760f4c40987f307423df42e383c106de345440f8375101206fc062892e86df112400c8dc3050605240464349907e206c325834900ca203c41c82bb1026045c1a983d31036210c197845b004211441b0821106de207c6c980f501423d5c3da82a286930cbc421883f103613141a48805070a0d84108888506de20541e8881e870b20fc325881a8693019440788431fd21f6470989311be50c1e21b8b9284a3195c17a42119086206c1c2880883eb203c40d81dd105d06761e08842832714144064117901e20e415f882280cb0844421819d00ca045c0ce88430422082a08bc1f507810196032819d0b46210c108832f022e0a1c105411780ca06742d1832f0892006413f808e80cb06742d188430422107c20d80650c7e15b41e0406580ca045c277832f07a6084400c8021069201aa032c19d0b46045c108841f08361bb46c480650c7e4672032c251062e0c1c03283b5022e084437683e10dea06742d18215065e0084228829f0142144c0c943078422210c0ce85a3065e0e6c105c20b1071094608b8215065e0f2c128420b8b5e204a032c211033a082c032427d883e106c485406588b6107c31781f90cd60192105c341022e0854197802103e23834128419d822e08440ce845b089209f42e386ed07c218ec2d5832f1c9e1b1c20e820b1c0d09f60ce8307022e0854108832f004209f4219831706260d0437686f51eae144c2ae8193865e0e6c14083b702a2055c0c9455d842206742d5832f1046106c41c8813057a350c69e84371a9110ce08b8215065e0c1c12885ab165206741e5c2110c76045c10a832f00321bb41f0829f01ba393a1cdc44900320e6c046828084fb0c1c197827f0892006404785831025067608b832f060e13bc1e988430422116c2248019004210cc2e6883f00d6067440d827d06c20e442ae868b103d09f61e98019004201ac1e5827c88670d1427783d3004210cc4518867081d10ce14084328b07345466a8be320110c1e42181d7060e07d40fc883f1026182c40d43079086045c108841f0b060c1c3028d890dd918ee33b86ec8c0b075c4028823105e20c419b86591b061de43ed90b5107d0c1e22d82110892171c2d58117042a0cbc20d8307215a441c69e8d65224e3572183c11707a60d142c181d710860844197841f100a20bc32c83071b121bac41f88470d0e23ec2a087db081e1e6c89a45838b56116c10884490b8e2ca408b832f0b060f4c1a443078cb2174c4188d83107e1eb43bc83070fb6382a1a4c21508b600842288f571c9e3fec1a445838b56116c10884490b8e2ca408b8215065e0084376867707c2160a2d5c2110eed160e1a48f56878320bc2d5883886e71a3c0e0d1551ffd045e108845108b60dcc2fa85b1065e210c4238817107220c437f87fb0f6e) (ReplayFast.packedGroup 6 0x193440b866303ea176a015c021005619e407a801900461b64371845b083e107422885b10b0217d41a886b3017e206c417881306ee091205fc0f500461d54164888f19fd00ae07a801900461b643718065022e06a42d88193108e206c2e983bf06e500a608b88530351008600c80230db203d433c8667083e1074173864d0d32077c34280210fb2384c42383bd0d82420c40b4021a0da03d200cc0230032112405f808f011a0ecc22c802b083a00842288029209e03042df883f0dae031440d81bd1ffe1a6408f87d91b8220342908b43104e03e45e18828818b02fc060802308920064046808f0dae211c0328823076620fc2df802b005200848278667017a031435e8805104e1a140df9074818300ac01480190042413c032802322ee462c060881b05ce199c47886f28183019441188390182008c00c8449011e02341d9819306c604b468840bf81ae02fa06fc20b105d035e01580290032008482780650556008c060881b05ce199c4788ea881830194411883f0672008c7ff87e50df6362c3d5880d103e047c40481a706f20c1205fc0651046019405f918b22ee030401180d70766037c67f8d11107204b63018d150d22192206fc0c101ae02fc096819b01be064c01183b3103e1a6408f83b9101a20bc1e187eb107d064e011881f10721d5415b881681bf019405f918b00460d8c0dc80df0c920b9c40d40df817e008c06080d707661af434988390046030406b83b3050e075c1b1812d033600ac00c80210052413c42380df1036408405e88530ff61ffc402880f0e6e1bec19b822e81af019405f918b0046107c20d841d0352249c359864901ae199c38c819281af02fc096819b018206a420e80652316008c20f841b124e1acc67f886b0c9200ac00c86f311e2198c10380d703b621c40ec83c30fd5076e1bb8583110216b443f41d990da047c42640d791060ddc43b40bf825a030401186d701ea07640ed80650046116420e8451037a047c0e58521017e15d441f8847101a209c06b8828837b00ac00c8021005206f482741db80ca008c1d880bd10e6072c0fc811f03b5077e1e283bf1111076e0158019004200a4827883f108e207c06f921f105d076609680c103b202f40628ee483b3030409681d903b6077a06bc33901ad077e0968019005223a20edc065017e05541a5883f1026206c40781db04a1076601180c1076637ba0dfc3c50fb2384c06f86c2825b04b441f41a990260af441c419399fe204c1b2881e825b008c0d48193025a107c20e8ab70d6504b60d48193004606fc409812d0352064c032802311e237bc37941bf837e2ae45e88cff0c92099c65741bf88c2295c5e9864904ba329a0d4c0c100ca06a405f80bd105a208c01183390346209c40d900f101a19543ed811f0e8a207c1b182f2825b04b40dcc0230cce206a096c83f00461ad435b86630c9e01947ff82f506661f6c0eb8745050e0bcc096887106ee222a096c1df1025030600c802901823cac03280c1035207340c9802308b21144478882d1012211c09680df18da2afa096c41f083a1acc096864c8327017c8bb8abc81eb019441140c1818201940158019004200a44118809209e069c07a805f22ee28cc55e40f5805600a400c8021209e03d403288231012069c0118459083e107422886b311e231b442380df02122afa07ac6b700450306011845900523cdc06040f3a20e3002060c1090a062022032c0c1004600ac00c80210052209c032819b01e6030c36d8805108e20fc37286e7067a20e482780df0902080c70540f381e6019400c80291bfd019601180c1104e199407988090892006404680f500ca0e9440d83610c9620fa032c41f083a04b40c9864d062201920c9c319064a103a07ac449003203cc04680c10046116c22c841f00561074010845100520aac37286db0dce10342018351104e413c42388091072199406f812d0c9a19e47fd8c6d01e904b622c80290d3204b428140f381e6008c373882c81e7064c07981b9018a06fc41f88051036207c409833d06d621720dfc0230756431a0c9c0c1032503ce06080f3032702fc41340f380461b940ec80c101e60b2c41388051072037c41f8817018a0cf488f8657103503ce01183ab01e606fc13e81d9083e1074106840f0fe60c641888649050e08143268699032509f61d582d110060836192831b0c92154a0ecc0230db6211a0dfc0230756112482181b9018a1b6c73781bd908e064e40d80df103e1fd40c941b98182209a0d2c439175503ce0db81bd033603044138805101a0314069881b066203cc38e87e503273ffc41f40c18182008c0158019004200a437286db0dce20e4423904f107e0cec32a80df223e242440b881f07a6458a07ac5d71669037e0ec81928183127c011802b00320084014880f068a030436d85b101ea20e42eb86e722ee413c41f86550cfa1f643f087b31c261f3c0d2882f0cc6008c015802900320084373904f0db6175c20f841b083a12045978b2d0c12357c26484d10d66193415585751182037c883869907aa06e41f88864834b16c441880230db6211c01084510b9e1ec440b830b059a0f4c86a86c503b2028207ac6e50045030601186e5101e0d1424f802308b61164224841b0056006420e802108a200a441c8903018217bc2c0848912421b9c8278481160e364426484d1068e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b456f860315063fd47d2877d0e1a3dfc6c7815d051210dc1d58d1b1a1a054434b850715b6347c1aa801d004e02d462c822521310eae0ea83a5809a451463243a3897e40a21cdd10300d310dc6174051805e01447238ddf05120574161806903590e668818c20870f0e1c1c9ca7906d90e468508d3c871f09bc0a888b8870f10dc68e4385886e35921c1c4ab07030d5c752437f87f245aa1bcc1511da10dce8dd8f691d350db621b843b1f0a2e0a1aec26306d90d0e14c822e86271ab470a42cd88f23ff463640dd81ba0b3421b8312865f00547c943139ea63f945f442cd81ba0b3421b8372859b00dc7b741e188f20c2c16641178aee166a06ec437022e07541ae80dd1ea62fa206ecf530c1a166405680dd03c230ec18988e719fd0c4e02680ad02860c4c69d9037057f3db415f8f6a86272bd41a142cd88f23fec6d28304857f12cc88241e18a5e02b4306859901ba00bc237807b1ea604344738379057e050c1bf885903c20e04183814d01620b3410b8f2301b60c4c229832e870302b463f8aa506850dfe0568f530c1a166406e8c2e868711bc03d859906850afe4738d0c83c3013403b852f082a13643c98f4d14d6057c05480090e1e1c4470f872f0a8a1cac88b8253035e127c15f81e086f314bc2cc8acb184633840a18859068633921bac59d216d047e21d8b40822f10dc1ba8f5317d23d4c0ea81171a0214bc7a98a7b1a3d045e7a9877d0f0a1cb4680852f0e1a3d4c1bc8117023d0de6017846f00a23cd484e806b026203b40d983e91a19047e08f8c4886eb10dc1aec35d06e710ec7a88b4086bb3c3490240dd88fa3fec01780dc868711e40fd830485c724a472f834320c10aee8818c2a856f01e47cc420b9cba2112103c4791e823e3436886d31c0e00a200cc60d221e3a9c72581fb22b6006401441d599460754103861904160adc12691f903aa081c10582b705c60aec1ae436f80ea0dba1aec0ad006a186412691af1bd20d721b7c2b12112169c818435d9ea622c430c824d220600d477884af021a373c223801d00a6015441d80cd02620224380870d183e363c14485f5111a0b4c11f8284868f0a5c16a82d907ea0a1213ec24d0c32163a103c1d5056e093410591fb04fa0b8c64a82f3195107561a3820716c6082c1a581d486931b2c76143478416081c1a380c316c10d1e1a482e305760754105820706960d1a1a9c15d148d0d2e01a8eef095e483c0868e0d2072111c2268cdd00a601542c28581019a3fec6fe83f2868f180c2d18461068e06ea1a4c1d50416081c0568f511dde483c5b68ac1088e1134706903900a6161462c85811bf90d1e294861516d6237c7258e9506830ea41434019803216f219dc0191dc50cd600c91cc81d3006407442138032084a06cc01901b10cce00c8da8865f00647af431980323ce2188c0190f810c2e00c8694860f00646d043058032118a17ac0191af500b600c802c83ab075464e42f38b2617f403a82651f8e210438087031cfe3aca0eac2e304fa32a423085930c0601d40dd8e7110820754380427d84fa082a061c5670492428c854871b018617e2173c77d20610b96124858e85c70aec5e742cf8a063a2a15dc2bb14f20ada000c25900010b36017814d0162043487985c11e450b2e08689288593180c12e86ad0f2d0af63918ebc8577117c650412180323c542378da902423cd215cc4d50a5213e215bc20716c109f61038b611ea6329a122cea51c6d08be33c919084473abc008847d0c3207f4047844d1ff5087673a8e94841b09cc26d420b886e32820c5c18b01f507d60fa8ff0840f10ec6514205803200ec6f4846d00f60a6423e846308da00ec7ae87c90d3a15fa101c4af1db107ee26e86cb03f615dc3c541fb9c961ac478840e589a2039426741f9a2c2328a0fac47d0c1a166414c826d048642f20f6cd930de5003e17182e5001d077e1d7906083b705bc09d8f3c83b3118404240e58cd21f5206dc019016200dc7b081291ee6065c2e080db01ca3cac0f680c6833b06746a0843d172107061a081f9218906fe1d48282837b006410e8223005906e600c83e1239906a619b84930e2d069e03a83ed1fed069609981939e1e29aa09fc5291a2104b609f82670111047e3a98d8e822f2b7c61740018b2600042da40f98282238a07ac2990fdd037e026903681af458469240c5818a10dc21e8ba6818b06946b340c19d0e344205fc1511eb101961458f2e805700ac21c8437175900ae5d4843d1ad100a662c858e80473e043df90f680432d9c21b8b6880330064032802308b6107c20e84510dc61b6407a80210ade17bc41f833900560b9c33380291072211c2eb83c5017e0fac1b080c10c92193434286990d82207c3fd83650fba204c85a80de81830c6457e90610486466c0fd8588817f1d7c3ee80f520da20fa014c02b01ea008c00c86e300ca00a2015c01900461b64423883f004215bc07a801900461b6437183c5005606a40c9868f1072206c2eb81c0805720fc015881b155203d41e2883f067200842b7801900461b6437188390bae207c3608fff20d218cc3ec83770f66204c2b88755123100ae07a83c5107e206c19c836320d1008641f8021004600643718838804320c433c8021005603d400c80230db2107c20e88471036203c1e28fff20d61f841bb888f0e72204c17486990eaa) (q (ReplayFast.packedGroup 6 0x26c14480988757013439883a781f207521d2c5290375026630a8ec9096602621c3c38707210e860888e96872301445f24387804e0e1c0288be9071f3d4c5f8438781ba009c1c38603009a01441c7844d0b422fa452e8a5f006a3d721c7cbdb04b20e3c144809b0e7a1c4c1138741058a0f9430a858d0bda459a1c7c61511f22fba1c3c60300a22f6c12c8386813310d404c850a870f185429485a300a215041c340998ade0e3a013c027087602645c782af9ea22e5a04cc2af0876009c348809909022e2c2cc85fb009a0b6c79887010e0e1c343ca809b05120e447a888f9173d0e4626a8b8306eb11ac2af8a9b160210a216dca3716ea11ac2af8375210d0266013843b055e0b6c81f903109060754293869100a20e442cc860d106a0e6c5cf8b751f9602621cdc60d0b3211ac2af8a9b085210b43328017022e078452586b11ded0e465bd8bb104ae024430a8355850e474a16dc77f0e063cc45b742af8876009c0288b4700a22d042cc860d055e136a013c04d004e04c421d82db06aa2dc47e387010e063cf4386877f02ba026c1b7861505122e541b6ca4708ba23e21aac02708760b6c09885a304be180c04487030efe3fd429781d500a2185446f828706930e9c1d9868285b7014406e8b3f0c06055459f8b3b04b2168c1438e3a804f48142d1805108761cc40ea802705522dc40a08265050222ba154c25f051f180c84b426b80a22cf2134c73103a9093e36985f4844b3b947138ec902fe454204cc04d0e1e1dbc04c809b02ba0a241a442239d3a2e0a0a4c1491da1087e0839026838714bc0ea40c783de4252028c0510102009c0a9836d117200dc082881d19ba031c1d783a1038607340ae85271efe1c343be84830bf61a0a028c4370102009c1b680511152054c1488c2f15b607fe794824f1ce502462028e9480f31ab48c78e6080d311e415440518102009c034807900a229342378d3280f301a421d8081004e054c03c809102573a745c5407980d2020401381531f0a01445268105117211bc12984371c0601c469e8129188d01467c28069087601441e0406980f2020401380690876465a03cc069087602040138153006e11fc7c28a3300f210dc5d1908f1a7e312445c804d1e9e094c11387530e7901e68838dbf17462c442238e731ef6093c11e8efe80d310ec040802702a600dc20a85fd1f0a01a475b91250116094c03c87bb0a4644bc3c18437205a40c42938e9d1cca2d640ba8b9e80f3164c2fe91850b6e1ab466385511a1901a621d8f850102009c0a9847f082a10dc09580691b2e380c5ac8b8f00f213640848fbf1fc62e6a095c1531a0201dc2c984151b0a1c3c3868c170efa3fd410891871706094c45c4129844e0a3a028c0811042009e06e8051018603741348027074902d63068249215d014606e8269004e0e6a01cd1b31b25009e01381ff1c1e481a013c1d5077e014410f8e0f07960924707804d228a14bc01c80ad0c062a0c7fa8fa50efa1c346c78f7f0512057421b8c6515b6346c68684e102a204ac0948355003a009c11280b4843f383c1e58a83087609d45c04051815a088c02841ff8f8a1134223824104d600e430c839105b63fec851801f00a6087c0ff42239c1e088c03440519c1e07541df8437240e14bc1248e451876180c7fa8d010efe387c297841515060eac09b84d9056e13e42d48c2f0f0a1cb43c1874108fa01421d5cc2f00ba11fc23e83ab22320f0a1e5c4371a010f0e686910718590efe707843704f234721c9c4e10a350e46124826b0c320b52154c4df0b420c12111c26b044509a606e81d5077e0aa41c883a5176e14bc5f98adf205a1dfc3be8e1f0e1a363c144839b17ca09040208567085e127c8f38be704d24692189c31306b2479a1c8c1d51c1e01a403b804d0a5e45141c8902d0efe1df4491870d09a63dfc0ae84371f6631921c8c4371a3d0e167b9832c85530efc06e8385078603741df838517e203741df838503aa0e442b0839315be0f2c136862304863eb416a803d07a6074415443cb886e2fd21c8c43717710e16707843b03aa36e41c283c1086e311c56f8390878310dc5d043bf81ba0f0490883be878703445f8435d982a0d745a443c19c1e11fc21d9107225a2e0a1dfc47f220e2fa21dcc47f22c2440c5c643ab815a2d645528fe686271ab42d98312871f1afc2f84387850227fa1b9c409097e0a4a1aecf5318090c1e8f58c2e84fb33a47a98b7c81bb07541d580dd070e0e3c1ae83b907820e9421d80ad04fa2cf45f78373077d09f621d861914be2cf4126827d060e0a5c39d43c1809a45145e043b9850222ec5f286031c750d760ea80dd070e0eac1c783b9074a10ec59e804d228a2f042978bf3205a1dfc60b835d077f0ed45f343b981ba0e1c5ed4307806a37a4183842707710afe15f80de877b3bdc38d83b988f217cc2bf857b0da63a9c266851109a10ed608680b1029e20ea1d5c0dd070e2edc88183aa876310ec59b43ab81ba0e1c1cd43a5886e2fa21cdc43b16790e4e21b8c04871f03741c38bf0816b42647538c59097e02d4075438787260e1c0ea836d015a0e6c1d583b1086e0e941c78d0d06e6098c1da85fd005e34041268adb1a36347c1dbc78f052e3d2a1dac6ad0a5e40fc3bf8e1f182e3ae21c7c38f1a010e960ea83a507350ec621b8cc8875701340ea852f005e) (ReplayFast.packedGroup 6 0x34c41798d2e855f163476091af0b1e14d42ac830309921b2477b428f84d204a2009c55f08d610b400985990736092e29484d506e9088e16d8b8882cb0bcc5c641298876009c115804d025205948ee8b83152a07540a08f3f1e7a31940ae81691a3613848d94165810a1c043868d8f0512092c11181d523760aac1a8816484970214380870d1b1e013411181d5212e46ec5c180850e021db468f8d1b0bb210d429a84b3021a133a094cd1d05560d4402685a304ca3f1c17987090e02148c386876d1b1e0a2411181d5237604a40b2cadb0f1e346a094cba3025214d40b2422b887608ac1578f51004e092c14742db8f1e14d4166424b82823ec4381877f0e02066c1dc829922060aac16e824b147a1e3a125d10317160dbc5c4423b88f608ec125818a858f02cc777844b09390abe013822b051e0aac16e82af0c463d4c2af908708d628bc24f8ef90b8e05047d8852f0d4e47b2157c02704560abc147409988f200d46f48098855f0abc5a681410a5e43342fd8fb10e061dfc38082ab05ba093401a91af186e30e41b78de9186a21547a542af85e630da147c1d51ea20a3c8c140878c32021a147c2ab05ba101c74e828f055e28f40bb42af976a3f1c381877f0e022ecc1b7813b1f362d52147c2f3171508ae21d830684331b442fa4165849a18b42c7858d0a8e15bc3349093086904a66b08b9f1ac609348d69184810f0a641178176804f10dc04383910252021c0138165043210ec5cc421999be3d4c6a78fc70e061dfc380873103aa05041b78d4d042314d480d4165810e0594108843b16e10846043816502520bcc56a873103aa0d0423590870abe127c21d81410a5e3ec451f90cd0e0e3be42fd879523e905960438165198907fe03a81fb9e8e0b9a0b2c129010e3d4c1798d0882533404043c1ff010e04a40fd81651e621c0c3bf8a7b04ae1c043868d850c021c1c3ca82f306da14a434882110a4e044435c82191bf23b9430f915b093e00c47d78c190276136427d86a70d061bac1eb840b22b908667018c448423311c6fc8d6083ff059490241fb82ca009c68f416b8d621bb20b2c0870252009c0b28f3104ae1804380870d1b0a05ac179909703aa3d4c01a8f13186d05ae17982570c0210ec1b68f310e061dfc53d86010d22149c79887090e82095c5c5846b0abe187c843842d0b1e161c25684a70026089c80f867904323c9c163810707ca3b2478191670a2e145473b4165810e04a4013816502d63d4c699416b8e62075412b828e82cb10ec5c641299992021c0138cd30c021cc408fd0b903a9038e7a88b7a810f021c0288be8810f021c21d80dd00a2479459e408783f6009c043802700a20e3c02883b10d220144071843b168e28b4843846b0abe129c2ab861f04a604a42c740e380a210ec1ae408780a22edc12c8603082a01dc02680870b26368c387870d182e1df42db821114f5021e0288bf2809f115477b402781c63404013811f01c64814157804f08fa021c0ea81650c1a16647fd80ad0032346a0b2c2db0a5e339c6b08f311c963eac38386a721d23202043cdf916122c2c0ff404f9c0607540a084d50a5a02b423e80750ba6185488783870b321fdc7fd8ea719923cc412b86250e121c0418486a70e821ccc3b687752112127c344834b099a1bb43c585f509660f942b78289010e142c21a82c102ca05ac33886c1009e089c11587fb0b1e1bdc2a782de870f380c0ea8d1d05b7335c14742af951a2a2c6118f3104ae1c2438087070e061d043ba872b0f2a1dfc30a910f05b6180c62385990032311429484d5055e07540a090e50562127c353834b0dda0f940d9838701da3e342f88071088e23d21c3c3e505120f4c8ea82c08697185488786bf0d9a142c7539152855f13540888541055d0b6e5458a8d212e40c40ea83a118890abe7648ee50966127c28584f50d7e1a9c72440e3823e038c16d83af08760aba1a0c43b172d0b6e1a58027023e038c02882db070e10ec12b83bd03aa425c7a8834117610ef634883bd08d6157c1cd801308590ef65a88a4f227e2ec21c3c6910c2a10ec1c342db823e038c29484d50e62075421d814105b6095c184849f210e2e2a16dc69116f6183416d438785b62dea071c0e306961cc40ea83870b46014421d852f02822dc45ca8265219a0d062fd8e951c9614d41a091d2870f14b403a843b02822dc47e382b1070e43321b6d09703a909ae0be8e9522d23e841b6840b07f612fc3eb411f81ba009c028826b1772299453381ff023d09ae06e8051087609ac8f28bb683f701445ed401988f207ec29a8e950d960e840ca801886db18541b640998bea17cc36885770779009e04c8027069634021d7cf531a110e1e46787008133009c1c3809906960ebc79887010e1a3dfc0ae804d01360a2430a836d1a350ebe013838701320d2c1d7869119ca339c56583bf03aa3cfc62f807f09c20066306859908f214d447c85cb00310efe565869107410ebe12f8603212e07540268cc91e621c04386876d1efe05740888ec9096610d42b787ed1a350eae76d88f8874f14e475240e384be180c84b826881330e1c013804d07560e9c1d2852909aa13fc08883af0c1a02643c880311d923b9424a84c1093e0c5c07184f509ee1a9c0988683080a3c8a04cc4d50a5204440268098875f01346738f310e020266386876d0eea))) (q (ReplayFast.packedGroup 6 0x4447f1405182f20e8a016c13d0fa100866d682b8802f111c2298f370b8d005600a802d041a003c68c800f002a00b47f29112802b00b400a86130ac2090c2c74015855e005400b800f005a09c426d8117027200b4309829904e20aac1a8822f03f9005e0078015002e01440c587010e1a00842708f631efd0086026802d04e2136c0078121004232cc07c8d5a804301340104121805a093400781210e1e1c0c0c5cfb119490486016861304e2363c14491a080a30054016827109b6003c68c802d152a014200bc02d0b32184c00a827109b60aac1a8800f002e048410b84791ff6045c09c829924363e342bd86d304763fac0c54217805a184c13884db001e085c09c829908fa3e3435f90dd045632cc63e8d5b0a560a3c0b090a484571afc007827d0e021dd421c90dd16b62da48f88baa842f003c08b4177893e454a090c017005a1664309801504e20aac1a8827d0e021c346c78289024208bc23c85f31f1a15dc36882d50b02172435d8f410c9904867bf8207001e09a465f4017805a1664309801504e2136c1558351001e05dc00b812105c61c047ed822a8243003c01685990c2609c426d8a9505560d440bb828f0e021c347bf8277009a003c0908f17018900561578f51001e005408b806a8273310c21c8b4e822f440c6194017988610e48c04015801e344409c8015028a00b430990ef01121c043868f7f1b1e05741448117002d008621c80c501f2008208bc47909c23e346c99084802f003c694804d001e03e46524015801e344410b90ef028a02242cc802d0c262a6c15583510e021c347bf8d8f02ba0a24117855f08d6421c2168015002e045c3328ef70d3245fa10bc02d001e346474e91128273003c634800f02722fb20c9c04d04c104e60168217001e344409c8e870326438c6194193801e43bc00781931949085e09c800f17da003c6888e87005a184c2cc90ef042e30cc03e847d220601ac235855f153600fc73b865f0616139a10bc00f042e3cfc65f4139805a003c15583510c2616640bb82a117da1664016861305560d440bb800f1a2204e417342a1801e2fb40078d1121de0a84179417788fa3fec0bb42f3801e30ca150c139001e437414787070f2a0bcc2af8a9b007e0a8432f42f38272085c0078d5b1d3a0312173d0ef01121c0461982e38eda1c3401686130b3211e47fd82ab06a201346c782890be63e342b7857b0da610d42598537228d08ae0908c7c842f35fc783412188723a745ad402d805a09e417340c1827a2f2a016cf5100d60304007802d17f2239c688846f149a32b40a18ad5220630f409482bf1a8d0306306859905ce01ec23788e7149a0304090814d06322a4410b80db09ca138c7fe8e07243a0b8c33290b30c99030600780c115ca0afa060d103001e30cc173846f149a003c47380c11a52003c4738d1108de29341158ca485cf00b4157420782d22472016c02d039f3d44035c00f1a3201460079112805b003c682802d001e43ac666402da2063cc4380870d03ae01ac3068599001e30cc5748ae5009a3dfc0ae805115ca2ba461980311b9e08f41738d2903b631a4763802d08a6152c0e7406ba2063cc4380870d0062043403580530c1a003c6198ae915ca32946c781650512081c69442e79e8214dc23c810d047a073c2bb84d1099e12c425f864d18b2137c0bf87e685bf003c68242bf8c1a166400cc4791ff60062157c00f17d90a3e7ed8c6884fb3f6c7d88c5284ef400c63e4269809a003c7a18a6b191909860af82bc83b33ec40ec422b8a562162016c07f016200b20e7ce670be5003e0e7800e84472dfc12d8b80801f10ec21b800f1705086608490fc84170bf40aa8ff8801f43ac00741bd837a15f20e7d211001d06ce2b3820a825b3cec6c2412b849200cc0888ecd1dae01541ff82f710dd038e2b0824921bd037616d83731d29004e13b80128133400435a81e080df00cc124811100de01460298035822222cc1d091511d91009e2a08fa68027183c3d7400f8876009c00780dd00a23a7459e400f886e10ec013800f006a3324095801301c6059410880988027003c0138035199204ac0cd80ad08fe04b45a58b7b22663ec4311827d0e0e1e54009412da2063d4c614412b825606cc0cd80ad028214bc79f812d146e2d4c9078f410a9e158c2ac864d06ae475c5b9412d9e7e09340e7812d049a0434197883b198e053c62e41cf809a066c05687010e061c343b6877f1efe40fc0ae85fb055d06ce095819b015a11fc1cc8a37169644cc23d8eef241e3d045be844d0ac61564326861905320862095c12b199e05960a0812882570e645b74129809a0afa01ac269006902665bc8f5319f100d6664800f887604a401382ab05ba08ac007825304ca098409581d5028214bc7d890cd0e021c1c2fd870d0e56363c144803501322e2a01ac2ab05ba3d4c12680351a2a46bc16983e507ea0ff40d980ed1dad04ae15582dd1d3a04ac04cca3d1dd9003e094822b051e3d4484b85fb010a1c0438691bb1b1e0a2401382ab05ba003c11181651715003e84b85fb010a1c04386903b2376363c144804d05560b7412691af05be02646979097049a14bc0a085fb00ea10540428701001e1db4385858f0b1a153c2b785b9086a169c35486ab0cea073a16fc24d212e17ec04287010e1a46ec7bf815d0eda0aac16e804d055e) (q (ReplayFast.packedGroup 6 0x4844257920f03d207d401081df1dde11342278447007e10840f4828111ae23841008dab0a9108063fe86550fc21f6c3b98dfb087e129424884b505ee23620efc5ff0402304a010c8df1202243c14383610c9623bc17c81df075a0084488420184be17fc10090491985080638387950e0201d466188c91ad507d612c825f17c107ce3568d1283d708948af41e983c234a20d0c60304b206820f0c00f1a45012612f85ff0b260a2c033873f1b46179c6c28f79208e1794107902f00920f3c18741d191963e020e5c7150319067635e8dc10ad610c20bdc105041504fe6788c0d0d4a3512075c55f210e3be433c858681b3003c5c240c5801e345a05cc00f1a6d02de0098d2c81333b84042402189e622fa00cc2df1a05005e15c8dc300fe0c1200ac4471c41004e2d18599003200542b082790c1a167c1b5801700fa07d401080b700260c2404c80b90ec61ad40f085c523de0b3a05ec535227102e6725802081331b2c03e85990a7605f43f491cf013102de23e829d049d02d625d82be8043005c2d1801506d618342cc847d1ff600640fa859f0ac2008447f8013016e1ad435886e70c9a02d42078e2b068a0cfc10085c505ce0cca05bc019002e1584009860d0b3211f401088ff1de602d440190ae816b166430685a3002a0dac00b847d00423fec205817a8043183400c856105ca168c00a836b00421ad43068599002e11f47fd80190b3e1ac4326856100261fdc06881f5053609e405a86d9016e17141998f4905cd02de36c8309016e0d2c46d88d5027e0fa40ce40b7853602e412382090ef6015c05b810701d502e623e8e5d0bd636c205ac5a3002a0dac01086b50c1a166400b847d1ff600642cf86b10c9a1fdc05a85c50666126c857807d0412015c17a40b58032005400b81f504f2158400983090c1a11f42cc80210d6208342e988e111aa239446988dd067242d41e2868f22a9008630680170b321fdc00c85611de611f42d1801506d63fec376847d00fa00840f481f304120cec861402188fa17ac3c48db0802f02f43068599002e11e405a81cb0d960bca00bc0190ac2183417281cb003209e42b0860d016a0364009801506121a9c010859922ca1b6c17985a306d605ac35a859f0d62193400b8beb010a1c1c3ca86e7060e0dc411c80c509aa0dbc09e84fb093e07aa00bc453017204bc0e88016832704dc0c942bf88f60d7215ac677057d06ce12481b2852f12bc163426d8c3e19ca121c10322b503a618e80e883ef0cc41e3418d80ee0d3a074c3270319036605a8599039600643068ef30ac2171c22382f3002a168c1b588ff1ff61b84227837103d207cc10480e901b2133a0f5c7e3020212f47e641d1836e39aa0e5c0b50032158413691bd052e006447b85610c1a090c85f826d1fe200f40e8914f0aca167c2d1801506d61ac4373864d1e9212a425e84ca82d70ca419240b5816a02f60688018816b006405a80bc8043355c5ff8d511ab20c640108088824b3a8485140bd86da006413c8367002a167c2b0860d0b460dac18381250d6a1ac40b5830906e208e419283230d9a1b6410480bd03e207a40f9881901b20dcc19d81cb06bd02f67dd82b505c620440f581f7017a0cec0e590ec864718341b3801904720c941b68279002a167c2d1836b064607c440c837322ce0d7a191c01904720db413c83670ac218348b38322864b0c9414f822e86e7193405c82f51f1e45fa1afcbbf02b640ca191cfbb0f720b8c7c68e0921d905ae092836d003200542cf85610c1a168c1b5837104721ac42cc87631b2608341af8323064a05ac22b87b90172016c17a437180321584306858e824b005400c836d060e15843068ef30dda364c90a812486df2efc0c8815b11550c1e1838d1086db00642b0801286cf0064136860d1da504f61b38145027a2f2209fc13f1a2504e668981391a210dae3488b1486cf2ff409d8c7686bb05f4762434b83aa32e21a0c3fb0816044476b40eb897a03aa18cc14517fd0c266878d0304b62faa183cd51087a2e7217bc0e909810bce47f82d485c70b8c179837d06e223ca179c8d306ce2352171c8b5115e0d9445b42b585c60ad2173c499092e132a065c4b1019505ae0b58f110dd90b8e171836b20290b8e475837711e50b563da829f0be9049653f812506d20dec47540c18182344215fc6651bc503060a280c0852f184c14b86cd1f190ae63518e4c833b067469b420d9b26416c72641a9806e0534840419f833e06a200cc01904190ad646888d306c62352157c1091fc50a8620690d8851f3c248a4401980320a3c00a9108851f00547a88d1684f7011407c4277884a028200cd103003109c639487270e421c347f7426982d214b4286421780063cf20c5c4e1239e364c5754019841a005461880151996168c34882bf003209ec13480151ea6062c00c8fe51a2e348c687821703aa050c29681691c7e1ca4393872b0e5e1c343c0809d2392120c15a80051636108c0f14269802a00647f28d028033005466580151862062c8508015024209a40ea85a30d2218342cc8019010a1c0438691c900863832134c01517d5098612a8bfc84772244637412182422faa115c02f017d085e68782551a05062e0c5820d802a34820fec0c91c52089c197418b8222168c34885410d7200d40298e0c827314a426a8e592061048612b8d02822f) (ReplayFast.packedGroup 6 0x9241a08ecd00aa162c2fc857d00520bec31e8555024902de09581f502ea008c7808593016d05d66758c2700ca33da095cc511ad233d41048d76822f055402840f38c2a005206fc28b1a4d032e113909a80a3021438287690e121ccc0188f81093e07f201ac0f3177900a60888ecd003a05ea00ac015022e006c06f80158222006c29d8015006a168c348803100a23d0435c81750d62381c01486cf07f6459a01ac731019600540fd80cb003600540078ad51f5e01445fb8af71a6e31bc5598593006a3512065c01b0472032a08dc13b042e046a065c1b70036041429d8155080a071c0bf817923160a44065812b18b2151a0dbc105002a07140db8d14838b006c29d8105002a07140078c0b04b642a41aa41c5802a04140dbc6032152071207bc00f18362a9c63d8c8918c2068464540df8a7604140a981cd080a037a00ac01501ee045e2378a4c81ef005408b80150036037e088853b005e01ec4768dbf02a631cc04580df04fd0056682801b002a03dc29d8a7714e6044401880511e8222cc25881750d62381c3268587005215e411241758d06074462c8340802b005407b801b053e14ec20281311bf206dc0ba8e00836f004c0e48257077606da0e4c13b053906de09d8c62816f04ec1234015802a09b407b40159a22096c07b8f5300360144082853b01ee004c6fc81c90d72005478781b6802b01d46fc84ff0336017420980890e021c1c3ca80b709b2232c3a584fb1afa13dc2c886a70a9e14c42e380150f4a112c8268771054e2a5c01442a780ca110214fcfaf0181091e7d78c9083933ebc14e41b79abe07246ab40f7836e006c29b811115ca03dc5fc8af9048e10144598243099e459c341916d09761adc15a8c59005204ac2ac8546848f34440a2829e81ef006c6fc81b70a6e044427f819b00ba091c1b08405054634b42e880f70bfe34aa07bca07140a245c29883370f5203dc37d830c848f06dc00d8bed1a220514123429f9a9635246e58d41082a37e461e8faf18e21364909818c848f096c6fc824704b635dc3568faf0112324438384d90f2a232c27d429d992232140328c1c848f0224380870d0e12148c5568c511b0a35a205ec45d017a390a0dbc01b0a6e0b3402881b715aa00d211cc537203506de00d8f410a6e0b3423c81111bf21b2c0db840502aa380414880cb02fe390c16a41b780363ebc0188537022213fc0cd805d0182344414181b70472217c73641b78a6e0b340888df9036e377414f831d062a085476b41b7875606dc7194239928e245442d853081970bfc065423789b21354643413d8a5204f4866420984ae01920e4cd391b0a310a00dc0310392006c70642019a9207ee0078d42809714ac26a8e9b00961e442c98f76809705a426a8e9b02861e443cc870d0eea3ddc3968f43207602742878597035e012c7eb83cd1d6907c6010801882af003c681411782ae045a05cc0b91a0907b60078bf680931d043e5870d009107161438bdd11bd065e124855b0b1d03f67588f7301fa065a070d1b103d9016e18f831d00b60c42037c249006604447668de1003e05aa010c06f00420a6a06fc1110a823c7c0e281cd07f63a8476b82f501c208da037cd2b0043037c0378021018901be06f910b01be07a403791071dea180c0ea800f18623e940bbc043214501be20980df0c0607a40378833001e40c40fd877f0b2e16543b3890f199619bc21e8f81094612843fe87d914721bf2037c0df03d2441c037860309aa0754868800f0efe1df43b38775199630c47c08269021a05da06fc02101be34620b5c4d102d6133a0e5c41303963b3a06fd1150042346406f8d2082531c3c04e40df83d2441c03780df025230ca0c9c10d206904a626a8413009a01e40948d11194a14ac0b48f430e221e7428785f7032647046344129841a329206fcc3301be04a20e8c6f507ae1baa06fc04d00ee13542098ca50a56037c7a184b30e1e387c22285a709ea127c08684cc825330cc0268ca5199a3d0c12c85510e1e305c3b385bb1f0213cc094406f80de00bc03d81c98a82044445984cf232605ae24a82f680df08e40378bec80f3072c6c2406f84be01e488381e903e201e40f4825f010a104c88380750e163afc0e4806f04be0214382876903a23332037c59315ca34b40b5806e83932fb403c910703d2097c0e481f1994a30cc45e8d208393097c03c80850e1601d420981e91d7e07c410481e904be021403a84130e163afc57287090a460a7429388df050e08041a484050b763c7c8b381c92312153c1f1882a83e301e40f881e884130a7412341f1882601d412f80850e021c2c75f820903e235ac21c8bae83e30214384852303e20a762d28025093e3b9a0f8c1d711be080448785bb04a2153c47781f1200d01e668c802180f2008414dc00f1a49091e2a0890480f3091c01081e900f2075430190d10efe305c70f852d015a0c4c3e4901d001e343c868877f1c3e003c296849f222e2b841c18c6680f307a401082470a52180c7fa877f182e387c03c800f1a1e3fd43bf8c17001e180c0ab851f04a61f242a787bd0b76349c3538405054d01e68a0835900f109e60588c8a849f003c5f54247804208e60f4800f074a2faa010c0211a5508360b4876080433e1401042098bfe164c41b8f4680431cc401042018d4e1ab434184051a21077e77b8ee48043)))) (q (q (ReplayFast.packedGroup 6 0x14d472481bf11bd047e12f80f31ce21c242918e350cb21f2c3a0800f0c063c841618229054a15ca07bc00f170a003c69280f722163c3406240f7831603440c5846b08fe004c8858039001e1a44155811f01ee35bc5918cf1181a14a4798813f0e0e17ec2af879508523be412540f7823e442c01c800f17d6332c300800f01ee1a9208fc179221600e408f828b0c02003c0d088cd19950686767870d0efa18040078bdf207e08b40ea904104da098208fc00f1862442c01c800f0c022fac0c5855f023e11ac0078ccb0c022334144828e8317442c062417f80ea104c0a08fb109aa0ac47f9870082f711fc0284179801e11fc0bac0131a4d055630c8eac81b700dc03d814d2086022c22580da8293003c665413d8cee06e2092c1530212009a088c62d22cd03ce7408084802f0f6400b40ef9d4a10a201cc03902ad03ae0a381091dbd02ae23f85fb03e100e601c80d8811b42c419a4039818a023401c40179c9a1a8400b408d88760d4405580ef01d62fac6db8253011a070c8f987bc811b02ac1a880eb01de2fac2fe814908da00ec04681311b6e094c20382371dba1e5a077c43b01d603bc7a88c0a81df3c2c69240eb88fe0204075800d03aa03cc2fe80ef001e02042038d130a5204f48668131101503be23f8081001a0754203800f01de03de2948d2281df168c007902d0efe1c0c04290bb1bb103ae39881d503863ec43838795028243342fd829b210e127c27e86a701d62a6a04fc09f014a00748f040ab815603bc2fe873103aa40fc3bf8c171c3e003c0e180f717760c4c6208379183647fc88b40f78bfa1cc40ea903f0efe305c70f800f0386436c5f583131a1e003c1bc8c6681df02ac2fe90b9015607548fe800f01ee332a055cf51053500e606e80c5007202ac088812501de003c1a882990c3208bc102878f181103be1a880ef053211f430c822f040a00fc257920f1dde1fbc6f48ea5089617cc3fb80b3093a15ec2c084bd1b763d24080c2d3107608fc0ad40ef89aa075400781c3053211f430c822f040a1fbc0778bfd1d361e443ba815502ba06140c08101234e12cc14b8ea482ab11f414c87ef0c3208bc053801d0022015c6f48f5d0bea17cc3fb844b0d7e15dc8d3850b1dee12cc0ba40ef88fa0a643f78619045e100c077818503023ab2077c2990c3208bc23e80a702aa004400f84a71dee37a412240ab818a00e408881d50386049414c83510156003c14c83510c3208bc3c78d2281573ec40a087070e561e54380877500ea003c23e84d50156439442482b1093e17ec35586a90b4e08bc3a58419082e03bc0ae80a7003a0044215842f089611342fa86bf0a1612cc33a87df02ea1e34553863682eb04bc34f83a681df135400781ad035e040428784a501de0f1425c878682ab0a6423e80a7002210ac22591b282573a949074125801e11fc0098d248223039406e41018a52429a072c351010d00e6062803901bb003c693403980720d442a0861b081a462c8b386cd0d8e03742ac80e50202041c6c0910c81bb186c20691670d8e1b342a0918b234e161c080857703bd00e67c2835101ba04440ea8039001e3d446b8403988fe004c2978045001e049413d8fb102821c0479e90cd0e1a05740af85fb1c220a241178c89007235b2092c47f0026003c60540dd9f0a01bc06e81d5008a003c86d8c0d191609ec0a08d6f1e7a00fc25784e102ba10ac8d985350315037603780451f0a003c1a881d50386436c06e827b1f6205043808f3d219a1c340ae85fb1c220a2411791fd024a0b6c64341258f1e33b490782650a9e369c2dc91b303e500e601f920f08f2138487c8de9007215fa06ed0db001e29bc5e48619024a302406e8392824b483c5368a6914de452c02584b317fa0a5c1c0411b8c3214d47258e9505b6474c20487f0822f2b847754111801e11fc62780131899041626a8f7681ef09942c985fd1dba2102079c5fd0f4d03c630f90df23a2170c18a8321081e1bd205cc5ff155a0a2c3e187431cd1014630a81f08037050c295801a8093096c12e8c1080530f441ea90f880471384575401b82d2215c82540158e62006c05c8049004603c400d81ed002a00a407880150036003c66c800f022205546a1826500a103c600d8bf9002a03c40148cda81e3044400d8d4904ca045a00ac02301e2006c21b8bf7086e33fc00a85fb1a861e9c30a8d4481e3006c68240e784b639ea05bc0c51a3101be0078c3080370124701806f018a006a03cc25f006a0212037c02300de00a403c801b002a18540078c0b14d22eec60681a117bd01e6011806f003603cc0078155020a00a403c8541080a0554700815d020a133c07388b3095200a40078cef0982046c7d780f680f331346128cef00a101be0118105003600540cd805d001e01bc7a790eb0b0a0a1c46e88a711c203c4329833d0df101be7118d1504be2ff200dc01b0093005402f886700a63d3c11e8111005e150435c81ea806b1c2402487008037006c011c61f0029006e00a85fb01e6006c6ae8d5f2206164c6008c430516019c39f854f044e162c2b785e50f8e1c0c738401b802a03cc4598541093e17ec209801b182200d4609859300462f84603806f00f213647d78bca8037440c00a80f31166127c2fd801b016e04942a780250ed63ebc014825f18f1049600a85410222133c33d805f0066) (q (ReplayFast.packedGroup 6 0x374c05b404982be0522000c0010091030600080c0843700042e84135800204d210bc0011aed08260008b2a840b000468841ff800229ca0fec00114e107ee0008a7483ef000460841f580022c920f9c001162d07be0008cc283db000457241eb80022c4a0f0c0011689077e0008bd683ab00045e541d180022cba0e6c001164d07260008530838f00045d641c5800233d20e1c0011ad106fe0008d2a837700046b941b9800233020dbc001181d06ce0008baa8363000465941ad8002357a0d3c0011ae906860008bae832700046a3418b800232b20bfc00115d105ee0008c7c82f3000463441778002323a0bac001192105b60008c8c82af00045ad41498002321209fc00118e104e60008b86823f0004571411b8002348208bc001194904560008c328207000469640f780022b9a079c0011ad5038e0008d6681bb00045d240d9800233aa063c001180d03160008d40817f000458c40ab80022da204dc0011725022e0008cf280e700045bb406f8002326a036c0011999017e0008cf6809f0004567403380022b42007c00114ed00165f680018002440c0378001001e038c002400f8066003c23f8175000900ce019860102ae11fc0008005006617ec009824d23a201546e7403380be00cc027800f08fe0014009806d010214bc09f406d80be00cc027800f08fe00140098001181a33c46a2802f112240fc6458783017e1d046aa80df2089017e02f90b9009d017e036804f001e0014000824f00be08ac03984830efa1c347bc815f18cd01ce297804e80bf013c0a48033001e14bc02f848280db013c0198149001e00140008bf7047600bc81f80bf00bf1e0c3a0805e8067013c85c8001000a3f94127401f82b200bc7da80b109c23dcc0c18fdf22b900160078d250002440c0378005003e06ec23f8001055600540e1401f82ae007c0028033013601b40078dd303aa000469181771e3101b6002801f0066026c6e981d50826003c1338d0f1a462b84036817f01e501b600787471a4e17f40ff4033803e001404d8001048200cc119800f15c201b41db8d2680db374c90c81d4803f00140078081003e11fc0368cd91a6e3a641328d4500a214d40398281201901b6002806d0136374c0ea800f217205fc691406d800208cc002800f018a376404d806d02360372039c5511caa3e72036c00f1d32332a002c001000a092423f806d002a093c03981d5001e000454181931a1d01ce0368156800b036403680ab000a01cc04d800108fe00540ea800f2206022c868877f182e031c0288c4e818f00048818f651841022e06c8001000a440c0078c4a80e7001403682bb0001001606c806d0156000402e8073018e14b40b48fa521a2003c002877f0efa1e1460b872f0ece1c343ba872d013a055c04d814904b2022a063c47f018e0002045c55121ee07940f18f8108860acc13481f7036101ce06c81e080db01b4000910300dd01b606c8001049e00bc1558233049a03dc0f080c503aa14b400780730206045403680ed0086015478d8fa5026217ec79a808b088e113413791b71aaa2bbc590804a81ef0004017824d0bfa078406281d51f4a010c03640f38c3205a42968001055608cc1268fa521a2010c3c28ecd0e5a03b4081811503620a4c1f2919881b311fc06c809b220e093c0ab800f01e630c4000847f002a0754007860311222a0c63391c11a1d03ce23f910700de11fc000801503aa003c3018891207e1dfc60b87671996154412c8f651f0216ec24f86a70596392c64540d9a1420002062ce9d0001026e062801f88fe007c009800f1a4a11fc000809b002a075406c82a90136055a06cc24f14f20002063c01503a902b61d9839c8137000410d801f049a18646cd8073235e015402981151d4e0a4c1fc82d880bf340c687828b2089007e0008f53003e013e0ea847f000200e674e8014803f037400f85fd0535007e00f852f09061dfc60b800f000236dc129846d1c7a153c8c28d24803f007c000824f212e094c0d9401f8a5e120c3bf8703001e00e400f8bde8073376484b401f9a4a3f1c5f5400181b2026c0c5801f00be00040c5801f1c1e017c80e849f0f92153c8858039001e03dc301847f015a365c0f78ed1026204e4885803901ee08dc16440019c1e03743e4854f221600e400780f70c0630c456e80011995007e00f800f17d6442c0078d17221600e407b82ab0b46383c3e4854f018e013c056c1c3221600e400780f7029209643de8d26809f013c04dc00f003e2faa027d10b0072003c07b82ab0b46013c0b68d16809f442c00780ad022e345a00fc0f3009e442c01c801f01ee097c04287030efe1c0438687090a46003c08f804501be026a08fd10b007203dc12f800f189e2a4c5478d991c6a40b40d386590d52106420b92091079007e00f80f3a21600e407b825f010a1c0c3bf800f0c0640c4691405fa21600e407b82ab0b4605ea00fc18b2422062c23d910b007203dc12f80850e0a04640078603003e013c67888cd045a0a246d885350086018c07684af09a1013e040910b00720aac07b825f0c06168c0bc401f81ee442c01c8e710e061dfc38487cb0a46097c0c586030b2603cc71a8a7b0a9e1a9c293811f0512070c0be91432292004400f842d085e11348e784a7095a1afc2f1856f0a9a161c6ed805f009d047e30188cd023d05e630a86cb1d2a) (ReplayFast.packedGroup 6 0x51c09a8cf122f23f246a2845304ae3ac40ae8098826b14fc0848173028e082c6aa81451f9e0574758835b20fd04be04880ff001e10e468f410f8122003c02281db1a6103fe048800f008a03fc0ed8b1f034d03fe07f810b963e05d207fc045163e3e6c0d380f903dd02f67d880bd0e0103f60078cbc81bb000465b40d58842035206bc439194503560008ca8819f118403240bd8eea1c3405e40c78b26099c6ce40c18002347a05ec52b09aa05a408285df1f2d02ee00782170516363c0e140aba3fa01b204dc00f1a61024e00781028123003c5c64089802a0682039c205037e099c002406981ae085a02dc1f903dd01562ff82c520b23a7a029c1ef155a06e2025c16904fe4232007c00f0e620002024c2ab05ba186475291a6801f015408b811b002606fc00780490096014c12f819c80a73cfc09f400f8236045c0258141009a01a4007404b801e0004029804a80ab003c000805388ca09a2024c001001e014c08b805b0002003c0298013012a01cc02481bf0102056c0298135100e0814009847904ce1ab445788c3050a024402a4049801e016c039800100a6024c04480490002014c15582dd0a321c3c29a86cb0c36100c16686f10d6e02f426b8289200a0372049c00f00e6000404a8ef10123112c2268855031d022600080531e7e05e2039c05b001e00040398053023501ce026814100d313841a98f3c80b70004007804b00a7119430e82e0809700047c28004801f00048608117001e012c02d804b03ea004c0dd81cd001e0004257803f016205047d887090eae014c0ae8069040a1ab4133920f0ab2158c2a7917f23ae0d340d1838880d302c40a790d320fe033c045839704ca22ba029c00f0096014c0d98ee11f61014e02580130376003c000814100a6016e0b68f3f01c5014e257871b0a9e0ed410291d70a4e406a025c00f009609ec09c404b801e012c0b480530e0209f2029c70d2396042a025c0011de2112c257871b021a003c01f8013012a02c41da80fd019a081409881c11b9e010c7a1870f0e06022413381be801f00047c280130ba6077c0db81f703f607f40b484d50a56003c0ea824f00a60784022908d057a1c443ce804b2121014e0ef800f049e075402e852b09aa05a400084211afe09c489180c70f2206bc390911721160cdc815865b0006035481b400f83fe003c00981f703be0004257803f0162014c0f0908d22961c3c2598e1f04723a6c1028357029e033c17f864d0ab210ba029c01303ee00041da82051d36387c06340018c2a0002015ce190029000611b8000803f03fc0878f4905263aea000d173016e007c040802700020054029853708e23ebc27f81090336024406080830e121d5c0158dcb00b60a1c40888af11b601a469a81c911a61b2c3d1891f11c9016e6e5820509fe075c3658e951c960f94353838d0712094448389130eb60722000c05309fe009c00f808108e2000402d828719aa204403485350d96392c07088e511c2370446982ad11ad016e23c80950a6a1b2c74a8e4b22da0e5405d8073031d000604081d700b608140a280830e121d5c74a8e4b07ca1a9c049800104ce0802049c38d04a2094a02dc59f21d600f47a080950a6a1b2c74a8e4b059a065402d86b280a707c4013c0b7214200a200fc01f1c32007c01380b7002a00a66eb8138804f007c084800502a6009a00fd173016e014c1378053034a0984014801f00ba026c0498e4b1d2a1854323917c813702540589043089a04ba014c27508f2025401486cb1d2a18543e98a4700e71174179402984ea00a200fc25d08f2104c00f824900e605dc0e181c704122ca40dc804d047e164429a8e950486185447f828080e7007c12482830156026c06e807302ae29ac026855104b21c3c7a6872f0012078c7258615044e45f2141c10d012a024c29a91590505024e01b809502b2392c74a83a907ee024c225818e8493025409c810d04920cbc81a83010507392c74a86bd0fa6137c523401f8272053404a8a91021a00a40bf801e805300a474a418f8a36063c5234281821a00c462c8ed722ea151a0d2c1a522e60a02130c05304ba001211dd173022d014e02981a5a2e6375a064c4131d7d014e11b823b04c208ec0298b3d179e2fbc064810d0a562f046fb8d7f0f220bac88b40c997e22fbc06481a502d233fc74d87910e1a3dfc5fb40c98162043401890fd029e032424f8bef02d22f6c7c087651f2a2faa029c23b167a0aac1768052847708ec140d0a10271031e0b4870f1efe031a13fc52b0f4109be242801284d3185c170426188d2367a12ec6170919096e19584d0849b0fa43568388824f3c74174812684830aac00a8138841b097c6994029806e02c4014814d1d2106965f7820d17cd06760d28178825f138423c86cb0c2a23e43da8e0920ce04ba085cf7f02910156185819c80a7093430e824108ea428c8548d9f00aa014c085844d236d093630e824d232a0d1c8dc425385062382127c13702820752125c62b0919091e0c5828b08c23152122c4e11b6a43e211fc2b70e1e3e8a11ec5511f02098c89e40218bf600820cfc59321550676020819c81a7034c0cf423b80260142010c2ab004102d626e80b481d30c54074423989c614e211bc611002508ce12f81be84571bcc1f786f4827704ec04442299d9e04e203ccb91175229245228078844b))) (q (q (ReplayFast.packedGroup 6 0xb61458ecf1ef23cb40ab8015040d006e00c809311ce081400d84ff0516003c04a870f0e4205e40b7802d0152045c473803702a604246dc8f2305460664463400389b2164c11f818d00061c948e1405d9d3604143c840538126003c5568053003600bc0dd4055802a024c55687bb0e1a08a2026c09307be0902021c093039604e201ec03d000e002e0058f4c806b18b41bf402b89c200c403d802b012a054454e817f006e3e147da80b11ee602dc0c18fdd023600d421c82130272043476b402f837e00c4473802b008601b40498031023600bc09c8f0d241500be08d8205022e11bc00780951fca00bc00c821b011e09541f48d850e261d0429a82c1044e03c2021cdb9006100f60af82b7025100d6058814f1fba0e12015c0011c320014012c0251c32006429b840d1f2100a6131917a804b3864155802b005200947c18025115200c60008004804b386405b402197d238e405b40018042000401e8485000204e40108dd71ea202da010c0310086009401080350002097c0328078808700d401280450d1a00c601080310031009601881be804300040128139006a010c2c980010042013461f8b54809b45e401a80430b260084026800118a62acc5b2404d80023e0c01e4021800245e4026802100a901360a08b6080430134000803d1e7a0574010405580022e12021c001007a010c0ae80551f5e2db40a091c71e790156000805480870004021805596ba00040e3917916da3cfc5d440438002071c010803c804b00940df9179004a015421c804304fa1c043868c891ece32ea02acb1f1a3a00960128001007a00d403b8faf00aa0174380817909b23acc08d405d9fb605e202ad179004b00d42c98025163e010c02a8ca1187e319202ac0350b262acc21c8c668087000401e8b1f0a6611cc80b815d1f9e050406b8ca0804b00d42c98045000200f4040811701ee047c0a08fb1187e3f3c38487010e0a05e40ae816302ce1d5c386811909c243e470891b3069a0a341028073004a1ab41c4838b07ce034c3a480630e6a07742b44035812600c6000824b007900961338a81018d008627091b30061000685090eb0042108400080251c1a010c01a80d901e6031433f8f30806b00ac0128021003210840008103025a05040674025a1d600ac0128021090a00d402a805d0e021c347bf8d0702d2327202ec0830282327202ac42100020154387870303b101567bf8d851a6205a46544035884200040408ccb02420214380870d006a35bc6a28cbd01be3e5a01ac08102420214380870d1a063de465181691a4500c62398533048900968b980250062006404287010e1a019405d81eb03e600d2018c233003100960108421000201740128e1901110096010802500621084000820c8063008421080011a15009601080d5004a043401084210002021438487010eae1c34018805500e22cd46b78d791a9a2ccc67d8f3f1efe428c649815d003a43f41808cb11a2609341a6862b032e45fa038c0210842000401280850e021c3403f8d4519e2428c02180711916057c0454071804a0084210800100fe33c485180431a8a015404287010e1a01c40ae808b81be025a03fc02108420004012805519a6008404287010e1a3dfc0ae8f3f084200046358071821a14cc23990fd04890156875805e80630214380870d0842000445e8f9701be3512012c021004a154421080011a650096086803100421084000805500e20214012848f0e121c0424f88610e66079c17780cd016245bc0ba407181aa008202ac227207100860108b1f1a0200840388dcf0086024403f805d1b461c3c3898703182e1d043e5808b00aa121468e405585161cfc12f85ff1f8e38d40cf820f208e08c48288054811701fc68d4071804201c468e86210042119c03f82e11a3501c611380910e7e3402010c0b7012201fc1088193021a030c7a88071011600840654091801e026c00a81ad03de3834018810d095e03cc00e80710e36033479f81c1076a042a03fc07f016e043401884ff1de212bc217846b00e216140f8407f801e386404c807f0121026605e8e19013102f604d904b0a321c3a04dcb1f0181026658f8ca081232c7c655407f963e02f469f403da2e607a401e89c102f100f60f4807f04f60244102811700fe09ec01e81451f9e057404187010e1a3b3c04c81471f9e057408482a0813303ac0c5409180fe09ec01e8091048e052c157409180fe024413d811681233e6c112407f82722e145c4807f02ca2d8203fc07f171600f48bc804d0d1a2dfa03fc07f0e1e1c0c0489179010a09b4111409180fe1c3c3818fb116c101fe5c4807f009a3d0c5b0407f807a3614026853f22f23f242298f7f1e2e05747638b56807b03fc048800f007a06b421c80f2807b003c0878c6b0122003c07f810f0136026406e803d00fe042429f80e70106051407c8dd31f8e39c466f40f999fa345479884011a9d039e380870d1d5605740a38e6280ff011407c8ca8807b024400780ff021e026c04c80dd008a03e46548219007a021404180e7028a374c67f403d8162051c08483010a7e00f403f87010e1a3aac0ae8eb10d72049c0e9816a81bb011407c84d501ba3594641810901fa33a401e82191c0a354c24f814510c503f60a38fc70e021c34755815d1cc502660488045013603e4087800f025e322c13c80fd0a7e) (ReplayFast.packedGroup 6 0x374c0018593001205ec837800d8e0204ea004c731000d0006003800103d1001e11d9173000e000c0bc4007a2e6001c0098042800f45cc0df802b22e600bc036800b0266020c380871f000e0474811800901520584384873322e6099400780b7005200fc257847d22e60aac1a886191dde483c011844d0a9e079417780cd001a007a003d173002a004405b80290532186c0039173002a00fc25781cd08fa0aac1a8800b0102000c0068de9241e04ac751801f0afe160405984d10dc20402017c02b002a45cc01780110063484405b40118022038a017c00b22e600bc05b84af0266020c383879500623a6c102403180821c1c39587010e3e0bf42958924805f45cc016c0110235003e014800b2206003c04187070e561c2439982ab04ca154478081e5091e1984030875d035500ae8b98042802b1864014802d0029005e15580e4801745cc3168005024a00a401b8029002e008c15583510006440c00782991c623abc051800b00ae0cb46de83e305b217c42c087c91ba9005e0218029002b008c1558351043900360148de90fed002e18b8f5a800f00a423e86c70b4217d2001c0150006046c0149103039d000e01480150c5a000c011801705560d44005847b030e138429a8f9f0a4a3eac364800720fa12ec6c0805b006a003407980111f7202da008c029220610e4007400b802a000c08b800b002e0054002400b802a07a47d887070f2a0504015800b002a18b40018e9b2116081435392170d7e1b3400a8fb10e0e1e5474d8205163a127c3808775004600a429584d5053211f415583510a1e0574053801100b23d24888402b8052002c23e82990fde0054316800300460aac1a880172206003c0fb81b90376070c03a8fb1163a135420a80470e02127c3b6874b0b221fdc751856f0af610e421a802b016e12cc18b82390091002e00a8003006a00a400a8003002e002c006811680170054081400380520aac1a8800102e2000c043800b07ba027a015c0291d1a03ea00bc62d002d008e01480bf22c20d0c0e840178c86005c6db8635007646bc1689130802f00a41558351005e00c400b82991c6208bc0c2803c802f00a46cb8015002e02fc8b081d0802f00a4018802f002e14d432182ab06a236ec76a8023052a36042c7917d136a3b2a011c029005e0aac1a882d91b02061401580a4802f190c1558351004600bc0188dbb0de61bd43498017008a0f747e290f2808b00a414c86cd02a900ee0148d97002a0aac1a8803b08da3d74021847d01e9010e01480378206458408d403580d200a2018c029005603a2017c0350057111c8214017805247bc55880e0802b00a4318853d002a00a400b82f108ee00d4017803101d218c429e802300564802011c6390c82462c5988508802f005c011402b805214f423b86310916113422582f1006a00bc01880e91d5e0a647fd801d065a36ec90182d7015a00da011c029005614f431882f108ee00d4000818723de435c3ac852500460294091839f0022480c09e403d9b76055201bc2d905ae08d414240358052015c0c080a0806300a423b8295030a0292017c6290051005e00b8028805b1874246402b80fa00a2011c1870a4a364c011400fa2e604e2000d1730002003c1a882ab063600ac0be847b079206d2007c03502fa14ec8a1847b005e003c018802c801f02d40be853b228611ec03e84d1006e03bc26f800f1df500de08980b502fa14ec8a1847b0896473c82686c9020e03ec75282150442162a01ac17d0a76450c23d902702fa14ec18186cf2286041c02c8fa8806314ec23d90cb0062121c2e540318a7605f48a1901108f6087a017c4c3204d00ae015826a805b441c05b402b85e207b200bc46908ee061c8f78ab1002e0292014d173000100860108138804b1b2c0284021a206000200dc1bf0a46366408140018002045200ac47708d2122a007c4df0d360c12000d1730001002e2a0862d081a08aa000c0010061000e2068110800300040928002800f14d401a40038002000c892820480070054049807706c2000c0a188250372164c005806f000e080c0d840078d5a08f427580068017000c0988ee90001000e0018116800f104c3a680288007024c005800302f2001c00580370162024c2c9805d0d5a07a41b0800105560d4403d8093001e025428384e10312060c4328f371c9a364c3208645134602344b085e1037a265a005c015037d001e0a68179002a024c0df80038006001c0058002802b00dc00082ab06a202542d1846f11ce09cc7f2851d040a06a40988139008a045c0bf8179005e13640af8f671e9a06440f48271057a1c3c05480090a56452c70f872f035e12cc313836506d20d8c00a89a909fa079435a849f0a9e3c9200ac179022e13642d1809300ee02540af8f670e2a01b4313802f01a206440f480b7134e012c2ea80c88003024c00c828b0002006c00a8fb502ba02743878c17155a00ac1024015802a025406d8000802b006c00a820500020064026821900d9006e0008643037d000600d802f000207a200dc001003600940f4401b812600642c9828b022e00f40bc40158032024c02a80b9022d00060bc801b01260064016870f182e1c5426a84ff0516003c04a816f00020644029820502b20a8c48d884f026e06340dc40018036006426a8f85002a00040df80430041006e04980190036)) (q (ReplayFast.packedGroup 3 0xc00880070066013c2578f511dde483c0e28447089611342a780670002017a003c00f0042011c001822d1ea23cc4382811900c603b438487330e82095c01f8eef095e483c223854f03ce0bbc066801d015e02c4003800b05120b041f28e950035000600680010a6a00242bf825b1d29004e01680b6802300b4018400f8e6200e4035400180020092006c00100a1002e13b80288013028c01440079b6200a2001c0190003001c8bc8029000e005c00080271ea206fa000c001082a046a000c001000e02ac112400180160004001826500120524079859321f60032004c0071ba600040048731035900260058265000e) (ReplayFast.packedGroup 0 0x8b9811b00263e1400280212416))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24287 : (runProg 6 (evenMask 217) (s24287,get4 s24287 0) p24287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h39 h46 h52 h72 h74 h85 h99 h108 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s24287 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3894 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z931,Z5508,Z931,Z931⟩,⟨Z1646,Z6993,Z1646,Z1646⟩,Z2869⟩,⟨⟨Z247,Z4456,Z247,Z247⟩,⟨(R Z1144 u85 85),Z6106,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u36 Z2028 36),Z7359,(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u108 Z598 108),(R (R Z4872 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u74 Z1353 74),(R Z6498 u99 99),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2388,(R (R Z7568 u21 21) u85 85),Z2388,Z2388⟩,Z3372⟩,⟨⟨Z761,Z5173,Z761,Z761⟩,⟨Z1516,(R (R Z6807 u21 21) u85 85),Z1516,Z1516⟩,(R u116 Z2677 116),Z3692⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4006 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z5816,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,(R (R Z7082 u21 21) u85 85),Z1712,Z1712⟩,(R u116 Z2897 116)⟩,⟨⟨(R Z348 u72 72),(R Z4724 u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1196 u85 85),Z6250,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u46 Z2122 46),(R (R Z7413 u21 21) u85 85),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u121 Z3149 121)⟩,⟨⟨Z648,Z5066,Z648,Z648⟩,⟨(R u91 Z1387 91),(R Z6595 u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2432,(R (R (R Z7597 u21 21) u85 85) u99 99),Z2432,Z2432⟩,Z3443⟩,⟨⟨Z784,(R Z5191 u124 124),Z784,Z784⟩,⟨Z1537,Z6845,Z1537,Z1537⟩,(R u101 Z2740 101),Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4042 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,Z5986,Z1027,Z1027⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z7119 u99 99),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u74 Z499 74),(R (R (R Z4765 u8 8) u72 72) u124 124),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1222 u8 8),Z6340,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2222 u99 99),Z7465,(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u46 Z686 46),Z5088,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1422 91),Z6721,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u128 (R u108 Z2480 108) 128),(R Z7652 u99 99),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3550⟩,⟨⟨Z822,Z5328,Z822,Z822⟩,⟨(R u27 Z1558 27),(R (R Z6919 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2796,Z3816⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4301 u124 124),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1112,Z6054,Z1112,Z1112⟩,⟨(R u101 Z1903 101),(R Z7311 u99 99),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4810 u8 8) u72 72) u124 124),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),Z7512,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 Z3300 128)⟩,⟨⟨Z728,Z5113,Z728,Z728⟩,⟨Z1500,(R (R Z6780 u21 21) u85 85),Z1500,Z1500⟩,⟨(R u116 Z2580 116),Z7760,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3619⟩,⟨⟨(R Z904 u2 2),Z5371,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u91 Z1597 91),Z6951,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2824,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3980 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R Z5584 u124 124),Z935,Z935⟩,⟨(R u128 Z1650 128),(R Z7004 u99 99),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z4512,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1148,Z6126,Z1148,Z1148⟩,⟨(R (R Z2060 u72 72) u100 100),(R Z7367 u99 99),(R (R Z2060 u72 72) u100 100),(R (R Z2060 u72 72) u100 100)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R (R Z4887 u8 8) u72 72),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1365 27),Z6550,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2401,(R (R Z7575 u21 21) u85 85),Z2401,Z2401⟩,Z3378⟩,⟨⟨Z766,Z5177,Z766,Z766⟩,⟨Z1524,(R (R Z6813 u21 21) u85 85),Z1524,Z1524⟩,(R (R u116 Z2695 116) u124 124),Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4020 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,Z5871,Z995,Z995⟩,⟨(R Z1759 u100 100),Z7092,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2901⟩,⟨⟨Z406,(R (R Z4737 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1200 u85 85),(R Z6258 u99 99),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z7421 u21 21) u85 85),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u46 Z3166 46)⟩,⟨⟨Z666,Z5071,Z666,Z666⟩,⟨(R u91 Z1391 91),Z6618,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2437 46),(R (R Z7607 u21 21) u85 85),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3470⟩,⟨⟨Z796,Z5220,Z796,Z796⟩,⟨Z1541,(R Z6853 u99 99),Z1541,Z1541⟩,Z2762,Z3764⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4175,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1031 116),(R Z5995 u99 99),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1890 101),Z7135,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z507 74),(R (R Z4785 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1228,Z6362,Z1228,Z1228⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R Z7491 u21 21) u85 85),(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,(R u128 Z3240 128)⟩,⟨⟨Z699,Z5096,Z699,Z699⟩,⟨(R u91 Z1428 91),Z6729,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2523 121),Z7664,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3572⟩,⟨⟨(R Z827 u72 72),Z5340,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1565 27),(R Z6923 u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2801,Z3823⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4314,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1132,(R Z6065 u99 99),Z1132,Z1132⟩,⟨(R u101 Z1935 101),(R (R Z7324 u21 21) u85 85),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4822 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6420 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2332 46),Z7529,(R u46 Z2332 46),(R u46 Z2332 46)⟩,(R u128 Z3310 128)⟩,⟨⟨Z733,Z5132,Z733,Z733⟩,⟨Z1504,Z6785,Z1504,Z1504⟩,⟨Z2586,(R Z7773 u99 99),Z2586,Z2586⟩,Z3635⟩,⟨⟨Z910,Z5389,Z910,Z910⟩,⟨Z1620,(R (R Z6961 u21 21) u85 85),Z1620,Z1620⟩,Z2839,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3990 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z5700,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1659,Z7013,Z1659,Z1659⟩,Z2888⟩,⟨⟨(R Z297 u72 72),Z4616,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1180,(R Z6134 u99 99),Z1180,Z1180⟩,⟨Z2064,Z7375,Z2064,Z2064⟩,(R u57 Z3123 57)⟩,⟨⟨(R u108 Z609 108),(R (R Z4899 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1378 91),Z6564,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2414,(R (R Z7580 u21 21) u85 85),Z2414,Z2414⟩,Z3386⟩,⟨⟨Z772,Z5181,Z772,Z772⟩,⟨Z1528,(R Z6820 u99 99),Z1528,Z1528⟩,Z2700,Z3742⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4032 u8 8) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1013 u52 52),Z5966,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1763,(R (R (R Z7098 u21 21) u85 85) u99 99),Z1763,Z1763⟩,(R u128 Z2905 128)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4754 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1205,Z6286,Z1205,Z1205⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7442,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u128 Z3186 128)⟩,⟨⟨Z671,Z5077,Z671,Z671⟩,⟨(R u27 Z1397 27),Z6678,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z7625 u21 21) u85 85),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3491⟩,⟨⟨(R Z802 u8 8),Z5305,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1545,Z6875,Z1545,Z1545⟩,Z2771,Z3780⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4248,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,Z6022,Z1036,Z1036⟩,⟨(R u101 Z1894 101),Z7149,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z511 74),(R (R Z4800 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1238,Z6372,Z1238,Z1238⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R Z7498 u21 21) u85 85),(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,Z3251⟩,⟨⟨Z705,Z5100,Z705,Z705⟩,⟨Z1470,Z6745,Z1470,Z1470⟩,⟨Z2560,(R Z7688 u99 99),Z2560,Z2560⟩,Z3591⟩,⟨⟨(R u65 Z859 65),Z5350,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z6934,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2805,Z3830⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z4348,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1136,Z6069,Z1136,Z1136⟩,⟨(R Z1957 u110 110),Z7335,(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R (R Z4836 u8 8) u72 72),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1329,(R (R Z6442 u21 21) u85 85),Z1329,Z1329⟩,⟨(R u46 Z2345 46),(R Z7537 u99 99),(R u46 Z2345 46),(R u46 Z2345 46)⟩,(R u128 Z3314 128)⟩,⟨⟨Z752,Z5137,Z752,Z752⟩,⟨Z1508,Z6794,Z1508,Z1508⟩,⟨(R Z2616 u52 52),(R Z7794 u99 99),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3654⟩,⟨⟨Z920,(R Z5416 u124 124),Z920,Z920⟩,⟨(R Z1631 u64 64),(R (R Z6968 u21 21) u85 85),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2854,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3998 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),(R Z5811 u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7058,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u116 Z2892 116)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4684 u124 124),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1184,Z6158,Z1184,Z1184⟩,⟨(R u121 Z2102 121),(R Z7402 u99 99),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3138 121)⟩,⟨⟨Z621,Z5058,Z621,Z621⟩,⟨(R u91 Z1382 91),(R Z6572 u99 99),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,(R (R Z7589 u21 21) u85 85),Z2427,Z2427⟩,Z3433⟩,⟨⟨Z776,(R Z5187 u124 124),Z776,Z776⟩,⟨Z1532,Z6827,Z1532,Z1532⟩,(R u101 Z2729 101),Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4036 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1019 116),(R (R Z5977 u21 21) u85 85),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u36 Z1822 36),(R (R Z7105 u21 21) u85 85),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4759 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,Z6304,Z1212,Z1212⟩,⟨(R Z2194 u44 44),(R Z7453 u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 Z3199 128)⟩,⟨⟨Z679,Z5084,Z679,Z679⟩,⟨(R u27 Z1401 27),Z6716,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u128 Z2469 128),Z7644,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3512⟩,⟨⟨Z809,Z5316,Z809,Z809⟩,⟨Z1551,Z6891,Z1551,Z1551⟩,(R Z2778 u38 38),Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4269,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,Z6046,Z1108,Z1108⟩,⟨(R u101 Z1898 101),Z7299,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z541 91),(R (R Z4805 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1252 u72 72),(R (R Z6410 u21 21) u85 85),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z7503 u99 99),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u74 Z714 74),Z5108,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1494 u85 85),Z6769,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u116 Z2570 116),(R Z7736 u99 99),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3613⟩,⟨⟨Z894,(R Z5360 u124 124),Z894,Z894⟩,⟨(R u91 Z1590 91),Z6944,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2813,Z3858⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4364,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1140,Z6082,Z1140,Z1140⟩,⟨(R u101 Z1998 101),Z7350,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R (R (R Z4856 u8 8) u72 72) u124 124),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u74 Z1345 74),Z6464,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7558,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3337⟩,⟨⟨Z757,(R Z5162 u124 124),Z757,Z757⟩,⟨Z1512,Z6801,Z1512,Z1512⟩,⟨(R u116 Z2624 116),Z7846,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3668⟩,⟨⟨Z924,Z5476,Z924,Z924⟩,⟨(R u128 Z1641 128),Z6974,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2858,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3974 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,Z5530,Z932,Z932⟩,⟨(R u128 Z1647 128),Z6998,(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2875⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R Z4460 u124 124),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R Z1145 u85 85),Z6110,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z7360,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u108 Z600 108),(R (R Z4874 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1355,Z6526,Z1355,Z1355⟩,⟨Z2389,(R (R (R Z7569 u21 21) u85 85) u99 99),Z2389,Z2389⟩,Z3373⟩,⟨⟨Z763,Z5174,Z763,Z763⟩,⟨Z1518,(R (R Z6808 u21 21) u85 85),Z1518,Z1518⟩,(R u116 Z2680 116),Z3694⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4008 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),(R Z5866 u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1726 36),Z7085,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u116 Z2898 116)⟩,⟨⟨(R Z349 u72 72),Z4730,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1197 u85 85),Z6254,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u46 Z2134 46),(R (R (R Z7414 u21 21) u85 85) u99 99),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u121 Z3150 121)⟩,⟨⟨Z650,Z5067,Z650,Z650⟩,⟨(R u91 Z1388 91),(R Z6596 u99 99),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2433,(R (R (R Z7600 u21 21) u85 85) u99 99),Z2433,Z2433⟩,Z3446⟩,⟨⟨Z787,Z5192,Z787,Z787⟩,⟨Z1538,Z6846,Z1538,Z1538⟩,Z2753,Z3758⟩⟩,⟨⟨⟨Z88,(R (R Z4044 u8 8) u72 72),Z88,Z88⟩,⟨(R u116 Z1028 116),Z5990,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1885 37),Z7129,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u74 Z501 74),(R (R Z4766 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1224 u8 8),(R (R Z6350 u21 21) u85 85),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2253 108),Z7466,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u46 Z687 46),Z5090,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1423 91),(R Z6722 u99 99),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2490 57),(R Z7657 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3551⟩,⟨⟨(R Z824 u72 72),Z5329,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1559 27),Z6920,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2797,Z3817⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z4303 u124 124),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1113,Z6058,Z1113,Z1113⟩,⟨(R u101 Z1904 101),Z7312,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4811 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6417 u21 21) u85 85),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2320 101),Z7519,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 Z3304 128)⟩,⟨⟨Z729,Z5114,Z729,Z729⟩,⟨Z1501,Z6781,Z1501,Z1501⟩,⟨(R u116 Z2581 116),Z7761,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3620⟩,⟨⟨(R Z906 u2 2),Z5372,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u91 Z1598 91),Z6956,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2827 u39 39),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3982 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z936,Z5586,Z936,Z936⟩,⟨(R u128 Z1651 128),(R Z7006 u99 99),(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z294 u72 72),Z4532,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1158,Z6130,Z1158,Z1158⟩,⟨(R Z2061 u72 72),(R Z7368 u99 99),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z605 74),(R (R Z4892 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1371 27),Z6552,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2403 u39 39),(R (R Z7576 u21 21) u85 85),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3380⟩,⟨⟨Z768,Z5178,Z768,Z768⟩,⟨Z1525,(R (R Z6815 u21 21) u85 85),Z1525,Z1525⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124),Z3716⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4022 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,Z5954,Z1000,Z1000⟩,⟨(R Z1760 u100 100),(R (R Z7095 u21 21) u85 85),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u1 Z417 1),(R (R Z4751 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1201,Z6262,Z1201,Z1201⟩,⟨(R u74 Z2152 74),Z7424,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u46 Z3175 46)⟩,⟨⟨Z668,Z5073,Z668,Z668⟩,⟨(R u91 Z1392 91),Z6620,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2439 46),(R (R Z7609 u21 21) u85 85),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3472⟩,⟨⟨(R Z798 u8 8),Z5233,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1542,Z6858,Z1542,Z1542⟩,Z2764,Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4180 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1033 116),Z6012,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1891 101),(R Z7140 u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 Z508 74),(R (R Z4788 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1229,Z6364,Z1229,Z1229⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R (R Z7492 u21 21) u85 85) u99 99),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R u128 Z3245 128)⟩,⟨⟨Z700,Z5097,Z700,Z700⟩,⟨(R Z1446 u124 124),Z6734,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u121 Z2529 121),Z7665,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3575⟩,⟨⟨(R Z828 u72 72),Z5341,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1566 27),Z6924,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2802,Z3824⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z4320,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1133,(R Z6066 u99 99),Z1133,Z1133⟩,⟨(R u101 Z1937 101),(R (R Z7330 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z560,(R (R Z4826 u8 8) u72 72),Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6430 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2336 46),(R Z7531 u99 99),(R u46 Z2336 46),(R u46 Z2336 46)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z734,Z5134,Z734,Z734⟩,⟨Z1505,Z6788,Z1505,Z1505⟩,⟨Z2587,(R Z7774 u99 99),Z2587,Z2587⟩,Z3641⟩,⟨⟨Z911,(R Z5400 u124 124),Z911,Z911⟩,⟨(R Z1628 u64 64),(R (R (R Z6962 u21 21) u85 85) u99 99),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2841,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3992 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z964 91),Z5703,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7014,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2889⟩,⟨⟨Z298,Z4644,Z298,Z298⟩,⟨Z1181,(R Z6135 u99 99),Z1181,Z1181⟩,⟨(R u57 Z2067 57),Z7390,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z610 108),(R (R (R Z4902 u8 8) u72 72) u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1379 91),(R Z6569 u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,(R (R Z7583 u21 21) u85 85),Z2418,Z2418⟩,Z3388⟩,⟨⟨Z773,Z5182,Z773,Z773⟩,⟨Z1529,Z6821,Z1529,Z1529⟩,(R u37 Z2703 37),Z3743⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4033 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1014 u52 52),Z5970,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u36 Z1773 36),(R (R Z7099 u21 21) u85 85),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4755 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1206,Z6294,Z1206,Z1206⟩,⟨Z2170,Z7445,Z2170,Z2170⟩,(R u128 Z3188 128)⟩,⟨⟨Z673,Z5079,Z673,Z673⟩,⟨(R u27 Z1398 27),Z6682,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2466 108),(R (R Z7630 u21 21) u85 85),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3495⟩,⟨⟨(R Z803 u8 8),Z5308,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1546,Z6876,Z1546,Z1546⟩,(R Z2774 u38 38),Z3784⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4254,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z6030,Z1095,Z1095⟩,⟨(R u101 Z1895 101),(R (R Z7294 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4801 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1249,Z6394,Z1249,Z1249⟩,⟨Z2276,(R (R Z7499 u21 21) u85 85),Z2276,Z2276⟩,Z3257⟩,⟨⟨(R u74 Z708 74),Z5101,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1473 u21 21),Z6765,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2563 u52 52),Z7695,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3593⟩,⟨⟨(R u65 Z866 65),Z5352,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z6935,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2806,Z3833⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z4354,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1137,Z6070,Z1137,Z1137⟩,⟨(R u101 Z1986 101),Z7338,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z4838 u8 8) u72 72),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1330 u10 10),Z6454,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u46 Z2348 46),Z7541,(R u46 Z2348 46),(R u46 Z2348 46)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z753,Z5158,Z753,Z753⟩,⟨Z1509,Z6795,Z1509,Z1509⟩,⟨(R Z2618 u52 52),Z7809,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3656⟩,⟨⟨Z921,Z5417,Z921,Z921⟩,⟨(R Z1632 u64 64),(R (R Z6969 u21 21) u85 85),(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2855,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4000 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z973 91),Z5812,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7059 u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u128 Z2894 128)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4688,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1193,Z6238,Z1193,Z1193⟩,⟨(R u121 Z2109 121),Z7403,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3142 121)⟩,⟨⟨Z640,Z5059,Z640,Z640⟩,⟨(R u91 Z1383 91),(R Z6582 u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2429,(R (R Z7592 u21 21) u85 85),Z2429,Z2429⟩,Z3437⟩,⟨⟨Z777,Z5188,Z777,Z777⟩,⟨Z1534,Z6829,Z1534,Z1534⟩,(R u101 Z2732 101),Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4038 u8 8) u72 72) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1022 116),(R (R Z5978 u21 21) u85 85),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u36 Z1825 36),Z7108,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u74 Z488 74),(R (R Z4761 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1214,(R Z6314 u99 99),Z1214,Z1214⟩,⟨(R u108 Z2197 108),(R Z7458 u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3202⟩,⟨⟨(R u46 Z680 46),(R Z5085 u124 124),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1403 27),Z6717,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u128 Z2471 128),Z7647,(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3536⟩,⟨⟨Z813,Z5318,Z813,Z813⟩,⟨Z1552,(R Z6892 u99 99),Z1552,Z1552⟩,(R Z2779 u38 38),Z3810⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4271,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1109,Z6048,Z1109,Z1109⟩,⟨(R u101 Z1899 101),Z7304,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z544 91),(R (R Z4806 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1253 u72 72),(R (R Z6412 u21 21) u85 85),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2291 37),Z7504,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z721 u110 110),Z5109,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1495 u85 85),Z6771,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u116 Z2571 116),Z7743,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3614⟩,⟨⟨Z896,Z5361,Z896,Z896⟩,⟨(R u91 Z1591 91),(R (R Z6946 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2815,Z3859⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4406,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1141,Z6090,Z1141,Z1141⟩,⟨(R u101 Z1999 101),(R Z7353 u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z592 74),(R (R Z4857 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u74 Z1347 74),Z6484,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z7559,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3339⟩,⟨⟨Z758,Z5163,Z758,Z758⟩,⟨Z1513,Z6803,Z1513,Z1513⟩,(R u116 Z2627 116),Z3670⟩,⟨⟨Z927,(R Z5478 u124 124),Z927,Z927⟩,⟨(R u128 Z1642 128),Z6979,(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2859,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3976 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z933,Z5538,Z933,Z933⟩,⟨(R u128 Z1648 128),Z6999,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z4506,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R Z1146 u85 85),Z6114,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2058 u100 100),(R Z7362 u99 99),(R Z2058 u100 100),(R Z2058 u100 100)⟩,Z3105⟩,⟨⟨(R u74 Z602 74),(R (R Z4885 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1363 27),(R Z6534 u99 99),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2392,(R (R Z7570 u21 21) u85 85),Z2392,Z2392⟩,Z3375⟩,⟨⟨Z764,(R Z5175 u124 124),Z764,Z764⟩,⟨Z1519,(R (R (R Z6809 u21 21) u85 85) u99 99),Z1519,Z1519⟩,(R u116 Z2686 116),Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4014 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z5868,Z985,Z985⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z7086 u99 99),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R u128 Z2899 128)⟩,⟨⟨(R Z350 u72 72),Z4732,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1198 u85 85),Z6256,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z7415 u21 21) u85 85),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,Z3155⟩,⟨⟨Z656,Z5069,Z656,Z656⟩,⟨(R u91 Z1389 91),Z6610,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2434,(R (R (R Z7602 u21 21) u85 85) u99 99),Z2434,Z2434⟩,Z3449⟩,⟨⟨Z789,Z5206,Z789,Z789⟩,⟨Z1539,(R Z6848 u99 99),Z1539,Z1539⟩,Z2754,Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4046 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,(R Z5993 u99 99),Z1029,Z1029⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z7132,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z504 74),(R (R Z4767 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1225 u8 8),Z6354,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2256 108),(R (R Z7489 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u46 Z691 46),Z5093,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1425 91),Z6723,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2511,(R Z7658 u99 99),Z2511,Z2511⟩,Z3564⟩,⟨⟨(R Z825 u72 72),Z5331,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1560 27),Z6921,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2799,Z3818⟩⟩,⟨⟨⟨Z175,Z4308,Z175,Z175⟩,⟨Z1114,Z6062,Z1114,Z1114⟩,⟨(R u101 Z1932 101),(R (R Z7322 u21 21) u85 85),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4812 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6418 u21 21) u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2322 101),Z7526,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 Z3305 128)⟩,⟨⟨Z731,Z5129,Z731,Z731⟩,⟨Z1502,Z6783,Z1502,Z1502⟩,⟨(R u116 Z2582 116),Z7766,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3632⟩,⟨⟨(R Z908 u2 2),Z5385,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1606,(R (R Z6959 u21 21) u85 85),Z1606,Z1606⟩,(R Z2829 u39 39),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3984 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z941 27),Z5676,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1652 128),(R Z7007 u99 99),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u116 Z2886 116)⟩,⟨⟨(R Z295 u72 72),(R Z4612 u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1167,Z6132,Z1167,Z1167⟩,⟨(R (R Z2062 u72 72) u100 100),Z7372,(R (R Z2062 u72 72) u100 100),(R (R Z2062 u72 72) u100 100)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z4896 u8 8) u72 72),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1372 27),Z6558,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2404 u39 39),(R (R Z7578 u21 21) u85 85),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3382⟩,⟨⟨Z770,Z5179,Z770,Z770⟩,⟨Z1526,(R (R Z6816 u21 21) u85 85),Z1526,Z1526⟩,(R (R u116 (R Z2698 u100 100) 116) u124 124),Z3718⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4024 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,Z5956,Z1001,Z1001⟩,⟨(R Z1761 u100 100),(R (R Z7096 u21 21) u85 85),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u1 Z424 1),(R (R Z4752 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1202,Z6274,Z1202,Z1202⟩,⟨(R u108 Z2157 108),Z7426,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u46 Z3178 46)⟩,⟨⟨Z669,Z5075,Z669,Z669⟩,⟨(R u91 Z1393 91),Z6622,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2444,(R (R Z7610 u21 21) u85 85),Z2444,Z2444⟩,Z3475⟩,⟨⟨(R Z799 u8 8),Z5281,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1543,Z6860,Z1543,Z1543⟩,Z2766,Z3775⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4196,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1034 116),Z6018,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1892 101),(R Z7142 u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z509 74),(R (R Z4792 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1232,(R Z6366 u99 99),Z1232,Z1232⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R Z7493 u21 21) u85 85),(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u74 Z702 74),Z5098,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1447,(R (R Z6735 u21 21) u85 85),Z1447,Z1447⟩,⟨Z2537,Z7680,Z2537,Z2537⟩,Z3577⟩,⟨⟨(R Z829 u72 72),Z5345,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1571 27),Z6929,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2803,Z3828⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4324,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1134,(R Z6067 u99 99),Z1134,Z1134⟩,⟨(R u101 Z1938 101),Z7332,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z565,(R (R Z4827 u8 8) u72 72),Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6438 u21 21) u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 Z2341 46),(R Z7534 u99 99),(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z737,(R Z5135 u124 124),Z737,Z737⟩,⟨Z1506,Z6790,Z1506,Z1506⟩,⟨Z2592,(R Z7788 u99 99),Z2592,Z2592⟩,Z3642⟩,⟨⟨Z914,Z5401,Z914,Z914⟩,⟨(R Z1629 u64 64),(R (R Z6963 u21 21) u85 85),(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2850,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3994 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),(R Z5705 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7034,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨Z300,Z4668,Z300,Z300⟩,⟨Z1182,(R Z6136 u99 99),Z1182,Z1182⟩,⟨(R u121 Z2093 121),(R (R Z7398 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z611 108),Z4906,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1380 91),(R Z6570 u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2420,(R (R Z7585 u21 21) u85 85),Z2420,Z2420⟩,Z3390⟩,⟨⟨Z774,(R Z5184 u124 124),Z774,Z774⟩,⟨Z1530,Z6824,Z1530,Z1530⟩,(R u37 Z2706 37),Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4034 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1016,Z5974,Z1016,Z1016⟩,⟨(R Z1791 u39 39),(R (R Z7102 u21 21) u85 85),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4756 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1208,(R (R Z6298 u21 21) u85 85),Z1208,Z1208⟩,⟨Z2181,Z7450,Z2181,Z2181⟩,(R u128 Z3195 128)⟩,⟨⟨Z674,Z5081,Z674,Z674⟩,⟨(R u27 Z1399 27),Z6684,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u128 (R u108 Z2467 108) 128),Z7640,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3508⟩,⟨⟨Z804,Z5312,Z804,Z804⟩,⟨Z1548,Z6881,Z1548,Z1548⟩,(R Z2776 u38 38),Z3786⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4258,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1106,Z6038,Z1106,Z1106⟩,⟨(R u101 Z1896 101),Z7296,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u27 Z522 27),(R (R Z4802 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1250 u72 72),(R (R Z6402 u21 21) u85 85),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7501,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3263⟩,⟨⟨(R u74 Z709 74),Z5103,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1476,(R (R Z6766 u21 21) u85 85),Z1476,Z1476⟩,⟨(R Z2565 u52 52),(R Z7703 u99 99),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3596⟩,⟨⟨(R Z878 u85 85),Z5354,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1585 91),Z6936,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2808,Z3835⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4356,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1138,Z6071,Z1138,Z1138⟩,⟨(R u101 Z1987 101),Z7340,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4847 u8 8) u72 72),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1331 u10 10),Z6456,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z7543,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z754,Z5159,Z754,Z754⟩,⟨Z1510,Z6796,Z1510,Z1510⟩,⟨(R Z2619 u52 52),Z7810,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3661⟩,⟨⟨Z922,Z5445,Z922,Z922⟩,⟨Z1634,Z6972,Z1634,Z1634⟩,Z2856,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4002 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z5813,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7060,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2895⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4704,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1194,(R (R Z6242 u21 21) u85 85),Z1194,Z1194⟩,⟨Z2112,(R (R Z7411 u21 21) u85 85),Z2112,Z2112⟩,(R u121 Z3143 121)⟩,⟨⟨Z642,Z5061,Z642,Z642⟩,⟨(R u91 Z1384 91),(R Z6590 u99 99),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2430,(R (R Z7594 u21 21) u85 85),Z2430,Z2430⟩,Z3439⟩,⟨⟨Z780,Z5189,Z780,Z780⟩,⟨Z1535,(R Z6830 u99 99),Z1535,Z1535⟩,(R u101 Z2734 101),Z3754⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z4039 u8 8) u72 72) u124 124),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 Z1025 116),(R (R Z5980 u21 21) u85 85),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u36 Z1831 36),Z7110,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u74 Z497 74),(R (R Z4762 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1216,Z6318,Z1216,Z1216⟩,⟨(R u108 Z2200 108),(R Z7459 u99 99),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u46 Z681 46),Z5086,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1404 27),(R (R Z6718 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7649,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3545⟩,⟨⟨Z815,Z5326,Z815,Z815⟩,⟨Z1553,Z6893,Z1553,Z1553⟩,Z2784,Z3811⟩⟩,⟨⟨⟨Z141,Z4298,Z141,Z141⟩,⟨Z1110,(R (R Z6050 u21 21) u85 85),Z1110,Z1110⟩,⟨(R u101 Z1901 101),(R (R Z7307 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z546 91),(R (R Z4807 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1254,(R (R (R Z6413 u21 21) u85 85) u99 99),Z1254,Z1254⟩,⟨(R u101 Z2313 101),Z7509,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 Z3298 128)⟩,⟨⟨Z724,Z5111,Z724,Z724⟩,⟨Z1496,Z6776,Z1496,Z1496⟩,⟨(R u116 Z2578 116),Z7745,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3615⟩,⟨⟨Z898,Z5362,Z898,Z898⟩,⟨(R u91 Z1592 91),Z6948,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2817,Z3860⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4416,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1142 u85 85),Z6092,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z2000 101),Z7354,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u74 Z593 74),(R (R Z4869 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u74 Z1350 74),Z6488,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7564,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3341⟩,⟨⟨Z759,Z5164,Z759,Z759⟩,⟨Z1514,Z6804,Z1514,Z1514⟩,(R Z2646 u99 99),Z3689⟩,⟨⟨Z929,Z5480,Z929,Z929⟩,⟨Z1643,(R Z6983 u99 99),Z1643,Z1643⟩,Z2862,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3978 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z934,Z5568,Z934,Z934⟩,⟨Z1649,(R Z7001 u99 99),Z1649,Z1649⟩,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4508,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1147,(R (R Z6118 u21 21) u85 85),Z1147,Z1147⟩,⟨(R (R Z2059 u72 72) u100 100),(R Z7365 u99 99),(R (R Z2059 u72 72) u100 100),(R (R Z2059 u72 72) u100 100)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z603 74),(R (R (R Z4886 u8 8) u72 72) u124 124),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1364 27),Z6538,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2398,(R (R Z7573 u21 21) u85 85),Z2398,Z2398⟩,Z3376⟩,⟨⟨Z765,Z5176,Z765,Z765⟩,⟨Z1520,(R (R Z6810 u21 21) u85 85),Z1520,Z1520⟩,(R (R u116 (R Z2694 u100 100) 116) u124 124),Z3707⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4016 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z5869 u124 124),Z989,Z989⟩,⟨Z1755,Z7087,Z1755,Z1755⟩,(R u128 Z2900 128)⟩,⟨⟨Z352,(R (R Z4736 u8 8) u72 72),Z352,Z352⟩,⟨Z1199,(R Z6257 u99 99),Z1199,Z1199⟩,⟨(R u108 Z2145 108),(R (R Z7420 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3158⟩,⟨⟨Z665,(R Z5070 u124 124),Z665,Z665⟩,⟨(R u91 Z1390 91),Z6612,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,(R (R (R Z7603 u21 21) u85 85) u99 99),Z2435,Z2435⟩,Z3469⟩,⟨⟨Z793,Z5218,Z793,Z793⟩,⟨Z1540,(R Z6851 u99 99),Z1540,Z1540⟩,Z2755,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4048 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1030 116),(R Z5994 u99 99),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1889 101),Z7134,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z506 74),(R (R Z4770 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1227 u8 8),Z6358,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2262 108),(R (R Z7490 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u74 Z698 74),Z5095,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1426 91),Z6728,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2516 121),Z7662,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3566⟩,⟨⟨Z826,Z5338,Z826,Z826⟩,⟨(R u27 Z1564 27),Z6922,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2800,Z3820⟩⟩,⟨⟨⟨Z181,Z4312,Z181,Z181⟩,⟨Z1115,Z6064,Z1115,Z1115⟩,⟨(R u101 Z1934 101),(R (R (R Z7323 u21 21) u85 85) u99 99),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4815 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6419 u21 21) u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2325 u110 110),Z7528,(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R u128 Z3306 128)⟩,⟨⟨Z732,Z5131,Z732,Z732⟩,⟨Z1503,(R Z6784 u99 99),Z1503,Z1503⟩,⟨(R u116 Z2583 116),(R Z7771 u99 99),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3633⟩,⟨⟨(R Z909 u2 2),Z5388,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1618,(R (R Z6960 u21 21) u85 85),Z1618,Z1618⟩,(R Z2830 u39 39),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z3988 u8 8) u72 72),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u27 Z945 27),Z5678,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1653,Z7011,Z1653,Z1653⟩,(R u128 Z2887 128)⟩,⟨⟨(R Z296 u72 72),Z4614,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1170 u21 21),(R Z6133 u99 99),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2063 u72 72) u100 100),Z7374,(R (R Z2063 u72 72) u100 100),(R (R Z2063 u72 72) u100 100)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R (R Z4898 u8 8) u72 72) u124 124),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1377 27),Z6562,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2406 u39 39),(R (R (R Z7579 u21 21) u85 85) u99 99),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3384⟩,⟨⟨Z771,(R Z5180 u124 124),Z771,Z771⟩,⟨Z1527,Z6819,Z1527,Z1527⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124),Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4028 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1011 u52 52),Z5960,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1762 u100 100),(R (R Z7097 u21 21) u85 85),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4753 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1203,Z6282,Z1203,Z1203⟩,⟨(R u108 (R u74 Z2158 74) 108),Z7431,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R Z3180 u64 64)⟩,⟨⟨Z670,Z5076,Z670,Z670⟩,⟨(R u27 Z1395 27),Z6624,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2450 46),(R (R Z7624 u21 21) u85 85),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3489⟩,⟨⟨(R Z801 u8 8),Z5283,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1544,Z6861,Z1544,Z1544⟩,Z2768,Z3776⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4199,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1035 116),Z6020,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1893 101),(R Z7143 u99 99),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2946⟩,⟨⟨(R u74 Z510 74),(R (R Z4799 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1236,Z6370,Z1236,Z1236⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R Z7496 u21 21) u85 85),(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u74 Z703 74),(R Z5099 u124 124),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1469 u21 21),Z6740,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2541,Z7685,Z2541,Z2541⟩,Z3589⟩,⟨⟨(R u1 Z840 1),(R Z5349 u124 124),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1572 27),(R (R Z6933 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2804,Z3829⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4334,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1135,(R Z6068 u99 99),Z1135,Z1135⟩,⟨(R u101 Z1941 101),(R Z7334 u99 99),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z570,(R (R Z4834 u8 8) u72 72),Z570,Z570⟩,⟨Z1307,(R (R Z6441 u21 21) u85 85),Z1307,Z1307⟩,⟨(R u46 Z2342 46),(R Z7536 u99 99),(R u46 Z2342 46),(R u46 Z2342 46)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z739,Z5136,Z739,Z739⟩,⟨Z1507,(R (R Z6793 u21 21) u85 85),Z1507,Z1507⟩,⟨Z2594,(R Z7789 u99 99),Z2594,Z2594⟩,Z3644⟩,⟨⟨Z918,(R Z5415 u124 124),Z918,Z918⟩,⟨(R Z1630 u64 64),(R (R Z6966 u21 21) u85 85),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2853,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3996 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),Z5707,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7056,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u116 Z2891 116)⟩,⟨⟨(R Z321 u8 8),Z4680,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1183,Z6138,Z1183,Z1183⟩,⟨(R u121 Z2096 121),Z7401,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3137 121)⟩,⟨⟨Z618,Z4975,Z618,Z618⟩,⟨(R u91 Z1381 91),(R Z6571 u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2425,(R (R (R Z7588 u21 21) u85 85) u99 99),Z2425,Z2425⟩,Z3432⟩,⟨⟨Z775,Z5185,Z775,Z775⟩,⟨Z1531,Z6826,Z1531,Z1531⟩,(R u37 Z2708 37),Z3747⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4035 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1018,Z5976,Z1018,Z1018⟩,⟨(R u36 Z1819 36),(R (R Z7104 u21 21) u85 85),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z447 65),(R (R Z4757 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1210,(R (R Z6300 u21 21) u85 85),Z1210,Z1210⟩,⟨(R Z2193 u44 44),Z7451,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u46 Z675 46),Z5082,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u27 Z1400 27),Z6713,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2468 108),(R Z7643 u99 99),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3510⟩,⟨⟨Z806,Z5313,Z806,Z806⟩,⟨Z1549,(R (R Z6888 u21 21) u85 85),Z1549,Z1549⟩,(R Z2777 u38 38),Z3787⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4260,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,Z6044,Z1107,Z1107⟩,⟨(R u101 Z1897 101),Z7297,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u27 Z531 27),(R (R Z4804 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1251 u72 72),(R (R Z6406 u21 21) u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7502,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R u128 Z3292 128)⟩,⟨⟨Z711,Z5106,Z711,Z711⟩,⟨Z1483,Z6767,Z1483,Z1483⟩,⟨(R u116 Z2568 116),(R Z7733 u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3603⟩,⟨⟨Z883,Z5356,Z883,Z883⟩,⟨(R u91 Z1586 91),Z6938,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2811,Z3854⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4360 u124 124),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1139,Z6072,Z1139,Z1139⟩,⟨(R u101 Z1988 101),(R Z7344 u99 99),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z590 u44 44),(R (R Z4855 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1344,(R Z6460 u99 99),Z1344,Z1344⟩,⟨(R u46 (R Z2351 u38 38) 46),Z7544,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3317⟩,⟨⟨Z755,Z5161,Z755,Z755⟩,⟨Z1511,Z6798,Z1511,Z1511⟩,⟨(R u116 Z2621 116),Z7815,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3663⟩,⟨⟨Z923,Z5452,Z923,Z923⟩,⟨(R u128 Z1636 128),(R Z6973 u99 99),(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2857,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4004 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),(R Z5814 u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7069 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u128 (R u116 Z2896 116) 128)⟩,⟨⟨(R Z347 u72 72),Z4716,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1195 u85 85),Z6248,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,(R (R Z7412 u21 21) u85 85),Z2117,Z2117⟩,(R u121 Z3144 121)⟩,⟨⟨Z647,Z5064,Z647,Z647⟩,⟨(R u91 Z1385 91),(R Z6594 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2431,(R (R Z7595 u21 21) u85 85),Z2431,Z2431⟩,Z3441⟩,⟨⟨Z783,(R Z5190 u124 124),Z783,Z783⟩,⟨Z1536,Z6843,Z1536,Z1536⟩,(R u101 Z2738 101),Z3756⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z4040 u8 8) u72 72) u124 124),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1026,Z5984,Z1026,Z1026⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z7113,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 Z498 74),(R (R Z4764 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1219,Z6332,Z1219,Z1219⟩,⟨(R u108 Z2203 108),Z7463,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3211⟩,⟨⟨Z685,Z5087,Z685,Z685⟩,⟨(R u91 Z1421 91),Z6719,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2479 108),Z7650,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3546⟩,⟨⟨Z819,Z5327,Z819,Z819⟩,⟨(R u27 Z1554 27),Z6917,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2794,Z3813⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4300,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z1111,(R (R Z6052 u21 21) u85 85),Z1111,Z1111⟩,⟨(R u101 Z1902 101),Z7310,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z548 91),(R (R Z4809 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),Z7510,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u128 Z3299 128)⟩,⟨⟨Z726,(R Z5112 u124 124),Z726,Z726⟩,⟨(R Z1498 u85 85),Z6779,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u116 Z2579 116),Z7746,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3616⟩,⟨⟨Z901,(R Z5370 u124 124),Z901,Z901⟩,⟨(R u91 Z1596 91),(R Z6950 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2821,Z3861⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4448,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1143 u85 85),Z6094,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2011,Z7357,Z2011,Z2011⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R (R Z4870 u8 8) u72 72),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u74 Z1352 74),Z6494,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2382,(R (R Z7567 u21 21) u85 85),Z2382,Z2382⟩,Z3353⟩,⟨⟨Z760,Z5172,Z760,Z760⟩,⟨Z1515,(R (R Z6806 u21 21) u85 85),Z1515,Z1515⟩,(R u116 Z2674 116),Z3690⟩,⟨⟨Z930,Z5490,Z930,Z930⟩,⟨Z1644,(R Z6992 u99 99),Z1644,Z1644⟩,Z2863,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24287 ok24287)
