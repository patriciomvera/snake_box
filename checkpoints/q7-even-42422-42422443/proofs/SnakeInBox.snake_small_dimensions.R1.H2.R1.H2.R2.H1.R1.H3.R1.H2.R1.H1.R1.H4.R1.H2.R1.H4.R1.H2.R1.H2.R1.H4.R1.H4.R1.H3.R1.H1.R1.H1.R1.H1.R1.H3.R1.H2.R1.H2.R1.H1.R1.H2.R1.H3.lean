import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s38574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 114362497499206) (lf 57349)) (node (lf 106113677893785) (lf 1117010368419266646) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953559225) (lf 9150449846254446313516) (lf 12953559225) (lf 12953559225)) (node (lf 9076870068535266394310) (lf 7674476113383164837896) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 92919001325701) (lf 3227993) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342749833) (lf 125355600674856) (lf 11342749833) (lf 11342749833)) (node (lf 7449731087) (lf 1117009269243183188) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538181550126) (lf 8117261023746805940236) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429708439) (lf 11543273516) (lf 14429708439) (lf 14429708439)) (node (lf 483379) (lf 139654620758136) (lf 483379) (lf 483379)) (node (lf 14832853203) (lf 16577036300) (lf 14832853203) (lf 14832853203)) (node (lf 2089207) (lf 8707601871202370748430) (lf 2089207) (lf 2089207))) (node (node (lf 121506840682651) (lf 109964250415148) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026797) (lf 7822230220953321111580) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329681) (lf 12617441340) (lf 70925010329681) (lf 70925010329681)) (node (lf 9408965512754617893054) (lf 8781695098869074690074) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1138823) (lf 3522857) (lf 130856648556636) (lf 1138823)) (node (lf 15235080355) (lf 1144040762276560998) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511682) (lf 8486529189186280128556) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257865) (lf 8707556831907562078216) (lf 15638257865) (lf 15638257865))) (node (node (lf 1206988891270258692) (lf 3342687) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1417261) (lf 116559910174766) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 8412724220483030745172) (lf 14295916691) (lf 14295916691)) (node (lf 17248919785) (lf 8781388846397831544844) (lf 17248919785) (lf 17248919785))) (node (node (lf 101165808427158) (lf 16644595832) (lf 101165808427158) (lf 101165808427158)) (node (lf 1098981675520925874) (lf 8486258962213521129496) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839366271999406669852) (lf 1112519959240359948) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8255135803) (lf 8560181040999756775438) (lf 8255135803) (lf 8255135803))) (node (node (lf 34636831121435) (lf 109964250480692) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 8486276985408123666472) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490641) (lf 16577691740) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304359002337) (lf 8191246169420499304480) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 8191345269503022563398) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 125354526933016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745551) (lf 9150620984139798331438) (lf 745551) (lf 745551)) (node (lf 8255299691) (lf 108860778528776) (lf 8255299691) (lf 8255299691))) (node (node (lf 95668115988618) (lf 3342701) (lf 95668115988618) (lf 95668115988618)) (node (lf 15906349229) (lf 13423345728) (lf 15906349229) (lf 15906349229)) (node (lf 122609976631495) (lf 9372081019704308629600) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 8117504218126684389388) (lf 2023651) (lf 2023651))) (node (node (lf 102814874558611) (lf 1134990677303123992) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023575) (lf 9371783742546483036184) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811278492) (lf 846775146571595802) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727329366109) (lf 7674584209669826576410) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606352326799) (lf 109964250579008) (lf 122606352326799) (lf 122606352326799)) (node (lf 7084401006900703232156) (lf 8265096200508301541416) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 990900781685899334) (lf 15504023779) (lf 15504023779)) (node (lf 3326211) (lf 9445777888822361391136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 8781650092559614853200) (lf 10134560903)) (node (lf 22542605918217) (lf 139648446742556) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832771277) (lf 9298276008120105762874) (lf 14832771277) (lf 14832771277)) (node (lf 13429788191944845590572) (lf 8781713103371979554824) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5704687645) (lf 3449251) (lf 5704687645) (lf 5704687645)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (node (lf 8120967193) (lf 990890333439754248) (lf 8120967193) (lf 8120967193)) (node (lf 16980582645) (lf 9445777877827245113356) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241361947) (lf 109964250382376) (lf 6241361947) (lf 6241361947)) (node (lf 16711622825) (lf 8486511163792654336024) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 1062947929088426016) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345000124) (lf 7674737332057157451802) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 35736342749209) (lf 125357748936804) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 900815594528817196) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 1112511168515915868) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211535) (lf 8707800041680603316260) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155655) (lf 3211553) (lf 129755660517446) (lf 155655)) (node (lf 864779649745649816) (lf 1117015865977405536) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197728417) (lf 963880282963492908) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870067985174806694) (lf 8707493781512778776584) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 756688309476966532) (lf 3178845) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15637881001) (lf 98967589650476) (lf 15637881001) (lf 15637881001)) (node (lf 22549241934) (lf 1144031966519083094) (lf 22549241934) (lf 22549241934)) (node (lf 17114718383) (lf 9445426597056309575692) (lf 17114718383) (lf 17114718383))) (node (node (lf 204823) (lf 12482797626) (lf 204823) (lf 204823)) (node (lf 1532083) (lf 6641530511643681980440) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 990890333708189708) (lf 16846151899) (lf 16846151899)) (node (lf 8121131113) (lf 8117414147233648443406) (lf 8121131113) (lf 8121131113))) (node (node (lf 103914654638221) (lf 1035935128222482476) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 1008916278163537948) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838173) (lf 1044938479656304700) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808609) (lf 90170691190816) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1204363) (lf 3260715) (lf 130856782774366) (lf 1204363)) (node (lf 55528357437477) (lf 1144050654123114616) (lf 55528357437477) (lf 55528357437477)) (node (lf 963880284776317062) (lf 9150620983040286703660) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241449) (lf 8117288043145546956808) (lf 15638241449) (lf 15638241449))) (node (node (lf 918828891447050372) (lf 3457381) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094009357) (lf 102266661453876) (lf 4094009357) (lf 4094009357)) (node (lf 761941) (lf 9298185950421209350228) (lf 761941) (lf 761941)) (node (lf 17248886993) (lf 108861046964236) (lf 17248886993) (lf 17248886993))) (node (node (lf 1269787) (lf 774702708119928856) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123072213014) (lf 6862963498122637312024) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218715) (lf 738668407637180430) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 8707854072781503954958) (lf 16980598971) (lf 16980598971))) (node (node (lf 52229017165839) (lf 1026927929504596020) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 6862999535715749363752) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709890896033) (lf 16577790056) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249050873) (lf 9445624766435030515744) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074117765) (lf 3195197) (lf 8560289158177139441734) (lf 11074117765)) (node (lf 3154452519) (lf 92369446043676) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 9298023803242437673012) (lf 876635) (lf 876635)) (node (lf 16040960235) (lf 127552476479496) (lf 16040960235) (lf 16040960235))) (node (node (lf 221203) (lf 3260783) (lf 221203) (lf 221203)) (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108003719927611542) (lf 806221308240166920) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056403) (lf 8781587004781436207116) (lf 2056403) (lf 2056403))) (node (node (lf 6862900449933387776138) (lf 774704902311346204) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 1008916277895102488) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701915) (lf 16577151002) (lf 69825498701915) (lf 69825498701915)) (node (lf 139105067180253) (lf 9445471640749164757018) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076303) (lf 1008913531800387648) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298010295745849426076) (lf 9150548923247225389096) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504007331) (lf 1112518863621029958) (lf 15504007331) (lf 15504007331)) (node (lf 3211529) (lf 103365099356196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 8707863122861712195676) (lf 11208351879)) (node (lf 57727112224777) (lf 102265185058846) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738445) (lf 1135017070146060352) (lf 14832738445) (lf 14832738445)) (node (lf 16980484325) (lf 78074720927756) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182981059645284696068) (lf 3416479) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1071961176664227982) (lf 139652339056726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956256280) (lf 1071955126732570632) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980549861) (lf 84671925010446) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214830093) (lf 1026927928699289640) (lf 2214830093) (lf 2214830093)) (node (lf 4094124059) (lf 9298275989428408090648) (lf 4094124059) (lf 4094124059)) (node (lf 1008928926708973726) (lf 12013830180) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 2089087) (lf 8781541976481743814682) (lf 2089087) (lf 2089087))) (node (node (lf 10625612834976808796184) (lf 138551888470140) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 900818893063749676) (lf 12819226783) (lf 12819226783)) (node (lf 1099005867797004452) (lf 1062971569863491678) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3326223) (lf 8707863092075386617892) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 122059750096976) (lf 548883)) (node (lf 1008911880453079192) (lf 1144037459983581280) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545760) (lf 1135017068803883052) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500754985) (lf 6051171642093026263048) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900812294652502148) (lf 3293533) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3959808045) (lf 116559775957036) (lf 3959808045) (lf 3959808045)) (node (lf 123709085556937) (lf 1135030264822464608) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936173) (lf 8117288045344570212364) (lf 17248936173) (lf 17248936173))) (node (node (lf 3825410057) (lf 1638467) (lf 3825410057) (lf 3825410057)) (node (lf 4094107701) (lf 6420178589958019465240) (lf 4094107701) (lf 4094107701)) (node (lf 9224371956933029675162) (lf 1112511163147206668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 120955809267726) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 846764701413228684) (lf 1135014320024813612) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570860061) (lf 1135017067730141212) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313249) (lf 16577511494) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889590849) (lf 114359947362336) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597587) (lf 3440943) (lf 140753058660456) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 85772107743256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 9372080991117006307372) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016041) (lf 7674584199774221926408) (lf 16712016041) (lf 16712016041))) (node (node (lf 25840603750407) (lf 3211625) (lf 25840603750407) (lf 25840603750407)) (node (lf 59927477723173) (lf 126455917625396) (lf 59927477723173) (lf 59927477723173)) (node (lf 14765695186) (lf 9371954913417183887446) (lf 14765695186) (lf 14765695186)) (node (lf 1153052362330144976) (lf 127552744914956) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 50031738707987) (lf 109964250251288) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515671) (lf 8264916047727113371672) (lf 1515671) (lf 1515671)) (node (lf 139103322218701) (lf 12013649934) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846250171) (lf 6936696432321592819738) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614550798358) (lf 864793392365174842) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021037) (lf 9297996775047603634216) (lf 139100906021037) (lf 139100906021037)) (node (lf 1013431976714698912) (lf 15973376110) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249018049) (lf 8781587015776552484896) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 9445777909713082318918) (lf 1543577607)) (node (lf 15503532199) (lf 102265050841116) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 8265105214304626065460) (lf 1925325) (lf 1925325)) (node (lf 16846282987) (lf 7674737322161552801800) (lf 16846282987) (lf 16846282987))) (node (node (lf 945853788618670227) (lf 3482023) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3154436111) (lf 14362935382) (lf 3154436111) (lf 3154436111)) (node (lf 8120885333) (lf 806229004821676040) (lf 8120885333) (lf 8120885333)) (node (lf 1728691) (lf 8781641047976964751372) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539877081226) (lf 954848888547205148) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 7896161310237346398232) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 1062947928685772826) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653501) (lf 108861986488346) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191075032088930599054) (lf 1116999922857476160) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592287) (lf 8486529186987256873000) (lf 4362592287) (lf 4362592287)) (node (lf 64328745951333) (lf 1112510068198965328) (lf 64328745951333) (lf 64328745951333)) (node (lf 3326217) (lf 120957285662756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3342667) (lf 9445777921807710224476) (lf 1122313)) (node (lf 10920940888539839889416) (lf 125354929586206) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6376005711) (lf 9298167925027583557696) (lf 6376005711) (lf 6376005711)) (node (lf 16980484269) (lf 8559928838321111941132) (lf 16980484269) (lf 16980484269))) (node (node (lf 5838675991) (lf 3178881) (lf 5838675991) (lf 5838675991)) (node (lf 1433769) (lf 138553498501216) (lf 1433769) (lf 1433769)) (node (lf 8255152219) (lf 806229005090111500) (lf 8255152219) (lf 8255152219)) (node (lf 16443547829) (lf 9445426598155821203470) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521677) (lf 878297596391964716) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001394393243) (lf 6641602571436743295004) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 936847139790258212) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 8560226083593100328986) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756967207516225560) (lf 1008922877850550356) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 9371756731943835041836) (lf 1581121) (lf 1581121)) (node (lf 57731273482311) (lf 1071986465699643500) (lf 57731273482311) (lf 57731273482311)) (node (lf 3277077) (lf 114361826410556) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 140751448047696) (lf 1138821)) (node (lf 319523) (lf 1135032463510175844) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 8486511174787770613804) (lf 1630403) (lf 1630403)) (node (lf 1621361843598311464) (lf 9445372551661757775880) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 1155085) (lf 3244383) (lf 1155085) (lf 1155085)) (node (lf 1342130966160048162) (lf 126455380754476) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 123159329734856) (lf 1117019164847833190) (lf 123159329734856) (lf 123159329734856)) (node (lf 1958121) (lf 9445453618654073847820) (lf 1958121) (lf 1958121))) (node (node (lf 88520954929289) (lf 14362894422) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916265447589) (lf 7084306412609045069848) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332555767837) (lf 1062947927746248716) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315186360) (lf 130851414065166) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 990895282853224588) (lf 1135014320159031342) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221912093) (lf 9298113862040845713436) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010214945) (lf 16577593424) (lf 70925010214945) (lf 70925010214945)) (node (lf 14167680482238421270592) (lf 129753110380576) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 872488965) (lf 3522869) (lf 8191291226307494019142) (lf 872488965)) (node (lf 125905692598437) (lf 102264782405656) (lf 125905692598437) (lf 125905692598437)) (node (lf 114362699792520) (lf 8265096203806836424750) (lf 114362699792520) (lf 114362699792520)) (node (lf 1925227) (lf 8781388844198808289288) (lf 1925227) (lf 1925227))) (node (node (lf 1216014783430770703) (lf 3195245) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12684992677) (lf 13423296570) (lf 12684992677) (lf 12684992677)) (node (lf 1761367) (lf 9150621011627589025888) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 7674737324360576057356) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426366930962) (lf 1008913529116033048) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466519) (lf 7822230218754297856024) (lf 1466519) (lf 1466519)) (node (lf 139103053652125) (lf 990890333842407438) (lf 139103053652125) (lf 139103053652125)) (node (lf 68727732019261) (lf 8707583863400931000346) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122606352326811) (lf 1116999922454822970) (lf 122606352326811) (lf 122606352326811)) (node (lf 103915996946589) (lf 1026930677478359080) (lf 103915996946589) (lf 103915996946589)) (node (lf 1153045214430625952) (lf 17180917879) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3227907) (lf 9445723845626832846880) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 8191345275000580702288) (lf 2617368583)) (node (lf 15503581351) (lf 123155772080156) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 1026930678686318650) (lf 1925339) (lf 1925339)) (node (lf 68726792429613) (lf 8781587002582412951560) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3557007385) (lf 3506547) (lf 3557007385) (lf 3557007385)) (node (lf 11142328850567594819598) (lf 16644636792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120885273) (lf 9127780360) (lf 8120885273) (lf 8120885273)) (node (lf 8389566565) (lf 8781650055176219508748) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477275) (lf 878300893987373086) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 9298113859841822457880) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424395685918) (lf 12013797408) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664395965) (lf 127553684439066) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140077751713934) (lf 1144021520621748288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9371981909726180720680) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132963) (lf 1112518864292118608) (lf 130307766132963) (lf 130307766132963)) (node (lf 3260685) (lf 130852890460196) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188972292462395396) (lf 3260753) (lf 8781713150650979549278) (lf 1188972292462395396)) (node (lf 92919941079177) (lf 105564391079976) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 963886881912307796) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 5903651734897633214476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893319) (lf 13087473688) (lf 10268893319) (lf 10268893319)) (node (lf 1581229) (lf 138553766936676) (lf 1581229) (lf 1581229)) (node (lf 6376087579) (lf 846775145632071692) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 90169483231246) (lf 1040503) (lf 1040503))) (node (node (lf 6241624093) (lf 837764093187670060) (lf 6241624093) (lf 6241624093)) (node (lf 1126003273486450842) (lf 9297933718055750565916) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690051105) (lf 1112519960850972708) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881521099734106334) (lf 8560280126788628873242) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123705863954589) (lf 1135023667417153620) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806492703664705601592) (lf 9150422824656682041388) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108203214782563847118798886) (lf 5682227753418909384712) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195163) (lf 129754989428796) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 120959567364166) (lf 155653)) (node (lf 123705863938201) (lf 1026943873429831776) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557171361) (lf 9298023798844391161900) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266394278) (lf 8117197971152999383048) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 110511187370117) (lf 3277145) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637749925) (lf 126455112319016) (lf 15637749925) (lf 15637749925)) (node (lf 1712209) (lf 1135023667752697940) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 8559982881516640485388) (lf 17114718443) (lf 17114718443))) (node (node (lf 14429642887) (lf 13087637548) (lf 14429642887) (lf 14429642887)) (node (lf 417827) (lf 139654889193596) (lf 417827) (lf 417827)) (node (lf 16846135515) (lf 891811141905858572) (lf 16846135515) (lf 16846135515)) (node (lf 2023655) (lf 8781388847497343172622) (lf 2023655) (lf 2023655))) (node (node (lf 103914386186381) (lf 1008900883859898412) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 7896017197248293535772) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 16577429564) (lf 53332689952801) (lf 53332689952801)) (node (lf 2105473) (lf 9445777885523826507802) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204359) (lf 3162411) (lf 140752253354076) (lf 1204359)) (node (lf 1017911383462019235) (lf 1135043454868357240) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027664488512300269574) (lf 9150611975841031946284) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257833) (lf 8781343808202534502408) (lf 15638257833) (lf 15638257833))) (node (node (lf 95118293049477) (lf 3514795) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094009381) (lf 125356003328046) (lf 4094009381) (lf 4094009381)) (node (lf 14698602707) (lf 9150593983432754987092) (lf 14698602707) (lf 14698602707)) (node (lf 1941737) (lf 103363488743436) (lf 1941737) (lf 1941737))) (node (node (lf 101165338640520) (lf 16912449603) (lf 101165338640520) (lf 101165338640520)) (node (lf 1098979476296319140) (lf 9150341748868272947224) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441861148) (lf 1153019920293822476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114833147) (lf 8707754993589701623822) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165851) (lf 954870335466537012) (lf 52229017165851) (lf 52229017165851)) (node (lf 95507501207548606221221916) (lf 9150359772062875484200) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123710025113761) (lf 14899634270) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304359002305) (lf 8560181050895361425440) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 303109) (lf 3391803) (lf 8707854103567829532742) (lf 303109)) (node (lf 8412526037914533249156) (lf 136349643374616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876623) (lf 9371981913024715604014) (lf 876623) (lf 876623)) (node (lf 909419) (lf 114358336749576) (lf 909419) (lf 909419))) (node (node (lf 783713206178758790) (lf 3162479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 15906218125) (lf 123158187999296) (lf 15906218125) (lf 15906218125)) (node (lf 122609976533143) (lf 9150621013826612281444) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 8191291194421656813580) (lf 2023635) (lf 2023635))) (node (node (lf 120409073885339) (lf 1135014318682636312) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361316282518) (lf 900825488791437336) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298154428528259072156) (lf 10335182874) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68727329366077) (lf 8191093043734633545754) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122608365609119) (lf 954870336271843392) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697964) (lf 9150539916047970631720) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772459235) (lf 999907980940656710) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 8781713116566119088160) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 9445732879214366670928) (lf 11208302727)) (node (lf 57727112241189) (lf 92369580261406) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906513101) (lf 1008916280579457088) (lf 15906513101) (lf 15906513101)) (node (lf 1639378441399468076) (lf 9445795890026731372552) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10182836931263069306884) (lf 3539321) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 16040452239) (lf 136353669906516) (lf 16040452239) (lf 16040452239)) (node (lf 1549304248956272724) (lf 999897532694511624) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16712114405) (lf 8781713105571002810380) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025421) (lf 954870334661230632) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622809) (lf 9150593950447406153752) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 1112518861070893088) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513899808129212) (lf 8191246166121964421146) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53328528793625) (lf 126457260564582) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 8412499018511429255212) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611234) (lf 1112518865097424988) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3244303) (lf 8781587017975575740452) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286727) (lf 3277089) (lf 130855172161606) (lf 286727)) (node (lf 1008894837821505688) (lf 1135030260728823904) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953526433) (lf 1026930677746794540) (lf 12953526433) (lf 12953526433)) (node (lf 1908841) (lf 8781280757807751200776) (lf 1908841) (lf 1908841))) (node (node (lf 900803497552822404) (lf 3195229) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15637749897) (lf 102266124582956) (lf 15637749897) (lf 15637749897)) (node (lf 184724396580942) (lf 1026943873765376096) (lf 184724396580942) (lf 184724396580942)) (node (lf 131407411994799) (lf 87970325725196) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619768329) (lf 13087752250) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466531) (lf 900805697581842456) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 1112510063635562508) (lf 14967070875) (lf 14967070875)) (node (lf 8658034793) (lf 8781496933888400261134) (lf 8658034793) (lf 8658034793))) (node (node (lf 121506840682637) (lf 1116987274916986924) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860085) (lf 1026930676673052700) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321697) (lf 13288128563) (lf 6510321697) (lf 6510321697)) (node (lf 70927023808577) (lf 8117306070738196004896) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1335435) (lf 3309867) (lf 140752387571806) (lf 1335435)) (node (lf 55528894308389) (lf 1144050653250650179) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035937878814244998) (lf 9371981911925203976236) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835899593) (lf 8560009900915381501960) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828892453707914) (lf 3408231) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7315365933) (lf 105565196386356) (lf 7315365933) (lf 7315365933)) (node (lf 958549) (lf 8412724221582542372950) (lf 958549) (lf 958549)) (node (lf 2105577) (lf 114358605185036) (lf 2105577) (lf 2105577))) (node (node (lf 32437673631771) (lf 878300893584719896) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515699) (lf 7084324427007554584600) (lf 1515699) (lf 1515699)) (node (lf 139103053766869) (lf 806234502782550030) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816747) (lf 9445723835731228196878) (lf 17114816747) (lf 17114816747))) (node (node (lf 52228882915351) (lf 1116999922052169780) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472891) (lf 7084360464600666636328) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345474209) (lf 15839158380) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224751841) (lf 8191291205416773091360) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 90169349832837) (lf 3277117) (lf 8707863110767084290118) (lf 90169349832837)) (node (lf 6912548903) (lf 94568469331996) (lf 6912548903) (lf 6912548903)) (node (lf 1486246157188972610) (lf 1026930678283665460) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15906726115) (lf 129751499767816) (lf 15906726115) (lf 15906726115))) (node (node (lf 679955) (lf 3285391) (lf 679955) (lf 679955)) (node (lf 130304812884109) (lf 138551351017536) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553853078) (lf 630578722608611336) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056371) (lf 8191345237617185357836) (lf 2056371) (lf 2056371))) (node (node (lf 8043492070650799079562) (lf 810733699330375708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543145) (lf 1026930676404617240) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 891811142845382682) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180221) (lf 103364428267546) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218043535) (lf 1026927930309902400) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 8412724196293774934056) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 1071965574978715718) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 8707709969688055742500) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 8781650099156684619868) (lf 13355835527)) (node (lf 57728185999369) (lf 13423067166) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906480269) (lf 8412724209487914467392) (lf 15906480269) (lf 15906480269)) (node (lf 15906676941) (lf 7674485122781442850828) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182981059645553131524) (lf 3539325) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 11745468585) (lf 125359358771296) (lf 11745468585) (lf 11745468585)) (node (lf 1794139) (lf 1071931486091722760) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 7305604285601620901902) (lf 16980549845) (lf 16980549845))) (node (node (lf 4093911069) (lf 1116999921246863400) (lf 4093911069) (lf 4093911069)) (node (lf 8254890043) (lf 9372080980121890029592) (lf 8254890043) (lf 8254890043)) (node (lf 1144037465621479582) (lf 11006828580) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023726687) (lf 9445624763136495632410) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10625756950164884652056) (lf 963886881576763476) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 8264952087519248678956) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820260004) (lf 1112518865231642718) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178773) (lf 8781650068370359042084) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 127557308317776) (lf 548899)) (node (lf 1008911880453062808) (lf 1144037459110920259) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1597507) (lf 8412670155297269645356) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 6936615357632695353352) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155211) (lf 3342685) (lf 1155211) (lf 1155211)) (node (lf 3959791651) (lf 117659287601196) (lf 3959791651) (lf 3959791651)) (node (lf 14027432137) (lf 1035953272043389028) (lf 14027432137) (lf 14027432137)) (node (lf 1958125) (lf 8560009903114404757516) (lf 1958125) (lf 1958125))) (node (node (lf 204809) (lf 1638595) (lf 204809) (lf 204809)) (node (lf 3825639461) (lf 8264852997332330070040) (lf 3825639461) (lf 3825639461)) (node (lf 1810525) (lf 1044933529236733964) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 122055320911886) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990879889489084556) (lf 1144008872681259052) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221977645) (lf 8265096193911231774748) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838161) (lf 13959299123) (lf 8657838161) (lf 8657838161)) (node (lf 70926889394241) (lf 120957017227296) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597603) (lf 3375413) (lf 130857722298476) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 86871619387416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147913) (lf 8412580084404233699374) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 8117306057544056471560) (lf 15638012073) (lf 15638012073))) (node (node (lf 1215997190170861574) (lf 3228009) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 59926403915789) (lf 136351522422836) (lf 59926403915789) (lf 59926403915789)) (node (lf 16376307922) (lf 9150612004428334268512) (lf 16376307922) (lf 16376307922)) (node (lf 111830139851395718072385586) (lf 129751768203276) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404224882845128286226) (lf 954846693215076376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023609) (lf 8412490000317058220056) (lf 2023609) (lf 2023609)) (node (lf 123709890863261) (lf 9530433550) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846119099) (lf 87971265249306) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357615255) (lf 878307492936286266) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138589) (lf 8265006128515753967656) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564941984) (lf 16577839214) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482770506747171569856) (lf 8191345248612301635616) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 8781713137456840015942) (lf 2617319431)) (node (lf 11745419427) (lf 105563585773596) (lf 11745419427) (lf 11745419427)) (node (lf 1679499) (lf 9298276004821570879540) (lf 1679499) (lf 1679499)) (node (lf 1126030764565946594) (lf 8191291192222633558024) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5704458259) (lf 3391859) (lf 5704458259) (lf 5704458259)) (node (lf 4228243471) (lf 15034024032) (lf 4228243471) (lf 4228243471)) (node (lf 5839167513) (lf 846775145363636232) (lf 5839167513) (lf 5839167513)) (node (lf 9224480056518695862450) (lf 9445723834631716569100) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1286173) (lf 1008892084880957468) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 8265096191712208519192) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664186958) (lf 1071955127940530202) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224522429) (lf 114359544709146) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191210140627843104918) (lf 1135012668542779456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 9371972902526925963304) (lf 4228341807) (lf 4228341807)) (node (lf 59930430971941) (lf 999913478498795600) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178765) (lf 122056797306916) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666164743) (lf 3178833) (lf 9445795936206219739228) (lf 22541666164743)) (node (lf 10920940896786378440712) (lf 136350046027806) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7449747535) (lf 9371954901322555981888) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 8707502790911056789516) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838725143) (lf 3211649) (lf 5838725143) (lf 5838725143)) (node (lf 1581231) (lf 139653010145376) (lf 1581231) (lf 1581231)) (node (lf 6241869851) (lf 1112473779751305228) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 87970459942926) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384602653) (lf 810742500255236140) (lf 51131384602653) (lf 51131384602653)) (node (lf 855787295844221082) (lf 6862963500321660567580) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338141) (lf 1044933530847346724) (lf 6510338141) (lf 6510338141)) (node (lf 141304358887647) (lf 8707800036183045177370) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756967207516209176) (lf 1026937276360065108) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222010401) (lf 7084387488397454164012) (lf 35738222010401) (lf 35738222010401)) (node (lf 61029942616135) (lf 1112519965682810988) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293461) (lf 120958896275516) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 122060555403356) (lf 1204357)) (node (lf 811043) (lf 1144039662764933220) (lf 811043) (lf 811043)) (node (lf 1728707) (lf 9150593961442522431532) (lf 1728707) (lf 1728707)) (node (lf 1621361843598295080) (lf 84671522357256) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 147336437276676) (lf 3277151) (lf 147336437276676) (lf 147336437276676)) (node (lf 1342130966965370924) (lf 136350985551916) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6107619411) (lf 1144050658216755320) (lf 6107619411) (lf 6107619411)) (node (lf 17248936145) (lf 6936714439023520940044) (lf 17248936145) (lf 17248936145))) (node (node (lf 101715631349897) (lf 15033524320) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702859460773) (lf 7822176175558769311768) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057693) (lf 1071933684510515212) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 140747018862606) (lf 8389615707) (lf 8389615707))) (node (node (lf 1302559) (lf 837768496066019380) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 1026930676807270430) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212113) (lf 14764703795) (lf 123710025212113) (lf 123710025212113)) (node (lf 14167680482238152835136) (lf 130852622024736) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 73733) (lf 3359031) (lf 8560226107782356140102) (lf 73733)) (node (lf 125906229436549) (lf 13423018008) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476249747592) (lf 8486529190285791756334) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 103363220307976) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593105864873598982) (lf 3244397) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11611185293) (lf 125356808634426) (lf 11611185293) (lf 11611185293)) (node (lf 5839151175) (lf 9298194964217533874272) (lf 5839151175) (lf 5839151175)) (node (lf 2007251) (lf 8117459182130410602508) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426501148690) (lf 1026927927625547800) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1564823) (lf 8412526029114077249560) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344076) (lf 999897533097164814) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889492573) (lf 9445453626350655242266) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357582479) (lf 1135009370007896122) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 1035937876733116456) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 17181892736) (lf 6913040483) (lf 6913040483)) (node (lf 3260675) (lf 8560289137286418513952) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 9445723872015111913552) (lf 4764852231)) (node (lf 15503515783) (lf 125354795368476) (lf 15503515783) (lf 15503515783)) (node (lf 1794187) (lf 1035937877941076026) (lf 1794187) (lf 1794187)) (node (lf 1639378441399517284) (lf 8560280116893024223240) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5704491033) (lf 3539315) (lf 5704491033) (lf 5704491033)) (node (lf 11745419407) (lf 16913072252) (lf 11745419407) (lf 11745419407)) (node (lf 8120967253) (lf 16577003528) (lf 8120967253) (lf 8120967253)) (node (lf 8389566517) (lf 9445732841830971326476) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521691) (lf 954870333990141982) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526425) (lf 8265105198911463276568) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 10738393120) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104127525053) (lf 129752707727386) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1318945) (lf 116561655914580) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 9298275998224501112872) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 1071971072536854608) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293453) (lf 140748495257636) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061028098481635332) (lf 3293521) (lf 9445804952201567518828) (lf 9740061028098481635332)) (node (lf 11342766217) (lf 13423149096) (lf 11342766217) (lf 11342766217)) (node (lf 5302181903) (lf 1008922878186094676) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538450182222) (lf 84671790792716) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429659287) (lf 10469531676) (lf 14429659287) (lf 14429659287)) (node (lf 1581225) (lf 136354877866086) (lf 1581225) (lf 1581225)) (node (lf 6107586587) (lf 9395658764) (lf 6107586587) (lf 6107586587)) (node (lf 974951) (lf 7305649321597894688782) (lf 974951) (lf 974951))) (node (node (lf 51131384569869) (lf 878304193461829676) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004372998078618) (lf 6862999529118679597084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338129) (lf 1153019921904435236) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099734106302) (lf 8560289133987883630618) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 106113677910169) (lf 1144030866671910996) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806492703664705568800) (lf 9297996777246626889772) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131407277777095) (lf 5903588682303826657288) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244315) (lf 130854501072956) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 122059079008326) (lf 286725)) (node (lf 123708011454621) (lf 1117015862219309152) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953559201) (lf 9371810775139363586092) (lf 12953559201) (lf 12953559201)) (node (lf 9076843046387410583718) (lf 8190984947447971807240) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 110512261111941) (lf 3473755) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168319113) (lf 136350717116456) (lf 101716168319113) (lf 101716168319113)) (node (lf 184724396580942) (lf 1026938376207237206) (lf 184724396580942) (lf 184724396580942)) (node (lf 17114718439) (lf 8707556834106585333772) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 13087653934) (lf 1253401) (lf 1253401)) (node (lf 417811) (lf 5829873772398985314328) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 1112497969007476748) (lf 14832853147) (lf 14832853147)) (node (lf 2023639) (lf 103363622961166) (lf 2023639) (lf 2023639))) (node (node (lf 121506572230797) (lf 1008900880973979692) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 7084387479601361141788) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 891816092325429308) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841401) (lf 8781713113267584204826) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1335431) (lf 3195179) (lf 127558247841886) (lf 1335431)) (node (lf 1351717) (lf 1135043453861691459) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 9298185928430976794668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 87970057289736) (lf 16712016101) (lf 16712016101))) (node (node (lf 774704907278172292) (lf 3228003) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3020201997) (lf 136351119769646) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 9298167936022699835476) (lf 14430134419) (lf 14430134419)) (node (lf 2105581) (lf 8117414146134136815628) (lf 2105581) (lf 2105581))) (node (node (lf 828750302635278472) (lf 16913031292) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098981675319574692) (lf 9371702677753190219800) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12839492372788973043740) (lf 1153057303689166860) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599019) (lf 8781541969884674048014) (lf 16980599019) (lf 16980599019))) (node (node (lf 18144022421519) (lf 963877534721294388) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899919622172) (lf 9371720700947792756776) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490593) (lf 16577708126) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249067257) (lf 8707755003485306273824) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 8781641079862801956934) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 139648178307096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745539) (lf 7084387492795500675124) (lf 745539) (lf 745539)) (node (lf 876643) (lf 120955406614536) (lf 876643) (lf 876643))) (node (node (lf 1204243) (lf 3211631) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 125357211287616) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951430) (lf 2023475) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023603) (lf 8560226075896518934540) (lf 2023603) (lf 2023603))) (node (node (lf 102815008776339) (lf 1144021517937393688) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543157) (lf 9371810764144247308312) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976408625308) (lf 12013748250) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68726792364093) (lf 8707601877799440515098) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 87421577519247) (lf 963877535526600768) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697948) (lf 8265105207707556298792) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789603) (lf 1044943977214443590) (lf 15369789603) (lf 15369789603)) (node (lf 3383707) (lf 9445795903220870905888) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 8781713142954398154832) (lf 13355786375)) (node (lf 31338833158153) (lf 94568603549726) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027432077) (lf 1035937878343729216) (lf 14027432077) (lf 14027432077)) (node (lf 15906726117) (lf 5682236762817187397644) (lf 15906726117) (lf 15906726117))) (node (node (lf 10182981046451145162756) (lf 3187075) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 131403384938639) (lf 138552693194836) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549291054145634328) (lf 1062947927477813256) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16712114389) (lf 9445795892225754628108) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237069837) (lf 963877533915988008) (lf 51129237069837) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 9298167903037351002136) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 846775147242684452) (lf 140202699579551) (lf 140202699579551)) (node (lf 9335178535360133824700) (lf 8560181047596826542106) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53330676293663) (lf 136352865214584) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 6862999537914772619308) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229092) (lf 1044957171353976926) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260687) (lf 8781641061171104284708) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548871) (lf 3326241) (lf 140750776959046) (lf 548871)) (node (lf 8265006124671624773784) (lf 1135030259721961539) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695649) (lf 1035937877001551916) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 9445363544462503018504) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 900812293645844612) (lf 3244381) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8560118005452542083208) (lf 105564659515436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 184724396580942) (lf 1035951073020133472) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773485231) (lf 7305631306099873546252) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214797321) (lf 13087801408) (lf 2214797321) (lf 2214797321)) (node (lf 1466515) (lf 7822122132363240767512) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 999876089398845452) (lf 14698569883) (lf 14698569883)) (node (lf 8121032761) (lf 108861181181966) (lf 8121032761) (lf 8121032761))) (node (node (lf 121508719763613) (lf 1116999921515298860) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064438813) (lf 1035937875927810076) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010313297) (lf 13289021510) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023611969) (lf 103364830920736) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597579) (lf 3326251) (lf 129757942218856) (lf 1597579)) (node (lf 55528894341157) (lf 1144050657881211000) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575395639430) (lf 9298276000423524368428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 8707583853505326350344) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7527046286980775231620) (lf 3457383) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7315234829) (lf 13423247412) (lf 7315234829) (lf 7315234829)) (node (lf 7852499029) (lf 8486511197877514797142) (lf 7852499029) (lf 7852499029)) (node (lf 1908945) (lf 120955675049996) (lf 1908945) (lf 1908945))) (node (node (lf 50031738724379) (lf 837753102903230488) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 900814493674995736) (lf 1564857) (lf 1564857)) (node (lf 139103053766813) (lf 738668412200583182) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816731) (lf 8781713106670514438158) (lf 17114816731) (lf 17114816731))) (node (node (lf 34636696870927) (lf 1135014320561684532) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 9297969753449839362088) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345375905) (lf 16577822828) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249050849) (lf 8560226086891635212320) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1105927) (lf 3309885) (lf 8781650087062056714310) (lf 1105927)) (node (lf 3154436131) (lf 95667980976156) (lf 3154436131) (lf 3154436131)) (node (lf 1679555) (lf 8265096207105371308084) (lf 1679555) (lf 1679555)) (node (lf 16846266603) (lf 130851011411976) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (node (lf 1062952877763625100) (lf 139650862661696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798001593970114710) (lf 1112466082901360648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 8560280119092047478796) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539944263818) (lf 837755297094647836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120705081) (lf 1135017067461705752) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 1112503467505221658) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067049149) (lf 7305757414586021543962) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122608365592719) (lf 1035935129564659776) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 9150593959243499175976) (lf 1564735) (lf 1564735)) (node (lf 59930430972003) (lf 1153030368271532102) (lf 59930430972003) (lf 59930430972003)) (node (lf 3260681) (lf 108862657576996) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 9445732885811436437596) (lf 13355901063)) (node (lf 10920724715757726105608) (lf 117658348077086) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1062970472298815628) (lf 8486511185782886891584) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15906676909) (lf 8117206980551277395980) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981059645553180676) (lf 3383707) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12953444525) (lf 126458870415456) (lf 12953444525) (lf 12953444525)) (node (lf 6376104027) (lf 1153019920025387016) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 8117261024846317568014) (lf 16980549813) (lf 16980549813))) (node (node (lf 6241394717) (lf 1135014319756378152) (lf 6241394717) (lf 6241394717)) (node (lf 94905178124558541550665754) (lf 6346391615862070296604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621446814) (lf 16577232932) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023726655) (lf 8117504225823265783834) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 87046201075363972919820312) (lf 1008922874092453972) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325151) (lf 9150395803058917769260) (lf 17114325151) (lf 17114325151)) (node (lf 1099008067021611172) (lf 1062977067421630568) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3195157) (lf 9445795905419894161444) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 9518817198302440767492) (lf 3260709) (lf 129756331606096) (lf 9518817198302440767492)) (node (lf 1335331) (lf 1144037463741677664) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 8412679162496524402732) (lf 581699) (lf 581699)) (node (lf 1621361843598311524) (lf 78074452492296) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1171595) (lf 3162463) (lf 1171595) (lf 1171595)) (node (lf 7181131821) (lf 123156845821996) (lf 7181131821) (lf 7181131821)) (node (lf 15101206733) (lf 1117018065336205412) (lf 15101206733) (lf 15101206733)) (node (lf 17248936169) (lf 8707583855704349605900) (lf 17248936169) (lf 17248936169))) (node (node (lf 31338296188937) (lf 14227767363) (lf 31338296188937) (lf 31338296188937)) (node (lf 4094074917) (lf 9297870665461944008728) (lf 4094074917) (lf 4094074917)) (node (lf 68725718605853) (lf 1044912087350706188) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284664) (lf 127552879132686) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990895282853224602) (lf 1144021519279570988) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221977629) (lf 8412670146501176623132) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510223393) (lf 13960110160) (lf 6510223393) (lf 6510223393)) (node (lf 70926620958785) (lf 122056528871456) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 140753327095916) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 92369177608216) (lf 125906229436579) (lf 125906229436579)) (node (lf 128107132035209) (lf 8486367060699206123566) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 8191093033839028895752) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1216014782356905990) (lf 3309929) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 59927477723149) (lf 138550545711156) (lf 59927477723149) (lf 59927477723149)) (node (lf 134155184283858) (lf 9298185957018279116896) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023669) (lf 130851279847436) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033204142098) (lf 954870333587488792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564851) (lf 9297933715856727310360) (lf 1564851) (lf 1564851)) (node (lf 139103322218653) (lf 16577052686) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 8117288053041151606810) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615247) (lf 954870335869190202) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472877) (lf 9150449844055423057960) (lf 139101174472877) (lf 139101174472877)) (node (lf 9445746397716005126304) (lf 17180917811) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162371) (lf 8560280130087163756576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 9445795924111591833670) (lf 4764803079)) (node (lf 15503515811) (lf 13423050780) (lf 15503515811) (lf 15503515811)) (node (lf 1794243) (lf 9298023806540972556346) (lf 1794243) (lf 1794243)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613))) (node (node (lf 5704491027) (lf 3424627) (lf 5704491027) (lf 5704491027)) (node (lf 7449600047) (lf 15302459492) (lf 7449600047) (lf 7449600047)) (node (lf 8120967255) (lf 9127223304) (lf 8120967255) (lf 8120967255)) (node (lf 8121131093) (lf 8560289126291302236172) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214830107) (lf 1116978477548462108) (lf 2214830107) (lf 2214830107)) (node (lf 12416622761) (lf 8412670144302153367576) (lf 12416622761) (lf 12416622761)) (node (lf 105784551419033653416149022) (lf 1112519960179884058) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527069) (lf 120956614574106) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843104910) (lf 1135014321366990912) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 9150620980841263448104) (lf 4228341791) (lf 4228341791)) (node (lf 64328745918501) (lf 1044949474772582480) (lf 64328745918501) (lf 64328745918501)) (node (lf 3195149) (lf 127554355527716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061028098481635332) (lf 3211601) (lf 9445804943405474496604) (lf 9740061028098481635332)) (node (lf 10920940896786378424328) (lf 139648580960286) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 5436465167) (lf 9150620994035402981440) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 8781289767206029213708) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3309953) (lf 10268893331) (lf 10268893331)) (node (lf 12953428137) (lf 126459138850916) (lf 12953428137) (lf 12953428137)) (node (lf 6376087635) (lf 806232303625043980) (lf 6376087635) (lf 6376087635)) (node (lf 2023543) (lf 8117288046444081840142) (lf 2023543) (lf 2023543))) (node (node (lf 4093878285) (lf 878300894926897196) (lf 4093878285) (lf 4093878285)) (node (lf 1126004373065261234) (lf 7084324429206577840156) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051153) (lf 1112516662316040228) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358756543) (lf 8781587012478017601562) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88521357631641) (lf 1117009265149542484) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567457) (lf 900822191598682156) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273252903) (lf 1153051258992459884) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326229) (lf 122058407919676) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 127558113624156) (lf 1335429)) (node (lf 11208532131) (lf 1117019164512288870) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 9298167914032467279916) (lf 1859779) (lf 1859779)) (node (lf 128108608659657) (lf 7674539163777948139528) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 147337511018500) (lf 3293535) (lf 147337511018500) (lf 147337511018500)) (node (lf 1342130966965354530) (lf 138550008840236) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 2105583) (lf 90169349013516) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278472) (lf 15033172035) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846777897163571364) (lf 8264898033328603856920) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725718556701) (lf 1071955127001006092) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 8117459183229922230286) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022454295) (lf 878304193998700596) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723839311901) (lf 8264916056523206393896) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490653) (lf 14765416540) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002361) (lf 140748226822176) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 8707800060372300988486) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 116558433779736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127556839325832) (lf 9150611976940543574062) (lf 127556839325832) (lf 127556839325832)) (node (lf 8255283307) (lf 8560136001704948105224) (lf 8255283307) (lf 8255283307))) (node (node (lf 86871016292486) (lf 3260781) (lf 86871016292486) (lf 86871016292486)) (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (node (lf 6376054855) (lf 9298276029010826690656) (lf 6376054855) (lf 6376054855)) (node (lf 2007219) (lf 8781541968785162420236) (lf 2007219) (lf 2007219))) (node (node (lf 87421711769747) (lf 1116976279800709144) (lf 87421711769747) (lf 87421711769747)) (node (lf 1368215) (lf 9371756720948718764056) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 1062947927880466446) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889492541) (lf 90170288537626) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606352326807) (lf 1135014320964337722) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971869) (lf 1117002670025932840) (lf 139100905971869) (lf 139100905971869)) (node (lf 6778806307) (lf 936857586157355078) (lf 6778806307) (lf 6778806307)) (node (lf 3293443) (lf 8707863089876363362336) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 8560289163674697580624) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 126454307012636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925259) (lf 1135017069743407162) (lf 1925259) (lf 1925259)) (node (lf 1639370194860933164) (lf 8707863076682223829000) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 5704458245) (lf 3252619) (lf 5704458245) (lf 5704458245)) (node (lf 16040452263) (lf 17047289982) (lf 16040452263) (lf 16040452263)) (node (lf 6510256153) (lf 891811141637423112) (lf 6510256153) (lf 6510256153)) (node (lf 7852564533) (lf 8707908114877520871436) (lf 7852564533) (lf 7852564533))) (node (node (lf 1946378253) (lf 878296496611885096) (lf 1946378253) (lf 1946378253)) (node (lf 16711688377) (lf 9150548914451132366872) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 16577200160) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872513900345131228) (lf 130852219371546) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18144022470681) (lf 117661167542358) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575599) (lf 9372062974519473537064) (lf 12953575599) (lf 12953575599)) (node (lf 134706081112293) (lf 1153035865829670992) (lf 134706081112293) (lf 134706081112293)) (node (lf 3326221) (lf 7674737337554715590692) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188972293469052932) (lf 3342673) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15637749927) (lf 116559507521576) (lf 15637749927) (lf 15637749927)) (node (lf 7449862223) (lf 1026937276695609428) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 7305604284502109274124) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546515) (lf 13087506460) (lf 10671546515) (lf 10671546515)) (node (lf 105564794618024) (lf 138553901154406) (lf 105564794618024) (lf 105564794618024)) (node (lf 104576584825608357357961242) (lf 12013633548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974935) (lf 8117306060842591354894) (lf 974935) (lf 974935))) (node (node (lf 88521223397517) (lf 864785695783780396) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 8657838175) (lf 12616958003) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099733975230) (lf 8707863086577828479002) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123705863954585) (lf 1008923977362178134) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575585) (lf 8265006130714777223212) (lf 12953575585) (lf 12953575585)) (node (lf 128108608413863) (lf 6936606350433440595976) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277083) (lf 140750105870396) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 548869) (lf 3178785) (lf 127556637229126) (lf 548869)) (node (lf 123708011454617) (lf 1117015860944044099) (lf 123708011454617) (lf 123708011454617)) (node (lf 17248559293) (lf 954873083708735532) (lf 17248559293) (lf 17248559293)) (node (lf 9076870068535266164902) (lf 8559919828922833928200) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261243017) (lf 3490139) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416524425) (lf 138549740404776) (lf 12416524425) (lf 12416524425)) (node (lf 184724396580942) (lf 1035945575461994582) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040911023) (lf 8781343810401557757964) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910025) (lf 13087703092) (lf 1677910025) (lf 1677910025)) (node (lf 1482931) (lf 6346382606463792283672) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 936847138179645452) (lf 14967070931) (lf 14967070931)) (node (lf 2039929) (lf 7305757407988951777294) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 1026927928967725100) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 954873082634993692) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321745) (lf 999902483382517820) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841345) (lf 9445795899922336022554) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1597575) (lf 3244331) (lf 129757271130206) (lf 1597575)) (node (lf 29140078370853) (lf 1135043458626453624) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 9371972904725949218860) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241481) (lf 7674566185375712411656) (lf 15638241481) (lf 15638241481))) (node (node (lf 918820095354028164) (lf 3309923) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7315234853) (lf 138550143057966) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 9150611997831264501844) (lf 1744981) (lf 1744981)) (node (lf 1941713) (lf 8560136003903971360780) (lf 1941713) (lf 1941713))) (node (node (lf 101165808427144) (lf 878294296514854936) (lf 101165808427144) (lf 101165808427144)) (node (lf 466983) (lf 6641602569237720039448) (lf 466983) (lf 466983)) (node (lf 12839492374438441811996) (lf 806229005224329230) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599003) (lf 8560280120191559106574) (lf 16980599003) (lf 16980599003))) (node (node (lf 34636831121423) (lf 1008913530995081268) (lf 34636831121423) (lf 34636831121423)) (node (lf 95509714830349899516968988) (lf 8412499016312405999656) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345474257) (lf 15570722920) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249067233) (lf 8781541979780278698016) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 9445723866517553774662) (lf 11074084997)) (node (lf 8412526040113757855876) (lf 86871887822876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876611) (lf 9297996781644673400884) (lf 876611) (lf 876611)) (node (lf 1007723) (lf 122054918258696) (lf 1007723) (lf 1007723))) (node (node (lf 188435) (lf 3244399) (lf 188435) (lf 188435)) (node (lf 130304812884133) (lf 126456722931776) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553951382) (lf 630578718045208584) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056419) (lf 8707800028486463782924) (lf 2056419) (lf 2056419))) (node (node (lf 120409073901723) (lf 756690503801831452) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639465) (lf 954873082366558232) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 10335739930) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 8781388854094412939290) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 105014032031887) (lf 1008911878976176192) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401632412) (lf 8412679160297501147176) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772475619) (lf 1062958375723958342) (lf 15772475619) (lf 15772475619)) (node (lf 3178761) (lf 9445804910420125663264) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3162443) (lf 8560289170271767347292) (lf 10134610055)) (node (lf 57728185999397) (lf 95668115193886) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906611405) (lf 1117002671636545600) (lf 15906611405) (lf 15906611405)) (node (lf 16980484331) (lf 6051171644292049518604) (lf 16980484331) (lf 16980484331))) (node (node (lf 10182981059645553180690) (lf 3219847) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 131404458745999) (lf 123159664394326) (lf 131404458745999) (lf 131404458745999)) (node (lf 1549304248956272664) (lf 1071931485487259656) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712114357) (lf 9445804899425009385484) (lf 16712114357) (lf 16712114357))) (node (node (lf 51131384569883) (lf 1008913530189774888) (lf 51131384569883) (lf 51131384569883)) (node (lf 1531963) (lf 9371954879332323426328) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 11006271524) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872510601273245884) (lf 8707755000186771390490) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 35736342732825) (lf 138551887888451) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325179) (lf 7084360466799689891884) (lf 17114325179) (lf 17114325179)) (node (lf 1062977070778040484) (lf 1112516666208354398) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293455) (lf 9445723847825856102436) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 120960238452816) (lf 286739)) (node (lf 1008911880453079196) (lf 1135030264486920288) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17248559265) (lf 1117002670294368300) (lf 17248559265) (lf 17248559265)) (node (lf 57731273498665) (lf 5682236760618164142088) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 900812294652502150) (lf 3277149) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3154485283) (lf 13423181868) (lf 3154485283) (lf 3154485283)) (node (lf 22549364817) (lf 1117015866312949856) (lf 22549364817) (lf 22549364817)) (node (lf 1144045712696983726) (lf 7674566187574735667212) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 270361) (lf 1638539) (lf 270361) (lf 270361)) (node (lf 1482805) (lf 8264843990133075312664) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 999897532962947084) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950943288) (lf 114358739402766) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730829) (lf 1135001673426501676) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860077) (lf 1117002669220626460) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555735073) (lf 13288529990) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590881) (lf 108862389141536) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1335443) (lf 3440941) (lf 130857453863016) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1144052856904466556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035271) (lf 9372062976718496792620) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016073) (lf 90169080578056) (lf 16712016073) (lf 16712016073))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 33538124849165) (lf 125356405981236) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184283858) (lf 9150593984532266614870) (lf 134155184283858) (lf 134155184283858)) (node (lf 2105553) (lf 122055186694156) (lf 2105553) (lf 2105553))) (node (node (lf 50031738740763) (lf 878307490654584856) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515687) (lf 7822194189957278826520) (lf 1515687) (lf 1515687)) (node (lf 139103322218709) (lf 9529876494) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816699) (lf 9445795893325266255886) (lf 17114816699) (lf 17114816699))) (node (node (lf 52228882915343) (lf 1144021519816441908) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 7084387486198430908456) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564942032) (lf 15972810803) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249018081) (lf 8707800039481580060704) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1006706695) (lf 3326269) (lf 8781695123058330501190) (lf 1006706695)) (node (lf 6912598055) (lf 98966515908636) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 8412670159695316156468) (lf 1794253) (lf 1794253)) (node (lf 16040943843) (lf 140746616209416) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161240211) (lf 3342703) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 14228717652) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 806222407751811080) (lf 6510272597) (lf 6510272597)) (node (lf 1859763) (lf 8707854071681992327180) (lf 1859763) (lf 1859763))) (node (node (lf 8043618171440365453450) (lf 864776894858919964) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825541145) (lf 1144024266716463128) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 990890334647713818) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653533) (lf 8781496940485470027802) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7010483411371519295630) (lf 1116998270033264704) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592303) (lf 9298167911833444024360) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520101) (lf 1153057307581481030) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293449) (lf 114360215797796) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 8781695135152958406748) (lf 13356032135)) (node (lf 10920940896786378440740) (lf 123155906297886) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5436465223) (lf 9150593972437638709312) (lf 5436465223) (lf 5436465223)) (node (lf 16980484301) (lf 8190993956846249820172) (lf 16980484301) (lf 16980484301))) (node (node (lf 2080579607) (lf 3441023) (lf 2080579607) (lf 2080579607)) (node (lf 1433773) (lf 136354475212896) (lf 1433773) (lf 1433773)) (node (lf 6241869907) (lf 806222408020246540) (lf 6241869907) (lf 6241869907)) (node (lf 16443547861) (lf 8707556835206096961550) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537319477261) (lf 1144021519011135528) (lf 33537319477261) (lf 33537319477261)) (node (lf 105016045559963) (lf 900812294920142876) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144036915530088606) (lf 891811143516471332) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 115457138711704186634747966) (lf 8191291202118238208026) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10625756967207516225564) (lf 1008922871206674499) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9371810785588751483038) (lf 9297969755648862617644) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 1153049059969204328) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 108864268189756) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 130855843250256) (lf 1106053)) (node (lf 303139) (lf 1117018065000661092) (lf 303139) (lf 303139)) (node (lf 811075) (lf 8412724198492798189612) (lf 811075) (lf 811075)) (node (lf 1621353597059760168) (lf 8707502788712033533960) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1269899) (lf 3211615) (lf 1269899) (lf 1269899)) (node (lf 1342104577880981538) (lf 125355869110316) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15101206729) (lf 1144039663100477540) (lf 15101206729) (lf 15101206729)) (node (lf 16040927441) (lf 8781370831999322030092) (lf 16040927441) (lf 16040927441))) (node (node (lf 2214797321) (lf 14228676692) (lf 2214797321) (lf 2214797321)) (node (lf 93091568025198314593337380) (lf 6420223625954293252120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057749) (lf 1112516660705427468) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933496) (lf 129751902421006) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990895282651873420) (lf 1116999921649516590) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311925) (lf 9150539909450900865052) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838113) (lf 13959618640) (lf 8657838113) (lf 8657838113)) (node (lf 14167680482238421467232) (lf 127554087092256) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 1089541) (lf 3473717) (lf 140753461313646) (lf 1089541)) (node (lf 99517413531813) (lf 94568200896536) (lf 99517413531813) (lf 99517413531813)) (node (lf 127557309112518) (lf 1026930677881012270) (lf 127557309112518) (lf 127557309112518)) (node (lf 9150634525732254580904) (lf 8707601867903835865096) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1216014783430647814) (lf 3178861) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11068532865973856010252) (lf 105565599039546) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16376365269) (lf 9371972933313251541088) (lf 16376365269) (lf 16376365269)) (node (lf 2056437) (lf 140746884644876) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426501156891) (lf 1008889888743620632) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466535) (lf 900818891721572376) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 936847138313863182) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019293) (lf 8560009910810986151962) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 105014166282395) (lf 1008913531397734458) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472861) (lf 9371810772940340330536) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564843680) (lf 17181335680) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195139) (lf 8781641058972081029152) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 9445804931310846591046) (lf 1543626759)) (node (lf 11745419399) (lf 116558702215196) (lf 11745419399) (lf 11745419399)) (node (lf 1925315) (lf 954873084648259642) (lf 1925315) (lf 1925315)) (node (lf 68726792478765) (lf 8707800026287440527368) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5704687635) (lf 3473779) (lf 5704687635) (lf 5704687635)) (node (lf 7449468943) (lf 15436677222) (lf 7449468943) (lf 7449468943)) (node (lf 6510272537) (lf 12013600776) (lf 6510272537) (lf 6510272537)) (node (lf 8121131061) (lf 8707863078881247084556) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236557) (lf 1134992876326379548) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 9150539907251877609496) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664121374) (lf 10737836064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527037) (lf 122056126218266) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627843072142) (lf 1144019867797536832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 9298194933431208296488) (lf 8523341883) (lf 8523341883)) (node (lf 13134604255219359170596) (lf 1062963873282097232) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3244301) (lf 129753378816036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188963496369373188) (lf 3244369) (lf 8707908159957497610334) (lf 1188963496369373188)) (node (lf 11342766245) (lf 94569274638376) (lf 11342766245) (lf 11342766245)) (node (lf 6375989319) (lf 9298276011418640646208) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 9445372553860781031436) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10671562903) (lf 10201096216) (lf 10671562903) (lf 10671562903)) (node (lf 1417385) (lf 136354743648356) (lf 1417385) (lf 1417385)) (node (lf 8255168603) (lf 806234502648332300) (lf 8255168603) (lf 8255168603)) (node (lf 991351) (lf 6936714440123032567822) (lf 991351) (lf 991351))) (node (node (lf 6241361933) (lf 837764098019508268) (lf 6241361933) (lf 6241361933)) (node (lf 9224227824150620029082) (lf 9150359765465805717532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329693) (lf 1062947929356861476) (lf 70925010329693) (lf 70925010329693)) (node (lf 140203773386943) (lf 9445669799132769419290) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677910173) (lf 1117009268907638868) (lf 106113677910173) (lf 106113677910173)) (node (lf 11806208975238779568160) (lf 8264979109117012951084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 61029808365639) (lf 5239505895649074839560) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162395) (lf 127555966140476) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 129757136912476) (lf 1597573)) (node (lf 15235063971) (lf 1135033563021803622) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 9371954890327439704108) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 8559982879317617229832) (lf 16712016103) (lf 16712016103))) (node (node (lf 147337511141389) (lf 3318163) (lf 147337511141389) (lf 147337511141389)) (node (lf 1342130966965370914) (lf 13423198254) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14698586323) (lf 9150548947436481200212) (lf 14698586323) (lf 14698586323)) (node (lf 1958097) (lf 8707601870102859120652) (lf 1958097) (lf 1958097))) (node (node (lf 87971199107208) (lf 15033983072) (lf 87971199107208) (lf 87971199107208)) (node (lf 9002857885867424759972) (lf 8412471985918548705304) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861204) (lf 1071933685114978316) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 8191246159524894654478) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022454287) (lf 878307492533633076) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 8412490009113151242280) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025212065) (lf 14764925020) (lf 123710025212065) (lf 123710025212065)) (node (lf 17249067261) (lf 8117459193125526880288) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 106501) (lf 3424567) (lf 8781587036667273412678) (lf 106501)) (node (lf 8412526040113757855906) (lf 123155503644696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127557309112456) (lf 9371972905825460846638) (lf 127557309112456) (lf 127557309112456)) (node (lf 893035) (lf 8707709954294892953608) (lf 893035) (lf 893035))) (node (node (lf 95667109314694) (lf 3309933) (lf 95667109314694) (lf 95667109314694)) (node (lf 12684992653) (lf 138550948364346) (lf 12684992653) (lf 12684992653)) (node (lf 103367511432038389123694614) (lf 9372063005305799114848) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056439) (lf 9445624755439914237964) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 1116999920173121560) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 900822190256504856) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344028) (lf 806234503587856410) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889361469) (lf 7305649328194964455450) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 105014166282383) (lf 1144021520219095098) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905906333) (lf 7896161319033439420456) (lf 139100905906333) (lf 139100905906333)) (node (lf 106993846205060452603936802) (lf 1112503470458011718) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3318163) (lf 8781650066171335786528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 8707863116264642429008) (lf 9597689991)) (node (lf 1384489) (lf 136349911810076) (lf 1384489) (lf 1384489)) (node (lf 1053962173263921290) (lf 9150593969139103825978) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 1639378441399517228) (lf 9445732839631948070920) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 5704687641) (lf 3408249) (lf 5704687641) (lf 5704687641)) (node (lf 12819226767) (lf 123159530176596) (lf 12819226767) (lf 12819226767)) (node (lf 8120868889) (lf 936847137911209992) (lf 8120868889) (lf 8120868889)) (node (lf 7852433461) (lf 8781695091172493295628) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093878299) (lf 878307491728326696) (lf 4093878299) (lf 4093878299)) (node (lf 12416524441) (lf 9298122867041077215256) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 936847139521822752) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131196) (lf 140747824168986) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342749213) (lf 123158725681248) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575583) (lf 9372080988917983051816) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132901) (lf 999920075568562268) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162383) (lf 8117459195324550135844) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92919001325703) (lf 3539287) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416524453) (lf 123156577386536) (lf 12416524453) (lf 12416524453)) (node (lf 6375989263) (lf 1035944475950366804) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538449985582) (lf 7674539165976971395084) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429642899) (lf 13087522846) (lf 14429642899) (lf 14429642899)) (node (lf 434227) (lf 138555109113976) (lf 434227) (lf 434227)) (node (lf 14967087323) (lf 9396215820) (lf 14967087323) (lf 14967087323)) (node (lf 2040055) (lf 8191093037137563779086) (lf 2040055) (lf 2040055))) (node (node (lf 103914654638235) (lf 878307491996762156) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 900818891990007836) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338081) (lf 12617932860) (lf 6510338081) (lf 6510338081)) (node (lf 9445881518900173848766) (lf 8781650062872800903194) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123708011454623) (lf 1026938375871692886) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 8412580083304722071596) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143297191) (lf 76974940848136) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293467) (lf 8117459208518689669180) (lf 3293467) (lf 3293467)))))))
set_option maxRecDepth 524288 in
private def p38574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45d28bcc09522e945de2c9848ea2eb017c05e517382de027a8b8c7dd10a221f4247516f88d202548b6c18b014d45ae01c809ca2d321d424751678e0a1c042b75165889e457e38287010acd453e19b86cf0c0510262c98408a28b06341094409a28a102423884751e3640ac8a785951f39453e035845322bd451e1878242a28b102423785932019450e01c8078881310248a3846f08e611d42b8844f1e1a402c3b9856b038216547c747fd91961ff2204d147228610248a2847308ea11042b8844f229e3c6478b8f050ee6165415a856b1de6066c0dc8ee902c6027c3e988e50fee0da409b5143a28e11cc23a8571089e450c2348e691d6a1dcc2b581c1229316547455143a28e11d42b8844f228645243b9856b0382458e2c391618b2a3e4a883c7730ad510268a3914508e611d42b884830132453c78c859508da113c3b985670ea63bcc204818d0f66441c29f514fa28e45843b98451229e0b8c347514f80d6453a8b0c06b228e11cc22985951f36457e0e080bca2bb454404e515b85720bf28acc745056a05ec32f908f013d455e32f840da25e22421ffc3ff081a0d0a8aac44d08a6454e186830b00694546847865ea29f1a1c862514d8b0e16547d9514788e211bc80284751e2601ac2299147017d452e39a865ea28f11c4239902908ea0b8c7895145a28a451a8a4c5871e21451e23385870b26408a8a2c4670d22450e2398587204145060e08568a27f21f444984870882148289ed13d227e15ec2c3906ca27f44f482d857320c544f62be85930b124162014c029003611ac056513b807e05a404d5139811a022c1af8120a26f06ec0df8342a26b092c2fc51338b1e123a898c03f0142423c32e512f913e22fa3d3c4590ad1156e39687010f4e156c3bc46838d06117a896c0ff098d20ee38083e710751df6380877ca2570c1c1ab8320a1af025c1b9c30906e5273e03b87df8fbe23943e3498f939e263c86b8a04a2530cc419681d8a24f167c2a05125809e448e04e87d511ce1f2403b487190e2112a890c09d223f121c864c7dd10a221f21b9c3e506e51c5637f87148f971bfc864471991ba1f2a1aec6ff06ba18bc38c511d8dfe1c6288dc7e12233239c45c50b18dfe42c288bc363216144463189110a22b03dc090436d86020db2889c331065a073a42ac85507f1273e4c789cea2231bfc1b08712a21f13e40d78134a21b1c544e3510b819204d2884c85b116d441e3728bb6a20b04d4881d0950fa5432631a90c8a203040487fc49d099124a64c1898b09c224a287ec03f013543ee42f88dd0fc523b644a88e510e521064768840a1f318a487450df8dfe0d8486f50f78dfe18b438950f58dfe437a877c6e90cd21d72853c6ff06c21b843188712945318c487248df8dd2237a4e3c9c71451275e1378329214e206a4e3c9c713ad20e61f390ee8f871f0c41c50f38e021c8c3bc50f182c23cca40fc8d1103d43be04b83090e5e0dea508c6710ec5275e4eb87951421282e12182cc864b0c1c19249c78f121e2c4e349d38e461d7a46fc6690ebd20d641a88de931f263c5058791138d263e3c7879513a507564c1878f131d07460e8833b03a939e60b08e78a1db07ac875c7d511ce2022874c6e90cd2178c873c6c70eb93de67bc8ecd02ae3ed2456c8d11159439637f86e706b21c4a871c5c10c09215642a883591d220d241dc72f0ef91f163e2883b06512076470881ca1c309643438606a1bf1b8438950dd8de20c8a86dc3090e021cbc369431f860e0c7a191c307064543660c6875ea1af1e4c51150d5855a434e31f865ea1a31c8c3bd50cf86be03ec0914bc1843a09723f8c8cb0fe12ede24e84b28ecf14140a5431d860e0c723b1c7670d6e1d8a2f6c3090e520de22f3c30906e50fee1e783fb0652429c42945c98dfe2f0212ac70304aa172430141278bce1ae42f6411f824e0cc408f4bb5976e2ecc3c48bb4982b305426a8c16a19b1bbc2f148b5809242323dfc7bf11690b2604982c908d601240544b1d86ba1c62418cbcd0dfe2c745e18bcc85b30b64194883111c220fa215c4190855432e37f90c986c21c62514ca29140a1e344e74b5d96ba0cec3bf44b78c3622e447388b0896312c435d84b6a18f0aec0544b5d8e02131c364877884a309443034b57a18e2d5c5ae84cf16c52f0e1b1871897830d8c38b4bbf977e2f245e684cf17852efe5df8bc509a22f025dfc4d509b62efa863cb5116b613445a94b5189aa136c5a850c5812a02fa861c2590b82180a860c6e30e2142fe04a80bd017e0234045810107d20d7c843508d81264232411c8e5104542f61a98410a1771f64447c8cb111d20ae3df882aa173192422f4817913e205a85bc7550da520964738824a123424441250b58a16117a859c05500f142c63708714a15f0a2c04650ad91d2234a42dc8e510b542ae40888e70f9142a618b83291066429e476883aa14b0a0404650a3821a07aa850c82311ca1f4a84fc05b016d42762f98c0c8f430fb439187a0a1371f4c84cc8e50fbd425e08c8342a12b23943fb50938ff2424647387e0a11f22fc44f87daa11b1194054508b8fae204e46e8812a113174c32e47a18e0215843d0877ca10f1c0c1288342a10b0f9c3978376a1070964304508184a2180a83fc34505fe08b41c98316851303ec263427d851209f41a1507d80da10b22fcc5bb0bf1) (ReplayFast.packedGroup 6 0x1ac061504d809e48625aec03f01392d4604e8001016d23d639783e706e923a60d7910f11cf002405a48e58b3e460a2fdc5fb0855238600580ba91bb09ec143834291b7016c21148d980d602f246bc0b700160a6246ac7832219234e02f90be91a300fc88247dd88de1f72465c46f0911230e37d913491471bcc25947718e022d723b7c093218d1c3e2708b508bf31bec2fc44bf8dfa12fa37bc6f70e1d1be637c8770884b1be43b74421882a108218bc41508490bfe17f8316884710542114885861246ba42cd1bd08de4132423c859108d208642c882090a32384442432991c20ca23e0c8510f81213e428884e905b2144416481990a22062400c85110011fd642887f48fd321443f4486791ce219a3dbc8e70f6d2046473881090d7228c43548a991a222a244fc8e911a5210e47488428b7f227c2df48b3913e23d2426c89f1099220e465888290db237443647b991ba1ee2453c8dd1165220646e888090bf237442f483d91ca20f23dac8e50f69229647288c2912b239444a46b391b61aca443c8d90d65221646a86b290df235c35945bf914e16fa436c8a50b7d13f644284fc90d7221c27e444b90da112a434c86b0895219e434844a907f21bc225483d90ce112a194c83f06511eee41e8328802b1eec00a47b78f6e00523e0c7c100291ef63de80148f731ee400a47b58f6a005288bc17d014e113c0a5509f88f6427a3d8c6ff222d0d763d8835ca1ef129489650d18e0243421b0c36121ed438638190e0a1c71c0c8714767812e1d9a5e1c6ff1785430637f90c0963b1bfc58e50c38e06430a128c70304a1053604b814c8293025c0a4414f812e053a0a8c09702a110b620c842c81870254061507d883241f23bcc7010ef10dee184837a86f30c241bc47818e021e023bdc7010ef5052e04b814a8157024c05540ad812602b2052c09301491c5e37f87168e271bfc38947118dfe1c423bfc7010efd034618680d086430c1c19046058e061812841c7032105182638186088c031c0c300507f8dba41fa840c7032101180e38186028c0f1c0c3034429883210a2111c30b044502f604a80bc8153024c05440a78126029a144c7050511131638284c4899b1c1426644c78e0a131a265c7050995453e362914ea14f1ea485348c98cfe155c464889b9196226a882c15d0192441405052478226491601c804f00ee1f543e452138a06484a921c28704f606dc0d98342a483046c1438088a47f12f4225842310d2239c42e523d85b62f0291dc2db0685233644f88cca473172c91bc63f055a44c291ac76b0cfd450627f859f2281489e2e986628fab239c3ea43d9881648ba078c05b082a1f243f0885d00ee01e405a80b7084603c41ec8249244d1f563ea9232a45f01849175233855a0272918c20b042602240e181bd081648be0318342a2db024c234916ca45b0ab404f522b8fa64892914c63b0cfd489e8a18077069f0d3c4eb5225855a0282911c03b243146ae0498469031646aa910c4d300ed487e2e98ad48fbb00e43ee521d822621f403b87d190a21f423eec09b0fba214443e8488a437026c3ea88e70f924866089807681230a2c047c08f002e024290bc441215b1d1429142e580aa47e2123c3290d6642b441e423f848e007411f40bf812a01a417280bea42b07141a152138a021b4a908c00f027146f68de847708f24182907c7cd00ed483614d91e190561ffa3fcc8e70ff1202e8f0880a97ef0da45fb51ff812a142c0e491fea4171f24904c8e70fa9481e02a9205807647e2901cff30e763ff2776c17902be3bb2842c3092109480627f853ca3ff052c01180bc97bf1d1432f4bdb97b62f3c3c48bdea3fb10f424c51fb8b96090a1bbc30907ca0dda8fcc11700ed47de2218441230b1d148c251f5959a2b0c3c48ac8a3e716442914f2b8e7a1d1479551f182ea05e476051ef893a1b4a8c2d1850cbd47b62548b2e91a7234c35951eb8e7e2b2a8f3d1e7027147a60128240900b228c40251e7801e0a728f2c2cf0336030245fc73d0cbe22fc44f87db239d478e2e5865ca3c3232c3e651df895214828eec0f72271476e08b807ca3b315fc85151d7821e00ec07251d5804e117a8e9c52123a3222c43a48b99172239c43a5171a2e202728e7c175013d47363e487ed91ce1fb2880c7052201472e08780e48993159c382810109911fbe46e87eea39300fc75451c7819204e203ec03b00f9463e04a91670ad202f424e918e86eb0c241ba51c583d21fde3fb88e5100d449e27f9126a387017c022808c901b214440650ff8e0a43fa060c09501814706344856aa37f0b3c14d51bda09a40fc23e9038a09b11cc238904ca377032407151b98b1232928dbc4610b5212628dac03108bd441e2d291068eef1ddc2b551b3808e046c1428090a36314b422f51af8e520dd28d6c41d0da546ae02280a6a353045c0f94bb1821a01d2424c8e710912eb65d8837f1759469e2bb8522a34b208c45b51a3807601da425c8cb109546861b483a4a33f21443ee519d820a01da8cdc163013d46660af8136a32f1104885519580be43128c9c8cb1015222e473888aa323097c044518f80ce13228c6c7050991462e04a916f002e02f28c4c8750b2a123a8c3c8b911ce45a28c2c8bd111e148a8c1c4ff0ad5460627f87730b3a15aa8bfc58d091d45f62cc848ea2f71bac3af51758126)) (q (ReplayFast.packedGroup 6 0x451e8a380e8a81b4824a06941390ea121aa06c0550fa61f5c42d87192819504610b87b6a43b00ec90e540f82260392a06c07709ae108aa05c7e910f9502641e8872a80f03242799280a8030a9ca00529d81924a72a02c19f0169500e2c78486a80318fc2e9865d27e6206640c88c0a7ff495c31d8868a7fb21cc24253fb807a4ce49fcc8cb27ef1f4443e53f589fe159a979c03925e54fce10b8230a7e3217c43b53efa3a2149a9f6d24900d24f729f5c8b911954fa631f91190cb9423e32e908f01394f9e01c93e591964f8e864809ca7c313cc43352c781924b1a9efc1c122594f7689682e3226e102c13f82fca65f00ec99753db8076183c85953d9a1324f120ebc50b03ad4f5e3f48870a4c3498441f53d5a59604e29e9d2ff0aa94f4631f8871100220b49dc53cf87a60b6297ec47925f94f3691d93cb839602f29dcd3b902694f2631f883ca78b016c9e253c7890202d29e2c47b016921a642f8868a7871fa49a253c18c7e219a9dfd17507d246529dec1cd22e94eee31f8298a67b053c99e814a91a7019446953a9808a4ea29dcc00f05314ede23493a88b231cec2c88526a76b0d2437b53b385ae427a9b7d36f0ecd4ebe9d780e4a763150429e86eb0e4a1b4a9d7c00900ed4eb606493608e5f1cbc1f3877aa75746bc99787e2a753061405353a7839245d29d2c2c301514e8e44188609017202c0f5520f81ca1fc490753a18fea21c29cfc7730add4e7602a803b24ae4abc8fc539b911e112a9ccd26b2122427a8cbc03b009e47e43e487c70ff242648cb52e38ff24b8a8eed1dd01154e5e2678422a6974d2c05c539590be1fea94ec41500b6067c3db929ca72701d4187825f0479234e21488d308554e468cf80a0a71f0404265538d8c7619729c5c4f326c215e484a9276a71313e49c3c47d107948ee05e923b21894e163fa8892a70700bc0628243061e038a9c0c05f24994dfe26981eaa6fb072c0e68342a4770fa491d537b808e017c8525379894a46329bbc19b01794b0e2bc92c2a6eb0b3c8625373833623629b8c03926d34da4172527d85ca015423b84bd24f94dbe0e3936d88be053c3988374a6d713fc29d53698f92482492553678336030a999c03926660b9211ac23500694d961b688470d654d8e19681d2a6c3068c9afc4f902694bce0b492f323f14d763218298a6b7019c0348342a4af11e492b5215838e48529acc8f502a14d5e47a856ea6ab1fdc0f5529f89e6067c94f8134a6a7009412142738f8a206c13953518c7e0ab414e90a1013d482e90582e4a39712a48e550b9883242e29a7c2a501414d360d481eaa697464c3f25343821e4d0a9a4c06f06854d1623f9344a32f067c8cb80b4a68f03240725345835202d29a1c11f14754d0602d847b033e055c84dc0b52136026a99fc0c502a142d6324809721694cf61f28884a677047c0868a30a67309a4859533786ae049299ac117249d4cce3e49331a41244ea997c71923f14cb602280a6a65720ac3de532988d60b0c055532781364c963f887d8a6471fbc3fd52f78dce4bda990c1af11a14c7e25e9310a63b17cc643531b811a0094984531988fe06bc05c5317838245e205fc0bf226e45e298ac4f922154c4e2d58540a62311e42f98420a61f193432586d2a61b06e40a5530b819205748875309847a09042f08320a60f217c4465305897a108a981c2a524d7190c10b926aa16f119c22f85410c9a42da980d2130da6193422f52ff90ce225a97ec64310cd4bee30192f98d9a131a977c47f25dd4bde1ac8714a5eb00bc120450d8a1a1b4a978c04f0072120497852b180aa11e42f992b0a2170574885521b807205dc90d52f3a416026a978c2d7218e044c4e752ef835e02d2976c2a525d745ac974c7d325cf426496952e590561fca971c8970aa94b860058316a5bf237404448d78fb61f4c415909911ad4b763da92d8a5b7208c96cc7d301414b5e1f3872f0f014b562e08602a5a7120488652d18142428414c52cf817a019c1a152cd893a131a965c7fd08954b261498138a58f13e4438880102694b1692d8888a58713b429050978236425a945c4ed25154b068cf809aa57f1f4c04d52bd8f721fec09952bb8b124ae63858ca2a56f155495ac89b10c14ace30c82290c294ac68a18317255f216c3e352ad80920aec05252ab89420342954c06501154a9e3b98566a54b44bc3de52a38192058409a43778e660dda950d09901694a7e3fe87e501694a763f080b4a53706dc94cc14f252f0dd444286c90d6e4a562598542a52702ec8488298a523062c947c46901554a3610b8298a51715cc2905289a12602ea943c06500694a160688034a50713e406492818c7e085c93fc7c110e149f63e3885b084549ee440888ca4f320f445b5273a4e60a6293bc8890a4149d69178088a4e720b443852718df22144477526f881e0842936c6c9231949ae16b8298a4d3087401a52678cbe49962248522978317fc5e051078a16441a931c11911b94986466867ca4b74254279925b0269497e0bb809ea4bb0ca4477525b802220f292cc4f3238d495e2f98316a4ab0c5c929c67d24a32334431524d808e4932927c04f00ed4936140808887b30ff41ec524b8072026a924c2e32189486625e88daa37b13e446851af809e02d289ac2ad22d544b617180c0a21b013c882c2d7016d431e02780b6a17f) (q (ReplayFast.packedGroup 6 0x111400884472ada0da4ab9c7ff2ae320ac14e556f83120afc052556d86d2059c09c556b88d24ea20d9c0cd0366052aab4ca8914ee559e1aa831caacb0624052556384f2087411e55258c865492ab0c5e10bb61b4aaafc70721ca186430a825f0b9608fa464c0bd218a066c16788c8aabb21ec43988cd112a155c2a9819b0972030c21682cf2ab717bc340555983f223629dac5752769555e2448409091d555616b89ceaaa711cc2389028aaa31d1431d9150aa9f11cc24551b5812e143c1b891b491b711ec46d52138b2a045ca8448ef88c61d6c2d4818d0ce615042f085db24251be647786f8aa9b18fc1558369089620fc3fe882b0272003ca4542cb88d60b2c055554ba3ba45e29e1d21900b64f0c432554988ca1dbaaa3c055097a4adc211554589e6056c09a554382e615e4856c4ed215955060b780a0aa7f122c45c865c91b7216c84c805b11b602d42fcc4b92989086610c85f8aa7b119c22c86670a8554ee02a8316aa73166c24c5537807205c49b443ff817a0844033806907fd54d608084c6aa671ae425a5531836a2362a97c465293144e6045842901f644e2960d2c1112554b60e088d8aa57440c04d54bda97a027a9e7d3cf05392d262af8b48aa531194996534980da4d22a93c03f013643244655449830a5122a92c76b0cf50dae1b58246aa47013c9794c6389b6318a246c593091954863858c80aa3f058c47447c580a61f12a8ec5970afa3ef2a8dd19310f2121aa8cd11f0135545e20c845e96130c5458451a987ea46a2a8ac01b0ecd544e7fc816b1f3154460358428aa1f03ec8c6550d86760cb4092550b847e3f5a8dad1b5029d54260278475286b50d403b5507809e448e01c9122aa0b0c5c9f88488aa0711bca80c595090d53fe2c18486a6a74d4c04454fd821e28f2a7dc47b11b553e602a87b4a9ef11d424354f5835e46baa79c17529e30abc05054ef8eb61d642f154ed8a5e1bac3ae54dd8ac23a7e1f6877e96eb3be478b85d31e290e7e234818f01590e6626384d6871b0e641cf838d18890e561ca838916e20dfc5ba4389872a0e0c1c48be697e7013ca14807897cb032401f94dd02710e565b98be5072a2fca5fdc18d078d2fbe0ec8bef05520a8c74f4bef855607660ec8c0317de0dfc5fd41d983b22fcc1c58be683b30e141cb8be481f303dc0ec40f581f203d401a54eb88ea02da4e7c475009e273c05b54e9831a1d4c29f54e790e61222a72c5d31d6123a684a909908fe23a2a71c7fd10f1538602d9466a9bf090c35c8320990b12f42e98c84a9bb1ff4a6dc7d90141536638187010d1d535e379832295272a5454984d51535535607e80348167013c05954d38f861aca1fdc24907f5534623a80b88177016c23d80baa99f40440d78f0ea99b15ec9dac471091932be23a8488993f1b5c9da48eb8f8623aa64ec04f00f12d5e02794668e1f174c6b444d9a126443a26bcb5709b21c3c26b84d319451c3e64f84dd195d136626f870f09b23272a65c63b08e620f2950c04f25421f4aa64c19b09721562a04d4090915531e0e49178a98b066c2b454c386ce04daa60c16509e604d2a5fc177290652f685d8520a97713cc29154b989da11c4433454580b60c5a29fc53f089e1512a5bc465014d52d62c38486a32f05548cb54b387d20fac2b5548da4124264a46809aa96301149d254af8ed6155aa56c18f29570afc05554a98036029aa53c643055a19fc05094a5a33e233a8a8d1510141528e0c08766a463066c0e181bd01762374167923103ee0bf2a50c50b037215a2a4fc2ad2379527627992a2a93712a4945549988621262a4bc801112552560da80bca92706d48bc549181860b6c84b529ba536052aa47c7db0fce0274a46c0010169522e31f829ca91310141075487890e521643a9209290700fc0bb809aa903015421153a588d64e92a3fc23d04821894872547d8efe1de419686b70e2951ee343947984b2180a393c50b0299094e01a915304a60d0a392c7250e4e117aa3bc66b0c4e178a212c3db084951d600b8025048951ce0df80c08bf710cc03285faa8e311a40c5853ca11f01042e9908ea8df1c7c1b6546d80d64312a35c79f07d61a248684bbd8d0a1dfa341c6830ef51b0e35a86c309652eee376912a977351ac5de8bbb0c1a2ee2a35d46b0c261844649546b9932183c64a546988e212144768552a8cf11d4244940b016d469e27691a6a8cb06bc27c93d70169518e27f845ea8c30104159809ca8bf11cc24453ff882a4ffaa2ec05528b7516c92b46178c2e1efc431545ba7e2232aa2cc2bb0159515e2c68484a8ab0614055476f80921dbaa29c7a70ace0fb43bd42198432093c14c545185fe09bc40f8836a89f0704108544d89fe15a2a25c1812893141429e54478b3a4a9a998d33110e91f7e3ef91aea88b1654a1a91f8a887467c89f5441807250fe0b8809aa87b1c64172543b807650e623794378b2a0b94a1ad3f7090d50ce0c59328a8630d9ca17c505029d50b638c9222a85701549115429a5421f1aa13c16509e61482096c825241218fc1568867013e0274096800505395096225888f0a3d508e0da820aa61b142c98652dd854a085c96e541f807e0574064809b0fa61f5c42d87ef283d50860c09414a83f108c9cb84d701c950760e080bca8374a2c276939aa833070410754178d9a194aa0ac1b9041d) (ReplayFast.packedGroup 6 0x1a7c81986af206a1ab481680871b5636b45f98a8d059e0bbcabc8eb30c8648c421890d920123c5c385847900be45e433e88c5118e209442f88a7062e108430a800b097a172c14c9027054a072c7eb923b249a0d5c11f52318d5a40b435790350e16021c54682ef0d5a1a7c357808f2af23acc816903317e62f0c64c8c0f21c20a940328fd7008e023286cc481059e40b4218900900b6495c43287e9016d2a3634f9033232a3c5c16b8a8c98eb31d43c68cb8951b465478b80870d3e40cc356902d17e643647598a8d011e10c4804805b24ae21943f48481016d436624095492af23f5c15082d70c8649ac64dc67d119f20b44674bf38bde17cc8048be788622f86032842a951b1a7c35686af206a40b45e1870b151a3e642cb8b9795b2125c5774a8da05a40d43858bc32066465478b848102322a3480f84610b5246dc21890090be6016c18b88650fd22bbc81a857d204e13fc5cb819b0ad243fca87853b0a7a1aec36490d8972f402402d93c720652e0e2e08600951b144c81a902d0236447425881770b121c2c25488b59946080c5cb427d854a4c0c850925e810f2e0c13e90150d3e40cc35786ad05ee0bc45f38f17116a392c14095791fae3acc0438a8d00b6402421882a505ae2f82043d01f206a40b404392b0951b09f480a869f20661abc81a86ad205a2a347cc82fb17e6084c10484970b46537481390cb0ed61c2c64d4bf3916a392c5c1827d202a1abc3568a8d1f320bec6d58dad17e648c49218f5aa4632a347cc82fb04fa405435686af170622d47258bf303f2066c0a9869f20662f9c78b8481203e40d417b8dab1b5a13cc0649521026a1ff43fc87e5112e48c48139145295d2fce80f9035205a084425890cb092e2fcaa90d01f206a40b404292b18962432c5f9c4a92a4122d65f38f1704fa405434f90330d5a1abc5468f9905f60bdc12f804f17e63acc8468465116a02ac01b8fd702a606240be8ff91eb6032418a8113239b01ec8e680e297e7013c2409035205a097c01c807917e61f240cd92090136054c10790cb092e4abe3858ad897cf2e0c80f827d202a1a7c81986af206a1ab48168a8d1f320bc4862946d0182070402690090336409c92b8479228a13b43b588611136155a5c1c27d202a1a7c81986ad205a1abc5468f9905f60bdc178825f252216a47598b831c9600e45f3821103364ac4804946d1e2e12045f950cfa55e01ea5f3ce4b007216a481a902d04be432c3858ad9087a51b478b848117e62bbc0cd857d204e13fc867856897072e0c04391b697070a047eb828725223acc2d49035099a3fe418e82af062a2fa45f38beb0f961e545f6427d9b5a36ac5468f9905e209f47258b831e2e55a475982811fae562e02084750912562643a92092b0155a66d68dab151a3e6417882f704fa392c5c18f1708ea0a1c14082fb008a46ac052956f203e054c0be8ff9063a3d6cab48a8d1f3209f472591ab2b0f161c80f556989e6121443a888b0ff2148c92c873506ce0e3c0ec427d951a3e6417d82f104be36ac6d695691e2e51b4804841508de0154ac3848910ea21cc43b885b112a1c64a9d85ef2b1215c4ac58209033607040dd81b5037e409c7ad827d09f240b4433855724ae18e43b4868f2065562e082807cab13097c6d58dad0426083c082835f226e01ec13b803d1fad561e17895691e2e51b4804805508de2a347cc82fb05ee097c0a987dd1d664a440c4817d203e3fe47ad836924b200ec3fd87fd0e3221e403d8485020a15c48a2944f204d55a612f803b15312ec618a8ab4953311d4027848927ee01e2546c2f104be2a6480a8a8d1c9655a478b8475091200ec02788770e322ec2abfc017218955a6862804d00d640244658afba65e21da546c2811532405417d82f705e2097c57d80652afe431478b85951fae122c43a92090ff2560c7598045014a02a4234901f2b0a3fe4ac38a8d152a0fd481a87ad153a0e5cab45587ab0a3fe41518fd6ab0b060c7ad819f01925512ac1c0412b030a9404e557f88ea560257dc28b205a0a040938fd71532405417b82f1201211bc57d869d206a1664247887310b655fc2f78317009a016cac0d0c51e2d55fe21b8ad7151e2b54116860d155a28a456c5143879e0b6257dd02d201240cc1288ab18be610dc56b4a9985f60bdc178825f0d5a1abc34f902d206a40cc8a1900904a217cc5638a992afe392c1408fd7024e2bd41168ab114522bec3ca8aed092e2b5aabfd0b3006e00e48468eb2aafb005c846557ba32a3c5aabcc0452119450ea368f172066450c72584312aef0b5c54f5143a06651b478b848104be013c8a18eb3211a00dc03c92df8f8e464684c9104a28740cc8a192e70f8d42ce02a90b3255e495a8a2c5750aee405435790349707017c143827b226e030a5c0c4f311a11336202914485eb0114289837d265a54a405292ad089e40541508fd702f24b7c18a82f502360c7425884a917010bd67eb831502f20a841be8dab1b5a46447ad81b3099a237417a81b7041113360d98089004601940a7814b20120f940dc8375204e1b2435b84cd064a12f45c1519180860c5410b80c909e655b43ff87fb102e1ee4117804d23214b7e10b844f088e55d47ad92df06ce0a74414888f0b0e05e422291dea5bf06cc20a900900ca36ac6d6814d037206dc81392df02f215d40fe8952aaeb)))) (q (q (ReplayFast.packedGroup 6 0x1864813941d2a5a013480493f900ed18660e5857b2029170698b820d8af6409a102cad308ea122443a9209007e164c2bd809b206a409c0a9815d081e50547ad41e7809e00e4244887510e621dc90490990e32492c05a807702a6066c082820c83bb072c80a808703ba40b434c81e71e2e15c42478873213240cc2398205221a392a102c571091e21cc84c8875241240cc23985c1011a011c10245c1a066013488241e78ae2072c80a848f10ea482404381e71c96017c9bd808d040b3f5c02295831d65079e2b881cb202a123c43a9209040a3e6430c901f03ba40b435590350d32170456083f503ce3fe452a924b031e3aca2e0c57103964054247887310b621ec46681dd205a1a6481984730d560bcc54f946d2012015418b86790b81079e81a81df03ce29ac51d94dd15ba1e2c3c38ad90f622b6a30cc20503ba40b435581cb0a2616e22e0d03315ba537406082cf0c8619fa102c5710396405424788752412077481686ab0d32081475985c12906407a2e0d0352066167c813876b15ba53743b888d915a212f480442058ae2072c80a848f10ea0774816869920661aac102901f2356392c08988af147508164889035040a3fe4ab78017283a190ca5c9026840b144c1be873f0ec62b6a0eec1dd1c96072c04382051e2e017c92485c0840b072c80a82051d6615c4247887524120774725860b010e29ec30c804d0002023404e80471fae049c1148ad48c33072c80a84750ae2123c4399099016e186416b90328c33021c0ee8e4b011e182c41842058ae2072c80a848f10e6216c0ee8e4b0c16021c022808d011e29ec026805f00ca3c5c804847524ae0c5c81986110d3a2f0c56c41dd8ae2072c80a80870c323c5c23a804f091e21d44399209213202dc16781dd02a608149258eb314f60bf4551c26905763f5a53bc04f240908160ee81cb202a186478b804f0ae2123c43b8719040a48147cc490f9d660aa47fc41dd8c323c5c02781cb202a11d42b8848f10e6426405a88770e32243c082819b010e07747cc8a7b041209a417c84051fae2a3c7fc92ad05523aca0eec1dd14a9243e02791a29163067c7ad48af83fa080c06080bd05de005c05248318d3a2f0c95790348b83182c2e047e785c644b417e819b07e207ba30cc0870c320b8c34e90350e16182c8628017004a29ec56c826921ca43041218fd68c33182c0e580870b831ac43d7860b14f62b64309861115aa2b5c2e090c328da18020e5c6ad0d5e1a7c81690350396392c4188619115e156c78b82df0e161f9c2d18f99022e2b645e18a3a8fcf40d481990270efe1dac56e455b8396392c027869f2066120445782f305de0b3c30c849510621abc81a86ad205a021c4898ac1121e29ec05b82690fc21f9c3f18fd72412233438c95491d6600e403b88b10c72026c22f81e70ab63e6456e85a30ed6409a458ca7b205a19f43088aa515b122be41881cb1c961a7c3569033115e4024a3695771e2d22be819902d083e17cc56388650fd222bc9d98f16915f4314034860715ad186641881cb1c961a7c81986af206a1ab48168087154622c480484790be62b1c42e8863241223343df8a7705fa22bc15086430c3219ec13487690ed63f5c81382bb05723acc7fc8499007248c422795411e2e15ac0e08f9894ef0b3c870868118ca1e3464648b1954620c40e58e4b0d3e40cc35786ad010e2bb4177849908ca1184759901f15fa3c5c035842b218640b44588fd704d20a9453b48b1a06a40b411f90e50e1622c257ec039059e120402790c70fc21f8c9048719013651040a98f99233a084a576c8310396392c34f903315da0a8424c946d08ca3c5c9758eb295db2a8c04382fc954b4394860823e954720c435790350d5a40b424c8461203e2c743858589191d2a3600b91e894ff009412a842a90631abc81a86ad205a1c2c4184a79807a4ce2457d033205a40242f98ac710c6233423c86430cf61e243c58bb318da184c30085c118d520c624b81cb1c961abc356808710620bbc1799035205a22bc458826921ca4304a8548b195de2b243c68793160251ac57f48318d5a40b434f9033106217cc804808728da3c5c45882fd06ba490a458c6ad205a1a7c81988310be64024a368f17092e1abc81a808705f222bc30782d71546430455248af950a29fc53c87110f261b845434831892e072c725869f20661ab481686af010e2a3475995491fae09a430c88b1115e209442d8ac7201220c415082ef28da49ac78b4ac788f254ea418d035022620c42cb85891f324a4480f4a8d892e072c725869f20661abc81a86ad205a00e45f98f170902013c56382cf05de0bcc86387e10fce1f8c90487bf0e32186403b8269020a026c7eb81532abe084c5468f98958f2fcc78b84970d3e40cc35790350d5a490c58e911d0e220cbc35c86e10c062bf4563879315d9490e16b8aa4a46340cc24090092a7621943f492d297e7125c0e58e4b0d3e40cc35790350d5a40b40438bf3218a51b400b8025009a01a4804860724ae11e443188cd0f7e186430a82690b963f5c121824121ca0be463a86430cf52fce24b81cb1c961a7c81986ad205a1abc04382cf05de0b7c32190d920122fcc87290c10e2208fc35c8fd728f609a41528ba097e740cc5f99034a1b311e4929953a97e72a347cc952d204e1dfc3b5857d197d2a362cb8aee8397) (q (ReplayFast.packedGroup 6 0x1dfa950c3e306f5266e39a838b133526ee23a92a1249526c60219406933726c44cd839713754846411909505360a5c2249210a757233443d848aa117422c11953a78ea615029a7c33d05d14cee3798bb68e2f1b9c38b441187be104238bc3590e2d4ce61ac86e7063d4b4e152912088b716a429e4295812e024c22d429385260a5493f445b8322080c22d8196a56315c42454bbb880a1d6c5fd445b88b6114c1ab818d06422eec379853a923f106420d950e9237247c48d8034a547008c05e529982d2027a947c70b15dd1dd63ba81c30ad5494e5e190cb011d490e3e58bc3011148c646d8872919f160c46751eb833652728f4d4e3280547460238319050a08f28d4c6430cf9468e0c78bb2a33b06140565145a13221cc465510d8072441604e90c7a41221d4a2f46d38eb21b4a636c4ff18d941360e080c28f8b01443e24c8f80d600d2636c59b0ad531ae23f94f4976701245d94c6580920b140544bf3836a02f4011911697670b140564b1d90fa203456dc16d21452a9e3fb949c95434fdc2474a6b80d62364214819b09721552530c5a3093129760e0918a94a70d5c18e49238b2a0832467d33109151f9e08781ea87471b3417ac22300690a3e3218217054a19f4467829883ff01ac43d955d119a112433d41dd80ca02320e5c2e3232902ce02d9256810f072c80a80b3010e1222059c47308ea11bc8198f1715464022043c1cb03ba021c05990350d5610fa059c2f51f32021c72581cb202a02cc43e880d15b63fe42cc91a8810f294c0ff8eb3008a0bd47cc8adb1ff202cc0e59015010e407c234818501521dbc7ad82a11fae0da402183152312037606487ed0ff2212407180d3826607841d14087839640540ff8eb301662b6c17a8a5d1eb63e64899887d101a21d4445858f0a263fe40438a6b154240cc34e87e7206a1d8c5308f1707ea1cfc17981ef03e6248c54e8527154e02c406e828f01a61eda550c1ff1d66011456d82f51f32072c80a913310ee220443d88cd0b1e144c04384730c862ecc33e8b1d205a1aac53084b105e612a45504bb3859e0b5cabd4b1d8bde17cc8048065085a022425c810509521392535c8250396405415082f905de0aec7eb8a610d3a40cc93586431e2e51b49d39009204e1054a5c4a618a263fe481a876307ea47aa529c1ff1d660bd47cc8adb1ff202cc53582f905de294c526919507ea3c5c81a82d70d3a40ca52ecf99226621d43fc8ff901922926279956c85eb2b6c7fc81ff1d66072c80a82f502fa062c7ad901f149221d424493b5119611d481390092a5a3c5a524c4f301921fe4ab648afa3a2148a17ac1ff1d662b6c7fc80b303ba021c9568a491fae2bf452d822914960be41778a53149a0bd47258269205a1a64355862f0c4240cc81a8a5f14ba0b5c33c87951e2e298452c94dd115d0bd68d582f5203d2b6e05981ff1d6607740e59015010e0afc56d8189255a292c5248fd70452296c57ec627024d2b6e15f8f9914d6063c0c1901f1eb644cc2c784f310ea21f43fc880d2b0a4a8c78b819b11b240243f3841525fa40ca535cf99014a011499d8e4a816707fc75981dd03964054043815314d62b6c15f80b31f3205b4947901e95db013c9d540b382a60afc05280451c96066c20280ab25220bf4aab901f059e21cc0b090991eb602cc0da8f1695b7054c7fc951302f2057c80f8f5b08d245b428281b700364a62568c6c90d6e12ca535c15314d63fe4a89817902be407c7ad951522d929ae0a982bf15a23e642028a6b041255bc0418e4a94d700ec5354ad182a605540b68f5b203e1d9c234801b015929ae038901505fa082410782cf020a29ac4e78f1683ff07740e5901503fe3c5c23a848910ea21cc43b920921321c645688e4b00724132568d13b1f32072c80a8475010e36ac6d6803f29062d7404d901f0542054c0ae81751eb63fe4282840505fa0b3c84f80b92012066c2198209041e05342d583e30d620b7484b4ac188ae00d20ffc1cb202a07fc7cc93310912232c2398aa5a01240cc551c2e328d90836998848e83ff072c80a80871b5636b4106857103fe392c98b805f204e11c4242887524121fe455180c305e60b7c16d9097270202241048fd7006e054c9a74aa3a62e2a8c81341ff841a15c40ee81cb202a021c0388039091e21d44399209112a492c04e82a1115e066c0ff81b503820bf47ad902705c6059427c84712066407c2ab85ab0ed640d2457c1cb115d29ae0fe88af91b210e2106c1cb202a22bc01c820d091e21d443b92090e32492c535810500ee015480488d9036a05747ad4a6b82a6084ca1184051eb6058c7fc420d8396083480a48af839640547259317204e15ec0e590151c964c5c8138471090a21d43fc88af262e409c02f8a6b1547066c0da93151eb529ae10882f3018522be725805f1b5636b4418c119023648ea30cc88110ed17069988488840b015c0d280b483bb08147cc81dd039640542ca8ad2840b07740e59015010e08147598a7b15a6170478b84750c32407c94891ab22da062c17c8e4b006e084c107804f020a066c3b8d42900ed18660e5901503ba161c56945c1839640542e08e4b0c32409c0e0918b2b0d18660e590150b02451481a901f0d564a44551902c840b07740e5901515a6081478b820d8b82392c30c820d0382513c17980c08c3300e40e59015020a) (ReplayFast.packedGroup 6 0x15bab49c5872cc64ff623993fcad2356649da568fa99a4fc4982556591721212162c2c52ac95a3638287010ad95a2e39a84a70a7d5a263a281670a451e8e3d190d0ad0f06d4a51568590ee5332b41c4bd13d5579e023811b2bcd198e45c8662a3770564086831523755a0642d9556acff1fe49b051c5834647149d6567d8c3a10b2b3dc63b08f220f2b3cc63b08f2219ab15c10f2c5559de27993c0910f12e4a40486b90d6221ab3ac2ab2c8159ce0878b46ace31cc41bc566f834613e42ab566d8bfe10b2af7c15906d257bab35c15f238d4d9e0269366acd3161c24756518e8a499e31d865e918705cc93348abaca251b244fc89f1156230ab33c4f327a15936415885b2c9a0a62b32c3b90485598e27994caacc313b4aa650ad89da42b2b2fc4f927a948369068132acbb08549dd565b860e0c2c12156598b86117a1aac0032a8908de11b835507720c72857c003215d595e183830b0d7a1b3c2f18242acab10dc8ee5653850a09e41a15651859e591ab27c4bd0aa959360059304ac9703dc1a15649abfe21ca0a2c0fd0289591e31f82a72519591627981672a99590e017823c85cf073417390bea54707249518150ac831cf432f563fa1ee00d2290c4f30a4158f631f93f32c772064330484f909e2302b1cc00f01d514860ad8520a33b11a48ce563789e6500ca658872ac6b0c6411e5633a806496c439563188d258be0c285050a8558b631d9628ac5705ac0f94555834613e42aa562989f24b2c9d64843aa861d148ab47bb86da210c3dd56278a0a05329e9c4ed0af24f4ab12c1870a7d588e0cd90be828b0f940a281d29e6b017c035843c847705740b481771e6908d611d8234a5eb006c97a5621812a106403588d928da117c86185630859587e841842f0c0558760a8830d019e4c3ab0dd0bb01414f2e03393caac3313cc0b28522ac2f0724061802302a1585620c843b1225584e20283caac2301a491d560f85be0302b06c06b11b206ec91d560b8e061c14035842cac1306d40a6553d88ce54f4339560788e61232b02c2df037e030aa6ac085011d4f8ea3682df05b654b40358085086610ac214808f0e060a243689096a10f4f8c24448d38e0610b2042d46d05be23640e5805f05160a1c4698085085610a48a78101210d234e143828b28da0b7c16d88d90832072c02f809522a6234cae9842d0e060954a6a5603886e02329aec21726b94c062339300ac0311e4a4055ff88e257f627c883ca8eb08fca3a95fb85e243129c3c4ed0c864e1aafcc10d240a002407155f780aa495aaebc27f2bad57d6239846f208957ce27984ed1edd57c602f93ccabdf13e40d18136abdb0c34184814eabd7072405e55e9830206d49518766abcf0a14044450d8a1e1432af2c8752769578e2c18471223d578638584e8abbf20b443e55dd887e10aaaedc1c10181576600f80330479575e18c823ea6634cc4a2f52cf8d6e1b1c2f45137a26e4b3aaead5d3085a10f2ae9c70502020d0aae8c3c3027e0f2aae7c353082155d6233875b031a449a91ac47d2469535602f809511ba0214a6a5563902608caaa8c43726f5545623c9514aa8f0ad4aa843fb86960fea96ec04125b9519623f9464a53b11ec94e529f82b64a7a8c7c8d9231d544e879951296a311d45a8552588ee551a9e1c47b27850e3623e952487130e341c4545788de500a990c4f926412f960ae8be4a11f0acc847538b88e6515a857c15b271520d621a90ae86930d2441a499b861e266a3bac5a50ee955060099574a43311ec90c519b807255022dfc2b52335105e20b85be90db105c436544f8692513aa74c0472ac5151623d8544a95b16aca74546f88d252b292cc46501550f5e1eb946ea20f06e488351a382c24962461c60f11851ec623491a28f571eac3d854d786ae535aae6c0fb21fd43de38290f686c31b8c1b055cb8c860a72581c76b159b2c0456687911605572603284312149571e28281810a8157160fe94a2ab8721d4ae0c59529ed56fe3ad9262ab7b217492b55bb85ae0a7aadcc577295d501e0239406ab6f06dc1fe820eab6b10c48db55b389fe167c29e55b19056522aad7c7f1002956b602280a4ab571fd443e55a9821a038aad3d2e501c5542e415950aaa7711bca9d52638a0a061c2a1408bab4e022c931808cab4f018c030909711ba023aad2c1b90a1605fc0a555a38afe12f423b8554a14b011c85255a186c61c52acfc475296956762ca87e6a9c7564ca7193aca273011403284312271566e4098826a44348842115599a78221d2acbc47d24c15656294845eab2711c4a7f55918972139aac7c00b23f156362768522ab0f117c8d6c41b23594dbe00d801f26dd4eb60aa93acab0b44fc3e887f5275d560e086934782aa4d1aaafc03d2abd55ee3728710aadb222c88c852108921972ab4c2ad27cd557e1349400aabb13fc2cf88daaaaf0154982542da85a1f5aa21c587290605dc2549442a89309a401e8a9886ef11a4a244147828e0ddaa90c47528051f7e3ef9204aa2b016c9ff4c9f89da4e1a41ad44f106a327a9eac3690c864f52856c575299622248565269883201bc934530588ee4c12a89c77f10760f841e3550b8fb60272a7ac6312195513e36b82fe863f1bb418f54298a6a16e2a11c0f702494a9631f8217254a1972a0ac18d274d501e1408240a7f31b8438853c787d6))) (q (ReplayFast.packedGroup 6 0x1dac2ca810f08e618ec20a84bd2c525bfca348e7b10ea21dc276911911023ab493384e5030e5a2ab9cd73928d95e8e7458e9d1d4605ac18a86ab1d6e5c14427c84f2e215e7e356979b2f225e7cbd18fceaf4b085cae557a38d5a18ec1598f9102d202843ed882b2f435ce48ca579faf225c5cbcd4bbd85be0bbc5de8c1eaf3b0ad41598fc8af371a8c043557389f2057c1b482170c860a8cab991c6af330aa41528fc8af2f3fd47a58fef0c865e3abcac31504655e4e9ae8fccaf2300fc0218e9caf1f1054b5d508b82ea0c5484580a0acc322e49c64c51897a2efc1158c50850f0584b30427b84f60a1c02f960506725e361a09136af17125c656578985565c4abc3d1e102655e1614591c3008a017c0449175222a0d5c15d8627047d5e0e177823eaf03223ca4d577f832a166c0e951ddacaa0b7c02f91dd03a610dc07b80850111595602f946d2caa030a679ccf319e20d0abbec0472e5d5dee2cc8484aef31fe444b8556a7a712f49e95777859e4d72335c6a3057a4dec21b866b28d937ce529808e973f30845cf8611184537c66f88df306855c2e0da970aaeeb103c2d58212ae0f12f421055d78c4e575ab10c76b15e547ee10a91fa9ac70a946bb4d619ac2358c1a1466b85021a8c023972f27020b7c16d805f0396025421b960b11b203dc1a18357047e430c3358665085a5c1cb1084a3098d5dce3ad84ff08ce10dc20c845f0c961934301837b085a157c260853b09661af437995d308020f0ab83c437024210641ab845f0cca08fa6bac8cd0cf535ce07b81d28b930a84b83805f2c0a4dec0e5808f2ee20b6c30385c91aea425c1528d72aee3017c06181fb05f9312e0a8814b02fe0dd22e4d773212e1af436785c92ee12e2e6258b8b01c231f26bac2a51ae95dce35a86c10dfe5dc62f48bb8aedf0f941bd56bf8eb65afabb6c2b30c7644c2bb3c2a52ecd5daebb3913aaed30284bb3d0a126b95d963a996be8da71d3436957638bce0e52bb0c5390e4a117cbafc75f2ebb1ae4329575b8a6a04fc5f74fcb855a3f2abacc2cd05f904de0998137001e112414e43a587ea0e92babd74b25e9433686686cd09655d560eb814e982b305461155e18b2657827e5c2a91f9546e639f91b8aea71624af04ca78e16329aba8c1b90b46083ab79c281151a08fc926830f2de55d3eb7d823cadcf08fc97a96e6ae9b12043b8574b84fe09dc1a15749836e0dbcb1348e7833e239caa2574783361dc2ba2d0a124d55d0e032843108512dfe18a8b7e84af094c12b834280e708bc004807301c554f6160953cadc3166cb7057418882110c8f3573f86ce572ab9ec73f234d5cee25e8cb18afa1dac658540d88de5032b9cc2cf251948062cd92009f970a947e557378eb6119c339573586ce1cd41e3458d8b1a1f644479618a95f120427c81af295d54f63ad953c90d712ec435573383524f12b96d7051172581a16ec2dd2e595cc690495c2a3a305a4a9345c5a7022364a3680f705be04848e883190802575c2e285e30d6e1ba4ae8837b07855cbe183830b0479077621881dcae5b0b841a15659883a5962b95c16901414fce13493f2ae5310742e3845eae4f42c438a86e50a855a5e1839696ad6b0434b5a572580d609dc2ff923cab1f563c14c41e3813a482443a87d3213211d489291af03c653dab5ac07d2d6a57e2b91c2b9030e4bd43b35721842e522ab8fc5cb2e055c7642d87d2ae37045c2cb971982ae43ae0f590eb01355c5e1569104ae2b05a4afc571386d2522c0078132ae231cf41fa83a6ae1f4eec00592f2ae1b1da48fa878b0f1a2bbab85c17f04115c269c48872a5b34e1c0bd92d8ae0f017cb0281cb2c1651b4a6a842b05b6453c84b57058e7a499ab81c2b92bad5c0643d945ea2b710148ad56ff8b0212126aacd531aaa0d0ab7ec73b24cd18de2f5863696e30c545b856fb8de244aab7cc44b2def223c29252cb89f24b2c98556f58506011cb635349a692130c21656f3820a03b2b78c63b0cb55bbe2d484610a815bb60ba8ff08ee3013c3b856eb89da147ab74c65d08861212b73c3ad029d5b9623a8caf281602e2b71c36717f55b8627f88daadbf18ecb6d56dda5ee090ab6dc73d22b95b664128298adaf447c05056d58a821bac3af86c909655b4e16782fca193432405056d188ea421ab67d6cf04252f0616e8bc0ad9f03dc10756cd8b561332b65c2d711af235c04e56c982a6066c10756c788660772b62d09724e9551e0bd9546ad870da40b1921125b15b060b891f38e7647cab5fc505030e150220bc21b082d488602a9220a6d711842cd936aad7b057404d51c180d607048e0904cad7705749c492d8a3f35a7c8fc537f899e4dfa8a3c00f042a451ab5cc15703d556362bc958cac4b1d4cb1256b786d2484205fc05f2bce02fab0bc50b2c2d5ad612f830f047d5ace3b487b2ac4f0604b1356b187a6091ab04c1810a0a5822b57c1772d5b1cec8a856a7833606d47b091bd207140ee23b95fc9f5b40ec7d693331ca954ae0ab952b2d4d190632084f710795aae2828150ad53002418b56a782ae4d82b52c6e90bd55a662399698ad47032c064886aad43063429f569786a60d0aa53c76b294d565e27c9596858b01241624bf3ad2e2fcab4fc00b27755a76089816101c95a6e2cf84ff0eed47062cf84ff23815a6631d867cad2f005ca4a5695a31a) (q (ReplayFast.packedGroup 6 0x4acc38586a51d31326e1678eab1d6217cc23c86430b2a4eac33e48a19002228260ac0fb182a3f3c2398f891fae44ec90486a510ea5dec7ed4c15854a20c25f7c4f918291d66468815d08921d625c0cb31263d2a4e321950b251920c6bc888311d3a44147e74831af220bd402f8bef08e620c4a368a931d623a2cbbb8217104e2e0440988810bde10b425c8595021e139c306861104612a4ebc8910490632fbc23982f510623ac475485f317024652418cbef05ea017c86282cf152620c47c79793214244ea5f7d7911d563e440b48bef28da0b3cbb44bef85ea2fbc8ca4c15897a568c95a931097df404c80085f308f22e061678b798c86326c9ae4b33abc644ea598c85f2d0920c623990870002516a07dc0fb028b0a9c1568e9c81f703ec178919481f75e4417a80fb11da11cc0a2946d059e2a4c418863b0ba64e3445b88232e712a4e7588fd52ed63e5a0a2c0fb028a4652418d0871d390666757913b1f29051617a88ed08e65e4432a8127059e20c421b82ef028a174c6054145a10e3ac207dc65505ea072c8ca917905b60b7c0a2843117ce5444a6a860301f6574c36686b90d8e0d6c1ab84c7298e157c1bd84990d5e0bbc23081930eba0f041ca8f4b24063a8c7c6815716f1051617a9195059e20c40e582db0c0e19540938145011e1abc17784970332174c1d18b33182e55ec26e8c1283333e5c0cc810f1661051e75890071f2e40c4812847902d2529a0a2d179222a0d8c1ab80f705ea4654167883103960b6c303819b05be19540938145028e074a418d7910c763f5474e8f891f9a05a423c85f30eb30284a52867c828f1abc17783a3028e06642cd96668747174c5cf41999f2e165c81841479d6240745c08f58828b0bd40a39179222a0d8c1ab835b0396465416d86072f221954093805f012a531c41881451faa3a747c48fd31f9a05a425e80a12e3a4c420a2c083189a44541b1819b0caa049c1778497092605140cc85d31829051688a835b06ae574428281870a7a1d643a683c1096646b40a283a2833318ec0cc48318c760bbcae88735106245440b48bb91f2d20c65dc8eb08333401c7cb9025203a105423c93d2828f45e488a835706b6072c8ca82db0c0e0b7c32a805f059a1abc549808d092e124c0cc814722ea3fdc75188311f19051e0cc9179012a531c626814683335e4474e8fc92dbe3f6a0a3c655059a44541b1835706b6049c5f784b103322efca488147072a3fdc7518f8d1fe6174c0b6976c828f05140a3936ca92325d4115898697df19542828bef2daa14f2628c6c90ebd2fbe2828655059a5e44093863b02a604fc6288bef1fee3a8c8e1c5d32ed931460a986550e6a5d848a894e5130d2a4e1669179222a0d8c1ab835b024e006c00f808318a22a4c8bac1912ec52a4e1669179222a0d8c1ab835b298e31348ba85b3152545d6166809508c2141424c975b26d931465dc8ff691db404c7558f911f9e20c62e981692ed90bd602f828b11da0114044883105e92ef684b82db23290bd614588ed2386017c02280892d8e20d4a588095177a0a84054844d089e11a48ba91950962445416782db06ae021c35585b927c611cc8b1848510f62334914876918a2159ca8786cd094a0bd2628d3e30c763134a4894cd10ea21ec62888cd246a4032a48c2a71fa54f8e1538fce977b23b4a588bbd010d4326021816b21912ef614588ed2386017c02280892d8e20d45de82bf28de02940a9818322ea46540cd9115059e0d5c35586270b72524423993e322c612144c2966710e6598c7e8566797d62e741158c16a7c74f8c79e5491a002403c7a9841508f2599a5dec05f11da2ef4af59195008a52440ca94e385de0292a48c46905de02a29f1c4731e6616549ae8cababbe12125dec05f008a20d414596c7238602245298bbd020a31346558ff52e5a1aac8154cab8c760a2c02296c7195655ac23480a702a64f8c7c794e31ea14f8e20a94cd10ea21cc3f6885b27124c1479e8f4b00020024864c31501c532ae2d884b1299a21d46288f8f1fde210c8014c51882a1aac313862f29723f4489e84bd18a232aa626c0fb09952ef631d8f911f9e40047f8841508f205ac18a8bbd00be57ac8ba97a11ea6066c41480c906d21ff40994bbd9f2240442bf96291ea655ac2d884b1201e12a462648ed80be5e6c31d8bbd262e1ab49f188ed1d3a3aac7578ea9082a533443a8873104a4e2473d81b528d2030c75182b12eed23b6bcd82ad2f362ef4356931727c618ecbc890c928d252440e586ad262e4f8c42c805f0d5623b48158f570b260574b6b48edadfe0b3c061819b237a3d447af857b097a581c3b588ed0ab14b6e7ab935d02ba4b6ab7fd6ff2d163cf2b7fc15d2d76028420a87db10565e4ab45d35d2bbe5332a48d01120025e3c7a95469880a017cb0281b529225c2a864cbbd00be5814bcd86552f220a2c35590c9212e0b6c1669770a193017c356946927c64c5c1458089003618ec86496df2d5e3fd47f78ff3082a5a1cb5d8f4aa1933ff4815817521925332a34cff12dbe40625ded79b2f3e3a74153979b00be1ab4bcf8eab08e63a2c74e810f0b2a5e8c3558eb7177a57ac8ca80bd1cf60b3c0cd815526ba20a44118825232622dc46281ed24ce1e1c9144bbd80be1aac75b86ad1d563a2c2ca8eaf0b6e1daca348ea928da10cc5de842aa8d3) (ReplayFast.packedGroup 6 0xa1e0418d6d00be01041438da52bd646546a482cf02ae0a94bb44287810602146cc960b1b2211e46b680412b1253fa042c0832c1636448ca86ad059e35b46d48bcb250a3402041c1cb010636c404182871526454c02f81cb1fb2402c75a946d010a52c402293bf059e0b6c04490332d8e0a9c84b9647205e3e6c41588230ba6165443d88b72dd1454e0e5900b202e3ad4042804503b92a4e143808322a64c5c0e58fd9201640a446c819b036a0a945495153a2a60a1c041805f03963f648058f9b11b251b40cd82cf22760a943ed87d3241220ac84a8875251a11248858f5d2bd6564c8145153850e020c0e58fd92016405c020946d08620b3c16d86a729aa0a94819964710460b7c84b87d32e563e6a40cc8190cb932ae86492e52915234615388d097df165408784852b5643225dec4f925c6442a468c63f0ba654fa143c1cb01063f6420a88d11d6a52c4022903317de405c2378bbd1f364c5c8d5956f17e640a48108ffb050e3d725f7c1cb042e52c481982a7008a010c02f91952af220d416782bf205e591c7fd85d3104e0c54ab14bbd8396085ca589033054e011420a805f08de2ef481493cb2bd64ef48ca80bd11ba3d74167819b011203240aa93d12c8e0414279882720421fbca3790c91ff52ef6237863f082a58a47ae956b204213b493982cf232923460e580831fb245e40cd82a511a23e6c98b9493152640a2468c16903964654152917903360b3c02180a10fb61f4c4158895251a11244688f5d298e568c8144a93a37a3d72467c17724be1b46bc087d88107017c04a80831ad21b446c6841928da454c1678037008a33f41528a928da3017c6b486d1119e33f4022915501520bbc8ca48cf9b2a017c4678da3283a35648ca913b059e5d9a467c41500be2ef46a288cf1b3a2fbca4a8d5897df105489d93870fa5233e18488cf2c1235625dec0430c860a94b5d48cf88f2233a368cd69232a1b449428cfc8da346548bc819b059e107c36583350da20ce40e582a526ba20a4415889b0fb6497c6ce86af1b6e1dec8c68b8b1b46166c9fa4b8b88f21dac2be84bd0ab10bd60b182f496ff068c5f742f5808253c2175cbc3197109ee2bf84bd195904ee23c90868107017c04196050276011413d8bbd011109ee02f960504f6237209dc05f0106581498b813b232a45e4a4982cf05b6066c0dd909711ba023c21882eb200a3f347548f51042e0a9427c910b0c86478414c42eb88f210540419493262e0bd41758eb11d5e2e2c73d42eb88f210540419195059e524c98b82eb0c862f2c7e98b7f1e792f2e2f98479051d20c60ae8f5485d7020cbc882f519563f5209dc2eb010604ec74e8fcf262e3f347e988d9299a066c0da88751e7a1fe498a413b81060bac5e592b11062017cb0282cf05b6425c98b8eaf1d52190c46c94cd033606d443a887b1cf61fe446680c909f204eca4e923506d23ab475b96cd1d454ac602f8083262e4ac4a3680c3033606d48028f51054a46f2958c2cf0086020c98b92b111b2401432182a529265bfa958c2cf262e06d415280432d164b6a5e5c04300be4c5c7558643042e0a945e580a10fb620ac14c82cf28da5a9c0614bcb82ea05747f894691ea50bae95882eb1796020c98b8b811fa54ac61758fcea3bb21ec9584b8b8c862dfe27c8869263d172631d85d30cba22dc45d912f10b6229c43d93110c2a135424242eb85ea020c20f843729262f2cbc8931700be2e2c8ee82eb0b92030a175c5f3083e017cb0281cb05b6425c303808f05d60a9460645c980be020cb02931705ea06ec46e808f0b92425c0fd81f505b6021c17e82c114a62dfa8eeceaf17023aaa5bfd79702ea2dfa5c5c5f3083e017c0e58655054e174c0938c0b19260bdc17786070c02023c061832f0d9a1ae40fa84b306462e2a655d317204a190c15296bb1eb251a4af48ff725b240725e5c2f517963ac417a8fd501064c5ca499025200e3d6446c82a5033646f25e5c2f51faa105402f8083262e0bd4bc88eb1204a190c15296bb292a3d62041c08325f232ac04194b11fae4db46558083008a52c417a805f1f9e049c95996551f1211cc46c8085059e1654087848510f621dc46688812d3217bc21684b909ce183430891dd0abe2f2a9b6ccab05ea3f52655c08319564be68ca928585de55e2655ccab010652c40434cab85ea020c65580452962017c0e58095024e4accb2a841911b2021416d8089222a03dc1b191dd2bd60bbc94282a707454a1630182550d9a4a128eec04500be021404488d901ee595416d8419039602548ee92f9006a04f4a7152f984aa088c97c842c995752c4816901308e618ec0228f972caa085c15382cf0b2a32ac14c52b3808a017c21b954a99371a9c75940fb8d4e3f5a041c08301f6305635380868107305474e8c151936020c418d46d1d51020e60a8e8b05be0b6c16782f5182a326c7588eab08e620c415080fb00be072c04a936d279657acaf880bd11ba3aa475986a51cf6190c1518595021e3adc0aa8ea30e164acc2f7842b085a020cbb9855f011212c475683630952328a959c67d2566229c4634083885610b4bb980830abe064c587536d85be305475582f51d6203ec0e58eb31d5e165408786a51d6e16dc3bf870b0ed63a5665f8bc316cd326e8ca82f501f620c460a82cf1d6217cc23c8c9b1d2a190c33e88c7114e))))) (q (q (q (ReplayFast.packedGroup 6 0x10c0878217054e083471d8315043e209c10a88131c92174c119421f854e085c31d8479082a4d74ae582cf06d243140608e1b002e066c9db81c91c8a4f4c723421582d620a442597110d52393a106c2bf28de12c48f68e44839701747e784391d56043c9f18b2d057e3fc418a8b37064a0c741a986b70dda0cb45a18375169a0e1459f408580ba047c32a841f010a3e247128f9102261ab421e8f97024e174c5a5413b83923cca07bc05d1c4a015420a90c5059e085c9ae882710be1ee498280c91f2a57ac799408580ba020c31d805d02d24ccc71786ad056644c42e98e4881074ccc721405d839601746d98085042a120c09d805d0106072c3359032810b085432a808502760174041937b0502011c9c0805f0396402c7cd88d928da10cc07b911505b60d5c2ca820d1d6a4ab43b782bb08d208fc11e85c525aa087c0ca9477085a57ac35d84c6842b021402e80830396402cae49016810b085402e81cb027602143ac9032842b04ec042805d039640cc3539016827701740e58db102750216042846f0906107c02e808326f6072c7cd85c110de3ad2042c05d01064e04140804703963e6c80b919522f2552416791151d6a0d5c15692990fb620ac9dd821505de08f202ec0852c16364402e833309060214b0580830502011c02f96030d4636b2199c0851b321a9c6d6405d8bee120c23c841501064e04199805f262e0214b0586f526f60a04023822500e233146d296030af6533443a887310ee4f04440805c8bef18ec20a8333262e02146d28d99232a1ab4a4982cf1b5235242f99596866702141998341010604849c045598c7611e433e88c5118e209442f92e1277512ae9128825000a4eea042c083010a0a04023937b152604ee04193810232017caf3923a810b04ec241808501064dec14080472702017c2ac84ab1d160b24956876f05763e640a98469232a02f49df8f9305b603dcbc28343086e0d5c8b184a90b8a08fcaa78f8d0b9621d4155956c895704ec2418085010612ac2fb8bc78592021a2fbc5f7010521bebc284368bef19ac75944ab8106011c14080850ab212ac32a813b09064e049bd805f039617dc956876f05765e142349195017a4efc16d80f7068610dc1ab85c5047a08fc0ca821f04aa51dcaf5842d0d760a222fbc65501064dec140804727023aa446c946d0866445416783570b2a553c43a8d6d05420aac2e28ea28ab35cbc15d8cfc895702142ac8415027611cc042808326f60a049c0822500e25e1467f8cfb0b2a121443a887310ee59e4440805d1d5e57c48ca83570c4e5e0a02ec85b0c16105420f81050a8e12f432084f5260a313421084e500ba17dc255886f1152207c2eb82710c4e2f1a09dc085010604ec64dcf912a923a2a09dc0850276020c64d866b2029326e0419549193504ee31d8655010a020c02f813b1b0645547559001255a1dbc15d84690b8a0654af5915320214556ae495491d51454e041813b0caa3aac800876f057611a42e2900f1fe242b615588429b07021409d855988f2105420f863b01064dec1408047270210dc8ca91792a920b3c88a8eb106b60d5c2f9867d24c22314463882510be4c7c92b8eaf0016531c9dd829f1cf60a84155836709e608f411f8ea307863ab410f94ee8277020c023805f106a5e14755408582760214241809901064dec14080472702017c2ac8f8f11b251b42199115059e0b7c335835b06ae3e641568d6d10ea53341778f950b8a57ac8ba8f8c9adb4464412938d23f64eea6aed30f2e6d04ee0418281008e4dec09d8a93acb6189c5e5413b810a120c041813b266219ac7cc4759890619ac041413b8106017c09d85591f2a57acaf882ad232a3ccc167815d007e5b0c91b971f1f19156699880848277021415694cd10e6216c982800102750216042809901060a0402393810eb246548bc95c9059e0b6c16f80f71b1a3e3c1a186a706ae47240b4855920111d660418281008e4e048008f9111b251b488a82cf0cd60d5c01f8169202a156691282ad246e1f6c2e5882b2cba090a1f9c7d70fde5bca143c3f324b902160428479083e0a1c30585f30ab246548bc82cf03362a4c3538f951f3200fca6382ad0eb23cca5e5d72f057a595a549d195059e1a9c04385f308f218ec33e88c524120ab494c4559aaa2020a143c083050e46548bc86ad059e0b6c6d390251f2e4df4a6386430d4e3d6401f8169205a0ab4b618ff72e06172c898428781064dec02f8d9520264044af595f1232a3d4c35182cf007e405415696c31fe20ae4aeb41478e8a3fc2042c547083e020c9bd9381189a02143058437083e072c305919505b6181c0419179033617cc9bd931f10c2226c5c586af092e09ec7ce40858a8e107c04c808326f6021421b9195059e1a9c01f902d0d5e051a042c083008e017c41a8f91010a0ab43519014810b15fc321805f010a030c0cd92990c8612f423c87db0fa620ac42d8895260a10842ac800b0cf20a62042c2cf007e05a405087db2c9a1f4a041c1cb010636cc041960b1b2210540428d99050e4c5c6d28a931a0252c402291ab2ade2fcc6d68da11b0635240b090ac9527020c1438d6d00824c5c6d2960b1b22105432182a52d76233c6a495e91b410a1e041960b1b2211e46b6833300be35741438d01296201146d682a7232a02f41678b790be636a414591150111) (ReplayFast.packedGroup 6 0x464c85f935101c635d60cd837f03d135b600a900128da0b3c7558d5ba3361f6c415970e9aaf44bc43d94b48b9317cc23c82b30b91336685d85268b8b4fac93343fb84a22e0c12a8240874f0acc882413b8ed6020e6ba8862802b01741fd8e251bf6020c09d83fb002a3e2401e805508f2105466c8f9908d6190c10b80a90156005c1d3946f03063e4c79980c909e649fa1d3c6431f1a0a8c1d385c51f2657ac71f8f9499b30b0c7cc4cd588d2326e0c293b70a0a006c442c14b029e0f9494b401587f60174712808307f604ec6fd8015110a0dac7cb488582760fec7c440159f1200f402a8415002a0a9c1d38c9b1f250e9e234946f015606142e240159f120a8415f8015007a015420a82171aae356c7c68f93062a05e445c874524ce22dc45d88bd10461ed4409884b2c8e031c1d3401588d20afc150803d00aa11e420a8015014e171400d8505029e1d9c1b383e52f4a221441591dd0a81005615f82a100aa10540a9818519aa3cc406481130029335601e8055082a051cb9686ab1e7517167c681471e650fee09d80831bf601741fd8cd519b235b42e24e3fa97257926b6c479082a107c02e843b1c96190c23582c30152005c6b68e450b1e553c43a94b910ce391c27995eb1c3535b6a378e3b05462a3a66cc10d1ad9335602e808302760feca1d8cd919a9360e9c6912f2e01336620f86550876049c90f8e4899ab50ec2e243fb81060feca1d805d17df1a8c72543fb810604ec1fd805d2876171472282a711721d0e3558e4e8b8b017471743fb87f637ec234813b010601742e2874301560b0c725474380ba38bca378479030a386c06486a317de38fa2e2c3fb1bf651bc289813b010601747178cd919aa1d0c71d43fb821a01746b6413b810637ec02e82c90ede11a41fd85c51f323e4c712863b082a3e5c2f995f721b221745a182cf297204ea2e2cdfb07f60b247cc80831bf60fec95684150b8a360c7c681830d563ccc7ce966310e64e2a6c1c2ab193722e43558f9c8b8b37ec1fd876f08d23e4a1fdcdfb0ede11a422792ad0592020c02e91fb1c9611e420a83fb1c8a163c2e243fb8c8639140c18e3b0e8a0aac1fd926703924a8c45b80c106ce208c8df45c5890a21cc72296631c350fee72288431c8d0e9e11783fb074d051e10b8d828107051c0418fce828f37ec04c805d05924ab43b784690b8a326c23c8e432026405480780550be618ec0a393ff21b213cc1678f53039203022e2cdfb0132326c02e8e431bf60b2480a8fad0b9637ec3b78469089e4ab41648415201e051c355901910de22dc42d967b2c0213cc25c92771ea5051e0a98415202248f42e28183028d49de0c181c926ae4a8a7d6cdfb0132326c6fd828300920aec54686ab2e5e3eb291ec479082a4054808962d1ea53eb66fd82c9202a37ec3b78469255a054c20a8d99201e406439d85c5202257ac9e69703032937ee6fd8fad1d55447e1418a8d223e188491e4fad9bf601747d68e42a42b07240614fada42a37ec20f805d1f224e747d652159bf6017472193331bf61a8c7d782ad00aa044c891511fae064854b914dfba23e37ec930c05d1bfd37ee6fd91fb80aa45549024dfba23e01746fd805522e9447e88f91faa4bb163ca43523b807250da8fdc05d1c4a47ec01c97171f3147eea2e91ed8d463e5a8e4c4672d7d22e69c588b92df92cc65989556a2eb488c8aad3f728bd454e0d193ad09f25de200ac03d042e4a943db80150f921fc403d822b01c5447e23c85c0a19f161c88f925e8e870ac423c84150b2a2fbc242800910ea21cc88c967910b6499c9c6871b260a1d0c2e796a2a16723341c64dad8b8237fa6c1c0c906d21ee441397a4969b0a8c5a640d3904e20a43f787fd1096034c86440858a1607240a54083810a105402e90151f22390c02a803d010611ac16180ab0152085c0a980171b06403c6d681831ea6032427987b90ff64ddc09a4dada01e085c7f88195054657ac6d6901095132a245298a369b5b13b43218479082a4dd49394d83807a51bc0c28ff11ea646ec06495ae8107017475580831f212cde01e8b36949f293c5298a309adb107c08f8cc5887228ea5a6c3692f492d2e279815b23e52d0e02a8b3988f24ffa59bc26921652b1e9c888c09527105427688c790d2555a1d2c73d074921be39d96f08c2f11a404a93b70a0a06149b7436b8be609a42e98617158d04ee2798f95027603020e5c2bf0306496207bc05504d2433c92b40cb862a085c02187f30fd6205c41587b5046608bcb2395cb0196031c2e785d504c2099416a836a810b02140e580f68eb30d4413746f582f2087e3a2852681ef017408f841f1f1238947c88e8b0086044c23286f5054e03dc00b8067296e423415f8f8d062a1d647c984b1043d1d6620f86af0b3614d47ce8f9509961cf425e8b5e8deb0174335c4990bef1ab421e420d8b86194a0e5c08500ba047c20f820d039517169c388892b19083602e811f041a045c31d84790bee3a742e282a1055649648468fc902a6005ca378183017a3f4479e819b0b1612a4279925b24ed171602e811f083e1ab4357843d1fb62cb415f82f90b8a3f222fbc2a700ba047c10681170caa107c356843d024e2cb45a594e50ba60afc7fb86af05f240c42e2c3f516850cce25884a91479087e254874516722d6410ac6ed0649083602e8e2f1bfe)) (q (ReplayFast.packedGroup 6 0x331615d8dca95f70c24186815109d6142c41e863f1bd125066699099198a1f7c23a894119c2013c90f91ae92831f7c67e8cc51a72334c23a86cb0d7a0cac19c8afb030604743b28941009e335a4a0d09906120c3405a934503360544275850b19c6361c6f4863f0e8a04344a0883c95f71f7c668804f15f6548269cc1d71a89334e66287c710e6334ca908a7719c1334e4398cc519fa024c3ef86cb0d7a01148ed8cd303ae054c0c187651b3a34e4a2b8dc69a73163c4448807060e47746bf81eb0e8a087c06f8ab49a57085c693c0432f29334ea908d4e998b33f43ef91d91a891f7e3ef8cc491cf239c667c8732a4133160cf8475019236748f4954494d301148ed47df866a0ce409481cf19fa51bc2348093033e0c243ef804514d21dbc8ed83691aca361410b87e580864a723efc19f08ea1f7c1b48cd3235e1f948c98a4782aa56723efc19f1a7116666ac8a33066a0ce418483070fbe331409481cf199e33bc23a819f148e349c160875b07920f0c0a983f1080e348c2cc81ef100e42649434d2799f20da469c4a47833e04a4684815b0326291a667cd2702ae34ac6678d3b249534ae0ab92771a56010404d8d3ba412462269cc30914d1349e0ab8335067204a40e78d2705425cc404f4d27833e11d40ab913b0fa6426484a80b9016a0024099829114c9239e84c909511cd33163ef8d591466331493f92972276482443a8d391a9e54846934d39a276482443a819b06120c340a8850b1bbe34e49da8d3a9bbf11d40d4925d1bbd4a5e0cd8309061a33bc67881a902a2142c687527fa4fe33f2943c0b905ae1a4c68e527f82d24a1a0ebc33506720c24186814903ae57b2679c751078533165198d590fbe33cc6fd8187198a49fa943d13b250b1f648c9959ca4ff34c467e8db11afe11d401f82d70c860aa446b4cc5861a0c2428281510336025c6628d3119fa363491d913a99e70cdc19a832b067233cc91e8d26a4ef0af46e5523dae6244ea91dd3d90fa548e601c92128fbf28cc3ef8d58a43f4d140cd90b88fbf52c46988cd708ea013c3ef91dd86120c340cd819f0352351479d8da2a1730c241868d4f1e76377a6f8c2832e5d372e140977c946728cc6ac4d5388de48ea519ca3300ba354c66b8cfd266636326aad4431b39354e02e8cd719fa165489d8169021a47ec3ec8473232636c40f582e32c45331623390b89467354c02e83390656047451982e328da335c0868483198928ce1848a33202a368a519ca33033635146d8847319d305542ca810f2a3607aa519c05d09060cdc19a832b06720c2446c8ce923ba35546e5841508de015405e8017274a37c431f811d146604349028a390f9204bc43351dd91b2120c23980151a9602f4060804d11b233a402e832b06720c2408e8a330076043406488f714720bbc0978293146d354e24183350672151c8ee81d3225a236451981a31aa600546a54a3391b233a402e832b067204740868a3299d30174674801519b9477690f91dd276a21d4445816d2935487e02e8309061a14146fd815102a606140cd858308e247ec664810d03d6464c43c9592a3f700fca8c51dd80ba33842c1854709060cac19c810d023a16c451f51db86160c3420c9286a3b306146fd51bf834613e4a92511f88de015457d9402a17700ec90950158a164a8a7d6c4a929f93cee285815090a7061c6fd471d8e3a214c420836d0252064a798c0c9253d37ee28295ec9493425452445dd8bba4c026adc06b083202546ad4dad84d201f2471c15711c5356ea888a7f2c7d2d260ad963293af0034a654821854e5e92405c007014109fe405807c84ef01acb05827704fe2082471d095271200449b0421f82e6087a410d37d0179206e15a97048f8b2d24a88476d8bde1844ac8842c8def131c36494168dbf172c32d46d581ca003c9dd4351a59a150a1a3c5c70c0509969b981ea833301741a384731b5a04340cc805d023e10fc51d4199868e11cc02e8dad068e11cc00a81990b823aa20ccc4730c76043401d9331091221d443d887310ee21f490491190fda2094466871911022034902807d00160034029805110ce0d4474e82650c8257e40a98155033239ea30ec16d1d59066627584730c3a06640e4814d054e5cfa320c22b044e4e3230eccfb19fe18ec32084f5054e197432f95cb27761b642e796b086a301440298cfb19fe0434305822506a23ab40b6858f0dbd0d46112805100a633f467d8cff021a582c30584730b2a1b7c0b581551d4639ec30e84b909ce139436a835104de206c41087c511c60b5437b876d0cfd23b697a814a8dbf07cc0f5834b07a2275a1a3c015068e4004476805d1c863aac89d87d70e321fbc36f82b902d200e491c96b48dbf3fc415a8d5a868f0054800805d1c863aac02e834700d61b7c0b48fcf201e0434159811f096212a44678b0d202257ac0c946df807218ec02e86df1f9e04340b4913b05661f5c38c87ef023e37ec7a980c901c6476c11591309bf7061c5184d6d8336476236fc0391fe25bb404d87d70e321fbc7e783152e290d1e02e8e43068e3aaa30ec06b05725444216861d223d0d1e1568eab1ada00e404e87d70fde1c641be82250c1604340b492f32bf201f49d780530dbe0d1ca284d6d80ba390c7f882ab1ada3fc26adcff11d5600e4b76919b1ab6043497987d70fb20b3c00580090fde) (q (ReplayFast.packedGroup 6 0x160c0aa810d26a942ae2d08ff4a1071054b3d45dd833e56722ecc5d90bb932862c7803b021a321a64cc48927ee493a646d45f25ce21ca643c46f2869320601d85870226479a63cc73b0b122bc2638c09b18c71f6c4159302981f01ec85593f2977f1b34a994857855a5b2a3f4c0b310ca1fa49d947a9854a2e12036c06d019a10a408087668417082c85c820e8f4b301c60784d118111c5615688ce83f712540fd46c1a1f653ea354c0b30c6f49441fb45f9889e02ec2fc94fa87ef17cc31d84790cf907ee17881fa879b12a48114289acca09020fdc1fb008e124c046801d0d5a118cb2b828921c208942308c710962046c0ed807105de0bcc6409407047a1bc42f1912b0d821b341be922f2a1e0f3463c8bbf18c60d2c1fb8857103a09b41258c99190e135464641fb98e2046c249828908c6113c17887a903f61aa434b8ca10e2a1e9484186368f4b1b3436387a499431aec35b87a5aa1e32142b341fb88c6049c14490e10f520bc4638811b02321184232808703f61a1c1778c8109523f44951901c83f7118424984b108c6049c0438ca108ca113c3d2918d0d761b2419186af03f532867e892ab203907ee04381270eba32142b583e903ea07ec0dc82ef07960dec1c48ffd1f923a8c2c482b32ccd321634483eb0ef51e96227856718f21e945e147a988c231c4258811909260a2423184650996021c3568127190a12a463c8bc30f5232848128fd32557174c63e4ca1895215cc9558ca12567539474e4c85a0063f4480e8c852035320635686af178531e663d8c7909aa3202873c6e921ce17aa958c01b00460232955c573119e328432c8ca4803b009400e808ca54b05dc8e152a385660e8a638c49305e2023a343c4a91d590a261788be7086212540328429011e1ab434382590e06113ca3d914f0d9a425ca59828898cf1e143c48c7098c7318c633529f9d52016c73452998afe1f9a94bc1af293a424c9e24acf895212c456746d1a90605dc368528780aa555c43287d124454a163b58a448d171a2c12c8346a3f705748fd5103807e442c88196bca4ff4c1495a95a2a1db05a4876913aa4ef15ec24393f124311d3e3a79312a4cb2924444525d816e48e6000816d0012472a90fc50b012e545a8f4d091053d479e2549584a3bb060c8ff51db905a21c28ecc1b9294546be0269248a2e707242b5510d859e4842880c901107942e61ad81229e7711cca5a4b85807202825bec18317652dee0cf93c4913f4994330471188fe12f495b94fa8c3f187c388911d0d720cbc30145bb8c4a43021cac6fb0b76227a1c4c39507122e145bd838116f92e161c9838717092b2e3c28aca827b5c3457940fd81fa04f49554f3189fe4a9c88091809bf743141f480bc9be3059404d4ddf894a03fc0684d6380925162416c801105a479a6aac0b11b29353e156910c8ab317cc2ac4d418792195405886cb0d7a0c2418384051a820ae40c6875d07852d766988caf10ea48241e4812d855a2d72003d2092466001c0964cf381d613740714c8f80820acc8478443210d316e035842a9557316c14890d88b1b1fe409a43c99b5602c41e48cfd0b1a0c2499482c3031205f45458aab1afd163699482c9031235a41518d7e879336ac0588309060e323c15082a9054a35fc6b49277079210146ef8cd71b3a0f0c679815302fe00e439a8db7013616346a24c8f9b5600fc64796d11a61323e6a7803f013235540258c8f27ca36326aac0b100be4c5ca4a8da31a8a46f40cd91789a9f2d7490488750fa642543ed882b016235546a78d4502ba358c6bf83692e8212226efc309060e101416083c087930b041e44d878eb65a826b1c2c707913566a0593b29aa306241654c8f812a0c2c1868419191d353e0c08dfa8c93192423394629a9712f448c4d4186120c1c2028d3f85720f02669c309060e0afc6694d3982fa4cb2679c309060e0b046794ce185d20bf2669c405078101ce005807287930c24183875b031a0f225a8c87510e6482484c8b5095f733bc0cf929681030b1c1e1407f810201fc01a4ab788de016c7984aab86d23512534caab156e0e2c5654a338716522a4ddc6cf0d7a0c2c18382bb00921f7c2f182448b334caca4540b1946635642cc80b09283024c53440b1816234c23efc2bb009237c20f1c039210d075e1598d62816311d43ef80b1033e055cae08875291a21ca058c7df0162016c4dd81d703c62bec66841d793761f7cb988941013e054c0eb4afb88ea075c0a9809f0fa6482484c8875016a4d140cd8d39280642e24ddc7df054248e41568ce51b96358a058c7df016226ec91c8cd0937702c43ef847503ae054c89d87d30fb2482484c919310ea26ec15681e315f6066cace4afb9a72500c67041e38072078a4ddcce5009e26ec9a2819b15f502c63ef80b10fa6250404b81d702a6026c04f803700820a848ed8dcb1add25066a894611a7e372c15c82a122e63502058c4752132208c4a080b1016a066c6a540b18fbe002c669819b035202c457d82ad2775334e3ef8cd31a97351469cc309061a5aaa669c001066a0ce40e781d702a64a1404d4afb86120c346a88f3b1bd125063ef847524ba36723efc7df19fa024c6698941008a476c57d805b1b192bee049804523b6426423a8309061a02d49a2819b15f6352c79d8dc295f711d484c80b503364d1420a8afb1a89) (ReplayFast.packedGroup 6 0x34c40598d8c95ef011c5e54af58c0a36c2562cbb517b61e1c3c88793197d2af63878da6956b11946324ab399ae00ec8828cfc95030c241838bab07162eba3bec309060e2eb41848307070a0e5c5d446058d26181434f8dd68c0b1a7c6aa869906561af434e87130c0a1df436786cb066e334c4dd875f051a179455a8a810ba62acc6bd8d650e7a2a1a540c309060e2abc55d8a9715f22bdc17c838b15022b12559c309060e184c2e98abd15662bfc1c58d64956b0c1c6f78d891faa1cf45438ab504562be2540c7911ff9181634f877d0d321a4c6298af50d26375c3678699066e1df44a086050d7a0cac6ea869d198a1c4c2f28d710ba62a0257accc51bae369c465870f27d221d2540caf5152e2bdc17b86111501314e3498dd71282011436786cb0d7a37146de869d198a02c46e685e51ade46acab785d31b821d746c2873f15f12a0e84894ea8efb2a0c34f86931bae1df434c869d18a6348c6838cc91a2633bcaaf84750c7e33dc6a0848898a72d746ca4a838d3e1a4c3be86990d3a2a0c6eb8d0719de11d473c4a838d3e375c31f869906561af434e87130d3e375c3be8b5d1baa423c6298d708efb1a7c02e8d9501621a6436786cb066e0cd434e82e327be44b4a36877d036a181434786391506340c6878c6119e12a0e5418cdd19c63344630c4152c92232a541c03927ce370c238908695032a14541860d1501314e6ee8dd70d961af418483071b960ae417c875f1fe21cf43858c5318c20dfc63b4e798c7e344c691859311a2121467b8d4190ea350488c964119f1368e6aa8cd31afd32660898ac0992336346db8d451b461054237863f0b0213e4a044b8f807e4f92250cab506fe2afa229c825042e4f04098c7b70262522a11ac53f0de212cc20d85010942150422982348c3b2e3c30e8e8a98f708ec63d8e8102aa3a42641ce7b02c23ab213cc04704f114660b690f08a2f146428b4c7b82da39e25c7c17702d23e4a573c03f15cd0236140808c958311d464c445d88ba2b0213cc27917192ba67bc8ae91d0605c479b4b6f88fe4b2a574cae91ef102360238a8d01190cfe19f961095d3056c0b28e9295cf05dca41932501d929d65d28613184d29b65b78b8e8a3b15ec8a6451994da146428e8c9094db31ec28d8c828a9f05e47f8454d889e15aa2a5cae70a9a29d42a58a6c8a9b15342a78ae8a9e30aa4b6154ef80ba10f2037c06f2cd95396234876e9723017478a4b8d843a09025c4c4810c76215a573caf315ce15445374b87970e480c7fc4b878e7e1cf480f4517970e2e4428b8b8885b70f7c16d4b6f96de18445c654e38e020f84b4b42db85b6073aa6ac2ab1d452e765ce861318350b6ebaa814880d301a416d80c2a9972ce472054c7807612a4b4e5479a8f210b2a62c1770fb952f646593f129f552ce01c97188f4f425440392988e2306a42bc84ed0e211a3622c856f0f4e1a341f585a10ef5529e2c4873b2c31469e39d91a6a94b52d4a49c0552439507e90e84888cfb233416b867ca3f7507c8fd548da13220f405a84eb29894efe02d93bf24ad463e2cd84ff0382576c636918f28d64daaa3dc475033e333e05a9099199d51de7f88fef1d4655a471d805d1e0a32be6578875025b482409654698a2612c2a2cc62721995146395877889c712f42be84e2a7df163c9f79402a86f236405e8067099550d62e9901ca82f1fe44129712a7ff0da4af7821723c2522a9fec2d70d5149fe2bf84f9034611dcb27927f112e0024b3f53f786d23d6a9fac3691eb14fce7e483691e79109e2138f96a7d71b343638510913f222c88c889ea3ab00f49f94f3986d23cca5b4cff906d23ce25afc63f152711dc5494b5996d22d642688b5ea1ef475486244279f32174c7c44103a1ee00d4213810309954f8e1158fd4a7b31abc356911ca7a720b4460536d905a224a473c47511cd1d263a486670eaa561a7e5c5a303824f2c0608fcb26da46326b9d50d1ae54f36a6593fca4fb00e493e53bfa7e232ba5dec1af1779424e985909318d54ef6aab93b1a60e526a96dc0c909e600ec96d4a4994921faa9d7d4410fae1fbc38c810d02d212a498951bf8afe46fa9c8c8b7104649aa9c5d6612a9d4e0e0b68c80990f0154643538181664fc4247537b854e49aa9bcc1a925314dd63758bb694c31194530536f821e4d1a24fc4a1093e053a9b6c6c90a0e32142b54fcb8ad215b42848c84988b0e841c78c44988f0e041cd8393188d3a6e7fc8fcb054e3a6a092c32f067a04929abd3452816564a85cc1a32171319e3c58c668e9f119c3a75355807e5af29a8c1db002940ee20a903a84b30964b0f5333ac16583297ec41525f94aae2cf92aa99a7062466949bb859226ea322c4612a71105e3228416a657070cb4d5315802e4eda07fc0ff26f1357e0588d5e9baf0f246eb40f188f603c2464c47d119107fe23e81fe81bb05ac06e51cd80764732477c2c711dd4c4e01d93aea607006c9c152f988b24ec2859d5f70be642cc43152e78e56117a972c17d296d1f3e3df87cea5c7162ca5e462397ce011431181dc992b1c2c64a52e1821e13a207bc03d01ed4b6e25491df270a5a728efc58723bd4b6601d8587259b044ca8452b791ea15b295ac04f05ae53aa955c4ff28e14a8e0dc817d0a164d5c39352778336052a928c47524ed479e23f9099107a00349a250b9a75a)))) (q (q (ReplayFast.packedGroup 6 0x73c1538d18839f02c418586a7023a08940eb411d8bca0c2c356832b0d7a1abc38983350d961a7c3bd86a701620a8419b833906120c1c0e78df51aee34646e5867919ca0bec1548ff90a720f0c1e08d610eba14d408e866e839f0c2c35786a70d961af4304875d0c12179418586a70d5a02c415086051b9619e417882fb06162acc429846101620a8435386af0a720c2418383c10a6a14b418586a70d3e1b2c3678653039d19be086970d1489073e19c832b023a179419a86cb06161a7c357877b01621af436282ad1a3a348c6648cf511aa043487b8cef039e2bec16b8b108c13179418586a70d5a02c41508309060e19bc33c82fb07860ab430446798d9e1af418385e3047d19be2f286050161179618595491ad2179415380b08bcb3054185c0b10d961af419b833506560ce418585e50caa1a8c34986a50792453c6ed877b0e2637746ea8d71054a0a8c6838ff12962334c66f828d1abe0474134810d16422c9459186790f162c5c1798b188c0b0ab467b45e59bae0c2c05885e50c0914e620285388c0b35a467e82b11b4517961598d68861702c418586a30fbe18146eb430b86161a4c8a785e48c130aac67c430b9bae02c415086cf0d7a0c2c18385e3048a0124302c2ad19f9179605882a11b960c2432a869307922d746ed8dd50bca36f421f8ddb066e0cd462d8d3705d255da2f2c643083e17cc21d8aaa8163181457a870f00ba02c41e486090bca375c7f886a30582453c6ea866f0876427453a466f816217946eb870f00ba1814351914f0ccf01acaee45e581621c3c30286cf0d961af419a832b060e1ab435386af229e37b46fa877b0e26179453a946d05e20bbc2f18667047e2bdc3068b9e8bcb1ab419586bd0d5e1c4c19a86cb0c0a1dec30480b10d4e3fe46fa8ded229e0f24387805d16ba2bd436785f30cce0be417b82b90bca35dc5dc8269092e2ed45ec878b17a9199e6068c2b1852125c3c48c188c1302c41e4870f00ba2d7457a8337066a0cac19c86670cde29d44dd86090d5a1a9c3578ded1bea3464afb85f310ba48248cd8d610c8642cc86c8de9059e576a304c66714ea181419b86cf0c1219bc05883c90e1e017457a8dd70d460af46ea843b213919be1be80b107921c3c02e8b5d15ea181436783370656199c3048a750cde1ab43538ab31bda0a346bb82690be61df45d08bd705f22a02337c0b107921c3c02e8b5d15ea0cdc1958dd71ae2005435186a51baa0a346ee8269216617cc6e98ba105de576a333c37d01621c3c04a86cb0d7a0c24183841928da0bcc17781d907122acc6eb86a50cce19bc8d8876095671b2c35e86a70d5e1d7a53ac0b1079236f43538dc68ecb17bc5bc45398d961af4184830707860f040c6875c8747167c0e09182816302c435686ab0e1e017457a85391b1a00546ca8db7074622e45f98d9d14ba324229cc70f01621aac32a80950c0a1b3c36586bd06120c1c20c946d05e60bbc329876507860f043ae853923611d9632a86cb0d7a0c24183875f14e90e8e5598d94816302c43b283a31b4d1d96241870f00ba2b121d1c3350d96181405886af0ef61c3c1d182ef28da0bdc17c914f15ea18ec02e87651a0633746e68039157a0ae4b6d8d84957b195436786bd0bca35bc2e98269174e2f4433c8bd28ecb0e8c177870f01624314026832b0d7a1abc38982f705f218148a78af50c76195402e86cf08f217cc3b285e51772125c92b8863119a19ec2f98abd0ba60dac661870b19d92af66bd870b18e91d961d182ef0e1e431400b82f7179502c632a86050e1e0e8c177946d229e017457a86cf0d961af419a85e31b2a10ec0588ab32bb60aec3c08abd192e324c33c8c3687471954387805d15ea181436586bd06120c1c1d186b11b2a2acc0588cd32522103c3b28a7583b235fa1d1c70f00ba120c56286550d9e1af42f1832b0d7a1abc389870f0c0a453c02e8337060e51d41468af714ea37bc1d18d7a95ef308c5d18bed1852183c9f14a758e1e017419b832b060e51d414683350d961814357877b15ee309c5f88ba514ea4f8a57bc70f00ba0cdc195830728ea0a3435e86af0e2618148a78af50c7619543b587850f122bdc66b8ba91772125c5ce4ba986120c1c7ea8d131bca00f4b339151202a168c2cd8ae895ef0cac35e87130d962e7c6128c171bca166c3ae470f95ea181436786cb0d7a0cd41958ba90e1e1ab435386af229e1dec3898af71b9617940438db7157a30846138c230cf21e2c5f182f317fd2bde3878ba90c0a1ab48a78be706561af43578713066a1b2c3bd86a715ea0bbc17c8af71a7a37d46f68dc70be60b5c61a8c430f16310257bcaf515ee0b5c6984af785ee0be4177870f17521814356914f066a1b2c357877b0d4e2bdc36786bd0bca2af45d3c32b0d7a1c4c5d38c33187a30fc61d878b0c2237ba387c70f1b292ea65d48af519ae33f49758d3097531c3c56286ad1b292b1630286cf0d961af419b83350656453c6ca8cd71b4e1a9c35795490bc636ac3bd87131b6e0a346b483a3177209a417c82bf092e1d7c5624b5d99be1a9c672470f8e1e2d744dd8ba90d56335c6988da7289235a25d4c0b11376334c1e4865509061b2c35e83070ebe368c6db8d690e7a2ec2387c70f16bb2d7467e470f95ea331438786ab0792120c6d1972d1b6d1c3e4a08da707921c3c9c688b710b6) (q (ReplayFast.packedGroup 6 0x3c6a5f8d30b272a48625f6c419201a106c013941d1bf606ec262902b2ca612f47ed831513491d3601f805b08f6426a22dc74d17fe116a3a6c8fd17da3ff4018874d2b4a2ffc20d8419098a05dc836904717e25a0a5ffc455083612c425986eb2ddd2fc6253902308b71154226845a97db05d447e4be3854e58f25edd54f10e642645ecc2d729a12f5e9d184e497ab39fc0b08ec097a71aec6284bd189e605848ef4bcb82fe47fa5e4c17f03721c9a5e2c3f52c552ed6087974697430d84a3f430da816517a067c30d019e55822efc5df1d612e7ea4b910a973b3adc72787dd201914a629485352679186623784e50c32121a208d1130821266623c92548f3b1c8c370879d0ebd265e37185e290ff1bbc866479f93321e444cb43df8f3e4342142c285008e023c00e835704790f76285917286bf0f7c1ee80c081eb1f0c43f407f86be03d403f8122875f0ebc09f4b0389fe1502341d2e70d052b0e09583d491474d6c06143cf823a3a2c0aa8e7a86970afcabc4273808253ca124c3cf04920d2c13947b3a03e50d47e8453f973e2e72280c2c71ab908d623a9120823b04740ae82351c350f962d593a6846b1d345d080f982d20574799805d174600fc0ba8153178a03e411a8f5b1dd23d7c23a8593158108d63a98f4a81f3054c0ba815d02d23ccc5d180b1178a01745da8ac30b565dd4107811b03363d6c7a58d491dd211d4280844f01f21dd49179097046a584c1e282a105720d9ca478f3d10565c8211ac53f29ae0ae411a827881f3083c02e80f90d560f941f683c50e2e1eca280c53f224e150407c850107ca228c1e24ac382ba3d7c0a9817502ba05a47998ba3178a2ed401f8b0315852ed62028f4a9607054c0ba815d02d23ccc5d18bc5007e164c8b892f70542584c1568ff895872c0c2c98ac30b3e2ed2561caf115de1e445614bb58b2620ec2478875241202741508bfb24663fe2581cb030d322ed47ac4b03959a5c342cf8f5d16063d5a5e2cf4b0eb655d420286a305821a4c1e58bfb0d4a4b5c38b8bc51ef63e045818f82978b3d7c5dac70b159a2bfc3c38ac897635acc33d4baf88e215ec560c2ad224120c615293e48e9b05dc418815d023a1d3470d48638be632b23a6c16902ba3ccc477816902ba3ccc56081530e9a218c5d795b51dd246541678f511eb23d5c31bc637263d218e0a9815d02d23ccc5608baf0e9a56d423085a902ea120431d8f4b1ea23d647ab92190be6545425e886310c213ac4668883099a14f433d8105094e15242724baf88c216a427f912724021bac2598bb70d9215a42b381c30f3e1a7c3bd474d82ba1d32560c15d0d4e3d6a477c4610b52138e21a849884b71c2c27141bf8c0e438412d90c4810717cc04195f6823b2e8c560816902ba3ccc0ba8153023a3d4c0df8f3d25da1d3634f8f5c837f044c6a28d491e9606fc9228f5a837f1d6c47784592ddd0476560815d1ea602c40898ba302d20574799803f02ea054c5d78bb11dd216a48c7869f0d5e04747fa8ffd21663d3a08ec41f0c1601c420284cd041e5b3c0918c4d178606fc1ab835f0e9a0ae45da8f7f1e8e09a408e4bb581ee3d0c8598f4897633ba42d4918f0c161a7c3578bb11e9a3da47b58f63099a1014385857d0ed62f0c1078cbf037e1dfa5d8c5a900d64ccca36960508160bbc10983571e961d361e096130e9a0dea5d7c15d175b1ab47ac4ba182ba3d4a09dc055260a11dc2f9813a958305745608ba097570ab4b684ba7997e33043c88c72958305745608f5d174e05d40ae81691e66054c7a582a1175600fcb8b8f5a9757044c5d5825f22aa01f25d5c4670eb610145fd8ba906f60f8c17e4ba98d921adc3999294974f0574560803f220a3d72560c11302d20574799803f1582449404e9209281a21d47748f51238253347ab4ba5a4923ba2560c11302d20574799803f15821a4c5d2857b08e2121c43b87192446013415692491ddd2e961568f7d27be3bba5d1c15d174305dc7aa4b9f973e300c3c28c00973f1e2c3c38c2c973b30c46028791185d2dce153898696db18fc153865c96bb113400f80a88eaf1bac257474b8e961d5c8d648458e4a45ea27dc4fb238d20165b6837316e5158e2b1953487ab0f541b681b1100a2112137c24904dd2c96b4381b50046030a591c4ed08fa5092590c37b07892c6627f9414962f11d46674b11a2da4a4457dc01715ef0bbc8624af5807a50e2562c50b02950c260218308957b0b5c1539398811b0a04046801d2e9e023a559c63b08ea0ab416b88d7000a000454193ba955718ec8474a81a28a4f122c6cc6b035e13e4064858d0fc1141e283845e94eb37ec0e94a45aaae4c1c94549bba3a6121246ac0f50241226e31f82ab17bd219621f9510819b0334bab45318a6256521f4c3e92c95214e36d839705fd1f7e37295a087670eccae7413f827e0dca373c6e706b20c8a3e8c0450ec30a2cb634677831e0b2a221c4bd0892110c2bd87611136154c33b94cd0efb4fc4210476190f25332387c63b15251b3e321847910e11b1616b8041054a235a33cc1b5225919be01c8df10c131f5c302c7ef0bcb0324a634539809e486a229c5f316f10cd69da84ed2b310c2606481d7854e085c94084530f721f8441380b5025e522a0e7c80f045d047602a9557097a21945e28bc90fa2138403d40b181620c2c35385e5023a) (ReplayFast.packedGroup 6 0x19a433684190d4610743498601056e00b41d586730eb20edc7fb81e50e960e844bf879113210e8620e841b074226f44ea83930f1626b43c78a2e8743107420d83a107361e144cf89b313b21e3e37890da8e971d2c4c643b7903a0edc308874a8eb323e44b6474b944e0e6c4e847038be63ad2339c66d0d4e106420e8601003e009c17993a5218a0e3c40e83b705521f521dbc4191fde17cc7fd438f871e3fda1d9c6a708321a8c20e86930c020eca1d5c41d0066007ca3f86e30bd10d0620c86a3083a1a4c30082b707560d0435383b3883210dc4f143ab9fee1a9c00f93a5071f3ac420c82a9075601741c7843b13010eae16d890305de24121a0c6a70d26115c22683ab068219cc15e838f11fd0d0635183ab0d4e1a4c15b8671068200cc00f8419280e090421d90df13c218344f243ab803e4e921a0c341130e5e641d98ea286831064306860f11fe017421d89e5214e258216dd02f05ae3c5215bc6a3005a0adc6d482db0d2636ca16dc4191b221c0437f83410e06115401885f3143a288435387850f161dac50f89cd1b4a10141d583b722ce005416d42b785821a8c0168457089a107400f8027083202c435386930e96180433982b70bd21b8c3ac82f105f602a4862882f11fe1e3cb0a48ff88321f5447f85f31f9a4004ac58f0c91ff405c78c8835ab163f62417c835143d1f5620c8ea91d6a1f547344235854a08d23acc2c108ae1134058874b0ce610742f486e30de2106434986010d4e10dc3ac481d931a2624308895c8fab4a7c32182d70be626623c7d0131faa3ac4ac58b908eb326044b089e51342278c30882271fa90ade1608457089a1a8c058874b0ce6106420e86930c021a9c1be86550066007c112874d28fe1e3c3ea843b130225844f289e3056e092c308882f103a1d623eac6a70fa91e3e20c841d0c0200b43ea878e91f3257c3c8896a906b28743c889cc8fab106421b802721491e3e20c843b12c227944f189e90f1e184472490072026044c01f8c868e9b00b420c828106c20bec267c43b082327044f2879113d10ece1518e9c863f269c3c689ae83c3586c291402d805a40d426781e1083210445ce86a7203100b618f83b3099e00b47ce8e4f00720ab4905809c899f1064267900c89ab1fe44129788899f133c18f802d1f3a474480c44cf899e125c48944cf899e113424c84350e9a106c20c892109c2135447c950f1231133e019801f004e00c448d445b8c7e423a208c1e11d6e00b40b48f9c879b13cc84143b3883240321d3c6ed04850e3e0138af6863f078475b42378de60c920f0c1e1003e009c80c831f2a5255e4aa493a5057e20d47ed8127206a3ff481883150ba626a4529823701110c7e727802d1f3a043408f88f883c3007c9d2844d0ede0782176d45710ee1c6453b41e583ca0e041c2899083cb25fc1c789d483c30bb4016844d003e02a405382bf1ffa078409f831f121624341d98411120e4edc1c587631249078647f802d074e113400f80a9057e3ff40538483075e24340f081e511f2294c48343af889a007c17c80a883cb23fc019801f004e00c40f28397123650a4492431f889a007c053813f12160e141bf8925120e1d8c18f818522250bb6226801f004e02f486280a9014e1dbc17683af057e24344858ffd070a0dfc4928215120d0e9e0168f9c81f3113400f80a681e3003c117402d805a009c80c80f91c9e0f3475b80392c2a1a8c81a80f11e364924b8b903681e300b407c8e4f079a3adcb0a83a70d4640d43058039083240346dc8db50faa03c21d3c02d01f258541d386a320690e9e016901901f2393c1e68eb72c2a00e41d38699206d0f3620c900d01f2393c02a802d203211bc2268413003e45b4053876f274a408c0be83cd1fb503e622680f91d6e1dbc22d8fda81f3007c01384cf20620a2c044802d01f24062267c419201a017478d805b005a406400f80270c16580c1408fdb08b63adca2d8c8f206e1a4c81a445b8832403402e8f1b00b600b480c846f089a104c00f916d274a34e481183cda06a26c47af40f98832403422a841b0062543c48c9443097a408c81591d90b3e15a407c81f511f900b649a83cd005a00cc00f8419099e276c22d843d25ee1f2c31589a312c6090c4ee89f2899f10640168e4f126a24c421e84cf022600cc00f893909b624fc97b87cb0c5624ac121892713ba24ea267c02d083224d4498843d0836543c4b284cf09a218bc50449658066007c4fe84db14024bdc3e5862b134a090c4b289ff13bb08ac7ed493193be133c26e89dd123e24c249ac5a308361064262900d1a9640aa48bc189296d0f36253802d08320f3475b84b117fe054c0c0900d1c9e3d7c02a80390192044c90743cd803e45b4258402d805a16a4258841b083200b42d184c50b524034811902b097a12a44f5402d805a113424c8435079a1d3475b845b235612c222dc9f108b627da3a6c01f004e490a22dc41b0832138426a89352a1e27aa1e6c4a7005a115475b9471079900b60169023095200b42588916805b116c0a98455089a16a40c6874d0a761cd47fe80b108aa11340168dbb0e9200fc81a82b50c7e45423a6c45b030216a422a841b004e10643a681f52a1e02f42b4900d1ebe3c6c5f8902a8e9b116c0c680b10b52054c00f802701120bec108819b083612cc37986c31ffa10648068bed0e9a))) (q (ReplayFast.packedGroup 6 0x26ac5138685068a0e3c1d58c85106e20bc3cf881f049e1d6411c898d052226e447a83e7030e0dea127c24f083209bc136834100e2125c21d42ff83ca00b4122841d0bc61ba41b04245844e007c115803304860bdc122422b851208ac138c22703ca00cc00f94f52dba107437186250bc5089e11386e7044e0a24115c0df11fa079401689210f2224940168535077a1bb44e9831e844f0a2406f88fd05f6079401682ff04e20c6c1d98087075e289c4d586850cb21cf44c68227076e3f2411582f70eb10ede20c818d030e063cbc882f711f208ac7e68f891e7a3a749a08ef8875f0c6c016836185121e44492431b805a0a2413888fd01be14d418f87010a6e0bfc20e841b01621b4c1b0879513560ebc115822d06360bdc4c643af863e11347e483f506fe3e244dc944b21090d864f88a0909be134449c891f13f90c7e18f8a150f16282218fc7950f1a28b218dc9670f2a25aa138c28901be23f40f2802d04e214d4370831b063e1e7488889670f1a25ba18fc6ff01be107420d86d3065642c218dc2710dc223f406f853505fe172c14481e5005a0c6c3658d690ebe0efc3c7431b8dc21bfc20e841b0da646b43ce8729063e08ac7e4837f136e1e344df427185fe09c44d689e906361f2c4b6431b81be08ac18d862f1fa90c6e22a844d0c1655ec18d853a84e30bfc14480df11fa07940168455089a1e4c1b080870cb21cf41d7853b134e09c4305957a875f0c6c48942718db2104c20c822b1f9a3f241c78187031e20dc79e97911d3a22a440f80c90142175c13887d30b7a53e21b0c289005a1e4ca7a89670636258217fc28901be23f40f2802d05fe107429a83612d4a280c3ca8a1686c3107420d86ff096a280c3c683af14350bfe144802d05fe28643c88793142e280c4f0831b883218bc24b843685ff00b40f2812705f61042144c2fb1219037e47e82fb03ca00cc00f80df051227543b183bd077e0bfc257823c85ff0bec14489d503ca1d8c1df890712fd0a2617d81e5005a0a2417f812713961ecc39d808685ff00b40f28289099e2e1c17d831b096a272c1b0895f045608a417f43618c6a270218dc02d03ca0a242678b8705f61d2c17d802d03ca1cd404388f9063610444e5431b8cb208ac17fc97f0772267a144c02d03ca2e1c39a82fb0066007c17f831b0e961044144431b805a079439a82fb010e1cec4e8878513b20d8480e83ab139a18442f9875907ae408217fc02d03ca2e1c20e82ff132e00b40f28b870066007ca7a828885ff00cc00f86250c620a2206fc8fd005a079406f8b8705fe0ee41db82b906350ede1db802c899f3f5c39d8fd086c31064804873b20050c6e0f284b5005a021c39d8fd129ea0c6c3d9862f134208ac4b0431b92d20c6c31789e08637007c013901d178609a40448e4485ff00b40f282ff063612d41b080870c621cec7e8943516e50d860f284b5005a021c39d8fd106c21b9c32c878f12d10d867e881e5096a257497b878e863700b43c881e5131a021c39d82a71fa10bfe01681e5170e1cd417d8033003e0bfc144841106350bfe019801f05fe0d84514824485ff00b43c8873503ca2634043873b0cb2285c15686291d5a55243a640df91fa0794019801f124a1d8c1de83bf01be0bfc257d0f904890bfe0f28763077e0bfc47f890285ff07943b183bf16b9037e49288fd03ca1d8c1df8033077a0df406f802d003e08f487382ff0066007c11e890685ff26344ba895d130e0d343c586d70f1e184c4ca82ff28d620dc4b8881f04dd0f5e20c828305021a7c2674227804e02f4862868929b9037e47e822707ae18ac06f83b92671037e31585eb135a079425a8a1912da08ac7e880df0fbe12a44fc40df8836037c37284ae81bf250c06f89f8896b107425a462b83ca107431686e30c56178a316c033003e4bdc12185eb8f9627a21ebc033003e0f5c2f58245145209022f5c033003e2e8225ac6e30bd50f5e113899103ca241a113c8fd03ca106c3b186e10eba1ca41de83bf0cda18b411383d71352280c3d5893b096a037c4f943d7877a0efc019801f0dc218b4122844d07ae24144ba43d7877a0efc019801f0dc218b4122837d068a1b74043890712f6429c4ae878f1fa20bfc31f88330cbe210445e83d7111e52ea483c44d003e241605488fe8c5b10742f185eb0c5a5762113c6e103ca1d7439188fd0ec60ef44d783bf132a00cc383802d003e1e5c4798087214e222ca3f896f028a089c0c18f3d29763f42336c6e103ca1d740198763077e1c8c016844d003e1e344ca8087214e51fc0548144875f02c4369879c87531b9425943a78066007c37483a685f70ebc0f2808705f20bcc17d8903120a214c0a295d9075219b246fc72311bd15862b0883a91ff051404343ab883a10641d54853921e0ab4a6a431b883a00cc00f81270bc60c6c11e481d9746320a3eac6eb09650c9eb01961484eb3fc41b48f52825704ac7a5427184ea0c9c138478fa922089c11489a88c5718ac4f444118c4e189420843b38766289c3ca8a0e8e9718cc4e04685945a1e1c51343ed87da4342339c633082119b6148890a876f1e4449043b38f221e4c50443ab8d0a18021d0c7010e4646b21c7c34510a50d0630889e4856f249449087911219079600f80270d460adc34986a7068219a41d981e505e21d349d290c511fe0e3a0f2c3b30682) (q (ReplayFast.packedGroup 6 0x236a00fc01f0d0501fe00f807e8d9f007c4224531803e14c2365c01f11a9040e00f81028d13007c85a4649803e19222ecc01f0bb11a1600f93008ce7007c392466d803e518a129c01f04a518d600f90b688bf007c22f4035803e00d2297c63f2c8e469484443e787ce14bc096c12d0c690f9e7cc83e70cda3892297c52f1d1519b633686931f3519b602e8ef3277e47b2318c2a324d518a6ab38df2898b18fc15184c48c2349ac8d2926688a70b5c229452f8a5e18441f38f8f08d21dbc20a846f1c4a55aca588f331f323bcc02d83091f11136626c92ee846708cc43a452f9f1e14bc02293a50c5218c415f95ad03063ccc7c984f31f32105423a93c10c6b21d446546318a5e18a47c98f8d008a4e947cc844788ea16f21cad1190dbd08be18a8043042e0aac20a887510e620449e0823310b608bc27884ef0baa0e542a2430d861a4eca1eac63f08de1054243887510e620949e094b92132216c14e84f1278a53ec07983d48463004c2238819046118b643a888b17a118ae43a9119113518a63088ef28c4b23a4439461187ce0174712456386d2158a2f5d7872915175ea4e91e12c8d16f66ab889a8ac70324906452f87ce3892291c73306f1141e27685750a451346aa09644899f577c24444c5ac7634aa25ac88d095f1fbc07344578c8613cc1b4882d0681115602a84ff23021674953819b097202d487d9480889b45d47cd439f857e0e7a20ec2a30789106e1518d2a88334df4451441383064ab2208c4ff288d0f9e1eb8f8e87cb085c153863f279e591a1f0c82522320a9c9ae97a525fa226c16a87210f750f5e02a921d11950f2e3a2865f23ee5592119c63f042e446440888250cc228cc11943c585ae2a0c935434fae9658d2077c04f08ea21cc43b90990e3202dc05a8c9d249e0b4c16880ef069d0c1600a8f8e86070c0c18287b487771fbcb1c43b98dde47ba1dbc4a9043d03b63c3878b15fd039e076800301cd095e00f83eb04ad0ece2379504875f00fc08e80a0875b1054276923e87570b3ca7043a980aa13b459c4327872e0c9a1d3c46f11b6539a193c6db071e23ac3a3402d877e2842013d18d020215aa00fc027005a113400f86ab0d4a1abc17b9615120602a414088fe804f00b4355801f004e1064357832687433a8c3a28eac84db010c136439d88b2514a19cc2b5117d091619c8244873706341f243838836141a1b0c59d16310d0620a86ce8657017471d431f8736311218dc16125b504ae01f812a860f118490042ff8946158a17dc3e10f45032e15380ca856f0e2c38e4073800201ca0a3c2a3028d0a260fc977e84e300fcb5d426f88fa597a136c2af2115093e01f96ae848b0cc49a4423988a24be2115c16d2395089e2ce8f3083a700ecad4419983b60662095c2b52dbd03e601e91ba81c305548e240df882a59e206dc4592c3903660d78f32815b101447a40338abe074a018c62f2af500b60198153015a03e406d8031045600b425880de805b00b401882890066036c3c389ad01c203644a140e1815a00c406d89ad00661f7c0704031825602b437086ff0066054c22a844d083a007c20d80312e4e029c19591ad0da61ca40a781e5823a3a8c0af8e7a825702b4370803302a6079422b844d003e1d8c3ae91b5044d03e606d82fb025603e44cf89d5015a00cc0a981e5005a107420d822b170e0f1486d86e5049d04ae056803302a6079422a844d0dc21c8c1d0875d06565c9a07cc0ad0066054c0f28455089a03e43ef8543025600cc06d80ad01f21f7c4d680e181c227e207cc0db006603e40198153015a08ac0f2812b8256021a115c455089a106c1d48542825700cc1ce80db02a60bec901822b07960afc30e40f9928603644d640dba5ee02b601680ad05f60ada056c03302a6079401684550062036c09583070dda08e40a783a1015a1e2c18f80f9103a0914297894509be27ea07cc15301f102b618386ed074200cc0a982fb03ca00b4226801f13b21e244e4826d015a0eec3b1912b0a5e24bc26f89c284db0bec01683070dda0e844ec8789139200c4019815308aa079411c814f0836106440e83cf048a14bc2cf892f1386131426989c482570bec095899f04da12c44e184df09a224bc48f89c484db00b417d8033016209b44ec8789139214bc127426d8e461c048d686eb049f03844e1412b805a106c3c587d50066054c0f2844d003e04ac3b180df0456029c30e422b8066054c22a80310456053cad2883a8457054c226801f044f029c40e412b8066054c22a844d0a7a089c0a984550062037c3d0814b210a08ac095899d01c226d2095c383025508ae4ac80e112b5089e20e841b01be1c0405886d281bf27ec07089ae81b700cc17d802d13a208ac113852f13ee037c016803305f62744115852f13ee054c0f28455006208e40a7824501b624fa122c6ed060e054c226841d08360d5c89583230da62ecc6a4815d1a0108e63768729075a1d7a113c41b0eae07943b1803302a6115c226801f047246d411383bb015a207211cc9f703ca00cc3ae86ed01bd08ae18f87010e4602c48d686eb0dda089e4fb80df81c226aa019c2fb005a23f406f8289044e09c41158239006614d418f87010e4602c48d68283074d00ce019801f0ce610441214239845609c411382250512037c47e82fb03ca00b420e82450bc61adc37483b305fe) (ReplayFast.packedGroup 6 0x21160be930c90833f2453c8e12906f11bc2de48339c2a4fec77c48318b7a3c12417c59511a1207e78d91071e252076284845e8fbf3fecb228f5c8d2b2e1c811445782ce115a2b0ce4b1eb642e4813434987ce1f7c08583490ac23ac4241858f09621a542dc868715bd206602e8e688fcb0f9c3ef846f2806042c1f383490ac221dc38c92071bfd1f7e08583491d5a158623783e700921ba42c7856105761f7c956869902a61dbc228940300c30a04439887d2132203484f82cf05fa0fc40f98105249a00940308063151a08f487194e30d1d1f7e37483e70ac21a6402d846f280621dc38c87de8ee7481471d45618dd20f9c2b0805d103115862c7846f09061a6421d940310e6216c78a829185761dbc924912d05c611440268a9f151e2b4c18b82910bde2ae4347869d0ac11ba634c901c8ca3017478844e98a12194422f434982160f9c2748773069239a4374830d1da11f7e9028e4886930d241f3479fa876386a1a4c3490f3d1f2e02d8ca11c991e7e3cf87b5861a40823cfc46f082a3c442c78f192c6e553c43a888b0f3e3ba43c883b71e091e7e2c7954f10ee1c649038e148ee7042c2748bc707ce1dcc73486e98dd23ad23b9c3e71da21c047364349844a12a41a44721859240ca30cc005228d13a62748483002a017472644e987ce447c24186e286931654237848710ea222c10f8877110205b408785910ee60d2427444fda8760f9a25dc46b203d042e10c8eb10d32042a172c59505ca39ba085c3e70432042c75a84bb061a39a225dc4830331042e10c810b07ce12ec7598eb51d3a016c9e18eaf1ab245f475b859d042e107475191c92f224a7473d44bb843239a424180151d69086608583e70f3e08643e584bb08d24f0cae08af51c8e21cc84c8b7b27523d5a25dc46927865704439887721321c645bd8f43030a29dc9968e3485cb12f4087861884330f9c3e582e50f6a11a4049866d0c72151c33a851308de1054ae0887510e6446441288672132216c5bd94fb0a8a12ec10b82a729161c8427e88ad043219723dac4692b8221cc43b90990e322dec79e8185265a29dc71742e58f96024c32483e70f6a0b943dbce4b042e55ac3f28f5a85cb0f9c3e587b501261924237803d00b6105408b82e5042e1dc43e487b70336067c0628f5b030a2b123e5c3e70f962bd42378595090e21f440687df10331a6478a47dfa25a1e8c02e819b148e386a3e5d43b0f771e4c717478b8f16392a3dac0930c923f5a3d5c7f9104a04da3d1d31524911e861b492bc8f3f042c3d0830d0f421e8c1f38af509061eac2ca954f10ea1fb4087879f002a0324a3790c91e091eae24180151c291e8e24182ec8f0b1e14ae047a187ce3f6457a8e4d08d211bc2ca956b265a121c7ae818f10ea043c064879d8f3a3fea3cfc045002a4edc774479d8fda43223c7c6a31c911e16a058b7a8dcb11a4049866c8d0742e47ae41478086051a176cfd9002a3be2085c3e70dca0bb4085879d0d061e149e18eae8f0b016ca3d87850a161a7424185b92462567a3c2c6991d051a0e08583e70f1e1e7437282ed0d061e12392c2b10e8a05cc44f468380b651ec34187250a16567c10b82a70c7e2c5c43a819b0fda209414e83670f3d1e161868ea08e4b2af431f87851db11a0e55e8e86822b1a0c2b7410b8dca0bb41f3878f0f3a1e847ea8e7102160174703410b9ce234542c7841509060154a2b803d10ea21cc43b8c87104a216c38c8015022a042ca9d807904961c9216ad1190eae209415392fd2f4a4d749c584f109de0b542e785d526c91e7e3cf81508f431b941768e6900ba0f9c37282ed0f4237dc57a8e668f430f9c3ce878f0dca0bb434c858f090600547058d1b1d42347c02a9457007a21d44398877190e209442d8719022a042ca9d807904960f923cec6e505da3ab2098c217054e18fc412813110cd1e3e37282ed1d65133e07f815085db021c26782ed08de0f9c3c78fd50f3a3d643c88ff705621ed23cec05d156e3c523c7c08707ce133c176879d0f421e8c3c8878f0f551ed63a2858f280621d4445911911851eae3ce8abd0d323fea3d1c3e70f3a0f9c02d947b157a1a647ae47a180b651ec79e87911f9211bc3ac479f818a010c115479d8f261e7402e87910f1e3c123cec05d08de105477496370d323c623c9c05d1df11e3e0b6878e8f230afc0c195ac8f1f0c543b9478b80ba3c5a267c4cf203a407c7e88abd0d324082267c2ed099e3f423a5c00f1a4d133e80f846f1e22465416784cf2c8d0bb61768fd51c922bd41f343e1882a0c0c1f0472586060f92176c3e70e4a1d2c1768e2f1c962af434c8e4c845f11bc11794f68f0b11bc20a84ed27ae5cca3b9c58f0952043c89f87f501cd1d660b9874509524fba3a5c3e70e4a447c3a54757856259423a6c6fb0dfa10823a5c4831c2a1a643a3c0151c991ca62b595d30acd1c967e883e715ea391238ece17002a3982323c64710cd1b9637294b10d463ac2372c71d0dc91c8e3498ede8e3b1a4c1f3872328761c747264723890600547268af51fb11c7670a86e988de3564a0146e58dca52c437447019ab2540a374c6a31d991b9634983e709061b8c7888e4515ea32347f246e3802a4082370c04326dd1b7e88f8e2e8dbb161c96943e787ce3e3a36dc2b321111b6608295e08daf5214acf46d3808220c2341c7730b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x864a589021273a391210cc099083e03bc1a481a107ce075c80f846b00b6067434493572035075e02d945b03ae1f2ca58903283af016c9ab819d03ae2bd4043846b0d1252c472341d780b64d5c0ce8fd708d61a247e941a18132107c0778349119621d488c81a1043217147e841a1883e03bc46588770e3229dc1f340ef80b6067407781d7034109360bc8ff883af06740be93290c16049c1d981d7045f232c43a9119033a05f4994860b04323f443d98b6c843306744658875223217142378e2f0f2216f47e441d7919621dc38c860b0906107c038843b27b62b52077c0ef033a06860be9329010d03be0d080ef0f69068607792d903420c340ce8daf1c9a1e447fd8587045d06860ce92d903ad03be07786e90cea076c02d819d0252105402182a7119621cc1818587034103be7e8819d01de075e0be8e2f0f2212c47e484a902f2295a077cfd1007635ac6b380ef22fe4ed47ed91071fa5068610b822f07a906763cf84690ede06840ce879f03ae093410c80550f1d093620f84fc843345b400b8ba483430684a72879e834306740eb81a127f63cf20d0c19d03420c347ae41a1883e0264085879f28de075c0d08655033a11bc22a92871ead075e0d0819d0f3e026420f88a90432232c43a91190b8a3cf20d0c79f08d21dbc20f81d707ce06840ce8099043209349ce8f5c849b06743498f5a83af06743cf94331eb506860ce879f090606840eb824d29620174777424d9c42383c34980151c45075e3cf84690ede075ca58819d0f3e3d140d0841f0f6e0f9a0ebc79f033a068420f80990432388434993bf1c4506868d5818b265238820cec1d728761e7ca37856103ae0bb43cf84690ede076c2348099083e08644658875223220940ce804500ba02a4150863f21123f246948d2d06d2037414e800b28b506760ed841f0132086446588770e3221d441288110ff2120c0ce832b034200546738ceb01b906860aa8599225906764208e11054e174c69540dd86d20aac31f815510ea21cc412941724220a740d0819d049a001416c831101b9171631f82a7211116660cd97888ac31e140ebc2ed0f3e11a42378483082a107c1f3818b019251bc8b680ab006e0a840eb856100aa17143248131042e21d42cc945f06d23fea324c79f083e0f9ca3784690316358c24191ab0c923f222e2c4830ac20154234818b01560a848b68037002e358ca3780c9082a49247828ef906d2085c2cc4561831651bc8d5841f1c2a192419541d7883e0f9c3cf8469031602ac1508d6305da11bc20a805b03ae158489387350b8a0c247ec45618ac20c3481441d783ae0bb43cf841f07ce46aca37818b0ac21954237848308aa3fd4324c15f117d075e3cf841f07ce46ac0eb830d1c99075e176879f083e0f9c8d5946f08d2062c2b0916d006e358c06486550126075c9559127044e1b3a0ebc1d71c69158602d84150c7e519222ac18b08d2024c955845509b31b3c89342ed8f3e11a447e82ed09b2011402e839f0ede02a47fc82a10ac23c041b48043062a03748c4456196f61f843fc8825113d1366176890511fa076c3cf848309b2158438e939d206515863cf88fd120a0bb426c815508de10543248055240a1f1c38c885b10ee52048be84b9206a10442b04649819211a470b876f249244b471b946f009a066c02182170f423fe226cc15501922dec8cb84d90fc6426472e885f10e602cca7d917d1cc212e42088e6285db032416194b1120a182c47e81db0f3e11a40498483083e10ec32486930d221dbc00a946f151e241c02a9205021a1f243ce82ec920f38e4151832a8d23024ca5886490d224e7478c4691812652c470a864982aa03245bd919709b21f8c84c885f10e602cc8be8e4d0c921a4472f49058f3e23f423481db083e02643b7810a91fb107c1f3879f11fa240ea3794331ff123f620f83e702be1e7c0c591ab0906107c45fc43914a922a68d58e1a84df057c13748799c8e55d471d483786d24434aed47bd8f7a1124ab8479f8526107c7aa879f07ce50ec72288cb10e642645bd86508f3f0a4c7aa846f082a1e7c02288370caa0174ab78f111fe6016c184830d06d20aac7e8902105762a2c2f68a9d0d3a1a5241bd4b1203d1e7e14983d71c890a4e1498099083e21e41f383490a3222fc7ad846f0f3e0174774940310e6216c0598f5d008a182c2c7841f106e23447a58f3d057222a43b748bf91ce13cc237940310ea105488f93c10f1521e614988bf1eb611bc43c8e1b008a55bc47cc5bd1e9521e623788790b7a4fec7a582c51e7921e602a8f590d321e3e8ba8f5c8e8f38bc2e98e4a85270a4ca588483083e386c88f83e70592354479e8f4b062a1a8c21d8f59155a09a4ab38a7a852711ac3b794b108de120c20f878f05260f9ca0188e710ee1c6434982ed14f21d1c70a4293890652c420f860b08760b0c9d28d51151e00dc06484f308de105447c805510f20a4c8d148f99c5e0a8c71d478f8132107c1a480c9274a00dc994815309e652c423784150f1e015447c87b927aa1a4c7ec48f99aa21a8c7fb48eb9196174c46ac87522322db243cc46f0ffa21e424448c38b1e0f9a45fc46f0c5922b602194108c5b18b424446258c4a4ed2454c45100c1075e02d846f082a075a451ca8d2c051ee60af80c9042e0da43dc87fb238d136602d84d8913f067c1b48159026d) (ReplayFast.packedGroup 6 0x1152126c06100ba0a4ca2f88731bfe5a04126429380ba0c5ca2f88770e3250ac030846f082a380cb4982930b7a37e47028bcb1bf90c5e030805d08de3b3ca528e08858f05fc1b8814c80bf017c3234251800a120c20f80470502580c1ec83ab05f9017e351805f00c20944a2e8eb084a300140308483083e09442ef8e07008e0af414088a284a300140308483083e17cc15e843704a24efc6fb4251808e0fec56b424d80c211bc439885b049a3aba02fc3d700bd042e326881c80bf017c02e80610d46381a02fc41f07ce001403084830c16042c12882c7262e017c5588ed8858f01842378e0b1c0a17cc8a0945f09721df2128c05d00c22e04705410b883e0f9c085805d00c211bc7058e050be6517ca2d887b009a233482682cf2351042e030810b17023b42085d3b510e6216c030870308de5c1a02fc05f2bce011c5c183fb0c02095412882c729bd001600280611d3a0c5c9fd810a8c8f018475a459989524b82123c70d0e12091a281c4f10c8d116691c945a862f00140308dff062e116434985028ac3164c9474503800a042c03087e91d69116602e800508ab018473444218ade1164347431788420c5a221d1810822066c25c86c127891086475810a862f001403bc0611d6500160028077034300e464c400580ee531403b810b0fba02c40a9945d0da606843498317083e01dc08586d30fba02c4a2e81530342354c1f38b3127be0014780431780ee042c36993e70fba02c4a2e815303422cc434982ad1fd1068620f8fe51e0635e46a98b3107ce3fac2cf81c1283201a41fe840b226d045642d94fb097242649e2819b022901dea2184210d26068418b842102164efc02d86d308de3f948fd810b277e1b4c7f5846f083e3d1c1199575030201da210c31702161b4c0028fd6862f49440d0c6d30216110c2b08455000a068421086930a050016237841511960ab431f887510e6421c4339119104a001c42d80050002435432e948b062e108c38d85d10b9a0c0437d886a8ac31b4c08594cd2d1e2e0443a80010a06482491986930343068471b44218da6042c237841f0be6517ca2d887510e60004904885b0136108425c82332aea45040ba8ef68a0738e402e8f0287ab521446543118d263932085c3d70215075e281845e8217018408583d51d39042e1ea806124c2075c1ea806106223b74738810b1d9a567c439909927661c8a085c06107aa016c20f810b0ac255d4753841d0e45158603092511da90c461ea81d700c20b563518eb283af107c1ea810b00c210540eb805d1996331c70386991c16517c43a83111c06161cb4982d48623517c43a882500ba0184b2382cf164a37e4aed83111c09075e1ea80611d62195420f83d50216018473481d71d5a567c43a91190d563adc39d88ff21a513f627f83a687ab47441ea44559dfe017471a44439dfa017471943d58da60f54a218fd087ab1b4c20f83e7171e11547eb844307aa3f4a221c6d31faa49442214455971e01840a2444380c21eec9f381450d463f5a209c2170c7e4b7414e8367267d0f8618a817501cd0f56aba9798862311bc20a857b08865c242434303a4a23812176d4c1033615b216cc31515110a4e221846f0b0e121c4398415193d0a4602086dc849b221c8a0424b8c72117a119c5c107cd075e030846f24a21224757955d10e5067627f859f074d041e0bd973c80c30184083804903ad041e0838061030a0672083c41f013208cc0858107033a0184234932d090620cc3d180151c9a4fec7ec410780c2041c0ce423380c20674117d16d003611a4a3782198a0a4a6a0ebc2bb233a0672083c5051502066c0a5801b276d01de8ec859f03721c9c07f92b680c3041c030865103ad018604c841f00ee1e7c0888349119621cc42d80b321320f9cb99860b0576041c02481d7255a054c3b7901b2042113c22888db0ae201820ebc41f00ee1e7c08883e7020e50ec722411182fa4ab2083c1072962021c0838077255a026420f82930f2205f41f3834908de0174418846f280621cc42d860b0b1e012415d80a908a24ab40a9841f016601842de8ffa820f01dc20f810702220f9c88f82c91c95044603b92ad02fa1e7a083c0770132120c20f81070fca182c465843b052621cc42d8111083e041c1f3858f08de120c88f8e15002a0a447264111883e041c1f388cb08de016c43b87190b7a104c3b94107a55a05f40ce40ef82c20a9c525407989da15d445793b480ef0674077807700f2041c08894b100ba1e447948f091196174c02182b104650446083860b00ee03bc0ce8483083e3c445f9843b02221a4c37141118c16049c3d98ad4820f067404c841f06922fcc03b80ef1e2101e67e8807781de06742378483083e075c03c860b00ee0f9c2c7940310ea21dc38c8a79020e017400a8e4d0d2623443c541079c2a52c43c88b751e2e1c94782407780f2182c0eb80ef033a2fcc0be8077265201c43c8812716ea08bc1268a5a80f3075c077819d0132107c1a48bf302fa01dc3c88f0502f212c42548a5680ef06740be932917e63c5c0ce8bf31c2a01dca2f917f276a207c78c4077807a01540ce8bf31a5e34cc094887510e621dc412885b0e3254ec03b80790496044408383e107c9075e077819d083e075c1f38ef900ba1b7a0ebcbf31df1068602e8f0081df026420f80ef07ce0d240d081d7203e)) (q (ReplayFast.packedGroup 6 0x5f4117408388f2020a297c2a70c21139686084e487731c141dc433f854e14ba19bc337067d0c5e2378316897711a425d460181621d22046c047011917d63c18b86867f0cf419f45f1854e4ffa2f4d52d1f95177e37794588a8b0fac060451183825a52286cc1f17fa1e1c60e4503a67614ea27ec47f1779036606c8f131f2a067c7ab40d981b23bcc0d18ee889cb4394865823e827b47d4b86813d0f2a2c0226fc5bb01d9128600d964288b347c47f844558a1a545a221cddf006903b656680ed15962b22210c9ed140a137c49b43fb974e319c65e878718dd0f6638288d2870f29a42508385072e2aa218fc6251e9507661ec81d9063e31241c38c5487b30fc462381d887af057c52843d58e660dd2186c30d27690eee2d8851d15a501ce40b87ef00e50ece19e84c700dd0eae1b38bc8874f066c881438d854a00f4843434d8972154a1a4ca7501790cd608784e4846b010411a432982d64a62181cfef20060c0c7a843278da23f4a078c31502ea03c20bdc04102f612a4136430381920c0a18bc47108ea3c7a186c87511160c32188c4ed02f226ea181d26517a109b618a827304da0eec3eb430188ce08660c0821881e303c407542e58086085c1b482a30f7203243de40e187ea0382048d09701210a4e27c829285a7464c94c40d983520362168c58503e50a4e1b48be484a3070c3bb4247a76248620efc70b153506c60b892e2834b4b3c9f585110d7617a2096d323293903ce258868714ad017e3858b96800b11bc002871910ee1222002d42b01e6017c00280f30d460c449df8e4880c31a64724400581e6001402fc12d1c9500160798e1500c2017c0028483083e1a4c72682bd002a1a8c21d8e49151e517c2f982a910f621e446686a5071a393a030c05f00c206940d89569203d06c60d280610d461a4c80e945d2041069602f94c500c303cc0308e44833b0a048ad412d825a017a079c05f025a021c0ce841f000a1a8c15e828108ce011c02f848301e6047404b85052c062a34332845e833b107c002819d0d460a040d2804700be120c0bb9603009a516c80e41a5833a017c01f90c7013506761e48087000a0af402e805f08de107c34986a31e3236cc1288232822b16bc2b040f3aa4e017a030c3d500bf01840ce870100bd0186030864680ef119cadf406180ee018434c8eb080ef067402d805f00c201dc9ab8eae80ef067434980f300be0184241841f09fe110c03b88cb074e21f42b8880d022a51dc5e28eb6822b017c0ce80f3088613fc1d3805b076617bc540819b28ce0b3ca5e84b908421da42b8819f0c16120c20f8437119621ec45980f300be001403081a5050204520d2c19b0c163adc73d870b030e5c8c3cd90c103be29b20cec45500ba045602f8061287637fa079c41f00be076c1a4819d00b60184079811528b63b8c1d985f50be211bc768940310ee220458b81a7034a21d42c78d1b1a3e105412340f3822a067402d841f00be076c1a4806101e6107c02f81db03620d2208ac19d00b6017c0ed806109064d5c08a8ecb11962a04439819f05263a0208ac41f00be076c1a4819d08de500c439885b0a8a17d42f8874d10ee220443a805b162e069c0d2858f00c21a4c9ab8415022a3b5c68682478a064f0427782470b31045602f81db033a11bca01887310b653ec25c805b11ce01843498483082a1a7408a85b90a16523431f8e848527142c08a419d883e017c0ed834900c211bc0ce8e6d280621d43f6829308b239d2149c061033a39b41498e7300be11bca01887d101a21dc440887511161654030816d021e12a4ace91df0b221394172819b09d639dc25c939e8527017c20f81db069201840ce8e6d036319540d8419d80c23ab40ce911f00bd06c6237940310fa203443b888110ea1fb42c78005044a1054281810f095205b4af081f301ce0c9c9f7419d80c24982079d45b1da102fe3a085d10cb5017e46594930756001402f841f07ce018423780bf01e606c4140881900b61a740ce8edb0c7e123443a946722320b3c8ad96751fe906c6030841f07ce02fc0798e050b3e018420f83e700be02fc0798e0509fa0f5a079d25100be5a3c026924908a902fe1d58005083e0f9c030846f017e016c0d88281052603cc769863f091a21d4a339119059e456cb3a8ea481e711bc0308005083e0f9c02f83ab017e016c0d88281066a0a4c16886552b3e161c43d88731166426442d909f278a53ec2a282cf033603cc25c86fd0bde456c21087630ed223d4169873b150e2afc3cb879906021c2c12442d3875611bc2de8ffc85a33b2ca3385bd059e456c7fa42938d3a017a0d8c0bf066a0eac02f841f07ce018423784151996331c70183030c7e161cacf887510f621cc43393e11166426442d869d09d637e484f93c529f638340dc82d105a612e4079873b0ade06c43b488030f2e1e641a68328817f0cd41d580b1000a017c20f83e700c211bc20a829307ae017414080bf0c7e161c2438875111644649e093e109d639940dc9107062e12a439d85270cb6197c0a985cb054223b21ebcdf727be381219ac3ab000a017c20f83e700c211bc20a9251066a0a4a1d5c06100be1a4c75940bf9cde344405f43718e7e3fe2181c06106050c5e73b8d25017d0c362ba96ea8527342c6848e6d017e380a126c4f32d11017e0308eb500be107c1f3824d061a) (q (ReplayFast.packedGroup 6 0x5b447d93cc80a301442398c8d1de61d647824051857e060c02880bf04ef013c077c2a7078902fe2398ef328060a9c43a88b92232209478d92672f4a101cb9a4051a5b2060c15f84731df23bcc5be858f2806113c43a887d0fda2034028828302da2b6c0cd814b018a0c3c25040519a5e34cc1be8f1502da0142030c053016209dc05f8e4d1c2a1a4c23a8e4b0812018470d80ef083e38ea077c2bf058a06240778e2e80c3014c05f8e4d08121a4c725811109a238ec3a2858d0e8e01822ebc7831121163608884c51c5d13460888e2f0d26392c202956f057e1a6401b8e4928020cfc12f96d288131a647128513090610fc258811f021e12a45a340bf8162014c13b85d700a602c413b869309a2014c05f80b104ee4b6434c8408895b12b47cd4409aabe3c5205fc0b100a609dc05f858d0bad02fe058805304ee10242eb92d90c7e1a64779858f1a5e34cc78a913310ea21dc43e888b22321fb438c880d017e1a7478d873b0f6a197c32d84ef09e2173435987c3007605b4086920503e6002483f80e28f6b05b48f94721a5b20c6c77445d7a5b23c62204c2770812175c2c6c69309a34b6478b440984ee134496c85131df23ba4162876f09e618fc782858d1dda0da4155840926da485a341c0051f99175e3908fd88b7b4b649c18ef28b1b107c78244d182224b6477c441f8556134216cc1610b1909de13b8e4d15461a4c7259249002e390420a846f05b2230c31f912d1c7e1ed4a0442d997e655bc70d9645065509de13b841f0fca001416c85bd0b1e01ac55188d92bd6066c7ae8aa715b50b6600282d90b7b402c2eb955f0d32401a16cc7e50b1e089455190290b7a40cc161846b01561a0c0868ffb05460b622ded02909da085ca3682cf2aa6144c24182a70c7e49cc2d8891c883f09dc5f9841f27be54b4a0e900b002e013420a846f2ade1f7c3ee441f97e609dc20f85bd0bae105402a87dd0d2644b47ad9027033613cc2ba95248fbb3d748198d5105ca3fea2ebd00b0d262a922dec41f17e616f492480172ade175c20a846f0d32557c7ac96451fed175e8028f511fde0a9c23884d08b7b402caa98f5d082a01544d8441f97e6107c551946d11b240a47ae82cf033615d42de85d7154916f65f98aa31eba23646a882c326523fec09f955905462fda13bc7dd000a1f8c3f280050b7a09dc34c900b00d657ac18d8f5c84ef0b240028aa5057601242418277201644b434e91330392403443a8f5111162d2a13bcaa328da09dc3338255218609023f2cf9b15460f9a2ded2ad05920aec0028aa50b7a1a648148f9b2aa618fc27686831ff6550c155910111111a0e0c186828b7b001424185bd200a10ec31f89111c7d16f655188d91f36554c0cd863f0b7a2d247fd81831eb91f765f987dd082a11bc3f28fd91e7a1a4c9ef84f31fae5a447e947e597e60b2416282bb0ede11443f287df20651f969f682e329b11f763ee87e39fb22a8c7e647dd8e462fcc16482c505762a949f6900b1ff63d74a9682ab2aa613423e5d5312a5a39ec75786432bfd1ef643a8f3a8f7701046319580871b11cc1c647b98d3a3c6a3dace4709e6072470d44ada4263c620f1cf8d0552078a1e8d531254251b2135c76b1191014e28987b503b61874a218c811bfd0146086858f28be21d443b887d0fda1c644069313240a01f456d81f3095a0024029805104d60f4485481d28f6f1aac78d47b5800a510c6ff8ea91d161ed4a9892d91cd11ed618d8e7a8f4338545598e4a8f3f54c40da912d20151cce399845e879b0f343e9479da79248aa3ccc0472ca602223c7c1af019252bc450935e8f1715ec8144787811e4ac4ae24785800a400a1f7c36707dd1e0e897889a8efb2f0c97b90cb21824d4a1e5c3cb23ee11244578484849b3c141268ee88ef323447e8477782ee1cec92f824f0fb21124b7b4773800a402a221c42914fe110a1b7c47b06dd1b7e3a2841509e64f8441e885d11121b7a3a6c1b90c7b05fc10745578b4a109627f81b923b203fc2b443118b0e0c42181c00506050e9e27c83a6850f05dc0ba8ff2813f48ec04f41ef8fee2b6a02cc47f0af213b4aa18059111218ec8f34059835213b4aa181731112224c84c889523ce20349a282050172155c31e81ef00b210941ed82868e972e7ca4d4749855a078a396d32322150c4625483108df71bec43a47259ea2057c7f74723ac16364238ec3e71fde05647a84713aa3e1f4c2df470d88ee231a187c30f03a5141e3a2889b117a223c0bc85068e13074453244a5800a3aa2251c4a3094a053a382c113021e38b21b7c4152c8906de9c79436825b04b42f2414d836e0dbc0a6470389da15cc3a2851e8e0317949c2949a8dfb05ac58441b189da06c2136c17504d918ae31596688ddf1bbc81246fb80165b62377c5d31fa51ba600290048dc71d2c86446df849a4e5c29246dd81d61b4e9c285248d8300f4039434da8a21de4396845e83ff01ac3b584710b0221cc1a681ff112a0b3c2f790bf299210b2348d3ab24691a2610b82a525a1193603588c8869b01ac2c0847d0ed621ec43981ff119a22542f79235085a11241a64073862a0a8c27c87b906d2057c8e387ff00e61fea20ec04f08390f8699283e08c930abcba28272829b05fc0a64647800a3fba312c3d50bce025c22f46118efe1de419686b70e2516662c58598845f) (ReplayFast.packedGroup 6 0x8fc282845f00960d1c15e833d065e131c35d8665064251d211fc4732a0221d490483cf2495078e23981e281fb119c035809509fe1304085845f0c961a2c9879081217e1d540e4855f0db6140c31a80fd0772064422e804b058208fa1d3c3a70ea3001401c84830e430b5428dc43f0e41001e092824b000a001c28d900b26620f9a28dc1250496001c28d8f9b0ea21ed6aa985c08ea31d4446c479f807216543cf87512aa62b023cfc039217e0b3c31f82ad24661f6c3eb882b0e32563a3a8c1170b2a066c0e494b31eb9146e351851a8bb301ac04a85d9098259f4a88451b824a092c00383a788e6353c2e08f98800f001401c82d52aa60e9c3cf90291eba1a8c3559033206e001c2c09412874f00141d38d4f0d4640221d3d531218e146a16ad52d0e92576caf48fef059e53c47a8424ba04211cc12585c11f25092e00290032a5a54c446c901b074e3d52092c4831d5a3ad41258e8b002a06647548eb305aa04947578583091e07fc256c6a51d6d04962338095090613fc333845f0d160d1c85f8e8b0906452421f8125022e1f1216ac4831d6a092c745819905a9092e75a84ad1d621ed4759846704961d42390d33318b65444198832f25f5092e04a84ff04961c823daceb10c761c843a8c7511d5d1e2e1b489088ea311cc241843f0af6533459888731d5222543e5844514d51c86a9683a31d521da404144ad8d4612b43a48eaf16621c847544749831a10142cf94188e433ad4a968eaf299a07fc1c644ad9d463ad475988532e5a0e363558eb683431c840d0838d095a4cc477944ad991a0e3601c84ac83cf51147cc41a180a21c8439981a103ce3c6401c838d2aea1e2c966438d9e323fec01c82a92da1079e78c84750e9240ca0d0c4730ea2120c02887330e4200e421f81e703423c5484382a10d4a3c6c385838d1df2139456c4757ab66449c9ba94a083cf00e43ab803908e6120c3da840503ce16ac35847b588e6214c84347518e421d4478c92470d4640ca3a8c6a30ea11e0e8508b4c8eb35e6432196ca8ea31c8401c87510eaf5c5c78b415d82ba3ba23a8c72100721d0e08995548e673c4464690208e63452424747219cd2323475a46118c222b72383c4bd17ad0f868b5810d07c11b6e27f84c10abe1a143aa853a8d8b2a846d646258372589a2dec7070c764e3432f860d0e6a2ec22c7d42d0a35163616b906e8aeb4b5ca898751078d146e08e924a8a2303240af83152399053ead2814e8007000c0049444894312a4af040ef82ca13cc250405982e603bc02c42ed882a13cc31d844b0ffa037c462885d0be62ce4988867b001212e43b482ec89a30b5c91a4355a4121fe41aa943e896b0ab492d93d10fa6202a257c1c911b1128632182a906d255048ed441d8562489a204c009016d0f161568776878301041598ac70db50ede32186c486eb18ec16b82a7042e49cc00692928657047c0878a3086371cc4399430f87820d5c109427786ea1cc431240cd862a033210fc6431525053e0e080bd00464f2c2859015189623d4364851081df1cec03c40cd895e209a05fc41505c902d615c850b029a0334ad240a78a4202969c2934680c30aac416405382da12d410f405180a601842398051014a029c5f98e1b0c8602d47258bc71aa238bc13b832a816b2fcc70d841f016a38ec167957f2add029e029806100a2029470a84730c860b5c0538e1b016a392c1648d511c5e09dc71d40b589e6107c71d82bf058a06247178217054e058405a40a79c2a0b5c088817d1c5e4ca4725852f067e1cec3a18e48814b11cc2418e25014a0054720864311b2066c0538b491c35029e0528483002a3904a3682cf00d6190c712858f08e6144caf58e4709da029c72582c308d60b240558e2f0306085c19582a324e6261435285b4814f13b43218473014e42b419540a7857e060c9568e2f02da03ba052ce251c2a0b5c239940310ea21cc3f6909924b90146030805300a2029405380bf178e053a13bc4f30c862d34151882b2a8220fa0a7c64306362fcc7ad8f3d1e960b0c99493a50546005ca0e8f570aea38fc20a89852ab23d4205fc0a5014e2fcc239831b11f1029e5f98d512ade0afc1628189002e021c32190c5059e02fc05382a72c8e20ac411887b116e197c28d954e817f190c86282cf283a11cc18d80be81df085c15380b4817f3cf47ab8217054e13b405ac94924e502960528720814f058479e40a5822205f499480b5014a3c5c7fc841d1fad029608880a5014e013c07792b522360a0a053c1791e09029631d817d022223ec71f80bf03722b14393801b11ea0294053854d05420bbc2d288b9149a0b5c78d40b582fa4ca4088956f057e006c05595a5089e052c0a7819b06ce021c23980bf09da4ed443a8873104a42644eb80b510423be205fcf1304ee3f4a028c06100a601449c1831b1e65014602885bd08e64e0c1f38f9900d651b4161846b0592190caf582cf01563e247ca8183042e13b47c682a3120249ca028c48300a2005405f830f0f7a4464412875711563fba187c0bf090600541878f8907ce3e34956806b0e8a054caf580791f290c3e239858f280621d443e888b101a0edc7f788d903362b6a141c89b1f9102fe31d8473057e47740c180ab255a0294227801b0296066c05f82831f2a0a9c4808e3e8507163c58e9402817f3f4c7c4857509da)))) (q (q (ReplayFast.packedGroup 6 0x12415d8d63233a054c2ee8e1a847f08cc71285952a9e21d4412937a846711a4a19946f0316392c71d92910ede08bc1508e2f1c36057c064926b0a5e20a439a87fd224e443c72340fd800603f40028e4081fb000c0288e45016203f455180030162014472280fd1bfe385401f86931756392a07ecdff19b6120c119823f04d6392c12f8e2501fa2ccc72340fd8cce10fc12a80fd2a2109ae72681991c4a097ea96851a847f39342398dff047e097c2e08e2484bf385472684730c860b5c01f88d7055221e43528e4f0b021a42125c473076d08fe6ff87a11c9908ce5f78e4d046601ac24181990c76389435595312a5a393c70d8e4709f2160413542338d461e846ff41ff8302167c3ab41e78f060bd20d6c4750263067c674412f854e0aac7e4410b833e291a074c2b5239d037632184d080e7032416b863b08ea0aac1b4972d02be5adc14d88b7105220949c692670ffa23142e685d10e7213ec099867f10a206b437c400785ae18ec23a945f28ce21d4439800b104a42644eb829f025e02e2001c051000e000c0398785000a11a40748f0d249244b43d1876f009a51bc1b98f511f9a03747f740e988d2013c85d83e701d21dbc34140e9a8de062c1178fef0e4a3d4447d82e481bb1e2c172407380061a4c003805101ba12ec80f869315463c5c02784750076079c049946f0316240c11780730ede3d6c7eb836902be253417240dd80a2001c0018aa30cea03a4119810b02623bcc78a8d331a5e557c77c804905761ec48ce8f051dd203748be87b88263042c23480930262012415d87b1233a01cc01d921309063e3479c82ab087e2fd2098c10b0076484c0ff410b88d22a8c049946f031608bc3b7807302163c54aaf8ef88217042c7ac94491e79042e085944902623fda119c6990005042e7e493f307ad03a60748f93154642ec78840e995463c4423a869300761a6480e944916ae122454c8fd1059e21d412f82bb255a0444162884905fa1a740a98f551fe60fc434a82ab234101ce29196712a2d000e0038051000601cc07484bb0ede1e14a37810b07ce00147f78fcd20120a8c086831505862a22085d43317e6240c8048fd720663d6c20a8055028d03a6085846928de1dbc07483e7000a402c7f78fcd021a05ac18a80f91ea2061452740e988d21dbca378a5d17e645b400b96050bce03a47ec8fcd1e7a3f247e98415019209ba074d553031600eca3782331fde03a47a5423382623d445988f5682630da41eb410b8906408480195f5082a00545f98f5502163f4495682bb058a054c7f9954d05560da427c901b2bb610e416f85e717e9042e241801517e63d5402a8415007a04c443a84850ae20b940648ff32502062420284f92832406a074cff5082a01549414073800e000c02880b101d2042ca37861708d201ac6fd827700e6047c3b7823327e6044c51c423391b2066ca37861708d201ac6fd827700e6047cb05848304663e347a58ff9022e16540aa90b9058628ec13f8ff5146e10fc11485d9148108ce1518233022e28dc51c82c327ed08ce7cc8f3905862a2a039c4690ede00eca198a5d0316240c7ad8fd7204e0da40af894d00e507fe7c4955f1f2d042e003800300a203a4085846900d637eca3782770ede185ca36811f05de07fc08b8a3714720a9c9f941ff9f12044c1538a36821751b4177929081d303a480f93a5006e12ec3b78fd102163e4c0868483023e458c51d8a3f087e1a842dc410b80d637ec5f9952d1aa23d5480d82771fe60da4484807281d3408446c819b28da0b3ca2f887510fa209440696471fa20124956815301d23e4c8b190a281d32fccab78f5509aa3fca03ec0051e1901b67aa8b4d1fe5000e003809300a2120c00184bb0e6601b478b82c32866044c08f8ef30b2a01f402487b1233a3c1477490b91e26042c1bc8369167e1a8c21f407d9df21b143518f1480db01b401d847500fa045c3b889cf0336067c16b8f5d206606143b382c3005101f63a18f9a80db50cc8b69033006e1d0a001c73308d207fc78c84730076044c1198ef328be000c2ca887510ee21f488c87ed0e32203403e80e91df2358c3d881531e0a038c03681f281d300ec23490c90c823c140e980e902aa129c77492630e6a0a9c933423388d251bc1178f050ede3ba477c815f01920c54ad38b4c83ff013c0ff90bb089907fe027847508d251bc117818b0ede32347fd8fd91eba0c240af88fa81f303e43f9882b1699078e134851083430ac4844406d872e0e4c9334007834201b40028039000e1a4c0ff900903c62ebc80241e385c64f7c0f141ff800e2a8c0d041e387ce165408b92f326ce43b20d0c00700da00e434981a11e2e48cc904887522ee1ee20d0c00700da491c092c693010d01b6003806d024a3a2c0028ea90906452408b86991d6210fca88848f097221dc44084e70e161a7475b412595464f7c7548b311d5d01b6734804f08ea507a003c05101620684092824b000e01b4002900b0072120c239843b03c64024119900720160b543529005201a1c2c3b5861115b1078e0028d4f201501b60368483007200143908f9b0e4610fc3cf8c5b2a2229fc81980fd0f6901b63a880050e46120c21f8c5b2a2229fc1d3846701fa078c3ad81ff047e14140c3806d06a107fe2398f95091207fc3528f9c83c7120c21f8d5b08ce544462d809503c6) (q (ReplayFast.packedGroup 6 0x3ac4098c8d11d39042e0018005000e3ab4754810b0bf612c4758869d09523adc39d870b15ca4fe4571410b800e042c001805d1cd211d47568eb502620b5c0d08eb12dea10cc74e81450eca2f820d0c0031d6a340402e8e6908ea001c756848308da02c4316833f1cf63a740dc850b243e02d4163820c82633aa420a800300ba4a7c2028e6908ea34040588587296a4f3443a84f3223239ec3a695a50b4a031475b88ad0e765bc474e85cb0169042e7568ea3000601742238e68800f001c0d08131021506b600281ac8263000c022846901520a84049866d0c7255ac1cf84e906f24cb40a9876f00ba095412e85fb000611a43b7956b008a0e7c02e812702623c147748b7506d22aea098c003008a11a405482a1265a054c3b7956b073e11d414e81311e950a7623a82f527ea0a747ac42f5ab8644643fc88250b8a227c79e425d800a3fbc78684d51ea109560018f8d07ce3ce42fd8127084e2aea085c00304aa001c02e81a109fe3a2c2528e6900ca17ec23a863f22923ac4244887510f621dc88c87bf11021a7475b870b04ba042c32f873d1d460ae42728a9a8217172c7588eb70e16000c02e8e6908ea122443e880d10ee22048a48e8b05020a84429865909ca5c0c087810b09ce578473d84b9094e061cb9196e7222a2d6212eceb10c361854087876c84ab001c0d0800300ba3a742528e690bf611d48a488d11d61001e001800704aa01141cf42559d6a001c12e82f509490916140804701120cb4090424186760cf4122825525aa0902196c2b905020174197832d0802338217ac1a10a06000c0d0805d2292553c43e880d10ee2204439909910f61efc43a88250fda44647348e8b00ca0a04023810f021639ec20385cb05ea5c8a203ceb10c76196c39a84071d6e1c2c30d85158eda1852203c1870572101c2ce9625078e129c43f83670c3256ea12eceb5034209742528503800610cc5f085ef00ba4524734954f10f6233416b969884bb000c02e8e9d1cd20cfc7584007800601740d084ff000e140c04980452ad611a43b080a9265a1dbc22f82a102a618e412e8f5d1f363c6426a8ffa84bb000c02e8d8304ba2dd2281ceb50342000c02e91491cd2553c439885305ae130684c88232d3e53aa12ec2d70c76517c37d9466800f000c02e84a52ad61dcc0028f0d000e3d4211cd00b00b63c62110cef9062a3c120d0c0030b3e02c428a806507b20684995856d0a061014266818d0232046c84b820f11ba0b742ff806f04ba13042b2822104721a3a2b6c0650162011c14095e717825b12281c1a1000614542fd91ab262e1a7474e8e6925663a8c75b82b108ea1cf428141a18006145403283d90162167c8d581a108660a2cb7a8be10bfa02441fe81c3041e460c0c683eb2eb1068600184830a2a01941ec80b10b3e068414090a52bce49342b68405031a456c15c820f0d620fa4a5685df04f115b600191ab0ada3a8c75a8eb710a65cb22b6c00323564c5c2a3840f0a3615b210ec21d280e5beca74456d99fe33ec7348eb51d463ac40398e7a8343000c8d581a11d61155e19d934e8a2b000c8d584a48343120c2cf860b03421014266818d0e9a083c0e186b1031a52b43a98ad129ae2c820d0c4830c16145435880032356103c28d8eb52f223a8c73d863b062a068445d912f0fde21ec25d954e8a37167ca104515800646ac74e44ef82da043c25491df0b32039c27794d3289d0296254810f014a2f42204c409045508d62ca82348a23067cb5c43c589520f12281c66309190cd6254833487970aac1e544fb9faa014e2548315021e014a0d6c1ad09f63fe47b38f230216067c1b487ab101113ee2ca84fb1e0e3c8477588d10c7e17141b4844127a513ee2ca8475091621d443e9119101a042c2e28f64835b3bec0d68f3e84db11d446840f1a30e1972075c2730fae1fbc3e9885b0fb6205c0ba8315055e010413680f101d6183cb5444d588ea0c22268c55723b206e4312872f01fe15b225dc0c902be33ca22ec11d23851136072810524dd10a6318959b0835104635285ae8773010415983b901410f5e3a2831509e6010c06484a90db90cfe16b833e8773145493343a78d16117a1c9c18d05821d6cb0984cd29ae361a1a8c69305823382190c469030a1414161802911090c261b4829d833e1eac3f0940500160024bc3829c85eb066c5ec42d591c24eea13fc42d0c4210a2137c4db1485097e16f9472844f0da4155974081a711a40c591272556167c27f809322be1b3c0698226847f4ddc0f5423388722b3a07ec43f096231f2069c469012619b4327818b2556167c89382390d9e13042084051831a56ca001c0510006391407e846904661dbca378e2f1c76034c7268aa324921e8c720804d017e386a069d46f08d21dbc71780d31c8e38ecab986171c35034e71d82a3062a085c52e86e51c4a18e430b816b1c360da406480d3053908ce00180511c8a03f470a823f04661a4c725825f1c4a392423a846904de386c0c28d63105e38ba137c6931c96097c0d68e248467000c70a80511c8a03f472682331c4a08fc241826b887e4d0a11fc699047d097e234946f22da38ec948876f006e08bc1508e2f1c36085c18a83690192057ca45882710521fbc3fe80eb221e129c9558e46847f000c70a80511c8a03f47268bef046638942ca84692a9e21f4406823f1c5e) (ReplayFast.packedGroup 6 0xeba03ec4ff00060a0402395e70eea1e64b628b8d043a21fca564079995e001a02cc1a917b1001e003820500f2000c022876100ba01f2003c20500f2001c02c821b00061dbc23480450ec204c4001876f08d201143b0956f02220c0a02cc20500f2001c001805d008a1d8410d824d03b606a40028fcd1b16363c31f82a704a2400c02c8fef057e1e443844251800a076c001805d008a0e7cab5871d04b909360028003008a1d841f3956f2356400c2838fee8437000c02287610dd1081603c80071d5e081474585830006017473484a5035217ec5ed8eb4840b000c02e8e6924a20814b7a8ea8840b3a741028ead0006017473492511d5217ec75a852f0e760e32102c003040a3aa4b7a821a840b0814001421b9d3a000c02e8e6908e233f468085fb1d6a07c473d84f9035e0dd20f8c433051606043c38be12b6e17f404841ad811615b421b4131800a000c02e83e71e1a362c6c79003043601643c88fee80f3001c0d6813103e2000c032848300ba0a74126851d0b62247412a92ad057649340a98a95020a121c43e880d0506094471f865700f10946001805d1f2a3c4c4738f570f2209447fa42839e22406c9a68f9284ab120c2d880030a3a017414e812715d61ecc2138b750dde122c43a88730fda426491c9344849b000c02e829d03e20114ab78283255a04440a9848910e60b6c2c3829d091221d44458255049a0c7c7fa42db9e22406c4748f548507000c022956f050640947fb850720390a0e001805d05060a7623884751e250a0e1368003008a55bc24288750ef20a0c4688fc884db161c2bd901a83e311a400191ab008a120c02e876f2ad602a409381d101b229c4213859514de16dc17782f70d3a1ebc5338a6305b6184c5394131800e3abc0f88ead026209b415c84b10d0e2a4418689150cae38fa136cead07421a1c18641f1800e3abca66887d101a21cc84c800300ba39a42bd81ad016204c4140826d1d1606a4a6882cf053a0ae408781f107e20bf214ec00300ba39a40038eaf1d1606a4a66887d101a0ca4751426d8006001c7578eb1299a21cc84c805d1cd2340403284832bce09b4926818d080a067408c82cf05ba5344358819b050b16ac1074131800e3abc758857b08e204c2136c00300ca493408280071d5e533443a911900ba39a475188530c7e197c39e8eb7081e16ac136869d1d6909b6a668877110221cc84c887b119a21d441291190af611c42de82d709ce48a49dd855111c106b6003826d035a120c21b83bb0006017418b81ad008a55bc002900520060c447f7408d857602320d6c00323560f9c2348045090610dc02e801d073e4cb4ab580a902a60a840d6426d80063aa4757820580ba4944734410b8ede0aec9568281008a024cab78111011a042c926807304064592085c2810c4e2a3200ec2bb050201140498285011e007436540f5821e1b8a052c045037209b407f911680e7113c92080b101120464101820103ea0bf42a685691bbe095a003c0f5000e0294001805d040a5bd40858073053a0f9c17a86470f22086c3168ee8853b000c02e96f502164ab40a98587090a095414e421b91ce00147a8420580e6000c956815305760a04112805d040a161c17a821b0f2212c47c68ff71e0a36046be95c10c8e043c23a84a910ea21ec43b8065152229f49f7888b0fda22043b687370e82196420b84ee8437161c00192ad02a60aec140822500ba12c410d8ef31e2a3ba408784a90c5a2f44239888d1e32220434e95e11e35086e23a848b10ea21dc44587ed1102001400184a917a2477c5488a7d0a4e3d647998f511a86351c22484f10e821964087806509de1db410d886c85eb01cc2c392ad02a609563a283ca84a353dc43a888b04190816001876f05764ab414080450162120cab7808d086e01941ec924d2482080c10081f5043a5b1417e83eb0a9901ce00180732dea1e12039c00300ba3c44956815305760a040398f9322c25704002887310fa400c4068065249a04140f981eb07e2067c17e8f55059e1e447f982ab098101ce80e8d9f1b36000c02e8f111b421dbc22782bb255a01140588547090655bc0888ff3011a3d5421b8065249a08741018073212e094481040a581ea081412a8003008a1d840028fcd05ea0f9c46180531fde1e440528f5085eb18ac2c3848f053b000c022956f0ec23fbc20a805d1e0a042c43a887310b653ec25c826d2cee3d2a136c0452ade4a8a12ac00301ea01141028761000e1e12102c0f5000e049c102825500060a741368ff71f2e3f543c880a51eb109b62c3800304da0afc3c884b10a32123c43a888b09522a44293865915c109b62c3800300ba3c141368fc8853b161c14e84fb1f2d0a768b482838e8a0df488c841d0505095600180452ade0814093862b1fee3f242c385d315d616943b18ffd0e762be2106c4a90de90816001805d1e221ecc7e8847511aa1222052c043014906860bc8fd51eb2010c18a84f301921b72085c46f08ea3c3207ac005000601740038ead1cd23aa423a858701ea17ec2198eb517c218ecaa785ef0cfa21ea07ac003000a3aa408580071d5a161c02e8e6908ea3a2c241846d0a8e567c473887510e621dc73d91190fda4264440921f040a18e40d08225041a0df475685871d161a1c30e810f0b320cd407389bb289e126c07a84be841b0e84429865e8343))) (q (ReplayFast.packedGroup 6 0xb2400386931d6a0006000923d00ad000600180072962015c252805905ae076c23a873110ea21cc3f68825213202dc05c800b000200240cd819f035239ec757807d04563ab203ec50b0006001ca588d01057a0a04233921f0c720a7c1b380db02a2178497a4057a8be21ec466808f00ae3e540f880dd1f39015e439909910f6233443a8825241201f423a85470c860b5c5ec8b51016e19fc154800b0002015c14f809b0e3e2b0a047c07d0dae001c2418059057a1a9435180b5011e407481184e50229023e003800300b20af435286a309ca023c032924d020a517c43a887310ee482444080cf02ba4092067d0990006016400386930d460af414086a509ca023c03295e708ce06ac0ce8405031a1d6c2ba82cf17f603b4b729319175236ec0cd8f5f019e528a0d5c00700b2000c15e82810132011c984802f0602079487e415d800e40ac01f93552bc2026c7ab84a702ea01dc7fa408f800a120c21b808e816b001c0018059057a0a0435286a3000a11d432a83c902ba3684801901d2046019401f924d09ca0414b0385930e1621ec43b9519150a1efc440828717461db405a85cb0c29057600380590d4a1a8c0ae81198006019492683d90232081203ec0070006016435182c90356144c75886a50d0e3cec03e8eb710ee019444086d9249906ae0f8800700b20af400186930d46139410d8065249a52c47458eb11d5a3adcaf381ab0ac2164c3858eaf0406081c0e7876b0aea2c0210dc00700b20af400194b1000a120c35286a309ca3afc8038437255d0816001924d000e0af414080470caa0f24af3957526120874017802b212e0ff40e182fd04ae2392067c0cf2e45073e003846700b20af40018281008e4c2401782191cf607943c741ab800e119c02c82bd00060a0403295e705925bd475880472aea167c27f8ea326121a940ff802b09ca3adc73d845f0b261c2c1b4967118bd01f675b8ea90b264e0201ac22300690166003807d0d2601647ec80070d26000ca5882351d69016602c923d00f90166003807d000652c474e86a30006001ca5881db1d6207c475b873100b21c2c43b8ead1102166202cc003000e52c40ed873110e642640d580591d5d06ae439909910ea209432182d7042e18c45ec829f1d46066c0cf83671cf6061c393407d835601f423a80070d263e6c1db8f88835703c403e81ab000e1a4c41a41ab80fa06ac0e7848308ea09b40f885af076e001c3498fd31faa3f6c3b5856128fa2bca0f8c6a5000d073e125800708ce1a4c7e98fd50af6533443d887310ee22cc44a88810d4a3f6c3b5870b295e1e5c3cd8f3d0e6a0fc428281812b8e150c253957b2bc22c0408294dd041106ae03e81ab08ea0edc7e894870b0e3f420d5c07d000e55d401f84750eb105762418003000a10dc929808f95b2401c385900c80fb01f40478003000e52c475786931d6a05747568f3b10f6233432182d7246a12b20aec003000e52c43498eb50006001ca588eaf1d3a53340018007296221d4412864305ae085c318926b053e3a8c150813186ce2eea03ec07d01e31a8c003407d80fa023e003800329623a2a03ec07d0006001ca5884750d263ad474e8ead296a21d4412808f1d4618b432182d7042e39ec1d5829e811f000c00394b108ea3ab4a5a8875104a1a4c3188eb480fb000c00394b108ce55d40ff8475000e1a4c75a8e9d1d623a8cbc88e7b03ca0a8c16b8b79042e0c5421496b70c1e073a03cc0452add001e043800700ba000a003c079000e01f44918ef280fb000c0478079050234d407880650162001caf3924d023218fc03e8f1905ba456c34e8f0506723c6a03ec00700f203c4047800300ca493415681192bce0a0469a804708e6433c788807d1e26533443a9209223203a41d7938d1e0a025cba485cb0572067497a825280fb01e400380f1011e000c032924d2dea0ab423990cf1e2219d408c8d350162120c09882b900fa1ac2098c2ad0006019423990cf1e2213fc31f803f249a0414af382811a6a011c782812b01d205d478d87d7241248dc8a8840f0eea1fbc43a85cb0a365b1498184851dd2179c934899b0975042601f94f081e301e40028090811f01e40018793000e023c69d94608123000c02e8f0c811f001c03c80030f260acc0588071011e0424078805d0c160a2c2fd8d331a5e34d478c84730c7604c420280911e26233c788818d03e23ba408e83af04e246f43ed894f128e06ac415824926b90246202828b08664ac403295a508560ebc2f785fd0fb60a3c04888cd10560b3c0e1867b2f4a1da41f74131800601742fd8f191e0a04ac3db41098006017477940f1800e01e40018793008201745ba8f1501e2000c02e8f191e2a34bc6998065280217141338263116e22ec34e88231102229c78d83e50e16164c084851481e3000c02e82b308e618ec9c683c1225e21ec2468f3b299a3c6c7888f13081e146c0ae408f800e01e4001879305660f9c02e80f11e321a6403c800300ba120c5c8812716ea10dc60582f70d3a023c78d8bc3192903c6001805d1e1a10546978d330f260acc020863b0b923c540988f130af6533407893cd10ea17542e784f909ee13d49049119104a1acc05092672f4a4d7442383d307220db2098c00300ba3c3420a82b3040a123c9e68875241244641dc81311e210816001805d0b261eda098c59f084a) (q (ReplayFast.packedGroup 6 0x76c08f815908b10b96a378cd482b3049c229902d0c7611c41508159009e045c47b8ff705ca3d620acc1591c79114e24084531c96045c01e846e88a7174c2368453085238ea238ce49022e28dc1588ff688df22c43b8446d8ba62a5c1588e3b022e290222cd46f08d2326c71791971e79056624081591c3d114e08b826905ee28d2224c469008a02a415093b7073e11240d582d708a63f548038abd2059114e240864301d63fe40ac8f5a81d71aa47e680eb1fdd11261e5820581ba073c075808680db002c067806d1cd20814229804f090246442244453840a37fa224c7c7240a37fa184c5a72ec908163538e690d5a57240ffc2051d6101b600581ff1cd237fc027848100da3a720acc1590611023e357808e888f1cbc26741ff83fe39a2221c7350857166c58141ff819e1ab406781ff0d4e10aa0ffc1ff019d10be24082a708a510ae2408ea91d3a23fc5f382d70ec907fe35381ff1d6101b601e92df2669002e00580570d5a057202bc00b00ae01b220ec59b060e1b3c581406d8d5a07c202bc00b00ae01b408a9433083a11a40c58d6328de08bc1e5842585b6073cab98270883b11a40c586752556449c37584b30d921b3423480930ca619b2036c00b0d5a01b2048c0910ad1105e21791b687db16a4b7783ed05f6083a203c4f9082a18ec386400180021162200c0012be50ff60008bd484eb000413a43f18002153a1f7c001299d0fae000906487cf00046a643e5800237621e9c0011ba10f2e0008ff08793000476443c180023b1a1ddc0011f610ee60008e00876f000474743ab800239fa1c8c0011cad0e360008fe086f3000481e436d8002417a19fc0011f5d0cd6000905a8653000482c431f80023b0a18bc00120c50c460008faa861b000472943038002390a180c0011b250bd60008d9685b70004808429f8002406214ec0011e1d0a460008d98851f000480b428b80024182141c0011cb109ce0008f7084e300047a9426d80023dca133c0011ee9098e0008f4084bb00047b7425780023db212ac0011eed094e0008e1c84a300047b0424d80023952125c00120b90926000903e846b000481c42238002394210ec0011fb9086e0008eb8840f00046df41e38002389a0e7c0011f9d04c60008e3081b700047f140b780023b12036c0011cd6002c02b81191c0101662cf84ff030206cc0dc820a80af23bc00091ab1d55002e06d805900163a447da8ef500ae38a405b806d1f3d02de59b95491f15015e7da87e922723e7a005c05901b619d402b813100163c9c72d8481022600ec027924f0f8e42642c680b680171abc00541319cda0464701405780b2407406d813100b254a40c4867500f65524a5880571e3a3ffc7ef80eb208504c6756805981b601640e781311d15077608981e2839f3a2ca94818f2a9252c40a3c427028d04660278481039d016606d81dd023201620eec2071cd212040ee8dfe811f37fc74e8eb7010e5e440278113011d081e7348eb101b61a9c06d95b5040b3aa40ffd3fd1d65036e0ae80db03e300047c840db81b6033a0eec04f039f4b7c91141bd997e28141a6407b88ca024c0228065086234e4221406d83563e4c357901d001755247e88f111c8a408c02182690226013c385807b00161f2480f8825265235440be806c83570114abc82f703b90576000900e82631a9c09841479de63e242148f8c82631abcaa48f9d1c4a3e5c7798f891f321c2c027803b0226002a08cd5b5022b16a40c5929101261184a3794330d5e08bc17c8213041e5b3c091912909b24aaa078c0970a0a1804ae340eb8ba610a206dc0011e1e0004a37822f1fe2036c06ec0012025036e8b6804900fa013c08980011f9e078c7a940cf80023aaa05ad57505020af4926820103ea087484b82fd07d62392048c3ed0acd023e385800a80fb00048d58e4280b346ac21e91b680af54a40c484651a721054aa48f111eaa3fcc7e8805b028d002e13485d300f61f3c30d40078b36118427f8c6d0ace06f487f918d00a22f4c9b540059cd24ff47584003a0020006078800300ba001400080070d263c62002c003000e52c402e800508e600042e08e68800b000c02e84730002001c78a8ef3000a019402b8f111e7621dc440800b249a1a9408284a11e35002e001805d00023c4400394b1001639a202bc003000a019402e80011e2a001c239869300ae3be414082bd023249343528f13020a2f0c78d857b299a1c2c3b5887b10ee233445988810f360fc417e82cf278e1a043b68bdc80af001c001805d000252c473482a500ae000c00394b100ba000473480591e26533443a9209104a09ccbd281311e090166000800708ce55d40ff8f0503ce3ba202bc00708ce000ca58805d000239a415082c11e0a473c0f392091dd221d40c081ff0a0a581ca66874f20550016001805d00023c5400394b11cd211cc241843701222e0478980051e223cec439885b24ae0134852800b85221e4a002c003000e52c402e80011cd2167c27f9575000a011c14082bd23664c6a002c0011e0a001c23380030f2618a411080eb055e2fa425386710a750006003800300b2002c00280010d265bd4805400b80ae48f400540578006015c03280070d260004005805908ea3e6c81795e703e2447481b94430ac21234810859f10ea21cc8149209019d015e003869300021dca005c059000e) (ReplayFast.packedGroup 6 0x168ca97809900161a9c04380eb1fee401c22b8f5881d70b5c07540a5815e076c031809900160114240956f29620f2c043863b040a1d84052800304e2016c0b386de840b076c0578063008a55bc1e594b1040903c623380f086eb12041ba414f895e053a187c403061d0cde20a870c865f00eca07424f808e1df207fc32f066d02d623b83ac80b3016405a86a70a72392c25482ad0eee02ee3578e4e816b14e41814059815a305402c92471c91016602c92471c89016631d86af00b2491c7278339023a1c2c1568e3b057206342728b76815b4bc41814063888e001403180ad0d5a1a8c04396f5000600fc254817705ae0ab491287db0fa61f5c897882b21321fbcb7e93bb01760a7c007819b0b4a1132056c6ad0cea0574b7a86a30b3e1344043863b05ae1212031c005088e02b403185a32b92305405a9007007e05dc15692250fb61f4c89790832dfa13ac27990311eb2103c07f40b5ab9218ec3f482ad049e1abc80640638a26011c06e8281096212a40bb806300ca493405a80870d4a1df414f85890e1622d205ac177007e551c1f9406381ba19d421b80032c0617cc031860718fd02b62238005016202b4ae48c15016a40749fe9002816b1954240867509fe1abc003876907da054c15682d72452231490484aa815b011c06e829102ba120c03282d7015a121c04382bd016a1a9423395750efa0a7c89383cb04ea1c2c2f682a917f1121e3218484815b18940dc851b015a2392242c2ad007e09c408e83af29e245443e983cb0e6a484415c84052dc5120e06e87e90005111e0028487090a120c03680cf0b461a9c24481b92942130c105817f0a261a1c7598dff1d460b5c01d8113088d122624086a70b4601b47598e7b0c7613cc20f8ea30572144c34386af1d623adc27285890e761c2c5039424890f001424195c9019d120e24184858d5a033a241c0cf03ff1a9c0ff44758b120fea239c71506190fce1e582b9246e48942e583f281f718ec01f80fa88e318ec15a8bde88df12a422cc113064d0d860dc850b06c10a1ea4d8889111a0a1c9c342c78a1e0b1a223c89b02f20aac45b88bb10461fbc36a43278e8a05e42928889111a20f4143c7ef00220392002c057000a1eec7c4427d89e617949c2851e80af079c02b80050d5a0a1c223827d064d111e3538fd1203e2aac80e42878d5e0a1c2d186a7096211642378447010d11be04392a5206111667ea8fdb010e1624385873b095232949fc8ca2850f1a9c7e8901f0c7650d4159913102a6047414384052ea10d4631d835088a70acc3bb44478c760acc12743938e160e4a1cdc7e110ba17e21c9c4b710dd023eaab84a9022615cc383400583ce1a9c02b81e7000a023a07fc1b90e9a52842b580ff26b10d86a5084470ad5023e3568eb0800b023c30586870962001475484310d5e494c30581271d664acc6538eb6800b182c0028eb286a31cec59143238902105443480b2846318ec01e84810ba609a4330823124f1079e02b80cf039e09f40ae411b80721dc207dc48110ad015e07d85130f76015a07dc0fb0d5a073a07dc1e70d4e03ec08d851300ae4bb418141e781f6046c289805703ce0c8c1a892ed1c550d4602085a908a6063420284cd041e04140cd974d1c910c8e08d81e70a26015c19192ed08de38b2191c0410b520c8c0c68405099a083c082819b2e9a392c3a38360864711b41c941e78a26015c0f392ed0499079e976846f0721046e08d86a7039d046e2898057007e073c7178f891fae16a4089974d2a0e066cbce818d291103ee05880fb0236079c1cd80770d86116416080770eb6061c282840503660534b0988dd0de60d4419783228737144c02b839b084e144c02b83611f310e6e0c385050cea10140d9851b08e203742d484612b6a5bbc1cd9007099643cc818973b204911c6237808686c30acc1b0446f8566174c1b0d3912719079e08d80fb0a26015c0f386a70c920f2a0f3c51300ae0d847cb8f8d03ce3e621b0c46d06c20372236c1810a0a16a423096ef28961bac25986af17a50d861e5808703cf05d48e1411b81f6079c1b0811b08b31a9c0f8411b85821d6c2338405031a584c1e38ba92ede082408d94d721ba54f21efc2db053e1e3c13843cf85b609c400184bd09f90d862898057079e19d41c983612b6a03721b0c18d080a03748168f590b521184159820f264240941b08007224e070c1ef41e781f6144c0f38056879f3e5c1e791c31f31079e0f386a70726114e7fb902d02561abc8184393823a470c04341e784e2079c1e540fb8a26015c7ea8f8901f6073c2d495b507263f5c224d3fd1f9903ee7ea81cf2b6a03ec7e48fcd01d25c740594131856a028205cc1850796116437e4037801601b401484490d5a056408781850902114c1cf801b006e1d9ca17819b06ce04c4240864305ae085c8f480b882631dc4098445383b6047c0c283cb039e114c22cc469064a1bb4379962e870b2cd459583851651114e08786fc889300a4356802929621f4404381cf157a000a014d4e5005105661389197060500a60ac80290d4e0a72014c6a7090252c416181cf060600f4224818500522ed43b34449807a2bb40cf827082b3056478a84491df2049c5ba946f03b6047c70a811704d22c7cab3822116751126022839f16ea049c110844914a62aba224c10f1481056622482e528de))))) (q (q (q (ReplayFast.packedGroup 6 0x17c04c80570a2612c405285730902190c25481770d4a506c2d789ee814b144c18686a309521a94125824f0b5e44f495c83168117179412e405f801a1a9c02f407ba00a3fd47e980bf1ead017e006805f0592033a02fc00d00b2076c05781e71aa24ca41e5817d084900be00686a7005e076c05780ad001500be00686a700be076c057800b0132015c00680590cea057415e82810d461a94272829f0afa01ec03295e7005e1d6c202818d2a2603b2017c281057a1a94233804707964c240ba802f04320f7a03dc291079e10dc3c380f080bf003402c86a705b50036045805903b602bc006805f01321194005807b1c96409c254811305b23d6c972817d009202ac7eb82bf1ff218c40bc80cc80f7022c356805f001a022caa4812700f602360c482bf24b101eeaa480af03b60264005805900f6023427680a502fa496415086af01663f247fb8ffd0e7608c2059c03b0c76120423740a580b202bc0ed80990016552403d804f0d5e0682046c51309623f4c7fa86ef0952044c18a8b5514a6313a03dc63b1c8e38ec71787450195017e043805f0d5a022a02fc07b03b602bc02b808b00b2029404682b90d5e139436890252056162402f408d814a022c03d800d00b202cc357808d016b393c71d8107081a206a059c63b22b23fd2052c07b0c76076c05780570116016424086751d5e3ac42768573014a0ae43578eb709ca1cec3b5870b0f2e23cc4338a2521e628aa052c0591d5e15cc27685130c76022c24083a10d5e3adc3b1876b0e161e5c4798867141a125c4f3407b80f602bc0ed800b00ae003404580a505721abc27280b3203a408c2be805e8167101402c84810cea16a4230818d099a083c082819b023639240598e4e814b029403d40b38ed615f438581bc814b022c05781db0016003435780a501d611b4811812b1fe5029638990931c7501ee05781db0016003402c808d1c8d0036045805903b602bc006809908ca002c69c80a500f6188c059407b814a003404584651a7202bc0ed80990016016433a807b0167409c7ad92972011029604586ad015e076c00680990016022c022891708ca34e402c867500f618ecabc82a12a52054c05284ed0ae6461410240a5a00a3d5c22b8ff4801b02940ed80af00ae022c02c95c90d5a00348139009205a13b43218322801b022c05280b50c76076c05780572b92144c02c84810166067416784b1095205dc13c800d29360774444817f12a2327a13cd0050d524092059c08b014a02d40ed80af00ae572402c80b309da042c102cfef2a2a3fda085c2b5119d02ce7fa9005204a02cc8848470816b18ec0ed80af00ae572402c8eaf1d524a7c05a40eb9e9604ac7af40a5810e076c05780570116572400584810cea18ec05280eb033a0b3c356800d03ba0814282810a840b025c15c86ad033a07ec0a682e904f253a437896590bc507767a886a91eb103ae05781db0116015cae480eb1fde1ab47fb82052a2903ae04580af03b6015cae486ad03ba022c0ed80af0016029438980ea840b022c05281db015e015cae484f901d6077616b808b08da042e80186a9203903ae0ed80af00ae57247a886ad27fa3d62052c1db015e015cae48059200a1ab49fe9024811703ac0458303010e02940e7810b058a0f2a052c0af03b60264005805905b613b405282d9079609c40c4956f057e006c055844f24ee0dd2075c0af03b6022c04c800b00b2120416d80870c7603ac0e792ad0222054c138949b07de4b12075c079079602bc0ed809900161d1431d805905b6032e2b984ed095205e402183151646004436e408b8162021c067808b0606023601c8b888117021c067805905b6022c38a815c8117076c05780570502011c043863b019e0a4402c82db090219d4046832d033a0ae4167800d04e25d2493a808b212e09e431385df295a1ac2006c1af16de4c2c0069288811b021c1e582b509024c8409580e904e20a7c3ed87d30302103c2d5882b2132083c0cd82d705a9016604686a700b1018e25485e5270a149a02cc06300b20234181804f015e076c04c800b019609c40be932881970c0c2f287f10f9a488c181408d811a1ab40318303019601640c480af03b602640058513090255bc043801b0c7612c4ad284a904e213cc2f281610fd6254441e40cb80c60c0c1e580590216021c0e780a5807a18ec18082f5009e02bc0ed809900161204254817902260c5419380e7088a032a046c05900c60234075846503720294aa4804f015e076c04c800b0d5e068404341b98b4606e4285817d0366082a0d0c20503ba3fdc3a284a9034107762e9826907263ff40ee8f5e840b3f247ed8f3d0e8a1624254827c81d7016403180af01d60b140ed8099001603f62898087024e073c06e85d3095203f2075c08d00b20f2c075810b815e076c04c800b09020444138808709e618ec254803b08b103ae1e5808d010e016405781db0132002c3a281cf01ba174c01e826917c5023602c806306061194aa4808d014b0624a55408d80c6392471d8747085238ba02cc06303b602bc0028447011a1ab402c408d83b602bc223800500c6016435181db015e111c03183030072021c974923280c702bc0ed8063014a5524039c2c5008a024c3b78111011a042c15d92ad050210dc03283d900e5029605281db015e018c5308435008a4234150891725ca) (q (ReplayFast.packedGroup 6 0x8bc234800d031651bc6b1812701ba01f416d8071087e0f2c13881af06d22e6c1b98c5880fb174c0e7406f879601bc0ae406580ca01f4181800d01f601e41e5806f01f6003403c83cb0652041c12b406f85b609c423f841e80cb1a6400680fb02fa01f40328437060601e4088812709621a742d7913d0ec6322c28b87b280cb003407d807d060605f469c8941008a0194227845107b249040d982dd0d3a16bcadb83430bfe01bc1d9868f1076128a03ec0fb00fa00320cfc66f04a105660bb84a919b2497a0a5c3691259051e31f82ad22b9046e2e98269054e303a08cd4312915041e1b484f9055611fc064815f221e55343ff80132b61040e39d8af127f22bba07dc69f01f6033c923808681f7033c18180fb0d32037207dc00d0c16021c07d81cf08b6021a07dc2910162011c31f81ad05c21a740ce829f06720f2a06dd4a71e650036002800d01b63e6a07ac105094e137421040f1812e141422f40db8d3e00340f840bf886229fcba1810317cd003600680db0d4e02fa06dc6930019035e21892a881ab12a481040cb88c20c2202bc05706e102a624b8a5880b311841839375085500762cd84ff099231b2006c01d000a016400680a905ca39348cb8f5c817f001414740a988d20014057804529ca51bcab580a90542032c0d5900b04723f647fd80bf1eb9032e1f580db0796099c1b48217021e0324655400d80b2003402dc0051d69016600e805908d21a7c02d804529ca4cb4ab5946f0152054c1508087039e09c413a8217033e03242f5405b8d3e007402c811f0606021c0ac804f021e11a40c28d63039e02e41538217073e006ca17836729164cbc4134041897a010202cc00d0d3e033a01bc5d3054e475200ec00d003a00dc0ae80051d5a55241a595292af23f447f981530542407c81083150d2e50d420d881510965c4434d9022806f021c00e800d01960354002828f006e0374066805a806f12a4002828f0b1617ec001847b0c7e00dc138879100b20f2a06ac00d003a032c06740cd895205b408780cc8197162c00280cb2a920d2c34f8fd900a63fea065c0050d3e3ad200ec01d203e007408f8705066500760068005003a032c8108e451d5a013c08b95491fa200ec08f84b1249e28f447b87c90d36212481182a7115a28dc06a80d7057e5c447f940eb823e3eb2066d75324f6164202bc7450e76015a00ec303022e02ca006c00d0ab60072006c01d0d3e03ac00e800502d244ec00687d30fb240a444780cd2042191421896e120150336289858b0952164425880cd15bd03ae00e869f000a548c72640cd8b4240da04fcd7502a1007600e80868083108c430888309cd007600e800500820894147810f227603ac3ec815d232603340b4913b0fb2464c9bc82db000a0a3c89d87d9232605a4087828101e2066c04f81ea81e318fc8c0829f246e0ce42e59723079503ae0b8858b021e44ec2548ae70fb2464c44781f303d608342c88527068a0e3c0d3885480830014147810f22761f648c98041019b09c4288809f8b2e016e34e829e808305a489d87d923264de416d87d70fde1f6c4158817039e0acc01f801d0a1601040ae805b024e03742e980f50796061c52d405b8566001414785fb0006105402d809f0336104a020c16922761f648c9937905b6142c44787d70fde1f6c41582b3021e0264289858b0952014c11581f303d6164429380e7018a003c1a2819b034e0fe40a582b729150076a918302800b01040028119003a03ec056c6a71c9500360b4913b03520b4c3ec40058082001400680ad0c1609aa065c11f09623eb202fc58b023e043c02f40ad82320104056824c8167057408f8332814b165c2c583348083010405995c9014a1a9c06586ad2059032e3f49008816702cc00e800509020b5c01f94830fa61f5c84c87ef081102ce05980ad8d4602b2059c0dd02ba00740528087000a120416b80b307961a9414f870b02d20a7c2cb82bd09ca043c0658271030e297a065c19f26961442059c01d014a021c15e82a90d4a13940ef829e808302b4353801d000a073c020816918e102b600e803f1712021a002c0050d4e00340f84005803a4bc40068005015a1ab47cb4005803a02640578005001a07c471295c90fd23e3a056c00d067e029607d801d82320072036c11f00bf28ec24b8a3e80af42ac7fe403782b6067c9628520803b00dc00e95491bfe1ab4aa495c903fd007601b80570606144c0068481019e07c43b7801d2962162c043863b00be10cc00184150e220b6c16b805907961e4435582710b724f841cd405fa962021c00681f10b1612a400e82bb0522144c2588281008e02bc33a843700ca0b5c02c83cb048a09042ab85b1187101662eb820c80af02bc036954929ca057201bc00d006e144c02c8057023e12c47d68e2480af00340578057296206ac1a586ad028e017c2c580a52012014c7f740a5814a1fa481640a58b16014c2178ff680bf3f5c2248fd480af1a9c0578005021e3a7428986871d66015c3578eb680b300dc181800d0902033c0f881cf296212a40b6858b010e18ec02983cb0f2209c40cf86e124b61faa02bc16d0c761cec2c88891111a44bc3f796fd0cb608b40734037815e01b401b815d1c8a52c40d590031fa2407c21786ad203900be960928a801b003402f8539005d003600686a7005e016400681db015e) (ReplayFast.packedGroup 6 0x3f40c486ab227a16bc5c9406186fa1d14292828f04ea09c4449863b00c1019602e84b10952019421c8069023e59cc0f840698586301c9d2801705922fcc6a896050796179c62b82a306d2098a032c4a90962017403281db021e047c05786a10149019602e830311b211ac16180ab00ba07c40fa86a3022602ba000c0010116032c03493af00c9022e067806b0116017405b8171021e03bc14184a9007e0a1caf5830c81df02dc08781710b1601aca2087d9232608fa05bc06b0116000402e83bb03c600e4254817702260a1caf5831081170004045806500d202dc065c3c9002a086a034c05d00d102de01c94410fae50f40cf408b800231ec02e808b076e0ee408783ab0b1612a401d80a68117017404581e304a612a4087803f0b16029a045c08b0b16510408b87d923260992045c66f1e6501a614180150445019618283ba80b7162c851400180ba02dc000840500b654c40da817f2e1647fc082806507820f241dc831f0e1e086a032c08b10b201941f58715051501960bb84a900720b1c0888287022a489427587d7029a0194625405b880a02c402e805b2bb60704a968069059e0b7c06583c907720eac10d84f3029e1792065c17701960e441418253044600fc1e69224819705dc01c80cb07d6099c06bc6092449032e2548039019609b415692250fb61f5c41587ef2776003c19740cb8072179407d87f10542536a02dc05d00b60ee41d583fd0e020c7a02dc05d00b6022e239839080b705dc200805b01960db411a808b0fd6420c14540cb8952526c522888d0c0a094202dc03902ee23640cd81090952044c4678287055a0faa000c0b700b654c407a800100ba032c1dc831f277a086a065c3cb00ba032c1c8810b0619032e00083cb00720aa405087db225e233c44d836c816f03bc20280b7036a05fc07a80d6816f03bc02e80cb07920ee41d583fd09e603242f287eb212a216c09a819b11b2086caab86a3016d032e02e80cb2a5a507402680f70506094c11186430d4613cc20a847910ce56f412640f7a83a009400b95db05be070403493cb2a5a0a3c0bb82c1080a02c408980fb07ce094489b86a304e603dc1a7826281f712a427985e50fd61fc43f787f5212a1f644468341238e0ebc292820706ce0a9439a913707860c6410e40cb82ee01740a3819b11b2216407d8283061a088c2548643019503ee07d828b277a092207dc40101f6022c11a814f8fea0d020a3c1470506094c186949b0c8611f496241478802042407d874b04cd0426200808b0e5a097207dc039028d03be02e83cb0002016ca9880f501de0ee410d808f063d03d6aed941d05be008c0a740ef80ba0aa407788cf061903be01c80a10fa6216c467828b2a6208d4afb86a30495016e00083cb00ba065c07783b900b60eaa077c05d01de576c0e093cb059e082c08485710b4a00e415494f104aa1cfc0ac40ef81ea216415480ef119e0a2a077c2a901de233c12e40f580ba54b4a3682cf021200e407a80fa8213042412940f5807203d40a3c4a902260a1a08ac235082a1e72088c36d043e0de207dd4f104cd03d6a78825c81af104410740b7816e0c7cafb952d0435029605285b916a50356a9580112711032e20a941a815f10fc5a3407da6e6000a032c7ef018a0cba02dc0c914921792027c06b2a5a51b446c93eb05fe51e2022c1832a5100360b783a4800f089c20f400581ea1a9c032800d000a001c8198045009e408406a828f1c9a044caa4808d1fb23fec3a28179062a039c3f7888d0222149481484f303723d72027c065000a001c006828f206601140578114808b0194002800d051e11948d5804500fa34e4810891720163d741b78ffa800f016c065800500ca001c06a902100b605dc25880d720160a3c027800d048e40a42d186af0d5a40dc9fc92bb205d035e003800500ca016c14780d520664084ae486af1fb2114c81b400780b6001c065c00500ca013c72680392066024639a8146800f003407a95b5000a019480580af047216a402d804f0d5a032c81484ff0d5e001c04883ed21a2063419d8bd32319032e0328005205e118400685a917e24c147ae886108da512c44180cb094e096c81b404f81ae03d402d8087009e019400286af0d5a40dc817870b01f6408439d8589197a187c2dd94f5197632d43078bce81f70014032900b00ca001400684612b8e3d7481790370e162fc481484ff16064dac0c6957b1ff60ce439e86391446117a027c087000a019402790210d5e31e481b404f800a019400695b51c9a013c23095c70b1d016e032805a81af03d400685a9000a019406b8eb520421b4481440f5800a019414740d78b460a3a032c69300c9034e21080d313ea138449940d381ea136c49e406580ca021a03ec0452a52035c101952e80cb1a7c0324079ace2148c22f407389e612a436985e480cb01e403280fb001a01f403980fb001a01c4a37869901f901e6039806501f60034058807900e20b141e5815d0e8a01e415d8699079610fc34e87630556304203cc7b101a501ce00680fb00ca01cc03c807d8162034c34c815d07961d140e780dd00fa131203cc079060501ce0068073060504462548702820f1cf43a2833480df4a1c00140658d320444083806500e203ec006806f01fb0b1407e4111820e019403880fb001a044407ec0fd02b9041e03280fb001a))) (q (ReplayFast.packedGroup 6 0x6c0ae8173062a043407387eb0fde425444680c30336527413880d525860b6a00dc1ab00ba0c0c1e5800d094e07c400d80cf055e0f8200dc1ab00ba0c0c1e58225001a129c0f880c3033605ac18a810d01ce1fcc3f5882b212a006c043978904e2047c05c401b8356017418183cb0d260c8414780f904e1003605983cb001a033c07a81f1001a033c05983cb00fa0b6c07b82c30576021c0e785f104e2014c0ae83772c624edc00d852880a715e402940f783e2003406780c3035602cc1e5816b04420c0c086807d05b603dc13881c5025205742bc8135027e04dc0e782c9010e18fc42141378796089418a8137164e085418e8353070904dea11933706b62fac0ec87ad0b6904d61e592ad160e073c5298b70825311a4a2a40f783e2003406780c3033602cc1e5816b00fa0b6c110830302520da41b9880512f2065436094e5039d02ce0f88221060601f416d800d019e02bea37815d02da0afc057827103064ab41658a4b039e0a9c04340af8af24eb40d181ee80fb07c41108303021a003406780d504e2055403e8a31016606ac04a8469031e02ba07ac2ab054603f2061c1ab225a236406140d583560724257912d0187000c00a828e815f01e413a8a3881030034067407d8442047a03bc63f113613cc9e9400d84420c0c01c8099035603dc03b827100fa07c40ab8199010e06bc0e7800d05b6055c32182a5014203543e9400d81ee190c03e81f100ee09c40ab809901ee06ac0cc8087035e073c00a800304420c0c01c800d054a0b3c05090bf0fb61f4c3ec819b105642548c9813704ea03240d5819b013203dc03e81f10332021c03b827102ae530409a815d09d6119c3ad81ad0a7500460088445026901f603b827101ee06ac04080870c7601f41e582b502c602bc3e980c3106e0b6a061d09503564e2481d801100064dcc9af407d81ee0204043863b035601dc138867504420c0c01c80f505b613e403e815d295a0a7c3b580610afa1934001407d89f211f431d81ab02ca37c43e9908300fa496a040c1ab00ee03dc33a8221060600e406180f501020b6a07ac74900c902061108303007203dc03b80c304e219d42a380f502ba05946f880810fa503d620282c1031a1d6ca5695132a7a137c14f408189f211f43218405058206ac185909510b6440415281cf0d460374afb800326662364b818319033619a4a618080818706ac13883cb04ea058c15480a10fb61f4c41590952422572c167800f2bb604e427c82da80ef088418181ab01ea0b6c03b824103e101de110830301ee09140438077035e073c0d59351000601ac07a82db0072190c152821701421f4c3ec882323260a641678d6d018501de0b8816f02ba01dc1e540f581ee06ac0e480f503e2005400190bf059e190c0b4800d84420c0c01c800d0d12073a122c099035606640f8824501ea0b6a122c1ab048354c403740f7851e03dc156812481ef0a3c1108303035603dc08681f1225a4f7c0cd81b505b646f413840f784420c0c891828f235e06aa006c1af010e02640d58199051e0ab411083030072026c3eb87ef0e321f6c426882b05c6090414f800d04e24854b0b8017004a01341b3948b074a003c1e582b901ed00361108303035e021c120829f055a00e404d87db109a09141b4800c848b06bc0438221060600e404c809b0356066414782ad0fb644bc1e58247048a000a123c0870c7e06ac171829106165c94173841923c65c0a122c22126e20c0a120c0990356066434e828e835f06bc352829e835f0884181824107960aa45c287d923260fd40d742418356076c349828f002a000c148830b04421a8c0d481470cce03fc301422180ba06aa002c005044108fe0029142847300143c94235800a2dd2119c0051dd908c60028f2a845f0014778422d800a3ca2115c0051e2d089e0028d3284470014698421f800a3c9210ec0051e15086e0028ee88433001477c420d800a39a2105c0051e09081e0028f1a840b001478c41ff800a38520f9c0051e25079e0028f0c83c7001479041df800a3cb20eec0051e29074e0028efa837b001479741b9800a38620d9c0051a5d06be2cb962a80cb001403241ad8ae21f9a053c7a72759010e2c5810f008612a405341898ed611f42c2915282eb0014289818881d303a43e9885b0fb62334897803f02ea0ad431d83f708f217cc40d9083271a4c7c98891510cf61c6c24d85cd0ba20f6c93841ab800a0a7202dd4410fb2464c02d41a9800a1a4c03241a7800a3bca0d0c0050ca239120cfc897118a2e2c8f2810a832f125c64441898cea01920acc0051e2104ee09d845e829f076c005414d8052002a0a3c6cd0d72176c280413b873a04ec2b340278d92142409d80270acd04ee284872b08bd045636686530705042641e886711e22314084411189e64e6c5a5410b8c7648d2084c67b0c1a1e5a07ecbc7039d03ee4ab8215129503de01d810d2726074a077cf5d1eb23d44aa4836b1e79032e0be94a9108902de339975e815f16fc04340a589da56e2045c09708a901a631d813a80cb0a74000c00102b9018627c833680030004030805d0465018602e806103b6047c08784b10952029435580ae80c307c4035806500ba2fcca0e84b10952021c030805d11b206ec058933300d650740a983f101fa0afc35585af04fe0c3c26386c907a1018620080610796) (q (ReplayFast.packedGroup 6 0x4daa00ec46109fe04ec0138115003903d6040822b01d71a9c06340dfa1ae20e463640c7810206aa00ed18d003a0cec3bd40c3831a0c3a040c0c3010217a2061d52d27be0194061914101024f7c9e5926d018d030e9ef83a300c9020635780df01022edc06140df8102030ca9695cd03821694b4686bd07fd02060e093df00ca462c04040c38b4a0704a2693df0d5e0192031c58900c502e631f96ac816b003c7fc8179045902b6a5b8afb015500ce03588d92a2237ec0808032814f068c053402f8afa00ba004c30300121a7c726402f8ed6030a004c3030d5e0c0c0ff802f00121a9c72580f70cea025472780431c3602d471280ad28da1ab472485970e1602e417882f3019a068400d84ff00ea1a2c00f83fb179a32e4339860f0ca6170c65940b98c760c0c23284611bfe0684a5382ad0e76455a05ac1ff060617a401740ad9c8211e420a81ff0cea0c0c01780090086386c72786a71c9618ec7128111034217dc3224043a02a1cbc1ee400983fe0c0c01793cb0cea168c2cd85a11c4a00240d09015095e142c0e4872f0ade43fc075402f860607fc0218e25005e391c33a80950d5e0d34727876b0b0a030a021c303015a00bc723830303fe19d404a80430d5e1ab41a68e4f1c9202d40d095e91c3613e43b5863b03fe02e405dc57d119102e60ff804d00d6532a05ac76b0c7611f428984ed0aee1cec5098cc1021243a465b40438c76391c23e830303fe15c42d685a91c9e06843b584ed119201ac7208415097a02e2017ce4708fa0c0c0ff846508c611846ff8e4b034218ec276802f0086390406f80b50b5a067c72740b58606118c7258e4708c2068427684651bfe11f431d802f00863904841888901be225c05d8e4f016a02948d384052d9102ee3578302808707fca3688d92a620b3c0cd8e1b023a12d2017ce47060611840d084ed08c6392c31d81ff1c4a15e40178e4100d623243b580ba805f0c0c23081a11c8e38942328dff09da118c725908311125b0405d40158d5e16ca004c5711c4a00540ff8e1b008637fc0ab802f0342166c2d38e471c9e11f43b5966f112e227444c87f9119a217c9b08009260a3904035946d11b20d2416781012ab641f2017c0431bfe389401780151c36055c2b8867503fe025407a888901f611e4720806b28da23642af855d085a544412c84912e5103ee0ff8e1b09e61a9c725863b2106496c9b98e4081ef0734b0740f59c3612a4a13402f9c36010c6ff8e25005e391a021ce1b1c4a03d40d08e1b1c4a056c00a811f096212a40878b0d032a2ad40218e2e81eb00542cd85a71c8e0624727402f82ae15c423e81a306aa202444b855526fe42bc01740c78ef607342a240c395e6125c56e40b9a5fe154a057c41f04e101de1b4807680e301c42d4846109321ab405740b39a4a34446828d1700d23332057c2ef28da53ba038c0af0542083405c82cd0d5a08ac31f80c300e218fc2d4818d080a083cb6784cd01661184091865f088644a2061c69f018a031c06188b701ab081411a938c818702cc06140c7843e078c22e81d2818b56d40ff40c3840a063484184eb22965bba05cc2b9041502ce460919f075d02beaf4820b08c216a4ae3944b03020ec424f85a908c2571c3ea944a813f0034a1981a8813b027435386770795027635381a8801f1a4c10286a7001d024e04980950419012628980990299003e33a800f009101f601481750052012604c814f001900a60248029001601f40e58043043501f61058029001601240b682b1062a1abc103884f2df90126aa482188053069c014800b08ca18ec972817d0196012404681f30416001423e84ed0e8a05e407d84a92df100a6aa482190016086c0d38029011a082a014c16107ad002e0ac809900161ab4014404188ee010203ad57b27f24daa029c4a902b1006e04a866c802b076c006400f8a260192006c05300ca006c0e7800d29ca033a006c053051e006c0e7800d03560254148830b0442003c15082a9055a0f2c043801500061a8c0d4814700ea1a1437985e128e901d624e8864801f07c40b48221060600e4029828f001a129c0d58b850fb61f5c41587ef23ae560c062800f04e201d40ae81b105b6142c0e4973f02a101d61108303007207c40b48b850fae043400684a70fde475c073958304e2003c06287d923261f6c4158053051e141403a83cb2b960d9c04f4075830e5cfca17405383560174092801b039e003425381f10606014c03a87b1019e0ab401c809d0fb61f5c41587ef00fa02bcac18270815f129c0c391d7018a003c08c407d8f6205a4067407589620032029c0530356006c0e7812507960aac1e5869305761dbc551869908d21a7421d81070ec63042029c12507960aac18181f10356033c0b7919b0fb61f64426919305c61a7414f83f5074a0d9c13a961705b60434168401b80fa09c403a882b0fb606ac02e8303003607c402980cf054a05a45c2407d83560174181803d0036003425381f1021a05549a387eb0fe242543ec807d0f52033a03ed46f018647ac0ae407583560174181803d042e006c00684a703e20bd4180810d00a6033c152816901421f5c3ec87190fde464c8eb80e7018a0024063831300ea0984a34815d030e1d9ca17819b06ce07a4bd2823f052d014e0f881ab00ba0c0c06a80af05b5006e00684a703e206ac1e5805d0606) (ReplayFast.packedGroup 6 0x302021c03903c1006e230859b000e001435780b100864f2c07b80ff001e006427f801b003a01d48af813b011251b41a18059176e0bcc178819126d60ef41b24043800e00149e580f701fe1194aa486af007601d427f859b003651bc00e915f00860224058946d06860c941798364808b001423280ac8087001417882f72afa431201dc00500ba0014014803b007f02f4060801705de423201dc009022600140148465015a00ec00c811f092e28ea01dc4b10052003c00c819506fa027455a811f08ca126457e803b16a62d5401f8b1b06fa027455a80190d5e0afc3568b2f084e08a42c585971fcd00fe00286331e6a57ea01dc005039a006408f803b04de28fa01dc0070052119424c800f0c5e0d7438b86af057e4fe402883c280530064007819318f603cc0078005005201740044029803200a47c98029003208ec7998039264e1792014c00f000a026400c823b0326043c0149179146244541b184b114aa297c52b84db015100a600c823b0132064c195402180320032007c0050052003c00081c92259003e35780050042072406082e30d4e003c24a8042801f001400381c90a16008c0a8806700d600c418d800f231a1a32014c005202a47fc0a08005010a061c0e4850b02a200ac47a85330a990086af58004801f001c364811480170afc0ca94b6800f0254002c00500160562002c0050d260082002c1ab0d5e021c00380050a8e032c10380cd03b9001e35681aa800b002c0ac800b00a6001410281f30ae613b403e8028800b07cc0d5800f0e2a0834232800502a605e405582bf041500160f9800f0e2a083400584b100a6526c44888891056425400281ab0caa1a6c103873b0076082c3b18b9902fa001c10d403b811a06aa002c00b0962014c0d581a7021e05b49618889111a224c84a87ef233e4eb4073821b245a083401d9549000900ee0228183023e2c32007c1f30ae613b400580530456003c014d4bf0419002e01d800b035607cc0d385a90d3e081401f822b0052083402384170d5e0774103812b0ed615f4385805f0415011e0d38047250e079a023c22b03561a7c1028029041a06cc1138009018a1ab40f381dd0c6e03a498f82cf041621740ce911904320acc06a403b807608ac01fc6a7035500ee0d580b5007e083400581f303b615fc08780470012047c01d816b28de082a01dc03b035601240c28b0b092e2c3a024c1f303b6086c0e880d901924eb45828b130ff642540c785350fde201c1058b1501c60e5c0f6404783b606acab595292272086c0a9927f03cd00fe00581f303b605a406b8205238608642bf810f0092011c102803f02d2182c0f981ab014e026c10d87d3012e216c98f80bf03cd012603681aa8017035c0d586ad03ba02dc0248169040a06cc1138223001606ac2cd84ff0032118408780df0862079c35786a7045601d410391c301d2165c3858219041628145b1832d0102048206fc645035501260d5859b08c2083406b800b09c6012410240d78d3e06aa069c8e3257d02460938665034a117a02fc4cd031a10145e1820f1d3e32fa005c1ab00be0814048800b0419024602f815903560244353822a812306ac00480390032069c08b91350fae1c643f781692626129c048936a816b1ab40ee405f816a07cc00c805f034d02e615680b880bf144c032801900bd032e0f980b78032069a05ac0b5016d031e0cd805a816f1b4410640b5840a01f603e800f0455024e0da863c81131adcbae408186620cec19e801f0e5101ce65d93f91971018e60d93f90a19014618d837a803b1abc2cd869f003900c604a845e805709dc0e383e30181009e05b85308043144c35380648033008400480c70b461a7c35786a70032144c0408027041a0d2c2588763040a00a410384a923723fe2013c0c700561a7c35785a329320d8401386a7003202040ee822b040a079c10d847905d900ae06386a700320204115802b0e761abc103402b8102006406386a7004e0084232820d001208ac0fd8513096200fc015819d04160f14aa382070d360812015c4a902ee08e40938235056632a40bd8c13172a0efc10540278d5a031a010c021018e1a9c00c8081004e083423286af0d3e032c10d8513005600a405a81bd1ff21cfc031402b8a26077c10e8231046601ca013c081018e1a9c01c80190042082c0bb822b2a8e0814013821b220e0f141034027818e1a9c040822b02621f4c84a87db1056001c00c40218102031c046820d0032168c202874d04360594353822b0072035a00cc0190d5e031a00cc08102b2020427f859f0032024c106800f28e211a40c585410dd64a44063841d076a083c0e1801f176e159a00cc0c701ea009c00c82ad006100662cf80c70c8a1a7c3568075004e03ac04c84ff01020bdc17c802100a200641f689c7040d00660158019031a07d414a82cd18da237c121405180560064230842b26d6063414a85df1415008606382f905ee167c3568075004e025c00c802101021334044821301be01444c7822f1ffa06e4089814a80a314dc06940318b3e1ab403a89290b3e260c34f864501020144018898b040e1e543c481d512fa0bec4c9405188c2167c27f80810a7a014414a820101be25cc4be897706fe082a013c0c70d3e167c063846101d613fc09d845f01f6194c35c80270ebe063402c40fb88c21adc3398027976e)))) (q (q (ReplayFast.packedGroup 6 0x1440368fc9032a01cc0ec807d863a08dc9b5805880e7001c00286730a5a1d7c044803080db00140008465211a005c6fd90c501fe0174a37803b007a0164aea405f8dce43d41e1403d800a09642e393eb006100de31f806080170004005908c8027004c007401b823e006a009c00500ba002401e80010c7e0a9c0098f3300be00dc4078823251a0b3c862804d021a046a02fc001175a004e002801328de00fc0cd804502a61ab402e80092abe01b43ff80c900be04ca036c2a7042e20aca45805f86d23fda009c005007e066c02286ad00020174004803b032a0afc8468017218a0b3cb2388271052204c3fe80371eb252747da93ad20cd003e006800f010e003c03680cf002605740008271000a004c02f83cb2ade005c924806480bf059c02f4013800a0064a37801322dd01b600780cf001a001407f92ad02a60aeca7282250162000400c82c5079601b49ee80fd02ba017c12e826708fa02ba036c3e707a60f9402fc2ab00ed004e0028017249200041e5806d000a005c924805f10b20f2c097807300260b6a039c00104e1004e1b484f92cd618fc3ff87fd1056522c009844a80db0fac136836d2ae60e3202fc00528da0b3c46c819b0796000431f812f00be09c431f836909f20a6c41487fd2331017e12e815f0ac50166198936280af001431d806b0ed602ea024c0070f021cac0eb400f813e033a000c00f0002003433c800480030014007804900ba015ca9880190002002406e828f00060a7c85982da80af003c34c8065000a57a40244053800a0bcca36400180020126007800c8003001400781b5081e44b4000818105090106002805d0012408c020900280573ac4757802b1d6d011e801901d0083406c0349020807f00fc002402b9d5201a475a4025800a0174004902b09da40345a1903680470d0c6f18deb011e3722007c6af0d3e01b43568047001e1dfc353804900fa008c35a86bf0eba00940158005036e1ab402e80090082017a015c0050b6603fc3038de700e601fc6f04025800a06d406082f30dfe03b2011c00500b203fc05880470686003c03e81b7009201b4356877f0d4e017400480570afa010402f8bf3036a102c06082ef0106125c24a80232e161d8c01580ed0e2e55ec27281d91d36301c60484d31659008e002804700ba0024353800f0efe1ab4036804900fa06dc02b804100be06d4a4a80230afa102c041849500a6143c24b80c105de0bc4012801717e62f0c1ab8203047a05241ea961329da23fc3d24083800a06d404982110ec62f0c1fd405f8afa16cc041876b010a017c7d1870b1d29020e7e18fa716be3eda02fc1050afa1dac658808500be284c26983511f3d0106002857d00ba00240ed81170b66020c38580411d2a1dac822810320a5020e002805d0012045c0ed857d010658848274083800a15f40db805d097a047c5ad4057800a1ab407f807d0c0e0124036800f0d4e017400480570b6601cc08b8597010601fc83b90490e7654dc76a81cb023e1d8c5b2407f800a165c02e8009022e03fc303870b00fe022c2f980cd20f1022e38585970206412a041d067208241ac38585f300ff0bac5b04057800a1ab403e800f00da1a9c5f981b501820b3c02b90691d96419c820906b055a156202bc005036a030417794950046102c356800f009201b4023877f0d4e01fc24b849500a6020c104970b02861d8c7fa805718d230441c08c5c8107001402381b5292a008c24a80530a1e125c06082ef05e21ab407f807d0c0e01b40078bc306ae080c0a483d52c2643bc5dc902480ff00140da809304221d8c5e1847480e716cc7d98fa11f7a3efc7dd873b0b121c2c2f9807280fb001403686ad001e016435380ff00ba01f2024c00500da1ab400780590d4e03fc02e804900fb54c4a36807f098e01f203fc0052c1602c435d86c90d9a180c3298c5b0926022a03ec0050b6601ac216951104b2187c3668bbf023e0e62024c005001e40ac03686ad0d4e03fc02e8607036e01f4024807f03b616cc041846523f901fe00281b700fe3afc5f98fa880ff0014815807f17e606d47728ee101820b3c31b407fa05612f42d98fb91f8215cc4314049800a01b4007902b00fa06dc35680470efe1a9c02e8009012e01fc0248fb91f820ea47e24049800a01b4007902b00fa017400480470efe06dc04b807f0d5a1a9c0da80c1059e012431b808f20e501fe002800700ba002401c86ad01fe181c03680b100b21a9c0238dcf208e41547d490510686551ca4a840b1ffa008c00b8025012605fcb85807f02ee125c5e18a6c812f40ac0ed927d0b66411c2a58171018d01f6002805d001241d4047905680db0014356800f00b21a9c07f805d001257a423082e501e20d1c03e902b012a01b47738fc724fa415a04ac00500d61bdc21640839d7e3b8474c84bd0be64c7424b827a80db001400781b72056118407886392bd21ab402e800900da3f047d484bd0be6020c19b931d0a925e2a036c005001e40acaf4805d0012045c2bf806c810b1dac25e81972e75020608f8b4e80830154020407d808e003c3bf800500fa15f4af4805d001200bc7cd811700d901f600295e9001e001402e80091f2a045c2cb806c80bf1dacb9d8b67022e3e9202cc00500ce071405e4053800e054418d8c4a80930014007902b00ba0024838808f20a1011e00282df038e) (q (ReplayFast.packedGroup 6 0x7e002800100ba00246d28db31a92101c391401daaae4034085900a802b01c406140138d5e001400580870002017400480130476005400f801d201a54dc7ce401f800a0004005823b00ba002401c8f9326d2400a00ec005001601740048039244a001402e8009001600e400087d30fae1f6442d8719111e0074b608b4b0b2211049108f50803b002c00080da802b0014000800b0026021c11d805d001200e446c819b002a3e4c05c8f9c802b0014005805d001200e404d87d92326045c02d81eb0b2e408a009c005000e1184005800100ba00240098f5f1e66045c00f8f5724fa3d4455188d91eba0d346b99284802700140038087004e066c46c80c105c600740098f95002a3e6a009c00500160174004803902ae026c9058012803f0014003846100ba13fc07b86ad0c8a166c03a801f087a014c09e4027800e0014230808700160174013802909fe03dc35686450b3601d400f843d28da014c16782ef00563e747cb870b055a3004031878d185d00ae002800b00ba002401c815701361f6c3eb882b0e320ab48fc4029800a002c02e8009007240acb8d8f94804f0054013857f0d3e3e6a013c00509f20174004800b007254940138157022e43aa013c0051f1e2a8c7cd4015800a13e402e80090c76018400a8f8f00ae3e7200ac00500ba002400580390029004684a80112bf9008e002805d0012002c01c86888037001402e8009001600e415692250fb61f4c41590952771005e00280c90016000408e84f900ba002402a8415007240ec43887d310021f0496483ae802b055c0694013800a002c02e8009007200047a89005201618ec069400fa04a40b481891a72039002e007869f001e00ac013800b00260cc400a80050d4e119407f80010d5a013c0178031068e316a00ac005001e00ac232805d0cd6002c015800f008a07e401f4013800a003c00580330162009c00d86a7002603fc02e800926665e34011400b800a009c007802b0036000402e811f001612c400b80bd06920164080801527b2135a013c005001e00ac00d86a72a92004c000805d00121abca378b111ff2044c01480271f0a3f0c070907a804f0014009802b001e2c44aa486a7003651bc7fc802900ba047c00481130d5e119400080271f0e3f1407c8fec804f001c00280791ff20d34a8e876b16ce2d040138b6916d60fd41c58b45167a0d7c85e401b800a1a9c02e801900761ab400d402b8056004c759402b8d4e003a014c005000201740048f7d20f23fa407c8fbc8027001400780130caa1ab401484651622011401f81f9037600bc24c4029801e1abc75b8013005200ac39d873d1d460634756402b800a00b400980b100a24ccc015800f0d3e18fc167803d00965352014c005005a004c0588051266600ac007869f0c7e0b3c0148035007a012e75a810b028a23141ca9702807b197c75a88b7114a042a01ac005002602c40289333001e00cc01582ef05e6006432a869f0d5e1dfc00085e71d460e241ac8357042616a4a6a87630a7d00a6002801300a223640dd80b1266601ac01582ef05e603fc39a873d1d460014000805d2c260f1c18c92a1009600a2016c01300323aba015c005001e004c35686af0d3e006402e8009218a51b400b8035005a0bdc846802a806b001400780c128da1ab4357801300661a7c058801901fe017420581f7226e011401a402d800a003c8628067009a0304a368013003200cc34f86af0d5a000417e82a1007a5524588808d008a00b4144815300be001432a800100ba00242fa807b15e215dc023405f800a017400480011ffa03bc03b9022807b001402e8009001e004c357946d00790146002805d0012003c00986af007b1a7c00c86ad005500d60598d208067097c002402f800a1a7c00c800100ba3cd421e90c5009e00f404a80308053001c36486c701a200d2009c007000a01b400786ad0d3e017c028802908c21abc019834d0026000402e8009005e01a47438e97237e3af2034c0090ed601a4746857d0e16045c74a8497010101b602f8051001e1a7c35686af002600047448ee71d323b845bf8ebe80bf003c35780131d6e001c002800f0052118407f86ad0d3e00cc000806b0692236405880591bf6574c83e83470062544424b93d92c1651b41f4805300a21abc1a6857d07f614ac26b4051802600cc757402f9daa3b7c0178ee08067001400780130d5e00a42cd86ad00ea01740048e8b1d623adc08b85970e16047c5b140298026003c0148005001e1a7c35686af0026000402e800900a218fc757805f006601b47448ee709f22d0a036c00508ee1054009800100ba00240348e871d2e0444768405f800a1a7c05880ff000201ac46c946d1bf60d2402c95d32a2241f4249803c80a33b547498edf1dc23a0c7668ae90c7611f40d192c5234d00ce73e8e8d1d763af40d1815b0c7611f492d8889234e3afa009c005000e195400780ff00020174232954900261abc356869f008a00fc7ea806d093200cc0df807d0076002c0ca809100b2005c051828d218a37ec5dc82f300a2017a03ec0050d5a1a7c0008465093200cc0df803f2a9203fc02e859b00b2049c14693d9177101b60039549007e011434f86af08ca1954000806d057e0be47e48079032a01cc03e838680db0014003803f008a1a7c35686af016255242328001211a005c8628dfb05e6) (ReplayFast.packedGroup 4 0x64005801f226e0d5c205805d001200e400090291eae18ec08e80c9004a51b446c82cf033607d41568023241a53c47e983671a7e3fd2007c005010e002c009869f0032017400480390002003c8148f57004a51b446c82cf033653c40968ff5203616a42664025800a18ec00c80011eae0174802841508f2009480d85f7236d0096002805d001213cc9d085e4801f1ab4007401d800a216c02e95570011003e0028013016203fc019808700321a7c005801f226e102c02e800900720264000800f08c21abc2d491b700921334109843d03ca51b44298073059e0bbc05087d3003a15f4286401d9ebe5adc7fe400f800a004c05880ff0066021c00c869f003e44dc205801d0422066c3578005010e002c0008ba30d3e0174004800f004a009c3808f5e804f0014276800b00ba00242bb873b055a010a012c001204640847aa84f900ad003e002808700261a7c00c800100ba0024007888910b6009431d8027008e408a013c47d112a029492d8f5e804b001402e80092aae402a007c08700261a7c00c800f0082469c012401d800a021c005801300022e8c34f805d001200e42d680272ab207e406082cf244a001402e80090fb61f4c466885b0039009e013800b00022e8c52a4027800a004c05880ff0066021c00c869f003e44dc1988491005d))) (q (ReplayFast.packedGroup 3 0x7c89b8331001e008c008801509d613b47aa8461236e00c43568347012a10f200ac00500023d7431d802300ba002419b8f5100ae1abc7af4011800a021c009869f001e008c27c800b00020474008946d11b20b3c0cd863f00350046002808700261a7c005800f0046000408e805d001200e491280110fa600748054011800a021c009800f016203fc01980190d3e002c00f913706c6008c008847d0c76000408e84f90132017400482ad0526005c5f28fef06ce1c0480185a900290046002847d0c7603240058001023a041402e8009007223640cd81f503fa4b1c008895312aa1fac26d80e48047001405880ff0066) (q (ReplayFast.packedGroup 2 0xb6c001800500021a4c032846700ba10fc003806f0011001e00280072a22316ca3688d905fe0e9a001c6a30003003c000800300320b6a001c00f00190006002808700160004007805d001200dc001400b800a23640cd80010016527c0434001800209c4007c005010e000402e80ff0026006405880330d3e) (ReplayFast.packedGroup 0 0x61a9c00040038042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38574 : (runProg 6 (evenMask 217) (s38574,get4 s38574 0) p38574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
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
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,(R (R Z7733 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z815,Z4640,Z815,Z815⟩,⟨(R u88 Z1643 88),Z5461,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2641,Z6723,Z2641,Z2641⟩⟩,⟨⟨Z181,Z3727,Z181,Z181⟩,⟨(R u88 Z1027 88),(R (R Z4793 u8 8) u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u37 Z1974 37),(R Z5758 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2831 u56 56),Z6926,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3991 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4902 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2307 101),(R (R Z6064 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7092,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z701,(R Z4332 u36 36),Z701,Z701⟩,⟨Z1502,Z5118,Z1502,Z1502⟩,⟨Z2443,(R (R Z6495 u34 34) u98 98),Z2443,Z2443⟩,⟨Z3263,Z7393,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3515,(R (R Z7757 u34 34) u98 98),(R u65 Z24 65)⟩,⟨(R u65 Z872 65),Z4708,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1786 u36 36),Z5494,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u120 Z2679 120),Z6776,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3757,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1095,(R (R Z4817 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u121 Z2100 121),Z5796,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2896 120),Z6957,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4040 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1356 u74 74),Z4947,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2351 u38 38),Z6096,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3124 57),Z7141,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z727,(R Z4432 u36 36),Z727,Z727⟩,⟨Z1518,Z5322,Z1518,Z1518⟩,⟨Z2469,(R (R Z6548 u34 34) u98 98),Z2469,Z2469⟩,⟨Z3293,Z7456,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7782,(R u1 Z41 1)⟩,⟨Z932,(R (R Z4745 u8 8) u72 72),Z932,Z932⟩,⟨(R u37 Z1879 37),Z5578,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2714 37),(R (R Z6839 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3817,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 Z1136 88),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2207,Z5852,Z2207,Z2207⟩,⟨(R u121 Z2936 121),Z7010,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z650,Z4115,Z650,Z650⟩,⟨(R u91 Z1392 91),Z5001,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2379,Z6250,Z2379,Z2379⟩,⟨Z3175,Z7312,Z3175,Z3175⟩⟩,⟨⟨Z759,(R Z4516 u36 36),Z759,Z759⟩,⟨Z1547,Z5383,Z1547,Z1547⟩,⟨(R u121 Z2516 121),Z6578,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3327,Z7485,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,Z7810,(R u65 Z116 65)⟩,⟨Z992,(R (R Z4767 u8 8) u72 72),Z992,Z992⟩,⟨(R u101 Z1933 101),Z5705,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2778 u38 38),Z6881,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z478 10),Z3861,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u88 Z1183 88),(R (R Z4870 u8 8) u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 Z2242 44),Z6006,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2973 121),Z7033,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4276 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1429 91),Z5037,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,Z6338,Z2418,Z2418⟩,⟨Z3207,Z7362,Z3207,Z3207⟩⟩,⟨⟨Z783,(R Z4568 u36 36),Z783,Z783⟩,⟨(R u91 Z1586 91),(R Z5421 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,Z6656,Z2585,Z2585⟩,⟨Z3384,Z7543,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R (R Z7738 u34 34) u98 98),(R u1 Z9 1)⟩,⟨(R Z824 u72 72),Z4664,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1648,(R Z5465 u36 36),Z1648,Z1648⟩,⟨Z2646,Z6728,Z2646,Z2646⟩⟩,⟨⟨(R Z188 u72 72),Z3742,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1033 88),(R (R Z4800 u8 8) u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5767 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2841 120),Z6931,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R Z4003 u8 8) u72 72),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4908,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),Z6078,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u44 Z3066 44),Z7122,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z711,Z4352,Z711,Z711⟩,⟨Z1506,(R Z5150 u36 36),Z1506,Z1506⟩,⟨(R u44 Z2447 44),Z6518,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3270,(R (R Z7401 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,(R (R Z7761 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z896,Z4726,Z896,Z896⟩,⟨(R Z1813 u103 103),Z5500,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2686 120),Z6787,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3780,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 Z1103 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z5805,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u120 Z2902 120),(R (R Z6992 u34 34) u98 98),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z618,Z4062,Z618,Z618⟩,⟨(R u27 Z1377 27),Z4954,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2358,Z6113,Z2358,Z2358⟩,⟨(R u121 Z3138 121),Z7160,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z733,Z4448,Z733,Z733⟩,⟨Z1527,Z5340,Z1527,Z1527⟩,⟨Z2476,(R (R Z6556 u34 34) u98 98),Z2476,Z2476⟩,⟨(R u120 Z3301 120),Z7460,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3599,Z7787,(R u65 Z67 65)⟩,⟨(R u27 Z941 27),(R (R Z4752 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z5606,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2729 101),(R (R Z6844 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3822,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1140,(R (R Z4856 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z2220 u108 108),Z5954,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2940 121),Z7014,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z665,Z4131,Z665,Z665⟩,⟨(R u27 Z1398 27),(R Z5014 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2385,(R (R Z6256 u34 34) u98 98),Z2385,Z2385⟩,⟨Z3192,Z7319,Z3192,Z3192⟩⟩,⟨⟨Z765,Z4528,Z765,Z765⟩,⟨Z1551,Z5394,Z1551,Z1551⟩,⟨(R u121 Z2529 121),Z6592,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3352,(R (R Z7512 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,Z7834,(R u65 Z126 65)⟩,⟨Z1005,(R (R Z4772 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u101 Z1940 101),(R Z5715 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2790 120),(R (R Z6891 u34 34) u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u10 Z483 10),Z3875,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1200 u85 85),(R (R Z4882 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6022,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2977 121),(R (R Z7058 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4292,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u21 Z1455 21),Z5054,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2430 u103 103),(R (R Z6362 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3211,Z7368,Z3211,Z3211⟩⟩,⟨⟨(R Z798 u8 8),(R Z4584 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1596 91),(R Z5433 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2591 u98 98),Z6678,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3390,Z7558,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R (R Z7743 u34 34) u98 98),(R u1 Z16 1)⟩,⟨(R Z828 u72 72),Z4670,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1655,(R Z5471 u36 36),Z1655,Z1655⟩,⟨Z2656,Z6734,Z2656,Z2656⟩⟩,⟨⟨(R Z193 u72 72),Z3747,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1044 21),(R (R Z4804 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2048,(R Z5772 u36 36),Z2048,Z2048⟩,⟨(R u120 Z2887 120),Z6940,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u10 Z579 10),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u10 Z1319 10),Z4923,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2325,Z6084,Z2325,Z2325⟩,⟨(R Z3099 u108 108),(R (R Z7131 u34 34) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z718 u74 74),Z4364,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1510,(R Z5155 u36 36),Z1510,Z1510⟩,⟨Z2451,(R (R Z6536 u34 34) u98 98),Z2451,Z2451⟩,⟨Z3277,(R (R Z7445 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,(R (R Z7765 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z906,(R (R Z4733 u8 8) u72 72),Z906,Z906⟩,⟨Z1851,Z5508,Z1851,Z1851⟩,⟨(R u120 Z2691 120),Z6798,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z317,Z3794,Z317,Z317⟩,⟨Z1113,(R (R Z4833 u8 8) u72 72),Z1113,Z1113⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5822,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u120 Z2906 120),(R (R Z6997 u34 34) u98 98),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z637,(R Z4084 u36 36),Z637,Z637⟩,⟨(R u91 Z1381 91),Z4959,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2369,(R (R Z6130 u34 34) u98 98),Z2369,Z2369⟩,⟨(R u121 Z3149 121),Z7296,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z747,Z4470,Z747,Z747⟩,⟨Z1535,Z5361,Z1535,Z1535⟩,⟨(R Z2483 u108 108),(R (R Z6562 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u120 Z3308 120),Z7466,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,Z7793,(R u1 Z90 1)⟩,⟨(R u91 Z971 91),(R (R Z4756 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),Z5625,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2740 101),Z6848,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z455 u74 74),Z3830,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u21 Z1160 21),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2226 44),Z5966,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2944 121),Z7025,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z670,Z4155,Z670,Z670⟩,⟨(R u27 Z1403 27),Z5021,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,Z6282,Z2401,Z2401⟩,⟨Z3199,(R (R Z7353 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z772,Z4544,Z772,Z772⟩,⟨(R u27 Z1559 27),Z5403,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2552,Z6608,Z2552,Z2552⟩,⟨Z3359,(R (R Z7525 u34 34) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3670,Z7839,Z141⟩,⟨(R Z1012 u24 24),(R (R Z4778 u8 8) u72 72),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u37 Z1960 37),Z5736,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2794 120),Z6897,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3887,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z4887 u8 8) u72 72),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u37 Z2284 37),Z6038,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2981 121),Z7067,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z686,Z4316,Z686,Z686⟩,⟨Z1483,Z5089,Z1483,Z1483⟩,⟨Z2435,Z6370,Z2435,Z2435⟩,⟨Z3234,Z7373,Z3234,Z3234⟩⟩,⟨⟨(R Z802 u8 8),Z4596,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,Z5442,Z1606,Z1606⟩,⟨Z2597,Z6702,Z2597,Z2597⟩,⟨Z3417,(R (R Z7689 u34 34) u98 98),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R (R Z7747 u34 34) u98 98),(R u65 Z20 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4688,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5489,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6747,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨Z247,Z3753,Z247,Z247⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4808 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z2059 u72 72) u103 103),(R Z5780 u36 36),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z6945,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨Z596,(R (R Z4020 u8 8) u72 72),Z596,Z596⟩,⟨Z1344,Z4941,Z1344,Z1344⟩,⟨Z2342,Z6090,Z2342,Z2342⟩,⟨(R Z3103 u108 108),(R (R Z7135 u34 34) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z723 u74 74),Z4416,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1514,Z5163,Z1514,Z1514⟩,⟨Z2455,(R (R Z6540 u34 34) u98 98),Z2455,Z2455⟩,⟨(R Z3288 u56 56),(R (R Z7450 u34 34) u98 98),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,Z7771,(R u1 Z36 1)⟩,⟨Z922,(R (R Z4739 u8 8) u72 72),Z922,Z922⟩,⟨(R (R Z1866 u98 98) u108 108),Z5552,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2700,Z6804,Z2700,Z2700⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3811,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u88 Z1132 88),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2170,Z5844,Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z7001,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4096,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1385 91),Z4982,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2375,Z6146,Z2375,Z2375⟩,⟨Z3167,Z7304,Z3167,Z3167⟩⟩,⟨⟨Z754,Z4504,Z754,Z754⟩,⟨Z1543,(R Z5376 u36 36),Z1543,Z1543⟩,⟨(R Z2487 u108 108),(R (R Z6567 u34 34) u98 98),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3321,Z7478,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,Z7803,(R u1 Z100 1)⟩,⟨(R u91 Z980 91),(R (R Z4761 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),(R Z5666 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2771,Z6861,Z2771,Z2771⟩⟩,⟨⟨(R u10 Z471 10),Z3840,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1173 u24 24),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2233 44),(R (R Z5991 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2951 57),Z7029,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z674,Z4204,Z674,Z674⟩,⟨(R u91 Z1424 91),Z5027,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2407,(R (R Z6310 u34 34) u98 98),Z2407,Z2407⟩,⟨Z3203,(R (R Z7358 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z776,Z4552,Z776,Z776⟩,⟨(R u27 Z1570 27),Z5411,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2568,Z6620,Z2568,Z2568⟩,⟨Z3376,(R (R Z7529 u34 34) u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3692,Z7846,(R (R Z164 u8 8) u36 36)⟩,⟨Z1018,(R (R Z4788 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 Z1970 37),(R Z5753 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,Z6917,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3976 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z4892 u8 8) u72 72),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u37 Z2291 37),Z6058,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7085 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z690 10),Z4323,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R Z1498 u85 85),Z5100,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2439,Z6396,Z2439,Z2439⟩,⟨Z3258,Z7384,Z3258,Z3258⟩⟩,⟨⟨Z807,Z4616,Z807,Z807⟩,⟨(R Z1628 u24 24),Z5451,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2616,Z6715,Z2616,Z2616⟩,⟨Z3443,(R (R Z7694 u34 34) u98 98),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R (R Z7735 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z816,Z4652,Z816,Z816⟩,⟨Z1644,Z5462,Z1644,Z1644⟩,⟨Z2642,Z6725,Z2642,Z2642⟩⟩,⟨⟨Z182,Z3729,Z182,Z182⟩,⟨(R u88 Z1028 88),(R (R Z4794 u8 8) u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2011,(R Z5759 u36 36),Z2011,Z2011⟩,⟨(R u120 Z2834 120),Z6928,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3992 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4903 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2310 101),Z6066,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7093,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z705,Z4342,Z705,Z705⟩,⟨Z1503,Z5119,Z1503,Z1503⟩,⟨Z2444,(R (R Z6496 u34 34) u98 98),Z2444,Z2444⟩,⟨Z3264,Z7394,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3517,(R (R Z7758 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R Z878 u85 85),Z4722,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1787 u36 36),Z5496,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2680 120),Z6777,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z290,Z3763,Z290,Z290⟩,⟨(R u21 Z1100 21),(R (R Z4820 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u121 Z2102 121),Z5799,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 (R u88 Z2898 88) 120),(R (R Z6982 u34 34) u98 98),(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4043 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1357 u74 74),Z4949,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2353 u38 38),Z6098,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3132 121),Z7142,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z728,Z4436,Z728,Z728⟩,⟨Z1521,Z5324,Z1521,Z1521⟩,⟨Z2470,(R (R Z6550 u34 34) u98 98),Z2470,Z2470⟩,⟨Z3294,Z7457,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3591,Z7784,(R u10 (R u1 Z43 1) 10)⟩,⟨Z933,(R (R Z4748 u8 8) u72 72),Z933,Z933⟩,⟨(R u37 Z1880 37),Z5580,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6840 u34 34) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z352 u103 103),Z3818,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 Z1137 88),(R (R Z4852 u8 8) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2214,Z5854,Z2214,Z2214⟩,⟨(R u121 Z2937 121),Z7011,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z654,Z4116,Z654,Z654⟩,⟨(R u91 Z1393 91),(R Z5002 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2380,(R (R Z6253 u34 34) u98 98),Z2380,Z2380⟩,⟨Z3176,Z7315,Z3176,Z3176⟩⟩,⟨⟨Z760,Z4520,Z760,Z760⟩,⟨Z1548,Z5387,Z1548,Z1548⟩,⟨(R u121 Z2519 121),Z6582,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3339,Z7486,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,Z7811,(R u65 Z117 65)⟩,⟨Z993,(R (R Z4768 u8 8) u72 72),Z993,Z993⟩,⟨(R u101 Z1934 101),(R Z5710 u36 36),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6882,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z480 10),Z3864,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u88 Z1184 88),(R (R Z4873 u8 8) u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6010,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2974 121),Z7034,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z679,Z4280,Z679,Z679⟩,⟨(R u91 Z1430 91),Z5039,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,Z6340,Z2421,Z2421⟩,⟨Z3208,Z7365,Z3208,Z3208⟩⟩,⟨⟨Z784,(R Z4572 u36 36),Z784,Z784⟩,⟨(R u91 Z1590 91),Z5425,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2588 u98 98),Z6664,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3385,Z7544,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3472,(R (R Z7739 u34 34) u98 98),(R u1 Z10 1)⟩,⟨(R Z825 u72 72),Z4666,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u88 Z1649 88),(R Z5467 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2647,Z6729,Z2647,Z2647⟩⟩,⟨⟨(R Z189 u72 72),Z3743,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1034 88),(R (R Z4801 u8 8) u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5768 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2845,(R (R Z6936 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z570,(R (R Z4004 u8 8) u72 72),Z570,Z570⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4911 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z6080,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u44 Z3069 44),Z7126,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z712,Z4358,Z712,Z712⟩,⟨Z1507,(R Z5151 u36 36),Z1507,Z1507⟩,⟨(R u44 Z2448 44),(R (R Z6533 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3271,Z7405,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R (R Z7762 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z898,Z4727,Z898,Z898⟩,⟨(R Z1814 u103 103),Z5502,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2687,Z6789,Z2687,Z2687⟩⟩,⟨⟨(R Z297 u72 72),Z3786,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 Z1104 21),(R (R Z4827 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z5817,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u120 (R u88 Z2903 88) 120),(R (R Z6993 u34 34) u98 98),(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩⟩,⟨⟨Z621,Z4072,Z621,Z621⟩,⟨(R u91 Z1378 91),Z4955,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2361,Z6114,Z2361,Z2361⟩,⟨(R u121 Z3142 121),Z7162,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z737,Z4460,Z737,Z737⟩,⟨Z1530,Z5341,Z1530,Z1530⟩,⟨Z2477,(R (R Z6558 u34 34) u98 98),Z2477,Z2477⟩,⟨Z3302,Z7463,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3602,Z7788,(R (R Z87 u74 74) u98 98)⟩,⟨(R u27 Z945 27),(R (R Z4753 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5611 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2732 101),(R (R Z6845 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3823,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1141,(R (R Z4857 u8 8) u72 72),Z1141,Z1141⟩,⟨(R Z2221 u108 108),Z5955,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2941 121),Z7022,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z666,Z4139,Z666,Z666⟩,⟨(R u27 Z1399 27),(R Z5015 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,Z6258,Z2388,Z2388⟩,⟨Z3193,(R (R Z7343 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z768,Z4532,Z768,Z768⟩,⟨Z1552,Z5397,Z1552,Z1552⟩,⟨Z2541,Z6594,Z2541,Z2541⟩,⟨Z3353,Z7519,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,Z7835,(R u65 Z127 65)⟩,⟨Z1009,(R (R (R Z4774 u8 8) u36 36) u72 72),Z1009,Z1009⟩,⟨(R u101 Z1941 101),Z5732,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2791 120),Z6893,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u10 Z484 10),Z3879,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u88 Z1228 88),(R (R Z4883 u8 8) u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2276,Z6023,Z2276,Z2276⟩,⟨(R u121 Z2978 121),Z7059,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4304,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u21 Z1456 21),Z5056,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2432 u103 103),(R (R Z6363 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3219,Z7369,Z3219,Z3219⟩⟩,⟨⟨(R Z799 u8 8),Z4592,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1597 91),Z5436,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2592 u98 98),Z6680,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3412,Z7559,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R (R Z7744 u34 34) u98 98),(R u1 Z17 1)⟩,⟨(R Z829 u72 72),Z4671,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1659,Z5475,Z1659,Z1659⟩,⟨Z2662,Z6737,Z2662,Z2662⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3749,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1047 21),(R (R Z4805 u8 8) u72 72),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u120 Z2049 120),(R Z5774 u36 36),(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u120 (R u88 Z2889 88) 120),Z6942,(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u10 Z1321 10),Z4930,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨Z3100,(R (R Z7132 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R Z719 u74 74),Z4366,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1511,Z5158,Z1511,Z1511⟩,⟨(R u44 Z2452 44),(R (R Z6537 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3280,(R (R Z7447 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R (R Z7766 u34 34) u98 98),(R u65 Z33 65)⟩,⟨Z908,(R (R Z4734 u8 8) u72 72),Z908,Z908⟩,⟨Z1854,Z5536,Z1854,Z1854⟩,⟨(R u120 Z2692 120),Z6800,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3795,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1114,(R (R Z4835 u8 8) u72 72),Z1114,Z1114⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5840,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z6998 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4086,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1382 91),Z4960,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2370,(R (R Z6131 u34 34) u98 98),Z2370,Z2370⟩,⟨(R u121 Z3150 121),(R (R Z7297 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z751,Z4472,Z751,Z751⟩,⟨Z1538,Z5366,Z1538,Z1538⟩,⟨(R Z2484 u108 108),(R (R Z6564 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3313,Z7474,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7794,(R u1 Z91 1)⟩,⟨(R u91 Z973 91),(R (R Z4757 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1893 101),Z5650,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2748 u85 85),Z6858,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u10 Z463 10),Z3835,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u21 Z1162 21),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 Z2227 44),Z5986,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2945 121),Z7026,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z671,Z4163,Z671,Z671⟩,⟨(R u91 Z1421 91),Z5022,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2403,Z6286,Z2403,Z2403⟩,⟨Z3200,(R (R Z7354 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z773,Z4546,Z773,Z773⟩,⟨(R u27 Z1564 27),Z5407,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2554,Z6610,Z2554,Z2554⟩,⟨Z3372,(R (R Z7526 u34 34) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z149,Z3689,Z7841,Z149⟩,⟨(R Z1014 u24 24),(R (R Z4781 u8 8) u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1961 37),Z5737,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,Z6898,Z2804,Z2804⟩⟩,⟨⟨(R u27 Z531 27),Z3888,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z4888 u8 8) u72 72),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u37 Z2285 37),Z6040,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),(R (R Z7072 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z687,Z4318,Z687,Z687⟩,⟨(R Z1494 u85 85),Z5090,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2436 44),Z6386,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3245,Z7374,Z3245,Z3245⟩⟩,⟨⟨(R Z803 u8 8),Z4600,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1618,Z5443,Z1618,Z1618⟩,⟨Z2600,Z6704,Z2600,Z2600⟩,⟨Z3418,(R (R Z7691 u34 34) u98 98),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R (R Z7754 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4692,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5491,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z6769 u34 34) u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3754,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4810 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u57 Z2076 57),(R Z5787 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2893 120),Z6948,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z608,(R (R Z4022 u8 8) u72 72),Z608,Z608⟩,⟨Z1351,Z4943,Z1351,Z1351⟩,⟨Z2345,Z6093,Z2345,Z2345⟩,⟨(R u57 Z3111 57),(R (R Z7136 u34 34) u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z724,Z4422,Z724,Z724⟩,⟨Z1515,(R Z5271 u36 36),Z1515,Z1515⟩,⟨Z2463,(R (R Z6545 u34 34) u98 98),Z2463,Z2463⟩,⟨(R Z3289 u56 56),(R (R Z7451 u34 34) u98 98),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3572,Z7772,(R u10 (R u1 Z37 1) 10)⟩,⟨Z929,(R (R (R Z4741 u8 8) u36 36) u72 72),Z929,Z929⟩,⟨(R Z1867 u98 98),Z5572,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u37 Z2703 37),(R (R Z6829 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z326 u5 5),Z3813,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u88 Z1133 88),(R (R Z4843 u8 8) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z2172 44),Z5845,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2933 121),Z7003,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4100,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1388 91),Z4985,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2376,Z6150,Z2376,Z2376⟩,⟨Z3172,Z7306,Z3172,Z3172⟩⟩,⟨⟨Z755,Z4506,Z755,Z755⟩,⟨Z1544,(R Z5377 u36 36),Z1544,Z1544⟩,⟨(R u57 Z2490 57),(R (R Z6568 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3323,Z7479,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,Z7807,(R u1 Z101 1)⟩,⟨(R u91 Z982 91),(R (R Z4762 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1902 101),(R Z5667 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6870,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z472 10),Z3841,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u88 Z1180 88),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 Z2235 44),(R (R Z5992 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2953 57),Z7030,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z675,Z4220,Z675,Z675⟩,⟨(R u91 Z1426 91),Z5029,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,(R (R Z6311 u34 34) u98 98),Z2411,Z2411⟩,⟨Z3204,(R (R Z7359 u34 34) u98 98),Z3204,Z3204⟩⟩,⟨⟨Z777,(R Z4556 u36 36),Z777,Z777⟩,⟨(R u27 Z1571 27),Z5415,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,Z6622,Z2574,Z2574⟩,⟨Z3378,(R (R Z7530 u34 34) u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3694,Z7852,(R Z165 u36 36)⟩,⟨(R u88 Z1021 88),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u37 Z1971 37),(R Z5754 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2827 u56 56),(R (R Z6922 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3979 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z4895 u8 8) u72 72),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u37 Z2294 37),(R (R Z6061 u34 34) u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7086,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z691,Z4324,Z691,Z691⟩,⟨(R Z1499 u85 85),Z5115,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2440 44),Z6398,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3259,Z7388,Z3259,Z3259⟩⟩,⟨⟨Z809,Z4620,Z809,Z809⟩,⟨(R Z1631 u24 24),Z5452,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2626,Z6716,Z2626,Z2626⟩,⟨Z3445,(R (R Z7695 u34 34) u98 98),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R (R Z7736 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z819,Z4662,Z819,Z819⟩,⟨(R u88 Z1646 88),Z5463,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2644,Z6726,Z2644,Z2644⟩⟩,⟨⟨Z183,Z3738,Z183,Z183⟩,⟨Z1029,(R (R Z4796 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5762 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2837 120),Z6929,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z565,(R (R Z3996 u8 8) u72 72),Z565,Z565⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4904,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),Z6068,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7118 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z706,Z4343,Z706,Z706⟩,⟨Z1504,Z5127,Z1504,Z1504⟩,⟨Z2445,Z6498,Z2445,Z2445⟩,⟨Z3265,Z7395,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,(R (R Z7759 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z883,Z4723,Z883,Z883⟩,⟨(R Z1788 u36 36),Z5497,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 Z2684 120),(R (R Z6783 u34 34) u98 98),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3769,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1101 21),(R (R Z4823 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2106 121),Z5800,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 (R u88 Z2900 88) 120),Z6986,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4044 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1358 u74 74),Z4951,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2354 u38 38),Z6100,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3136 121),Z7143,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z729,Z4440,Z729,Z729⟩,⟨Z1524,Z5326,Z1524,Z1524⟩,⟨Z2471,(R (R Z6552 u34 34) u98 98),Z2471,Z2471⟩,⟨(R u120 Z3295 120),Z7458,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,Z7785,(R u65 Z62 65)⟩,⟨Z934,(R (R Z4750 u8 8) u72 72),Z934,Z934⟩,⟨(R u37 Z1882 37),Z5587,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6842 u34 34) u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z406,Z3820,Z406,Z406⟩,⟨Z1138,(R (R Z4853 u8 8) u72 72),Z1138,Z1138⟩,⟨(R Z2217 u108 108),(R (R Z5914 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2938 121),Z7012,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z656,Z4120,Z656,Z656⟩,⟨(R u27 Z1395 27),Z5011,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2381,(R (R Z6254 u34 34) u98 98),Z2381,Z2381⟩,⟨Z3178,Z7317,Z3178,Z3178⟩⟩,⟨⟨Z761,Z4524,Z761,Z761⟩,⟨Z1549,Z5390,Z1549,Z1549⟩,⟨(R u121 Z2523 121),Z6586,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3341,Z7487,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z7815,(R u65 Z118 65)⟩,⟨Z1003,(R (R Z4769 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u101 Z1935 101),(R Z5712 u36 36),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u120 Z2780 120),Z6885,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u10 Z481 10),Z3866,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1193,(R (R Z4874 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6018,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2975 121),Z7035,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z680,Z4284,Z680,Z680⟩,⟨Z1446,Z5040,Z1446,Z1446⟩,⟨Z2427,Z6358,Z2427,Z2427⟩,⟨Z3209,Z7366,Z3209,Z3209⟩⟩,⟨⟨Z787,(R Z4580 u36 36),Z787,Z787⟩,⟨(R u91 Z1591 91),Z5431,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2589,Z6674,Z2589,Z2589⟩,⟨Z3386,Z7555,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3475,(R (R Z7740 u34 34) u98 98),(R u1 Z11 1)⟩,⟨Z826,Z4667,Z826,Z826⟩,⟨Z1651,(R Z5468 u36 36),Z1651,Z1651⟩,⟨Z2649,Z6730,Z2649,Z2649⟩⟩,⟨⟨(R Z190 u72 72),Z3745,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1039,(R (R Z4802 u8 8) u72 72),Z1039,Z1039⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5769 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2847,Z6937,Z2847,Z2847⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4008 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4912,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),Z6081,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u44 Z3072 44),(R (R Z7128 u34 34) u98 98),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z713,Z4360,Z713,Z713⟩,⟨Z1508,(R Z5152 u36 36),Z1508,Z1508⟩,⟨Z2449,(R (R Z6534 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3274,(R (R Z7434 u34 34) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R (R Z7763 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z901,Z4728,Z901,Z901⟩,⟨(R Z1817 u103 103),Z5506,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2688,Z6790,Z2688,Z2688⟩⟩,⟨⟨Z298,Z3789,Z298,Z298⟩,⟨(R u21 Z1105 21),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u10 Z2136 10),Z5818,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u120 (R u88 Z2904 88) 120),(R (R Z6995 u34 34) u98 98),(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,⟨(R u91 Z1379 91),(R Z4956 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2365,Z6115,Z2365,Z2365⟩,⟨(R u121 Z3143 121),Z7170,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z738,Z4464,Z738,Z738⟩,⟨Z1533,Z5350,Z1533,Z1533⟩,⟨Z2481,(R (R Z6560 u34 34) u98 98),Z2481,Z2481⟩,⟨(R u120 Z3304 120),Z7464,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z88,Z3603,Z7789,Z88⟩,⟨(R u27 Z947 27),(R (R Z4754 u8 8) u72 72),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1890 101),Z5618,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2734 101),(R (R Z6846 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3824,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1146 u85 85),(R (R Z4858 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2222,Z5956,Z2222,Z2222⟩,⟨(R u121 Z2942 121),Z7023,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z668,Z4143,Z668,Z668⟩,⟨(R u27 Z1401 27),(R Z5019 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,Z6264,Z2389,Z2389⟩,⟨Z3194,Z7344,Z3194,Z3194⟩⟩,⟨⟨Z770,Z4536,Z770,Z770⟩,⟨Z1553,Z5400,Z1553,Z1553⟩,⟨Z2542,Z6598,Z2542,Z2542⟩,⟨Z3355,(R (R Z7522 u34 34) u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,Z7836,(R u65 Z129 65)⟩,⟨(R Z1010 u24 24),(R (R Z4776 u8 8) u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1957 u98 98),Z5733,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u120 Z2792 120),Z6895,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u10 Z485 10),Z3881,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u88 Z1229 88),(R (R Z4884 u8 8) u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u37 Z2278 37),Z6026,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),Z7062,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4308,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1470,Z5058,Z1470,Z1470⟩,⟨(R Z2433 u103 103),(R (R Z6364 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3220,Z7371,Z3220,Z3220⟩⟩,⟨⟨Z800,Z4594,Z800,Z800⟩,⟨(R u91 Z1598 91),Z5440,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2593 u98 98),Z6690,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3413,Z7565,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3493,(R (R Z7745 u34 34) u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨Z830,Z4672,Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5482,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z6738 u34 34) u98 98),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3750,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1051 21),(R (R Z4806 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u120 Z2051 120),(R Z5776 u36 36),(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R u120 Z2890 120),Z6943,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z582,(R (R Z4015 u8 8) u72 72),Z582,Z582⟩,⟨(R u10 Z1324 10),Z4935,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2339,Z6087,Z2339,Z2339⟩,⟨(R Z3101 u108 108),(R (R Z7133 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z720 u74 74),Z4368,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1512,Z5159,Z1512,Z1512⟩,⟨(R u44 Z2453 44),(R (R Z6538 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3283,(R (R Z7448 u34 34) u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R (R Z7767 u34 34) u98 98),(R u65 Z34 65)⟩,⟨Z918,(R (R Z4735 u8 8) u72 72),Z918,Z918⟩,⟨Z1863,Z5537,Z1863,Z1863⟩,⟨Z2693,Z6801,Z2693,Z2693⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3799,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1115,(R (R Z4836 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R Z2168 u74 74) u98 98),Z5841,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2930 121),(R (R Z6999 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4088,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1383 91),Z4964,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2371,(R (R Z6132 u34 34) u98 98),Z2371,Z2371⟩,⟨Z3158,Z7301,Z3158,Z3158⟩⟩,⟨⟨Z752,Z4480,Z752,Z752⟩,⟨Z1541,Z5370,Z1541,Z1541⟩,⟨Z2485,(R (R Z6565 u34 34) u98 98),Z2485,Z2485⟩,⟨Z3317,Z7475,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7795,(R u1 Z92 1)⟩,⟨(R u91 Z977 91),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1898 101),Z5661,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2753,Z6859,Z2753,Z2753⟩⟩,⟨⟨(R u10 Z466 10),Z3837,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u21 Z1163 21),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u44 Z2229 44),(R (R Z5989 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2949 57),Z7027,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 Z672 10),Z4179,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1422 91),Z5023,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2404,Z6288,Z2404,Z2404⟩,⟨Z3201,(R (R Z7356 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z774,Z4548,Z774,Z774⟩,⟨(R u27 Z1565 27),Z5409,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2559,Z6614,Z2559,Z2559⟩,⟨Z3373,(R (R Z7527 u34 34) u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3690,Z7842,(R Z162 u8 8)⟩,⟨(R Z1015 u24 24),(R (R Z4783 u8 8) u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u37 Z1962 37),Z5744,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,Z6899,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z541 91),Z3891,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u88 Z1238 88),(R (R Z4889 u8 8) u72 72),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u37 Z2287 37),Z6042,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2999,Z7076,Z2999,Z2999⟩⟩,⟨⟨(R u10 Z688 10),Z4320,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1495 u85 85),Z5091,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2437,Z6388,Z2437,Z2437⟩,⟨Z3247,Z7375,Z3247,Z3247⟩⟩,⟨⟨Z804,Z4610,Z804,Z804⟩,⟨Z1622,(R Z5444 u36 36),Z1622,Z1622⟩,⟨Z2604,Z6706,Z2604,Z2604⟩,⟨Z3420,(R (R Z7692 u34 34) u98 98),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R (R Z7755 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R u65 Z859 65),Z4700,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5492,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2676,Z6771,Z2676,Z2676⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3755,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4811 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z5789,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 (R u88 Z2894 88) 120),(R (R Z6949 u34 34) u98 98),(R u120 (R u88 Z2894 88) 120),(R u120 (R u88 Z2894 88) 120)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4023 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1354 u74 74),Z4945,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2348,Z6094,Z2348,Z2348⟩,⟨(R u57 Z3112 57),Z7139,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z725,Z4424,Z725,Z725⟩,⟨Z1516,Z5320,Z1516,Z1516⟩,⟨Z2464,(R (R Z6546 u34 34) u98 98),Z2464,Z2464⟩,⟨Z3291,(R (R Z7452 u34 34) u98 98),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,Z7773,(R u1 Z38 1)⟩,⟨Z930,(R (R Z4742 u8 8) u72 72),Z930,Z930⟩,⟨(R (R Z1868 u98 98) u108 108),Z5574,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 Z2708 37),Z6835,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3814,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1134 88),(R (R Z4846 u8 8) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2175 44),Z5850,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2934 121),Z7007,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z645,Z4110,Z645,Z645⟩,⟨(R u91 Z1390 91),Z4990,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,Z6158,Z2377,Z2377⟩,⟨Z3173,(R (R Z7310 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z757,Z4508,Z757,Z757⟩,⟨Z1545,(R Z5379 u36 36),Z1545,Z1545⟩,⟨(R u57 Z2497 57),Z6570,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3325,Z7480,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,Z7808,(R u1 Z104 1)⟩,⟨Z985,(R (R Z4763 u8 8) u72 72),Z985,Z985⟩,⟨(R u101 Z1903 101),(R Z5670 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6875,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z474 10),Z3854,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R u88 Z1181 88),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 Z2236 44),Z5994,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2955 57),Z7031,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4256,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1427 91),Z5033,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2412,(R (R Z6312 u34 34) u98 98),Z2412,Z2412⟩,⟨Z3205,(R (R Z7360 u34 34) u98 98),Z3205,Z3205⟩⟩,⟨⟨Z778,(R Z4560 u36 36),Z778,Z778⟩,⟨(R u91 Z1584 91),Z5416,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2578,Z6626,Z2578,Z2578⟩,⟨Z3380,Z7531,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3696,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u88 Z1022 88),(R (R Z4790 u8 8) u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 Z1972 37),(R Z5755 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),Z6923,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3980 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z4896 u8 8) u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2299,(R (R Z6062 u34 34) u98 98),Z2299,Z2299⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7089,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z699,Z4326,Z699,Z699⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨(R u44 Z2441 44),(R (R Z6493 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3260,Z7389,Z3260,Z3260⟩⟩,⟨⟨Z810,Z4624,Z810,Z810⟩,⟨(R u88 Z1640 88),Z5457,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2630,Z6720,Z2630,Z2630⟩,⟨Z3446,(R (R Z7696 u34 34) u98 98),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3469,(R (R Z7737 u34 34) u98 98),(R u1 Z7 1)⟩,⟨Z822,Z4663,Z822,Z822⟩,⟨(R u88 Z1647 88),(R Z5464 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2645,Z6727,Z2645,Z2645⟩⟩,⟨⟨Z187,Z3739,Z187,Z187⟩,⟨(R u88 Z1032 88),(R (R Z4797 u8 8) u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5763 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2839 120),Z6930,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u10 Z567 10),(R (R Z4000 u8 8) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4906,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),Z6070,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3052,Z7119,Z3052,Z3052⟩⟩,⟨⟨Z707,Z4348,Z707,Z707⟩,⟨Z1505,(R Z5148 u36 36),Z1505,Z1505⟩,⟨(R u44 Z2446 44),Z6514,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3268,Z7396,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,(R (R Z7760 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z894,Z4724,Z894,Z894⟩,⟨Z1811,Z5498,Z1811,Z1811⟩,⟨(R u120 Z2685 120),Z6785,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R Z295 u72 72),Z3773,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u21 Z1102 21),(R (R Z4824 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2117,Z5804,Z2117,Z2117⟩,⟨(R u120 (R u88 Z2901 88) 120),Z6988,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4060,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1364 27),Z4953,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2355 u38 38),Z6106,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3137 121),Z7159,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z732,Z4444,Z732,Z732⟩,⟨Z1526,Z5334,Z1526,Z1526⟩,⟨Z2475,(R (R Z6554 u34 34) u98 98),Z2475,Z2475⟩,⟨(R u120 Z3298 120),Z7459,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,Z7786,(R u65 Z64 65)⟩,⟨Z935,(R (R Z4751 u8 8) u72 72),Z935,Z935⟩,⟨(R u37 Z1883 37),Z5596,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6843 u34 34) u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3821,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1139,(R (R Z4854 u8 8) u72 72),Z1139,Z1139⟩,⟨(R Z2219 u108 108),Z5953,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2939 121),Z7013,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z660,Z4127,Z660,Z660⟩,⟨(R u27 Z1396 27),(R Z5012 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,(R (R Z6255 u34 34) u98 98),Z2382,Z2382⟩,⟨Z3180,Z7318,Z3180,Z3180⟩⟩,⟨⟨Z764,Z4526,Z764,Z764⟩,⟨Z1550,Z5391,Z1550,Z1550⟩,⟨(R u121 Z2525 121),Z6590,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3351,Z7488,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3661,Z7833,(R u65 Z125 65)⟩,⟨Z1004,(R (R Z4770 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u101 Z1939 101),(R Z5714 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2781 120),Z6887,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u10 Z482 10),Z3868,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1194,(R (R Z4876 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6021,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2976 121),Z7036,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z681,Z4288,Z681,Z681⟩,⟨Z1447,Z5041,Z1447,Z1447⟩,⟨(R Z2429 u103 103),(R (R Z6361 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3210,Z7367,Z3210,Z3210⟩⟩,⟨⟨Z789,(R Z4583 u36 36),Z789,Z789⟩,⟨(R u91 Z1592 91),Z5432,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2590 u98 98),Z6676,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3388,Z7556,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R (R Z7742 u34 34) u98 98),(R u1 Z15 1)⟩,⟨(R Z827 u72 72),Z4668,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u88 Z1652 88),(R Z5470 u36 36),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2651,Z6732,Z2651,Z2651⟩⟩,⟨⟨(R Z192 u72 72),Z3746,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1043 21),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5771 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2858 u103 103),Z6938,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1307,Z4914,Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z6082,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3074,(R (R Z7129 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨Z717,Z4362,Z717,Z717⟩,⟨Z1509,(R Z5154 u36 36),Z1509,Z1509⟩,⟨Z2450,(R (R Z6535 u34 34) u98 98),Z2450,Z2450⟩,⟨Z3276,(R (R Z7444 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,(R (R Z7764 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z904,Z4732,Z904,Z904⟩,⟨Z1850,Z5507,Z1850,Z1850⟩,⟨(R u120 Z2690 120),(R (R Z6796 u34 34) u98 98),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨Z1112,(R (R Z4832 u8 8) u72 72),Z1112,Z1112⟩,⟨(R (R Z2164 u98 98) u108 108),Z5820,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 (R u88 Z2905 88) 120),(R (R Z6996 u34 34) u98 98),(R u120 (R u88 Z2905 88) 120),(R u120 (R u88 Z2905 88) 120)⟩⟩,⟨⟨Z634,Z4080,Z634,Z634⟩,⟨(R u91 Z1380 91),Z4957,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2367,(R (R Z6129 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u121 Z3144 121),Z7171,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z739,Z4468,Z739,Z739⟩,⟨Z1534,Z5352,Z1534,Z1534⟩,⟨(R Z2482 u108 108),(R (R Z6561 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u120 Z3307 120),Z7465,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3604,Z7792,(R u1 Z89 1)⟩,⟨(R u27 Z954 27),(R (R Z4755 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),Z5619,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2738 101),(R (R Z6847 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3825,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1148,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1148,Z1148⟩,⟨(R u44 Z2224 44),Z5958,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2943 121),Z7024,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z669,Z4147,Z669,Z669⟩,⟨(R u27 Z1402 27),(R Z5020 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,Z6270,Z2392,Z2392⟩,⟨Z3198,Z7351,Z3198,Z3198⟩⟩,⟨⟨Z771,Z4542,Z771,Z771⟩,⟨(R u27 Z1558 27),Z5401,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2548,Z6600,Z2548,Z2548⟩,⟨Z3357,(R (R Z7523 u34 34) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,Z7838,(R u65 Z130 65)⟩,⟨(R Z1011 u24 24),(R (R Z4777 u8 8) u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1959 37),Z5735,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2793 120),Z6896,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3883,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z4886 u8 8) u72 72),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u37 Z2281 37),Z6030,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2980 121),Z7065,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z685,Z4312,Z685,Z685⟩,⟨Z1476,(R Z5078 u36 36),Z1476,Z1476⟩,⟨(R Z2434 u103 103),Z6366,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3233,Z7372,Z3233,Z3233⟩⟩,⟨⟨(R Z801 u8 8),Z4595,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1603,Z5441,Z1603,Z1603⟩,⟨Z2594,Z6698,Z2594,Z2594⟩,⟨Z3415,(R (R Z7688 u34 34) u98 98),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R (R Z7746 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4684,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5488,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6745,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3752,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4807 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u120 Z2054 120),(R Z5778 u36 36),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2891 120),Z6944,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4016 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1329,Z4938,Z1329,Z1329⟩,⟨Z2341,Z6088,Z2341,Z2341⟩,⟨(R Z3102 u108 108),(R (R Z7134 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z722 u74 74),Z4412,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1513,Z5162,Z1513,Z1513⟩,⟨(R u44 Z2454 44),(R (R Z6539 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3285 u56 56),(R (R Z7449 u34 34) u98 98),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R (R Z7768 u34 34) u98 98),Z35⟩,⟨Z920,(R (R Z4736 u8 8) u72 72),Z920,Z920⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5545 u36 36),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2697,Z6803,Z2697,Z2697⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3810,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1121 u24 24),(R (R Z4838 u8 8) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5842,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7000 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4094,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1384 91),(R Z4981 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,Z6138,Z2374,Z2374⟩,⟨Z3166,Z7303,Z3166,Z3166⟩⟩,⟨⟨Z753,Z4488,Z753,Z753⟩,⟨Z1542,Z5372,Z1542,Z1542⟩,⟨(R Z2486 u108 108),(R (R Z6566 u34 34) u98 98),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3319,Z7477,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,Z7796,(R u1 Z99 1)⟩,⟨(R u91 Z979 91),(R (R Z4759 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1899 101),(R Z5663 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2762,Z6860,Z2762,Z2762⟩⟩,⟨⟨(R u10 Z469 10),Z3839,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u21 Z1164 21),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2230 44),(R (R Z5990 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2950 57),Z7028,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z673,Z4183,Z673,Z673⟩,⟨(R u91 Z1423 91),Z5026,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2406,(R (R Z6309 u34 34) u98 98),Z2406,Z2406⟩,⟨Z3202,(R (R Z7357 u34 34) u98 98),Z3202,Z3202⟩⟩,⟨⟨Z775,Z4550,Z775,Z775⟩,⟨(R u27 Z1566 27),Z5410,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2565 u34 34),Z6618,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3375,(R (R Z7528 u34 34) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3691,Z7843,(R (R Z163 u8 8) u36 36)⟩,⟨(R u88 Z1016 88),(R (R Z4784 u8 8) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1969 37),Z5750,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2817,Z6900,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3975 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z4891 u8 8) u72 72),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u37 Z2290 37),Z6046,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7084,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z689 10),Z4322,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1496,Z5099,Z1496,Z1496⟩,⟨Z2438,Z6390,Z2438,Z2438⟩,⟨Z3257,Z7376,Z3257,Z3257⟩⟩,⟨⟨Z806,Z4612,Z806,Z806⟩,⟨(R Z1627 u24 24),Z5447,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2606,Z6713,Z2606,Z2606⟩,⟨Z3441,(R (R Z7693 u34 34) u98 98),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R (R Z7756 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R u65 Z866 65),Z4704,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,Z5493,Z1765,Z1765⟩,⟨(R u120 Z2678 120),Z6775,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3756,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2096 121),Z5793,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z6956,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4024 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1355,Z4946,Z1355,Z1355⟩,⟨(R Z2350 u38 38),Z6095,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),Z7140,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z726,Z4428,Z726,Z726⟩,⟨Z1517,Z5321,Z1517,Z1517⟩,⟨Z2465,(R (R Z6547 u34 34) u98 98),Z2465,Z2465⟩,⟨(R u120 Z3292 120),Z7455,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3575,Z7774,(R u10 (R u1 Z40 1) 10)⟩,⟨Z931,(R (R Z4744 u8 8) u72 72),Z931,Z931⟩,⟨(R (R Z1870 u98 98) u108 108),Z5576,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6836,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3816,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1135 88),(R (R Z4847 u8 8) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2196,Z5851,Z2196,Z2196⟩,⟨(R u121 Z2935 121),Z7008,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z647,Z4112,Z647,Z647⟩,⟨(R u91 Z1391 91),(R Z4992 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2378,Z6238,Z2378,Z2378⟩,⟨Z3174,Z7311,Z3174,Z3174⟩⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨Z1546,Z5382,Z1546,Z1546⟩,⟨Z2511,Z6572,Z2511,Z2511⟩,⟨Z3326,Z7481,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,Z7809,(R u65 Z115 65)⟩,⟨Z989,(R (R Z4765 u8 8) u72 72),Z989,Z989⟩,⟨(R (R u101 Z1904 101) u103 103),Z5690,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6877,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z475 10),Z3859,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u88 Z1182 88),(R (R Z4869 u8 8) u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u44 Z2239 44),Z5998,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2956 57),Z7032,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4272,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1428 91),Z5034,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,Z6318,Z2415,Z2415⟩,⟨Z3206,(R (R Z7361 u34 34) u98 98),Z3206,Z3206⟩⟩,⟨⟨Z780,(R Z4564 u36 36),Z780,Z780⟩,⟨(R u91 Z1585 91),Z5417,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2580,Z6654,Z2580,Z2580⟩,⟨Z3382,Z7533,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z175,Z3724,Z175,Z175⟩,⟨(R u88 Z1026 88),(R (R Z4792 u8 8) u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1973 37),(R Z5756 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2830 u56 56),Z6924,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3984 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4901 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2304 101),(R (R Z6063 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7090,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z700,Z4328,Z700,Z700⟩,⟨Z1501,(R Z5117 u36 36),Z1501,Z1501⟩,⟨(R u44 Z2442 44),(R (R Z6494 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3262,Z7390,Z3262,Z3262⟩⟩,⟨⟨Z813,Z4628,Z813,Z813⟩,⟨Z1642,Z5458,Z1642,Z1642⟩,⟨Z2639,(R (R Z6721 u34 34) u98 98),Z2639,Z2639⟩,⟨Z3447,Z7699,Z3447,Z3447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38574 ok38574)
