import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s34304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 10920940892388331929636) (lf 1135017067730141212) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1794243) (lf 8781316788803793485836) (lf 1794243) (lf 1794243)) (lf 131407143362735)) (node (node (lf 3288604685) (lf 878288799225069596) (lf 3288604685) (lf 3288604685)) (node (lf 91277957943850287122137102) (lf 900825490133614636) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510256153) (lf 8560081961807954444302) (lf 6510256153) (lf 6510256153)) (lf 991351)) (node (node (lf 12550660243) (lf 1035935128356700206) (lf 12550660243) (lf 12550660243)) (node (lf 1515671) (lf 9371909865326282195008) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194654) (lf 130852622024736) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140204578693311)) (node (node (lf 88521357631641) (lf 1135033563021803622) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341791) (lf 12013699092) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394310) (lf 140750776959046) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227925))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (node (lf 128105521225897) (lf 900814494077648926) (lf 128105521225897) (lf 128105521225897)) (node (lf 16040714439) (lf 8781388846397831544844) (lf 16040714439) (lf 16040714439)) (lf 8657936433)) (node (node (lf 83418980840616371656237074) (lf 878294296917508126) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737416622125) (lf 8264952088618760306734) (lf 35737416622125) (lf 35737416622125)) (node (lf 16846135515) (lf 8781695092272004923406) (lf 16846135515) (lf 16846135515)) (lf 1121531563521933496)) (node (node (lf 51129237020685) (lf 109964250529850) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639541) (lf 1117010368754810966) (lf 8120639541) (lf 8120639541)) (node (lf 123710025212065) (lf 122056797306916) (lf 123710025212065) (lf 123710025212065)) (lf 70927023611969)) (node (node (lf 1335331) (lf 1117002668952191000) (lf 1335331) (lf 1335331)) (node (lf 8657575985) (lf 98418102403120) (lf 8657575985) (lf 8657575985)) (node (lf 136904835916005) (lf 140753461313646) (lf 136904835916005) (lf 136904835916005)) (lf 3424553))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (node (lf 368677) (lf 8486340035802906968104) (lf 368677) (lf 368677)) (node (lf 5704933445) (lf 122055186694156) (lf 5704933445) (lf 5704933445)) (lf 2023651)) (node (node (lf 954862087519273109) (lf 878300894658461736) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 106114751783081) (lf 7896071253637961613364) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492372788973043740) (lf 1044916484390289428) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8658067565)) (node (node (lf 34636831121423) (lf 1135014321366990912) (lf 34636831121423) (lf 34636831121423)) (node (lf 1531963) (lf 9298167937122211463254) (lf 1531963) (lf 1531963)) (node (lf 59930430971973) (lf 108863462883376) (lf 59930430971973) (lf 59930430971973)) (lf 141304358772929)) (node (node (lf 99517145063587) (lf 7084306414808068325404) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027619828400288) (lf 14764703795) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 909419) (lf 3424567))) (node (node (node (lf 13691617421) (lf 3441023) (lf 13691617421) (lf 13691617421)) (node (lf 97318390243469) (lf 9298122875837170237480) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 81373390077966) (lf 52232641372183) (lf 52232641372183)) (lf 8389566549)) (node (node (lf 18143619768341) (lf 954870334929666092) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 1117002671233892410) (lf 1482805) (lf 1482805)) (node (lf 9298167940976408625308) (lf 8707601881097975398432) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1139548161054703836)) (node (node (lf 14966579343) (lf 1144030866671910996) (lf 14966579343) (lf 14966579343)) (node (lf 8389140533) (lf 9396215820) (lf 8389140533) (lf 8389140533)) (node (lf 1099008066820260004) (lf 15570108484) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3383707)) (node (node (lf 6912548903) (lf 7084360458003596869660) (lf 6912548903) (lf 6912548903)) (node (lf 127008023044231) (lf 1062977067421630568) (lf 127008023044231) (lf 127008023044231)) (lf 130307497500845) (lf 3342661)))) (node (node (node (node (lf 286727) (lf 3244381) (lf 286727) (lf 286727)) (node (lf 97318121824421) (lf 8265105201110486532124) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906611405) (lf 8117288045344570212364) (lf 15906611405) (lf 15906611405)) (lf 1076488969238724782)) (node (node (lf 1543675923) (lf 878297595318222876) (lf 1543675923) (lf 1543675923)) (node (lf 131404458762415) (lf 963880282963492908) (lf 131404458762415) (lf 131404458762415)) (node (lf 1549304248285167640) (lf 1062927584633323534) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 2040055)) (node (node (lf 119857371906194) (lf 878304193998700596) (lf 119857371906194) (lf 119857371906194)) (node (lf 1466519) (lf 9150611986836148224064) (lf 1466519) (lf 1466519)) (node (lf 1843297) (lf 8707908125872637149216) (lf 1843297) (lf 1843297)) (lf 9445881521099733975230)) (node (node (lf 123705863954585) (lf 1144052856904466556) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 10737836064) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 129757136912476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227927))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 3959808045) (lf 9150593953745941037086) (lf 3959808045) (lf 3959808045)) (node (lf 16040714383) (lf 8117360102938608271372) (lf 16040714383) (lf 16040714383)) (lf 1657385143260479536)) (node (node (lf 86321931657363) (lf 878304192522305566) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362477615) (lf 7896071250339426730030) (lf 4362477615) (lf 4362477615)) (node (lf 1827035) (lf 8117288049742616723476) (lf 1827035) (lf 1827035)) (lf 8523833403)) (node (node (lf 10805813389) (lf 1026927929907249210) (lf 10805813389) (lf 10805813389)) (node (lf 8120639529) (lf 1035953272043389028) (lf 8120639529) (lf 8120639529)) (node (lf 123709958095008) (lf 140748495257636) (lf 123709958095008) (lf 123709958095008)) (lf 8658067553)) (node (node (lf 15235080355) (lf 8265105198911463276568) (lf 15235080355) (lf 15235080355)) (node (lf 106115691323553) (lf 11812134960) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835915945) (lf 8781713156148537688168) (lf 136904835915945) (lf 136904835915945)) (lf 3195179))) (node (node (node (lf 13490135175) (lf 3252619) (lf 13490135175) (lf 13490135175)) (node (lf 892973) (lf 7896071247040891846696) (lf 892973) (lf 892973)) (node (lf 51132995510293) (lf 140746884644876) (lf 51132995510293) (lf 51132995510293)) (lf 2056403)) (node (node (lf 84023517438318590189256710) (lf 963877533915988008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318457409704) (lf 1135017069340753972) (lf 97318457409704) (lf 97318457409704)) (node (lf 123709890928845) (lf 122055723565076) (lf 123709890928845) (lf 123709890928845)) (lf 8389501021)) (node (node (lf 10805829783) (lf 125357748936804) (lf 10805829783) (lf 10805829783)) (node (lf 4362559541) (lf 9298276029010826690656) (lf 4362559541) (lf 4362559541)) (node (lf 59930162274341) (lf 127555160834096) (lf 59930162274341) (lf 59930162274341)) (lf 141303956119745)) (node (node (lf 125906229436579) (lf 8486258964412544385052) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 14899634270) (lf 1728707) (lf 1728707)) (lf 16040943843) (lf 3326269))) (node (node (node (lf 3154370575) (lf 878294296514854936) (lf 3154370575) (lf 3154370575)) (node (lf 96768634421388) (lf 9150611973642008690728) (lf 96768634421388) (lf 96768634421388)) (node (lf 1108007568553951430) (lf 8560009904213916385294) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7852433461)) (node (node (lf 10268893333) (lf 1035935128222482476) (lf 10268893333) (lf 10268893333)) (node (lf 134702591025317) (lf 9150548933142830039098) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701855) (lf 96767761055776) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711704186634747998)) (node (node (lf 8191210140627843072142) (lf 1135024766928781398) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389042205) (lf 1044933529236733964) (lf 8389042205) (lf 8389042205)) (node (lf 57731273252903) (lf 1044956066809086020) (lf 57731273252903) (lf 57731273252903)) (lf 3260685)) (node (node (lf 11342766215) (lf 9150395794262824747036) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489704943750) (lf 639588117464072204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1067481769849749676) (lf 3260743)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162463) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104984289447) (lf 9298167905236374257692) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 6493992581253686394892) (lf 1695823) (lf 1695823)) (lf 7449976937)) (node (node (lf 14161191059) (lf 954870333855924252) (lf 14161191059) (lf 14161191059)) (node (lf 855780697969049742) (lf 8265096202707324796972) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376104027) (lf 120955809267726) (lf 6376104027) (lf 6376104027)) (lf 2039929)) (node (node (lf 1286173) (lf 963877534721294388) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 963886881912307796) (lf 1368215) (lf 1368215)) (node (lf 8657838175) (lf 8707655926492527198244) (lf 8657838175) (lf 8657838175)) (lf 70927023841401)) (node (node (lf 123708011454621) (lf 7084360455804573614104) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 990890335050367008) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 129757271130206) (lf 57731273498665) (lf 57731273498665)) (lf 3211553))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (node (lf 1342130966965370924) (lf 9150359772062875484200) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14430150867) (lf 9395798028) (lf 14430150867) (lf 14430150867)) (lf 958563)) (node (node (lf 99516339658901) (lf 1008913529518686238) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477613) (lf 9150611976940543574062) (lf 4362477613) (lf 4362477613)) (node (lf 68725718605853) (lf 738671707312914452) (lf 68725718605853) (lf 68725718605853)) (lf 16980598971)) (node (node (lf 14832345229) (lf 1144021520219095098) (lf 14832345229) (lf 14832345229)) (node (lf 16711622837) (lf 9150548947436481200212) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 9445777891021384646692) (lf 6913040483) (lf 6913040483)) (lf 8658034753)) (node (node (lf 55528357437477) (lf 9150611964845915668504) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197695665) (lf 127555362160708) (lf 141300197695665) (lf 141300197695665)) (lf 128108474212521) (lf 3326251))) (node (node (node (lf 13423149190) (lf 3449251) (lf 13423149190) (lf 13423149190)) (node (lf 59926672416805) (lf 1026930677478359080) (lf 59926672416805) (lf 59926672416805)) (node (lf 120960574963860) (lf 8781641047976964751372) (lf 120960574963860) (lf 120960574963860)) (lf 1728691)) (node (node (lf 14429659287) (lf 1116999921246863400) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 9298122882434240004148) (lf 434227) (lf 434227)) (node (lf 139103322218653) (lf 140747421515796) (lf 139103322218653) (lf 139103322218653)) (lf 141304224719085)) (node (node (lf 88521357582479) (lf 139651400097918) (lf 88521357582479) (lf 88521357582479)) (node (lf 3959857197) (lf 9298276032309361573990) (lf 3959857197) (lf 3959857197)) (node (lf 130307497681061) (lf 8560280138883256778800) (lf 130307497681061) (lf 130307497681061)) (lf 1157564758855778496)) (node (node (lf 125906229502117) (lf 7822194192156302082076) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221259480481796) (lf 16577822828) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7315693613) (lf 3440961))) (node (node (node (lf 95668115988614) (lf 954870333587488792) (lf 95668115988614) (lf 95668115988614)) (node (lf 129753983254668) (lf 8264925065921484406828) (lf 129753983254668) (lf 129753983254668)) (node (lf 9076798001593970114710) (lf 90169483231246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114357)) (node (node (lf 12416393365) (lf 878300895061114926) (lf 12416393365) (lf 12416393365)) (node (lf 1098979476296319124) (lf 9150611983537613340730) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105785658228184424395685918) (lf 10737975328) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358985967)) (node (node (lf 4362346527) (lf 1117015865977405536) (lf 4362346527) (lf 4362346527)) (node (lf 11658900732827557789724) (lf 806225706689396750) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 131407277777123) (lf 1153043558988234820) (lf 131407277777123) (lf 131407277777123)) (lf 3211535)) (node (node (lf 11745419399) (lf 7822257242551085383708) (lf 11745419399) (lf 11745419399)) (node (lf 1486246157188972610) (lf 5903624713299868942348) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1957999) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 9298185919634883772444) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449862223) (lf 8117306059743079727116) (lf 7449862223) (lf 7449862223)) (lf 7449944113)) (node (node (lf 46732801155093) (lf 1035935127148740636) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 9371954890327439704108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8255168603) (lf 130851414065166) (lf 8255168603) (lf 8255168603)) (lf 141303956185273)) (node (node (lf 2214830093) (lf 1116999922052169780) (lf 2214830093) (lf 2214830093)) (node (lf 1515577) (lf 1117009269243183188) (lf 1515577) (lf 1515577)) (node (lf 6510321697) (lf 1062939679261229092) (lf 6510321697) (lf 6510321697)) (lf 70927023808609)) (node (node (lf 8265006124671624773784) (lf 7822284261949826400280) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325167) (lf 16577232932) (lf 17114325167) (lf 17114325167)) (node (lf 8121032805) (lf 130857453863016) (lf 8121032805) (lf 8121032805)) (lf 3309861))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 8412499016312405999656) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 108861046964236) (lf 14430134419) (lf 14430134419)) (lf 2007267)) (node (node (lf 810733705035423890) (lf 1135014319085289502) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 401449) (lf 7896044232040197341236) (lf 401449) (lf 401449)) (node (lf 68725718556701) (lf 8117360107336654782484) (lf 68725718556701) (lf 68725718556701)) (lf 16846250171)) (node (node (lf 121506572181645) (lf 1008913531800387648) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416524441) (lf 9298185950421209350228) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 990888681219326000) (lf 15504007331) (lf 15504007331)) (lf 141304359002337)) (node (node (lf 88255274378863047984037892) (lf 8412426952121298173980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119024) (lf 13289021510) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1117020815994978472) (lf 3391797))) (node (node (node (lf 3020136461) (lf 3219847) (lf 3020136461) (lf 3020136461)) (node (lf 3020201997) (lf 8265096200508301541416) (lf 3020201997) (lf 3020201997)) (node (lf 1761367) (lf 8707908114877520871436) (lf 1761367) (lf 1761367)) (lf 8121131109)) (node (node (lf 14429708439) (lf 878300894926897196) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 7822284280641524072506) (lf 1482931) (lf 1482931)) (node (lf 8265136760400524181660) (lf 6493992592248802672672) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872513900345131228)) (node (node (lf 122608365609119) (lf 1026937276360065108) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389091373) (lf 806234502648332300) (lf 8389091373) (lf 8389091373)) (node (lf 134706081079461) (lf 13288128580) (lf 134706081079461) (lf 134706081079461)) (lf 3293443)) (node (node (lf 1026919682631049378) (lf 8264925057125391384604) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027664488512300269574) (lf 17181335680) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 130307900350637) (lf 3195205))) (node (node (node (lf 927837191354310790) (lf 1035935126880305176) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7449485359) (lf 8264952087519248678956) (lf 7449485359) (lf 7449485359)) (node (lf 8120967255) (lf 8707601871202370748430) (lf 8120967255) (lf 8120967255)) (lf 16443547861)) (node (node (lf 12550660253) (lf 954870335063883822) (lf 12550660253) (lf 12550660253)) (node (lf 93696104730989123072213014) (lf 8265096213702441074752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 120957017227296) (lf 140202833862815) (lf 140202833862815)) (lf 141304358887615)) (node (node (lf 4362346521) (lf 1117018065000661092) (lf 4362346521) (lf 4362346521)) (node (lf 4362592303) (lf 9530433550) (lf 4362592303) (lf 4362592303)) (node (lf 128108608413863) (lf 122059079008326) (lf 128108608413863) (lf 128108608413863)) (lf 3457297)) (node (node (lf 1384489) (lf 954873082634993692) (lf 1384489) (lf 1384489)) (node (lf 1925325) (lf 81373255860236) (lf 1925325) (lf 1925325)) (lf 69826438291503) (lf 3178841))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 10920940896786378440740) (lf 8412670146501176623132) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925315) (lf 9445399575458545303564) (lf 1925315) (lf 1925315)) (lf 140203773255855)) (node (node (lf 149536802865166) (lf 878294296783290396) (lf 149536802865166) (lf 149536802865166)) (node (lf 97318524477583) (lf 7896071249239915102252) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120868889) (lf 8781442890692871716878) (lf 8120868889) (lf 8120868889)) (lf 1040503)) (node (node (lf 14698143891) (lf 1116999921649516590) (lf 14698143891) (lf 14698143891)) (node (lf 2023609) (lf 9150593972437638709312) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161129118) (lf 140748226822176) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140203773386943)) (node (node (lf 106113677910173) (lf 1144040762276560998) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341883) (lf 9933086740) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 8781713137456840015942) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3408231) (lf 2483134469) (lf 2483134469)) (node (lf 15637815465) (lf 1035937876062027806) (lf 15637815465) (lf 15637815465)) (node (lf 13893165199) (lf 792710504794947596) (lf 13893165199) (lf 13893165199)) (lf 8657903665)) (node (node (lf 83418980840614172431630340) (lf 878296495940796446) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288719405) (lf 8264979110216524578862) (lf 3288719405) (lf 3288719405)) (node (lf 1810651) (lf 6051252713483388846100) (lf 1810651) (lf 1810651)) (lf 1153058410315186360)) (node (node (lf 6241361941) (lf 954870335869190202) (lf 6241361941) (lf 6241361941)) (node (lf 4362543145) (lf 1026943873765376096) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490593) (lf 127554355527716) (lf 141302345490593) (lf 141302345490593)) (lf 8658067577)) (node (node (lf 303139) (lf 7896161310237346398232) (lf 303139) (lf 303139)) (node (lf 8657575969) (lf 135801497747504) (lf 8657575969) (lf 8657575969)) (node (lf 128108608659657) (lf 9445732885811436437596) (lf 128108608659657) (lf 128108608659657)) (lf 3457321))) (node (node (node (lf 13355901063) (lf 3424627) (lf 13355901063) (lf 13355901063)) (node (lf 3020201997) (lf 9150422822457658785832) (lf 3020201997) (lf 3020201997)) (node (lf 6241820741) (lf 127552744914956) (lf 6241820741) (lf 6241820741)) (lf 2023635)) (node (node (lf 5838675991) (lf 878304193193394216) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766697) (lf 8265006135112823734324) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492374438441811996) (lf 1071938082557165588) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8658067549)) (node (node (lf 52229017165839) (lf 1144021520621748288) (lf 52229017165839) (lf 52229017165839)) (node (lf 516155) (lf 9150611998930776129622) (lf 516155) (lf 516155)) (node (lf 59930430971941) (lf 8781541988576371720240) (lf 59930430971941) (lf 59930430971941)) (lf 141304224751841)) (node (node (lf 125905424130211) (lf 7822176177757792567324) (lf 125905424130211) (lf 125905424130211)) (node (lf 565315) (lf 14765416540) (lf 565315) (lf 565315)) (lf 16040960235) (lf 3473719))) (node (node (node (lf 112161730035853) (lf 3473791) (lf 112161730035853) (lf 112161730035853)) (node (lf 130304007577765) (lf 8412724196293774934056) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976631495) (lf 8117234003248553295886) (lf 122609976631495) (lf 122609976631495)) (lf 8389566517)) (node (node (lf 2214797333) (lf 963877534184423468) (lf 2214797333) (lf 2214797333)) (node (lf 3557072917) (lf 1135017069743407162) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 8781388857392947822624) (lf 1826911) (lf 1826911)) (lf 1153060609204256988)) (node (node (lf 14966841503) (lf 1008923977362178134) (lf 14966841503) (lf 14966841503)) (node (lf 8389140525) (lf 16577036300) (lf 8389140525) (lf 8389140525)) (node (lf 1099008067021611172) (lf 15838576708) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178765)) (node (node (lf 6912598055) (lf 900818891990007836) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 1112519965414375528) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 139104127393965) (lf 3162439)))) (node (node (node (node (lf 548871) (lf 3277149) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 9371909845535072895004) (lf 11342766245) (lf 11342766245)) (node (lf 14832738445) (lf 8191075021639542636556) (lf 14832738445) (lf 14832738445)) (lf 1144045712696787118)) (node (node (lf 10109185075051545919507) (lf 878300893853155356) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 131403519221903) (lf 1026930677746794540) (lf 131403519221903) (lf 131403519221903)) (node (lf 1549304248956272664) (lf 1071934784022282254) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 2089207)) (node (node (lf 119859250970780) (lf 878307492533633076) (lf 119859250970780) (lf 119859250970780)) (node (lf 1564839) (lf 9298276011418640646208) (lf 1564839) (lf 1564839)) (node (lf 6510338141) (lf 792723698934480932) (lf 6510338141) (lf 6510338141)) (lf 9445881518900173848766)) (node (node (lf 123708011454623) (lf 7822122132363240767512) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 12013797408) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 130856648556636) (lf 1908841) (lf 1908841)) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 7181131823) (lf 9298167906335885885470) (lf 7181131823) (lf 7181131823)) (node (lf 1071978770998018190) (lf 8191147079233580695564) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1657395038999347248)) (node (node (lf 99516071190675) (lf 109964250300446) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477615) (lf 8265006131814288850990) (lf 4362477615) (lf 4362477615)) (node (lf 1794259) (lf 8560009907512451268628) (lf 1794259) (lf 1794259)) (lf 17114833147)) (node (node (lf 14832378013) (lf 1035935129162006586) (lf 14832378013) (lf 14832378013)) (node (lf 12953526453) (lf 1117018065336205412) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564941984) (lf 8781641061171104284708) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658067521)) (node (node (lf 1017911383462019235) (lf 9150548914451132366872) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197744817) (lf 16577331248) (lf 141300197744817) (lf 141300197744817)) (lf 128108608430249) (lf 3244331))) (node (node (node (lf 13490266265) (lf 3375481) (lf 13490266265) (lf 13490266265)) (node (lf 7315234829) (lf 8265006128515753967656) (lf 7315234829) (lf 7315234829)) (node (lf 121510330785941) (lf 8191345237617185357836) (lf 121510330785941) (lf 121510330785941)) (lf 2056371)) (node (node (lf 10268893331) (lf 1008913530189774888) (lf 10268893331) (lf 10268893331)) (node (lf 105564995961004) (lf 8265096207105371308084) (lf 105564995961004) (lf 105564995961004)) (node (lf 139103322218709) (lf 127553281785876) (lf 139103322218709) (lf 139103322218709)) (lf 141304224768237)) (node (node (lf 10805829775) (lf 126457260564582) (lf 10805829775) (lf 10805829775)) (node (lf 4362559533) (lf 9372063005305799114848) (lf 4362559533) (lf 4362559533)) (node (lf 107598678076773038304280612) (lf 129754184122416) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 1157564759124410592)) (node (node (lf 99517413531813) (lf 9150341751067296202780) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 15570722920) (lf 1859779) (lf 1859779)) (lf 16846282987) (lf 3350935))) (node (node (node (lf 5301985295) (lf 878297595049787416) (lf 5301985295) (lf 5301985295)) (node (lf 129754184655012) (lf 9150620980841263448104) (lf 129754184655012) (lf 129754184655012)) (node (lf 1108007568553951382) (lf 6493992582353198022670) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980582645)) (node (node (lf 10805780631) (lf 1116999921515298860) (lf 10805780631) (lf 10805780631)) (node (lf 134702322458773) (lf 9150593969139103825978) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232909938719) (lf 8191147090228696973344) (lf 52232909938719) (lf 52232909938719)) (lf 115457138711704186634747966)) (node (node (lf 1318945) (lf 1144031966183538774) (lf 1318945) (lf 1318945)) (node (lf 8388976669) (lf 1112516660705427468) (lf 8388976669) (lf 8388976669)) (node (lf 61029808365639) (lf 1062970465587003460) (lf 61029808365639) (lf 61029808365639)) (lf 3293453)) (node (node (lf 15503532199) (lf 9297969746852769595420) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 78074720927756) (lf 15638012103) (lf 15638012103)) (lf 1135037413930401964) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 9371954881531346681884) (lf 15637749927) (lf 15637749927)) (node (lf 6375989319) (lf 738667309266403340) (lf 6375989319) (lf 6375989319)) (lf 8657952877)) (node (node (lf 1237139) (lf 963877533110681628) (lf 1237139) (lf 1237139)) (node (lf 1071961176731410598) (lf 9298113870836938735660) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869907) (lf 122055320911886) (lf 6241869907) (lf 6241869907)) (lf 8658034793)) (node (node (lf 18143888187405) (lf 1008913530995081268) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023591) (lf 1008922878186094676) (lf 2023591) (lf 2023591)) (node (lf 6510338081) (lf 8781442902787499622436) (lf 6510338081) (lf 6510338081)) (lf 8658083965)) (node (node (lf 123708011454617) (lf 9150395792063801491480) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 1112510064977739808) (lf 12819325087) (lf 12819325087)) (node (lf 8121032807) (lf 130856782774366) (lf 8121032807) (lf 8121032807)) (lf 3277089))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 1342130966965354530) (lf 7084333443002902364200) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14698586323) (lf 990868890010025996) (lf 14698586323) (lf 14698586323)) (lf 111830139851395718072385586)) (node (node (lf 117108525703317) (lf 1026927928028200990) (lf 117108525703317) (lf 117108525703317)) (node (lf 401453) (lf 7084387492795500675124) (lf 401453) (lf 401453)) (node (lf 68725987057749) (lf 90169885884436) (lf 68725987057749) (lf 68725987057749)) (lf 17114816747)) (node (node (lf 88521223348365) (lf 109964250579008) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526441) (lf 8412724220483030745172) (lf 12953526441) (lf 12953526441)) (node (lf 15504023779) (lf 8781713118765142343716) (lf 15504023779) (lf 15504023779)) (lf 70926620958785)) (node (node (lf 55528894308389) (lf 6346391615862070296604) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695649) (lf 135805256138820) (lf 141300197695649) (lf 141300197695649)) (lf 136904835670185) (lf 3359023))) (node (node (node (lf 109962438312070) (lf 3473785) (lf 109962438312070) (lf 109962438312070)) (node (lf 3288702989) (lf 1035937876733116456) (lf 3288702989) (lf 3288702989)) (node (lf 134154714497172) (lf 9445723834631716569100) (lf 134154714497172) (lf 134154714497172)) (lf 9224480056518695862450)) (node (node (lf 10671546515) (lf 1135014319756378152) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 9298167918430513791028) (lf 483379) (lf 483379)) (node (lf 139103053717709) (lf 8560280123490093989908) (lf 139103053717709) (lf 139103053717709)) (lf 141304224719069)) (node (node (lf 122606352326807) (lf 963886881576763476) (lf 122606352326807) (lf 122606352326807)) (node (lf 3959857181) (lf 9372081032898448162936) (lf 3959857181) (lf 3959857181)) (node (lf 134706081112293) (lf 8707854091473201627184) (lf 134706081112293) (lf 134706081112293)) (lf 1157563659344150720)) (node (node (lf 810742502202319010) (lf 7895981168451274506268) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11953940565910645915652) (lf 15972810803) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8389500973) (lf 3522881))) (node (node (node (lf 113260302033030) (lf 963877532842246168) (lf 113260302033030) (lf 113260302033030)) (node (lf 1062946280693858444) (lf 9371729710346070769708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510272597) (lf 8117306060842591354894) (lf 6510272597) (lf 6510272597)) (lf 16980549861)) (node (node (lf 12416458905) (lf 878304193596047406) (lf 12416458905) (lf 12416458905)) (node (lf 1098977826827436180) (lf 9150620990736868098106) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202833862871) (lf 1044923081460056096) (lf 140202833862871) (lf 140202833862871)) (lf 141304358985951)) (node (node (lf 6509830175) (lf 1135030264486920288) (lf 6509830175) (lf 6509830175)) (node (lf 11658900736126092673052) (lf 1112470481350590478) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 128108608643271) (lf 1062977062656868420) (lf 128108608643271) (lf 128108608643271)) (lf 3244303)) (node (node (lf 15503581351) (lf 9150422815860589019164) (lf 15503581351) (lf 15503581351)) (node (lf 1695949) (lf 6051198665889813790732) (lf 1695949) (lf 1695949)) (lf 8523735143) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 9150620974244193681436) (lf 12416524453) (lf 12416524453)) (node (lf 6375989263) (lf 8191093036038052151308) (lf 6375989263) (lf 6375989263)) (lf 8657952817)) (node (node (lf 46732801187861) (lf 1116999920441557020) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176664227982) (lf 9150611975841031946284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12765696389844770185298) (lf 140747018862606) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 1153058410315284712)) (node (node (lf 51129505521677) (lf 1135014320561684532) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543157) (lf 1135023667752697940) (lf 4362543157) (lf 4362543157)) (node (lf 70925010313249) (lf 108862657576996) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808577)) (node (node (lf 1008911880453079196) (lf 9298023787849274884120) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325151) (lf 990890335318802468) (lf 17114325151) (lf 17114325151)) (node (lf 7047258153) (lf 140753058660456) (lf 7047258153) (lf 7047258153)) (lf 3326245))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 401453) (lf 7822257249148155150376) (lf 401453) (lf 401453)) (node (lf 14698569875) (lf 8560181039900245147660) (lf 14698569875) (lf 14698569875)) (lf 2007251)) (node (node (lf 954848893111279762) (lf 1144021518340046878) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 532529) (lf 8264979113515059462196) (lf 532529) (lf 532529)) (node (lf 12839492374438441861204) (lf 8707655917696434176020) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9372081034554964132026)) (node (node (lf 990879889489035404) (lf 1026927930309902400) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711622825) (lf 9150621005030519259220) (lf 16711622825) (lf 16711622825)) (node (lf 8634112179769926238370) (lf 1044931877553078320) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002305)) (node (node (lf 88255274414894044026257412) (lf 9150296715071022415900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231119008) (lf 16577511494) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1925227) (lf 3473717))) (node (node (node (lf 1206988891270258692) (lf 3416479) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315234853) (lf 9150539916047970631720) (lf 7315234853) (lf 7315234853)) (node (lf 5839151175) (lf 8781695091172493295628) (lf 5839151175) (lf 5839151175)) (lf 8121131093)) (node (node (lf 14429642887) (lf 878304193461829676) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 7896071256936496496698) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344028) (lf 738678304382681120) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1153060609606975724)) (node (node (lf 10671546511) (lf 1035944475614822484) (lf 10671546511) (lf 10671546511)) (node (lf 8389091357) (lf 1112479277309526028) (lf 8389091357) (lf 8389091357)) (node (lf 1099008067021611234) (lf 1044943972181000260) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3318163)) (node (node (lf 1026919682631073957) (lf 8412499009715336232988) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12027736546106338197510) (lf 17181892736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139104127639725) (lf 3227973))) (node (node (node (lf 2214715405) (lf 1116999920173121560) (lf 2214715405) (lf 2214715405)) (node (lf 61026184060943) (lf 9297969755648862617644) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510272537) (lf 792711604306575374) (lf 6510272537) (lf 6510272537)) (lf 16443547829)) (node (node (lf 14698143901) (lf 963877534318641198) (lf 14698143901) (lf 14698143901)) (node (lf 1515699) (lf 9298113881832055013440) (lf 1515699) (lf 1515699)) (node (lf 140202699579551) (lf 122056528871456) (lf 140202699579551) (lf 140202699579551)) (lf 141304358756543)) (node (node (lf 6509830169) (lf 1135032463510175844) (lf 6509830169) (lf 6509830169)) (node (lf 4362592287) (lf 16577052686) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526599) (lf 127556637229126) (lf 131407143526599) (lf 131407143526599)) (lf 3522833)) (node (node (lf 57727649128485) (lf 1008916278163537948) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695939) (lf 8117234002149041668108) (lf 1695939) (lf 1695939)) (lf 110621361574202983892762670) (lf 3211609))))) (node (node (node (node (node (lf 286725) (lf 3178845) (lf 286725) (lf 286725)) (node (lf 10920940896786848227366) (lf 9150539909450900865052) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1925339) (lf 6051252709085342334988) (lf 1925339) (lf 1925339)) (lf 1144045712696983758)) (node (node (lf 149536802865164) (lf 878296495806578716) (lf 149536802865164) (lf 149536802865164)) (node (lf 131403519221927) (lf 8265006130714777223212) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967193) (lf 9530015758) (lf 8120967193) (lf 8120967193)) (lf 974951)) (node (node (lf 14698373279) (lf 1135014320159031342) (lf 14698373279) (lf 14698373279)) (node (lf 1564851) (lf 9298167925027583557696) (lf 1564851) (lf 1564851)) (node (lf 9371954918370892693662) (lf 8560280130087163756576) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445881521099734106334)) (node (node (lf 123705863954589) (lf 1135043458626453624) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341871) (lf 16577101844) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 122060555403356) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293461))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 15637881001) (lf 8265096195010743402526) (lf 15637881001) (lf 15637881001)) (node (lf 16040845519) (lf 7305703363693911605260) (lf 16040845519) (lf 16040845519)) (lf 1657395038999380072)) (node (node (lf 83418980840616371454885892) (lf 878297595452440606) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719401) (lf 9150422825756193669166) (lf 3288719401) (lf 3288719401)) (node (lf 14967070931) (lf 720657308803399700) (lf 14967070931) (lf 14967070931)) (lf 2056315)) (node (node (lf 6241361933) (lf 963877535123947578) (lf 6241361933) (lf 6241361933)) (node (lf 4362543129) (lf 1117015866312949856) (lf 4362543129) (lf 4362543129)) (node (lf 141302345474209) (lf 129753378816036) (lf 141302345474209) (lf 141302345474209)) (lf 70926889590881)) (node (node (lf 11208532131) (lf 8265096191712208519192) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 11811577904) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608659625) (lf 8781713149551467921500) (lf 128108608659625) (lf 128108608659625)) (lf 3522857))) (node (node (node (lf 13356032135) (lf 3473779) (lf 13356032135) (lf 13356032135)) (node (lf 7315234853) (lf 9297996775047603634216) (lf 7315234853) (lf 7315234853)) (node (lf 6241820693) (lf 129751768203276) (lf 6241820693) (lf 6241820693)) (lf 2023603)) (node (node (lf 5838659603) (lf 878307491728326696) (lf 5838659603) (lf 5838659603)) (node (lf 864788446912544936) (lf 9298023803242437673012) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709890978005) (lf 108861583835156) (lf 123709890978005) (lf 123709890978005)) (lf 68727329366109)) (node (node (lf 10551960982613844549654) (lf 116561655914580) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 16845889723) (lf 9298185957018279116896) (lf 16845889723) (lf 16845889723)) (node (lf 57731139018789) (lf 120958090969136) (lf 57731139018789) (lf 57731139018789)) (lf 141304224751809)) (node (node (lf 99517413499043) (lf 8264898035527627112476) (lf 99517413499043) (lf 99517413499043)) (node (lf 581699) (lf 14764925020) (lf 581699) (lf 581699)) (lf 15906726115) (lf 3277117))) (node (node (node (lf 112161730035853) (lf 3539327) (lf 112161730035853) (lf 112161730035853)) (node (lf 130304007577741) (lf 9298167911833444024360) (lf 130304007577741) (lf 130304007577741)) (node (lf 118211661586583) (lf 87970459942926) (lf 118211661586583) (lf 118211661586583)) (lf 7852564565)) (node (node (lf 10330428900450345598996) (lf 1008913530458210348) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93091568007182266614972436) (lf 8265096210403906191418) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825498701911) (lf 792721499911225376) (lf 69825498701911) (lf 69825498701911)) (lf 2089087)) (node (node (lf 122606218043535) (lf 1026938375871692886) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140509) (lf 990890333708189708) (lf 8389140509) (lf 8389140509)) (node (lf 1892455) (lf 15972810820) (lf 1892455) (lf 1892455)) (lf 3195149)) (node (node (lf 11342766243) (lf 7822230220953321111580) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 5460875833932270125068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1135037413930598604) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3293533) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 8412724189696705167388) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480269) (lf 8560009903114404757516) (lf 15906480269) (lf 15906480269)) (lf 1144045712428351662)) (node (node (lf 10134659219) (lf 878304192388087836) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 1035937877001551916) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248956256280) (lf 108861181181966) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2023655)) (node (node (lf 119859250954386) (lf 109964250480692) (lf 119859250954386) (lf 119859250954386)) (node (lf 1564823) (lf 9372062987713613070400) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 96768029491236) (lf 70925010329693) (lf 70925010329693)) (lf 9408965512754617893054)) (node (node (lf 106113677893785) (lf 6641602569237720039448) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 10738393120) (lf 12953575583) (lf 12953575583)) (node (lf 7047274597) (lf 140752253354076) (lf 7047274597) (lf 7047274597)) (lf 3359007))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 1342104577880981538) (lf 9371954882630858309662) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6107619411) (lf 8707655913298387664908) (lf 6107619411) (lf 6107619411)) (lf 1657395038865129520)) (node (node (lf 99516339626131) (lf 954870333990141982) (lf 99516339626131) (lf 99516339626131)) (node (lf 401455) (lf 8265096203806836424750) (lf 401455) (lf 401455)) (node (lf 2056411) (lf 8707583860102396117012) (lf 2056411) (lf 2056411)) (lf 16980599019)) (node (node (lf 10537312397) (lf 1116999922454822970) (lf 10537312397) (lf 10537312397)) (node (lf 12416622761) (lf 1117019164847833190) (lf 12416622761) (lf 12416622761)) (node (lf 140752589668512) (lf 8781650068370359042084) (lf 140752589668512) (lf 140752589668512)) (lf 70926889394241)) (node (node (lf 1351717) (lf 8412724187497681911832) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 1466436) (lf 141300197744801) (lf 141300197744801)) (lf 136904835899593) (lf 3260715))) (node (node (node (lf 11275534470) (lf 3408249) (lf 11275534470) (lf 11275534470)) (node (lf 3288703013) (lf 9150449844055423057960) (lf 3288703013) (lf 3288703013)) (node (lf 134705007206549) (lf 8560280119092047478796) (lf 134705007206549) (lf 134705007206549)) (lf 1859795)) (node (node (lf 10671562903) (lf 1026927928699289640) (lf 10671562903) (lf 10671562903)) (node (lf 105564995961000) (lf 9298113875234985246772) (lf 105564995961000) (lf 105564995961000)) (node (lf 123709890928797) (lf 129752305074196) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768221)) (node (node (lf 12819112095) (lf 136352865214584) (lf 12819112095) (lf 12819112095)) (node (lf 4362559517) (lf 9150621013826612281444) (lf 4362559517) (lf 4362559517)) (node (lf 130307766132963) (lf 130853695766576) (lf 130307766132963) (lf 130307766132963)) (lf 1157564759124410560)) (node (node (lf 125905692598437) (lf 9297915703657241051164) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459221260487139394) (lf 16577790056) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1941613) (lf 3375425))) (node (node (node (lf 9961593105864873598982) (lf 878300893584719896) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1062946280693858444) (lf 7084333445201925619756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108003719927611542) (lf 738668408778031118) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114405)) (node (node (lf 10805780629) (lf 1135014320024813612) (lf 10805780629) (lf 10805780629)) (node (lf 828761849185206420) (lf 9298167921729048674362) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825364418591) (lf 8560081971703559094304) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711704186634616894)) (node (node (lf 18144022470681) (lf 1026943873429831776) (lf 18144022470681) (lf 18144022470681)) (node (lf 11658630516849915559964) (lf 1071955127001006092) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 108203214782563847118798886) (lf 1071977664975962180) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326221)) (node (node (lf 11745419427) (lf 9371756723147742019612) (lf 11745419427) (lf 11745419427)) (node (lf 15570903238) (lf 8117206980551277395980) (lf 15570903238) (lf 15570903238)) (lf 9298226494919463764140) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 101716705222821) (lf 8486529180390187106332) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449731143) (lf 7305649320498383061004) (lf 7449731143) (lf 7449731143)) (lf 7449976881)) (node (node (lf 1728659) (lf 1008913529384468508) (lf 1728659) (lf 1728659)) (node (lf 1071953480082833550) (lf 9150593961442522431532) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8255152219) (lf 127552879132686) (lf 8255152219) (lf 8255152219)) (lf 113643749955258445950943288)) (node (node (lf 2214830101) (lf 1026927929504596020) (lf 2214830101) (lf 2214830101)) (node (lf 2023575) (lf 1026937276695609428) (lf 2023575) (lf 2023575)) (node (lf 70925010329633) (lf 11006410788) (lf 70925010329633) (lf 70925010329633)) (lf 70927023841345)) (node (node (lf 864779649745649816) (lf 9297969744653746339864) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325179) (lf 1112516662047604768) (lf 17114325179) (lf 17114325179)) (node (lf 7047274537) (lf 140752387571806) (lf 7047274537) (lf 7047274537)) (lf 3178789))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 1342130966965370914) (lf 7895990182247599030312) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14295916691) (lf 1044912086343778316) (lf 14295916691) (lf 14295916691)) (lf 2023669)) (node (node (lf 117110136316053) (lf 1035935127282958366) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477609) (lf 900822192135553076) (lf 4362477609) (lf 4362477609)) (node (lf 53332555767837) (lf 792714902841458708) (lf 53332555767837) (lf 53332555767837)) (lf 17114816731)) (node (node (lf 121506840682645) (lf 954870336271843392) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526425) (lf 9150593983432754987092) (lf 12953526425) (lf 12953526425)) (node (lf 15369789603) (lf 9445804912619148918820) (lf 15369789603) (lf 15369789603)) (lf 8657838145)) (node (node (lf 55528894341157) (lf 7895918118056491204636) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 129754385449028) (lf 141300197630113) (lf 141300197630113)) (lf 1117020816129425576) (lf 3440943))) (node (node (node (lf 13423149208) (lf 3539321) (lf 13423149208) (lf 13423149208)) (node (lf 7315267629) (lf 1117002670025932840) (lf 7315267629) (lf 7315267629)) (node (lf 1098999269653364884) (lf 8781650055176219508748) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2007157)) (node (node (lf 14429642899) (lf 1144021519011135528) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 9371954894725486215220) (lf 417827) (lf 417827)) (node (lf 139103053717661) (lf 9445732846229017837588) (lf 139103053717661) (lf 139103053717661)) (lf 141304224653533)) (node (node (lf 105014166282383) (lf 1008922871206674499) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389091381) (lf 1112470481216372748) (lf 8389091381) (lf 8389091381)) (node (lf 130307766132901) (lf 8781695110963702595632) (lf 130307766132901) (lf 130307766132901)) (lf 3162371)) (node (node (lf 1026915284316102818) (lf 8264916049926136627228) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630279) (lf 15973376110) (lf 1630279) (lf 1630279)) (lf 13429788191944845590572) (lf 3547567))) (node (node (node (lf 113261375774854) (lf 1008913529116033048) (lf 113261375774854) (lf 113261375774854)) (node (lf 1433647) (lf 6862999537914772619308) (lf 1433647) (lf 1433647)) (node (lf 8120885333) (lf 8191093037137563779086) (lf 8120885333) (lf 8120885333)) (lf 16980549845)) (node (node (lf 828750302635278484) (lf 878307492130979886) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 466983) (lf 9298194943326812946490) (lf 466983) (lf 466983)) (node (lf 123710025162911) (lf 1062937480237973536) (lf 123710025162911) (lf 123710025162911)) (lf 141304358985919)) (node (node (lf 2214830105) (lf 1144037463741677664) (lf 2214830105) (lf 2214830105)) (node (lf 1564735) (lf 9529876494) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 1071984262045827140) (lf 131407277777095) (lf 131407277777095)) (lf 3375377)) (node (node (lf 15503515783) (lf 7822284264148849655836) (lf 15503515783) (lf 15503515783)) (node (lf 1679555) (lf 6493920523659648335884) (lf 1679555) (lf 1679555)) (lf 7449927727) (lf 3293515)))) (node (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 9298194926834138529820) (lf 15637749925) (lf 15637749925)) (node (lf 7449731087) (lf 8560027917512914272268) (lf 7449731087) (lf 7449731087)) (lf 8657936489)) (node (node (lf 83417800140907063963435012) (lf 1135014318951071772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 9150620983040286703660) (lf 1450033) (lf 1450033)) (node (lf 14967087323) (lf 8191345238716696985614) (lf 14967087323) (lf 14967087323)) (lf 9445854497302812360888)) (node (node (lf 6241394717) (lf 1144021519816441908) (lf 6241394717) (lf 6241394717)) (node (lf 3825639465) (lf 1008923977697722454) (lf 3825639465) (lf 3825639465)) (node (lf 8657838113) (lf 8781541981979301953572) (lf 8657838113) (lf 8657838113)) (lf 8658083937)) (node (node (lf 1008911880453079192) (lf 963880281621315608) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 1071955128611618852) (lf 1581121) (lf 1581121)) (node (lf 66527500738601) (lf 130857722298476) (lf 66527500738601) (lf 66527500738601)) (lf 3375401))) (node (node (node (lf 10134610055) (lf 3539313) (lf 10134610055) (lf 10134610055)) (node (lf 3288702989) (lf 8264979106917989695528) (lf 3288702989) (lf 3288702989)) (node (lf 8043744303020015894674) (lf 8781541968785162420236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007219)) (node (node (lf 954862087250813074) (lf 878296496611885096) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 97318524526761) (lf 9297996781644673400884) (lf 97318524526761) (lf 97318524526761)) (node (lf 12839366271999406669852) (lf 9932668948) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2072701)) (node (node (lf 1302559) (lf 1035935129564659776) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 9298276022413756923988) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 1062946276330995760) (lf 1876069) (lf 1876069)) (lf 141304358969569)) (node (node (lf 88255274414894044227608580) (lf 9371657643955939688476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231053472) (lf 1112516664597741638) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 7449976939) (lf 3359031))) (node (node (node (lf 11544002701) (lf 3359103) (lf 11544002701) (lf 11544002701)) (node (lf 59926403915789) (lf 9298113868637915480104) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376054855) (lf 6051198666989325418510) (lf 6376054855) (lf 6376054855)) (lf 8121131061)) (node (node (lf 7895918115861830975622) (lf 878307491996762156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 8265006138411358617658) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811278492) (lf 90170691190816) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1153060609606975708)) (node (node (lf 14966579351) (lf 1117009268907638868) (lf 14966579351) (lf 14966579351)) (node (lf 4362510381) (lf 9395658764) (lf 4362510381) (lf 4362510381)) (node (lf 1062977070778040484) (lf 14764703812) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3326211)) (node (node (lf 1368103) (lf 9150368772665060474908) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1112519964609069148) (lf 127008023060679) (lf 127008023060679)) (lf 139104127590605) (lf 3260741))) (node (node (node (lf 3288457229) (lf 1135014318682636312) (lf 3288457229) (lf 3288457229)) (node (lf 4228243471) (lf 7084387488397454164012) (lf 4228243471) (lf 4228243471)) (node (lf 8120885273) (lf 96766553096206) (lf 8120885273) (lf 8120885273)) (lf 16443416757)) (node (node (lf 12550643859) (lf 1008913530592428078) (lf 12550643859) (lf 12550643859)) (node (lf 1564857) (lf 9150548936441364922432) (lf 1564857) (lf 1564857)) (node (lf 9371954918371161194702) (lf 127554087092256) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140204578824415)) (node (node (lf 6510092321) (lf 1144039662764933220) (lf 6510092321) (lf 6510092321)) (node (lf 8523358271) (lf 1112516660839645198) (lf 8523358271) (lf 8523358271)) (node (lf 131407143526567) (lf 129755660517446) (lf 131407143526567) (lf 131407143526567)) (lf 3391763)) (node (node (lf 57728185999397) (lf 1035937875927810076) (lf 57728185999397) (lf 57728185999397)) (node (lf 1794255) (lf 8191020978444014092300) (lf 1794255) (lf 1794255)) (lf 140203773485231) (lf 3227993))))) (node (node (node (node (node (lf 155655) (lf 3195229) (lf 155655) (lf 155655)) (node (lf 10920940896786848227364) (lf 9298113862040845713436) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1053962173398220994) (lf 87970325725196) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1144045712696983726)) (node (node (lf 1204243) (lf 783712101566103580) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 9298023798844391161900) (lf 105015240155279) (lf 105015240155279)) (node (lf 1549291054145634328) (lf 1044913185855406094) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 974935)) (node (node (lf 102265185861778) (lf 1144021519413788718) (lf 102265185861778) (lf 102265185861778)) (node (lf 1466535) (lf 9371954901322555981888) (lf 1466535) (lf 1466535)) (node (lf 9371950412022486253726) (lf 8781641058972081029152) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099734106302)) (node (node (lf 106113677910169) (lf 1144050657881211000) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341855) (lf 990890334245060628) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 127558113624156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326229))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (node (lf 8560118009301034123428) (lf 8412679154799943008286) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966972559) (lf 96766418878476) (lf 14966972559) (lf 14966972559)) (lf 13577380159482921549872)) (node (node (lf 83418980840616371656237060) (lf 878300893987373086) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 7822284274044454305838) (lf 3288719401) (lf 3288719401)) (node (lf 16846151899) (lf 87970862596116) (lf 16846151899) (lf 16846151899)) (lf 8523849851)) (node (node (lf 10805813397) (lf 1008913531397734458) (lf 10805813397) (lf 10805813397)) (node (lf 8120705081) (lf 1135030264822464608) (lf 8120705081) (lf 8120705081)) (node (lf 140752589668572) (lf 130852890460196) (lf 140752589668572) (lf 140752589668572)) (lf 70926889590849)) (node (node (lf 15235063971) (lf 9150539907251877609496) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268019740704) (lf 12013928496) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915977) (lf 9445795937305731367006) (lf 136904835915977) (lf 136904835915977)) (lf 3162411))) (node (node (node (lf 11342651527) (lf 3506547) (lf 11342651527) (lf 11342651527)) (node (lf 368653) (lf 7822284270745919422504) (lf 368653) (lf 368653)) (node (lf 5704818709) (lf 130851279847436) (lf 5704818709) (lf 5704818709)) (lf 2056419)) (node (node (lf 5838725143) (lf 954870334661230632) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 1035937877538422836) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103322218715) (lf 120956211920916) (lf 139103322218715) (lf 139103322218715)) (lf 8389566573)) (node (node (lf 86441664369572614550765582) (lf 123158725681248) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 137451705688242) (lf 9298194964217533874272) (lf 137451705688242) (lf 137451705688242)) (node (lf 64328745918533) (lf 122057602613296) (lf 64328745918533) (lf 64328745918533)) (lf 141304224555201)) (node (node (lf 125905692565667) (lf 8412471988117571960860) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630403) (lf 16577691740) (lf 1630403) (lf 1630403)) (lf 16846266603) (lf 3309885))) (node (node (node (lf 1171471) (lf 878287699444989976) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 8486529186987256873000) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 8117288046444081840142) (lf 122609976533143) (lf 122609976533143)) (lf 7852564533)) (node (node (lf 88520954929301) (lf 1026927928967725100) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 9298113878533520130106) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690001951) (lf 7305703374689027883040) (lf 53332690001951) (lf 53332690001951)) (lf 70927023726687)) (node (node (lf 122608365592719) (lf 1117010368419266646) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389042221) (lf 1112510063635562508) (lf 8389042221) (lf 8389042221)) (node (lf 61029942616135) (lf 17180917828) (lf 61029942616135) (lf 61029942616135)) (lf 3244301)) (node (node (lf 11745435815) (lf 7896017197248293535772) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 6051171644292049518604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1135037413930598572) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3342685) (lf 548883) (lf 548883)) (node (lf 11879653543) (lf 9150593952646429409308) (lf 11879653543) (lf 11879653543)) (node (lf 129757137707148) (lf 8781370831999322030092) (lf 129757137707148) (lf 129757137707148)) (lf 9372022478413690945710)) (node (node (lf 1220755) (lf 878307490923020316) (lf 1220755) (lf 1220755)) (node (lf 131404458745999) (lf 1117002670294368300) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 8117459183229922230286) (lf 1794139) (lf 1794139)) (lf 2023639)) (node (node (lf 119859250970770) (lf 954870335466537012) (lf 119859250970770) (lf 119859250970770)) (node (lf 2023615) (lf 9372081002112122585152) (lf 2023615) (lf 2023615)) (node (lf 53332690051105) (lf 8117360116132747804708) (lf 53332690051105) (lf 53332690051105)) (lf 2105473)) (node (node (lf 123705863938201) (lf 6862999526919656341528) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 16577200160) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 127558247841886) (lf 66527500755045) (lf 66527500755045)) (lf 3440927))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (node (lf 1342130966160048162) (lf 8486276985408123666472) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839151123) (lf 8781442889593360089100) (lf 5839151123) (lf 5839151123)) (lf 1007733)) (node (node (lf 117110136283283) (lf 963877533244899358) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416605737) (lf 9298167915131978907694) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810525) (lf 8781370836397368541204) (lf 1810525) (lf 1810525)) (lf 16980599003)) (node (node (lf 14832345237) (lf 1135014320964337722) (lf 14832345237) (lf 14832345237)) (node (lf 12416622745) (lf 8265105231896812109908) (lf 12416622745) (lf 12416622745)) (node (lf 140752589652128) (lf 8781695104366632828964) (lf 140752589652128) (lf 140752589652128)) (lf 8658034785)) (node (node (lf 29140078370853) (lf 9150593950447406153752) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288670369) (lf 2023492) (lf 106115288670369) (lf 106115288670369)) (lf 136904835899561) (lf 3309867))) (node (node (node (lf 13423018118) (lf 3424633) (lf 13423018118) (lf 13423018118)) (node (lf 26941055082509) (lf 954873083440300072) (lf 26941055082509) (lf 26941055082509)) (node (lf 134155184283858) (lf 8707854071681992327180) (lf 134155184283858) (lf 134155184283858)) (lf 1859763)) (node (node (lf 10268893319) (lf 1035935127954047016) (lf 10268893319) (lf 10268893319)) (node (lf 105564995944616) (lf 9371900851529957670964) (lf 105564995944616) (lf 105564995944616)) (node (lf 139103322218701) (lf 130851816718356) (lf 139103322218701) (lf 139103322218701)) (lf 139105067180253)) (node (node (lf 14966595743) (lf 138551888470140) (lf 14966595743) (lf 14966595743)) (node (lf 8389140539) (lf 9298276031209849946212) (lf 8389140539) (lf 8389140539)) (node (lf 128108474425509) (lf 140749300564016) (lf 128108474425509) (lf 128108474425509)) (lf 1157564759124213952)) (node (node (lf 125906229469349) (lf 900814493943431196) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463387459588) (lf 15839158380) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8389501029) (lf 3408193))) (node (node (node (lf 113811198828687) (lf 878307490654584856) (lf 113811198828687) (lf 113811198828687)) (node (lf 129754184654988) (lf 7822203208151649861676) (lf 129754184654988) (lf 129754184654988)) (node (lf 1108007568553853078) (lf 7305649321597894688782) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114389)) (node (node (lf 101715631349909) (lf 1144021519279570988) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098979476296319140) (lf 8486529196882861523002) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105784551419033653416149022) (lf 8781442900588476366880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 115457138711701987074490430)) (node (node (lf 2214846493) (lf 1035951072684589152) (lf 2214846493) (lf 2214846493)) (node (lf 11658900736126495326236) (lf 1112519959240359948) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 108203214755541699262988326) (lf 1044957166320730180) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162383)) (node (node (lf 15503515811) (lf 900822190524940316) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 8559928838321111941132) (lf 876635) (lf 876635)) (lf 1135037413527748780) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3293535) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 9150611967044938924060) (lf 11879653541) (lf 11879653541)) (node (lf 5302181903) (lf 90169349013516) (lf 5302181903) (lf 5302181903)) (lf 8657952873)) (node (node (lf 1220629) (lf 1026927927893983260) (lf 1220629) (lf 1220629)) (node (lf 1071961176731410574) (lf 9298167914032467279916) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376087635) (lf 129751902421006) (lf 6376087635) (lf 6376087635)) (lf 141303956283625)) (node (node (lf 51129505521685) (lf 1035935128759353396) (lf 51129505521685) (lf 51129505521685)) (node (lf 9076653869361316282518) (lf 1035944475950366804) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838173) (lf 990882084149559332) (lf 8657838173) (lf 8657838173)) (lf 8658083961)) (node (node (lf 1008894837821505688) (lf 7084387477402337886232) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819226783) (lf 12013830180) (lf 12819226783) (lf 12819226783)) (node (lf 66527500754985) (lf 129757942218856) (lf 66527500754985) (lf 66527500754985)) (lf 3227941))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 8264925063722461151272) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 1062926485121695756) (lf 14698602707) (lf 14698602707)) (lf 2056437)) (node (node (lf 117110136348821) (lf 1116999920575774750) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477609) (lf 7822257255745224917044) (lf 4362477609) (lf 4362477609)) (node (lf 68725987057693) (lf 96766955749396) (lf 68725987057693) (lf 68725987057693)) (lf 17114816699)) (node (node (lf 121506840682637) (lf 963877535526600768) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711688377) (lf 9298167936022699835476) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 11811717168) (lf 15772475619) (lf 15772475619)) (lf 141304359002361)) (node (node (lf 88253503491431971867082756) (lf 8264852999531353325596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869299194036617376) (lf 135805658841156) (lf 869299194036617376) (lf 869299194036617376)) (lf 1117020816129196200) (lf 3375413))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 7896161319033439420456) (lf 59926672416781) (lf 59926672416781)) (node (lf 134155184283796) (lf 9445732841830971326476) (lf 134155184283796) (lf 134155184283796)) (lf 8389599349)) (node (node (lf 10671546503) (lf 878297596391964716) (lf 10671546503) (lf 10671546503)) (node (lf 417811) (lf 9298185932829023305780) (lf 417811) (lf 417811)) (node (lf 9298167940976811344076) (lf 8707908119275567382548) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104664527069)) (node (node (lf 122606352326799) (lf 1008922877850550356) (lf 122606352326799) (lf 122606352326799)) (node (lf 3959791645) (lf 1112477078286237708) (lf 3959791645) (lf 3959791645)) (node (lf 134705812644005) (lf 8781713125362212110384) (lf 134705812644005) (lf 134705812644005)) (lf 3227907)) (node (node (lf 1026919682362613922) (lf 7822203199355556839452) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12027736550504854511682) (lf 16577839214) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 139104127639781) (lf 3178821))) (node (node (node (lf 113261375897743) (lf 1026927927625547800) (lf 113261375897743) (lf 113261375897743)) (node (lf 3288719375) (lf 7084360466799689891884) (lf 3288719375) (lf 3288719375)) (node (lf 5839167513) (lf 8560027918612425900046) (lf 5839167513) (lf 5839167513)) (lf 16980549813)) (node (node (lf 10671595667) (lf 109964250431534) (lf 10671595667) (lf 10671595667)) (node (lf 516135) (lf 9298276008120105762874) (lf 516135) (lf 516135)) (node (lf 123710025097375) (lf 108862389141536) (lf 123710025097375) (lf 123710025097375)) (lf 141304358887647)) (node (node (lf 4362346525) (lf 1035953271707844708) (lf 4362346525) (lf 4362346525)) (node (lf 4362592315) (lf 12013649934) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777063) (lf 120959567364166) (lf 131407277777063) (lf 131407277777063)) (lf 3440913)) (node (node (lf 8486285992611741450374) (lf 8265006121918684200988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794253) (lf 666609715228344332) (lf 1794253) (lf 1794253)) (lf 8523735087) (lf 3342667)))) (node (node (node (node (lf 106663500726406) (lf 3457381) (lf 106663500726406) (lf 106663500726406)) (node (lf 12416589993) (lf 9298275991627431346204) (lf 12416589993) (lf 12416589993)) (node (lf 14966972615) (lf 8707601870102859120652) (lf 14966972615) (lf 14966972615)) (lf 7315726385)) (node (node (lf 83418980732527781374738436) (lf 1144021518205829148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941189365801) (lf 9372062976718496792620) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853203) (lf 8707908115977032499214) (lf 14832853203) (lf 14832853203)) (lf 1153058410315284664)) (node (node (lf 1946329101) (lf 878307492936286266) (lf 1946329101) (lf 1946329101)) (node (lf 3825639449) (lf 1035945575461994582) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490653) (lf 120957285662756) (lf 141302345490653) (lf 141302345490653)) (lf 8658083905)) (node (node (lf 1008911880453062808) (lf 1008916277895102488) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362477601) (lf 1112519960850972708) (lf 4362477601) (lf 4362477601)) (node (lf 8121032745) (lf 140753327095916) (lf 8121032745) (lf 8121032745)) (lf 3408169))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (node (lf 7315267629) (lf 8412553059507934543912) (lf 7315267629) (lf 7315267629)) (node (lf 1744981) (lf 120955675049996) (lf 1744981) (lf 1744981)) (lf 2056439)) (node (node (lf 954862087519248530) (lf 878297596123529256) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751783085) (lf 7822284277342989189172) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492374438441861148) (lf 990873288056537108) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8389615725)) (node (node (lf 52229017165847) (lf 1116999922857476160) (lf 52229017165847) (lf 52229017165847)) (node (lf 9150449853405299277976) (lf 9150593984532266614870) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162520133) (lf 1071953475719954480) (lf 59930162520133) (lf 59930162520133)) (lf 141304358969537)) (node (node (lf 95119098552483) (lf 6862945485923151052828) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602264933327044768) (lf 1062958375723958342) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 893035) (lf 3408183))) (node (node (node (lf 13691486349) (lf 3383707) (lf 13691486349) (lf 13691486349)) (node (lf 7315234829) (lf 8265105207707556298792) (lf 7315234829) (lf 7315234829)) (node (lf 5839052823) (lf 666610814739972110) (lf 5839052823) (lf 5839052823)) (lf 8389566565)) (node (node (lf 1253401) (lf 109964250415148) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 9298023806540972556346) (lf 1466515) (lf 1466515)) (node (lf 9298154428528259072156) (lf 8117306070738196004896) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1153060609606910172)) (node (node (lf 12819095695) (lf 1135023667417153620) (lf 12819095695) (lf 12819095695)) (node (lf 4362510365) (lf 12013633548) (lf 4362510365) (lf 4362510365)) (node (lf 1099005867797004452) (lf 14898937924) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3547567)) (node (node (lf 3154452519) (lf 9297942725255005323292) (lf 3154452519) (lf 3154452519)) (node (lf 127007083520135) (lf 1112516666208354398) (lf 127007083520135) (lf 127007083520135)) (lf 139104127590573) (lf 3293509))) (node (node (node (lf 3288604687) (lf 1144021517937393688) (lf 3288604687) (lf 3288604687)) (node (lf 7449468943) (lf 9297996777246626889772) (lf 7449468943) (lf 7449468943)) (node (lf 8120967253) (lf 8117360104038119899150) (lf 8120967253) (lf 8120967253)) (lf 9298276040562678857908)) (node (node (lf 14698127507) (lf 1026927929101942830) (lf 14698127507) (lf 14698127507)) (node (lf 1515687) (lf 9298122889031309770816) (lf 1515687) (lf 1515687)) (node (lf 8265145767599913156766) (lf 129753110380576) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140204578824383)) (node (node (lf 87046201075363972919820312) (lf 1117019164512288870) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228341807) (lf 9932529684) (lf 4228341807) (lf 4228341807)) (node (lf 131407143297191) (lf 130855172161606) (lf 131407143297191) (lf 131407143297191)) (lf 3195157)) (node (node (lf 89464347826477860678582308) (lf 1117002669220626460) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925327) (lf 8559955859918876213260) (lf 1925327) (lf 1925327)) (lf 140203773452463) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p34304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c18b4f2f85161822796ce8707520b0418b803d00e13c960768f249e570ebc793c0371e4d3ca61d4828905993c9e01c83169e4b02ec791c0130099389671281fe9e43088c02a4f1f8d9212fa78ec03f051a01d278dc6730dc13c661db832b066a02e278bc32d01713c560ad83169e27127c3294d799af2104c20a8d929e23089418b4ebf8e9e3afc3a84f0f8b7216dc29985889e1b1a5c3a9476590b21d92785c3c9080d3c2649c89430e3224fa405c80b10661f7276ac14b1d411ad635a87088f4f3b543d34f0785fa0a4a782c03500993c0e37c828f0c15297e3448a5e9e03043c1a3c2db068d11b6347846c904b21444124eff8336065c19a83b89dfb04946c44efb8862194a77cc33500993bde10d8ef581e20132420c8410c653bce096808f017d3bc600a81d49ddf00540e94eed802601ca775c16100e53ba6358810c9dcf058474f4ee58102311a771cbeb01023192770c51909793b7e0668e888eff21643bf4edd861a0eda76dc67f0ca53b660f382929cdb1a3c7364ed78e9e1d2c19b83b68f0321243c04ed590ae1f5a769c40b0262017a73cc49d1cf13b4601a80509d9f101c766c5cb0b92194a765c12b09b93b260a58e9e9d8f075c6bfc2e7062d35e66bf84191af13b1661c807d19193a562918e948e071c0c2814ec381e6086c02a4ec18dee182a75fc66b0dc13af635883469d770f2c3294ead82523ab275cc03500e93ade289817e9d6b0cd41db4eb38a1a12fa758c333077120a66fb88289d5f03c418b4ead80be0fdc0844eab81da013a3e2c8330f891db63e5876c8f2720cc3c9480790b2201a754cdf1097d3a9e24e85029d4b127437b851f0a053a8e33a86da9d43023c70e4e9f806a01ca74ec4a902113a6e205813700bd3a66347868b09f93a5e183864f0b053a5637b85029d270eb41d983169d230fd4747c2df05ba007a746ce8d1b1a142c6ca4e8d8a22145c6c24e8b844a03c40294e8980a2013c19c80f49d0f05440aa8316905b07846d64505903220b2280c50507fa1402742c3ff080a13fa741c0d508d538ee34583951c751c2634587089d031ac436d42ef85b60bc417781c5011e007a73fc6a70d061c4c2fb86ea9cfb0b64058832f05e139ee2a28de89cf3148426e47f78fee0fc234fc6890d3d115e34484569cef0e3c1dc46a38d121a8a727c33300992176727885c9bbf1a246ef4e75867a377a739c85f10b939c603d8c269cdf06441de47d990b21f6222bc5b308ad39b606c843108d939ae3b687cb0fc139a61cb82909ccf07ac2c24e6187163982732c54d0ca5398e04c8cc09c6f1a2419d8e369cc3079c16082909cbf1a242d7869c9cbb188430d8d9c9cb71a2471b4e598c921b7272bc3990c11395605a84d89ca71a2c35587049ca30b64195867705e1393e42f884a9c9b391410247a390761e8a725c7d1109f21444274e498ce61b723dac0690f690bce16c82f29c8f1aac36d4e458f4620ec4294e4385b20cac1784e418cee1b723e9c6771c5d1d7e3af87d28f1721443c548279076209a71fc6890cda38f417f869c907f1a2433883310d391d863b0883f0c6538f629985848f9f1f3c3dcc85b0f7138ee35b87088f7b1d843de82f89c731f443d0c8510f41208642f88209c6f19ac34e4839907620e271ac64b062d38ce35586529c630a1418b4e2f8d561b72716c0dd062d38ae16d868b0d6e194a714c2d905dd30b612182451859389e688824b18213896410885f0f390a5e3558706852b0a5418582969c4704d40cf4e21834a07da70fc7dd0f0720cc3c14e1d8946042270dc14d0292386608686e385b60d1c31f831685db0b6417646df8dc618dc36f4a598d1e0344218846a949b1a2433689a8949319d43704a478d1229622b1c68d03de14e42c1455d949a292423a8a468783157431c8562877b0f0417e83bc9c2f023c0844e158e820e3c3844e138266017a708c3b107560c5a707c267081a0182415c82b0fb721243ed4e0d86160ee2705c40b0272017a704c3370d45381e3ec88590ff51ed614082f90f6a21443e043e5878e0f92702c68908af0cec351445188a218ec22b4e038c6e19242274e0184c201824d7c2df01a637024d5c1eb0b0d26a619d86a0934f26a44d389ab08e626ba6ffc0b508a5297e19e86a294b30cf43504a5794ae297c23a8a5894af11e423f8a569353268c4d484751349268e23c847f134537f60f985330b0537ee336869a9bf301cc03a8051009e03641cb83391b8137de42b87a69beb0cac1dd4df38ed237c6419880a9bdf0f0c2a4802b07a11ebe33986528eb71d6c3d74ded8b86101a6f5c0ed017137a601583c307a206ec6f3c7df0f3320643cc44a5894a194a6f2c397062d1ea642c87a89b8f371c3d44de38952101a6f0c5c104f208ba6efc66b0d3d377601581fb0a8a06e26edc0151bb3088c0284dd78672089a6eac335077d1f8e42b87e29ba700540284dd187160a6a6e7c21700a137363d388570ec5372e10e80509b870e6c3558dc28edf215c3b74dc981d60c5a6e3c8590ee137163b3879790921e5a6e1c68b09f21ce438440a98152007a6e0c68d03d60c5a6dfc42900f136f60e1801e9b770cd40c680f49b731a2c2ff8db783e61622535c58d0b3629aa6dac1eb0b0536ce2c685310a9536c6068846a9b5f010c1f44dad8a6215b26d5c1bf003d264e18d83251325) (ReplayFast.packedGroup 6 0x3b82817c7db079d40ae01a8f31108640aa816c317205703c4782502981b211ba703c3cf1c0e121a788c2131e21409e20c8788a02700d4809901690770f8c41d83e4a04b023c00f81a5062e057c14380709e6301cc7988074a04710f43295021865e0bc280fc4471fde387c1e7501d9f9a016a3c3c787101d406e146828f062d40662258fcaa02f00d4752501582ca059c18b501380e601d407880e91e630e5c7985011806a373a807c43908d9403609e80729f0f143c7c3500b825e4026047810ca00f101c08686b9068d40160e4801ea00717041175001885201ca76ac4151da93c560af8f149fff023c70b84df1ffb04340af87f09c4b0784712881e9ff70e5435b83469ff303c47934ff7802a075a7fac7bd0f3a08127f3c3c71fcd3fbe2238fee90af04bc42b4ff381d20c5a7f8c045062d3fbe071809e9fdb102436b844d09bd3fae2e18de2908f10844234fe9881a099c0324fe78b863ce27f2c40d04ca018a7f1c24300b53f8636a8dde9f7319c47dc4fdf88ba3f3a7eec45d0ace2c7a7edc0511fb300547e24fd7817219f405d415782ae109c74f4fd588523a5c7438e9e9fa721041f64fd18a4a13726fcc4291bf13f3e20a856707ad3f3673583d09f97171c7e4c5c50ca53f1e05c80bb0cfa38a27e2c1d303aa156417840a38032021c0e982e101453f0e3f388089f8311741ec4fbf84863d262e081a31e913ef678986530b8e101a7dac4290b8615547da4fbb8a7a0f42409c7c110253e0620a8f809f730cc434f4fb7803207527dac54f1f593ece0a580789f6312ac3294faf90461ffc2a54fad88121794785c6d70d9e3c4c78586529f570e443f84fa98b86098c2f44fa7827a3e962148e9e9f47108c03a4fa1806a06040aa81511f3f210c0264f9d88121b542f24f9b8a8a0f427ccc449079d36b61318dac9f2f1d4c3a886ab0e193e561ca86b70e1939962a98e649f2714cc2c14f918e6e1b727c7c3f307fe17a27c6c073007a0c5a7c5c53d0bd13e262e185e89b5b085c1648f29059e0a146e48dac9f0f124425e4dc981e637227b1c4911ec53e161ec8f83079d3e062a28f809f071f8c3eb4f8187a2159c3eb87e307b53dfe3498b349efb15542f44f7b89de1fa640a87e89ef319d436e4f7784c201727bac21d00993dce37b84fc9ee30c5c7b7c0d301ae007a7b6c14d021a0d1c3f886490c6e3dae22984de9ed301b46e3822e9ecf004c0274f65834608ba7b1c50b0979378e2128de29ec300ec00f4f5f865e38a27aec19d01be027a7adc3f300bd3d6613a80709eaf12443d8c7b1045d3d5640284bc8fef3c9c02647b18f621fda7a9c271059d153e0d3854e9ea30ed40ce4f4f9002208a7a6c1271c2d3d2e11182cc9e9309fc1174f4788860f3a7a2c1a5003d3d0e1da82cc9e830484010805a9e7f049c42b4f3d8afe3882416c4a910593cae22483d29e3b1bdc3a74f0381d6210a76ac56707b53af610b82ce9d4b085c0264e95868208ca741c3a91e5537fe076804c9bf30a2c03a49a39086268a6d6cf2b0099268e18b82850599217e21083e28a9f153c2b8853a90b710a403b44eb89d61e2242cc423008201e242bc08f017521462bb81f6909308dc16748478aea0f92422c00900d9210e107821f062d2106211804100e520ee01a8df8906710a4781482d884a3a52381c4250e05207e342882c903b08e4616481b8cfa37fa40cc48513451bb63428dac8adf1a142b7456d8d0a15b21e7c3c3079d0f4e1e183d2879b0f0c1e643d187860f4234ac6810d291a0e34186ec8ddf1a0c37746e98d061ba2375c6830dd50f5e1e283d687b70f141ed42e585a20b921ecc3c507b120460938ed48fe30b6c75e47d5884a3a923d2c7d50f491dee3ea877a8f9721443f8477d90a21df2008c7cb00211f263e587c88f631f2c3d8479b8f961e6a3c3c7cb0f0d1f0642c87c08fdb206c3f648039076207a3bcc83b0ef1200642d88408117216c04547ff90b6207224dc85f09351ece42f87b28f1b217c3c647c790321f1a3fec8330ffd032642480c88eaf21243ab47f590921ff23f3c8490fcd1e2642b87888eab215c3aa47f390ae2042319c8470c651fc642186328fdf2114319449b9002126a3f6c80309350fc63f983f08f871fc41f847c18fde0fc23dfc7f507e11e263f683f085f31f0c17c477d8f820be23aec7bf05f103263c480c881171df404540118eba00423acc75900211d5e3ab80108eab1d540084e758d1239d273fc3851cfd399e3468e669cbf10e474142978d160a5a71fc33b1cbd16862d08e3e9c7b1a3471e4e158d1638526fdc6891bf538263448e0893531a244d44dfd8d1a37f24d5c68d13550fa61e383e89b5f0f1c6d747058d161c124c9c32713251c36345870c8e0f1a2c383443d879210f2350c6890d411a76344869c8d371a2434d470b8d161c2a178c2d905e1161634685849b6f1a346db45898d1a16222c0c68d0b0136d63468db48b071a342c145878d1a161a1f3c3c707cd0f8e1e383e28a770f2c29d41ab85ba06aa6d8c68f1b6111a6347846888e31a3c238446b8d1e11aa237c68f08dd3a5e2148f1c8c8b191474b4a4d8b5e293240ac833102903be18b80ef1e770b9c05c4f398842101a789c4a11e253cde079821f00993cb60768f05043e083c7438f2d03293cd622e83f107b21fbc42c87e49e670fcc1fe84d89e63)) (q (ReplayFast.packedGroup 6 0x19bc34d5197878a12442098788a0fb12a483e505da0ba0f428cac10b2327043c047813aa32310c4234518f8922409a306c18721e9181e30683ff0c0d46360478106a3170f1c0228f449f83104c7e051898cfa02d4810518783c617d437651858cb216748c1c3290d2946061cb829aa2ff17c437547598f321d628bec6570b3e1a528bdc32b22f319dc71451778e8a0cdc6ef5175816203d28b9c21703a945c626886dea2df17dc38f86a9213d45b61cc870a8d071a9c341516b8722182a8b4cfb91c0a075a8b3c66b1c5d054e0a9804c9b8b37140dd51618ce24582887c77d221d45961c683ba9bcb0c8c6f281fea2c70cc4178516186621a828afc3310ce238a23e2c7c50ed1457633e80b71c85456e0c784d6a2b3092c02d5157834637a28aac67705e1454e1e383c921e5454619b873f1ced453e1cb804f00a2435c76f80f103ce0c5a8a6c05121ae3c4237dc66f148d056637d81590a05452e1888292a2930ce418b514788ae297c026514582963e928a1c1a31bc14506020801e9d9b194c76683cb211144fe201860ea27b0cbc176513b8356007a76ac02f1da944e601a8f5b030201c289bc2851b9144d6201801ea2670a2c7d1513187260c5a897c247186d44b60478f4d09563874895cfd7089e02ea894c03b07c9449e2998580a24b2cd40c78a04a2471d6c7df5121806a087c1078e8700e1447e0a68194a0a70534829511d8eb608ca88dc0930292042288cc32d05d9445e10581a503a5445604680e90179444e2ac85510ca542361fb908ca2230c84172456f8a6215ba887c8610d0544362aa840d04ce3e22885c11d0a1e124478f5109804a0f3a270c45909c1441e1e7880b097544161c58292a20715542f351018296210287fc4a908c643f604a843ca1f72024837c7db07993fc624e851f20dd010e0218ff0a1f3006405e50f78f760b9279cc3c71e7143d619a83baa1e7034423650f18ffe2132877c1b103660dca876c10d021243ae1c98346a19302f4833c01903ad3c367fb804c9913105c8644c79899619d436c4c7789f20e6c3854b31966231b463b854118f12cc659885450a92327a598cc890a86321a543c46d20ce11aa53fc46b103129565988a550b26294a53eca8b0b322a3a53dc6d31e1929d653a8a8714f60d2453f4a7594ea29f41aa8a7694eb0d3c1b08a748197033c065801ea1d32d8c03e8b7aa1cf2c945d34cd7888e335a6f3ce6b00b52c965af807d16ed06f61e88de703792c862a68f12963b035400f49a1988a352c03e8c96933f034c00f499d933a2c744cf847913412c7623e847b1649267658e899d090a2c82872c02f082e01b2571c36906a62b8a871c07d1909438601483cea1bf101486ec3f70bc9410632e9040967f213c41b4b318b3e165459649a78d1a1a2c3024819934e2064598847b08ee2cd2598cb3109022cfa40cc483103211f459750db8b4638f286cc0c101760b648304a5194a2166c2cf8b2a94a329542cc8a5089c304f427f43db805e0f6a26dc4db07ee138286bc0d7019a013a6ebc04f00a2079c6eb50d59be2130a869c45d090d4346086908f0211433e3f987d682a705640a98842a19b04ac70e50cb88ba432601783d8a18f12a40a784fea18b37c48604fd382963f4a861c40d217943062228f62a17f42f41f98ec8a17b04a402f480f901613023e4c7c9101d42ee3b1805aa1730f3c85bc80b097942d60a48f9ea16703b41d483af1f8e3c9c0468f9ea163103402f4f6d9eda0422857c3ed00a942b62df82329eb73d6c75c50ab829601c271cc3231c7140d62069034a15310a475c50a7806a37e24d4c6370d3d17be2d989a88bcf179c1fc85eea14b1aac70ac4f31c29428e254810aa143007c74781ed062d38e61028de59c720e9a357c64b0c7e07cc6f246ad8d5a1abc203509f870a1baa84ec28f02aa01da423c3eb0076211a84dc40b026e136284cc7510e9e19ac4d4509783220eea7d1c0411f45425635386eaa12719dc73e50918d561c22759c4911d65422624e8425080d018e09880628f771e8c3dd5039a072385a2a5c1ff2112152a847c3930fe1423620285e8a11704ac25184d8a1131ffc3cf41398a3e3dca032c13900c9421e2549085825a385a7f2c1371fc9420e251810ca103053c0cb4f73884a3dca83fc3f11be212ea83ec127029e385a83dc6890b693f262f785e90d5a3f2283cc21920ef098c16750758486068c02d87570ecd41ce7b18491206141c636a852509ba10142f2479b876a0b3a3aec79b105d022e045875ca0df1b5426b506d8fe2043a0dcc76b0ec61e643f183db0b2a16340dc506b834606e2767c3c71d9d41a62bc8316a0cf107c1f25065895205a2831c5c30c15413e33d904ea0c3023418b4813902613ba82fc443208537760158ddca0bb379c0dc505b9dc2202c1e750599e6205960b28072a0af00ac2a483d2a0ab16fc3c450539c060d1a828c12d00bd413e0e88e288f8316fc3e0504d9d3e0e5c75c4ecf88423b3a825c5bf045d412610e81d6a087410c1e7483b884600ec41d5047801a08ba822c4491f32410e4058f86a0830c8434a4ddd9f36379c6ee503f8f4e0f4280fc029203d40f626e84d90cea1ab4329503b8d6e0e543835039872604327ccc0291f3140de3f984ee9dcf109c773503584ca0182819c27f1ed140c66f883f09dbf3b7c0274ee18886) (ReplayFast.packedGroup 6 0x121c5fc926b23d23a8461f826f0fe21b2447644878b7e00a422383cf0fbe1f743ad8783045e08c4006834124c105d6000928882db311467f8bcf02da20ec1f58d97090e34941e0802b03f615147738d910a263b4c6c485290886410c5318175009626b2243c16d084641347d1884119fe00d4243914b05263b6417f804d24da03d2243cbcf006a3a5c95486ed009905b667f8d7d090e349401592ab1b3a10547738d910a2611747698d890886124482183cf1c0e05b481b87d6a5572f3c67f803508523e9474b92a9248601341f682251e29121e6be8cff006a4a7406f8ee71b22144c22e8ed3090e3622954cbcf08523e9474b904d019a0c5c0788ccd02c23b4c6c890451b114a9e6ce86191b2d4a961fa8f4ea547193431c844f254338a488a5283a5060c5a92cc035209a0a4c096830724b2017a8a5c30d22954a7e09680f4a53b013c7ba83eca537152482e5299871a0eda942cfa51d2e4a1294bc6f70a3e1d42783c2ff1e0d4a560d0904aa527056c74f52918126007a947ce450d294a3616c82dd03ad4a2e2b0854912911fe60e59118890f110c703848700021fe4944c7e31f814a1e01484471c0d4a1601a8ef7250704b4748805ea503102c7a7c26b00c11bb610d8f1488c30fd403040e181d2023405d40c9834620746f04033a35e117424c83d707b2000401983d1079e1bb433284411e9d022610d820b062d00c6044803101c211840644a3784ea49d2157c26f03a90a8615782a1146d49fe0048fc0a4fb033418b527b81d2023406e52799bde49de3ef875b24eb16fc1228f64a4e73c5475052719bde00ac2a4926f854e1f7a936c3c72472023c8c58ef6a0d30fac745906907c949ae0b08ea123d2103c1a385cb1bc53bde01a8ef71e2949a61f59267878e48e441d52658032074a42cc28f10b135fe0978ea1011e02fc0ad815f1afd498e0d090aca443108c91042a784a216fc3ad879920d60a9c7b252619fde497e08890a2a4bb16fc835875d8eba175292dc00d0149496604783f507ee007c8429257834a3c520b3c28f02ce36fa92ad19724a720148854f55a32e1244287811708923d52928c093021d493e7db81d5021e00741c890a0a49b128c26f45778aee3882925c5050ba93e1e08b8f86a493023c09680ba9f0f11247c352478946042a409c4910a1e204a8f4c4a923d1469e42091a71f45491607b801ea48700d4920ce9f229e3ae2805c4a3201548fe2238cb2a47b111c667523b8232047c6535239806a3a3a91bc28700ee48d61c682caa467076c72882cea463085417381daa45f33742a28cfca45b04640928cf8a45737cc02d4165807a0592914cd1f208a3482913cd1f2006362a912c3f7080a17aa911c03f1e614886346868f00820fa290fc14b02154876092811f195142de85b8f98a43710c42275219823e485e223921580b639ac1e75213850e05540385211933e0152907c3af04420b3a5c3c443088e2e1a906c0ed1e09482e7cc8e6b1e8148262a2920783464172682cd05024232aa902c99f1f460a1c141884108460f1c01a91d71e0a3a3c078902b23be480e34683e8933f087c1118fa3050e0a0c4208423078e429c01a8e8f23be0fa43468563133d480601a91ff87da0142683ccdf1a0e400e0d190029f7b10247de51cf87e6473a7fec08f1ffa385a8fec2431965409e24885c1204d4166213803520b1376601a8dd8a3f70b7c16d810ca3f3034c06680b88f6701cc0ad8f3085031e743d98280a3ef049402d4eeb884e3baa3e2c05b0f8a0db2776c12b02963bb470e51f5843601327d8c4ad1f6147ce01a8eaaa3e305348c580eea3df1a4c24651ed803a074a8f5c527033547a6047810ea3cf0fcc1ff85eca3cb0e243f851e38cf638a28f0c6370c8e157a7c6ce871f19477e34780d9062d41ee346907a933f00d44cf8842a3bb19cc2af51db84463c128ecc6891031438622390e0a3af03a478251d5819a3cc28e9c0cd01e9119606a8464a0bb00ac82e512d824e44b283ac02320e941c620490709f0300ac7c04fef80523fba8e2c263238905662918158a2fb1c8c8be50cb882e432a84bc32b212d3e6e0158f9a9efb098c7be4f2b80523caa306c38d0c19461e2c6918687b7105c1ed51118cba444284ec429213920b60a7882c903f164440f4065881601928e8c7431ce9153e2e4854e9cbf1a3c72f4e3f8cda38fa8e7c3ff0bd547362e08232a23b170488e51cb8076472a8e2c409044615540ed8fa903aa06940d385e70daa473400a91c4a39b0fac2c48fb90b6947168e28052a3970fac02851c9819a05a2765c4a31d95471e0c490cca38b39d42dc51c387160a628e0c63b0d3d12ae255844e89df124427751bf84861ec2895c43f1e7d11960688465225546f622191088333049c0a6918d071206628ddc67b0ab5447e75580ed024e3c0c741911e9e7f03b479f4e579cae18128dcc14d0752066a8dbc5530ca514ce29985a51b6946d629084d8a367023c0868e17072603b488d8f9ea36300941e84ea1825e3a82822c11720893c0e8d8804f1e0601428d8c039006e37244218054a35f144c22e841309dd46b609e827500d946ae0768ea4a353111c82b51a7872e0a4a8d2c33d0d3d468e0aa8f10a3431e5c3d5519f88863d8a8cec0ab003d131e26384069aff462c6bf519b88b2122a25fc491097d3aee1e48ebaa333))) (q (q (ReplayFast.packedGroup 6 0x7a157c05b0a7a3f32064c0091bc1001e157816d1552001c6cb92eb254d001e1578aa9000e45146ce400795520abc7438ccd02da2aa415780071a4a015c87087df0eb60322743cbd1179e3a1a84ed27b08d218ec21892a0800f055c6c88bd1179e00949548fd52516037c0758d9d199a055420c844721c235f43eb87dd08ba1f8c3c183d9000e047c04f4aa9855e00d40b6924f155210a403a82752562095c01283d10fbe1f843ad876d00b6427408f92dca13b493c0b6802507a21f7c3ad82af006a2aa4214807504ea3a7c958909d241a07e497e884724d54bf690680351d5605441f6927525b52aa655492b1a55203b48a28257004a0f443f0876d0c2a016c08f8ccea49f05b4157924f0a924b7c12b8025256248fc65991090fc24bee3b692e5823e016a958cb99172e3a1e90680ed1d0d055601a92a302ae0f1c910923902a9493e2a0853d02da095c01292b122121f843b6805b055e4aa4076816d023e049492752b1855e4aa407685410a7a111c221924f9996331c10e82af255203b45c28b8101d600d4951816d00ae4ac474f807107fa09bc92742af82da0abc972808119fe3374012926f1bdd4b96157816d01024b6667f854919b90abe0b682af25b2020430a8d00a06f135c26d83f5206d0abe01a816d004a10a496c8257055e02045c58b8f07a21f8474b80730eda016c77b923a855f05b496c8257085200d402b853d0a824b945c58b8f19fa087497c82af034a3bdc03952f9804a329c87092f78fc21db491d805a8067104c01944bf8a1e12fa97ac34120154bce2908ea69fab00d49518fd4a31f463c4088d44a5e310a451b8074a48f04ac92352ef8256128c90f52ed84ea4a52975cbd1179e00d47ea92a3047a3494974c1a31bb94b9e01a8dcaa5cb02040b652e38796069c00f52e185b202f296fc5490a82348a96ed27519654b6e5cb8b991e214b660b6808119fd4b5e3398560a5ab0cac18b52d38a8a4172968c1a5034e16220b6c16d217e4b446229043184d4b468a2816ca59f024422752cd806a01c2965c5ff0b694b2617380c0a58f116428352c584ea49e2961c1a30a8a090482e52c19b923c4402652bf87da3aaa95ec1cb01814aee13c85c103461ec295cc5450472481a95bcf111b92015295ace5103ad0a5e39d8296a567052c8664e87844a084c743912ca56300d49518e8703120604957826f222d4abe8c482f10cee136a956c6490e1905561e384231f4621040aa8e87214207cc955ce5f07d14aa601a92a3253a01341e3842324422104105923902aa3e32951c0f323e94a7e1c583b8a51700d490680ed0416086c94e8e8710814a261e8882b90561752943c6c909754a16046801ea50710fc1e75281888e331293fc5bd082a1e2293bd0270fad49b61c7870aa4c31f241b947ed825a0172319c7ed0c65496600291cca48b09d43034ecd8d9a1b4c766524388ba1bb289dc5bf232d435622c86eca1933e642248117210b43543ee50098afe0fa27d7c1a70a753c1e21f90c8946b1f7c3ad8f64902f04b480448018a623ebc2b6455d9002208c40f416d82da2d8c5e88bab0aba49c45cc455d97a2205c5d58313061e0c0c18a80350526187c7ad855d1799205e5d58bd106060c5401a84290c3e2f3410e8f7501ea269c83d840307f2017c03081c70151157694f8f74890f1b843a6416d878605b46138d4b090e35342de855d1a1a37bc3eb88171a8e3b4c8c78d44902f37bc3ef875b084e28dc75c455d890e353467480351dce351c2ae914b102e28d46a44817890e18446a6455d883216f401a83c31f4601c46a0813d0a2611743768813196e382c6a24487a15209d424392791a19121e7738d4719d24a147698cb7208a35120b6c16d090e205c2ae8aa98c2a49c4693455da486205c2ae914b006a28d67ba8f0701ea421492c455da486087476883eb006a3dd440b8eb900e2109c066846f0aba340467d8cf708ba09e451a82b515520cd494c455d9d72490c01a8f7500e2033410e8ed107d6109c2378f5b07f644ec747839f02be033418b833d019a0c5c07883351da61144294855d054a2aa455384731555490e40b8b2ea10b0ff40379084a2770694922504d878e0fb2597c61f0c2a366240bd0a904ea3b9c9308847165e205c67d8cf7194e16fc11f8029088e0f3c3ef87d71deb1d6c3f1927f045d2cbe214904d1d2e3e9401a8e0b250a3d3c1fa8e91165e4a0c7888ef4965f0c0406992a32275205e93088471dce42a413a8fa5085200d440b9281248614a4228926d08de49dc6648cc5198e144c22e8443165d49de8709277245149b606680d9009a16cc40c4817827a00d410e8f75019a03d4197833d066a3b4c294926d0fbe205c8708cc9198a331c24891aea4db08fc2df85050eb608bc0d081d70a7a175431086bd0d921d4c6c65261a4c2187c67e52619dce4984942812d04d60172930d2610c3e363c8228ed31b0d49ae11f861f1a46068c94d52618c3e332a921c035248618f43278e8f25162e5a243c16d090e49c460b448782da121c821c615188d3cee0788f3aa06f02b400f4a63834a075a243c16d090e26b6423883b8c3e310a243cb5f180e05b41e18c39090e3104209851308ba1bb45fc90a904ea0a3477b85bf047e3a8461f84430922465c3d887d7000a0f3a376c0e3250d121e0b6823f180e42a413a828f02c2) (ReplayFast.packedGroup 6 0x323c3004b73879e37bc91f4aa98d8200946bf8cb30a922dca3b2c08f01dd12669788d8a88830864639806b23961804220821909324a9c1d482cd072e0e4492344998eca009424c8a618fc21db402d811f0f83184c6674499804a0f3c309923c8883086401291cb0c0211043eb87e10fc61db402d8111023e12643b2c0ed009a004c01c8e1a893308648e58cc5170a2e0486584a3223633247188521210111069868219004a1b048e5860107a20f3c870853d087e110424c8761826a3c9224cc521093a086483d843f170204ac88d8e31260d110610c91cb1e52438401283d10a7a41ec55483cf088210fc29f8547035a162c14e83c3261e106c865845d0fca1d9402d81111e4a2dfc5c18b810f82128c88d849908de1d843ce8e31009a1fdc0098319021a081c3f88a609c6308647948f0301e601246e48e310aed2aa66628bb915514c3e5e48aa919914c3610c8f29254f08648e58025254e1f5c3f087e30eda016c08f8d8119a2432c83e8d94a54f086401283d121c214f483d8bd919a22aa607692a71551180601292dd004a35dc0178601079e1f5c3f087e30eda3f0402d8d85023e41f4663530b804a4b746c6530981da3c82983cf290256128c26d8f3309b2065c0cf923307f2053c15f90910c154866173804298e7092c6398c9d804a48646304c738496173402b8c9d191e31ca94ac135017202ec7e382fd0656067c29084c5099210ac8034c8f81da088c0268013026a3f1c138920e98e7327411191cb01da01340168025191e0f3c6f7844318e5327611180ed009a00e400991cb193a386e076813501720b9c2518e1b1d413276016802523e2323e3eb87e10fc61db402d8125191e41f47e08c9ca3e300941e78443192144de36092889ea309c41644bc78946446c09a84a31e9a023c8f84b338222016a598c6890d161d4253dce8f1b9120be97d80548df704f403642e9804a485a035c2e9105e2cc4125802507864b7c1e892950df6148c2928a7b0fbe1d6c2df8f5100d6106c93a8d2094f700941e887df0eb61e6453d8d1e8df7009496f83d10fc21db402d81110b9a0f041da9309033e066c07686fb08a22f1c9058443029e2ccc2858cc88df7009496f83d10fc21db402d81110b9a015c37d86d3148e047c3a88b81170a0e6c4218f52978f00941e887e10eda016c088819f01da2f0c5e38cc708a2111c58a804b0c2246e41669137260d4a5601283d10fc21db402d83b507864a5429185251b1e361c20d85bf1ea14a56088819f01da44ae08f8cca9663092c01285cd105e0ba459883d10fc21db41da805b225614940928c90a25704440cf80ed023e3182417c2e9076a009410b8ebd059a08dc13a930b076a3af411b8025179a2f2c2df912b1b0e1494711812b261a332c0cf853d105e1bea895cebd046e482c94a912b19954c3610b8e230256067c8dc80f31b924abc531530b8a820f443ef87e10eb61db402d85bf04620d6c94452fb80760fb2417c6bd0baa4bec4175309a612067a79ec2851e7947de01291f707a11bee37d84da9c633ca47185309819a066a37dc6fb0ea54c161da9304a60f362c9058ccea60b4b147a542e985d20ed411185cd00ae3d4a7a8c7df0fae1f8428287890eda1754258805a96e3448c3ef4a7b8b7e3d94835827503f23d0a424cfb1021d0ba610c83b510920ba23b9c3f309fd0ba61748b71076a3d2c13a8219239614947118a7b076a00947a8805b0222047c0cd8cc5027a053c8728cc90ee61f9c8654f51804a1dac3b187670eb61dbc3ed904b079e0f440d092810a7a075c8729021027a3d42981c7f11ff61d3a97fc56507b50ba610c83b510922dc410c83b51e9609d417491cb25e200946c58d770b7a18041e787df0fae1f843ad876f0fc61db411890e52196016c1a0813d24be3612300c43f088e3cfc66342e9876a3af47a580570b9a103c10c8f29050a4bc45e18bc71b9201343fb80170d320cfc17481d1259616d43a686010d5a1b8294ac02525d52dc610c83b510924bfc5b88525076a29ec10c80251e96388c13a930305fa0e5c178819b0222016c3b587670eb61f6c1e8853d252a075a981c3b50a4a388c7a58a7b04320a6c189830705fe069478182f103ae14f42d687530d7a2dce2df928896e34bfc2928219076a00941668f29050a48647118b7116e63724095819e9c4703b471153019b921fda97fc219076a212497ec02525ba3242978c02525b94bae1e791f78fc21db48fb52dd824a4ac602d87670fb63d1a953c2e70fed4a862a48def0fbe1e643ad8a37946e0b340fc906aa53b32642de823121c20d048058c6098eb3f0463a528b80820f8a935c02509ae137421f8111242932a62218ca8a31f04bc2518ffe82db04bc9264007800e05b46a54f07908205440aa4aa9804a0f44884853d1e0d05b6003816d004a00d45548d0d04ba463c65b91a90fbe1f843ad876d00b6044c674814b146e01c28c7caa9000e343401a816d078637bc3ef87d70eb64bc46a685bd24d633a40ab918f1a8d49ae686825d249f00947e6cdef1d0f1f843b6811900b52aa6003816d1552092c6f0ccb71aff009490c4aa982da092c0b6800717562e9c9458ce90232009490a800717562e9c21f84431a8a35fc00384431a8a2eac5d3928b19d200d40b68d41253a03c40748ee71a8e11bc22e808f025e49cc0d281191126)) (q (ReplayFast.packedGroup 6 0x4b9c16482cf0716384487a40338066020c111806b004a125c8538035202e472c06f923b04be016c3b187670fc61f6c3fa83d1079e14f491e9281082a4be46bf8eeb1992144c22e83d7091615945304497892e01ec035803304be4be224bc03304be3272216c565248900ce0418223004a092c2168033006a405c078811900b61dac3b3875b0fb60f4429e928d20f6404c1fd808f003e06840d2904b1e2a3d62019c42d049600cc03d8fcc806710b403d8223092e0094125842d0232016c3b387db07a214f483d8083251a0f3c21f853f0ec61fcc3f1876b0f8e1d6c42385f10b162de45ba8c8d2552023c0978ea12016128c05f813d05c2071401983930fe20b9c51a8c931e4e40dc28f8c9a9f9b009408c805b0ece1f6c8f84ddb9f721a7c33681d6892f10b424b807b1931125e216807b049610b41118083004a046402d87670fb60f4429e876b0c264a343e3875b16f6326c9788c91253a09d4166839d07560ec43fb80e91c2206940eb82e10b9e0dca216c24b010601ac2168035202e03c45c58b8f20264bc41fd849719f12e3618b92d5059a126e1c7860a885b162c1258b8d1f9a17c4041806b004a0f0c14e8c65082e16fc9788cf91bb614f41e892890fae1b0435f862b0fc61e2441a8c89219610b424d4ddb80d62e3c5c5822324e603a407892c725aa373c6ed85b9059a00e40eb8e111f7149ce0358b8f1716013400a803703ae0b9c3fb92d524e60b32963c06b171e2e2c11180e901e2012496a8577059a0c5c939c38d1d413f360358d0100d6092c2de8b8d25e2319467c827f1d42402c09e834121ca371c1184b8d80d6020c2208cf69713088c8e54497811e3d149394083804a092c24b8fcd0496020c37dcd7f1965125e041824b00d6009497b40838df600d41258223004a475c78280f10106046402d87670fb60f3c6f7843f17322e5c79892f107e6463c68f40839e0a03c490290a700ce01ac2e6802507860a746808cdd25b22e2c5c78b8d171233dc2de8def20b2105494480830fae33ec35f86c70eee1f8c93f845d092e0f5c2b587ca8df71bec12580251f9a4b1c37dc24b00d6009497b86fb049601ac012930d1bde1f5c3f0876f0fc61db402d924f8222211c632922d19ee023c251810d0212105c01783db027a01b42b282751ff6181a37dc24b0df6493c96386fb849601ac01286fb25ef4c3497b8dee8df7092c111806b004a4c346f787d70fc2472c3b787e30eda016c0888c651a0233dc916841d005e0f6c04784a3021217d437d530d80d6337296ac28525a94b8616f92e0a61733f43088d00855f044415752ed8226016a2dbc68d0d1216da900d20524014b9e16c82dd03a54b561448316a58f01ec63852a985924bb40ea51d5a3aa01ca953c13d258d49d6086912b812a194a6f3d21d1bcd423e6ef869f0cde137a763d28d002a00f47634cdfa416337a840c2750c1505b6750900b211e05b27ddc2d925a93e5e088810c9ea71f6c7dd4d358fc61d8a698c03f0aed298634885b4946f1d0c7dc4a358d820e8c1b947c1842e47fa035c06b006a42ac51a806b02aa01ac13a8a35214e1f0453083b5049628d403590a7004a28dc8954a61804a42041e887df0eb634c4125861114c128d60358035146a01c469a8f75030e3d2a70dc3b51e9534d61118a350b9a015c7a84a35844601ac01a9213214e055c2e68283146a4b9c7ba8d35076a386c7cb8525090e06246e48e9f07f648e2243c6350c7e1a2c2434e1b8d1216b49468dc89a6b01ac51a80351eea1f0414192131a6a2f6c6e44d3585be0b6c91c84010296043a51ac7c1049609d411185cd00ae28d41da8f52946b16fc6948a351bdd34c693a8d3494c329846984a37804a386c1da92df07a21f7c3088a36a423409c85dc125217529866f787658f4e400a322c1270ec90f9601a9213214e108c9108fa324220f9414186451b911f063e0806b214e29820aad01125520fb407581548f834a9c03590a704464834125920b0f814c1e2a49288a54f01ac853824b00d6184c6c58d7f2543204466751b3806a484c83d8dc905063d2c0c38070a2574a8469350818a9215046984e6b9e8239ac7954d2f8a9215046974f2388361e22718c7dd0f06029a70dc6110c26366a639c67b20410fc61f88df10981110610c91ca81df00ec1f3406b80d60094077824b088215041e887e10eda31cc02d4441849603bc2208c8f9afe332a5bfc04308ce0fa25b9c0df014d03be5b9844100d6009412580ef0a820f443f0876d00b604445bf861d01df049c64780ed042e46ac0098039006e02e416c8f29179a03ba647cd9b0c2636625ecce831d492dce220806b004a2dcc12592df07a21f843b6805b17b231ce08f861d19a12f66012824b25be0f443f0876d2256016a5c1c12519a52dce0358441004a092c96f83d10fc21db402d811116e62dfe0928bd917b63634251911f25f646ca5b9c441004a092c96f83d10fc21db402d8b730c3a04445e68bcb21652dce30e8441004a092c96f83d10fbe28de3ad8799146d2aa601d804c946f28dc6914a618c2618746cc460181da067c1d782c31e463f1a220c24b088112663ef875b1e91110624c844100d6173402b8601191e4c2a300cd7f19a1126630084410446298407691cb009a004c00b92950c261262530c02514c22dca300cc730882173402b88471552) (q (ReplayFast.packedGroup 6 0x6a2545c03319fe3b4478280f1006a01d42138fa32402475c23783fb1d1e0ffc1fe83f300e20f940198025214e0a74166838d0776023c00f81a90fc21db4545805a83530f441e7853d087e179483d843d0da21b2c78a81a90ca52a2e0d0808f0e1e162c0888ffd021a2a2c2f283411f2a07740f7853d0b5a0f443ef875b16a247346714b51a0ba37a418e820506d21e9442a883d2082189c5a885f316a53b467d183e51bce386611183ec99bf337c6514de7806a335e859804c97bf0ff41f980250a7a177c1e8926b1bcd2ef622888189517056c70c4a8987fe0fcc0128057022204ec02d86d50ece3d4c2f24a218abe19ec33c90f887cb091c6ec8a2107ca429c76889ab25620af45468a890b2616345478a4d15152a2695882c1057a0f9401a8eab2426055c01980251512052c03981950222016c3b387db07a20f3c29e8f8f19ad2a2646f80eb1d1e11bc4218a89177a11745ef4a21848e2882657c0e9009d2a068018cae944348bc13a8dd92022009401a90a725ee07e415e82c1240e237c540817102ee288402d876b1d1e453c3ad8b9920062f5a97bd0a720223764917827524024aa60128d7f25514bae6808cdd0ecb1d947cd52c79b3a34943b292c6a45f091c91752dda1660152917c03500ea109c1fd80711f46376480890a71da207e410f820f1356435c747846f245e348c6938d1b1fba348296cc45d163d48be9048bcd1e29481e66e922f240d4b1e6928f9b1b2d4ac601a90aaa55348ec65991fd199d485e66680250226485a922d0030f4e438291fc4f508d547f602d91ad9b9a400a875c33d0a5a43aa71ac51b1b09275631f8e34936727544d984e713a543ae73a869f0cde135a859c03500e20b34842c0cd206f0cd407a49ff93fa164c4ff4c67824a04646334efd8896024405d4c6fa06e091c0088033235a00cc012908518de3bf49588d8898df03b42c58c6ea10b35fc6664bc7826a2f1a832d06502193d6628b91ee96e7085c77881db1d4a0b845b94209842a082418b4c8f80b612ae6e68f48802300442558247191d2e1618882ff01e9004685984ab255200445c2807b0fd6387466e8cf90486482a5c2c011255242cc25591c500f6337412192f88fd701ec6534011844642cc25580111c3a1fac6bf8237059e0ed402c82591a3e48fc6948f990d86145c84247eb804a1fac6638b8525d538761319232970b110c66347eb846e48cc8fe40118c0242cc8e292a9044612ac01283c3258e32cc5c281a30fd6016c3b387db07a214f409580108fd7102401283c30222128c00885530bbe137c22984350c9204348758e1c8023128c2049071248a004c04391cb009a3314079802f211e00442da87eb25fd2e168e28cb317022e149638223004a483c1648f590a7a15342a983d11e261f7c3f0875b0eda016c088911b25aa3d246674f598812483c2f382c9059e1b541d48f58a58f47148fe52a989564a563008c60a14342840f88316a46708642aa92332205493e17f9294a35b01ec67f50b3895618040198ccc8c03091c6bf44ab8c0212ac8298025048e42cc25591ad0a7a0f443ef879916ea07e410b906b1a4546b6940802525ba361a829c07b19f93d7e7af80ba8957180412391ad095601ec7a6d2f119f112ae11180ed009a004c79f81271e9a3f5c2554f4d9e7e049c7a69053021946b611186012166091c01292a90a7a15342a983d10fae1f843b787e30eda016c03d8111239646b467b8ea1027a4394927827f1a0146b68e2822301da1d84026844b0026005c01680b91f8e0b6418183af1f7a3d2c0ca841123594aa694090b2a52b0bf414d4c758cd61b72300d0b3048e180464a4c6f826a2dd410b821f011e3f1a300c60125f928d607080bf05be0c5a300c0250c024a0429e83d10fc21db402d811918c9180e189829a8c0310248e28223239603b43b08135009a10fc226844b0026005c01683cf01721f7c3eb82d90eb61f8c300854d252a3f1c2e18303075e483c8448fbd1e26194c7a585df0c061aec13a8341045a068c63a8c6e8c0304d40768223009a004c05c82d90ec2112c2268409238a41ec51a8fcb0c02132c2f251b5893a04d48da529d804a48ae092922b0d863aca940c40920163a841c9923ca4c7057418b5245821204340a6923d868e1fc42e385e4a3e3101426f50b3a06e00cc8f88d9697b303b45ec90b2a3e3088c019802524c6491403d91f1079e1f5c3f191cb179e2f4467f8d7d01da46ac09a90cb1d0648f2931c2230066009493183cf0fae01ec3f191cb19fe35f48659273a0fa3642931c03308863622922c2230066009403d91f1079e1f5c3f191cb179e2f4467f8d7d01da04d486590b3247b067c2908d90a3e3088c21f8761006633fa81bc033192d3fe636184c2971b269c5c64fcd811e3e2609380b89eb33e242f3829b1bbe07cc2da4b7987d60f8a5bac0ed00aa4bec0264a6181d21fda51ac04d1d060b3a3fac2750591190e321844e806700cc035802504961fd4853930b0232016c3b387db07a2150496f82172402323a3fac24b006600943fa811900b61d9c3ed83d10a8201ec64a47f5849600cc035802519fa2e2c5c7854107a21f7c3f0875b0eda016c088923b245a023c750900b06820e4c3fa821f108603a410b8fc68feb2e3c5c5849707da0f1c01d9263003d125e0288ff900a9122e19e80f48107) (ReplayFast.packedGroup 6 0x1bc0b0920519523aaa0d4d12108223e320b0c1ad00de0584111820f043e00d4909814b00e601c415e81a91f1e473c16f80930ce60c5c320855e82c301bc0b08ec883530ffc1fe83f3006a484c0a5810f1e02478435885e482c3108c01a91ff006a01bc0b082832155058603783fd206a0abc0b08b5520f609040d183d082c300d4909814b23b603cc0758dc913aa0b7c780406f82c201bc81a82af006a06a410b821f16b62d643d941a982c206a40378eb9206a0abc8eb8bdf18152a061e583f5080617ac8ee85e88353058481a82af0106305a054d035055e387460b406f815208dc540806f2402085c900820f043e00d41fd8e8f17220a1c91a807080df2a040548237044601bc1644161848202a60b080a91d720a1c01a8073206a481415781a924020fb410b90d71816068c5b441a99d720a1c13a9035055e088c8eb8bdf181600ac5b69003180a1eac29e87db20f606a41e7902b08862d925b6ceb9050e429c5b78b6d2055303e75c828716c62d7c8154c0b9d720a1c5ad8b5920553016015903f200506a620482231e0a03c48eb8eb9050e481401a90a720f640ac3278e8f1b6e100c2da8fe10bc902a60b081a900df00d41fd8e8f07fa0a0c143806f08223c145ef8a8b0c8206ac04780a9021110461fd8e8f042e087c11182bd172106a601a816107f63a3c21383ff07fa0fcc2089205206a0abc8538071183a088c7be8c0f1e0a475c16680df01e211bc047839d0c1a007c62381a1027a0f0c60581a90056306460a8c1b180a170422e881298170f0c3ee87930fbe1d6c3eb85c1239a1e241a0810d0222302c0bf85131881302e60584911811307601a807102c2481481a82af214e48041f681f9042e435c60e8c212412316a60ec42708de429c4d5821707da0abc61e8c1d182a3f7460d4c3d855e068c0af8b68981f00d4038842707fa0fec1f98161240a40d415790a704463c1416680df011e463c306900b025e4a0400f843f0daa0d0429e81a109ba14241e687dd181e1ff462a90d31879303e88e87de97fb1f6c1e94bf385c606ea0b0c08302c10f46171853d1bd10586157903507a200d48538a811d7201cc13a8bfd02c22fca5fec16117f930062218bfa97fb30045fe8419188130066078c0118a2411462a4bfd878649145fd8bfd034617047ab4bf3980a2fcc60c904518352a0615790350846109c66f43d187a2020e70e826320220fb40418fa287a340d41578c17206a0abc01a90a707a23ae4039827502c22a0466b87df0eb6400c6234cd780560f3c7cd844717fd2a0615790351bb20fac66f43d188460f440d1803507da335c54080931d112a06143840915020d1c8f0923c99af40d4157803500e2057c0ad8b6919ad337e72c8c0696d307e49698b6916d6210a66bc3ed25b90f461118cdf0946102481a82af214e335c13a806f07a214f491e810b150204440438c07203e2fe266bc0350446335a72ccbf91872341e6208cad8a26490a3d3d13d00a90f4601583d10f4e32b266fc035050e01c41c682cc995b068c8018de905c63002654ce1924192cce1718de887cb18ec72c42af855e0f947e98247055e088c01a921323b603cc0758ca3050627541a38ec9044600d401283fb07fa3a3c8d9853d07a21f843b68b33243d328e01a8071030e0b324cfc3b50a4a067a157c99f048e0abc0199217055e00cc6bf8cac9517475c816499fa40a0abc545828705060f9401983ed0446475c78280f1179e2f4418b4083842e2f7c9198083202d0abe12382af042e2a2c5ef901707ca098c91980838506020a157c2af151609d41f290a707da481495442af84460abc5458287050609d4853899f1946475c78280f113aa0d1c8054ca3a14e2a2c13a92a8933f009408c805b0ed61d9c3ad87db237a489a157c24707ca0abc4cf8e1897230fec7c791cf0ce6157c3208535250a0c5a326d1e322f2179a157ca8b055e098c5c8864d17bf098c9739017050e0a0c90091d701e2155483d83168c9b015c90e813b08a219325c8c2af238a405c545828307ca098c041c3ed2442210406680828c9b19344e842af9dce0aba5a8d15309f90abe8538a8b055e09d49758cfc855f2a2c15791d71e0a03c4143828313aa00d41a3808f20162a045a887b325e22e4a5a8d2f117212a061fe806f021d19362238ca8855f00d43268073055e0b3c842804c855f00d43268073214e2a2c13a8a8108120a1c15f8f05019a03d4251830305f60cf4157852d16a249ac1e584030bbe3eb2157c409004a1b543a6870d0c9218dc32385c708a63eb415784de96a3102420385db24d52a262d6874c8c9b429c5458275050e0a0c1f2803519460ff41f9827515020fac01282bf151214b4026926b17be43ac36b85b50b12193422984d90222016c3b587670eb61f6c1e7844716a12a06012921d19be016c3b587670eb61f6c6838f991501328e0128f8f0a7a0f443ef87e10eb61db402d811f16a32a046514a8987fe0ff41f98a890daa179426f85530b5a114c956874c9517091c5a88a8b202e037c01a8075084e0fcc7d18033004a35fc6668cff1afa3644289845d1c0e10fc978816d1b112d4601a8a8b00ea0ffc1f98fa307ca3df41f64a8b9f460f9470c8ed100ae2a2c7a88f0501e200d403a84271f4648048eb846f07f63a3c1ff83fd07e601c401282cd071a0eec047801f1d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x10a42e186089a6704c46714d2f878e0b7416f8f609a5b18f4328844e9a570fdc0874d1d825a42c2671c4a323f5337e183830505ba0b7c01a801f07f60a4c75c4cd781760cbc05f4caf848e4842654c4091f921b5c2f34ca38aa63ef20afc11d02bd160e2b2859723360fa229bc5370b05315633d86528a1f36342878d9498a32d646f984c29643154c5904c3d9356449c2b181d4983b09047b24c1b868e043260cce31079d305619792ae981f3fec2834bfd97fa1d9a5dfc75b20952dbe36a85e696b70d040874b55865207fa0b2c12302bf1b242614083a04e201425f406f981e30540378b6f02ca405c01a8b5a80df057c5aa816500de30640418d6296ab057c60c8b55177d30660b2806f175a30c480983f31c012d560b2806f16aa30c20afc15f02ca40440378d59240a0fac0418b9f9ac20a1e3088d6282bf057c0378035173d057e0378cf1048e01bc28981650b822eb410b8035050e01d403883fb027a057c60c8c1b197a2a2c0478f44983700849764c198b82117420a876b0ec61d6c3f187f31f820f5c27880090bf208ba143c06f175a09d41438cbd0042044c02d876b1dea1d8a0b2c165182b01bc5d74c0fa14e01bc6b24165a14e01bc0b28d64980b04847a090c50ed105960b28b6f80de2eb2599c14b00e60ff408747e7882a1b9c288845d09e105965998165025a0a1c7ad4165966605943f38b33240a01bc6ac416582ca481401a9213241a3cb4421821f1f4242720b2c42702ca416417e902a96b3008c7f147e796de01bc68a803516660a1c03a83fb011e007c03881a1084e04f403780230b82090c6af87e7045e1d6c3b5805b023233c23f3c5c1082a0f14678851308ba204c6ae900b068247343d587ad0fce20541eb85f909e10a1e902803505060a1c545822310860fb46574b3396662d640a5884107da3012605c2e315a9301601a92131e052f7e2e081a3237d2cce5ef8b33206a01bc6b14bdf96b22efe308806f1ac12cce0378bbf182609045994bbf80de34541218b3380de34540378b33186233c465e8113177e3e8c13a91fc977f01bc6188cf1197a2d645998d59177e2f7a5f0c59b036d2f7e037803500ea109c6af811300de358402d87630fc63f7a5dfc06f1ac2356401a827520061eac3f38fcf08ba2e7e7758d5e973b09141258c12972323640d988e696b300d41118b59009a2e449098dc9050644e204ec027022a02725c8cb59006a088c026913d17210276171809c973703442374b9180de345465e82e31dce32f46788d5f0a263b4c29484511aba11145654b6f80de30c25b4c1a323992d6601a822316b2013401a921316d237225acc06f186201bc5998035044601bc6788d15197a090c08980e300b61dac3b4875b0f26400c13a807500e20b34213813d073a3adc6af4b33855e2fdc0138c12855f008c0108cb08153047c1718dc500b501be054806f055e10460968f76855f0abc5af8b63015201bc80983fb202e03c40748035204901be054920500de429c2088e0b16b22ccc5b78b9119c634cc5cf8b9d1a3a34ac2df8b9b043e416492a8d2c972300ac5b78b3300de429c5cd81f9172234bc6f787df0f3209148354b91a58636a25acd20d02663d6c15e805c966710445c88b3316b218446914b9ba40202a25accb59173618445e64b9b9bde1f5c0548e0b0786480410f90591736409c3088d8e973718446c34b33972202a4208806f006a088c5df8b331c16194431e864b1d1e2e6c22786c908861b844af4bbf844601bc5df8b338c822cca5dfcb9116b300d474783fb16b12cce05482231e0a03c48eb8b3308212e460378d2516de02a490290a7240226ac10f806f0782104470583c3006a2e445e88d891b2e41647cd92771b212e465f08bbf1d1e15142b3897696df02a4111841100de2e445b786418d1a18d432086890ac216d25c8ce0b05b2194431e844f1de52dbe05482231e0a03c48eb8b33806a3cc41f990508823429c1578c47082202a49069205006a3864755441180de0abc0b080a9240a0abc1118f0523ae037c0788c1716c62d7c61c8c0f180e00ac82c83f307fa3104289845d1c0e10fc2218c3f025e3ffa054c411166602a25b6c1811d3d02a605482af214e311a5add21316da3722208c4110152429c69340a9815242fc0548b5b202e00d490982af16da2d8c5af8dc896db085c80b8b698506328a5adc411055e305a054c41101522ccc66e8cb31dce3b4c9144b339c020fcc74f82611eee405c066821716652d561118035009a3ddc700826107e63a7c0668b339b760b3a208cb55217e10448538b5b0a92333c0d1824516652d6e208806f214e3672208c41116b52d96213816496b72d6c5b28275035a01bc8538241258d2d9601a8fa300e20fb476f4b5b84462d6c9628de696b72d5411191cb00de0f0c6668d7d082a170487087d71dce3b4c3c48d91092236225aac2af214e2d546234b59a58a3ae25aacb5b16b20abc5aa4b5b81520abc5ac93050c2631225acc06f055e31125aac611188510466f787df0eb616f42a4802b034609141e8d0ad1bd206a61aa9288815300d4775806f055e02a40b0cc4302ab184462240a9855e301c6208bf919be144c21183eb21aa4a2a037c2af006a40d4037921302c202a48d5920d16b62d6410f820f035102a6054816100de40d41578155182d02a60548161806a) (ReplayFast.packedGroup 6 0x1bbe29c919c83cb44f419791e322be02ac16c8e290c6a18e437781e5050613d24a2ca1b0b22272a471c8e306b20dac4df859d13e5238e4718357139a167450f48e395ea164452247b3a0ca041a141c1ef05051bbe185884309ea007400b83c70b1607cc90b85808d7323442cd8978820b0cbc1c48105246638a227aca6714d629a45a6428383ea46720f4c11d04b61b24754410587120cbc16c83470c7e3c9c141832f07120d1c4ea9139076e2d9c50481010c6e0bc48c582d90c7e082435c86471ff61fc408281e9231246740fb83fb07ea137c3059213065e0edc1fa83fb05e20b6410490f52312182c2c08f7d11c61bbc0ea85a309ea01bc0b444f58e96138c27a8b9324861ecc32b8b5108ea25123d9c36b11d51bbe3a583fb05b2082419781d10f6605a427184f51726490c377895d130e25e448184b90bee173c6d246ef8cae2d4423a88c712c21bbc47c4b5192d623ec46486ef86521bba471c3b70412169c24b4283865e0e241a389d50c6e0bc489c83b70d723fec3f88b671412041487a81e923120afc0f882831eee46740b483fb07ea17ac26f8b510e9213d45c988e32487257c91ac96908ea2612471d23511c60dac47048e388ea0dac471523592ba23ac25c85d300b2313a5c9c893112211d444d4b67a46639f25abcb9316ae04745b34b93824a04645c95139830e0634504d2350712385c1fe840107ee44e24dbc389068d26d64da89b7141213b450949b789d2139c50549b5936e26d427289bca47b00fc1418070a46b0cbc1c482f1246718dc1a350e39a6e438c618522f9a6e48a630a8d64a43f00fc038521783ee21442bf91fea427162c2c0521187ba11b2906c6c90246112450346e3865e0bc433d917283d3069437141e583d20792903d19f1f863f0258fc3d50ace11742c38b9b163d41a6076912c9e2f01547b38f1720d148162e58406a403395c84851fd8d3637ec33585e4a29310a401a8e97009e014460680cf22912dd610b8b74a3b7072c7f841e583ca007a8ebc535003d1c1632c85990d291bbe2fb8717070a1a5442e86ee8d671acc382425d8a920972813c3c3204d0a660f382989bdb10a46f651cd866e423a8dfc5490a8635a28dbd0cb1f0637ba6e3d0e51b8e08b2819c5c1206546ce5698349160946be27a9028905316fc0d185d5105208ca87dc44321f6130a754cdef231e1f741f78ea8a31f00ac98350c58c6e463a534c59514d13386862869494cf167c2c9859914cd336e66d8ce10a8a33d28cdc58d22f9336e2a0854319b5463e32385608b5316a4733517d8be618c28a7c631228717c46db43e19cbe007c1f080db08dd45062fb859f218a3e22412c5f70c631bac315883910c515b62fa862b106e2094427856d0c621a5229cc1ef0a7206aa89cc347011e12b48035121a36e179288ec4912092494a875c13d235d435e1c683b8a1ab3f0c86050d3848a3d2212ec25d17f936fe1478dbe886b10d4219810ca19f209441b50c5967e18aa859c1df054a08127f8c32d22f13f460f38ff09c4f0e340c5816895670d9c1ac8ab2985b30b47134abd86960d8c1ae8abc9a6310247e8420d841a34c22bbc20d0aed04fe0c19298806304fc01850858a424212855c239228514ee2a8853aa073023c81c431f8cd20c7a157c025055d429e01b927aa13b098c881500f865245f206ac0d5201d40f6202903ca137023c81c80b489df104c2775085893a426a607d0bd029e04a425483f3181e428a834c0551ece3f1c0e580b8a0b300ec8345049878a49fa81fc21d2395328e7078eb68af71534651453b834e15ec29d502d8daa48947e8502b82663dda812c2670bd1405e1ff85e4a02704945ac501184a64bc2270c3f707e643942708c8896232c4c588847916313ffe00980509a5b303414946438c8634b40444c01888e30027fec38b072e06725a9c73116a52c2e38b871f0e262c2a5a9c72b16a53fc61cb91de9fc70c24328846a9fc30b04199929e97fb00945fe805a89df117428591bd219e13ba7efcfc10fd246ba7e8c6d51fa13f760a790cc9e3b148c78e4fd388123fc27e7c1ef0a7216127dec23925753e8603780109ef7106c22e8f7b19113e262cf90409ee70cdc33687490d3d0c7e18f809905c9157634285310ab939b612982591a1502d6228808f1e76190c6968e031e4e39b405a80e9062e02240d281d7003e19e475d4e6d88a2023c60dce031fae113c2198c1a8c8718d43214b4b9cda3dcc581871f16953dce38e8735161939b6398872f0e2e2c1a067c0cd019e01ca29dc5c50a75341639b860499a712747b98e6d0fa9303603a839700e5044e0898d051819044e7c48c4d0226334a7c4c11702362ffa7b0cff700a53d6e337869e94670aec1568a329eaf090c0d18025002215140544f5387f601d27a2ce0b02663d127a8c2d905be03b47c44f458c7a194416c82df089e02fa74fc4a905b60b7c74f4ec1884a3b02798c263043215540ed4f2d83f64ae277ac40d1c250b7616e82df078e4502671c12b19c53b7e2e1840921113b4607692e09d730b7416c855520913ade03780069d3f053c0874b3385b60b7c5994e898bbe1582743c797036d39666f487df0eb639621e8cdef0fbe1d6c1228549005616fc0d183d09cb30d548564de784c2379a70cc1a317e7009c5f94e0784c6379e10b92e69bb310247f34dc58516)) (q (ReplayFast.packedGroup 6 0x12cc4a2c2a518fd163e2c78945142d163e50a89c70b1e272250ac5970b3a2852535c3fb227d29a62aa85b494cf17dc84f4a1188fe270a4fdc9fb140d198632d8661143d28362cf918293f7287c23f8a10937726ec03489dc8ddf27ec1c68105065e1bbc2028a0c8ddf27ec1c68105065e1bbc1fb8a0d94ce042a4f9cd49139f325403f8cfc8ddf0cbc53386ee936b283c506859d13891bbe08289fb071a0cbc8c682f10cf639444da80470bca017c13786ef0096273a4dac9fb071a04141978111136a064c8c680f491c7238c4f94a39881a17924dac11113f60e34082918d136a28e251fca69187d26d64fd838d136a011c08283ad01da044451f805f07ee042a51fc111182a4624083810b2146004c1fe8fb314fa049451f8a6b02462f92535c12317ee300c221851714d529f65348bfb189630a46298c3317da111c2888a6b84ee2ab2534ca6900fa047c65c4a69823e318a51fc12317e928be65c811f1851286e1f983f70a0527ee1978047076e3eec31a8a56936b011c082832f07160edc7dd8187031a18d48c682f0895b0a448008292892f0e2c0f88fba808b0114210900887bf107c1f440ab88163802023c497020a011c02580ab1cfa02c433d913d04c238041ef8fb71a5502ae02f8f7707ee205c89e4047820a011c05580b1231a061c0378a1a808f0cbc02380f48227414c621407780de2fbc7d08c86808f0cbc178867b0ce218dc31d86351ca244f4023810505b2064c1d48187031a0ed4923820921461c243778db1046e26d44fd8da318ae33549058d70808f011c082832f05b2044403b84ad14d228fc89e82f107be28bc08986350cf60ea410486ee947f044408280ab231a402c086818707ee28fa534c07702220172517c32f14d11bbe8c681071f6e44f2371c1a503a912b61118111092e041419784ad0cf6478c0e485ad0aaa0bc4377863f0d1628bc53586e10e961b8a535c32f044612b48f181c90cf60bc43778a2f0156044424b918914a201248024a5187ea100426c4a2f861e044424b91890326012487a8f77233a1d1c5ab83f50802137a377c32f044612b433d82f1015601dc0888105065e0b64164838b145d12b603b82d920f612b42da915f03aa3ee40d28e10895b294403bc105008e0afc25681870222491c085918d07fa0fdc03b805f0dde07960f28123187d07960f28bfa8ddf004437744ad8222041419784ad07ee043405580f4895b12b40889189249a28fe19780f50222041419782d90156017c53e8b57145f28bc7dd44ad82220414197867722f2394413180ab2016043425686e0945f46340868187145e286a4f8c3f923e127464e889f106b2281a24bca6b227a02c451f8635020a0b6437183ab1086125a535cdcf065e28fc31a82eb01ea0ea401c8fba94d330540c980f4947f28fc1978a5781da0bc2528ca3105912906344868b0e9528fe51f8a40948b15542dc4a41820a39f487a832f14fa0bc2360c6c30d8235aa4fdc9fb0e521c4c50949fb943e1cbc50849f993f2280425989fa947f0cbc7148217065e39f47148047147e16dc5ca806f1eee2df403d8b6a947f0cbc16c83ab092e0bc2023c58b22c2011a517c3fd2445273e50089ef06b2273a50dc38d0f6528260fa803b0b0926fe26f852e8dc718348c643df865e0bc431a82d90c1a38440d286e2808f0f7c4df8a09008e286c16481d1065e13d40e28a51145e07d4520919d147e0bc2520c59f119928fe02382eb0c7626fc5048a1b0592074452884f5231228e40c992110b3e295a517c68d008e162c1978fbb0752012407a80ab25c646741e38584943728244df8105057e28c427a867b1cfa167c2c989c9145e0d5c5204a09937e282451884f50cf639f450d4a3187161a340f98fba9437282415f89bf0b16041419782d9147e286c54e85951461286e522859514360d5c5794a4593960d5c5214a3f8d1a4b546fe4a0987be011c082832f141228fc522867b05e202ac534892d200a01245704a69865e041402383df141228fc522867b05e202ac53488eb14d6401253ec38d231929ae0248a8e94d32824114835713b928fe4df83df008e07140e88979142e294451f83df020a2bc4728835b169d299e0c69174948b2bc45588229153526fe10b804687bf011c10b83de91c716342cc8b2c87bf238c02389bf038a1ae41ef8a3f8092467235cc53d0b321ae21efc3df14730cbc07a4a23990a27fe03d8cf0937f011c29e81d5034a04144df860d13fe28260588dba93ff14f47db8106937f14f416c8e110d1a13d2471c53d14a10f7e0c68187020a0f7c1fe810a87bf011c29e84f507521a347dd81f30592098c0fa8187247a06945289189031a3ddc1da81930b160cbc076921705e2394460a86370c721c1c2c083dd218e0f7c4da88e31ae2369c6d1920d19a9238e30b8d9287bf0f7c63786ef824a047c65f43df83ca313c2a08c3283cb048c5fc4047865e38a431c8635227a02c48bd915f23c6162c08281e51f760e341c583a90dde08dc02383df11c626fc5778357142926fe4df8597147e08a451c49bf95e208a45584047865e38a431c913d0162457c8f1858b008e193402589bf13e72cac2c98b28937f336c2c689ff02de288a377c32f22be478c4df82c3009629f2023c0470b0a0f1c37749bfa27a0cbc714863922be478c2c584f507bf16141e38a5107be) (q (ReplayFast.packedGroup 6 0x1a46324bef81ea0c341dd4bed87122df25e4c0d9247d2e5e2c68b4e972b177c78d4b9389aa2922154c2a906f20e9a5c0c33305860ee25bec18d1d692dae19982c3076d2da619583b696cf0e2c15f83b696af072c7144b51864e0e9c7258704969f17d48c390cf0c552d360f08204968f010c1f44b459c12267259ec32b0771039e0738046967318140f9860a965b3f3c2c283cb003d2cae1bc81df06463fd2594c5c30c092c9e28d8ff8964b35ac8df8d16963b1b2c2f24ad784ee34ea40ec02b15ad15b62b684b38966207460f4b1b8af637b2589c1e714852c3e6988b2120e105460a891a295ef0c0417e816895eb03341cd8dc08baf175c2ee84068af7127c1fe857a95e70cac19981d695e30e241c6810e95df19d42274aeba34a014a574c6cb0da23aea573c45712652b9620183f50bd52b863568ea295af15148354ab1816244f2556c38d02d12a96248841920fd2a7622483c3097a201440487890fb616ec7c58f2a8f7b085c3de8dd300aa074c33d8e7c953700ec1f58052951f1cfc3834a87880a3fb480c40cb819603d253ec5c30a523b04297403d80ea00f416492370411133e15c82bb1381131e26784c694bb0cdc34e4a57872e3dc2521c39724f928fe33791a4947b19c48b140db81b62c7251dc2c30779080e33381b321ee080a218c431150d28c63598e530bd528be29e8b72944f09045b444bb87de142c22184ba9447288c01c8037256d288e02780510426372250fc5e504c6157a50cc4cb089d28560d185490b7e37bc72c918e942309fc121876493b709fc93c465184864822327cbad0ca22f3c5d3903516be381c5cb82430346193c31e830705f6276c5e5855f0d42151482e81f909ea34bc2c249db80de1ece2c580108ca3173450a8ba700de193c31e8e9f14222d7c6f38561172e15242e6864b0c7a0c14328830905b60b7c69987b317861b8409686c9170211544ed4a11974e3a7c0378a10942b28545d3806f1432287c5af8bad172e090c51185450021288e5118b8113a23b44088843f17f9288e7358ce31785287e5d6864b174e18f481a8e9b0dc2193c50c8561179e3d1416c8b81172e2f0c17185490d922b5a50ecf83219528665d38e071bce2f3c5d38bad00d62d7a50aca15142f34bc5dc4a1597162f245d68a17142a050c328830907aa11c45d3806f060a05a4327863d16be379c81a845d0ac22e5c5e78549144d285e03d8a15974e01bc5bb4a11971601ec5bb49fb89223dea136c5cd04d927e65858b53161d27760c5807293b7112459c49d78f4a21548c149d185b20b7c6f549cd96be02045c549cb964a3adc5d649c98a3633c24e3c6090e0d12de25b8b628fd72fe43f58c60938b1aec75d49bb87ea17ac2b049b5871e1c222c7c0291e56112471844b78b1e2e3a25ac9f9096e12e425a8b26896f2c6c25b8b12928b0e341c592cc8f7b085c14146ef8362348a371c007134119866088c6b00f63362082cc3f020a33e22c7c081175515be0088a228adb08fc61644b3847a30b21c0c20b0dc50c4e189807d010231a2189cced00f63202141cef100a104160408d44808f0cbc02386ef06160edc08280ed041644f2082c32f008e1bbc18583b7136a0cbc02386ef06160edc4a2832f008e1bbc18583b7031a064c8c484db020a12cc141831315da11fc57b431386260cbc02386ef06160edc0c681870326041425c838115d624b4521856d054a2a940f881ed233a0bc4239863b15d2497c6d8438186260cbc02386ef06160edc0c98105070211fc51e438189720cbc02386ef06160edc0c68187020a0ae42b6428386260d6c16984b3065e011c377830b07721c3c1db8187032607742c78b4914ca25cc51586810cb60ca41c0866105062d1c2cb91831096214c41087bd0f46031c5a0856f1c5206b4101456f8c7619ec2368b4507aa15ba330c329065e44f417881ad0cf62d142ce918510a61e8c101458f862612cc023832f0dde0c2c1db80ed020a011c19786ef06160edc0c3818d0326462426d84b5020e042c00983fd07ee01cc02f8a3e8adb46340858a2f07ee017a259c313065e011c377830b07721c3c1db818d030e0774082918909662cf45738a5d06520d5c549904f167216748c288530f460ae40ff81ad231a44f2259c32f008e1bbc18583b7031a064c8c484db06260414259835b15c912ce1898047020a462425984b70ad912ce1ad8a3a86270cbc02386ef06160ee438783b7031a04148c4858f13760c4c35e84b3140a270c32b918310a620e415c862d13a2173c8278a0289670cbc02386ef06160edc0c6819323120c4c35e84db1376163c1dc870f0cc212cc0ee8a0f138a283415c83291c9912ce259847f139615b615c8d44862726ec2c7832f008e1bbc18583b7031a064c18991890ada27248bc8e51034a271c8ce849713ae276423f89dc939346244fd456d865e0c2c1db818d032646242b689fb031a064c7288283138f224444a847f113515b6197830b076e0ee4387818d03ba26d450f89cd143a0ca4152856c93770cbc02386ef06160edc4a2c67114ad163e2c59161138e0cbc02386ef06160edc0c68187032646242c78a31243e25144dac0ed1ca125164da84db1376251450849c7865e011c377830b076e19ec52b49b9912e007a4a2c59d1432276c4dc8a03096601a44a249bb940a287c4ee89bb1396) (ReplayFast.packedGroup 6 0x3dc250fc33f045a3e7c0dc8bb1078e0fec20189a7142a10041fa83cb002e006c2f48fad1f52179411b82651ad245e469186bd186a484c5ac876b0ed21f1c6f8925d1d660b8c6b78cc1143e161418587f11dd6043c0a78dbb190d287e50a840307f6395c30486050fe20afc5f791670e031cbc49f433f845a3e7c0dc8bb107f6100c4d38a1507ea0f2c1e382ff0b0a18243028a1f1f923a2c78586770bd23ea415f82bd1a460cfc38082e301e233027e4c40307ea17ac15f9222943f100c1fa83cb1d761aac50f85ea9f3f100c1fa91fc9f2f0fd41e583c923da157c7e4469d88060fd472d869d0cda1792797c2fb0c7a1a720dcc3fb080606e42b286091e5e18147fd85950b26234449682bd1cc223ac1a5893e837306e40378c8483730f1c116829d0c9e35641fd8403134e105c0178f9703723a2c6f541b987ea100c1e38d590bd23ea411b82651a2a30c40d18023242606e45ac4f97942a08b414e864f08060fd41e583fb078e17ac2f29223240a37ac2c2838f05fe3dc684f83ba9d17100c1fa83cb07f63c2c3558e48845b2ebc1168cc3a06a30c2633c5a300a12fbe200801b0d563fec7bc9167017a02fc49c818f2479272650a8e4122be1aac91b4701942a494c485422d88060fd47be8d15053a193c20183f507960fec11687011e1601bc4e4876b16b227fc63349c9942a08b41fd83f5053a193c1e584030e023c2c4e482591efa1f1c5f7915f0cd63aec3588f9724ba459c297917712712fbe1118a15045a0fec1fa829d0c9e0f2c20187011e16272435e825915d6177c909852f12e225b4465873121dd2bae20183f5079217a492686ab1cc927264e48d5c8e0308b414e864f08060fd41e485e50aa639943808a15002e088c5f792230b5a2baa5f7c223002e013419a8bee8e03285420083c9002e0fec1e3822319860dc42969223009a43cc87a860d0e02141a6b6c01707f60afc03a4cc38b5a3a2c34f43718c9225c43918972845b0a74327840307ea10041e4801700360dc42f28e65045a088c0268a27021932fe44e87231135289e200801b0302043a324c7290e5e26121b7c9470e52253a116c22d0222049408f836f1ee232fa1b7cf710c9108b611687c70ed62d62116ca151ff648fc1a0825906de0db4361822d144e04ac3244a27942a3fec91f840107ea04d426e91a3239a4872116c2590046100c1fd805b03461dac3ad8a27045a42046b6437184b2008c1fd921300b61dac3e3875b0d7a100400d8f9f06823fec3f88371144e0e44868812705c6418c6614f9f853a193c7cf5167942a0d2438f87311262459c496525d8d7a28541b992538e3e1cc448e916712313e7e2008017003643440878dfd029a06047cf525192261c8448e524d91de1c5c475451b8a3624e291bd237248b1c7c3988986a4871c5c483523f8e3e1cac4c4523d9b86464a91bc9430e2e24fa911d22312821c8c49f52238e621cac4c2521f8e6225c27cbc40100363e5a90ed21d0e461cac44d8191127d487644e898503221cc44a052138802006c08890d0a42345f44744ea79ff63a9a601c333180547c62c583cb2422233c2cd859f12ee47c44bf52118796164c2ca858d11a247c446652098b261654468520588060fec304897f057a167c46751f18cda34aa8ebc1eb0b1141be33b81d6942b28548378c491a06020403d8d4f00de326a50ad1d71b3e359c1fa8061046e47c47008a151a5147c68eb906f1a06359c6a7800700fe326a8ebd06f1a06359c1fa8017206a353c03f8c9b20a23b4c7758cd11b1a41146ca51bfa06a0ef21a9c91f111e3dac1a991db1215468e200801b111e0da48688940a31b0b8c0de51758cfa0bca8b1c90b06aa247a8a3c4cd0166114289fc8cd0b3e25e289cd0f711ba0d4448550f786960d2446c50eda1da236c1b3892ea1db0d441aa88eca0df41bc6b3509f87f6100c4d383cb002e0f1c8ff8dad1cce427a867c3291895427e30482bd150141be8678cd1078e005c837858b257d41be84f8c4920de3e846a750cfa13e18046244649880218dc324509f82d60fd402b909ea0df05ac1fa906f1892427e66d805ea0df0fec03e8ec9193541ae03e8c9aa0cb0fd485e505d9b3618646d05053869224ba804c9571fda2572800c017228d3fb61e483c7090a11e443890f312a53ece339855a9f1711d424188729ee3005c79b801b01da46ac7e34f6b911e247c1ad89409e8b109c25392049e37091492e4d71838a007a0d5c01f1ae240140d54b79807600dc23649eb80762de24f4c9e90e4627aa778c11f16b137662518dd89d5314847114649881219243678f6a9d470b7c8764e9f81824b3c05c4e598aaa310a725c6ff20c50b7e16f8095222538c617f82f1222d37f60a4925097e32fc408c811d022a2fea6f5cb391c7a18126f3c74514b92a7e2238cc6952b2a7c54c8717152936ee03d8cf29b4f34fc645c27719152a7e38e872f153d369618585851cad368e2b18f9303ad35c61e591d69a67457c05e4d2b8abe098c2ad4ced81a2484266dcd0302523122589c33916253356355866b0e6e1b6a640c385055a2092604c3210e092fc690e8bf102463022634c6b10dc1315e1258cfe98a724143938902989f086c02a8dd3065e074a625d28f040d30b601b92908f8741bc3e14c29866a0e2c521831701a2141a601c38b05820efa5fec17317eb)))) (q (q (ReplayFast.packedGroup 6 0x88461ac0170099304e20183fb09370e2c24d4bb19ac6184c6b24ba38b9e239a5d0c3f500bd2e462b78c3095e313e471d4aeb986e090c68c4ad780f2286450a4a6ba1ea013250ccd630c3a35824eec249225d1ae635c913e93930634026436f802e0fec4ee433f8316042217ac97d0e2e25e2103c9190e2e2472100c017078e47fa0c2c5ad00a501e60c282b900f1061620183f506de06142f241b9840e0bd4100418586de06e45d18ba1030a01e40fc8a1508060fd41e5801d07f63c2c19f893b1392342c0eb8e410d563ee491b49c9835a06cc4e4890a8e132e440d781b112290cfe0dc8ba117460ef41fd83f50796100c785836f142a29ac00e833706562bcc19f8d0a86df06e45d18ba11b7634ec50a85551a160dbc2ef824115d616b446f436f942a06146dd81b91a760ad450c870906dd28660dc8dbb1a7628542d683710e1301e40fc81b9077a005c0c9804c856b24cc2d69222830b36ec0dc8a15073a061415a8d3b0e12488c39585ad129d1c260c2840307ea17921a9d15f12350cee38489850e6625ca15ac2b500f106166dd81b9142a06141d08d3a830b06e450a8353030a0b6433b833b1d761aac922433b87422e8a0c2c1b9142a061403c81f906760d4c0dc8a1508060fd41e583fb17620e845d18d0b1e160cfe69c83c90a2e0cfc57783c900360f1c05e80bf21e6063c4b8900910d311d44b1433f9a72114419f8cb486a701e40fc81b9142a100c1fa83cb07920fec00d86890cd6377c7dc8e7505f60cec785844f017a0e8469c8cb51a160cfe22282e3121d0cee00e855503ad06161d08ba080f30d4c03c8a191bbe3ee417d833b11820cfc1a488c280f328641a9818500f2285420183f507960f1c56b88691b7217a42da8fab23b61cc4572c92d06922462434ca1510d248da56bc869142a48dc1a9807907921a2c3558bad1cc9286643488c506a6285450c8e63246d28664348353118a061450a839921222864731893e94330f24397893909e624dc23a89350e2b19d450c435390d201e450a8353143e488a2fcc9870e2a26121a9c86915e228520c2c869142a06144628ad7142a06e44348185118a0d4c34488bf0cd61c7c15588d5174230d21a9c8c50e62234219fc68908060fd41e583fb0d623c2c63a418590d201e40dc8a15030a32c450f833f0bf20d4a50fc40307ea16bc2f243539b4e09fc13c8c7a830b2854434818505b63fec3f886b1061e3aec3359236830b35bc50a81b900f221a450f83f515ca01847f881b9142a0d4c5d883a11a161cd41fa805f1c2606146098cb486a7242c47a8353055a342c171812d1969398e19d8dde977b0aec47a4ae5803610040874a1f84d2287c5de8ae511ba23ac7f8871b11de3fec89c88da9adf087403c4bb187420e8c672486980f206e4201840107ea0f24434833317620ee41878305071e0e2435d8e650bc932c620183f507f618242d285e4976321a4199807903722ec41dc4bbd88060fd42d785e897630874182830f142a06e41c783bd07f62ec41e583c708060fd4785830d079209a402f8e1322ee11b4737818d1779304e17189129763100c1fa85e90aaa16bc92683f5182521a65d888d510d22854643c717176745dc4684bb1976206e473b4bb1802e3be2434ca1511a6100c1fa85e50e461ca44688f73119501e650a807910d22ec419b8333190e234a5d8ca15244632c4578c8c515af1cac469486980f22b5c6dd81b91a762ec45d98a1508060fd41e583fb00363c2c1d0861b1aea18143558e411ef221a4462890b126a0ce4578886e90d3006c19983351182231c4348af1817a398a396c72512711c26393872d12e101e603c8a151b7606e469d8bb117660e841fd83f50796100c7858e5b15e224fc30d92370e5e35d435589391b4a1c247bc84f3126a322e23a893695e306e4535c40100362bc41dc469d8712043a03ccad71b7606e469d8a1508060fd434e85eb0bca488c535830b1ade01e2535c1b9077117e600b8f5280f3233c00b83fb07160e3c1c688bf11aa29ac03c85f91915321e39188d095af0f2c1e38e670b0a07cc45f8dbb0372005c1fd8ad700ea321a706c2ff1c193dc61e583c7127a399c4624eeb87960f1c4bb8e6711993a2e27984689cdb25fc2cc89769b4b100c1e583fb078e36926ddca150372188c69b4d6f839a089a658c33b0d39314e3458c358d563aea611c0991961304e0308a1f9cda308c1268c12867f314c47a422d8cda157a0dcc29d045a06e432783c70796160450a840307ea0fec6b7833f0bd23eb42f2826304ca287c61a858d23e2164c71b8978986b08dc6ba8d231ad230d409285f5235a2d6250fc40307ea0a7411681b90c9e0cfc2f485e507960f1c2c089771ac247c42cc8e3712fd0cfe20183f5142a08b40dc833f0bd62a046b783c922263a2c50f4d6f9766185c5db4a1f845a28540dc833f1502287c00e883f198338fc0e94a1f88060fd450a822d03720cfc2f586b1078e0f2c2c084010036493491b8bef143e261c498872f0b2625d46ba835706a217d444f891d021e241c1cb9096943f1c5c50f892d058208a44814bef92fe1c5c4c14a1f8e2e17cc46885951ae90cfe1e383cb0b0234ac2ef866d24463f241618d6d067e47c46ba827f190d0cfe4818723120906e61168a1508060fec1e389a71f3e06e45d8833f143e37ac7459223071e) (ReplayFast.packedGroup 6 0xc8c15b81e1123614c40d981ff0a9636ec3ce41858792006c51f866f1eb60614198833e830b0f242668d32813319f422a4079942a01e40c2923f030a01e404c8a1512860ad6389894085631ccc5fa418598f60ac43358689030a044420083f50036423c17d8ee91d7501e615a82b1030a044400d8079017e28fc05c40798132192c2fc8941056206140888079142a114c360464b85620614088807908020fd433586ab18a61b6417d908e8bf3192c2fc445388020fd41e484df0cde114a325c365030917e60c282b506be246a19dc72b0e6a25ca15acfb90563006c0c28111080204340c28111013201e450a801b0676136432585f90d62088463c80bf056a0ac2325ca1501320cec26c8185022201e400d893f12861c444a086b1044231e448580bf176113663258f088677026450a83cb079238ac39384d9067624fc396894089b30614088807908020fd433a84d90dbd1c9e0c281110e37100400d810d15e204222fcc5f90e4e1c6c4c44bf78cea0f242274bb197621b7a5dac47510de454c49b4bb1942a01e404c8185176a04441fa8bb112861c6449c84cb126a026c7128ca50232017c5fb4e258036100408483c9078e062488d846d1f152ed65da8c758c42193a5d8c6ab0d16044420083f500363aec33a8bb109b10ad650a83c90e360ad433a8452856b01e436f81850222285420083f509b20ad41d1835f069a329448e89090a4238ea15ac1110802006c5d8896101362472158c35f1231088633b8e80830b061450a8731056a06141588221142a31d4268873512e131d615a8c749adf488c50a4cc1879646ea15ac1850562088403c8a15056a134466a87338e6a1c7c4ba42b5856a061450a8fb90e421cac6b74721803a33040ec42b5856a457c15a81850562088403c8a1518ea134433b8e470c950ad604c8a15056a488c15a81850562088450a84d10db71cd490f464b8c9625d438d89708c971ccc3908986856b0ad43358221056213440c28079142a389432586da9c4b19ac3448ebb19aa1ac49288349124e1c8449842b5856a39d448d894f1c4a115c4694e25830a0c6c03c8a15036634647458d230b4e260415b86131c493a2e30e8a149ceb061469dc72b14292b9e1b088c0856b06141588221013201e450a8ae7244634ec15a4ae78796134457392d712da1ccc4bc4ae79a7625b43908cd512f90ad6395897a830b026403c8a15079606145738561078219cc15a4ae7813224ec0c282b10442026403c8a151d16250491185cf1a322b9c46281b322be242a573c09915cd061677c8099030a28549118f531f7239d27a9c01d22d13be61588221013201e450a8e8b89a224e438e872f1286335449f41858562088404c8079142a061426886730db624e43558bf58e3a250a0c2c09900f228541e58017244638fc33691a5030a156a158c09900f20ac45fa86df128139de2d989329ceb285400e82b5126616cc0eb42b180f2285436082b09cc70f241e38e8a856301e436f82b118e9376e1e581af0362246c4bd8d178cf6158263aca150132488a3dbc0cd09f205a2158cc7b056235bc8af8d6f12360c6c63a87b6984716cc4a747b7923601e469d897b0cce285446981b31a32345c611833d147e257c3518445129e0b942d387b7130236ee4108613103d308e1e48c231a6719bc2274c2390fa006c4af8d33184534ee1e58d3a9adf28541e583c91ade0744336891b247e369e71590529adf00747dc81d718eb115c4a742b198f601e400e88ed18ea35bc4bd81d903aa20fc10c82b10ba234f26b7c01d1c7e3ee40e94d3b8cda158263acc7b11da01e463a4c7b80f21b7a63ac3f500c22baa428c3cb0ab615842d791ec844321441104bf580f21b0450a4ad782e22fd2428c099111e2854200801b10a22b5c44d87330e36225444f8bb19b86042256bc099111e214403c8a1515ae22543908cd5113d2b5e04c888f10a2474443384cb112210041fa83c9078e423c180846d08ee224a428ca1508020fd41e4801b113a137c393889b147e3ee4337833f8172114a110c079142a1b7c360889c8423006c20081088133088404c80e78322006c200833e8133039c04c821100f2285436f86c112e61c744c440e7813208840738135147a04dc1088079142a21445d840998442039c0c68079142a0dc436f813509aa394404c897110ea120c4ab40998e5e246443d809912b90846110807919aa0cdc1fa80e7031a2854200801b0422457c7ad84d7017a1b0448d887d12be026604c8cbc8423454456b8219186d039e1108079142a100c1fd801b04222ec44d38c7505b20cac07380bb1fae3aec63d86ab1eb60dc263dcad7142a01e41fa83fb1762304c63a832b0772006c108822101ce3f1c10c8e13080600741e386050c1631ec2d082bf03a931d650a807907ea2ec410882211c26006c05c80bf18ea0cd451f86750db61aac63dc079142a304c63d83b884231004108807907ea1b7c26c86750792114a63dc3fb0806182c15f89dd152921461fd84030c163f843028c1300f2285400e83c7066e16841dc81d7057e2bac472871d11dd08461108ad700f22854200801d002e0dc43448337176247ec88d8c13062e0ee4108828510a131d650a801b017202fc0c98a3f06e130de00e83371bb52e7600e867320dd2bae5ce8aea8443285403c8bb118260ef456b83bb21ea)) (q (ReplayFast.packedGroup 6 0x184c2f982bf142a26244a086971b4d0e162c581b886af051c4c2801d02de075c338833111a606b40ea928d06ae1a7c387858b0d120f2c1e486530d4a0a741c28941059a165425c89888b2b1c3c1e583c71b723fec39e8981125e25cc0f0837702fa379225cc3cb078e0df4318917d0be236dc4c043858e1e0a7415f873f120a26241bfc38510490d5e0a38985003a05bc8b081d685f3005c1fd82750bea01d46ba8c6f18b505be0a3898508060fd41e5866d02de34ac169c5eb0ab505be0b78147130a005c2d68dca82df051c4c2866d0796005c2af85ad00a1051e469829d0652051c0b7870f05a624140ef82cd0592167c1d8904f123639347c442d382de234c1948691053a0f2c1e3859f05a60afc3a68db91302078472688d30b3e1c3c19480170d2a410432d891b12be17e402642d391a6167c0b7870f028e0ca414e840307ea0f2c47685eb05a60be44dd865518950be60b788d307ea100c2f588ed05a6167c3878329053a47b417c895f0cb6312a17cc0170bf23a920b7c1470d220f2c1e48a15056e0ad44a08989071e05bc15f83711f9223b417c91ed0cf6425c715889d06ae24ba17cc403079643144dd8e150cf225a423a895e85a706b46ed416f920a0ad44c484b9207624bc1bf82d3056e25041c7870b11a6077c50a83290d021a441b88c7709e6167c45c8969018e165417c414791a60ca43408691053a25ec2ce86ef120a077c4e58a15056e12e415a894113120e3c385903b09c624bc169837f06e231dc27988b912d201a4063847d0efa0be423a887d0f1e1e8c4af814716aa451c2fc816f036627a24e5c8d30dde24140ef897b0b3a272a377c8d312f61674348829d07960f1c377870f230a214c41c89d103ba07844c085891b7217c43a68627057e174447649d192f6234c348859d0dde272e387918510a61e8c194829d04091bbe4bd88d3079600741e382b7056a25044c482bf1b7216d447681d50ddd02a601380a8939327445ec472586121c92325c38f0c950ac628482b090a319b442849c588fe3fb24dfc5c7163926a619c8af4911f272c327482386c62aca400c71f16a50a363a39170841b0a34106472d8cd6379a14bc38f052d026e35e809a8093012453d472780523062054c259015100fe01f8ec68e4b0c045bf4721843a4b6a389c3f9207916de2db8f0e8e13102481646d99c0e337a337c51f19a514d629a8a208c93338c5e344878d12121a2d4cf51223d16867038dac8973026c00b82b71282100c1fa801d07f60f1c25c85eb0bca0afc304894f242e436a25cc4b90136168448282b712820ad44c480790b52005c6fc8c6f17d601a445c818b09f214b22d4c09b056e250415a8989071e005c5d0819114d5168600b8df901360adc4a082bf07ea018404d88ed00f231bc1248c448973026c15b8941142a100c1fa89730c9212e416082bf0bd61684336833b0b5a29722d0c8ed11a600744bd81d50ba206c469244b9942a026c4b9864908060fec30484cd07ea0f1c2d085e5097113361e583c70b5112e604d83c70b4225ec00b88d30b3612e42d38050897301e400e883f1b2e075c96f4453836625f204dc6d9142a12e422982b5099a0e3c04d83bb1ff60cac49683551231152e00b83fb066a4752298c0111889133639189868973114c19b809b056a0eec1c783891f7224741aa8930836b1c2446688c1036a22f2230c1df03c22402229cd6f056e114c4858663142a24cc80084570b5a162c2d388c5127624f418e81b303c2173c298854b0c362002229c2b5056e250c50a83cb07923ee449f87251272114c2308e2b1ed5118615b809b1f7224fc50a87251272114c20083f50cfa26fa229c2b7056a250c04c8935127e0dae7318c8a81330f2405b84cd0131026e15b836b142a026c394893881370ad415b836b1286114c73189370136061449a818f08c1026e1b582b708a6061449a82b51286398c49b807908020fd400b83fb0036223c26f84b90cde3ee452f8189121602fc2c5807300be026c6318bfb00fa004465c466f926a118623b886e86d7039c22982b506d60c141c783890c9624c4338835512390dae1b58453066e0ee21b5c01706d611845d082c313910dae50a82b50e260ea4229833706d626a4547436b88a6100c1fa83fb078e0dac15f86090b421794229836b058630dc138436b8cde0daa389c72912e919be2298fb90e410dae22982b50802006c8af87131ff619bc15a845322be1c4c7fd836a8e2723bc1b3891c88a7114c36cc72314291b060c8871a86d70dac442835b11b50dae1b58359111919be0c1810e8cd30e2459e4453856e24fc50a8453056a261c50a871b06e1114e0c88370856b285415a84528ccb08a4496464b880610041878389138917e61e4881a8b2b1e8c85944538e2e1c4c4c242b5942a0ad422981850bf23ee4325891b0cd238247b98595129d192e3898a148b2b115c2d385948bf31c4c4af459580f22854389897b1236234c4c0831d036617cc40f8823088e1ee417244538e261c744b942b5856e0ad450a42b7942a0adc372923e856f0e7450a82b724450cee00b8050856f34ec4c48a1507960f241e384531c7e19b42d088d31c56260419d8323056e078449786850b2a398c8d282d306ee25a443e80c31fe9114e69d8a1512f60cec0c2895f0cca253c80084570b16169c4698fb91302) (q (ReplayFast.packedGroup 6 0x11cc43a455d80fe32122a5c187096e2c4a298c3f516fa017a276c4ed02f205ec49c44ed90de05f443a448b9a5a0a5217cc075181a3b62169cd370a92352a15bc2b70136250215ac09b056a262215ec361127d0a6e4bd893b06c224520b7c40307ea0f2c0b7866d039a0b4a101c91706c224f20a3c14704060f1c1e5858b1cce085c826858b1296164c2c6894d02de2522101c1470446100c1fa82030bca051c0fc83cb002e0fec1e38e67091608dc16182bd00ea182417c8d730536327c6d48e011a4600ac13f81a32006241447a87ab06c23a1a17cc3fb08060f1c1e581471cce122c15e8609002e01d4161820307ea1794276897b12ee24ec47f85f5194201a445982f907ea017c07c834f125113b61e383cb028e399c1fa85cf130224142fa8d7505f2380496f448b8406100c1fa85e500c20a6c1c3c387174623b21c3c5d30ba225ea14dcc5900de31bc6b94203828e100c1fa83cb07f60f1c101870f056e026c15a894113120b0c160838f0bd60a6c733855b0c1218dc383429b88060fec10c85a5218a271a089c1131929080e14d814707960f1c526848b040634ac32a83ed078e0f2c733894d070e252a101c40307ea17ac101448b8446051a1c3c29d05860af449988f7064e17d434a8b3f0c4d0a6e0a382230b9a080e10b83c0831317c484a4147986a051c04d829b076a0624100858b0e1e0a7420083cb07920fec8a982030d121d2439f869709fa193c2a586530d4a1574245897512c622c41c384ed0d0621843d0809b0e920a740dc81ad22be244c18e8367040a23940ef82bf11f9122e24585308abb0334556453187ea22bc45d84e51902357c4528011057e0184620448b82e633ec27484e712d5080e14d8147013608042ae874b0d160a74327854b076a0ec40c4858b002e122c4b8856f0a62240c2ca8bfd116e474c0668051012e011c2d1891912f20c74101459592060a7432783b50806007400b83fb0c1225fc0fb85f51c2234040668173116d14c60a3809b05360ed4100858b08060fd415f80610bd614c4475456f8312077c0f0856f1205122e14e81470402162c04d818922a615743a5829b0d16193c2a5848b03be07842b788fd08f223ea2b7c14701360a6c1da82010b16100c1fa83cb078e0afc6dc80610bd623a4298cb910ba614c22aec1470402062414d806f01360ed42c5801700a215bc3a083b1053a100c1fa801d0aba474c0668e2720a2147c5c88c3f0d9214c42f285eb0b460afc0fb85948abb051c10081890536026c3a091530b161c3c14e855d06220774023848b12ce261c45b89190d0e1a9c063838709da0b4418e910e8abb051c1008189053601bc04d83b50b16005c0288741053a100c1fa86671722165415f85eb0aba14c22cac40307960fec1e3860b0b2a16242ce4667828e0a6c04d83b522a610041fd87410a0e3b4c294448b8652122a2cec09b0e1e18ac2ce89070bdb17d44c1459d81361c3c3538c810be624022cac837106a213c739900f120639fc4c3455d8b16026c38785d30b9e228c47788e7070e1a9c2d19210897306b42e68560870b1a5c329437f86c20d3c484429b853608040a3809b078e0f2c166874d1b7206242c5829d06fe3fec191834f070a24b4245c2051c8a403a1c2c1e1069e24aa1bfc93f127a0ca480781e11c990d9642787a1201e08140f0897e8537005c028829d028e026c1008189059a0dfc39e86890c9e0f2c1e486970ca6100c20086bb07221a942c583f5002e0fec1e385ad0b4e01bc02685e50c0a0a6c8a9831103ba0d9449e8937128624ec2f9865f0b9e2f4c2ae845b1b050d96167809b0e7a0e141be837b117603e41b2889e870b0a7404d870f07ea007400b801b1c7205ac0bb856f0916414462282710b9e075c73e89b886ff0f2c0a3809b04021a5c1e4874f1c560e141e581470136080434b83c91c56247c00b8f6b06aa0dfc485438581361a5c00b834f06c20d94484888d06ff457c73e8ea486a73fec3a641898402051c20183f5002e01341bf88c506a606247be838486a7051c1bf88c506ca220a0c4c37f118a051c1008353002e013402883f50312380402f838595622b9a0c4d153119201bc200801b070a063c0c48108870b231404d858b078e15bc6038c39188a05c422e85cf1142310446684f915110dfe1a980170402013403781470136162c38783b50e921d0446888d50d4e0dfc1c28b910a6232042e988bf057e22f21c2c09b0e1e0fd4700805f00c22ac415f88c1117e410442e8e7e86ff051c1a9809b0e82235435382010b161c3c14e840307ea17ac15f837f117d0d4e00b804d040201448a988c9053a193c0a3840307ea232c1a983850bca16b425c4385a2a623241c284b988f223421c2c09b08060fec39f85ad0b4e235446688cf0c0a0d5e2f985cf1b390d4e04d840307ea0f2c1e483c70ea62cc43a786970b5a194c2f288cd0de6173c6c8845d1af90cee4608361118908b688a8168836312440a18f7a82df0f2c116414791a605bc4bd83570362051c2cd8d22828f06c40b7897b028e261446981b322c2246a0d8c58b06ae05bc4bd88d308060fd419d88ed00c217b40d885d11a323e8460f433b86ae05bc4bd8147130a234c19d81b306a50cee1ab816f12f6051c4c288d306760d4c14e83850f3a1e7c41087ff0cce0f2c1e485a71302461c6d9881f120a) (ReplayFast.packedGroup 6 0x5c1e383b70a620644027846d0b661652242c29b090a13e22d7c01d002e006c2e789b88b1b0f2c68b44f988060f2c1c381cf0cf626ea242c29b0b9a051c1fa81cb0ff24144139429b88060fd414d85e50bd61214196904e890b0fd4201829b0316026c24285e502de13e22a9c3cb07920b6462a44f98e9a3fec1bf44cd91ba0d8446c429b8536051c135855286ff0dfc8b144858536062c04d835703ce051c20183f507960f2400b83fb06660e2c1138485179e152c02f80610a6204fc1db804f00e63a6c70981910b6616c48e184510ff21d2c4d386f11db512161ab81e7028e0ccc113838b08060fd400b85e50bd616c4027853104d10a6e1fa8403053607342f58061028e152a14dc18b09f2121420183f50bca06b41ab81e7028e0fec2c6855303960a6c2668e570b5e0a4214dc09b07960f1c3a68db905320a6a32cc6890d161d322c6c5af0529154e1fa80610a9716bc4d044f988060fd42f28357028e16bc730448588060fd42f28357028e005c1fd8485071614c427c8073134113e61c58531179e152a242c21d07f6005c20183f50bca2f3c1ab84850d122c4c03981e7028e0a446d28294890b100c1fa85e5179e062c04d835703ce051c00b874d0d160e6458984ac85370a6c32f809b0e1e121449e893f121636cc8788c08890b264c24283611231121632f809b0e1e1a541b08853122e200c6d943bf870e072c2e7829a85a725e443b847d12c90a66736858d0b2625e20c5c3570532051c0c582bb1282253c8a889850666012c43e8147253e1d04242897285330d5c1fd84030532079c169418b85320d5c0f3840307f6062c169c605077e253a0c5c94f06ae051c5d383fb08060a644d385f107ea41342c585b10b6617944bd89850cb2062c3878d4b05a633841c38d0d064213e20c5c399142a0dc4731818a877f0f2c1e386c08317079c00b801b056e300c1998193031638b214cc357028e100c1fa83cb078e36dc4c083bf0be626241cc82990aa6179434f878f800e48bc69e469f828e18542d7c0071ac5154e1e3894f0b620fb21dfc35707960f1c6db8981028e0efc0b789850b2616bc2a98d548b5f0efc1ab81e7028e0acc15d88ed1282073419982270aa716c44a743bf86ae079c0a383bf057644144a044f98396246a1dfc35707960f1c6db898112f6163420183f50bca051c69f8d571aaa152410e8d1286af051c20183fb077e182c279855302de0d5c482898112f6262415685f70b1a308c6aa435787f6100c1df860b09e6154c0b7840307ea17941fd860b002e01d40a384f90d3e24041ab88fe89f30fec201860b09f2241a2a9c3bf056a1d341df874b028e154c1c485ae8efb01a464145af8666195a2a9c33301cf039c1db44b1990633bc03d8c2e82df16bc0b743bf877e0e5400d84010736043a1dfc14708060f2c1fd83c7077e12c430481eb0b0a16ac2d28cb10aa60ab447b45539a96173c4a444b1877e026c258873f0d16154c3868f950c6e13cc34f8903120223cc2c9877d06660acc3c788d68f3f01fc03e8c068f1f0d545ab88f08aa713cc0a383bf013612c439f868b07f6005c03a86f30d3e240c48085930aa6353464c807f00fa34048328c468aa70fec00b8075028e100c1fa83cb07921e3c5bb8c7d192a194c30a8553192d1e3e19983fb002e01d40a3877d0c2a01f43c79065076d1e3e20183f507960f248738c43224226822a9c5530bc91df619981471a920edc0a38ba708060fd4511821d0b6234342f282d311fd1d26613807b19d11bbe13f827918f91a7e1fd801700ea051c27cc2ad1a9a09fc63e44f387960f1c8eb44b1877e1a5c2588147174e026c34f89330d16005c00d83c707da1bbc788804b09f213cc06e469f878e35041e483c708d224dc22e8d4689631a7c34b84b107f6005c03a814715ae2e9c34583fb002e01d42018c7d0e92182413f8d4c8e930f2c00b83c703d616142d5914d11551c1e0f586c18b56161234fc69709620fec00b8075028e0f1c47a86c119ce05c40be87490d3d1b0647a869709620efc04d81470e0e1b023a4c8a509f223f2383c8f70dde1cf4279890311f611f4025886a8ddf0f1c3a985b307d91b061fd801700ea0f241e3869f19d6117423488fa8d3f05e40b8886b2392229234bc2ad177912c61df83fb002e01d40a3809b08060fec1e38d4118fa12c43a984cd0c12353413f89010ace35242d78a1f11fe173c6a544b1878e35040178d3701360f2428485230a4a11a46a38d4508ba481c25888fb00d23dea1dfc3fb002e01d40a38905077e1a5c15b8905055a100c1fd8c7d00d222e4360869f0ea51b061e38d410a4646bc3608d468d2f2504156814715ae22e434b8ce88d8311744b4469782f205f443e87b712e50efe48282ad07f6005c03a814706660efc3a08c7d00d222e41db814708020fd40c1889d00be137461381251a890efe1998905055a0fec0a38403077e1a5c4c2869f899a18244c085f51a991a5e50a86910d820dc2341c93911fa2b5c4584481a0121a0c241848112e11a0e43a89c510f515be34188730ade21c2341c6830ade11ec4ab468392c612044a945958d0616544b1848512cd1a0e43a887b08f221ca340c40107920fec1e3846908da0364281466783ce4412331d0ed11b1195e200801b021e04fc086459d8cc6195c48c459588fa11ec4b8456f88ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x261c48188b70be60ab43be4203830e080c465809b0e5e2eca101c20311aa0e3c0c3870f002e0134102c19321e9080e0c38c870135061e04d8a150e8e1d141018187119611fc4684187813628543a3873b08060fec1998223040a1a340f584f31826182c1db8333087e005c1fd829100e63e340c3818325c22eb45288b86840b285410283ad0136088c19987f10cad081604d8a150e760fec201860504460ccc102821d0426470c1128b6b061e0c1415acae904d5089604d874707ea018425b90e715d215b41db88e511ae0e345fe88a2840b005c1fd82f88407026c50a87450e760fd41e5801707f60f1c0c5858104060ed41d5820516d60b0403080750226085c14c8a811f6508161e383cb0316160446a837f119e17cc6cc4203813628543a2873b002e0f1c10183ad23fe0f1c1e5818b0b0228541028299044a35245978d96844b026c5e68bcb15d1081604d83cb0ce6156c17d855f040a2ba4112829ba1d22eaa112c01707f63b6403a42058db2439a101c3c70796026c39d818b0b021d141e4820306fe0a6419986730ab60bec2af86cb096e444c18283b68407005c1fd89f3181a0edc75a8189866630d20a3c32903c2165c4eb820481cf11d449a409b8312026c073814707ea0f2400b804d1036080c1128d3d0402017c06f82e1022202c465d84470e4d08960738017009a026c19782248407039c00b820322a60132101c5cd04060adc32c818901360b64073814707960f2400b829b0e9a0ad433d8cc10aa638ac37a86f100a201342d1832f0b9a100400e801700361e3c14a81f7062e0334087429b813645842c58203056e0624073801700a20a6c2d382d311a625a44a0897b12be2604191847303c225cc102873d0f3a262441085f3103d0b4e073829b0136458400b80510b4e0b6410182b70cb20f2c1e486710ca61a942c581890e1e173c466893b12ca25644bb832308e607844b682050e7a1e744be8e7306fa0af62f986ea856b0ad415e85cf24690af62e7895e856b0f244bc896505a611d440d895883a307442c6426d926a05dc448425590e205e449a42038136039c101809b0656051c1db830d008e0d5a112c40307ea179482785ea8407005c02680eb008d08063718d3c8313026c073814708060fd40b7832b05720acc24288bd209e0e2c1db85e507ea42f4137409b81360ae4073809b091608041b4846d06aa05bc0a38403002e0fec461848507120622100c2b9118106267fd80f900e612b459c82948137039c0a380170136234c460818906d20d54266418981ce0cec04dc2250312261448c82bd044a06241008255129a168c4bf898501361c3c48c831d0b16039c0a38403002e0fec1e38203130e181435385f31a860d94430804d0dd2454c22e8966840708940c48309123206bc475820104aa25342d1831d130a06b42c5838f028e026c38780e7002e0d9441b804d0c5a14c413641898402162c0a3822504aa0ad41b8859d2306214c3d1832901ce005c10281e1031201442d18202831308042c58329028e089412a82b506e216748c188530f4608140ee847d109639cc50a80e708060fec3a081890b461814113846083130bdc0ee83c712a206242db447d8402051c1128255056a0dc42ce8a1501ce005c3a9874b0d160e3c026858b2306214c3d18329028e2e9c073801707f60cd410281dd062e033c63381dd0652118467085f123850dc60a382250402095415a83290b16246c4a78f890b46214c4c087a316990ad6387922306e2026c15a838f1cc625a427c847d10f913e60c98dd4899b220c461838916fa0132184c0e7044a08042c58309099a13e42ce83691182433c48c44f991a6246c4c2865d219d1336088870f06e21c6c15a4309844a051c2668a15061232fa266c255028e2e9c100858b044a039c00b870f099a155c02684f903721e9442a85ad123641044c245ad8b3a433c48c889b06aa0d844968bed127d13e619d88830c962df2277c025203913360a38d0c84ab039c0a3840307ea00742f281d704a9122e07382b911a5121615c82ad117d11b615c8882877f04f4277433b8676234a1c3c903127e2b5c45b437fa412233c2cf897e86af039c61a420181ce0802184ca15056e39bc1b842fb8796157c707855a844b039c112829b8cda005c028804d0b5a291a12ac25504e60e1c0da8d1084ab051c073801d03ae100c1fa85e51e9d0896073801d03ae100c1fa85e5028e09ac073801d03ae100c1fa85e5070e06d4692418b8806005c1fd801b078e2ce4596860482df0ae415d88c481cf051c1ab81e703160a6c242822504aa0e2c07381cd0b9e005c48a836906aa16bc49480f90959039e1ab825507160ccc11284850536062c04d8147070e05bc17d80e70e950bee1c3838b01360fd41e583c9078e36e43a086c9076e174c47488eb0cc6164c71585570cf2422c6c34255890a0a6c0c582550ba6133212ac2250536062c0e683be844f005c1fd848a844b089c242829b0b9a062c1ab81e7028e100c1e5801707f60bec1398387137605bc1e085b10c6a08940278b1300e609541c58dc9076d09561e584030b9a09cc1c389bb0c6a026c3a682550732372212ac5cd04e6133412a825b0cc10bee14d85cd028e4a92113c485053617340c5835703ce051c1e582db05f618f41138561070e09cc1bf83f500be0c1417d83090792) (ReplayFast.packedGroup 6 0x92410042fb939a2e9a103c079142a2cc4103809a85f317c42f982f79b6e24f217ac07901360f2c1e48017127225c434482bb174e194c358892706920d2c48988e52126476c02642d3844a078450a82d3171601e4348809b18a61d420f0c6910e5e0782169c09b031201e427682030d22081215bc349124d0a062408205a012454c1024225813619dc33586750312006c09d80bd2012454c102821392e211cc4b3420588fe21a20f0c079243e24e20efc6890d1613620d7c93709ca250a03cc0790313026c200801b21a105ee3358c5282e7026c0a3c3c90e2901e604d83c9003607840c4829d02f6193c03c84d1051a051c8df8281212e43d457780bc80f3062414e817b0c9e05cc0f0809b00f2005c4ab84d504061b7c8df82811c9e0eea0bdc173013601e41e4817a831305cc0f0809b00f20f241de817b8e8e077c4ab417383c2026c0b98213035e06241de873b10fe23bc0bd82b319d1062614e864f044a06240d7821303c2026c39d8ae910fe05ec5c7418981360784102829d0c9e0894140821303120eea140c40308020fd41e583fb061e0e241c68f0b232508960d7809b00f20a0411283ab071e1b7c26a89608503084c0c44225835e078404d807907920eec39d81df12c106be04d83c903be026c03c8225035e2852112c079042621c40bd817311c208140f0809b17162e3c6038ae918ad084e28481e1013601e410182130802006c306869d21e905ce10281e1013601e41128281066a424c5b381730e1e1cec3a28203090a0adc4b042038166080a15bc8c7121e23e48a0895c82e70a0404d81e1040a01e4200860d21ea0e241c7919309aa05cc4b04281813607841028c35044b28ec1618b6b061e0c14103cae904dd081604d83c9040e382c5778509013601e410241738dca142420083fb02e5081e28480790136080c102c205040e084e3a2900882e722b4281817309d233ea103c71d142908160f0809b00f2258439d8a15237e1cbc66a895c83c3078404d42038cea061a0f0c18d03220f248bb848103bf19d426a844e835f1c648bb895c830f0f2426a8454830703a40234079813645dc03c414781361d1c0c884d1051a46fc09d407980f2162c0c182b90136051c3a3864f035e061c0f08919063a077c0ff820510f507fe18f87bb0371077e1e583c706160dd41c58c13071a0e3c4818589116e077c17c8069050207fa0f0c1830136051c0fc843f002e078418680470099078672887470036425c6fa81930175061e04d81470e8e285438b8747030e0e3c85282051f1506be3a38a15079606b48bd81e1040619cc2b08c530bbe081c0d7924c83c306b41e58919036606bc4bc88eb0ce63a2203cc1830572026c0a387470c9e28543968079035a45ec0f08673040624640d98978840706b48bd8747142a1c5c10190a5042606cc23a8964842711d4488420388a6081a0f0c1ad0796314c2af820703660bd203cc09b030607e415c81470e8e193c396818b142a078403c418b87960f241bf86b90d1a08a43398e3280f3026c3a3872d0c9e28541fa8d23173a314c4c3818b04522fbc2f98d551c02316c04d8c5303162f8c3a38079002e0fec01980111b5230341b78d6d1bea3e5a0f0c1f90b3e1c5c6918b9d18a6061e241887f08ea454c4b5414783060ae404d864f044a061c2cf83290cb6080c1098c4b0136060c15c864f044a061c10181e10452084c32d83cb035a45ec8ee82b9028e25dc0d9891683c3061c23f8183030e196c04d82b90c9e08941018213141a214c41c87a3109639cc194859f03f20f2c4ba82b705a60bdc17d896f03c217cc0ff84b90c4d0bee1e583c9078e1a346db865311fa1a9464042f78be218aa169c3cb07920f1c83d85b50ca61a943588a67124e23f41c1917f1b6d0ade0c181870cb6026c15c864f044a080c10983290b3e19cc33b896d12260a8e0d98c4a84271c5c39789748407167c0fc843f07921cec6298a150ce619dc5ce872f12da244c0d989471a4616d4240847519da258a0c3c22503060ae432781f90136005c0c3873b052e314c3398677173a1ae44bc89190366348c68692cb1bf2240c6388069116e183461a4187844a25c40c182b90c9e07e404d83cb0792261c38e8a15030e1a34114858b0426080c3d785b884530f2c1e3818b0b01084e0c182b90c9e08944b889870e3a285404d81f9030e1a341e583c90b16168c4bc82030ca61b4c33b8b9d123206cc68f84431a29080e1e583c70d4a1ac4640892d12060e0c8a74187930e193c04d840307ea0f2c1fd860506fe25fc2f98d4d17ae36646b28ae90b6a367433980330ac23804623418388060f2c1fd83c7030e1c3c101818304260b0430482231ccd084e6098eb083071c3c04d829709e6084c15b866724860be421f870f04260adc34883f50306017c73783bd031a12020c1c3fb002e09d403a869109e6026c14b8183249a09bc2ef829904d208746cc41838546320c61784b123ca01a402c82291152060c44642b78d22026c14b82c3058249348f2924304521c5c498421381360fd410982c300c20bdc8f282c109e60a5c15b8903120e240471b85f304320b4a15bc4f3052e0adc17cc5f70bd90bde4758e370b66237a15bc2d304320ada169c2470482308215bc72d0cc908968bb809a842713cc04d82970666005c1fd929f077201d41c6917712fe)) (q (ReplayFast.packedGroup 6 0x1d0c49f84cb01cd006e04d80bd02f6285436686d3003601e41e583c91662194c5d6864f053a223c0038e9b16ee01fc5c5417b803605ec63a8bce8037006c05e80790136100c1fa83cb07f61b5450a81e103be24fc7858f2f0c9e39dc0b7401b80360e84327817a803702f404d83cb0792285436986cd02fa061c329801b09aa1a24347818903a20d7c48884791231074644d847911250626489835f1129006e50a801b0d121a3c10282132011006e00d81890d1e47620c4c09b017a1b3436983cb0792194c0c3c2bb0c9d006e0be80bd01361b4c1e4801b09aa0cfa0bec09b017a1b3436983cb07920b64329868f06061a248aa859508020fd48498e54817b026c1fa80bd00be05f416c86772126314c108417d813602f403c817d030e250c34581af0312074481a82d3142a2ba437b8307174e089c34b41d180f205f404d83f5017a017c0c38943035e24fc355820083130f241e3846900f205f41fa80bd0136017c0c389430d5607440c4893883a301e40be890b01360fd405e8061030e250c0d7893f06421aac5ca893b0b9a0b4c50a85990e0a081c429830510721c342f88624835f1aac3358f90830f01e40be8939013610041fd86e503a20ac450a86d10d0213f40d7818683a31b9403c817d12720fd405e805f08020fec34084fd035e062431b818780f2026c1fa80bd00be07440c382031c2613b467d41d180f2074449c4189813601e45c981d082fb05f40c4891284032e4c1404189856e062450a8201013601e435882f51d7d062604d80bd0e1e1b7c0bd9035065105f639a817d01360fd405e805f142a08040c486ab0dc20aa417a834901360fd405e805f142a08043558b930e6e0a0449642f580f20e5498142a985ea0dec1bb88a701f224220c4c09b03120842137c1e7044d07761a4892c8313285410081dd0311080605e90350652081a0eec09b017a05f402b83cb078e1a94358830903ba0c6c1a482bb12620e9c3e68e7314ce1bac47985f10be636dc49541dd82fa247415d822510c61de4042418981360fd405e805f00f2005c1fd86e10cd6062448c8349125a03e47d5807302520e1a0c4c09b0cd60fd405e831f00bd02f6100829d00f2026c200864f02f6285410380bd1d7e1ac40c481dd1272249c1a48913069a22548c990930339077604d8201053a193c0bd8a1500f2081c05e8ebf0d6201e404d868117ee15bc0ee81d1069a0d241378473121e424c448426f9126424c48841d1926e11cc49a41898136080414e864f02f6285403c8207079602f475f86b10d4a1d4433583c70312250c48f838303a2162c640863122fa23d42f882f683a3250c1e582290ab624f48cd893a8313080405e829d0c9e05ec50a8079040e026c75f86b1031207440eec68117ee2494239892283a30d341a4834b040202f414e864f02f6285403c820701363afc35286b1031205f418481d1111607744368325074e1f34739822d923a08961e583c714ce1bac47885f10be636dc48b41dd830233c47a68c0683a3080405e829d0c9e05ec50a8079040e026c5988ebf0d6206240be83090ea20cc48af81ad044a424c44291db03a2220c16688971486166c0ee8de4844b02f404d82118d022fdc2b7418981360a74327817b142a01e43a8866b1272249c1a48913069a225484982fb0d0215ba05ec201053a193c0bd8a1500f2026c00b83fb0e6e314c3398677044a02f44b8891312da0c9c604884b10aa20843af8349124e3eac03a82cd11fa0aa48c3816b09da25bc4d48682817b089404d8201053a193c629867302f6285410386ab14921cdc0be80bd031225744ac8b5106f20ddc47c8fab124502f604d8201053a193c629867702f6285410386ab149210041fd801b042208b427f826f0276454c05e426f88020fec27f807922a60672116c21104020a74327817b142a026c03c8b31040e1aac524822d033a3fec513422d81360a743278c530cee01e4200801b0276464c05e911501e20e544d18f948313026c100829d0c9e314c33b817b142a01e459882070d56292400b839b04de1c346fc8189053a193c00b822d030242d2116c22d027509be112809b04020a743278c530cee05ec50a82070d56292439b801b09f609bc07c814f027602f41028ae484df006c05f826f029e2fc2137c89b08ea224a112c09b04020a74327817b142a01e410386ab14921cdc49c893f08fe24d20bdc07901360ac40bd82d2840f01e404d8b3115d1080603c809b044a2854598820115d22e9c5d68bc320222d7a100c20704de0802103c079044a2854598809b040e2ba4194c2bb174d0bd604d86730cd619dc48a891905762d42103c26f00f2089450a82070312026c15d8ba705ea19dc6298751024e28f217ac2bb00f2089450a8b3101362e9c574820702d6062400e90f705ea19ac4288c6903b20cec46d42f5857601e450a8b3101362e9c87b8ae9003a1d44629867303b20bd419d88e706520dec5a8433b86ba12cc2e889148653236c07c88a2863f080c102431d8cb6243a184c37d06ee24c217dc0b7030d089603c822505a50bd648c835d11d50b4e36d8701127108963878079013619ac71782b0840f0894103807901360b4c62982b185621ccc49c42d3974e2e2c5e183a50a35081e0c4822505a6285417a807901362cc417d8ae9040e080415d817d19d1080603c88dd0566) (q (ReplayFast.packedGroup 6 0x7a07cc02125c9039e1e284911e69031e01c81f6817b01ec63e409b83ce182204cc3011db901e6181830f0771007628b8d1e803715544df4017802e02642c5801d142a01e404d83cb078e188c91b864f18a6062c3398e670531005e04c858b003a006c04d801723a2400402740998132007400d8079013603e4063890b1276039c0c291d1126a21bc499845702de02f446240e780f2031c00e8a15003648dc49f80e706d624d2063c0f90132007450a801b01361cc415d864f028e370c629866b123222dc168831b06f6253473189670d0e031c0b8817312fe05dc4818fab03b905de0f185f50f6905ce1e583c70e0d05c600e8a150e62026c00d809901f2051c6e182bb0c9e314c33588b712f224641fd801700e601e41e583c7173a23440d98d230b6a36e448182cd00d231aa0a3c2bb003a285438f801b00f2026c91b897d123a06148e8896112a221fc22b80bd11a903e600e8a15003601e404d80170ce603e43278c53246e474471f804c81f3026c3398079079605bc15d82b311ba073474440e782e6006a05ec1b303fd026604d867705b2314c00e8a15003601e451b9236803b026c00d8743003a03e433b817b03a202f407383270e1e051c1be8171074e05dc0bc80990312196c2f98ce082f715941e5858b24120a640e7855e82e31f3473987d1109e02f41be80e7064e007438786950c5e0af20a3c0f9017a039c193801b01361ce438782bb02e2051c42a875f074e05dc0bc889f212621fa0a3c0e7003a006c04d87390b2602f4193870f0d2a196c0a3896082e3026c05e801b0e720de41848fab120d03e6073801d017a006c04d87390e1e05ec48e859305760d24498817106f622ec07c835f113d05c682088550ebe0d244988327074e0d7c0b8889f01f222ea0bdc09b003605ec03c816f053a0fec2018739003a1594302826f0d2d05ee05e837d02f605f4073865d017a0c9c00e870f0be6164c670417d817a039c193801d0036026c39c870f1212164c0be822d0c5e1a5442a875f074e05dc0b8888b01f2229a0bec32710c22194427875f0d2a0e9c32d817702f2243c445914710d905ee05e837d01ce007400d870f0d520d24112832710c22194427875f06920e9c1a681790b26222c4368695228e0c72073c0bd0036026c3a180e71232077405e801b01361d0c00e82bb0aca1c3c1e583c905b61ac47d5890302f6194c3398299169e25e2073c01b01361ce43a18987003a17cc05e82bb0e1e0f2c1e482d90cee039c49686b10ca605ee187834681cf0df435486eb10ca1d7c0be832311a2476c1a588ea803b02f400d809b0e721d0c38783cb078e00744c3897f05760df4114817b0d4a1ac44968349129a24642d588d10646039c0bec3a7069a05e444d909310f505ee00d809b0e8600744bf868d07960f240bd891905b219dc329417b8036026c3a1801d12fe1a3405e83cb07920d2449682db0ca63eac00e801b01361d0c3398979017a0aec4bf8739130e01e420183fb0c16240c27985f7173a0b3446881b31a25039e3e68e7322de1bac8a18902803b02f400d809b0e721c3c073817d02f6061c0e881df003a2474460837d036a24548c28b51109605dc0b88e731116229c11680f90d5224220dac01718cd007634681df03a202f4193809b0e1e0f2c1e4865d06920074339864f15d2194c2b086b1035a312c461401d8e1e410442687b903be061c0e880bd0036026c03c83f5003a075c0f08061059e06d48888d0b18220d741af920b110a134468741e183a202f438783490cba0c9c04d81e11f56230c151892883c300740eb868d013601e41668ba70569077e0c3801b01361ce420183fb09e616ac30580bd01363eac48683491241074615d80bc830f02f415d801b01361ce405e868d0cee0f2c1e482d90ca61ac418483270e1e061c42588551ce61d7c1d3868d0cee0f2c1e482d90ca61ac418486a5078e05dc0bc817103a2424c43f8a670dd6450c43541d18d4a227c433888114ce0cbc06686af1111026604c85f910cd062603c809b04da424c12a418781361a3433b83cb07920b6432986cd017a0c9c38780170e0a1a5432d8e0312b2168c2d2805082f7039c05e83270036026c39c870f13060aec1be817b122e061c1d387d1109e1a5432d814712b505f607380bd064e006c04d87390e1e08a44c182bb06fa05ec48b867702fa21543af83a7030f05dc0bc8899212621e20bec70f07961c1434a89770cb6156c4ad86d517ed05ee193904110aa0d7c1a4875f113224ac1d380f902e222d2073c0bd0036026c39c83cb0b1616642cf82291dd6233c339855b0abe177c0e788e906ba245a05ec0790e1e026c00d8739128602f43a1893f02fa0f2c1e4817b0ca61b340738483176905ee03c801b01361ce44a18743127e1c3c33986771276242c604884b104239cc0bd891f030e24f48c38fab11e9061e38780790036026c3a1893f0cee242c339893b0642166432a818702de0a8c46241878136006c39c80790e1e250c3a1893f0cee242c339893b1812212c739817b123e100c1fd84f31f56182a0bec2d905b6242c48f83210cba05ec430884f141a1a542c585931ee105ee354838307960f1c53386eb05f223d205ec0790036026c39c894308060fec34689a7127a17cc5db80bd17ba01e404d844301cf2fdc49a40bd80f2006c04d868f126e) (ReplayFast.packedGroup 6 0x357c3f184250952053c6448f0108b2113a114c229086a13fe4ff8c30886b08a405e802f0b1610d41668c17180e089c12081a31882050c8658fdf0fca0fbc80587a91d2910d60338229017a10242c585c30fd60b3460382d71a0d0b360338010845302f421a8135045230c468a8baf04b2088c07689c91bfe0b340ca8013034609d409e90830682371a114c0bd086a019c2c5801116c6305c0158229085a310221ac35f186210242e182ef07aa34546af8cbd05c6047c22e84a30256446c266846f13cd0d7e05e835f02d60a742c585cd0be202143bd883d0c510d7e03387b2817b02f4102c79f0e9102f6102907d040a019c87180bd03be20b421a8c27187e305c62490e102460e841af87de840b02f403390e3040a03b4093808f225a12cc05c813d0656067c2848435187e27ec620443580fa13f49788d44840b019c87180bd005e077c1028c3f1882048c903433f82460e843618eb30f920cfa102c07d09fa35146028d46817b019c87382050f3e309c05e8ce8840b10242e18227040a04d407684a310ae023c25982d301720cac71184cb04d2473a102c06721c6077c014840921ce0a6c017841707aa170c251812b1a62446c23782690bd217ac29e86730a9a1b3c3298095087a10d4866843f02ee04f41e987d70ede1f8c102806c89fb01f412c8d0c83bf2fe403e8cb68367077c0d944e78b16139a27dc4250952418c7fd919489f30494279c0111ab913b6251811124764a04805903923c20d1a274cdc91e41139e5f584e58022321226cc6f10e950de617b837889ab00ac268c44320b5133620482f30cfa1b5c26f44b9894606b420485c30a9e15542f284b9098f1b5c367912b21a112fe7da822c817b2eac25f8d0d1f6a02f225fc057035a08b405e44bd9a6a3f0225cc68d062a0c3c3448b990e4229a2259c08f024e3f1a258c5551a290d361d3834c895b112440387d91e5614f451c86bd024613021a5c4912172139c64440d78696203440486bd0f321e0451c853d01ad129e8a290c317d5129663080fb17f1125e4e4819489174354865448580223582241cffb20c5120635587390db911e6047801e8797182472b8290815f11e435a403f834e00fc97181d7063a02b405783ca838b20cc21489a7007e12040e282e7002e0c740568091011a02bc1e58653203615f4710448183ae11fc7e78d0488ff075c7e784f488fb36140918cc888f30c2c71e8e5688eb08ec63e447381da42ba236c263042e16848ff83031fb1118608f8b8288af113480c4455849242b21e6c4430a820f32229c2630b86168410b86350c7e269c3cd86dd239d113e37e850687ff17147d743e18a4a3e741f083ff16d9051e0a38b2c880704ac201443b873636fa216c13513923aa2213c32302d1101e2518f6c88073f74290814f214603547fd8500880304a47bb43fb812a043a0fbc1f725810fd66a98e0f1a1d0f8636a8a41161d0f5e07692bd1e490f2e96490d8874f10941d3429f853e2aaa1e4c38713ed0f1e00a8037092e074a1ddc12d011e205c79d903906823c9c85681a1003d0e9e25385cb05a508b621485c303be269c116439585c61c9a0dac5c3036a10a44d34387873e0e8c6a7438385fe0c7a1c0c49d084e0b4a1bfc94516d50df619d8316851b0a34167437b98da01bc68543799e222a2a06bc027049a035a1bbc00d17e50dc6342868707ad0dbe04782dba0720b6a06bc11501ad0d96171844506c90dae171800286cb038c001435f8f8e0cfa1abc0351bae42a21a6c425134e1294169434b823a498425f433f849a0b8c3618372802f005c6b841ab802e06aa19dc01718590cc600b8f44865b005c2eb4329802e2b82193c017098d0c8e00b8f6e8643005c52b431f802e428206dc01701b5032e00b80ca863b005c8ce4309802e37b2183c01707c10c1600b8fea8093005c02442fb802e401217cc01724710bde00b8e8e85eb005c35642ef802e422216dc017200d0b5e00b8de285ab005c6de42d3802e101a168c0171b55007e00b801e857b1bfc35d42b78dee14a215ac1f90ca10ac6123920a8553423486842a3842e098c2aa8f312462060c3fb4299842e01bc131855520f20b241c08dd085031f7c3ad826f84823d22136c2591afd095688c87a6845b005c2048ded0af609a48464229a1961f943ec928302d9089e00b8ede844b04f475042138a8a096427742118a8a47da103cdf70fc63d94102c42d07b5080e068852f09fd079e2df824103cd080604487f683ff06dc2c883da83eb1bdc95341ef889212f207dc0171f4a10346f680fb00bd07ae21d911283cf1d7470c41e3901207863c08002836b005c2e1840d1bda10a476f81b50af615c451c8f9d24022ca20efc5c3085237144d38571036907761208e18836706cc84e4139893a04e20e8c1251e3d06d600b85c30852102458d8fac836710a42e18f310516098c10c860b058e1aac39d8e4083170b5416b875483130c6c1d3418783d6169471e41858f02496a0bec67d1c8505ee33c8efa81af0b8c92d8bf2814f005c0478817021240e40b48af7019a035c7eb82ef017102860508d39088e32e2050c443088a32d2001c0a7000602820bcc46720b105b6204816c82ef005c81d8edf1c7505ce19681cf23c505c60b8817300fa33c40038c6482e733a40b8c07b010231f40b7ceb71a6d051e00b81ef03ea)))) (q (q (ReplayFast.packedGroup 6 0x3b4c1a5408b80ee00c481a8113028209040458c6517d604641b68c84811701dc81a8141018a00c4120811309fe15140c58c0703fa025c0454213805e050c7ef41fd80ee40d401880c50b86050412084ff022615140c584090fd6386416b879518821f8c865418b89da13ba062c077006203144f9834b081a018411b818b18e231f47968c8483170b340d1818b00fe34dc2a28de905c6022a0c5cce91bba33c2062c077006240d40898213012e05040628beb05fe3212062c077018a13fa0a0c21f182d031603b803102260bfc603808b9f361f5c3f183db0ad2322420b8371005600bc1e2818b0482068c969875503fa10bc062808b04fa0d0c0a08dc685ff0964916836c84271fac5f8821318e232445f58c850a8a0bfa109c4ff06f230fc1098d1e86f33e643ef87e10f321db41bc807b182e15140ee437999ba3bc4603435f80fe35121a5c20506bd06c628c81b0843f31c403d8cdc83bf0b7c2034077a28a0d2c10f81df18fa01dc70790e306f2439c14d82531afe080463041df80ee383c1a5821f21ce0a6c100837900ee383c10f90e30c02077a1bcc0771c1e0d2c10f8c270062310c09584a31a620efa1a5c0771c1e114c8718379192231f4808834a86f301dc707845321c60de41a5437b892207fa1bcc07708a601f46a28e0f05620de21a5c07708a6383c6138beb21c630fc1a58379816a077a0f9c52303e50d2e03b8e0f04ee00c462184491f3200a409187d70ede1f8c872834b188220b41df42af848e4bc2100c13501da128c047911b20723cec100421f80ee00c41ea846d042e11ca0f9c4250b863b0437b8b2903e63ff41484199811e3cec0cb8199029208020ffc449216d01de8a28076837704945ac8df31ec501de018837900ee03b41ea83ed00aa087c259418585c63bc405481850ecd01de0dd803106f240d414e807706f60abc0ff83d50486122c77882e303461dac054879917c1122e1218c5f0a8a47dc3288c6303f2101c00991fe86f72f9c5f284a717d107fe1bd860118b906ee1bc8031206a07fc01783c50916048c08f8c3f182e310c6188407004e0b8c12081a30a8a021c3ac81ba891700bc1e28ccb196632f45fc802b1f3604940d187d7198e1d5404384078812101a0ffc031206a122c0ff8c17095b180468a41ff848240d424584ad05c607fc61881a31cf507fe81a848b095a068c171802700b602a43b587630f321f8c0ff44078256101a256cc431f423582253c54505c609048ab448b999632cc65e821317f10de686190e300620de42458c27182e12967968c428917113c64a8c7d18e232441298210889f01f427e8d0d1a8a08446a443798062170c20483d504d217a41bc80ed026a0fb402a8f6702e602e21bcc4a3025634c48718379184e310c1dfc62318910de60128379192a31f46388c6103f609342a2918c86f301f427e81df1a1a352408f836d8a8a13ba18cc5e305ea390217fc2431cd508ae0d180a881af179c846906c8063035c2aa821d1d7241ec01882631c3a41e41648289054500c606b821d0aaa41ec75c8e0f035a00c42c5822b06be10a474b8fb5006a01d47ba807314863bdc18c833d066a0cbc2288bf10276133c0508a0513ca27d44e1865d0e62312a115c0d7043a155483d8eb90a9e170c1b680b501ae00c42538e0f1d7208742aa907b1faa438c75c821d0aaa41ec7ea822b18fa3184648823d241505de11e8d7e81af035c03790350062139a06bc03102ee1034769905100c208dc2e1840d05ae430c07d805718e231946428c7d19261294648839f1f0e112417180d682ef05dc74b85c30852269c01a8c0d00e6056c1bc82291dce451417f8ce91a1a34dc6138d45196e351c1218f411be63e1a17fc1771d2e170c21489a7006a3034039815b06f2451417f843486f300d41bc42ff82ee08a4773914500620bfc6038c41195a129217fcee7010208f467d8cf9180a329a114c40909460c220bbd0e302ee00c41af8beb18e231f4648824f24163184076907d225a0efc649417787aa00c41af812b0946446c14d90e7044e11bc8718b0f045231f4649845d18e2093c64d812b0946446c6bf83a118c203b4047900b207212cc05c817705fe457c7dd8b010e2e2bf221accf1010230c21afcee318f908b615c80a084532d7c1168bea806300c42aa821d1d7241ec114835e86db102409584a3098e17921afc0670062383c871820504560d7c05ac0ed1e7e049c896814d01690d7e10281df0c02309c61f8c0104ee048c7cc848b0fae1f74620876f0fc637c4416830509c231242848ff884573ae409584b88453098c70e907905920e2c1514207943a438205eca1d079d00c605e9035040e02f4166803119e206de03f8d3680631034030823700be044401784170b16170c0158ed3025a0b5c11482e306be2e945d48d4519d2351c0d1814309223e1c7aa84ad101a20243b887990f8e00c403681b704562cac1b6435f881a017c088802f00fe33e49038cfa859b343403f8cdc845332dc03f8ca6840f430c05ec02f017a08a41af82cd182e301c61f8c310056090408e844309a2481c1e783ef18821f5c3ee82071be21bdc5938c48859b162c16689fe86bf0d7c6188229017a10d40478127044603b479f8f29183510d61af8229017a00bc033858b078a088c7948d5d1a2a32f427c824716b241d46028763010e) (ReplayFast.packedGroup 6 0xbae55d834f15850b665518aaf06aa2a82089cd2f011e10842e189a70a76380c1af81128167010c69784210b86269c054808f231600ec23c84a5016602fc026821b1e2a0d2a10fc397134e21240e0c34506bd044e42491930cea437200bc0170bcd037674b8f8c819b310c10f8d608087023c05480dd05b210842e189a700860e5c175853b09a9031e0e0801e811b065c0ca874709021192021c0dd05b202a421085c3134e0b9c04680c7008637fa046c2e705b2010c17581c1011203a4070808d06460c12063c0dd01520b64063916105ce10842e189a714c20c5c089857f09e9031e05480dd05b20b9c21085c3134e033400c808d062e406c044857f018d033605480dd05ce0b6421085c3134e462c77b80cc81bb10842e180bf01ba0bf41cb84f901ba170c21084fb872e02fc01d8dbf0695037605484210b86269c27d820b043628d4321803b01b913ee94681d70032069405c8f3b1fe513e6076819509db0eb494f838f20c5119694f860a872f0e6c1cb860a8137269c5c083b31d26370404d40dd811a119407491f901b907960f28125023e331a273c485188513567d88108898f02a4253c21720ed0c1690d80dc85f71bdc2918750858f0a2483186f90fa5040650787171425035e210860507ba141a066d18b062e119485340bf8152114c06684a9060a10842e189a7053a193c05480bf0276035c2ac85dd1d461bf435d82fb058e040451e8e4314361d3429742fb8152033426a84210b86269c05f813b09520a7432780d71d461bf459c84a70c16098c1678c291551035e13182a9098e0b1a05fc0a9019a135421085c3134e0a74327808f2316035c17d80a9053a193c21085c3134e033426a808f2316035c253853b04c612a405f81d3002a0e7625280b300990de61ce8a7510462b141a88ade817f023c1bc8ea31c0602fa06bc08f04c648c406b44d58512058c27d40d7a4c6035a066c0a908a60332268cb0b13f220043918b0c894f085402182d486c7129c1b18ad306ba2c121b1c36706c62b0a253ca79152e0d8454242c78b86269c1318019012602540e981d92226085410492d51c95033605484a70276033416384c784c6179c1549155042a3eda163c2630ab2073c72182ce85530aa42f340cd894e04ec89984210b86269c14e864f0152098c29d8217222e074c16381db003215647d8810915ee477c0b48451019a14a43508818894f10842e189a7053a193c0548263011e462c10b82c7098e0b9c25344c7884202a41318217058e00ec23c808f2316170c4d3829d0c9e131c25242c785120b1a263c0a9042e14ec14e864f0842170c4d3826303b615647d883bf007602cc75244a5a1f24454757439d873a2af453a43bf811e426c05f42c7a0c60e3c16342fba4320bea1bcc08f05d60b9c7d8903921a2010c17d85e683df048c0f7435f9ff645ac1a3427d8b8620cc76b4211824607fa07dcfb11fcd02a605480fb077e0de41af8081094a0de41af8211108e02a40378d491a1a09f46a24379982e02a40378c27047202a401a821106be129460b8847188630fc1bc8bf908f206840378ddd184d0de608b8378894b0d7c61880810152122e0378d36877f08a4054435f81520d7c8a28cdc86bf084442380a906be0efc252824f228a4ba467e43bf81524514678435f80de45146744211806202a40378d41187245140408cf68283310c3498c4881530efc6ec8211028240d4054835f192102a60a090350152122c1668c70891708440a0811d081a0efc2e18f39091e135426343798a8a038c171858e85ff324403d8c3e828302a41df88470226131c0a085450056084417f8c3f023a134428c90fb0d86312437b83bf08422ca45f580a9108e044c01d837909162fe2268d05f1881131e10884c7206a157469b44c7815212e627f8c84842302a46788211015240d46748cdd077e211c7968cfc842302a46038cf919e20efc4238cfd04223372253ca61062d122e29c8478889f2bdc8b2442f85c604544f043bf877e02a40188c8d1a8201fc67b43c9877a14b41e443d5806201da1dfd035015200c46468c3900f633da054d0c3015107be795880b03dd0dc66488e6b18c10d5e6a78d45253a351a10fcd871b364a746c740a98152376410f434380fa325210fc0a9108e087c5f58c71192a3244642821184b2084210fc0a9108e00ec1ab821f077e113c871421f908e00ec1a1821f06e2348c6c38d9b024a110c28b86c318a1087e68a8d5d1ace049428b86c316b21da46f884c3088a087c65e43578152211c01d8357077e113c054803b108e0d5c87143bf982e310c6138c31005615140fd824d037a4b4c17181a108f22fe21abc34306ae3e841b8c247043e0dc42a286fa86e347dc6bf8cc686af34546ae812516b21da46f8821f105a32f48608d5e8687305c6218c310a8a068c12092d31bd207e41718dff17f10ad6091919e843f03b40fecf37096502a60188077006207f40188d1b187235ec6ac8545034602a466282b508e507f62c58c391f423562045ce3d0c0d01de7628d40807b269c01e403183fa383c045842900ee00c41ea806f05f200d425b821e84fb090c08d836c83fb07f41ea808b00620fb41ab421f87da49020fec06f011701dc01883d50116383c1a58263042e0b2416780c5171e2d8c03d8b7a818b085c1e387c0811701dc062808b0317)) (q (ReplayFast.packedGroup 6 0xec0c480a90ab214ec2e1811325460bc407e80eb013606040c7808d1a5e0fdc2f080d300960b5404480d710bd026e0548031013603f4054855900764a8c1788421031214ec01885c301fe445c50b9265043e372207fc5590a76178404640fd815200ec95184210312156429d80310b86013410581c3142e03fc046833b1f620b542ee831705be03f415e40ff832a0e5c1918088819702cc0548017017e2fc409d80ff0206086c0e180ca8207114426780a1140a270c2cf8d4881ff04ec01d80a90062013404dca170386108401d81890ab214ec2e18fb1013503ee0e385e10bbe1364210803b031234bc00f81eb1fcd035e3818e5e81a749940e040b3807602a400b80b301a6060c0e7804c81a702cc0548017017e108401d85590b86126c06380ed25463a7c09f8360818f0edc75a91f4816700ec05480170166073c0e4831d009902ce0548017007602cc06391170ab214ec2e184210076062423c808f1a5e070c10f839c816702a400b8421007602cc06380d30bba0bd472440d3815248941df40c7838e11e2059c0a9002e156429d8e9f148e03b404a85dd011902563a982b70e990236210803b031234bc07d4043821e37f40a68088802f108401d81890152005c02180bf0b8602cc09d8113254602542f3908d011a13ea04ac017015200ec02180b302764a8c351842102d602fc11b8095039645540268051031a063c1a1834f1d1a431c1ee84f509010256054813b08a2108401d81890226439c951853b0b86031c10581bf05a20d6c1e5833b01fe03f404a867f1b820af432940c7815208dc09d8451084200ec0c4811302d6170c0269067031a06040c781c109523a341a180c7149608b457c40c788a20e840508731166902ce01d8043015202cc2f380c701a24552063c0b30152076400c82a88167108401d81890152010c05f85c3018e03440e5915505e2013402885e50c7618dc1fb835f0166042c1cb814f009236c402240c78152005c05f842101a6086c06380d70bc602a40df8421007606242e182d7067634bc1688fe70112040c23b91eb0695035e05481bf084200ec0c485c30bca0fdc748809b84360cec044809b072e042a069c421007606240548017008602fc2e1804d00a2075c83381a501664a8c024839709da066c74e852681a3086c197804c818f0ef42768b8081370d7c35b834516722752046c5c3072e053c0a59091167239a43054017817e108405485c3134e023401d80170416012c42f926701a2026c06390e71d25031e0468421017e02a400b8339009600ec42f809b01a244a42e180c70da21b2c52382fb06be397c2358fe3086e37041cb810e818f179c78e8e5f05a1026e933834a802f02a404684210b86269c02180bf251a02cc07580171d26011c5314017817e010c04680a9016610842e189a7002e063c0c0809b0da21b2c1fd40178152108405f8043011a02cc946853b090600ec94684210b86269c86f8f1d018e28f400b874d1cbe1be40228dc8818f170c21089a702264a3408440b397e204ec05984cf0133026481b40b388a2028450189c30b36352204dd0df0ea61d3c51e86f90de2419c780408d8842170c4d38043017e02a404d86d10d9600ec026804f0436082c22880b302260f2c1ee80d3011a031c734873b20c5034e10d9155007610842e189a70a760d6c697908d03b2194c00c843c818f1b442e1808d033e39a439c90628167170c210809b015200ec026821b134e02fc059873b09fa0eda059c34b0416086c01d842100e63e8c60682f9202a02247e885291b5e17fc84c409b8842170c4d38043017e02a486f85e7046e00ec026804f0436082c69782d1037e072c06981130796035c059819d075a0cec04d40b38b8602a410d820b0796035c0f98e5f02d611444d3870f035a14241908195022203f4049808906ea1be43a685ef0caa438c05980c71afe0aec61f837b18550c863a08e610c15035e1cb89ae81a702a40df803b05a234bc105821b0842170c06b832101a62dac39f84fd8716182a069c5c3134e02a43a786f906960224069807286431d4c3a586f916d5035e21085c3134e29f429483210dee035a27dd15503b200640e0435b8b86178c1ad82d087f714ec21085c3251a3ec4329835f07f511862308bff0246313227cc465184d120e2e189a70da21b2c7d8835f24e90d6e07f8f3886370c6c5718ab506b62b22240c5171b0d0706210918b021e3fec1af860b068a0a42084c421007606242e1911b0212419c04483970382042a084c421021204348c58e69090511de210839710b10d3e1a78b490e622c12232c3571a6d0d3e39587290e462c0a1a1ccdb1ace36349058cd0863728044f7835513c5065e0cb90d7033d0bae74682ea860b009490a42e581da3f320c4c68f2405010e1828042816702cc063c0c703120d5457d899b08ee2bfa0c4c991157e11dc56040c795b2265c23b8ada81670aec06380b3069e2b4456684771329031e18d81890f9e0b92059c98f157211dc55b40ad9a920d0c62140438842170c27d803b0152010c05980ad0162031c02643618842269c089803b1bfe3aac10583cb07ba429c04486431da102ce0598305824e010a16ec2b305760ab4536411385ba3f52059c0a90076010c21085c3134e023c23c8d2f23161294059811285d70bac8d98aec85d70bac1b0835515b9) (q (ReplayFast.packedGroup 6 0xdf41c9819d009644a418383e2811700c403a8263052a022a04ac031007a01d41318295039a022e7468527069e353c15c8a3280eb37ec0398e05107e00ec0eb85630d361a8c1f4863b060211aa039c3f3202d00f601885e70ab200f4039817301fd01ce34d8e8d0a4e0d3c6a7829503922a141558a70807b179c2a891cf00620b3c0b9803d06f20e44165404981361fda01ec1c3042a36d410480db168d00c60458ee7002f00f4045801700622ee42e18429134e02a40d9854f0aaa012424d807300ea1b4436587470e8a194c04a83b71d6a0ccc19581db0bc60c242198437103101d601e80a9002e00c45dc808b0366155403985c30852012424d89a7036a440c04a83b716d62da419b8ff70a5201d413e40958b8601cc00b80311772022c21480dd009101ce01e808b009202a400b8031177206cc0c34049807a022c00b80311772170c21489a7036a02a42aa8073006a087402481af00eb4b2c03a4049807a022c00b80311772170c21489a7036a02a402481670a522ca40de8750809301cc01e808b002e00c45dc85c30852269c0da80a9036608348868555043a059c0248cf70a56073c831828f02060e1c54285e306320bd40eb8f79094a04ec5f883c880e702a401e808b0852170c00b80311772269c0da820d220607144199145012a1a640398316838b02a401e91030b86022c21489a7041a005c0188bb90aaa071401a821d009a01cc21d8075062e0cf496541c5802e00c40e284d11b010716045803d08522ca42e1801700622ee44d381bd8b4e4522045c0170062022c2e1803d015210247be910d00ed022e01e80a9221a00c400b808b00ed06d60da84be811b37ec046417b8d1e05ea0c7c0351ee9060e20f872482cf0be47ea41098aa20ffa07ec5f1163d035e01581bc818b091441440af883a40ca045c08b015200f42aa8263213a3cc47c782c7007a02a47988555043241ec84e8e510062005c5dc82a281233014662408b807a02a48868031002e131c03b4089831e015201fcc390022356201ec03d0b86022c21489a7015200fc0188017177220cc9498088807f024401f808b015200f42e18031002e2ee407e86cb0da235ec01a84f508fe3f3c0ea81c52042013201fc0910062005c5dc80fd007a02a42e186890e6e022c2148833167218147e7858503ae00fc51e408b8062005c2e180a90122060c04540918152383c2e18017007a00c45dc80fd0bba02a42a886d1012210a418489a71f61024600b8031011701dc05482630062005c5dc80fd007a170c263873b01163e3c30290631f9e0b040ea408b898e00c400b8bbb007a00c400b8bb901fa1cec06b80a907620eac13186cb2226031479380910c0d00f60548e0f002e00c45dc808b015200f4057408b82ce089c018801702ce1024054808b1f5201da045c031002e2ee407e81670d9e02bc4da808b0212383471e82910c0d04260188017177203f40b386cf015e26d405480d7021211cc2364167815200c400b8bb9015e059c01ec03d030f10a42e189a71faa0ef201ec4290b86098c145803c82cf00c400b807702ce109405780170152170c131849b134e085c22980c51bea18247e781d282cf00c400b8077015e02a42e18263042e114c0848f8f03b6126c6fa41098152085c13180af0062005c5dc80fd011642446fa81d31f9e181c5dd80c481af061c1608606815f02a47078109044e04240578031002e2ee407e80a901ae07ac0ab803503b2059c6bd81f316ca12dc04441f3884a13d423f8fcf063207520f5c031002e035c03b41d9907e38dc33581db0dba178c19840d7815e00c400b80a904c601bc10b917303b63f3c41f84f501ad04260548e0f021208a40f541098062005c5dc80fd021238dc05485c303b2360403b8429134e3f5429581cf169507ae018801700ee0766084821701510726150829f149504260188017177203f42e181090852073c59c86050b0a18e432381c8839f42441cd839910b5072611486dc8213170c05480af030604220e3c83f1cb63fdc19e804c830710348124109821241dc05440af8062005c5dc80fd0152170c2a885590bba0d34054801700622ee407e81c70bba060c2e18429061202bc6f541c78062005c5dc80fd0152177c75e41c19fee4a8a0c1ce0f00ed04fe971902281170c2c1c7838b0115037624d89a707660372067c051189e3c9a048c1471f9e02447e24073806a01cc6068301062a033c19181bf0fed044e41f83ed1c0a297c7b040fd8152383c00b803101fa2eec1f6914881fb03f4084c01707a9040e11d8247184903ee21c80fa81ff149c746836281fb005c05485c304c6473c2f389a70aa2085c16780c50c123f3c2c28a0903a60c441f68047009d03160548263002e031207dc0db08e1035e61d80111ab5005e423801681a70c442358044802f376400b40cb9a9e031e8358c48817f4a8c6ff8fc4811b20fc70281da809302340248e3519f502ce5168a2b0e2228a204dc0eb008e445c6e4408d8a1e340a024c5150a1a33e200bc0a91c1e108400b80a90ab202cc01d8189017e00c42e1808d1c86126c06392a30772032c07581930092285c04440498ab2026c01d8051084200ec0c4804901f6445a065c0a9007610840c48031009a070c50b833b0111023600b80a90ab2026c05980bf011a032a04dca4700762934026408d8842) (ReplayFast.packedGroup 6 0x302a04ac011180d01e65188a98808f00c4680804700d3186c6744047a06a00c46808cf90786301c0128cae807f00c401f8d93008e014e30d8d46807f014c30d8069008e025402380310e1e00fc02986e700d234dc03c8025078610642e0824702564acc0a5881125de006407d8cb72076047c02d8a0b137a13ac3b140959d36309a03cc4231dd901a601f806900de42fc613406980d200fc387806f048e0d5a034c48b007d014e01f803100d2359403c8d2700a642fc6234053849a0e840188053254200ac08f82e30f8a0d04977407980d200c46b2803f1c1e311c12980531022333c0188e0f02ee311a034c03f006201bc6a6404780de00fe01f80471926351c03e90c31881011e034861b00d2011c01f8d371d361c3c327803d1a1a0f0c63e808d1a8901a6023803f0e1e00c45ea8d4d007a349c74d8031081a362c19f8e13199d011e023861b008e1b9c01f870f0c9e309c01e8d0d00d21024121803104d20a543778a3114e501a601f870f0c9e00f46868c271a6e0f0c02384191a8a12443778bde808f00fc01880a91a9900fe81a8031008e01a46238b63007e01e405f403f80d231040188c470dce30c45f5870f053a193c01e8c17008e2fe417180cd0b16026c05983eb007e00bc04a40b3888e14443878f2104aa03cc0598ad5159e3d6c0c984d0819b00c462380bf8c2e310a059c511088e2b542658ace812b30c401583c30062311c0d182411e921eac20380870ead0226176915f06562d2a03cc22301da04d44e48dff1e9606540f8918080d301a43d9870f053a193c01e804700d201e4044861709cd022612c803117ae36641b6811f199e03b494085350b520fb401d847880f300c4387829d0c9e00f469386171a4501a6018870f053a193c01e8d151abe32146b282590dce01a42c58511013601e41f5803f21961f943d48f4880f3088c68a8f21261244f465e82e3023e2b5404489ec80d300c403c4047808e30c41e18c410062311c61f849117d61c3c14e864f007a022c60b40478e1e0a74327803d008e357c6c28d211d1a1b0c092844318a1011e387829d0c9e00f404a80690f661c3c30b8046815b091c94e4069812a1c3c14e864f007a00c46c580691a4d0256387829d0c9e00f46ae80951a29026e936916d1e950256011825924550236248808b883a068c2e0827f04821ec2029c0531b1501a612c929c808f03346918259188500f6707808b0196022c01e804701da01a436786d7026a3bf414d86532226069c65483d70996388c579819680d3011c076803d015a022c04683e505ca0b9c29383b9061a065c8ae8a7e808f00f405680311ca6011c20486d700d2025410e85b520f6472c215809b0bb60c9c7d68b4b034e4ad204ac08b00620252034c03d008e022c367829b03bd011e01e808b006202cc023821d017e01a46c38ccb1b1e301462140bf856601a46a44047815a00c472980bf0b6a472c0238e5125a2075a05fc0ad0062394c7468527008e39447fb81d7009a158c0c684f508c20402059c08b0062155404a408d807a0234056c0ad016608746ef8fb9038102ce71b81c6815b15542ef8e3f1cb620fc059409b9c6217a42e28588812b01a4056408d8062394c023408b84c600c425383a9042e022c30182c881170ea41d7809480f3358430b8d64808f149c5a5403d806200f42aa80790812179435985c5080a440c1338073213a032c10e8047011616d42688e0d0b11022e7dc8ff7254601347ad915b211d01e601e9103006242741338237019613e403ac61b0151014e94e8d92808f0fac01d89eb043a014c52280f3238236c201ec03d008e04dc7f44047807a102401880750116011c2158079017e023404d85e50b8e26dc1f68ec307720e34923409b8bb20b4a046c075007a10240458079017e026c7068031008e161c08485e70bd615642e3808d1f9605ec22583ed02fa0c6c0c8818d168902fe20484050942127c88985e4808f01d40458031007a02fc706840900764a8c1dc830d01b601340c68193008e136c26e8da314b20ff41f440db839a06fc03985e5226a14dc95540bf9c1a00c420491cf0bce48942f585511f26171c04d817b00760fa204dc4d70322137a045c075075e022c1f68263042e374c2398fc48117098c03a91cf075200ec7528189013501d625380cb007a00c403a84d10e163e541cd924680eb022c0188074811b171c1a38393061e3a840ef403d9c1e00f406580bf046e023205fc0310bce01a472c80cd04a63522059ceef254502a6623804380fa326201ec03d0086098c2f3855914ba139c1f6803104c6179c893821714a9025610b80488087383c0218263046e032c046c0cd0c4613e2045cdfb022501a630b86231a99010e01e80310bce4894021870b1f2a0e6c034817306f101a68ff8013021d010e75e808d09a2353c018829505b900f6018803d24da382401d804304c60a5404592a31d1a149c1dc830d07120e3404a81cb05b201a43778da080d302cc156806918f90256026818d008e419c083408b807a010c131803b0aa215640e692a3009a0ee40c6860d061e0e247d8810a808700ec018803d239e179c91281892546022c10b853307720fa41c48e5f0085022e2f385590aa202fc0268019031a183426a403d807a1a2434584d117b500f601e803b012a01cc04581bf0396086c105852705d6))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc3e140d7826603b478b805c817f34dc0038c7d013b3a6c6a284430d9204c406e81011a1a20246a0903f0fb60f346a4404f801234dc003834b0012353c0278063000e309c1258c7d17561494095809d1afe32dc324808f01da388c1d98fc6813b04ac2928d41184e2eac3278d7f236e32dc68680ed0331013e0048063000e0f0c6a28c2718fa124409280250496106c02d90550ec500260048d63009e3b4c0048063009e359c05f8c85013a05c4618409d975e042c2928d151d3630c409588110296027495940bf801202fc089408381063a8205fc0670012013c74d90e2813b027465e4009800e002464b80bf0012013c74d86e2813b093c139811f1cbe26ca041c4a3025e40e421340098012013c003818a80ef385c81c80e102d10026003804f1d36031c0278e9b000e018c041888f0536002410e91cb00ee01e404e8bf9040e2faa04ec25700fa327203cc5251c4602746ff40099d3600245f58c17236e01dc423904280133a6c03c807d18e2002442380b38c2a3262004c07d00ee104c0598def0fae1f8c1ec800905724a6a041c04f000e061474d807d1075013e0418d63010636240038083192e013c05fc07f19fd013e0318083009e12442858211016a3332027c0071a4a02fc28584430076124412680d71b2e0fac0278eab01be333415a812305c6078a06bc443005615140fd80d7220e0da485c40bf8056325c6be80bd888602f2041c08300c6036c6ae8491017e041c6788113190a442c40287f30c3e48bc6b088471f4a43ac6ac4107975e041c642810b82ce48a2083c6c90922106c30f922f1ac2211c6ac8107078a142c65e8445021d02fe68a80bf19e2042c0b98d5924d215720b9cd5d19e212441e284130226321422e85bf1f7a204c7d38d64822701fc67840bf817e042c42392288217187c6b040bf9a2a09446ae84911ab20f1420990bf017e3212083c50b092203b47bd813d2259036e031800701b6324403f8cf9020e05d46bb90cb0fca1f6487080b5198d041e0ba8d1f236e35da06dc0070226036c083903f0c3e273a083c113000e018c0838c8d18ca16fc92a410780fe041c67b40db8226018c003810b0922106c06d82cc8227001c031811302e640fc0bd81858c3e32520b9c00702e631c40bec02b0a92110c937905682e700ec0be83eb108e3aac30a817282fb106c248861f01b6348a089c0630922001c364817b022632320bdc491078616fc7918805088603720bac61f0c2a361c4238d8a82e712446938ccf0a92142c0f741318886415c40580dc81b7152401583c301b5044e221850b01ba441c0ba8804821f16fc83f410ba4e231c2080c02f0826432c0738fc30975020e08080630216001c0418beb187e30e4083c41b005e16fc07340838216001c080806302e2020c003807d192201dc12b8107021e1f5c8de410f805a104c00387e301660f62085c10100c630c46ae8d5904ae1244871817102163454011913b2175042e6ac8257175e059c6b290490ec63d0465e80ed23e6063c1f64103886e10e4086410180c600ec08080790206001c1a581070c2a26b4623410780fa31c42a483711bfe07e494d81a108f1040e61890e3220205c2080c101000e0d2c041861f207e310a041c25700fa02d404141019862438c783817081ff347c1718cc6812330e40488d7681f7361c6028cca81e725145be40dd8922142c94340db8b7e0a9c3df40cd95ee474a05fc5bf034609dc3d840b388ba3232056c11f030902a66028cd0813b00e401b8e92813700d4027409580fa3242041cc61180a324203cc25104ae305a034c3770139018e6a380631abe001c64980691b22020c03c8d5f1a8e49c4690821d016a357c6c2844308a211f409482b91385020e0418d5e811302943c384c080d3020c74d80688107001c64980831a8d018e0318d46810701f462040799a8e357c0038c9300d301fc67d40639b22187c6c7405384d2179a023c031008e018c0298d9280cb018c023803f19f631040408d4680c740d40238063188201ec0378c9280c700fc67d8047807e1c3c018804700f2018c03283bd070e128c0988fe91c161334034861b1a1a10bc65b40699a4e10bc667406580c6011c28a803f00ca1b9c30d8c2700f61c3c1c383bd18fa02240188b070e1645b41cd92cc80cb00c404d4063a06a01bc018804700f2018c01f80690c2e1c3c296803100d21064373851500ca08dc131801117d6310c60b814303461704137827f1ed21eb43d4802d005e20544188c3909e217ec1f584590aca0f9a032c03100d21b9c1d184090a2a1c3c5188b07002202545f5406380f21024032826500c5019601f806480f3011c28a803f0e1e00c429583a300f2020c1de80ad0d8602a4582840d1ca62c1c3738d4d00fe32646518d27067e414466740ad9b16186c6a240a98746145438786c3160a394c58386e701373b946a64083a06a020a04ac143089e28b2041c079008e020c03782fe810702541e1811d0d86020a04ac0311b1602b46234079808e00fc387852b0a2a00c46b280950dce0194206826500f238041208d14812b34dc30d8d6480d3311c03d806f1931019603784b8808f00fc0188d0100d200fc6788047012a144438780311a0210241328a310dce0194044c70f0a590196132806508123804653808919b902560188d010c2e01bc04a40898112) (ReplayFast.packedGroup 6 0x15e4274417b84b6112409180be82cf3ca4781816707d905e64178dfe82ef005c1a5417584c21ef47bb406981c601a20b9cb8901ab053c60780d51d59054e06b83ed083e00ec0c4829d0c9e054a0b2c44502c9054e076813302a6125a0b7c30d0622060c2b18f9303a9059e01d829d0c9e085c9518f3d2601056e20f80f78a42053c75380f682af06948b98c73222d05460248217053a193c1d78e83057e15dc9804049842e0a743278ebd241e0122077c44505c6038c077407180e23f740a780f720760354280414d84de46840ee414b894604bc1b74149908a412a09bc2470609029e096905100ba0fdc053410b881604dc73c90850a4212742128e990652042c337413f84821d92089c249045d02de05b84508217102c17785c9084204dc84285211cf21c4c19484630271041e171898c82030d0422a40fd8a4a2c3c1da8b3081ef053c92340418082108c4208fa3234e30340ad80f7070503ee927831e801716f413f824503461ec40058f6881f312a416d40f383c21eaa077c11703c6057a06ec3f7102d032e0948425029e12a474e90a31ff6017c28383f90c0a15d406a40c788a204b484d404d806a0dfc079804c817f1b242a49057017e1f7c1f7924a817f203c82b40b387120e348f440ad9b92067204ec11f04b902462018c4080eb00ec89480ef08623cca025c0551ffe471a01fcdcd1e81005e02580170e1e00fc048804b218601d204dc243191d01d603a8d37184e0abc6a240918a4204ac0a7924703363bfc1a289b680eb012c00b803f02ae024401880748123430c025405194be3ee47028dfb1e19012e0258e9b012234dc75b8c7d1a96005c38786df1d36351469b809d1a8e04a483e8051196d012e0488c271a96092c0488d37184e37840768091184e352c00b824b00961c3c83e84648123026c74d80911b12358c0568ccd0892005c38786df0742048c36184510a2e281c59b819115f502b600b8e5d0c46365c4238d7d1d6e325c74d8d890d8604049394095812a2a7a04dc54b0123188400b404b8e1e41f48058fcd1c763ee4110866909a1010e12580f8802f010c8618043002e012c83e8e9b1b3e1b7c6688e9b1b1a359c094805188a24832025c0170086148c09490bd029e428c7fd8a1a8087005c0218d3720fa309c3008cb68087005c0488c4900a2026c00b809118920144025907d08a2107c2918b6316be12a40a790ff218e056428184670de6010c62183eb1e22399489485b90ae60e12021c0310085012e61f8c310886148c0188c4702ae2fac13d8b6316be30e483e8bf908a202fc87087d70952053c3b787e309c20f6c644856508b23a1428086f321fa39942f2873b0e6e0674588804b0b690246028801702ae0244063809b881214840854095888a110c65e4091802e055c87190110129014600b8051184e024408f907d196d024600b80511a9e309c6a5882d012212746a68d4f049602b420f81590166107c5d58ba70c22026c6a440ad8496055c63e80ad016732dc07c87670fb6438469b40ad9a82353c2918d37004a0c14277805b087e1d8c8da876f0fc613845cb83da812302446a540a98786110c1f840919a8a092c9788d3680a3005c0288c49105a311c30a8c4480a3005c0ab906b002e055c4d080510122005a04dc17913d5024603e8157016501c6291814f1fba04ac03880d503361cec2804071893a053c7ee8ecb01aa1dca028c82d002d006e2218304802f0024861801b184e014400d800916be31245b1801702562c3a00bcc310786005c6238c41187e12442858071012208445fc409198821064076818f012101c661f8c310922311c20c83c317d601c45fc8029017a30e481f80919f7a305a038cc3f01da142c2488b6316be41a409e814d02923dec7888a9b1871014600d8c270036002400b8c4300871864623401b8012005c00d81071a9d006e004804300a2006c038809b175a359c29286d5012232f40108baf175a102468a80530a7a2c8426b843f0159026e0048071021e05dc66840918aaa0f840c74071806a03b48f98f05026a3bf417b83eb0b6211a48388bdb02a2065485389451e21006e00d8d5f2022361200dc0510086002400d8d5d029641a47648cbd180a08dc12784b11f1d006e02880430012005c00d8da11d1a363420c8491029641a47648cd101520fcc09082371539006e01a8017029641a45998ec9108201c422883f307fa09d40488555031e087400d92a300e62e6c83d86d122aa419c09f4091a022331c68f90e10fbe1d6c127922680a3010c00480cb00a218646c7405180a20024251812b1a620372028c0090086032c01a814b20d221041f6811301360144105825301f603f40484113806a052c6eb80708197005c6d08d930196043c6c540cb9aca009424884430a1642e4090814b20d2333a021c0090196005c02181079a9a351c083810f1a89041e0838d368087010c087c5250812042e36a8eca8087005c021807d1922321464981078886442481387d681bb005c82e40bf988e30e45f58c3f18862fe47cc80639f063b52027c253060900260048d4b009e00240318ed31a89018e004816f00c6002405f80dd092234dc63e83c30886106c01d81071a92211c1f58d4d1b9616f46868f230fae415a083c44301b70f0c2a080da81bb05bc2488ce91a82084c63e40bf80c6002405f804e81b7)) (q (ReplayFast.packedGroup 6 0x30c422882e300f208dc7a487ab0fb63e6203cc79b241e0b3c3268c4913ca145c0c8404b81a22fe200ec017005a0a74327804b003a01e40528cbd08862dc488440a5807e01e204dc1e516b100fe121803f1f7d01e66638d5d16e2438200ecd231a3e32cc0908d151f32482c3eb87dd046e1f8c6f88ed52182346c690841f1a3e3e643ee8df1218234842228b99003a34a40a784a9076a1e6c2918159041e02b200ecd1f003a3fe2032c1e506d5012e5fc8c171886062c618402d814a00b41a58cf10b1612bc008804a805b005c052809b095e012c14e864f026a162c01680fd00222ebc6b3842d00c900b60e581350b16088c0768dff002200b45d789c900f20652052c4af009602940e38cdc814b026c00b84af00960a7432781cd026a17c4076899f0182072405285f101761214023803b1bfe07e409a80ed133e19446b340bb881204d4076899f01823bf41f68473085611a47b381f9133a02ec26282d3150e2ebc3288bcc814b102409a80ed133e1484754842d014a39e414b82c317b6096454a41c9838a31bc0e440c1907e466406041cd826a12bc0258b991a2a03b42168c6f133e011c694409da2461daa04dc09b0366005c3cf409b813a162c257804b0136004465e409b839a12bc0258023023e026a03cc13d15d601e20e7cc6f1ac6357c25e8042839b0274257804b0397162c0088d14813b12bc025809d0396005c18984af009601f4257804b142233920e5c01700fa33620e3ccfd03872844678409d838612bc025809d039633f491d81c6839709640e58ccb09563bc20e5c259039632f42a284992361072e09584a31a62096408f836d0393185c6b3409d895e012c0e481cb19e632ac68484470139072e637861119e907260e28c6f050d071e12c836d19e107166b0806b1b2d070e257804b095a32ca0e0ced3012106f606790e082c3151401580e3022a0b8c22383d31c3e000a083c0e3020d05563088d2503163332048c091187d053628e91ee815f159c546409180c605ac1a5806301222fac0578155029a08948e28c450b7a09fc87287710f52092497a823082ab02448e28c450b7a30c45f5813f17f1053681f8c38827f038c87080f384fe033a057c06301222fac60b80f317122fac1128c39005e068c12080ae8213096c2de83c3083a46dc6f7918f0fae1b1c35f87e30f1232241ed845b0ad618ca079cc1717f2038c618844701d3045417180f304dd034661891a901631f7c3ad90d2812305ac1a5809117d602c40b0803b18622d7c5b18ea501a2035607480f108f23a8480581a5226103465fc8029088e00ec75280df04c6085c62185f1022a170413f80cf07a614f48b98b6f03b62dcc2b18c4902820144068915523121dfc28e91e71676296c3fd8582819f045422387df0fba1d6c3c18fef000600341178351046902c66218c3116be2d8c2f88c3907da05840e18263042e373c02a8dd30072161c08480cf0506074c2ac80b11e2640e2048cc1718622fac09f8c4280c7018c025809101aa2e240e240d599f2324406a81c51dea40ac6c48d1f13b6357206accc71aee357487087d70fc6432c06a8d84812330fc025c04b1da6301a025c04b00c501e60d180ae80973a6c00b8b6317d62d7c025801704463a6c5af8b631872024409a80ed085a01e44e481951882312409e90cb0fd21f9a048ce9b18722fe4618844700520f3c3eb87e321960242031c14d00c6055461f8d87039633e20aace0b0142301c5f58155182e06d601d91aa82ab382c6218c3102aa04d40da870918922d8c2168046836b151401582370b8209fc60e87ab0f2e1f6c40e83d303f210fc3b041559c1605520a6c14d053a071c76980a0829b05346a28c3f206a06360e48d86829b06342058e9b19d2329c6328cfd1c0233740a68cff031606d20a6c40b1c0233742a1814c831b05846218c070256128c69881c083030cb40ed4157842e098c752818d0302055c6e482c507324bca031c1bd00c6071c14e8e0b014106f60de8cf9037a018c61f8d8703973bd40e4c6111b1106f60de8062833b04d40ce41bd9c1617c46038c27188630e42b383ed1c1630e409a8b6308e610b40768eab13563bf46208b7925b1018e03181bd038f0a740e2c01719f106f60e286190379071614e80a0837f0a7400b41bd853a3a6c4f940a1802e301a031c063037e07146bb81c50b9a30fc81a8c7f1972354405083f51daa00a40de41c5838a071c6a08fe519ed071e61c81c5838a40d40d941c5984e310c0e1cbeb17f23b5422380290fca1f641e9853d0a8a305c1318b6f0383185c62441bf80c606fc61990351a7106fe0318c311a6e06d67f28cf080c7018c6bb80631b0e06d403185f10ace06fa0dec7e50a8a06f20dfc4511b120fb404a8541162a449c58b406380c606d20dec7d907a5018e0318e9b035d018e5f58bf9188630e403190e0836b06d46b586111ad106d66188e9b19e106ce00b8ce8835f33fc3088cfc833b2724711419384c6064a0ccc3912325065e06f8ea483273b0c7ed419183222b2a0c7c281079d04fe13f813e831715140a640a581da10b409a8dff0606004c7e3408785c6048c05289e5010e0bb4179810d05fa48ca0c3cf371c2603b40998dff07f227240ca8fc7041e0e5c830418380d6005a075c6f9108501d609a8f3a80970fac79080eb044604ac02580752372) (q (ReplayFast.packedGroup 6 0x5602880a504c6085c03380910016301c28c80210886038c08b80151e62427417086bd00f2000a00ac00b180e019c048811701c6146422185f11886438482286ed0e4e1f5c620845905c21f8c0ed911703a63b547c9801507be30e2054c15f04922efc40640a580ce02440058c070a3200842218c45014316f40af880d10121d6c3ed83cf000a09fc089409b8a320292046cc43011302c41e640518042002c050809b00a2110c054808d023a40d428c84431a4a02240af848f101a202440b875b0fb61fb41a083cf046e4962054ccdd206a33fc2de86c9001d026e050802100a202a428c8443206a02b404d905701631f746f8815e8137026c66640ada06a14646598d25014b1b24864405181420144010806703822f045e28d1f206a2e246c481091aed028605080208137045c0718443072901c6058905680a3008400580a1206a0144705818d088606bc28c811d013601c4692409ba5be1b2487d4051814240d405280a90136184466680511a4902a681a800b194e33740bd8cfe814b019c03181c1198e361c0b08d1e8143019c0488c17011b110c038c02b031d01662b389fc8043008402c829d0c9e002c03385f1186233c45d790351ac6047436480711712356488e8d5f0952421c096808f02c6057486880fb04fe277a02cc059011a12bc00582171862114465e8cf104c240d47bb85191ac6027622286c904922a4c1468a90811b019c04880ab1ab90166010800b186232f46788d15206a14640778d6280a3038c22280e88043019c0e08d5c8017005c010816b00ce023402b801d001617c401ec299009500862f88021001600f4046816b00ce015c00e84af08a20144248850b013a110c0128263095e085c3cd85271522016485c409d807a17c4010800b02d6019c0468057003a12bc22880510a1610741318cbd042e170422281210f3641cc293895480a3098c2578cc9042e0a64222879b1b1e01442938e8d1efe3652046c017007a12bc005802102d6019c2f8808d088640d400e8c4104c6142c10b82990f3605040288527166a012c228408d9986002a01ec16b00ce018c02b801d0016008400b8e0704c6085c3cd803c8017027400b84010015022620e85bd0d9202a2005c09d00ce05ac02b806300160f0c01080891b220234692408988860f0c2de86c9001e34842858aa4801f152482b825b1055002e04e80171ac6002c2008d148017005c033816b00ae018c36485bd0042357c2488baf001e32f407681331392065409e800a801f142c24884450246009c1718aa5001e022204ec1bf013a0f0c0b58067004202846208063188a142c22185bd0d922a92050cc6f002d02763278d3702d6019c6b185bd186200846af801d013a3574285849104be07446028805197a465c0da8d58813b05ac033801d186202745d78200813b358c12f841d197a184c0218d670ed61d8c09583b50a4a1d6c3b7819b027a09fc0a440798f0e130a010c06702d6008403c808b8802005a03cc07920fa022c0b580670042005c81a805700c605cc04dcccb1a4605ec6cb408b82d6019c01080170b16054c00b903502a901e6033816b0042005c0b9816b00ce008400b8071a06a2e7a005c41d0015015609183648093096c05f403f94be0302016c41301cd008601f807d007e0074024805500e241f400b85f10532358c2208d59197a0084222812104fe092c8ac876b0ec61d9c3ad876f0f02184c82590e5005a359a02ac05500e3162c008801680ab17c400b8d5d088214840384049803a00fc02480550886009425785f1002e012c10b845100f200ec75280df002231bc1e782630f361f743f087fd0eda3d6466882471e8101e600b8217090a0fb48ff8c6f149e00e4131879b0b0e014458b85971631015625780171ac2012c10b8cbd08a21114090805500763a943088d6304c61e6c0288d670a2e1a4c89240559ac217c41f68d5923fe159c01c8587162d0126327803f003a012400b82170096015420f803b0312004463782630f3601e430b8d8c80f3098c7528217093a148420481571cf230540c040558096005c10b83ed032631ba025cb75002d01266ae815b1aba14842f88070807f06fc048801d007e40fc01d8c31002e310c2218217036a3a945fc80df21c21f743fe8611188a098c3cd8c490282145c246403f8c9e024400e803f09c630e483e8c31002e09fc2f88299188a16f40178b5d16c22d8c20e8bf91f321f7c3eb85050ede1f8c824806d19120f6c2498495010a117c2b587770eea1f2c3c686c50a8e05142ea8375046e012201fc091095e17c45b18c31002e0fb461c8c431e06110c10b8567061601542c380ed08a22c5a016c00d027a0ed42918f5c803b00741a5801d180e33740e18cfd19e201e45c48cf6803b005c01f804b003a0274809401d809600fc00e802d1aba01e46bb80ed007607f203cc02f1f020042025c091007e007461883c30116124483e8c40807f00740168c1701da347c20e85f1024a09fc2e081271e7e41f4259843f1a42493c7b18491110e40c200ec01d180e00b467c8ca7007e337200ec017009600b400e8cb3013a026a00ec04b003a072c01f807880cb111404d87630ece1da43f187811be2019406f8f2107d609b46ac8d63191211ec0b24079805a0074025858b09e5012e00e802d014202445fc8445182e088c0258c4503ca) (ReplayFast.packedGroup 6 0xb467d8015171e2e2c0468ce904ee01b4653812d0952031c81c80e1016101b6006807f19f200bc0188cff005a33ec212841721c21f5c254876f0fc618840368c8903ea340a046c21d084a380413082cf05920fdc1fc83c7050a3dd461483350dee2e345218202810700340188cff19fa020c30f8ce88107003400a807f006233fc67c8cf107a2337467e803119fe33c41e687dd1be21ff42218b8f171609847008f77042e05d41f983f707f204441f6919f007633ec75280df1eb2340c37b8ec1059e2ce4614407f9da6002c00680151a01007625182d2802b0034033803119e2301c637834a801b003400a9035010601fc00e408989460b4c22b816c802b0054041c031001b01fc006407b811e02cc0968f1880ef128c04790391e31008628985191b0900760058d4c801b0034769801c801b39c400e8ed3001a005603d800b188d003600e8ed3003a01ec0068c45002a193c01084251d420574805808f025e2d8c0a58ffb07a20fe460b860b1e764b52010c07b003a003462280771872211c01040779882019c86587e50f52020c80581a10201008603d8c451886008430e8c48804301ec621800d16c6193c00e8067094604bc0478ea1201601dc010903915ee05a4264844d0896134c8e4833b0d421d2c05c8e2b034e38a2010c4a3025e023c750807720722bdc0b4844d0896472479383110d423b3c05c814707da06ac471400d802a193c00e807b17f23114071844721c21f7c3ee875b0f26008462085130286045480f872702fe00341a4835d215900865fc80e3088e43843ee87fd16c6109401083f90112310c0a68c4902721f5437b845901b22ce42448e110d224a5a044c3f9084a038c3eb87e3108e30e41ed85650c1209d42df80ce80432fe421284a305a616ec87087dd0ffa1f5c3f184470052038c0108c3907b632242b284590272312428e814d091a310c34882230b6a14f4031c249226d00865b188471886053462481390a3e1bdc22c846309123b34348874a802b00747698014803b002c0108d4d0042351403d801d0042309c0318d4b088614643278bab023a1b240af804921f620344048d0d0a821d6c3ed8d49079e211c0008d41240e09246a3807189520eea031c01d004202bc6a54021803a01ec0108c3f00c6019c038407d87a2347a031cd89198e00a4071809521c21f7c3ee875b0f06045480f8727001a03fc1308b730a7a16fc12481a92159008600e806300ce0084038c08f025a029c2548f77207204341a386371c063d7c77940218042333408b80e3088614640ff901f21923e6439383ef001a1f7c3ad836706aa08ca010c519088600840448ccb022e0292010c223088614640f4809b1966008413087f480c701ec0058c47003a110c03d840f188a018c620841b092206c461c884701b6310a031c4430a320b5c2dd808d16ba2d842218519108e30e420b811d0d92057c01080b721f6201424a84930a8e14fc3f187ef07b6209c8c3401d9a6e35746b18067002a00746af8143014e14a428c8cbd08a2038c22289a5019a289200ec00b1aca0074212808f095241440969087102e0fe481c815d1ff60d7c59c8e0319ae275200ec519197a114403182170039018e28c80ef1a290076130809d1eed005603d8c308017002c00a807100ce007403e8062803b0284051801d00e2002c6538cf100523d1c3ef875b1c1e09bc66e40a3802a01c400580a319d101f603e8ce8803b028400e807100163474051c61519fd007600e807180fe005403380a300e232dc37780e30b8206f2038c0711a3a028202cc519025a382c206811d13b214a484384f700b102de1e190311dc101c603f80151a9601c400a8067014616f465b80e30dde06f2057c09b196d01c60508e0b014202bc0518015174e2eac6a28443210e12a40b1815d016201c468640b1811e04b40638f3b077e492418b8f27034a0c72057c00b00ce029a051c015036d028600a800b0409024617e80f480b304b404780f8803b00540058ce8802b005403d801c802300446b1401f98de358a00ec0a100b2005402b8067003a007c0058cf1042e0094048803b0b8209fc0518cf908860f3c3ef875b015e11e2051c29d0c9e3a945c780d48123002c678801500ae019c00e82630b1617c467b83ed187a159c76a8a530fca1f642cd91b0803f0054033800b0122005402b8067003a0164131800b19e2329c22385c104fe43843ef87d70fba1d6c3f187831daa33dc01d8217032e0094051801f015f0684123822e81430054033800b012300446784059802a019c0058c6f19e101462228cbc8043057c0548809000a40ba00ac0510042005402c80911eee04b481a85190886028466680e321c2170407940a58a321b2486490fb0a82332a048cf77025a002c81a8cff0b7a3ddc088844304c2329c01490e10fba1e0c5b986c90a7a01e6124928880b30054028802100ce018c81a80ab1eee36242de812d015604fc663401580a217c40528299002a2fe402880a504c6085c03380910016301c0108443095e2d8c14e864f078610742f8808f023a016401d918b0b8241cc620816f00f102b63ef87dd0eb637c4117823506b2130a03cc4a9042e3a940788317207202cc0b18199058901660058c0700ce024408e8c430a3212bc2f88c3907da30f476a856700b202bc3f28b17100e02dc2618367158d)))) (q (q (ReplayFast.packedGroup 6 0x2c013401f80163ddc00f812d18c1007e00580ab192240d464b86c91eee044464282611f3200a422487df0fba14143c185bf049228bc2ea400d801631940068c71003e10045f5401f8016007c0068c7118ca32140259294803f002c2c584e4801b002c632801f0016326c0068c97001640d45f5800f190a011c0058b7b085a3d5c630400d8016326c0058c8500561524006401f801631940108e9b17d6007c0114021801600846308c91001e325c013c17b190900860058b7b004232440138523000e324c0188c97001604c4642402780162dec01080ed076a067c0998beb001e008e64b806b19090086292819c803f002c632810f001d00660058006801f002c01880078032004c0038c9919223214221800f18c2048c81a8c970d9200dc6388f990fba37c420084c30a323192007cc85088640d464b85bd0d92003c2088c708033001c00c8beb000e324464282b118c100660038beb190a004c6378007190a2fac00c8c9117d6319408d8443026d00660038c91190a110c009907d192600f40dd8c708027004c0038c7d192232646428443003e114400b8c650042318463e8c99003231c413386ef052a11d4537401f800e32440098c7d1932005c632801f0043185464b401f8dde0a5402c401382ee001e03780170026007c0828cf91a8a35742288007012a1034773806100be14a4010804d073e2be200fc1051a3a007a009c0170025006e0408c168027004c0038d370026001c9148d628027004c00d8d4d174e309c6748bab081a0474773805f0082351c6bc84910b8202dc69b401b8026006c28c839f0046009c20680611dce017c026852908a22be404a8050804f0e7c08e813b17f211140718451131602644fa401980320152011cd1d002630c40098c47003604741e184430b82008c61c841520e63b9c6204023806a3e8c8d381ed08f1006e0098c071a02006c65384450246383c66e80271dce33ec28585c104f2068c0568f4719e1006600c87848037004c68e8c068027004c00d808119e1006e129922d0035007e0038d5c80331d6c85540158efe1ea4823809e80270abc69b40118062358a006c5bf00c5002e00580110026003400a8ccf002e40d46238d65007a349c00c8d8b0886049412c83048033005c0768bd7085a04d44cf80471b410056008800b1aca111c009800d002e40d4623811f1aca005c81a8137188d004e008800b1aca004c00b800c802700440058d9d00260044006800b002a40ac1e88d26802b0054009800d0022002c6c58ccf02f6022c6934015802a004e008800d001636746b28183188d004601880131ac6003400f907d0026003400b8011205634940158e1307e600646c48bcf17a2364405e8d7d0076061a00fc00d0026358c00880191b12110c6668451003e022c6928ccd00520f3c3ee8783025212a4043401f80260064008800d1b22081c0118d7c802700340df800d0022004c017907d0c9e042c065801e806f0254024401f80721b2401b85bf003e0254007401f997a358400f81e6806f345465992df005216fc03c402f81160032004c6210011007e96f85431a29004e00c8011001a00bc01b83f7003e162c094911b08de015c0b5801704460a7420086410026149c74686df00721b245a08a65010a1ddc3d081b907a2357c22e8d58807301f46ae401384463ca488d91fb076a386c14292d525821a64009810d21a20d4a00fc00d002204a400c803707ee446c8fd83f907e600bc1f680170802035c1e08451003e149c74686df164612d496f8b24803f0ed42438f030512007a01bd0bd001900be00680110032008e2108129002e42f4697803b07ee0fe40c48f3722364b5400f852723720c5c2bf804501a6183c71d8102803f3d0c075860a8033004400ace9b0019004600680170032019c006801118de2ebc14e864f002a07141118dff1e523a0c01c8037059e09c45d78644802b358c076858b009634542a180151aba05e401181f90d923c6a00ac58b01da04d44cf8a191acd00460338015001a0714423801100d632f46ac8417005e007c68a803f00ca357201fc00d108e35640178067039e109407b401f908e01ac6ac83c5175e088c794829d0c9e05444ee8f4b0b7e010c0e78275050a1dac3b18dc90eb641547528231091e053c0098b5a802b0034033858b18de32f400a8d1500ce007c2a1822a802b2ebc14e864f002900660068c3116c62d7c6228017007e103c61f801917f201b462182231bfe3a0c7a5827524f202d460b406d988a103c61f801917f20034618858b009601fa00cc00d002e30c41e18b5f16c600a487087d70fc601b46218223108e30e47948417005e02f41ec83db188211642b2842520aa123c0a782d7074e141c78085fd0026006404981f680db01b4618403f801a005c6228b5f16c630c404180ed085a04d40ce8c41133e3bf44e48c49032a2f2401f8c431712088c61c8dff1e5246dc0098f2700ea305a01fc0ed012e005c14e816b0b161504349804b007e0f044d88b091686021419280c30eee1e2c0724083801a30c45fc90e10fae1f8c0418c43108e30e420b802f21960f6462084590a421094863408398623114006806d80da01fe1e88c1680db162c00b8b5f16c6005610b8166801b00340058d01001a33c40188cff07a23374006807f19f2020c4238cf7005e33c40188cff0b7e) (ReplayFast.packedGroup 5 0xe0b5800b00320004018800280173b4c000803500de001c0d6816b0482002c226844b00120bdc75b840900360e7c00f8b631f960e046208021022200747508423205230e422e807704d22a0a010c00102d6001c0048eb70812112c226803505ee2d8c7e5802108460072010c00102d6001c0048eb70812112c226803505ee2d8c7e58381188201bc04b8c392322117400a826913a5007e0b580090102006e000806f0482001c21f8c2700230464182400b835a001c8ba800100de090421f816b04d2002c08c83050011000e75b8002801709040b58bf9184e0b8c083839f013229da004c00b003200247698c3080130024678806f010234da005c0031a2a002c00d8c3080170024037803102e1000e004848b000632f421a829d035a04b402e90b104d5000e6788007087e038c1718115049a0e7c00187850eb61f1c1b980811862002c364801e801700448558d648013002c6424007800201bc0048006802b04bc5fc4007800201bc0038021184e34dc0128eb703660064123811900b61d9c3ed816d21c232da003c007000201bc00b81710032001c11e800100de005c0b6808125f233c2003c021188e001c30c8c42800f000403780210046305c62382790b8230c475b8017180e006401a8555000e1b547e991031f3a27c46208073046e0444289839f02da2fe401480e3088e00543c8900d02fd001e000806f0042311c13c8c311d6e005c6038019000e05b45fc83bd01c6111c4cc8aa7170a452c0488292804700640108c47004208e461890ab0f561e5c3c080011d6e186c62486d5035a00040108c311d6e01bc00b8c0702da2fe4029853d00d100867698013801600040378013000201bc004c0311d6e358c0048d36803f3b4c6ae401b800201bc6518d371c1e358c004cee70011003600d8d0c800f309c1d28c488003003400b80010695001606783ce8003002c011800b095e001c0188c97001a31f40c2800b003e003463e84af000e00c464b85bf002e319428c8847043a3234642809b088631840108f47000a00040168c93073e0474054812d00f60a944e040218016003400b8c65003e12bc0038031192e32144238c8d0136318463e823f0b7e2dec5bb87df0fae1d6c8cb80711925007e00584af000e00c464b800d18fa31c40be8c84801b002c642801f17d6091c005802118c2007c5f5800d05d10086005801f17d600340108c9700620c1421f816d000d0036005801f17d6046400640218016007c5f580331909007e005801f18e240d464b802118c2009c0058e0b19221b24062834101ba4142013c00b0a923212010c00b003e31c481a8c970042008e7698c908043)) (q (ReplayFast.packedGroup 3 0x8c000401b87020002002c0050365005e75b8000802b0014674401188460002007c40901110036002801680173b4c007400580de0002001c00302d6000400e801f001a002c0b580050011002e00d800100de002a002c0150036001c21f801117f200a40188c470042170413c80e300090056010801b000e10fc0b58009002a2d8c08c804e802b05ac0038009012e006c00082f9087e00d4037800b0022005423c808f1d423cec92b4023a4422eea010c01b000201bc613816b00120464003843f00160c1200fceb700110036769800100de003200ec16b000200240078eb6803700040b58ca30011002e123823b184d) (q (ReplayFast.packedGroup 2 0xc6034005802a0012003c00d001100060008ca6800b000c0024001800e00040068018800334bc0068009002e004c00880070002003a00cc00319ed005611e8c06800f00340018009000e10fc00b80311a02105400a8b8f171600642048e0b08ae301c00d823d004a442467d87df08ba1d6c0648f848003) (ReplayFast.packedGroup 0 0x1e002c00680030012001c0028d7f0001003e00b80068013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34304 : (runProg 6 (evenMask 217) (s34304,get4 s34304 0) p34304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h40 h44 h56 h66 h68 h77 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s34304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1012 u4 4),(R Z5155 u36 36),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1898 101),Z6915,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2851⟩,⟨⟨(R u8 Z367 8),Z4124,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1173,(R Z5454 u36 36),Z1173,Z1173⟩,⟨(R u44 Z2236 44),Z7114,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u77 Z656 77),Z4404,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u91 Z1381 91),Z5731,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2431,(R (R Z7466 u40 40) u104 104),Z2431,Z2431⟩,Z3253⟩,⟨⟨Z804,Z4704,Z804,Z804⟩,⟨(R u27 Z1565 27),(R (R Z6202 u40 40) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2641,(R (R Z7775 u40 40) u104 104),Z2641,Z2641⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1033,(R Z5212 u36 36),Z1033,Z1033⟩,⟨(R u101 Z1996 101),Z6957,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u56 Z2874 56)⟩,⟨⟨Z482,Z4192,Z482,Z482⟩,⟨Z1203,Z5514,Z1203,Z1203⟩,⟨(R u101 Z2310 101),Z7168,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3102 u108 108)⟩,⟨⟨Z689,(R Z4476 u36 36),Z689,Z689⟩,⟨(R u27 Z1398 27),(R Z5765 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2465,(R (R Z7541 u40 40) u104 104),Z2465,Z2465⟩,Z3274⟩,⟨⟨Z830,(R Z5018 u36 36),Z830,Z830⟩,⟨(R u30 Z1621 30),(R Z6454 u98 98),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2675,(R (R Z7817 u40 40) u104 104),Z2675,Z2675⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5358,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u44 Z2119 44),(R (R Z7011 u40 40) u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z511 u66 66),Z4264,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1232,Z5600,Z1232,Z1232⟩,⟨(R Z2354 u38 38),(R Z7253 u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u30 Z3173 30)⟩,⟨⟨Z732,Z4548,Z732,Z732⟩,⟨Z1447,Z5821,Z1447,Z1447⟩,⟨Z2553,(R (R Z7652 u40 40) u104 104),Z2553,Z2553⟩,Z3300⟩,⟨⟨Z911,Z5077,Z911,Z911⟩,⟨(R Z1658 u94 94),(R (R Z6605 u40 40) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u37 (R u21 Z2716 21) 37),Z3575⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3883,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1133,Z5395,Z1133,Z1133⟩,⟨Z2188,(R (R Z7045 u40 40) u104 104),Z2188,Z2188⟩,(R u57 Z2952 57)⟩,⟨⟨Z566,Z4336,Z566,Z566⟩,⟨Z1307,(R Z5669 u36 36),Z1307,Z1307⟩,⟨Z2381,Z7408,Z2381,Z2381⟩,(R Z3209 u94 94)⟩,⟨⟨(R u77 Z765 77),Z4620,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u30 Z1513 30),(R (R Z6071 u40 40) u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2592 u98 98),(R (R (R Z7744 u40 40) u98 98) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3341⟩,⟨⟨(R u27 Z945 27),Z5116,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1811,Z6690,Z1811,Z1811⟩,Z2798,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3745,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1016,Z5165,Z1016,Z1016⟩,⟨(R u101 Z1939 101),Z6940,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R Z2855 u120 120)⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1183,(R Z5465 u36 36),Z1183,Z1183⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z7134 u98 98),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4424,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u91 Z1385 91),Z5740,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,Z7483,Z2435,Z2435⟩,Z3260⟩,⟨⟨Z810,Z4732,Z810,Z810⟩,⟨(R u91 Z1580 91),(R (R Z6317 u40 40) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,(R (R Z7805 u40 40) u104 104),Z2646,Z2646⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1044 21),Z5295,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z2000 101),Z6976,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u56 (R Z2882 u40 40) 56)⟩,⟨⟨Z486,Z4208,Z486,Z486⟩,⟨(R u8 Z1209 8),Z5534,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 (R u77 Z2317 77) 101),Z7196,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u77 Z699 77),Z4492,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u27 Z1403 27),(R Z5774 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7545 u40 40) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u65 Z872 65),Z5029,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1640,(R (R Z6463 u40 40) u104 104),Z1640,Z1640⟩,⟨Z2682,Z7849,Z2682,Z2682⟩,Z3519⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3854,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5365,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z2135,(R (R Z7015 u40 40) u104 104),Z2135,Z2135⟩,(R u121 Z2940 121)⟩,⟨⟨Z534,Z4284,Z534,Z534⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5615 u36 36),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2366,(R (R Z7267 u40 40) u104 104),Z2366,Z2366⟩,(R u30 Z3178 30)⟩,⟨⟨(R u77 Z751 77),(R Z4568 u36 36),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u30 Z1501 30),Z5850,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2560,(R (R Z7663 u40 40) u104 104),Z2560,Z2560⟩,Z3309⟩,⟨⟨Z918,Z5083,Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6610 u40 40) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2738 101),Z3604⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4060,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5405,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R Z2217 u108 108),Z7078,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z593 68),Z4352,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1348,Z5684,Z1348,Z1348⟩,⟨Z2392,(R (R Z7426 u40 40) u104 104),Z2392,Z2392⟩,Z3232⟩,⟨⟨Z775,Z4644,Z775,Z775⟩,⟨(R u30 Z1519 30),Z6086,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2604,(R Z7755 u98 98),Z2604,Z2604⟩,Z3376⟩,⟨⟨(R u91 Z970 91),Z5124,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1817,(R Z6891 u98 98),Z1817,Z1817⟩,(R Z2802 u120 120),Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3750,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1022,Z5176,Z1022,Z1022⟩,⟨Z1958,Z6947,Z1958,Z1958⟩,(R u56 Z2860 56)⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1195 u85 85),Z5474,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z7146 u40 40) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3052⟩,⟨⟨Z671,Z4440,Z671,Z671⟩,⟨(R u91 Z1390 91),(R Z5753 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2441 44),Z7509,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3265⟩,⟨⟨Z819,Z4980,Z819,Z819⟩,⟨(R u91 Z1590 91),Z6326,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,(R (R Z7809 u40 40) u104 104),Z2651,Z2651⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5324,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2093 121),(R (R (R Z6993 u40 40) u98 98) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2916 57)⟩,⟨⟨Z497,Z4228,Z497,Z497⟩,⟨(R u56 Z1216 56),Z5574,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2339,(R Z7205 u98 98),Z2339,Z2339⟩,(R u121 Z3138 121)⟩,⟨⟨(R u77 Z706 77),Z4512,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u91 Z1424 91),Z5793,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2490 57),Z7563,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u56 Z3282 56)⟩,⟨⟨Z896,Z5044,Z896,Z896⟩,⟨Z1650,(R Z6554 u98 98),Z1650,Z1650⟩,Z2689,Z3525⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3861,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1108,(R Z5376 u36 36),Z1108,Z1108⟩,⟨(R (R Z2165 u98 98) u108 108),Z7025,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z548 91),Z4304,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5630,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2371,(R (R Z7271 u40 40) u104 104),Z2371,Z2371⟩,Z3195⟩,⟨⟨Z755,(R Z4588 u36 36),Z755,Z755⟩,⟨(R u30 Z1505 30),Z5866,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2574,Z7674,Z2574,Z2574⟩,(R Z3315 u120 120)⟩,⟨⟨Z927,Z5093,Z927,Z927⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6620 u40 40) u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u56 Z2766 56),Z3616⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4088,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5424,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2222,(R (R Z7087 u40 40) u104 104),Z2222,Z2222⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z605 68),Z4372,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1356 u94 94),Z5695,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2407,(R (R (R Z7445 u40 40) u98 98) u104 104),Z2407,Z2407⟩,Z3239⟩,⟨⟨(R u8 Z785 8),Z4664,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1525 30),Z6102,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2621,(R Z7762 u98 98),Z2621,Z2621⟩,Z3384⟩,⟨⟨(R u91 Z979 91),Z5129,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6902,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2806,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,Z5181,Z1028,Z1028⟩,⟨(R u37 Z1972 37),Z6953,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u56 Z2866 56)⟩,⟨⟨Z475,Z4172,Z475,Z475⟩,⟨Z1199,Z5493,Z1199,Z1199⟩,⟨(R u37 Z2290 37),(R (R Z7150 u40 40) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3096⟩,⟨⟨(R u30 Z685 30),Z4460,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1394,(R Z5758 u36 36),Z1394,Z1394⟩,⟨(R u44 Z2448 44),(R Z7528 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3270⟩,⟨⟨Z826,Z5003,Z826,Z826⟩,⟨(R u91 Z1597 91),(R (R Z6372 u40 40) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2658 56),(R (R Z7813 u40 40) u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3829,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u21 Z1096 21),Z5334,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2106 121),(R (R Z7001 u40 40) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z506 u66 66),Z4248,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5590,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2348,Z7232,Z2348,Z2348⟩,(R u121 Z3149 121)⟩,⟨⟨Z715,Z4528,Z715,Z715⟩,⟨(R u91 Z1428 91),Z5805,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),(R Z7646 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3293⟩,⟨⟨Z906,Z5067,Z906,Z906⟩,⟨(R Z1654 u94 94),(R (R Z6570 u40 40) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2699 u120 120),Z3564⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3868,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u30 Z1112 30),Z5383,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2170,Z7031,Z2170,Z2170⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z557 91),Z4320,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5654,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2377,Z7399,Z2377,Z2377⟩,Z3205⟩,⟨⟨Z760,Z4600,Z760,Z760⟩,⟨(R u30 Z1509 30),Z6046,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2585,(R (R (R Z7733 u40 40) u98 98) u104 104),Z2585,Z2585⟩,Z3325⟩,⟨⟨(R Z934 u66 66),Z5108,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1787 u36 36),(R (R Z6626 u40 40) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2786,Z3633⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4104,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1152 21),Z5436,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2229 44),Z7092,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u77 Z647 77),Z4388,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u27 Z1377 27),Z5718,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,(R (R Z7462 u40 40) u104 104),Z2418,Z2418⟩,Z3246⟩,⟨⟨(R u8 Z794 8),Z4684,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1558 27),(R (R Z6139 u40 40) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2630,(R (R Z7771 u40 40) u104 104),Z2630,Z2630⟩,Z3395⟩,⟨⟨Z989,(R Z5148 u36 36),Z989,Z989⟩,⟨(R u101 Z1892 101),(R (R Z6909 u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2824,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1013 u4 4),Z5159,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1899 101),Z6916,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2852⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u40 40),Z4128,(R (R u8 (R Z378 u4 4) 8) u40 40),(R (R u8 (R Z378 u4 4) 8) u40 40)⟩,⟨Z1180,Z5456,Z1180,Z1180⟩,⟨(R u44 Z2239 44),Z7116,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u77 Z657 77),Z4412,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u91 Z1382 91),Z5735,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2432,(R (R Z7467 u40 40) u104 104),Z2432,Z2432⟩,Z3257⟩,⟨⟨Z806,Z4708,Z806,Z806⟩,⟨(R u27 Z1566 27),(R (R Z6203 u40 40) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2642,Z7794,Z2642,Z2642⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u68 Z1034 68),(R Z5272 u36 36),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1997 101),(R Z6972 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u56 Z2877 56)⟩,⟨⟨Z483,Z4196,Z483,Z483⟩,⟨(R u8 Z1204 8),Z5525,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 (R u77 Z2311 77) 101),Z7188,(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u30 Z690 30),Z4480,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1399 27),(R Z5768 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2471,(R (R Z7542 u40 40) u104 104),Z2471,Z2471⟩,(R u56 Z3275 56)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5021,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u30 Z1622 30),(R Z6456 u98 98),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2676,Z7836,Z2676,Z2676⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3837,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1101 21),Z5360,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2128 44),(R (R Z7012 u40 40) u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u27 Z522 27),Z4268,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1238,Z5601,Z1238,Z1238⟩,⟨(R Z2355 u38 38),(R Z7255 u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u30 Z3174 30)⟩,⟨⟨Z733,Z4552,Z733,Z733⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5825,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2554,Z7658,Z2554,Z2554⟩,Z3302⟩,⟨⟨Z913,Z5079,Z913,Z913⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6606 u40 40) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u101 Z2729 101),Z3577⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3884,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1134,Z5397,Z1134,Z1134⟩,⟨Z2207,Z7047,Z2207,Z2207⟩,(R u57 Z2953 57)⟩,⟨⟨(R u44 Z578 44),Z4340,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u30 Z1324 30),(R Z5670 u36 36),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2382,Z7409,Z2382,Z2382⟩,(R Z3210 u94 94)⟩,⟨⟨(R u77 Z766 77),Z4624,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u30 Z1515 30),(R (R Z6072 u40 40) u104 104),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2593 u98 98),(R (R (R Z7745 u40 40) u98 98) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3372⟩,⟨⟨(R u27 Z954 27),(R Z5117 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,Z6696,Z1813,Z1813⟩,Z2799,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3746,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1018 68),Z5171,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1940 101),Z6941,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z2856 u120 120)⟩,⟨⟨(R Z429 u13 13),Z4140,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1184,(R Z5467 u36 36),Z1184,Z1184⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z7135 u98 98),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4428,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u91 Z1387 91),Z5750,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2436 44),(R Z7502 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3262⟩,⟨⟨Z813,Z4912,Z813,Z813⟩,⟨(R u91 Z1584 91),(R (R Z6318 u40 40) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,(R (R Z7806 u40 40) u104 104),Z2647,Z2647⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1057 21),Z5296,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z2009 u104 104),Z6977,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u56 (R Z2884 u40 40) 56)⟩,⟨⟨Z488,(R Z4216 u36 36),Z488,Z488⟩,⟨(R u56 Z1210 56),Z5535,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z7198,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u77 Z701 77),Z4496,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u91 Z1421 91),(R Z5776 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2485 u104 104),Z7555,(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R u56 Z3279 56)⟩,⟨⟨(R Z878 u85 85),Z5033,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1641,(R (R Z6464 u40 40) u104 104),Z1641,Z1641⟩,Z2683,Z3521⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3858,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u21 Z1105 21),Z5366,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2150,Z7022,Z2150,Z2150⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z541 91),Z4288,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5618,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2367,(R (R Z7268 u40 40) u104 104),Z2367,Z2367⟩,Z3186⟩,⟨⟨(R u77 Z752 77),(R Z4572 u36 36),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u30 Z1502 30),Z5851,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2563,(R (R Z7664 u40 40) u104 104),Z2563,Z2563⟩,(R Z3311 u120 120)⟩,⟨⟨Z920,Z5085,Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6614 u40 40) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 Z2740 101),Z3613⟩⟩,⟨⟨⟨(R u8 Z310 8),Z4068,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5409,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R Z2219 u108 108),Z7083,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z596 68),Z4360,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1353,Z5690,Z1353,Z1353⟩,⟨Z2395,Z7429,Z2395,Z2395⟩,Z3233⟩,⟨⟨Z777,Z4648,Z777,Z777⟩,⟨(R u30 Z1520 30),Z6088,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2606,(R Z7756 u98 98),Z2606,Z2606⟩,Z3378⟩,⟨⟨(R u91 Z971 91),Z5125,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u68 Z1854 68),(R (R Z6893 u40 40) u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2803 u120 120),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1025 68),Z5177,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1969 37),(R Z6949 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u56 Z2861 56)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4160,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1196 u85 85),Z5479,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2281 37),(R (R Z7147 u40 40) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u44 Z3069 44)⟩,⟨⟨Z682,Z4444,Z682,Z682⟩,⟨(R u91 Z1391 91),(R Z5754 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2442 44),Z7510,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u56 Z3266 56)⟩,⟨⟨Z822,Z4988,Z822,Z822⟩,⟨(R u91 Z1591 91),Z6328,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2652 56),(R (R Z7810 u40 40) u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5329,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2096 121),(R Z6995 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2929 57)⟩,⟨⟨Z498,Z4232,Z498,Z498⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5587,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2341,(R (R Z7207 u40 40) u104 104),Z2341,Z2341⟩,(R u121 Z3142 121)⟩,⟨⟨Z708,(R Z4516 u36 36),Z708,Z708⟩,⟨(R u91 Z1425 91),Z5796,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2516 121),Z7564,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3283⟩,⟨⟨Z898,Z5058,Z898,Z898⟩,⟨Z1651,(R Z6556 u98 98),Z1651,Z1651⟩,Z2693,Z3536⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3862,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u30 Z1109 30),(R Z5377 u36 36),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z2167 u98 98) u108 108),Z7026,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z550 91),Z4308,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5636,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2372,Z7279,Z2372,Z2372⟩,Z3196⟩,⟨⟨Z757,Z4592,Z757,Z757⟩,⟨(R u30 Z1506 30),Z5872,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2578,Z7675,Z2578,Z2578⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z930 u66 66),Z5094,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1737 u38 38),(R (R Z6621 u40 40) u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u56 Z2768 56),Z3619⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4092,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1147 u94 94),Z5430,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 Z2224 44),Z7089,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z608 68),Z4376,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1358 u94 94),Z5699,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2414,(R Z7449 u98 98),Z2414,Z2414⟩,Z3240⟩,⟨⟨(R u8 Z786 8),Z4668,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1526 30),Z6104,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2623,(R Z7763 u98 98),Z2623,Z2623⟩,Z3385⟩,⟨⟨(R u91 Z980 91),Z5135,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1889 101),Z6903,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 Z2811 56),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1029 68),Z5184,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1973 37),Z6954,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u56 Z2868 56)⟩,⟨⟨Z478,Z4180,Z478,Z478⟩,⟨(R Z1200 u85 85),Z5496,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2299 u13 13),(R (R Z7151 u40 40) u104 104),(R Z2299 u13 13),(R Z2299 u13 13)⟩,(R Z3099 u108 108)⟩,⟨⟨Z686,Z4464,Z686,Z686⟩,⟨(R u27 Z1395 27),(R Z5759 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2451,(R (R Z7531 u40 40) u104 104),Z2451,Z2451⟩,Z3271⟩,⟨⟨(R Z827 u72 72),Z5010,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),Z6378,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2660 56),(R (R Z7814 u40 40) u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3496⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5354,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u121 Z2109 121),Z7005,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z507 u66 66),Z4252,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5591,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R Z2350 u38 38),Z7235,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3155⟩,⟨⟨(R Z723 u94 94),Z4532,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1429 91),Z5808,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2537,(R Z7648 u98 98),Z2537,Z2537⟩,Z3294⟩,⟨⟨Z908,Z5070,Z908,Z908⟩,⟨(R Z1655 u94 94),(R (R Z6572 u40 40) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2700,Z3568⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3875,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u30 Z1113 30),Z5387,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u44 Z2172 44),Z7032,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z558 91),Z4324,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5655,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2378,(R Z7401 u98 98),Z2378,Z2378⟩,(R Z3206 u94 94)⟩,⟨⟨(R u77 Z761 77),Z4604,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u30 Z1510 30),Z6048,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2588 u98 98),(R Z7737 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3326⟩,⟨⟨(R Z935 u66 66),Z5109,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R Z1788 u36 36),(R (R Z6628 u40 40) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2788,Z3635⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4112,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1158,Z5441,Z1158,Z1158⟩,⟨(R u44 Z2230 44),(R Z7108 u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u77 Z648 77),Z4392,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u91 Z1378 91),Z5723,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,(R (R Z7463 u40 40) u104 104),Z2427,Z2427⟩,Z3247⟩,⟨⟨(R u8 Z795 8),Z4688,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1559 27),(R (R Z6140 u40 40) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2632,(R (R Z7772 u40 40) u104 104),Z2632,Z2632⟩,Z3399⟩,⟨⟨Z1002,(R Z5150 u36 36),Z1002,Z1002⟩,⟨(R u101 Z1894 101),Z6911,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2832,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1014 u4 4),Z5162,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1901 101),Z6932,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2853 u120 120)⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u40 40),Z4132,(R (R u8 (R Z379 u4 4) 8) u40 40),(R (R u8 (R Z379 u4 4) 8) u40 40)⟩,⟨Z1181,Z5457,Z1181,Z1181⟩,⟨(R u44 Z2242 44),(R (R (R Z7129 u40 40) u98 98) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u77 Z660 77),Z4416,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u91 Z1383 91),Z5736,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2433,Z7475,Z2433,Z2433⟩,Z3258⟩,⟨⟨Z807,Z4724,Z807,Z807⟩,⟨(R u27 Z1571 27),(R (R Z6204 u40 40) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,(R (R Z7803 u40 40) u104 104),Z2644,Z2644⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u68 Z1035 68),Z5278,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1998 101),Z6973,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u56 (R Z2880 u40 40) 56)⟩,⟨⟨Z484,Z4200,Z484,Z484⟩,⟨(R u8 Z1207 8),Z5529,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2313 101),(R Z7192 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3105⟩,⟨⟨(R u30 Z691 30),Z4484,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1400 27),(R Z5771 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2477,(R (R Z7543 u40 40) u104 104),Z2477,Z2477⟩,Z3276⟩,⟨⟨(R u65 Z859 65),Z5022,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,(R (R Z6461 u40 40) u104 104),Z1626,Z1626⟩,⟨Z2677,Z7840,Z2677,Z2677⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3839,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1102 21),Z5361,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2130 44),(R (R Z7013 u40 40) u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u27 Z528 27),Z4272,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1248 u72 72),Z5606,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2356,(R (R Z7257 u40 40) u104 104),Z2356,Z2356⟩,Z3175⟩,⟨⟨(R Z747 u13 13),(R Z4556 u36 36),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u77 Z1489 77),Z5841,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨Z2557,(R (R Z7661 u40 40) u104 104),Z2557,Z2557⟩,Z3303⟩,⟨⟨Z914,Z5081,Z914,Z914⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6607 u40 40) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 Z2732 101),Z3602⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3886,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1137,Z5401,Z1137,Z1137⟩,⟨Z2211,(R (R Z7074 u40 40) u104 104),Z2211,Z2211⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z586 u4 4),Z4344,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1331,Z5673,Z1331,Z1331⟩,⟨Z2388,(R Z7424 u98 98),Z2388,Z2388⟩,Z3211⟩,⟨⟨Z768,Z4628,Z768,Z768⟩,⟨(R u30 Z1516 30),Z6078,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2594,(R (R (R Z7746 u40 40) u98 98) u104 104),Z2594,Z2594⟩,Z3373⟩,⟨⟨(R u91 Z964 91),Z5118,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1814,Z6884,Z1814,Z1814⟩,(R Z2800 u120 120),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3747,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1019,Z5172,Z1019,Z1019⟩,⟨(R u101 Z1941 101),Z6942,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1193,(R Z5468 u36 36),Z1193,Z1193⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7137 u40 40) u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R Z4432 u36 36),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u91 Z1388 91),Z5751,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,(R (R Z7504 u40 40) u104 104),Z2438,Z2438⟩,Z3263⟩,⟨⟨Z815,Z4953,Z815,Z815⟩,⟨(R u91 Z1585 91),(R (R Z6319 u40 40) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2648 56),(R (R Z7807 u40 40) u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3460⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5297,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2076 57),Z6979,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u56 (R Z2885 u40 40) 56)⟩,⟨⟨Z491,Z4220,Z491,Z491⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5552,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u101 (R u77 Z2322 77) 101),Z7199,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u77 Z702 77),Z4504,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u91 Z1422 91),(R Z5780 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7559,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3280⟩,⟨⟨Z883,Z5036,Z883,Z883⟩,⟨Z1642,(R (R (R Z6538 u40 40) u98 98) u104 104),Z1642,Z1642⟩,Z2687,Z3522⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3859,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u30 Z1106 30),Z5370,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2162,Z7023,Z2162,Z2162⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z544 91),Z4292,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5623,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2368,(R (R Z7269 u40 40) u104 104),Z2368,Z2368⟩,Z3187⟩,⟨⟨(R u77 Z753 77),(R Z4580 u36 36),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u30 Z1503 30),Z5854,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2568,(R (R Z7665 u40 40) u104 104),Z2568,Z2568⟩,(R Z3312 u120 120)⟩,⟨⟨Z922,Z5086,Z922,Z922⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6616 u40 40) u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2753,Z3614⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4072,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1144 u85 85),Z5420,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2220 u108 108),(R Z7085 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z602 68),Z4364,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1354 u94 94),Z5691,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2401,Z7430,Z2401,Z2401⟩,Z3234⟩,⟨⟨Z778,Z4652,Z778,Z778⟩,⟨(R u30 Z1521 30),Z6094,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2616,(R Z7757 u98 98),Z2616,Z2616⟩,Z3380⟩,⟨⟨(R u91 Z973 91),Z5126,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6895,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2804,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1026,Z5178,Z1026,Z1026⟩,⟨(R u37 Z1970 37),Z6950,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u56 Z2863 56)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4164,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R Z1197 u85 85),Z5491,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2284 37),(R (R Z7148 u40 40) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3074⟩,⟨⟨(R u30 Z683 30),Z4448,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1392 91),(R Z5755 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2445,(R (R (R Z7523 u40 40) u98 98) u104 104),Z2445,Z2445⟩,Z3268⟩,⟨⟨(R Z824 u72 72),Z4989,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1592 91),Z6336,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2654 56),(R (R Z7811 u40 40) u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5332,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2100 121),(R Z6997 u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2930 121)⟩,⟨⟨Z501,Z4236,Z501,Z501⟩,⟨(R u8 Z1218 8),(R Z5588 u36 36),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2342,(R Z7228 u98 98),Z2342,Z2342⟩,(R u121 Z3143 121)⟩,⟨⟨Z710,Z4520,Z710,Z710⟩,⟨(R u91 Z1426 91),Z5799,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2523 121),Z7566,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u56 Z3284 56)⟩,⟨⟨Z901,Z5065,Z901,Z901⟩,⟨Z1652,(R Z6558 u98 98),Z1652,Z1652⟩,(R Z2695 u120 120),Z3539⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3864,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u30 Z1110 30),(R Z5379 u36 36),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z2168 u98 98),Z7029,(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z2946⟩,⟨⟨(R u91 Z554 91),Z4312,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5637,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2374,Z7286,Z2374,Z2374⟩,Z3198⟩,⟨⟨Z758,Z4595,Z758,Z758⟩,⟨(R u30 Z1507 30),Z6036,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2580,Z7683,Z2580,Z2580⟩,Z3317⟩,⟨⟨(R Z932 u66 66),Z5095,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1765,(R (R Z6622 u40 40) u104 104),Z1765,Z1765⟩,(R Z2778 u38 38),Z3620⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4096,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1148,Z5431,Z1148,Z1148⟩,⟨(R u44 Z2226 44),Z7090,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z614 u108 108),Z4380,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1364 27),Z5700,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2415,(R Z7450 u98 98),Z2415,Z2415⟩,Z3241⟩,⟨⟨(R u8 Z788 8),Z4672,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1553,(R (R Z6137 u40 40) u104 104),Z1553,Z1553⟩,⟨Z2626,(R Z7764 u98 98),Z2626,Z2626⟩,Z3392⟩,⟨⟨(R u91 Z982 91),Z5139,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1890 101),Z6905,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u56 Z2813 56),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1031 68),Z5185,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1974 37),Z6955,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u56 Z2870 56)⟩,⟨⟨Z480,Z4184,Z480,Z480⟩,⟨Z1201,Z5500,Z1201,Z1201⟩,⟨(R u101 Z2304 101),Z7158,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3100⟩,⟨⟨(R u30 Z687 30),Z4468,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1396 27),(R Z5761 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2454 44),Z7537,(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R u56 Z3272 56)⟩,⟨⟨(R Z828 u72 72),(R Z5013 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1606,Z6394,Z1606,Z1606⟩,⟨Z2662,(R (R Z7815 u40 40) u104 104),Z2662,Z2662⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1098 21),Z5356,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2112,Z7007,Z2112,Z2112⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z509 u66 66),Z4256,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1228,Z5596,Z1228,Z1228⟩,⟨(R Z2351 u38 38),(R (R (R Z7249 u40 40) u98 98) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3158⟩,⟨⟨Z724,Z4536,Z724,Z724⟩,⟨(R u91 Z1430 91),Z5814,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,(R Z7649 u98 98),Z2541,Z2541⟩,Z3296⟩,⟨⟨Z909,Z5072,Z909,Z909⟩,⟨(R Z1656 u94 94),Z6588,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u37 Z2703 37),Z3572⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3880,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z1114,Z5388,Z1114,Z1114⟩,⟨(R u44 Z2175 44),Z7039,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z560,Z4328,Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5656,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2379,(R (R Z7403 u40 40) u104 104),Z2379,Z2379⟩,(R Z3207 u94 94)⟩,⟨⟨(R u77 Z763 77),Z4612,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u30 Z1511 30),(R (R Z6069 u40 40) u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2590 u98 98),(R (R (R Z7742 u40 40) u98 98) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3327⟩,⟨⟨Z936,Z5112,Z936,Z936⟩,⟨Z1799,Z6668,Z1799,Z1799⟩,Z2796,Z3637⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4116,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u21 Z1162 21),Z5443,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 Z2233 44),(R (R Z7110 u40 40) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u77 Z650 77),Z4396,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u91 Z1379 91),Z5729,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2429,(R (R Z7464 u40 40) u104 104),Z2429,Z2429⟩,Z3251⟩,⟨⟨(R u8 Z797 8),Z4692,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1560 27),Z6156,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2633,(R (R Z7773 u40 40) u104 104),Z2633,Z2633⟩,Z3403⟩,⟨⟨Z1004,(R Z5152 u36 36),Z1004,Z1004⟩,⟨(R u101 Z1895 101),Z6912,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2847,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3743,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1015 u4 4),Z5163,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6938 u40 40) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R Z2854 u120 120)⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,⟨Z1182,Z5462,Z1182,Z1182⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7133 u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4420,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1384 91),Z5737,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2434,Z7477,Z2434,Z2434⟩,Z3259⟩,⟨⟨Z809,Z4728,Z809,Z809⟩,⟨(R u27 Z1572 27),Z6210,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2645,(R (R Z7804 u40 40) u104 104),Z2645,Z2645⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1037,Z5286,Z1037,Z1037⟩,⟨(R u101 Z1999 101),(R (R Z6974 u40 40) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u56 Z2881 56)⟩,⟨⟨Z485,Z4204,Z485,Z485⟩,⟨(R u56 Z1208 56),Z5533,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2316 101),(R (R Z7194 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u77 Z698 77),Z4488,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1401 27),(R Z5772 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7544 u40 40) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3277⟩,⟨⟨(R u65 Z866 65),Z5026,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1631,(R (R Z6462 u40 40) u104 104),Z1631,Z1631⟩,⟨Z2681,Z7847,Z2681,Z2681⟩,Z3517⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3840,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5364,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u44 Z2132 44),(R (R Z7014 u40 40) u104 104),(R u44 Z2132 44),(R u44 Z2132 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u27 Z531 27),Z4280,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1249 u120 120),(R Z5612 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2358,(R (R Z7266 u40 40) u104 104),Z2358,Z2358⟩,(R u30 Z3176 30)⟩,⟨⟨Z749,(R Z4564 u36 36),Z749,Z749⟩,⟨(R (R Z1495 u85 85) u94 94),Z5845,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2558,(R (R Z7662 u40 40) u104 104),Z2558,Z2558⟩,Z3306⟩,⟨⟨Z916,Z5082,Z916,Z916⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6608 u40 40) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2734 101),Z3603⟩⟩,⟨⟨⟨Z300,Z4052,Z300,Z300⟩,⟨Z1140,Z5403,Z1140,Z1140⟩,⟨Z2214,Z7076,Z2214,Z2214⟩,(R u57 Z2955 57)⟩,⟨⟨Z592,Z4348,Z592,Z592⟩,⟨Z1347,Z5678,Z1347,Z1347⟩,⟨Z2389,Z7425,Z2389,Z2389⟩,Z3219⟩,⟨⟨Z770,Z4640,Z770,Z770⟩,⟨(R u30 Z1518 30),Z6080,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2600,(R (R (R Z7747 u40 40) u98 98) u104 104),Z2600,Z2600⟩,Z3375⟩,⟨⟨(R u91 Z967 91),Z5119,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1815,Z6887,Z1815,Z1815⟩,(R Z2801 u120 120),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3749,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1021 68),Z5175,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6944,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,Z2858⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4148,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1194,(R Z5470 u36 36),Z1194,Z1194⟩,⟨Z2276,Z7139,Z2276,Z2276⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4436,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u91 Z1389 91),Z5752,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2439,Z7506,Z2439,Z2439⟩,Z3264⟩,⟨⟨Z816,Z4979,Z816,Z816⟩,⟨(R u91 Z1586 91),(R (R Z6320 u40 40) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,(R (R Z7808 u40 40) u104 104),Z2649,Z2649⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5322,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u57 Z2080 57),Z6980,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u57 Z2915 57)⟩,⟨⟨Z495,Z4224,Z495,Z495⟩,⟨Z1212,Z5570,Z1212,Z1212⟩,⟨Z2329,Z7200,Z2329,Z2329⟩,(R u121 Z3137 121)⟩,⟨⟨(R u77 Z704 77),Z4508,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u91 Z1423 91),Z5789,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7562,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R u56 Z3281 56)⟩,⟨⟨Z894,Z5039,Z894,Z894⟩,⟨Z1649,(R (R (R Z6540 u40 40) u98 98) u104 104),Z1649,Z1649⟩,Z2688,Z3524⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3860,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1107,(R Z5373 u36 36),Z1107,Z1107⟩,⟨(R (R Z2164 u98 98) u108 108),Z7024,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z546 91),Z4296,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5624,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2369,(R (R Z7270 u40 40) u104 104),Z2369,Z2369⟩,Z3192⟩,⟨⟨(R u77 Z754 77),(R Z4584 u36 36),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u30 Z1504 30),Z5860,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2571,(R (R Z7666 u40 40) u104 104),Z2571,Z2571⟩,(R Z3314 u120 120)⟩,⟨⟨Z924,(R Z5092 u36 36),Z924,Z924⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6618 u40 40) u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u56 Z2764 56),Z3615⟩⟩,⟨⟨⟨Z346,Z4080,Z346,Z346⟩,⟨(R (R Z1145 u85 85) u94 94),Z5422,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R Z2221 u108 108),Z7086,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z603,Z4368,Z603,Z603⟩,⟨(R Z1355 u94 94),Z5693,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2404,Z7432,Z2404,Z2404⟩,Z3236⟩,⟨⟨(R u8 Z779 8),Z4656,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1524 30),Z6096,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2618,(R Z7759 u98 98),Z2618,Z2618⟩,Z3382⟩,⟨⟨(R u91 Z977 91),(R Z5128 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),Z6897,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2805 u120 120),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3755,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1027 68),Z5180,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1971 37),(R (R Z6951 u40 40) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u56 Z2864 56)⟩,⟨⟨Z459,Z4168,Z459,Z459⟩,⟨(R Z1198 u85 85),Z5492,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2287 37),(R (R Z7149 u40 40) u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3089⟩,⟨⟨Z684,Z4452,Z684,Z684⟩,⟨(R u91 Z1393 91),(R Z5756 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2447 44),(R Z7525 u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R u56 Z3269 56)⟩,⟨⟨(R Z825 u72 72),Z4991,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1596 91),(R (R Z6370 u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2656,(R (R Z7812 u40 40) u104 104),Z2656,Z2656⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3828,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1095,Z5333,Z1095,Z1095⟩,⟨(R u121 Z2102 121),(R Z6998 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z504,Z4244,Z504,Z504⟩,⟨(R u56 Z1219 56),Z5589,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2345,(R (R Z7230 u40 40) u104 104),Z2345,Z2345⟩,(R u121 Z3144 121)⟩,⟨⟨Z712,Z4524,Z712,Z712⟩,⟨(R u91 Z1427 91),Z5800,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2525 121),(R (R (R Z7644 u40 40) u98 98) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3291⟩,⟨⟨Z904,Z5066,Z904,Z904⟩,⟨(R Z1653 u94 94),(R Z6564 u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z2698 u120 120),Z3563⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1111,Z5382,Z1111,Z1111⟩,⟨(R (R Z2169 u98 98) u108 108),Z7030,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z555 91),Z4316,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5641,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2376,Z7287,Z2376,Z2376⟩,Z3201⟩,⟨⟨Z759,Z4596,Z759,Z759⟩,⟨(R u30 Z1508 30),Z6044,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2582,Z7685,Z2582,Z2582⟩,Z3321⟩,⟨⟨(R Z933 u66 66),Z5106,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1786 u36 36),(R (R Z6624 u40 40) u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2784,Z3632⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4100,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u21 Z1151 21),Z5432,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2227 44),Z7091,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u77 Z645 77),(R Z4384 u36 36),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u27 Z1371 27),Z5705,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2417,(R (R Z7453 u40 40) u104 104),Z2417,Z2417⟩,Z3245⟩,⟨⟨(R u8 Z791 8),Z4676,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1554 27),(R (R Z6138 u40 40) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2627,(R (R Z7770 u40 40) u104 104),Z2627,Z2627⟩,Z3394⟩,⟨⟨Z985,Z5141,Z985,Z985⟩,⟨(R u101 Z1891 101),(R Z6907 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u56 Z2815 56),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3780,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u68 Z1032 68),Z5190,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1995 101),Z6956,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u56 Z2872 56)⟩,⟨⟨Z481,Z4188,Z481,Z481⟩,⟨Z1202,Z5507,Z1202,Z1202⟩,⟨(R u101 Z2307 101),Z7167,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u30 Z688 30),Z4472,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1397 27),(R Z5763 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2464,(R (R Z7540 u40 40) u104 104),Z2464,Z2464⟩,(R u56 Z3273 56)⟩,⟨⟨(R Z829 u72 72),(R Z5014 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u30 Z1620 30),Z6396,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u56 Z2665 56),(R (R Z7816 u40 40) u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1099 21),Z5357,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2117,(R (R Z7010 u40 40) u104 104),Z2117,Z2117⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z510 u66 66),Z4260,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1229,Z5599,Z1229,Z1229⟩,⟨(R Z2353 u38 38),(R Z7251 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u30 Z3167 30)⟩,⟨⟨Z731,Z4544,Z731,Z731⟩,⟨Z1446,Z5820,Z1446,Z1446⟩,⟨Z2547,(R Z7650 u98 98),Z2547,Z2547⟩,Z3297⟩,⟨⟨Z910,Z5076,Z910,Z910⟩,⟨Z1657,Z6590,Z1657,Z1657⟩,(R u37 (R u21 Z2710 21) 37),Z3574⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3881,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u30 Z1115 30),Z5390,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u44 Z2179 44),(R Z7043 u98 98),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z565,(R Z4332 u36 36),Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5661,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2380,Z7405,Z2380,Z2380⟩,(R Z3208 u94 94)⟩,⟨⟨(R u77 Z764 77),Z4616,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u30 Z1512 30),(R (R Z6070 u40 40) u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2591 u98 98),(R (R (R Z7743 u40 40) u98 98) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3339⟩,⟨⟨(R u27 Z941 27),Z5113,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1801,Z6676,Z1801,Z1801⟩,Z2797,Z3639⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4120,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u21 Z1164 21),Z5452,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2235 44),Z7112,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z2998⟩,⟨⟨(R u77 Z651 77),Z4400,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u91 Z1380 91),Z5730,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2430,(R (R Z7465 u40 40) u104 104),Z2430,Z2430⟩,Z3252⟩,⟨⟨Z800,Z4700,Z800,Z800⟩,⟨(R u27 Z1564 27),(R (R Z6201 u40 40) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2639,(R (R Z7774 u40 40) u104 104),Z2639,Z2639⟩,Z3413⟩,⟨⟨Z1011,(R Z5154 u36 36),Z1011,Z1011⟩,⟨(R u101 Z1896 101),Z6913,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2850,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34304 ok34304)
