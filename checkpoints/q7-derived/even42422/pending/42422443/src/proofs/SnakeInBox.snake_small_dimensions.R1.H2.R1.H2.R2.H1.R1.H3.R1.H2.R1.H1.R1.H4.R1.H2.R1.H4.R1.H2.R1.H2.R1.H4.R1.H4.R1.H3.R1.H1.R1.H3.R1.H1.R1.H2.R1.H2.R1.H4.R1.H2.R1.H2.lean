import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s39089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358756543) (lf 891797393312874522) (lf 57349)) (node (lf 29140078370853) (lf 878304192522305566) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953526433) (lf 9150485866255372320796) (lf 12953526433) (lf 12953526433)) (node (lf 140752589668512) (lf 78073312083982) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 1269899) (lf 3383707) (lf 8707655926492527198244) (lf 1269899)) (node (lf 368677) (lf 1144021519279570988) (lf 368677) (lf 368677)) (node (lf 1925315) (lf 8855392010868080934952) (lf 1925315) (lf 1925315)) (node (lf 16846266603) (lf 96765009756208) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230220957683957892) (lf 3473729) (lf 1062958370958999622) (lf 7822230220957683957892)) (node (lf 8855301943827497320616) (lf 1026930675532202056) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 118211661586583) (lf 7822284274044454305838) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946257) (lf 6051252710184853962766) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (node (lf 12819325083) (lf 1144050657881211000) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218701) (lf 9150593976835685220424) (lf 139103322218701) (lf 139103322218701)) (node (lf 16443416757) (lf 8117288049742616723476) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1204359) (lf 70927023743073) (lf 9445795899922336022554) (lf 1204359)) (node (lf 125906229436549) (lf 1144001176099864606) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 9150611967044938924060) (lf 1859779) (lf 1859779)) (node (lf 134156258156770) (lf 98416223354900) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 927828394254614662) (lf 3424537) (lf 8707854084876131860516) (lf 927828394254614662)) (node (lf 3154436111) (lf 1135014320159031342) (lf 3154436111) (lf 3154436111)) (node (lf 15906611405) (lf 9298275998224501112872) (lf 15906611405) (lf 15906611405)) (node (lf 132507057873125) (lf 1153057306105086000) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1253401) (lf 3195211) (lf 8781713150650979549278) (lf 1253401)) (node (lf 12416622757) (lf 1117009268907638868) (lf 12416622757) (lf 12416622757)) (node (lf 8120885273) (lf 9150666020136072118318) (lf 8120885273) (lf 8120885273)) (node (lf 7583965233) (lf 8781388847497343172622) (lf 7583965233) (lf 7583965233))) (node (node (lf 87421577519247) (lf 878297595049787416) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980123829) (lf 8265105198911463276568) (lf 16980123829) (lf 16980123829)) (node (lf 69825364418591) (lf 8855446078252865290324) (lf 69825364418591) (lf 69825364418591)) (node (lf 136905708437688) (lf 8191147083631627206676) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4630814725) (lf 141304359002353) (lf 8707655924293503942688) (lf 4630814725)) (node (lf 11745419427) (lf 1026913083346157608) (lf 11745419427) (lf 11745419427)) (node (lf 8486466154191170060422) (lf 8486403080700132130846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584145509) (lf 135800021450778) (lf 7584145509) (lf 7584145509))) (node (node (lf 1543675923) (lf 3309861) (lf 990888681219424304) (lf 1543675923)) (node (lf 1071961176664227982) (lf 954870335869190202) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 8265042159511796252716) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 122057803939920) (lf 1957999) (lf 1957999))) (node (node (lf 10404369013426366930962) (lf 3195229) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466535) (lf 1080987065200279648) (lf 1466535) (lf 1466535)) (node (lf 6241869907) (lf 9298167921729048674362) (lf 6241869907) (lf 6241869907)) (node (lf 2007251) (lf 1152999578522910734) (lf 2007251) (lf 2007251))) (node (node (lf 4362346527) (lf 878288799225069596) (lf 4362346527) (lf 4362346527)) (node (lf 4362592303) (lf 8412471988117571960860) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 9150621006130030886998) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889607277) (lf 1153002877057892372) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 13355835527) (lf 141303956250817) (lf 1062937480238071840) (lf 13355835527)) (node (lf 12416524453) (lf 878307491996762156) (lf 12416524453) (lf 12416524453)) (node (lf 876621) (lf 9150368779262130241576) (lf 876621) (lf 876621)) (node (lf 8121098313) (lf 98417297096740) (lf 8121098313) (lf 8121098313))) (node (node (lf 83417800140907063963435012) (lf 3424565) (lf 1062958370958917700) (lf 83417800140907063963435012)) (node (lf 7583703085) (lf 1008911878976176192) (lf 7583703085) (lf 7583703085)) (node (lf 6241820693) (lf 8855446056262632734764) (lf 6241820693) (lf 6241820693)) (node (lf 140203907735783) (lf 666610814739972110) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214830101) (lf 3260781) (lf 2214830101) (lf 2214830101)) (node (lf 8120705081) (lf 1135032463510175844) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 9372026958916594040896) (lf 1810525) (lf 1810525)) (node (lf 8121131061) (lf 9445732842930482954254) (lf 8121131061) (lf 8121131061))) (node (node (lf 123705863938201) (lf 1026906486276390940) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325167) (lf 8855220867485170778140) (lf 17114325167) (lf 17114325167)) (node (lf 6510321697) (lf 9372026979807314968678) (lf 6510321697) (lf 6510321697)) (node (lf 17249050845) (lf 9445453626350655242266) (lf 17249050845) (lf 17249050845))))) (node (node (node (node (lf 286727) (lf 9445881521099734106302) (lf 1062934181703090202) (lf 286727)) (node (lf 88255274378863047984037892) (lf 954870333990141982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559265) (lf 8855392004271011168284) (lf 17248559265) (lf 17248559265)) (node (lf 15772475619) (lf 135799216144398) (lf 15772475619) (lf 15772475619))) (node (node (lf 630813) (lf 3260685) (lf 990882084149559332) (lf 630813)) (node (lf 59926672416805) (lf 900827139535339566) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634058124478226382986) (lf 8265105207707556298792) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 59930565189677) (lf 98418102501424) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5838675991) (lf 3178821) (lf 999920069864292432) (lf 5838675991)) (node (lf 1080969475564863656) (lf 1117002671837872200) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1108003719927611542) (lf 8265042160611307880494) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7584210993) (lf 720654011073822734) (lf 7584210993) (lf 7584210993))) (node (node (lf 86440483642843358226989070) (lf 3441021) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953542837) (lf 7379472332187444281368) (lf 12953542837) (lf 12953542837)) (node (lf 9298167940976811344076) (lf 9150611991234194735176) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 974951) (lf 738671707312914452) (lf 974951) (lf 974951)))) (node (node (node (lf 1335435) (lf 70926889590881) (lf 7305649331493499338784) (lf 1335435)) (node (lf 8412526037914533249156) (lf 878297596123529256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 9298194926834138529820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820260004) (lf 990890334245060628) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 270351) (lf 3244315) (lf 891809487940780080) (lf 270351)) (node (lf 97318524477583) (lf 954870335466537012) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465167) (lf 8264925065921484406828) (lf 5436465167) (lf 5436465167)) (node (lf 132507057823949) (lf 16576544836) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268893333) (lf 3342667) (lf 10268893333) (lf 10268893333)) (node (lf 12148056213) (lf 1008923973604081750) (lf 12148056213) (lf 12148056213)) (node (lf 8120868937) (lf 9372080992216517935150) (lf 8120868937) (lf 8120868937)) (node (lf 141303419347121) (lf 792711605111881742) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 122608365592719) (lf 954870333587488792) (lf 122608365592719) (lf 122608365592719)) (node (lf 12148121757) (lf 7895918118056491204636) (lf 12148121757) (lf 12148121757)) (node (lf 105785658228184424664121374) (lf 9150611997831264501844) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389615675) (lf 891794094777991188) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1105927) (lf 141304358969569) (lf 87966299488288) (lf 1105927)) (node (lf 15503515783) (lf 1080971124227833896) (lf 15503515783) (lf 15503515783)) (node (lf 4899528773) (lf 8855473070163815612446) (lf 4899528773) (lf 4899528773)) (node (lf 8121098343) (lf 806241101060374560) (lf 8121098343) (lf 8121098343))) (node (node (lf 10403094675) (lf 3162411) (lf 1153018270220681264) (lf 10403094675)) (node (lf 3288719405) (lf 1026922978950807610) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 9150485875051465343020) (lf 7583965257) (lf 7583965257)) (node (lf 62129856897071) (lf 130849266335795) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6862900449933387776138) (lf 3342685) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023615) (lf 1135030260728823904) (lf 2023615) (lf 2023615)) (node (lf 8255168603) (lf 8412616123096857378880) (lf 8255168603) (lf 8255168603)) (node (lf 2023635) (lf 9445624756539425865742) (lf 2023635) (lf 2023635))) (node (node (lf 6509830173) (lf 878296495806578716) (lf 6509830173) (lf 6509830173)) (node (lf 4228341791) (lf 9297915703657241051164) (lf 4228341791) (lf 4228341791)) (node (lf 6510338141) (lf 9298185957018279116896) (lf 6510338141) (lf 6510338141)) (node (lf 14020102025499227553884) (lf 9445723839029763080212) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 13490135175) (lf 9482770506747171700928) (lf 8707854082677108604960) (lf 13490135175)) (node (lf 3959791651) (lf 1008900883859898412) (lf 3959791651) (lf 3959791651)) (node (lf 876635) (lf 8264979106917989695528) (lf 876635) (lf 876635)) (node (lf 13282196226605658701896) (lf 135800692539428) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 83418980840616371656237060) (lf 3359031) (lf 129749620490308) (lf 83418980840616371656237060)) (node (lf 91882494649641645491191848) (lf 1035935129564659776) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 121510330785941) (lf 8486529189186280128556) (lf 121510330785941) (lf 121510330785941)) (node (lf 131407411994799) (lf 8781316789903305113614) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10478164982626875818004) (lf 3211631) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12416622761) (lf 1117019164512288870) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057741) (lf 8265096218100487585864) (lf 68725987057741) (lf 68725987057741)) (node (lf 7852564565) (lf 5903651739295679725588) (lf 7852564565) (lf 7852564565))) (node (node (lf 1008894837821505688) (lf 1116999920441557020) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11806208975238511067168) (lf 8855274910680699322396) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 8657838161) (lf 9372081028500401651824) (lf 8657838161) (lf 8657838161)) (node (lf 16980484317) (lf 8117306067439661121562) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 548899) (lf 2105473) (lf 999883785980477466) (lf 548899)) (node (lf 99517145063587) (lf 1026927928028200990) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602264933327044768) (lf 8855401011470265925660) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 55531981545509) (lf 1062947927880466446) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 2080497671) (lf 3211535) (lf 891802891542118436) (lf 2080497671)) (node (lf 130304007577765) (lf 1026916381881040942) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315529805) (lf 9298167911833444024360) (lf 7315529805) (lf 7315529805)) (node (lf 68727060930605) (lf 1112510066051481648) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893319) (lf 3293509) (lf 1062971565098647632) (lf 10268893319)) (node (lf 1482931) (lf 1008922874092453972) (lf 1482931) (lf 1482931)) (node (lf 5839167561) (lf 9150539919346505515054) (lf 5839167561) (lf 5839167561)) (node (lf 8657969261) (lf 8781370833098833657870) (lf 8657969261) (lf 8657969261))) (node (node (lf 88521357615247) (lf 3408255) (lf 88521357615247) (lf 88521357615247)) (node (lf 12550840493) (lf 8412580072309605793816) (lf 12550840493) (lf 12550840493)) (node (lf 9298154428528259072156) (lf 9150666034429723279432) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2023655) (lf 8191093040436098662420) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597603) (lf 70926889394241) (lf 8707601881097975398432) (lf 1597603)) (node (lf 3154452519) (lf 864783491928686632) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768226848834) (lf 9298275991627431346204) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927751) (lf 806234503587856410) (lf 7449927751) (lf 7449927751))) (node (node (lf 5436088335) (lf 3490077) (lf 1062946276330995760) (lf 5436088335)) (node (lf 131403519221903) (lf 1026927929504596020) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449862223) (lf 8855247897879028072492) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590605) (lf 129754385449028) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12416458905) (lf 3260753) (lf 12416458905) (lf 12416458905)) (node (lf 516153) (lf 1035945575126450262) (lf 516153) (lf 516153)) (node (lf 8120967193) (lf 8486403096093294919738) (lf 8120967193) (lf 8120967193)) (node (lf 1153054011731837104) (lf 8781442890692871716878) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8191210140627843104910) (lf 1026927927625547800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 864793395117523100) (lf 6346436651858344083484) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 123710025097375) (lf 9298194957620464107604) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980599019) (lf 1062930883168206868) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764917767) (lf 141304358772929) (lf 1071944679626932256) (lf 4764917767)) (node (lf 3288670245) (lf 1144021519011135528) (lf 3288670245) (lf 3288670245)) (node (lf 598087) (lf 8264916056523206393896) (lf 598087) (lf 598087)) (node (lf 8121016361) (lf 98417028759584) (lf 8121016361) (lf 8121016361))) (node (node (lf 14161240211) (lf 3309867) (lf 9445723854422925869104) (lf 14161240211)) (node (lf 62125695688745) (lf 1116994971498381370) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698586323) (lf 8855392013067104190508) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 140754065293392) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043618172539877081226) (lf 3277151) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361316282518) (lf 1035953267949748324) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 9150539929242110165056) (lf 16846135515) (lf 16846135515)) (node (lf 2056371) (lf 1071934784022380558) (lf 2056371) (lf 2056371))) (node (node (lf 87046201075363972919820312) (lf 878304192388087836) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953575611) (lf 7822194192156302082076) (lf 12953575611) (lf 12953575611)) (node (lf 6510338129) (lf 9298276029010826690656) (lf 6510338129) (lf 6510338129)) (node (lf 17249050875) (lf 9445795896623801139220) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 13490266265) (lf 9482761497348356702400) (lf 9445732852826087604256) (lf 13490266265)) (node (lf 1342130966160048162) (lf 1035935128222482476) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794253) (lf 9371810772940340330536) (lf 1794253) (lf 1794253)) (node (lf 13282196226605524254760) (lf 1112511164757819428) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 117108525703317) (lf 3391803) (lf 1071977664975962180) (lf 117108525703317)) (node (lf 106114751783081) (lf 1116999922857476160) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653364884) (lf 9298194935630231552044) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762366017742) (lf 6493947546356924235790) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10537361557) (lf 3342703) (lf 10537361557) (lf 10537361557)) (node (lf 12953526425) (lf 1117024662070427760) (lf 12953526425) (lf 12953526425)) (node (lf 105180088500219139439820828) (lf 9150539933640156676168) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16712114405) (lf 8117261028144852451348) (lf 16712114405) (lf 16712114405))) (node (node (lf 1008911880453062808) (lf 756691608145297438) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96718788228421268019740704) (lf 8855301932278463594524) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141302345490653) (lf 806232303759261710) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634747966) (lf 792718201376342042) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1204357) (lf 70927023841345) (lf 8191345245313766752282) (lf 1204357)) (node (lf 95119098552453) (lf 1116979578335592478) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 9150593952646429409308) (lf 680003) (lf 680003)) (node (lf 59930162274341) (lf 806234503185203220) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5301985295) (lf 3227925) (lf 1062939679261327396) (lf 5301985295)) (node (lf 1433647) (lf 1080971124630487086) (lf 1433647) (lf 1433647)) (node (lf 630853) (lf 8855473075661373751336) (lf 630853) (lf 630853)) (node (lf 110016382146554406048989228) (lf 1112518862144634928) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671546503) (lf 3227975) (lf 1153051255569743952) (lf 10671546503)) (node (lf 1482805) (lf 1026937276360065108) (lf 1482805) (lf 1482805)) (node (lf 8120967255) (lf 9298167915131978907694) (lf 8120967255) (lf 8120967255)) (node (lf 70926084186161) (lf 7305649321597894688782) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 122606352326807) (lf 125353654517827) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980074669) (lf 7896161310237346398232) (lf 16980074669) (lf 16980074669)) (node (lf 69825498701911) (lf 8855401042256591503444) (lf 69825498701911) (lf 69825498701911)) (node (lf 1056889) (lf 792714902841458708) (lf 1056889) (lf 1056889)))) (node (node (node (lf 303109) (lf 70926084087873) (lf 7305703374689027883040) (lf 303109)) (node (lf 11342766243) (lf 954870334661230632) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044231) (lf 7379472335485979164702) (lf 127008023044231) (lf 127008023044231)) (node (lf 1108016365720846502) (lf 98416626008090) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 663601) (lf 3277089) (lf 8117459201921619902512) (lf 663601)) (node (lf 1071961176731410598) (lf 1135014320561684532) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714439) (lf 9150449846254446313516) (lf 16040714439) (lf 16040714439)) (node (lf 8855504637150434525356) (lf 108863664291910) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 50031738724379) (lf 3211609) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515687) (lf 1144031966183538774) (lf 1515687) (lf 1515687)) (node (lf 12691900407449786056728) (lf 8855392020763685584954) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 111830139851395718072385586) (lf 990869989521653774) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022470681) (lf 1134990678310223896) (lf 18144022470681) (lf 18144022470681)) (node (lf 1135009372759752860) (lf 7084306414808068325404) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 140202699579551) (lf 9372062998708729348180) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 990873288056635412) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1368199) (lf 141304224686305) (lf 8781541979780278698016) (lf 1368199)) (node (lf 11342766245) (lf 878300894926897196) (lf 11342766245) (lf 11342766245)) (node (lf 663625) (lf 7822203205952626606120) (lf 663625) (lf 663625)) (node (lf 7584129065) (lf 1062937480976498720) (lf 7584129065) (lf 7584129065))) (node (node (lf 29139004497941) (lf 3457327) (lf 8781713125362212110384) (lf 29139004497941)) (node (lf 3288703017) (lf 1144021520219095098) (lf 3288703017) (lf 3288703017)) (node (lf 14698569875) (lf 8855401020266358947884) (lf 14698569875) (lf 14698569875)) (node (lf 110621361578709332567638062) (lf 5682263785514463297550) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 51129505521691) (lf 3309929) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639449) (lf 1117018061242564708) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 9371954901322555981888) (lf 14967070875) (lf 14967070875)) (node (lf 9224480056518695862450) (lf 8781641049076476379150) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106113677910169) (lf 954870333855924252) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 9150359765465805717532) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 9150621013826612281444) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719069) (lf 720660607338283034) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 900812294652477572) (lf 3318163) (lf 7305703376888051138596) (lf 900812294652477572)) (node (lf 1417261) (lf 1116987274916986924) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 8855337967672552390696) (lf 1794255) (lf 1794255)) (node (lf 8255299691) (lf 1112519960850972708) (lf 8255299691) (lf 8255299691))) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 1071986461069115460) (lf 6641530511650192507012)) (node (lf 132503030833321) (lf 1144021520621748288) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 9298276000423524368428) (lf 1761367) (lf 1761367)) (node (lf 9372026984762097385646) (lf 8191048001141289992206) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 121506840682645) (lf 3539315) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622809) (lf 1144046259834699888) (lf 16711622809) (lf 16711622809)) (node (lf 123709890978005) (lf 8486466154184659615816) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549845) (lf 6051252713483388846100) (lf 16980549845) (lf 16980549845))) (node (node (lf 15235063971) (lf 878297595452440606) (lf 15235063971) (lf 15235063971)) (node (lf 17248559295) (lf 8265042150715703230492) (lf 17248559295) (lf 17248559295)) (node (lf 140752589668572) (lf 806241099852414990) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358985967) (lf 8191147086930162090010) (lf 141304358985967) (lf 141304358985967)))))) (node (node (node (node (node (lf 155653) (lf 140204578824415) (lf 84667764604954) (lf 155653)) (node (lf 55528357437477) (lf 864777999202385950) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248559289) (lf 9298059818845317169180) (lf 17248559289) (lf 17248559289)) (node (lf 140752589652128) (lf 135799216046094) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 237573) (lf 3178765) (lf 8781442902787499622436) (lf 237573)) (node (lf 7315234853) (lf 878304193596047406) (lf 7315234853) (lf 7315234853)) (node (lf 1925339) (lf 9150539916047970631720) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 135801497747504) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957885309060) (lf 3506497) (lf 1071965570347958342) (lf 7822230220957885309060)) (node (lf 1080961229026328744) (lf 1026930679290298440) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609976533143) (lf 8855301942174068244526) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856946225) (lf 6493974567954688507918) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 18144022454287) (lf 3375485) (lf 18144022454287) (lf 18144022454287)) (node (lf 16845889723) (lf 1144052853146370172) (lf 16845889723) (lf 16845889723)) (node (lf 139103322218653) (lf 9298167929425630068808) (lf 139103322218653) (lf 139103322218653)) (node (lf 9298276040562678857908) (lf 8707583860102396117012) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1335431) (lf 70927023743041) (lf 9445804907121590779930) (lf 1335431)) (node (lf 6641602578041397330052) (lf 774711504212951080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 9298185919634883772444) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260004) (lf 135799618699284) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 927837190347636870) (lf 3490073) (lf 8781641061171104284708) (lf 927837190347636870)) (node (lf 7449600047) (lf 1144021519413788718) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 9372062974519473537064) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091627) (lf 108863664209988) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1677910037) (lf 3244363) (lf 9445795937305731367006) (lf 1677910037)) (node (lf 12416622741) (lf 1135023663659057236) (lf 12416622741) (lf 12416622741)) (node (lf 6510256201) (lf 9298239972726016966702) (lf 6510256201) (lf 6510256201)) (node (lf 141303419363565) (lf 9445471634152094990350) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 105014032031887) (lf 878300893584719896) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953428125) (lf 9150548914451132366872) (lf 12953428125) (lf 12953428125)) (node (lf 69825364353055) (lf 9150593983432754987092) (lf 69825364353055) (lf 69825364353055)) (node (lf 140754200477880) (lf 8707655917696434176020) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1220741) (lf 141304359002337) (lf 8781442900588476366880) (lf 1220741)) (node (lf 15503515811) (lf 1026927928699289640) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 8265096195010743402526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121016421) (lf 1112511164086730778) (lf 8121016421) (lf 8121016421))) (node (node (lf 1812111379) (lf 3326245) (lf 999895880608383024) (lf 1812111379)) (node (lf 1450033) (lf 963877535123947578) (lf 1450033) (lf 1450033)) (node (lf 1071978770998018190) (lf 8412616112101741101100) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856929895) (lf 135804584968272) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 102815008792731) (lf 3244381) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466519) (lf 1080987068958376032) (lf 1466519) (lf 1466519)) (node (lf 8255152219) (lf 9298239979323086733370) (lf 8255152219) (lf 8255152219)) (node (lf 2007219) (lf 891790796914212878) (lf 2007219) (lf 2007219))) (node (node (lf 2214830105) (lf 756690508633669660) (lf 2214830105) (lf 2214830105)) (node (lf 4362592287) (lf 8486258964412544385052) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 9372026971011221946454) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889492573) (lf 8191345242015231868948) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13355901063) (lf 141303956119745) (lf 1071944679627030560) (lf 13355901063)) (node (lf 12416589993) (lf 900827139401121836) (lf 12416589993) (lf 12416589993)) (node (lf 745551) (lf 9297942731852075089960) (lf 745551) (lf 745551)) (node (lf 8121098281) (lf 135800692441124) (lf 8121098281) (lf 8121098281))) (node (node (lf 83418980732527781374738436) (lf 3473717) (lf 1153030364848504900) (lf 83418980732527781374738436)) (node (lf 4362477609) (lf 1008913531800387648) (lf 4362477609) (lf 4362477609)) (node (lf 5704818709) (lf 9150593961442522431532) (lf 5704818709) (lf 5704818709)) (node (lf 132507192058031) (lf 666610815545278478) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51129505521685) (lf 3309933) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639529) (lf 1144039659006836836) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605853) (lf 9298276011418640646208) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389566565) (lf 8781713106670514438158) (lf 8389566565) (lf 8389566565))) (node (node (lf 123708011454621) (lf 1026927927893983260) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325151) (lf 9150368772665060474908) (lf 17114325151) (lf 17114325151)) (node (lf 70925010313297) (lf 9298276032309361573990) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527069) (lf 6493992588950267789338) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 548871) (lf 9445881521099733975230) (lf 1071941381092048922) (lf 548871)) (node (lf 88255274414894044026257412) (lf 963857191004717086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115288670369) (lf 9150539909450900865052) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 990890333842407438) (lf 15504007331) (lf 15504007331))) (node (node (lf 630829) (lf 3293453) (lf 999889283538518052) (lf 630829)) (node (lf 7315267629) (lf 954870335063883822) (lf 7315267629) (lf 7315267629)) (node (lf 1679437) (lf 9150548923247225389096) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 96765009854512) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5838725143) (lf 3195205) (lf 1062970465587003472) (lf 5838725143)) (node (lf 1466419) (lf 1135017070347386952) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 8486403089496225153070) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926084202577) (lf 8117288046444081840142) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 86441664369572614550798358) (lf 3539325) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953542829) (lf 8264916047727113371672) (lf 12953542829) (lf 12953542829)) (node (lf 8265136760400524181660) (lf 8855473093253559795784) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 974935) (lf 7305649324896429572116) (lf 974935) (lf 974935)))) (node (node (node (lf 1597579) (lf 70926889590849) (lf 738678305187987488) (lf 1597579)) (node (lf 8412526040113556504708) (lf 878300894658461736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 9150666010240467468316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134156258156708) (lf 1112510064172433428) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 401423) (lf 3277083) (lf 96762392510512) (lf 401423)) (node (lf 131403519221927) (lf 1008905281906409524) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 8855220876281263800364) (lf 6375989319) (lf 6375989319)) (node (lf 132507057823917) (lf 120958292295748) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10805780631) (lf 3178833) (lf 10805780631) (lf 10805780631)) (node (lf 16443154597) (lf 1008923977362178134) (lf 16443154597) (lf 16443154597)) (node (lf 8120868889) (lf 8265042163909842763828) (lf 8120868889) (lf 8120868889)) (node (lf 140753663541484) (lf 8117360104038119899150) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7010483411371519295630) (lf 1008889888743620632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980025517) (lf 8264852999531353325596) (lf 16980025517) (lf 16980025517)) (node (lf 105785658228184424395685918) (lf 9298185950421209350228) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8523833403) (lf 81369229721620) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1543626759) (lf 141304358969537) (lf 990879885126303776) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 1116985075893731368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 6420241649148895789096) (lf 4899528773) (lf 4899528773)) (node (lf 7584145481) (lf 1112485875721568288) (lf 7584145481) (lf 7584145481))) (node (node (lf 14161191059) (lf 3195179) (lf 8191345257408394657840) (lf 14161191059)) (node (lf 62125695688749) (lf 1026927929907249210) (lf 62125695688749) (lf 62125695688749)) (node (lf 7584096337) (lf 8265096202707324796972) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574767) (lf 130853897093200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043492070650799079562) (lf 3162463) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1368215) (lf 1135030264486920288) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 8486403099391829803072) (lf 6376087579) (lf 6376087579)) (node (lf 2023603) (lf 990869989521752078) (lf 2023603) (lf 2023603))) (node (node (lf 4362346521) (lf 783712106397941788) (lf 4362346521) (lf 4362346521)) (node (lf 8523341883) (lf 9371702679952213475356) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051153) (lf 9150666047623862812768) (lf 53332690051153) (lf 53332690051153)) (node (lf 14020088513050675347548) (lf 8781650059574266019860) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11342651525) (lf 9482770506747171569856) (lf 8781641058972081029152) (lf 11342651525)) (node (lf 7181131821) (lf 1008913530458210348) (lf 7181131821) (lf 7181131821)) (node (lf 12175328519692063703106) (lf 9297996775047603634216) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 13282160192310947151912) (lf 990890335318802468) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 99516071190675) (lf 3424567) (lf 130849266335812) (lf 99516071190675)) (node (lf 97318524526761) (lf 1080969473014235200) (lf 97318524526761) (lf 97318524526761)) (node (lf 134705007206549) (lf 8855464070661142249516) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203773485231) (lf 9445399576558056931342) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88521223397525) (lf 3260783) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416622745) (lf 1135033563021803622) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 8412670170690432434248) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852564533) (lf 6493947549655459119124) (lf 7852564533) (lf 7852564533))) (node (node (lf 8265006124671624773784) (lf 1134992877333479452) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11806492703664705568816) (lf 9150422815860589019164) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6510223393) (lf 9372081032898448162936) (lf 6510223393) (lf 6510223393)) (node (lf 9445872513900345131228) (lf 8191093043734633545754) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 9518817198302440767492) (lf 70927023841401) (lf 1062934181703188506) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 1035935127282958366) (lf 125905424130211) (lf 125905424130211)) (node (lf 1597507) (lf 9371909845535072895004) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1071934784022142990) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154239495) (lf 3440913) (lf 8707755005684329529380) (lf 3154239495)) (node (lf 15906250925) (lf 1026927929101942830) (lf 15906250925) (lf 15906250925)) (node (lf 663629) (lf 8486529186987256873000) (lf 663629) (lf 663629)) (node (lf 68726792429613) (lf 999897535378866224) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429659287) (lf 3342661) (lf 1071978764487606352) (lf 14429659287)) (node (lf 1532083) (lf 1008922871206674499) (lf 1532083) (lf 1532083)) (node (lf 8120885333) (lf 9298113871936450363438) (lf 8120885333) (lf 8120885333)) (node (lf 7584194641) (lf 9445453619753585475598) (lf 7584194641) (lf 7584194641))) (node (node (lf 105014166282395) (lf 3441023) (lf 105014166282395) (lf 105014166282395)) (node (lf 12550840477) (lf 7896107267041817853976) (lf 12550840477) (lf 12550840477)) (node (lf 9298167940976408625308) (lf 9298239987019668127816) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2023639) (lf 8707601874500905631764) (lf 2023639) (lf 2023639)))) (node (node (node (lf 7158066364012550996100) (lf 70926621089889) (lf 8781388857392947822624) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 878307491728326696) (lf 6912548903) (lf 6912548903)) (node (lf 98530627489893313900199942) (lf 9372062967922403770396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 1112479278249050138) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219407) (lf 3359007) (lf 1071953475719954480) (lf 5436219407)) (node (lf 131403384938639) (lf 1080971125033140276) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 7379562415175108132908) (lf 6375989263) (lf 6375989263)) (node (lf 139104127590573) (lf 135805524607044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 828750302635278484) (lf 3293521) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93696104730989123072213014) (lf 1117010368419266646) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120770585) (lf 9298059835337991585850) (lf 8120770585) (lf 8120770585)) (node (lf 140753663541424) (lf 9445525677347623534606) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 8191210140627843072142) (lf 1035935126880305176) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1135012671697354924) (lf 6420223628153316507676) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 140202833862815) (lf 9150666041026793046100) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980598971) (lf 1071938082557165588) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4765048839) (lf 141304224751857) (lf 1153009474127560736) (lf 4765048839)) (node (lf 3825541157) (lf 783720902490964012) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 8412490009113151242280) (lf 5436416069) (lf 5436416069)) (node (lf 6912811049) (lf 135800424103968) (lf 6912811049) (lf 6912811049))) (node (node (lf 7748434236364146507923) (lf 3326251) (lf 8707863098672456384560) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 1116999922454822970) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 9150539918246993887276) (lf 14295916691) (lf 14295916691)) (node (lf 69826438094895) (lf 1112518865097424988) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 1035953271707844708) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 8855446067257749012544) (lf 14832853147) (lf 14832853147)) (node (lf 1859795) (lf 1152999578523009038) (lf 1859795) (lf 1859795))) (node (node (lf 88521357631641) (lf 864776899690758172) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 8264916049926136627228) (lf 12953575599) (lf 12953575599)) (node (lf 8657838175) (lf 9372063005305799114848) (lf 8657838175) (lf 8657838175)) (node (lf 139105067180253) (lf 9445804903823055896596) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 92369178378372) (lf 3162371) (lf 8781713116566119088160) (lf 92369178378372)) (node (lf 1342130966965370924) (lf 1080958477897957420) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925325) (lf 7822320299542938452008) (lf 1925325) (lf 1925325)) (node (lf 1925227) (lf 1062947929356861476) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190661) (lf 3440955) (lf 1062971565098647620) (lf 99516071190661)) (node (lf 132503030849705) (lf 1135012668542779456) (lf 132503030849705) (lf 132503030849705)) (node (lf 134154714497172) (lf 9150666019036560490540) (lf 134154714497172) (lf 134154714497172)) (node (lf 9372026984762366017710) (lf 693632412504244238) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 121506572230805) (lf 3482023) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711688377) (lf 1135039056821846128) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726917660) (lf 9371900862525073948744) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16712114389) (lf 8707556838504631844884) (lf 16712114389) (lf 16712114389))) (node (node (lf 1335331) (lf 774706006654812190) (lf 1335331) (lf 1335331)) (node (lf 11806492703664302850080) (lf 9150449837458353291292) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 123710025212065) (lf 1112477078420455438) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711704186634616894) (lf 7305703371390492999706) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1335429) (lf 70927023808625) (lf 9445723842328297963546) (lf 1335429)) (node (lf 125905692598437) (lf 1116999920575774750) (lf 125905692598437) (lf 125905692598437)) (node (lf 811075) (lf 9371954881531346681884) (lf 811075) (lf 811075)) (node (lf 64328208785445) (lf 1112479277846396948) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9961593105864873598982) (lf 3277077) (lf 1071946878650286116) (lf 9961593105864873598982)) (node (lf 3288719375) (lf 1116988374428614702) (lf 3288719375) (lf 3288719375)) (node (lf 7315628109) (lf 9150620980841263448104) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623630434348) (lf 1071955129416925232) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14429708439) (lf 3260743) (lf 1153052355081388112) (lf 14429708439)) (node (lf 11363716797751741530148) (lf 1035944475614822484) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510272537) (lf 8486529190285791756334) (lf 6510272537) (lf 6510272537)) (node (lf 62129722499121) (lf 738668409583337486) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 105014166282383) (lf 878287699444989976) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980074653) (lf 8265096191712208519192) (lf 16980074653) (lf 16980074653)) (node (lf 53332690001951) (lf 9150548947436481200212) (lf 53332690001951) (lf 53332690001951)) (node (lf 140754200477940) (lf 7305703368091958116372) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 565253) (lf 116061638510497148659695712) (lf 792721500716531744) (lf 565253)) (node (lf 11745435815) (lf 963877533915988008) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093634) (lf 7895981169550786134046) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1108012517094375590) (lf 135800021352474) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5436219425) (lf 3178789) (lf 8191246178216592326704) (lf 5436219425)) (node (lf 1071953480082833550) (lf 1144021519816441908) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13893165199) (lf 9298023798844391161900) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368015970476) (lf 135802974240838) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 50031738740763) (lf 3227993) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515671) (lf 1026943869671735392) (lf 1515671) (lf 1515671)) (node (lf 12691900407449651839000) (lf 9150539925943575281722) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2023669) (lf 999877188910612494) (lf 2023669) (lf 2023669))) (node (node (lf 2214846493) (lf 1135014318682636312) (lf 2214846493) (lf 2214846493)) (node (lf 1135012671294636188) (lf 7379454319987958022172) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 9371954918371161194702) (lf 9150593984532266614870) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846119099) (lf 999880487445594132) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1630343) (lf 141304224686273) (lf 9445624766435030515744) (lf 1630343)) (node (lf 11879653543) (lf 837764098019508268) (lf 11879653543) (lf 11879653543)) (node (lf 1646790) (lf 8264925063722461151272) (lf 1646790) (lf 1646790)) (node (lf 8121000009) (lf 1112518861070893088) (lf 8121000009) (lf 8121000009))) (node (node (lf 46731190542357) (lf 3178801) (lf 9445804919216218685488) (lf 46731190542357)) (node (lf 62125695672361) (lf 900827140743299136) (lf 62125695672361) (lf 62125695672361)) (node (lf 8043744303020015894674) (lf 9371909854331165917228) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332299202606) (lf 5903624714399380570126) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1946378261) (lf 3178861) (lf 1946378261) (lf 1946378261)) (node (lf 8120639541) (lf 1117018059967332419) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 8855464081656258527296) (lf 14698569883) (lf 14698569883)) (node (lf 2007157) (lf 9445723835731228196878) (lf 2007157) (lf 2007157))) (node (node (lf 123705863954585) (lf 963877533110681628) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 9297933718055750565916) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329633) (lf 9150666049822886068324) (lf 70925010329633) (lf 70925010329633)) (node (lf 17249050869) (lf 720660608143589402) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 109962438312070) (lf 3326211) (lf 792723699739787300) (lf 109962438312070)) (node (lf 3288703013) (lf 1116999921515298860) (lf 3288703013) (lf 3288703013)) (node (lf 1925327) (lf 9150485872852442087464) (lf 1925327) (lf 1925327)) (node (lf 909419) (lf 1153057305299779620) (lf 909419) (lf 909419))) (node (node (lf 7822122132367603810436) (lf 3375425) (lf 1153051255569743940) (lf 7822122132367603810436)) (node (lf 132504104607917) (lf 954873085252239432) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376054855) (lf 9372062976718496792620) (lf 6376054855) (lf 6376054855)) (node (lf 9372022478413690945710) (lf 8707556835206096961550) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14832378013) (lf 3252619) (lf 14832378013) (lf 14832378013)) (node (lf 9150449853405299277976) (lf 1135043454868357240) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928845) (lf 9150548940839411433544) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980549813) (lf 6493974571253223391252) (lf 16980549813) (lf 16980549813))) (node (node (lf 15235080355) (lf 810734803673841694) (lf 15235080355) (lf 15235080355)) (node (lf 106115691323553) (lf 8412616103305648078876) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958095008) (lf 1112485874513608718) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358985951) (lf 8707655920994969059354) (lf 141304358985951) (lf 141304358985951)))))) (node (node (node (node (node (lf 286725) (lf 140203773386943) (lf 990876586591420442) (lf 286725)) (node (lf 55528894308389) (lf 878307491057238046) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953460897) (lf 8265096193911231774748) (lf 12953460897) (lf 12953460897)) (node (lf 15504023779) (lf 1112497969141694478) (lf 15504023779) (lf 15504023779))) (node (node (lf 368645) (lf 3195149) (lf 891802890871013412) (lf 368645)) (node (lf 892973) (lf 864786795295408174) (lf 892973) (lf 892973)) (node (lf 1794187) (lf 9298113868637915480104) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 1112497971423395888) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3522881) (lf 1153030364848586822) (lf 1237015)) (node (lf 1080969475564880044) (lf 1035937878545055816) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108007568553951430) (lf 9298023799943902789678) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8657969263) (lf 720654010268516366) (lf 8657969263) (lf 8657969263))) (node (node (lf 52229017165851) (lf 3391869) (lf 52229017165851) (lf 52229017165851)) (node (lf 16845856923) (lf 1144052856904466556) (lf 16845856923) (lf 16845856923)) (node (lf 139103053717709) (lf 8486529204579442917448) (lf 139103053717709) (lf 139103053717709)) (node (lf 991351) (lf 8781370836397368541204) (lf 991351) (lf 991351)))) (node (node (node (lf 1597575) (lf 70927023611969) (lf 6493992592248802672672) (lf 1597575)) (node (lf 8412526040113757855906) (lf 878296496611885096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943860034904130) (lf 8855473069064303984668) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 129757741858980) (lf 98416223453204) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 927837191354310794) (lf 3162395) (lf 8707863092075386617892) (lf 927837191354310794)) (node (lf 7449468943) (lf 878307492533633076) (lf 7449468943) (lf 7449468943)) (node (lf 6376005711) (lf 9372080988917983051816) (lf 6376005711) (lf 6376005711)) (node (lf 139104127639781) (lf 135802974158916) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2214797333) (lf 3260747) (lf 9445804944504986124382) (lf 2214797333)) (node (lf 16443187381) (lf 1135023667417153620) (lf 16443187381) (lf 16443187381)) (node (lf 8120967253) (lf 9372026949020989390894) (lf 8120967253) (lf 8120967253)) (node (lf 132507192107185) (lf 792711604306575374) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 122606218076303) (lf 878304192119652376) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980123821) (lf 9150593950447406153752) (lf 16980123821) (lf 16980123821)) (node (lf 105785658228184424664186958) (lf 9298167936022699835476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2056315) (lf 8781442893991406600212) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1351813) (lf 141304359002305) (lf 9445525687243228184608) (lf 1351813)) (node (lf 11745419399) (lf 1035935127954047016) (lf 11745419399) (lf 11745419399)) (node (lf 1646665) (lf 8855446048566051340318) (lf 1646665) (lf 1646665)) (node (lf 6913040457) (lf 806234503990509600) (lf 6913040457) (lf 6913040457))) (node (node (lf 1812127763) (lf 3424553) (lf 1062946276331094064) (lf 1812127763)) (node (lf 26941189365801) (lf 1008908580441292858) (lf 26941189365801) (lf 26941189365801)) (node (lf 7583965263) (lf 8486403088396713525292) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574827) (lf 129754385449040) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 102814874558611) (lf 3277149) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564839) (lf 1117015862219309152) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 9298276008120105762874) (lf 6241869851) (lf 6241869851)) (node (lf 2056439) (lf 8707754993589701623822) (lf 2056439) (lf 2056439))) (node (node (lf 35736342732825) (lf 878294296783290396) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 8855193845887406506012) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 9372081014206750490710) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14020102025499227619436) (lf 8707854076080038838292) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 13356032135) (lf 141303419248833) (lf 1153009474127659040) (lf 13356032135)) (node (lf 828759099802173604) (lf 954857688331354156) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876623) (lf 9371729708147047514152) (lf 876623) (lf 876623)) (node (lf 7583899689) (lf 891811143516471332) (lf 7583899689) (lf 7583899689))) (node (node (lf 83418980840614172431630340) (lf 3506485) (lf 120952453726276) (lf 83418980840614172431630340)) (node (lf 7583703081) (lf 1026926277485690944) (lf 7583703081) (lf 7583703081)) (node (lf 7852433429) (lf 9298167914032467279916) (lf 7852433429) (lf 7852433429)) (node (lf 140203907735759) (lf 8117234003248553295886) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6241394717) (lf 3342701) (lf 6241394717) (lf 6241394717)) (node (lf 8120639513) (lf 1144039662764933220) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 9372062987713613070400) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566549) (lf 9445795893325266255886) (lf 8389566549) (lf 8389566549))) (node (node (lf 123708011454617) (lf 1080971123422527516) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 7379535384781250838556) (lf 1581121) (lf 1581121)) (node (lf 53332555735073) (lf 9298276037806919712880) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980549869) (lf 738675005847797786) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 286739) (lf 9445881518900173848766) (lf 891797393983979546) (lf 286739)) (node (lf 88255274414894044227608580) (lf 1008893187278503966) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197695649) (lf 9298113862040845713436) (lf 141300197695649) (lf 141300197695649)) (node (lf 8634112179769926238370) (lf 1112510063769780238) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1207006484530167812) (lf 3326221) (lf 1062939679261229092) (lf 1207006484530167812)) (node (lf 7315234853) (lf 1008901983371526190) (lf 7315234853) (lf 7315234853)) (node (lf 5436448837) (lf 8855446054063609479208) (lf 5436448837) (lf 5436448837)) (node (lf 68727060930661) (lf 135801497845808) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268893331) (lf 3227973) (lf 1071977664975962192) (lf 10268893331)) (node (lf 434227) (lf 1144024269602144328) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 8265096203806836424750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084202545) (lf 8191075022739054264334) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 86441664369572614550765582) (lf 3359103) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953542813) (lf 8412490000317058220056) (lf 12953542813) (lf 12953542813)) (node (lf 9298167940976811344028) (lf 9150620998433449492552) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2040055) (lf 738671708118220820) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335443) (lf 70926889525345) (lf 8117306070738196004896) (lf 1335443)) (node (lf 8412526040113757855876) (lf 878304193193394216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 9298239962830412316700) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1062947928283119636) (lf 1892455) (lf 1892455))) (node (node (lf 663567) (lf 3293467) (lf 990888681219326000) (lf 663567)) (node (lf 105015240155279) (lf 1008913530995081268) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731143) (lf 9150368781461153497132) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091597) (lf 122057803939908) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10805780629) (lf 3211601) (lf 10805780629) (lf 10805780629)) (node (lf 16443154581) (lf 1026938372113596502) (lf 16443154581) (lf 16443154581)) (node (lf 8120967241) (lf 8412616116499787612212) (lf 8120967241) (lf 8120967241)) (node (lf 1153054011731837104) (lf 8191147080333092323342) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 8191075032088930599054) (lf 1008913529116033048) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980025501) (lf 9150296715071022415900) (lf 16980025501) (lf 16980025501)) (node (lf 140202833862871) (lf 8855473099850629562452) (lf 140202833862871) (lf 140202833862871)) (node (lf 8255135803) (lf 990873288056537108) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2617368583) (lf 141304358904033) (lf 999887084515262496) (lf 2617368583)) (node (lf 1384489) (lf 1116999921246863400) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 7379472340983537303592) (lf 5436416071) (lf 5436416071)) (node (lf 7584145449) (lf 98417028661280) (lf 7584145449) (lf 7584145449))) (node (node (lf 10403111059) (lf 3244331) (lf 8707854091473201627184) (lf 10403111059)) (node (lf 35737416622121) (lf 1035935129162006586) (lf 35737416622121) (lf 35737416622121)) (node (lf 101553901350691461298487368) (lf 8412670155297269645356) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826438324327) (lf 135805658841168) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 8043618172539944263818) (lf 3211615) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023591) (lf 1144037459983581280) (lf 2023591) (lf 2023591)) (node (lf 14967087323) (lf 8855337980866691924032) (lf 14967087323) (lf 14967087323)) (node (lf 2056419) (lf 999877188910710798) (lf 2056419) (lf 2056419))) (node (node (lf 6509830169) (lf 878297595318222876) (lf 6509830169) (lf 6509830169)) (node (lf 4228243487) (lf 6420241642551826022428) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329693) (lf 9298240000213807661152) (lf 70925010329693) (lf 70925010329693)) (node (lf 14020102025498824900700) (lf 9445732846229017837588) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 13490135173) (lf 9482770506746634698944) (lf 9445723845626832846880) (lf 13490135173)) (node (lf 7181131823) (lf 1026915282369413164) (lf 7181131823) (lf 7181131823)) (node (lf 1695949) (lf 8265006128515753967656) (lf 1695949) (lf 1695949)) (node (lf 13282196221107966115880) (lf 1112510065246175268) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 117110136283283) (lf 3506487) (lf 140746078945348) (lf 117110136283283)) (node (lf 106114751783085) (lf 1080971125838446656) (lf 106114751783085) (lf 106114751783085)) (node (lf 134155184283858) (lf 9150611975841031946284) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773452463) (lf 5903651735997144842254) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805813403) (lf 3285391) (lf 10805813403) (lf 10805813403)) (node (lf 16711622837) (lf 1144040762276560998) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 8486457146985404858440) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852433461) (lf 693635711039127572) (lf 7852433461) (lf 7852433461))) (node (node (lf 1008911880453079196) (lf 1135014318951071772) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11806492703664705568800) (lf 7822284264148849655836) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8657838113) (lf 98418102820912) (lf 8657838113) (lf 8657838113)) (node (lf 2089087) (lf 8707601877799440515098) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1106053) (lf 70927023841393) (lf 1071941381092147226) (lf 1106053)) (node (lf 125906229436579) (lf 1080950781316562974) (lf 125906229436579) (lf 125906229436579)) (node (lf 565315) (lf 8412724189696705167388) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1112519959374577678) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154370575) (lf 3457297) (lf 990882084149657636) (lf 3154370575)) (node (lf 15906218149) (lf 1035935128356700206) (lf 15906218149) (lf 15906218149)) (node (lf 6241755205) (lf 8855464068462118993960) (lf 6241755205) (lf 6241755205)) (node (lf 110016824881924623630630988) (lf 1112511165563125808) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10671546515) (lf 3162439) (lf 1153043558988234832) (lf 10671546515)) (node (lf 1466531) (lf 1008922877850550356) (lf 1466531) (lf 1466531)) (node (lf 5839167513) (lf 8855446057362144362542) (lf 5839167513) (lf 5839167513)) (node (lf 7584194609) (lf 6493992582353198022670) (lf 7584194609) (lf 7584194609))) (node (node (lf 122606352326811) (lf 3539327) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980074677) (lf 8265042148516679974936) (lf 16980074677) (lf 16980074677)) (node (lf 1826911) (lf 8265105231896812109908) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 8781388850795878055956) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 70926621089857) (lf 9445471644047699640352) (lf 1089541)) (node (lf 6912598055) (lf 900827139132686376) (lf 6912598055) (lf 6912598055)) (node (lf 98531217785703672605851654) (lf 9372080982320913285148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 806241100657721370) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 401441) (lf 3440927) (lf 1153018270220582960) (lf 401441)) (node (lf 131404458745999) (lf 1116999922052169780) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 8265006130714777223212) (lf 7449731087) (lf 7449731087)) (node (lf 9298240007368016167116) (lf 130853897093188) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269787) (lf 3342673) (lf 1269787) (lf 1269787)) (node (lf 1515699) (lf 1135024766928781398) (lf 1515699) (lf 1515699)) (node (lf 12691900407449786155080) (lf 7896161328929044070458) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140753663525040) (lf 891790796243107854) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 8191210140077751713934) (lf 1080971123154092056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135012671697354908) (lf 6641584557038233780252) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 140202699612375) (lf 9298239993616737894484) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114816747) (lf 891794095449096212) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1171591) (lf 141304224751841) (lf 891800692518862880) (lf 1171591)) (node (lf 10920724719606218145828) (lf 878297596391964716) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5436416069) (lf 9297933724652820332584) (lf 5436416069) (lf 5436416069)) (node (lf 8121098341) (lf 1112510064977739808) (lf 8121098341) (lf 8121098341))) (node (node (lf 1220629) (lf 3359023) (lf 8781650074967428808752) (lf 1220629)) (node (lf 7583703087) (lf 1135009370007896122) (lf 7583703087) (lf 7583703087)) (node (lf 14698602707) (lf 9298113870836938735660) (lf 14698602707) (lf 14698602707)) (node (lf 110621361578709332567834702) (lf 1153052358504087662) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 18143888236565) (lf 3514795) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543157) (lf 1080989264223535204) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 9150593972437638709312) (lf 14967070931) (lf 14967070931)) (node (lf 1859763) (lf 8191345238716696985614) (lf 1859763) (lf 1859763))) (node (node (lf 106113677910173) (lf 878307490923020316) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 8486276978811053899804) (lf 12953575583) (lf 12953575583)) (node (lf 6510338081) (lf 9372081019704308629600) (lf 6510338081) (lf 6510338081)) (node (lf 16980599021) (lf 6051252716781923729434) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 109961364422788) (lf 3227907) (lf 9445804910420125663264) (lf 109961364422788)) (node (lf 1342130966965354530) (lf 1080958476085649452) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1679499) (lf 8412616109902717845544) (lf 1679499) (lf 1679499)) (node (lf 7449976939) (lf 1112518861339328548) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 3506491) (lf 1071978764487606340) (lf 117110136316053)) (node (lf 132504104607919) (lf 1135014321366990912) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364884) (lf 9298239971626505338924) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8855513644349823500462) (lf 693632413309550606) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14832345243) (lf 3359091) (lf 14832345243) (lf 14832345243)) (node (lf 12416524441) (lf 1135039060579942512) (lf 12416524441) (lf 12416524441)) (node (lf 105181121517887267174711324) (lf 8265105225299742343240) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16712114357) (lf 8781343814799604269076) (lf 16712114357) (lf 16712114357))) (node (node (lf 303139) (lf 878296495940796446) (lf 303139) (lf 303139)) (node (lf 12953575601) (lf 7822320292945868685340) (lf 12953575601) (lf 12953575601)) (node (lf 141302345490593) (lf 806234502782550030) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711701987074490430) (lf 792718202181648410) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1597573) (lf 70927023808609) (lf 8781650062872800903194) (lf 1597573)) (node (lf 125906229469349) (lf 1134993976845107230) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 8486529180390187106332) (lf 1630403) (lf 1630403)) (node (lf 130307497681061) (lf 806241100255068180) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 113811198828687) (lf 3326229) (lf 1153011673150914596) (lf 113811198828687)) (node (lf 7449485359) (lf 1116999921649516590) (lf 7449485359) (lf 7449485359)) (node (lf 761933) (lf 9150666016837537234984) (lf 761933) (lf 761933)) (node (lf 110016824868412175078228012) (lf 1112519961656279088) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14429642887) (lf 3293511) (lf 9445732885811436437596) (lf 14429642887)) (node (lf 11363716797751741530132) (lf 1080980471888609364) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120885321) (lf 8855464071760653877294) (lf 8120885321) (lf 8120885321)) (node (lf 8657969233) (lf 8117306060842591354894) (lf 8657969233) (lf 8657969233))) (node (node (lf 122606352326799) (lf 878294296514854936) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953493677) (lf 8412670144302153367576) (lf 12953493677) (lf 12953493677)) (node (lf 69825498701855) (lf 9371909876321398472788) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315284664) (lf 792714903646765076) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2483200005) (lf 116061638510494949099438144) (lf 8117360113933724549152) (lf 2483200005)) (node (lf 11342766215) (lf 1008898684836642856) (lf 11342766215) (lf 11342766215)) (node (lf 7896134315035445444742) (lf 8264916051025648255006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720617126) (lf 98416626106394) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1225023082331373582) (lf 3227941) (lf 8707755012281399296048) (lf 1225023082331373582)) (node (lf 1071961176731410574) (lf 864793392365174842) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040845519) (lf 9371810775139363586092) (lf 16040845519) (lf 16040845519)) (node (lf 9298226494919463764140) (lf 120958292295760) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10404368998033204142098) (lf 3277145) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023609) (lf 1026943873429831776) (lf 2023609) (lf 2023609)) (node (lf 1794139) (lf 9298113878533520130106) (lf 1794139) (lf 1794139)) (node (lf 2056437) (lf 1062927584633323534) (lf 2056437) (lf 2056437))) (node (node (lf 35736342749213) (lf 1144021517937393688) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 7822176177757792567324) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 9298167937122211463254) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9372081034554964132026) (lf 1062930883168305172) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 10134610055) (lf 141304224555201) (lf 990879885126402080) (lf 10134610055)) (node (lf 101716705222821) (lf 878304193461829676) (lf 101716705222821) (lf 101716705222821)) (node (lf 647245) (lf 8412499016312405999656) (lf 647245) (lf 647245)) (node (lf 8120999977) (lf 806241101328810020) (lf 8120999977) (lf 8120999977))) (node (node (lf 46732801155093) (lf 3375413) (lf 108857020432452) (lf 46732801155093)) (node (lf 4362477613) (lf 954870336271843392) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 8412724198492798189612) (lf 1744981) (lf 1744981)) (node (lf 110621361574202983892762670) (lf 6051198666989325418510) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 51129237069845) (lf 3195245) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543145) (lf 1117018065000661092) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 9150666030031676768320) (lf 16846119067) (lf 16846119067)) (node (lf 8389599349) (lf 8707863079980758712334) (lf 8389599349) (lf 8389599349))) (node (node (lf 123708011454623) (lf 1008892087766876188) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325179) (lf 9371720694350722990108) (lf 17114325179) (lf 17114325179)) (node (lf 6510321745) (lf 9150666050922397696102) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653533) (lf 8117288053041151606810) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 109962438312068) (lf 3514795) (lf 8117360116132747804708) (lf 109962438312068)) (node (lf 401453) (lf 1135001673426501676) (lf 401453) (lf 401453)) (node (lf 1695883) (lf 7896161319033439420456) (lf 1695883) (lf 1695883)) (node (lf 16040960235) (lf 96761587064880) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309074) (lf 3408193) (lf 990900775847329862) (lf 7822230220957885309074)) (node (lf 132504104607913) (lf 963880284506996808) (lf 132504104607913) (lf 132504104607913)) (node (lf 103367511432038389123694614) (lf 9372080991117006307372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1974385) (lf 8781343811501069385742) (lf 1974385) (lf 1974385))) (node (node (lf 14832345237) (lf 3449251) (lf 14832345237) (lf 14832345237)) (node (lf 1531963) (lf 1135043458626453624) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 8412724213885960978504) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547861) (lf 720657308803399700) (lf 16443547861) (lf 16443547861))) (node (node (lf 1017911383462019235) (lf 878300893987373086) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197744801) (lf 8486403079600620503068) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564941984) (lf 78069889392654) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887647) (lf 8781442897289941483546) (lf 141304358887647) (lf 141304358887647)))))) (node (node (node (node (node (lf 155655) (lf 9445881521099734106334) (lf 999883785980379162) (lf 155655)) (node (lf 55528894341157) (lf 900827138461597726) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559281) (lf 8412670146501176623132) (lf 17248559281) (lf 17248559281)) (node (lf 15369789603) (lf 98415820800014) (lf 15369789603) (lf 15369789603))) (node (node (lf 368669) (lf 3244301) (lf 90165322743844) (lf 368669)) (node (lf 3288703013) (lf 878307492130979886) (lf 3288703013) (lf 3288703013)) (node (lf 1925259) (lf 9371900844932887904296) (lf 1925259) (lf 1925259)) (node (lf 68726792478821) (lf 96762392371248) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 2080579607) (lf 3547567) (lf 8781650087062056714310) (lf 2080579607)) (node (lf 1080969475564880040) (lf 1080973874818842696) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1108007568553951382) (lf 9371810776238875213870) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7584211025) (lf 7305631307199385174030) (lf 7584211025) (lf 7584211025))) (node (node (lf 52228882915343) (lf 3416479) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126004372998078618) (lf 8855139800492854706200) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053717661) (lf 8855464086054305038408) (lf 139103053717661) (lf 139103053717661)) (node (lf 1040503) (lf 6493992585651732906004) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1204363) (lf 70926889590897) (lf 738678304382681120) (lf 1204363)) (node (lf 8412490009117514285188) (lf 783718703467708456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 9150620974244193681436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134155788370084) (lf 135799618797588) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 7600842271574514024582) (lf 3195163) (lf 9445804912619148918820) (lf 7600842271574514024582)) (node (lf 91277957943850287122137102) (lf 900827139937992756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747535) (lf 7084333445201925619756) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091621) (lf 12013142084) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10330428900450345598996) (lf 3293515) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101716973625493) (lf 1144030866671910996) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510256153) (lf 9298276001523035996206) (lf 6510256153) (lf 6510256153)) (node (lf 141303419363505) (lf 7305703364793423233038) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 122606218043535) (lf 878307490654584856) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980123805) (lf 8855464059666025971736) (lf 16980123805) (lf 16980123805)) (node (lf 105784551419033653416149022) (lf 8855464092651374805076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523849851) (lf 9445525680646158417940) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074183301) (lf 141304358969585) (lf 891800691847757856) (lf 11074183301)) (node (lf 15503581351) (lf 1080956278874701864) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 9298167906335885885470) (lf 44535120453701) (lf 44535120453701)) (node (lf 6913040425) (lf 1112479278651703328) (lf 6913040425) (lf 6913040425))) (node (node (lf 10134659219) (lf 3457321) (lf 1071953475720052784) (lf 10134659219)) (node (lf 35737416622125) (lf 1008913531397734458) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223433) (lf 8855337969871575646252) (lf 6510223433) (lf 6510223433)) (node (lf 69826572574823) (lf 135805524607056) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 120407194820755) (lf 3293533) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564823) (lf 1117015865977405536) (lf 1564823) (lf 1564823)) (node (lf 6376087635) (lf 8265042170506912530496) (lf 6376087635) (lf 6376087635)) (node (lf 2023651) (lf 8781541969884674048014) (lf 2023651) (lf 2023651))) (node (node (lf 4362346525) (lf 774704907143184412) (lf 4362346525) (lf 4362346525)) (node (lf 4228341807) (lf 9150341751067296202780) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 8486529217773582450784) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619420) (lf 8781641052375011262484) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 11342651527) (lf 9482770506747171700960) (lf 8191345248612301635616) (lf 11342651527)) (node (lf 3959808045) (lf 954870334929666092) (lf 3959808045) (lf 3959808045)) (node (lf 876611) (lf 7822257249148155150376) (lf 876611) (lf 876611)) (node (lf 8120770601) (lf 98417297195044) (lf 8120770601) (lf 8120770601))) (node (node (lf 83418980840616371454885892) (lf 3522869) (lf 122052099571780) (lf 83418980840616371454885892)) (node (lf 7583834161) (lf 1026927930309902400) (lf 7583834161) (lf 7583834161)) (node (lf 51132995510293) (lf 9371954890327439704108) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735727) (lf 8707529813608332689422) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6241361941) (lf 3162479) (lf 6241361941) (lf 6241361941)) (node (lf 12953526453) (lf 1080990367493259366) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 9372081002112122585152) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566517) (lf 9445804900524521013262) (lf 8389566517) (lf 8389566517))) (node (node (lf 864779649745649816) (lf 1116978478823964700) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862469153) (lf 7822257242551085383708) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010313249) (lf 9372063014101892137072) (lf 70925010313249) (lf 70925010313249)) (node (lf 16980549853) (lf 738675006653104154) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 548883) (lf 9408965512754617893054) (lf 990876586591518746) (lf 548883)) (node (lf 95119098552483) (lf 1026907585788018718) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197630113) (lf 8265105201110486532124) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 1112511163281424398) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3162383) (lf 1071946878650187812) (lf 1171471)) (node (lf 11879686309) (lf 1008913530592428078) (lf 11879686309) (lf 11879686309)) (node (lf 6241787981) (lf 9150593959243499175976) (lf 6241787981) (lf 6241787981)) (node (lf 62129722662957) (lf 990890336124108848) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10671562903) (lf 3260741) (lf 1153042459476590672) (lf 10671562903)) (node (lf 483379) (lf 963886881576763476) (lf 483379) (lf 483379)) (node (lf 6510272597) (lf 8855392014166615818286) (lf 6510272597) (lf 6510272597)) (node (lf 62129856716849) (lf 8707583856803861233678) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521357615255) (lf 3383707) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980123835) (lf 8265006119719660945432) (lf 16980123835) (lf 16980123835)) (node (lf 9298167940976811278492) (lf 9371981927318366765128) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2089207) (lf 8117306064141126238228) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597587) (lf 70926889525313) (lf 8191093047033168429088) (lf 1597587)) (node (lf 1368103) (lf 864783496760524840) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 9372026939125384740892) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913024071) (lf 1112518860265586708) (lf 6913024071) (lf 6913024071))) (node (node (lf 3288604687) (lf 3326235) (lf 999895880608284720) (lf 3288604687)) (node (lf 131404458762415) (lf 1026919680415924276) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 9297942734051098345516) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091565) (lf 135804584968260) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12416393365) (lf 3244369) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 1026938375871692886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510157849) (lf 7822320309438543102010) (lf 6510157849) (lf 6510157849)) (node (lf 132507124990128) (lf 8707655914397899292686) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8191210140627843104918) (lf 1026904287253135384) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16979959965) (lf 9371657643955939688476) (lf 16979959965) (lf 16979959965)) (node (lf 123710025162911) (lf 9150621005030519259220) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114833147) (lf 999880487445495828) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4764852231) (lf 141304358904001) (lf 1062937480237973536) (lf 4764852231)) (node (lf 2751782949) (lf 1135014319756378152) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 7822194198753371848744) (lf 5436416071) (lf 5436416071)) (node (lf 8121016393) (lf 135800424005664) (lf 8121016393) (lf 8121016393))) (node (node (lf 14161207443) (lf 3260715) (lf 8781641067768174051376) (lf 14161207443)) (node (lf 3288719401) (lf 1080971125435793466) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 8486457131592242069548) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 140749501890640) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8043618171440365453450) (lf 3244383) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023575) (lf 1144037463741677664) (lf 2023575) (lf 2023575)) (node (lf 14832853203) (lf 8265096213702441074752) (lf 14832853203) (lf 14832853203)) (node (lf 2056403) (lf 1062927584633421838) (lf 2056403) (lf 2056403))) (node (node (lf 6510092321) (lf 878300893853155356) (lf 6510092321) (lf 6510092321)) (node (lf 8523341871) (lf 7379472334386467536924) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051105) (lf 9372026976508780085344) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768221) (lf 8781713109969049321492) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13490266245) (lf 9482770504547611443392) (lf 8707863089876363362336) (lf 13490266245)) (node (lf 1342104577880981538) (lf 1026927928967725100) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1679555) (lf 9150449844055423057960) (lf 1679555) (lf 1679555)) (node (lf 13282196226605658472488) (lf 999897534573559844) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 99516339658901) (lf 3359035) (lf 1062970465587003460) (lf 99516339658901)) (node (lf 132503030849709) (lf 1116998270033264704) (lf 132503030849709) (lf 132503030849709)) (node (lf 120960574963860) (lf 8855473077860397006892) (lf 120960574963860) (lf 120960574963860)) (node (lf 140203773255855) (lf 6051225688587089690638) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121506840682651) (lf 3309935) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526441) (lf 1117024658312331376) (lf 12953526441) (lf 12953526441)) (node (lf 105181121531399715726983244) (lf 8855392028460266979400) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980582645) (lf 693635711844433940) (lf 16980582645) (lf 16980582645))) (node (node (lf 1008911880453079192) (lf 1144021518205829148) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11806492703664705503264) (lf 8265006121918684200988) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 70925010214945) (lf 806225706689396750) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023726687) (lf 8781388854094412939290) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1138821) (lf 70927023841377) (lf 1153006175592775706) (lf 1138821)) (node (lf 99517413531813) (lf 1080971123556745246) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 8855446047466539712540) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1112477078823108628) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301854223) (lf 3490065) (lf 999889283538616356) (lf 5301854223)) (node (lf 129754184655012) (lf 1080959577409585198) (lf 129754184655012) (lf 129754184655012)) (node (lf 7315497029) (lf 9150611973642008690728) (lf 7315497029) (lf 7315497029)) (node (lf 110016824881924623630630956) (lf 1062947930162167856) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14429642899) (lf 3211591) (lf 1071986461069115472) (lf 14429642899)) (node (lf 1466515) (lf 1026937272601968724) (lf 1466515) (lf 1466515)) (node (lf 6510272585) (lf 9150593962542034059310) (lf 6510272585) (lf 6510272585)) (node (lf 70926084186193) (lf 738668408778031118) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88521357582479) (lf 3309953) (lf 88521357582479) (lf 88521357582479)) (node (lf 12550774941) (lf 9150485864056349065240) (lf 12550774941) (lf 12550774941)) (node (lf 53332690034775) (lf 8412679184486756958292) (lf 53332690034775) (lf 53332690034775)) (node (lf 991349) (lf 9445471637450629873684) (lf 991349) (lf 991349)))) (node (node (node (lf 172037) (lf 70926620958785) (lf 792721499911225376) (lf 172037)) (node (lf 6912532487) (lf 954855489308098600) (lf 6912532487) (lf 6912532487)) (node (lf 127008023060679) (lf 6420223629252828135454) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846534) (lf 1112485875318915098) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 663585) (lf 3490079) (lf 891809488611885104) (lf 663585)) (node (lf 855780697969049742) (lf 1135006071473012788) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972615) (lf 8855301941074556616748) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007368016167084) (lf 135805658841156) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 32437673631771) (lf 3424599) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 1144031962425442390) (lf 1564857) (lf 1564857)) (node (lf 12691792315561036808216) (lf 8265096210403906191418) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1007733) (lf 78070694838286) (lf 1007733) (lf 1007733))) (node (node (lf 1318945) (lf 1116999920173121560) (lf 1318945) (lf 1318945)) (node (lf 1135012671697289372) (lf 6862945485923151052828) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 122610245099679) (lf 9298276022413756923988) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816731) (lf 8117459186528457113620) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1237127) (lf 141304224751809) (lf 8707755003485306273824) (lf 1237127)) (node (lf 97318121824421) (lf 810742500255236140) (lf 97318121824421) (lf 97318121824421)) (node (lf 598085) (lf 6862972514117985091624) (lf 598085) (lf 598085)) (node (lf 7584129097) (lf 1112511164489383968) (lf 7584129097) (lf 7584129097))) (node (node (lf 29139004465171) (lf 3440943) (lf 9445732861622180626480) (lf 29139004465171)) (node (lf 35737416605737) (lf 1135014320964337722) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 8265105209906579554348) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 1153057310265835630) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214830107) (lf 3228009) (lf 2214830107) (lf 2214830107)) (node (lf 3825639465) (lf 1080989267981631588) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 9298167925027583557696) (lf 16846151899) (lf 16846151899)) (node (lf 1728691) (lf 8707854072781503954958) (lf 1728691) (lf 1728691))) (node (node (lf 123705863954589) (lf 954848892238331932) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 8855211860285916020764) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329681) (lf 8855473108646722584676) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980599005) (lf 6493974574551758274586) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 109962438164612) (lf 3293443) (lf 792723698934480932) (lf 109962438164612)) (node (lf 1342130966965370914) (lf 1080971124496269356) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695939) (lf 8486403086197690269736) (lf 1695939) (lf 1695939)) (node (lf 893035) (lf 1071955128611618852) (lf 893035) (lf 893035))) (node (node (lf 117110136348821) (lf 3522875) (lf 1153043558988234820) (lf 117110136348821)) (node (lf 106114751766697) (lf 1144019867797536832) (lf 106114751766697) (lf 106114751766697)) (node (lf 134155184283796) (lf 9372026947921477763116) (lf 134155184283796) (lf 134155184283796)) (node (lf 9372026984762365821102) (lf 8117261024846317568014) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805813397) (lf 3391859) (lf 10805813397) (lf 10805813397)) (node (lf 16711622825) (lf 1144046255204073539) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715324264476) (lf 8412679177889687191624) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16980549861) (lf 9445426601454356086804) (lf 16980549861) (lf 16980549861))) (node (node (lf 11208532131) (lf 783713205909569566) (lf 11208532131) (lf 11208532131)) (node (lf 12953575585) (lf 7896107269240841109532) (lf 12953575585) (lf 12953575585)) (node (lf 141302345474209) (lf 1112479277443743758) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457101795695841518534718) (lf 8117360110635189665818) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138823) (lf 70927023808577) (lf 8781713113267584204826) (lf 1138823)) (node (lf 125905424130181) (lf 1135014319085289502) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 8855464061865049227292) (lf 1728707) (lf 1728707)) (node (lf 134706081079461) (lf 1112485874916261908) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 783713206178758790) (lf 3375385) (lf 8191345250811324891172) (lf 783713206178758790)) (node (lf 26941189316623) (lf 1135002772938129454) (lf 26941189316623) (lf 26941189316623)) (node (lf 893005) (lf 9298239969427482083368) (lf 893005) (lf 893005)) (node (lf 110016824881924623227781164) (lf 1153019922709741616) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7895918115861830975622) (lf 3162443) (lf 8781713149551467921500) (lf 7895918115861830975622)) (node (lf 11363716796102272647188) (lf 1117009265149542484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5839069209) (lf 9150611976940543574062) (lf 5839069209) (lf 5839069209)) (node (lf 8657969201) (lf 8707601871202370748430) (lf 8657969201) (lf 8657969201))) (node (node (lf 122608365609119) (lf 878296495538143256) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953493661) (lf 9150539907251877609496) (lf 12953493661) (lf 12953493661)) (node (lf 69825364451415) (lf 8412724220483030745172) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153058410315284664) (lf 8117360107336654782484) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4630683653) (lf 141304359002361) (lf 8191147090228696973344) (lf 4630683653)) (node (lf 15503532199) (lf 1008913530189774888) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 9371720695450234617886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 84670381948954) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 3260709) (lf 9445624775231123537968) (lf 1204243)) (node (lf 8781505959783715618958) (lf 878307492936286266) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972559) (lf 7822320301741961707564) (lf 14966972559) (lf 14966972559)) (node (lf 9298240007367613317292) (lf 135804450734160) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10404369013426501156891) (lf 3178845) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564851) (lf 1035951072684589152) (lf 1564851) (lf 1564851)) (node (lf 6376104027) (lf 8855446063959214129210) (lf 6376104027) (lf 6376104027)) (node (lf 2007267) (lf 1071934784022282254) (lf 2007267) (lf 2007267))) (node (node (lf 35736342749209) (lf 711654512359882780) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 8264898035527627112476) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 8855473100950141190230) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2072701) (lf 1071938082557263892) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 141303956250849) (lf 999887084515360800) (lf 11208351879)) (node (lf 11879653541) (lf 864785695783780396) (lf 11879653541) (lf 11879653541)) (node (lf 745549) (lf 8486285992607378423848) (lf 745549) (lf 745549)) (node (lf 6778593321) (lf 1112485875990003748) (lf 6778593321) (lf 6778593321))) (node (node (lf 46732801187861) (lf 3391797) (lf 999907975236206660) (lf 46732801187861)) (node (lf 62126769446957) (lf 963877535526600768) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241820741) (lf 8486511174787770613804) (lf 6241820741) (lf 6241820741)) (node (lf 140203907735787) (lf 6493920524759159963662) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6241361947) (lf 3244397) (lf 6241361947) (lf 6241361947)) (node (lf 4362543129) (lf 1135032459752079460) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 9298239982621621616704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131093) (lf 8781650056275731136526) (lf 8121131093) (lf 8121131093))) (node (node (lf 106113677893785) (lf 1008913529384468508) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226783) (lf 7822203199355556839452) (lf 12819226783) (lf 12819226783)) (node (lf 8657838173) (lf 9298240003512342544486) (lf 8657838173) (lf 8657838173)) (node (lf 17249050861) (lf 8707583863400931000346) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1171595) (lf 3547567) (lf 8191147092427720228900) (lf 1171595)) (node (lf 7315267629) (lf 1135014320024813612) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 8265096200508301541416) (lf 1794243) (lf 1794243)) (node (lf 15906726115) (lf 98418102403120) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230218758660702340) (lf 3440961) (lf 999907975236288582) (lf 7822230218758660702340)) (node (lf 864788446912544936) (lf 1008916280780783688) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976631495) (lf 9150422825756193669166) (lf 122609976631495) (lf 122609976631495)) (node (lf 7584211053) (lf 9445426598155821203470) (lf 7584211053) (lf 7584211053))) (node (node (lf 990879889489084564) (lf 3187075) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11585104751532957909018) (lf 1144050654123114616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890928797) (lf 8855446071655795523656) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547829) (lf 720657309608706068) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 837756401438113822) (lf 1351717) (lf 1351717)) (node (lf 12953526449) (lf 8855337961075482624028) (lf 12953526449) (lf 12953526449)) (node (lf 1153045214564941984) (lf 98415820701710) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887615) (lf 9445525683944693301274) (lf 141304358887615) (lf 141304358887615)))))))
set_option maxRecDepth 524288 in
private def p39089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121423a807f16f62d1440b882d16fe2dbc47391d915a22a6c92f858f23ce15ac931cf2b015a4302930c08100fe20a48f08a0d11ce47645628a8d026e0254778525f8746099c53c51e7a3ce279a92ec08100fe3bc4795815f0bbe27728c6c78d2319496e15d89f68f471e343d149cb881249524dfc9bf012a272a92cc08100fe3bc40568ff4a4af0adc12386f0a4ab48dc03f92539e0602b481d5251802e007c1b8836f00e527fe4f9826713fd493e242847d0b8249242dd524d9302257290dc08100fe486a925d1c90639455e1bc9156a493020403f83d5023606aa923c3d7109e1042922c33908210dfe187813706fd490e187837ea483020403f833b066e06aa4f8d23d1022239c426884913fe285450c87a906c21d741f58905120e262c3e286630caa1a1434889f1141e27cc91fc21b052d48f61df83c513fe239c510523b91f648e64c7898ca46f01fc0549235816e3ca2919d1d315dd1e763c683770f3948c62a58187027948be1a38410a45b2a341338a68a457030c09e490b9302242a914c91512b5489e03f9225a4323cca911c13d24434504441521f899e142290ec88d11f2244a90dc3df056e0d2c0d55219815a43228ecc07f23b1485e4828907131548564be88e0a427037418e48ef931e23ba908c23b056e0cdc132520f87be0ada906c07f24173b7c0568f9ca4133c14903c0ad209148160af8f6ca40708fc31d520191fa0fa28fdc3d323f547fe7be81571ed947f61d786b8a3f708ec17882b6a3f31e343ce51f7850242628fac78d22ad47ce3bb86a70fd547c61f086e704760b028edc78d06ee455a8dfc3e10de92bae8df8b4116de20dc57551bfa37e476c4198ae0a3b720d441b8b408b6b476c2da51e387820fa28edd1db23c5479e4ee882913d5239e1ee91e690ff21fc473431d861a0c728f7c78f0f5e201a8e6c0d502c247325b9cb731056209c5754b7396e620d457948c792e6231a8f6c07f05de47628f5c08100fe47a62d981aca3cf02048f2c3130f720e1a8f1caf7106e2d328f0d1e1169a204c5a451e1905220745c151df80fe0bd48ec51dda3ba2d044148b72a3bb209c4198b48a3b7207440f8ae0a3b31b9c15d51d78d5608a28eacaab10522ada8e9d1d3169220ac57051d3905220dc57941b194d220a453e41ad835a0d1c0d851cd82ce47328e8c7770d4e18843a687eaa3730f8c8dc51cf90fe24128e6c0811f02056c7ee48a192fa22828dcc08100fe046c8dc49758f1a1dd41b6879c910322044ba8738a397181431d5149866645241f451c991fa237e4c388dea38f1ee440548e9910223a419948c592fa23127b4c1651ed147163a88350a3871ebc3ac51c18efe46d28dfcaef10722d128ded1bd105e205457b51bd95e6208c5c151bb823e0d42451c15f02ae3e0243ec87d114546e62dc81b4a36f0c4c3c787b90eb1295e52b820304022aba52bca6d040a295a8dac311065d46ce014801704520eac11351b1a1621f0c85651ad850246b28d7cb7b16fe206457751ad850a42028d5c83116f546a61ce8228a34f127c14286770d350af63d7880885770aec1a282bca34b05e40f851a3a33e038a8d0c1f70495467e487889b92da226a8cec4cf09e5466e2a9814aa3331e4c08984cf0a0d465e3c68771173d292e3c69196946f28f45258525146d45268a488fa99131e34644462b8f22090c30586388c4b189439f862a98e3137c2718ee498df31c4636881d18dd465e1bb87730f4146566ac8dcf106a374a8c9cd5d1bca20646f351918efa18824acc85107ae202a335c9110cd621e643c8958a31f257c486c97b121946361b987a29273242c4c0893891af0a9c19988d712fa23aa21fc41d087d462e3c686df86ee1e8a2dacb7f168a209457744f78f261b7c24484d50b6a1edc2838347101513be277874109ed462639e874f09d923664b988d8a30f0c5c08a9136a30b08fc31e4b9f86ee1e825cdcb9b173e2e8c2878ba4a30703d42794c8b86f21e8a644c3790f4131f663e8c8b191e143c6414c7d98fa32242898c7e98fb14642928c7c97372e645d0851317352e6628c85251731460603f80a2a2ff091c3028638a2fb1dc43cd517b823616e41f185070e9e202a8bcc07f0142028c03b807502360f7c1ba9136a2ef1c548b8517592fe23228b9c4151106242421384dd011a054c2c85171892e184c34c516f8ae645b6444916b92da25128b4c4150c3210a28b3c415092e1864020842891a321e446851658cfa12228b1c12d01f1458602084150852082c8afc9111183254c460515d8aaa1d62465c9811195456e2ac8488a2b319ec14e8270a2af1dbc3cf51558082094430b8208a2a70dd4132515186e2104248ac97f1229453e011801b00ed453633b8698a2970ccc46e9149931e23a28a3c25f00ed4516464897f110544e61f187af2271223e4bf888ea28704ac1a8514192fe2292448c8a71302224289fc96312a6222a45ec97b117944f630a8698a27715943b287c6a2731e3c2d98843101544de3c8823f06a11fd636588230fe944d626080a6843f084c10f8032a2671e3c3769131848e18fa897d12f1bba196464d512f8c82191c64e512d8c8219146c8512b847e18e25cec5250a6214645ce4d9786aa0c34103831a973b2e746cb91298226141a6e0c7890f16370267fc3bf078233fa893c35507d5086610782190065) (ReplayFast.packedGroup 6 0x8b624b822ca2af1e348ab520390c24632482c3cf1209472e3c8920293e3135c4f842bd8f1e0af28cdc791239525663c78958a30b02048cd517b8f1e45ea8bec78d22f92e7e3c68b9ea2ff1e448bf51358f2246120a6c081029905260408148829f02040a7415181020542221c41d088510ee20e843a813f01fc04f513180fe44d2053c07f014d201e3c78806870f0c4c1c3480f8f1e203a404c78f1011052e040814a89b7107c26d47a18f1a1e823cdc78d0f3520363c7880c81a70c5c069463b8f2218ea895c791226118fe3c8863e8c6f1e4431b4d978ed6365a894c791225518e63c886388c7b1e4431e4441883a110221ec41d08791836210860c83fb0c540fe40a180fe0282577c793225114163c985048a1b1e4c28645078f26141a285c7930a15028e26080a28e971d2c577529590a6476a91ec3c3247937063c28dc0a52704c40f8496b8db216a44b5895192da2542911c15b0186488c04652918c6a092a947c4b9091149d62a89274a51b098c12d8193031e0d42942c12d24de098c12d89fb250a079a5bfc07f16fd4a2e154835092df254c4b752898cee0a144f952878fde1b62942c9fb00fe0fec178835100ba027a941c40b24ff015c93f528187f60abc183527f80b20d4293ec6750db149ee3188668845b10a403ed18f0d3101ee03d801500f90896116801b0449028e03f805f0566028a93cc36706e203e293bc1a106a149d62a78758a41b483425584ad222522b646888ac914f2604453527389d21d6291bc07f0ab2069491b488593022212938c41f09112dce0408b72a4bf2b8c57c881d15e125164a2896d121d48de92f814a96ff06445bf4ca58f6e202a650cca11922207465248c9a46e2322937c05524db010c0394c8b8f1a322a284c7930a1149ae2f981eca4d30dc40395267853209c24bbc9770e71499614c8272a4c7008c11352618046088a92fc021014122de4aa88b6a4bb02d4784525b8bc215c24ffc10f13fd49662b88941125925764ae8981125944fe89f808ca4a708ec15c489992f62262452c8a5246f25fc484493792fa24da919c0552301272e2a689caa43f1e4c90f40a580fe0292916c32706a148368839103096243fa883c4a7094a441a8f3c0ab1e8547860178488957b17d455e51dd900a17028ecc7fd0ded47562108758a3a745d44ad51c7825e0d428d7c12d00e9223647c888c917325b445c4941930225028d5c08116ff03248cd4b7b80fe01540504b73819215640a54af78f261e3c2e24af38f261e3c2dd4aef86821d5431c466b8cd610a256ac17b03e122ae4b688aa957b1ff42e047d18fa21f6c3ac4a7d808a01ca206c28f05fd0ff61fe840d06a1296e2378475143b0c5c18a8032943344fc34d496392a6258c34d4a158ffa219a501ca03142a17442ee911c942b280c88785c92229280e2e985e90bbe44224ffc07700ea0dd409949fb832e066c1a849f3893e00dc046913f0d31170e4a989628b7f170c23c85be93e3045c283498d8f1e0f748e3480b8f1e202a482c7a70f0e205436587f08f3f005c013815313fe1e7c470c323025e03e23cfc6df246e01fc53e879f102223844f98a03143a48f450c83ef11f6263c4c6890510be27c450a8a210f0e1e9c3f886c10d96496a482c6df14fa48dc92c8153090a11d448249f38f3e29f492c81530dbe48dc242847515a224162c781ed153523863cf8a7d24b21b7c3ca89f311c2280c09b8ad1120a2af24f9c79f14fa496436f8a1d026e2b4456a890591ce21aa470c79f102248dc1b083f3120a241c4c588ff12fa23843ca8a7d13fe035492c86df0eba0c7452d88e710d62b444fd8a2106520e443d389f30f8a1a148d64ad1a46e01fc5688f031536061c2f8903e95a301fc2fa85f702be3cac0c390ca94b71e7c40889ff24b2054c36f83b7076a0ca414b868502be1f323cfca7d24b21b7c913879f14b604dc56288e7157a2b544158ad0958b46bc5628af310262bda3cfc9ff02a6005c013878d0f3e0cb43b98100958b207c4158b82953f2dcc5778b7b105e2dba53eca7d24b2057c54f4ab7a466474c8d58b44953f01fc9314a9b82be40f253ec153246e121423a807f0b1e29f42f9925294fb11d4242815313fe163c0408017003e009c03f81ad03b603e41948a9b036a0d1453e4a9b802e007c1a58a7d84ca01ca197c3b7076a085c3c0832e94b7280c50e882b143127fe92c815b2419272e2f9858e925324a423549bf921624b24dcc88d11f224d236fc9cb244e49540408017003e01fc36f81e303ca0774039918b135626e477889bf002e009c043815b241a03e41c4839d13fe04dc52d49bf8f32279a4dcc9ab03c607744dc89be93ff27fc4fb49b983ba07940f18081002e009c05680871fea056c0af920d218203e42f9839d2186061c4f949ab80fe47ea36fd2511396489c92a848508ea26ac3c689b90b1e1b7c096920d0f3e1dcc53e925c8dbf1e3400b801f0dbd29f604080ad1fea4304855815b09ce275a4dcc9ab0f1a272c92a8017003e077c36fc6df00e526ae4e5922724aa121423a8a9b23c2477447391d913562b5454f826714fa0e8c1ce858f1372076450e809524b926e655b89eb002e009c4dc80f916fd26ae4e59227153647848ee91d911ce495400b802710522b1491683a3073a479c8ea926103b203e44d58b7f81b2483254dc9cb244e)) (q (ReplayFast.packedGroup 6 0x6548c147b18d7e1ae43d89320a78f0a4418453c5850207d40468875110d4efe0b793bea78712fc0ce80a0a7834b1c29f846aa77f06540f653bd881e0c229ddc8eb12554ee614184910e2619dc30a8699276a230e4618964a76f1f742c453b583ea08229d9c919125d4a060ce9280a76317c42c753af8082185c8aa915f085108b620a86130e2a08b29d6c559036545a624b9168a75719f437b4b73834a2dca9c9c04127254ea68af8208a2ef09fc8bb48d7878e235a9d3c4ad261d4e9694581a7834e028295ec67704fe4af434c53a38c0e09040fe53a1897e02829cfc0410c3210aa939c4eb24e54e7633b891ea73719dc13f8270a73319dc1385395892a4e5421346e58976016c3725397892a139c9789395928a4b7a9c9d2fb22be45529c8c61304594e3e4648428a6c7030c9b1538d8f720f74404538b87b6053a978c03f25e14e264a987c488d745ac2355301914e4c024ffc9ff00e94e1e48c88a8a4b7137c92d538380aa4a2c4c39382a70b0d449c1c12f24dd4e0608d850aa6ff150c9214939884e24e429b51778cee45da9bec54b26f712c447546e5887a1b9421f494f82ae152c0c285a7129a253c4538919027a001c219528b81424a2c8c0534d88b64dba8cfc4e3269a467c21353798c264dde992808c913b22744a442b385660ad41a8537589d24c8a9b9c05523b94dc60d381a906a14a2e1ef928aa6df011402a9146a6db060405052df8b9e4b7a9b5c1730192053a9b4c4ff09b54d9e05f800d02020c641055365842a00ca47bc8cb04e91ce692188f70e714d8e0c2854b02794d8633d8270a6bf1304050526d895a49b293bc1a324ed4d769918488a6b704bc93f5359817e038a9abc02304514d5628084daa68f10749a3534d89c64d329a9c04500e94d460328350a69f030c071534d824a038a9a5c4a10fc613ac2c8515b8cfa02048ad534987b20afa9a3c67d251d4d16140808ca687061c4bf534189f64ca299fc4fb267b18c46bc533b86de099299cc21100654cde07c878101f54cd60ce9333897e2dea998c4fb258e4c74994532f8982028c4fd8b7aa65b152c981532b8bee163a896c4c122594ca6256863108614c9e35386b306114c9690e8428a6471a04990c67f0eb148c6061815b24614c7e01680bf04460c64072531d9232250a98dc8790ce14c6627d8432a62f0a04956c67b03ea4ab298ad2750eb21a0424453138cb62f1a988c91f12994c3e33d891ea61b18e43a98506a5ab12b496a4103805a089a07ec103003203f2985c191014d4c2626e92c6a60f156c3ac52718fc61f4c93a92710eb14c160c892b0a607056c91552f1892a4bc2980c94d0b4d4bfe25d9180a5fb138c21352fb88964bca97cc05503a6066c0cb92f7930e01ca97ac7dd0d694bce30b8428a5e3139c21351078522441a977c87110de1ebc40752ed87ba1ee440752eb8c0a18e2974c46d08f61ae2973c0a100ba0d42972c4cf0a0d4b8e455846aa5c3183c35c5281897e1702883c0450e4a097c181928106120aac8a19106a5bf14fc2b851438262450a96ec503023d4b1e29f92c6a5b710cc96cd2d7084d4b5630b844b25a94b5e48a8908a5ab10a43188909122a10d2969c7991b454b464a8891aa59b4b3496748778d3a170c43b52cf8186057409e468b822a0464019468989e616422bac4e7007e126c34586890aea251495052cd914a4a82965c02100e94b260fa8270a58f17242b8515b897a456a448c89101354b1602d8032a587004c49452c183de4afe09080e2a57b23ac4ad52b5a56a09c295dc8eb127e15c295cd27f00e54ade15d84ef17bd4ad64698928a567103c0f352b182d6460a957c44500ed4ab61528270a557137c21352a983ee00ca09fc545027d4a9e2078727060d4a9647b8994a547059c01b808c931f05ac4c751a18c6a46824bec55912f94a86273842aa53f0034104529d8ffa21b294dc12b130d4a668e783eea50715140618140a4db18c421a5237886a1b5c4b7891ca447016c8eec04523b9483612f8308a3bb097c03951838192052a8bcc3fb250545ce096926ca25b0ac48c051278a9625fa883d28300e52e6615880a496ff12e421e4abd898202924cbc4bb00c2029a4c7c0c901f5261e12d826306a1261625d80610141260624c91728cd7105433546e580aa45e227bc6e509ed25fe01b92228feb0f143fa497d897a2af24bdc4bd23b9228e0ad88a292f31e048c149778a622e62213c415084d10ae20a842a884b10542124429882a10a227ec78b09f91fce3c387f28fef1e1c3fb47f18f0e1fc2218c417086110d620b843492e7190c896431f861a0c7a18dc30d063510ce20b843292db0efc893496782d62dfa4aac8f92419241e25f923691f3128c88348f7920e23da43dc97d10f5004e47c801291a723e446948c391f2230a457c8f9115d227647c889c923f260448f48b192aa22c244bc955112d22564b9889492af261c4bb4953930e2612478c98711e123564c788d49167263c459494b92a6265a49ec96d127921d64bd8874927725ec4ab492792f624ea48cc97b123123ae4bf88ea90e725fc439492592fe259a491c97f12951ce64bc873888d724942354921924611aa48fc92108d523b6493846a91d7247c235433391da0cca43dc8eb0665004e43d801290ef21dc009487590ea004a439c87300254a5e040807f0359) (q (ReplayFast.packedGroup 6 0xd2c15c54d186ea0d42a67d18b299b322c0394d7b9af6532e85894c9817243a2a63c45b00e95316022832104c2088aa61c1f522b153063f38758a97f15542dd54bd80c200caa5ccc8903e152b624086faa7e719ec9f954a78176413a6bdd0e908b235eaa4ac061126652544b784690da9509e2479426a8d3013c93650f3891e17742664d7ba1d235eca5650e18556450a804c481006535ee8748d7b016e413a6bdd0e90926529c37e8eb11d6635ec2e3933500aa43cc25284cd125a22144539009013e0bd415682a922864dcc03981e7211a00d40a99344a0134cd4879818103b606449379009265a3ec26bdd0e9266a43cc2e890e9266a43cc25284931af61bf4266892d114e438499a90f300aa529c9378fb128d206040c8932d201151a60f782f5013d438602a8eb11d6604ac098928b0976116a6bdd0e9294e3ac47599469016e413c0568f3d00f604c499a94b900aa04ac879928b097643842858d7aa7774eec26654bb87b60d42a5cd3350ba243caa34d0e9294e52b403d8eb11d66015405b904f03b651a2958c0c92562156c8c29263a66e13b407d4015802a498aa5bc6d712e3234c4b854b580b610faa59c6050c6d529ea5390e8a963368c0f08c0aa95f234498b54a7a94e413c1798eb11d665294a56c0ad1e7952ae09085c703dd52a609081e6a94f02dc87454a580aa098c12d89fb013d2b562028ad4a947064c0f354a1819a063c0a5549f8652088a5b9c17116e552760bb84090775526e12c81f704455266063812901fd51ce33d9472a92f187c30e87588cdf1e544ba866f0cd20934307822492d702848c08181053225aaa4ac4bb126624ac4b789230b5216940c084f9014e110c14c862d0db5524e0eb8984a92310242028732a91f129c25290f4a79711c49e551e1810215741c291e0a91b089c11281f906561d628b4c04122d2244446885c30c32125c0fa82830cee4584a02869d06320df43df83b8a91715140ac813c92bb257434c54898932521e01d84268d47128424186a30b213f2e7e58fbea90b119422e9483851a1a62a40c3d3057151fe08d8506a8fb156427f80d109b550aea15808ca8f7250ca3cc90d084951de3ef86b6a8eb0ffc12e8308a76f15342f893b691af235c13a4fcb89523ba42528fcb266a02dc7c24fcb9f76129c7e5535180c64d42a39c7ef0da951c608785bca8df00b400d80fea51f1074947546d80c212ec21e546b82261422a34c09f05520ab48a151e1a3c2053aa33c01526ad51969ab8072a82f12bca0b54638fd21f9c31054618afa1de43f5545f8b660f8c40647858f0a3c5c3098f1e8f0b185c30a8f3c86cb1e141b2810710f550de283897698f750dc63d864918ed517614893d6a8b712642498ea6a443030c01b814124420232a2cc5070885513e1898311289d515e0bd83b691b323644804ba3821e06d234fc0f517450436088810d00651a5e34b84610d3d515605580b91c11514e0bd94518fc21632a27c17b081251363f083b49bf3457c6fc544b892e184c22a8428a8931c8c9eb5447815a3b9a6fcce89015a37e28afc0ab0172381a106d15f041951164608f2f911602326ddc117006535ee27d8d74974b18cc2214ba38f0246d25d0cba1218a02b47974ba181722e5e0558f4e972b04540194b938fb21df42c6452f8a5e2e4c5d08b950a322e5a5d0c5210a3636025c9c52f1aea2e4c2988d7a8a5f2e942978ba10a5a2e8a297c5330a5e36ea5d2c5170a3a147c5d2409b809e12bc04d544381563cdaa20c4a50ba21332a19c03f281131d6a198c74a87f1d9c18e87cd287b21fc4c5543b8ece1f12612c651184950e64778982a86f198c3268d8ca86b192c33086651935366e3c8878f0de13656031843e9737011c07c4977973625dc6ca851b0a2a368a6cacd9b0a4e36ea4bbc52b12ee14846ca5433a86650d43328657192d50d6a198c9d0cbe376aa19c6610cce196c64a4c7598ea50cc6c3865d1b2150ce32c86631b1131d663c8c7b0caa31d2a18c675094e23aaa17c18109f216aa9acc12126b150b60af8545027950ae8b68570a85315142b954278a7e129448f4593809e10d22c6c58d08e2164a08cc119021e01d28a9c07500ee08ec8a95425a2d615daa11c9231211508644689709433127c50c808ca83f1014182541d833e06644c3541b82de4612a0cc4fb282f013c21954158ab206542de5413a2d62522967c545259d252627092c6915f22bc4a4541191060232a07c427128a15c2a06c18f11c249fc97b540b813e0aa48a15409891a109aa03c45b00f5501633b8274a80701d403b810f130d500602a912ca7ff25d411146bf901a201c19b873d23f11ade35b84730d7d4ff637182470c714fee11d8264a7f315640a649598b5a25643a78aee848300cc50e824106a14fde1e787f0a7eb0ad40cd80a4a7e70a7413953f190de21b43b78b9ea7df1ebc42187eaa7db1eac92153eb8eca15b43e352ff80c24bfa9f4c7a70fe14f9e3b2835f24254f9682587c3209d4f8e42083e10dce0af29f0c819078a0fb29efc73d0e8216b4283834710154f76370880ca7b71cec3a484f2a7b34f6463d8c770c8631d29ecd3d90cba19446c253d99b1a191c6c453d78cfa1aea9eac7af10154f4e2a684bd09114f462e584cca79f0f8c40753cd89b64c8a9c5d38b23054f2e24186b8a793154c0a7532182d6) (ReplayFast.packedGroup 6 0x9b612f82268117022c53640858052005c0428a6d29fe10148d686df074208aa042c083002e007c0428a0f03b209b2042c181080a00a400b807f052e37e41ce83a507ee0e8c11486df03d20964a2a91428107005c00f808501060794136c07305ee0a5c20483a523161b7ca828b5881131dbc3cd4083836e0214572808303122a441e082d304da290413c8017003e01cc03b81db03c204b42228a0f13c202540448aaf065e25d45ac83f110560eac5af43f1810201fc77f815b1dd50cbe1ae82d3078206dc040807f1022217c42c884d07e22d645af8b6311fa1e5c3d389530f8e057c0b38ed8811308c41ae82d307821bf42e383e911f6240447e88d5112a254c15380bd0d82129c33d80890e561334408885f10b221344968b5916be2d8c92687610f4e1a643e2426d85f20a5c10b8aaf2a1a1cbc1aa881110b2213436083f116be09b45b1418995ca01fc17791ed052e0aec5b186c1078a08dc10b8189155e1cd41d7835510222d7c9f0826da4764fa211bca4105c646ca0c4c2ef052e01fc11d8217056e1cd41ec88590769020e5728085036e02045aa82e7010606240ed81e1141e48f44f0823715220bac14b821700e254345808ad109923fd211bcae505ce020403f809501222b2409b8ef500e21324580409195ca239c1cc8091237a4a644ca418995ca26bc1af808316aa0b9c04281b700fe062454882eb04760a5c15d920f056e085c360923d03ce0f84a8683e9075e2d8c40888fb16be48e49f4418995ca26bc1af82e7036e26641e083e911fe23ec48088fd242a22844779239116622544a980911592025c5b1818916be20bc3d482372486054c0eb83a904da283c5578107012a04ec9f38767017a06343e38493098a11ac963423796be2b944d7835f036e27840f383b527d646e41888369162e2cb4197810901aa049a0c4c3af2272079a04bc6cb10461eac9fb409191ce0e645b1890516bd020e5728b5505ce021400b801f148246cc183807305322b9404281db03c2283c91e89e1051e2b941ae82e7036e0fa447d88fd2472254c0418091026e057c56488e707320e445b18b5f237a2abc3d387670f8d0246040807f1df61c4c77a4083810609e44cc8081012202b404b90131fce04b40fa8f6f2732233445e887501ae082a04bc137030e2b24473839916c61b4c5af40858052005c53694ff0d9e02141138b11235a0794184408594da022c2028a6d0d9e022c0428304811701fca8d40858d9e5474572923d141e2d5453694ff036e01fc11d808516c6208c0458b51012e0b0436087a506aa0d841af8aaf16b226bc3ba8c88812f53fc0db8017003e0d1c1ec8ac907de23ec477923927da53bc09b85950b42278459681e10a1610dc03a408b96aa2d8c411848708fa01fc31686c70de20b041ec8ac90f5653e41f7408595ca01fc1f082c10dda2d44042835506c22abc5ac884912e9021653686cf16aa0214a8989ae810b06dc57288e7159248f4a7f83e911fe1e241878a0f1332048408381e710f608dc042869116be160c9f7876f0ef24aec5ac408591f622cc042808b036e020403f817b02ee06247a7910b1f7a404c04b8545018609aa0c4c085011601fc05684c5288e06240c680c30a9609aaa8eca6d03ae1fca3d2c081078a208c1f888fb24721fc43d287ab070e2b22367ca6d00fe1b3ca8dc28517411b3e53686cf2a262c42a8cc7a9248554461f0880c8d9f544453682f315221b3ca89c1e10fe7021c4f046cf95ca0f04a7f81b7135e0d7c3678a0f07d223ec91c87f32a262d7ca8ad51516c6239ca8bc267159154561e0808110324fa413386c10da22b245a883db070e08fc3a68638aa27216494a85f916b215f495dc52b162d1fce2ca85b30b5e2d8c59686d316be4a542908b588da720643d387f28d9f2b944d7835f078253fc0db8181020e02540f381530d9e05ec2fc8595031a22dc48183e88d9f041c1af83c10b8e2664408885f10b221341f88b5916be2d8c47d88fd0eba1e9c91c88b312a614ac9fb87f303121f1c3e286d30d9e152c24d92baaa230bf453694ff0052005c11384052359543ea878b590eea2e7aa87c53100e226baa86d50b03fe2abc1aa950907d2472418d550ba35a0a5c53655098eb61d843ce8b58aa0f01fc16182d305762a42a82c1ff090a11d4014801700fe0e8c1ce83a507162784557822916be2b243b3835b23f61ea418d8a9111ba0f1c4779243026e0a6c50781dd1676163c414856b1eb553f616a82e705ca53f2a81c82f07e546ce14b8029002e08a48d983a90f3e2782a80c975231608a2a7fc2c905ba0b64a7eca9115ca26ac52054fb8f32489aa7cc8fb29ef48e43f849f7830e27da139d175228209cc1378469001a0502a7ac995239e0fc2a0ed41d00e506c61ce83a1036153ce26e842aa9e31f842c754ef8f561fcaa2ec72528b953b61b4877f043a46d2026c77529d5012e025804d10f553ae1b687a0a9d305fc2b087c6836306c453c4b11802e007c03949eb93d62d242b68b10a9cf1ca4961c7df0d7509ae134826b258553963f486baa9c710143f49456a9c30a14a6fc49f011927ae4f585670ad62c8a4f5c9d70aca27aaa6ec6771431282e2cc859d1415536e20e841f28d520fe41f91f493ff0f7c03a8077023227fc097823b06a153663b98c88a9af20040cf85c0a9ab322c8c5807aa9a7)))) (q (q (ReplayFast.packedGroup 6 0x1ae417e8ae50d7a4a545ac836105e62a441e0872914da022c16183e911fe485404b8aaf2a120a0418d4097872a545a048c2930095022e0258293036e012c24384750d721af439482fd15ca073c0e38b3b13c202162c186028097012c045808515ca03dc04b82c30122012c04580ef155e02145728355018a0bac17c813b15222d5450783c1252e08dc2ca8b630f0e208ca7a87f4827701fc1758a91012a0a3c78040c58052005c536822b0105025e025808b010a2b944cc808100fe4954a7e82d32a0e2d5454886e70476486c15b8b63141e0f640e08ac9012e02ac7878eed1e1a127c09d85a32579025e025808b010a2b9492a82d3152253f45aa95070dce486c50781c101de025c242847d0312170204bc029002e29b411594ff23590246025808b010a2b940ff8091052e542c16e8a6c81230b0c025808b01de2abc0428ae506aa0c34126808100fe0a0453682eb05f22a445aa83c1018a03dc04883e9159223ec91c8097093e00e45b18237141e025477693b5026e511211bc08100fe0cba07bc1c10396073c0e38a0f135e2cec4f092972482043c2d7813300e22cb40788b010a222c5a062c3c1049a2664040807f007203dc72c8f0f1fbe0fa49da81f501260a8447f88bb10f6031443940f780fe02dc0548f4e810b03bc014801701ee29b41158281010903de077807f23f62a441b78aaf05ee0e941c583a3052e2d7c36f8ac913c207fc3d494fd078e2d549238b6301ee2374477923924860a7409b87f7141e165494b40f796be1d9c4f0848508ea0c6c18f835b239a2d64525859081df03bc5728389159201fc8fd8a91073a099c53640ef86d208dc07789e101ee29b410b83ab07220a5c5af8ac905860bac17c83bf0f522a445aa882f07de23ec47e88ef2472254c921890527d604dc5b18b17141e46e434f91eb165a26bc28d8b3a81ef1fcc077c369046e0ea41c983ad14da2b245af94ff098a0cb407780f7135e2c5c29594eb16b113163d483bf02a602040bf8561098a26bc1af83e911fa254c1338a910a462d54179904125123dea291c691105e1f22262c08102fe0da4099807102262c0459685170a222cec2bf8b16846f07040e581c7141e26bc4f0810f01de04ca045c04b1482022c11b8ae505c60d742628a0f247a070429183ab16be0e441d483e91592278447d87a9026e23bc92145238096022c11b8ae5098a283c0e0923d14820d741718aaf16220fa447f88fb11fa485447789530a4615a45b186d3063a1d843b38b5916be0de441f46d3955e2b940e086d310221e5c5af882b19162d623cbc811075e455c4f08b5901be473441b8b170afa2cea369c0d51592020436983af13c204dc8e687e11fc11b4e5648aaf01022d7c1da87670f5253a22b4c523159202043d593ed026e27841d78b5f0ece206418e87c701aa15840bf452391ce0e641cb8b6316be27843b387a710320c743e3856123991316025808100fe131456483db0356043c58844c58096022c11b8ae5098a2abc94b8595248229041ae82e3010201fc1df8b11021e06ac09983e301aa2d8c291896d1022207c40c8b5922ae2d7a291c8ff11f6485491c831d29de1d8440887a316b1131694b859514820d74171808100fe0eac1c883a916be2b244f083bf038e0fa447d92390da62d8c197d1eb23720f8c59d8b2d0356146c08789ae846f290401480172352020403f829705da0e741c583f507462a445578ac913c208c41e38237141e02540dd81371dd908de1ab830d010201fc92481ab165a0414087878b11d226bc44f81c301b2049a045ca6d050229b400b8029044e021603f808301520a1478f4083850a40c2025c08316760214572808b009608dc2628b0100e226bc2988527065d13162968523065f2d645258b168097022c147808b058609e40428ae501062cec0db8999002e007c0258493099602b45aa82f905de29040398a9106ba04b41e0823107d223fc47d88c511de235412a82a7007219ec0fa879713c20cbc34c895b22ea50c4a0287ad0272490a197c08100fe3b9c0ad8efa8097022c161808515ca020c59d832f0072012c3d283af02f62d7c88585690f2e13123d2c081202627840f8815b025a3ef2025c039058609e45728b3b036e2664040849f098a04b43cb89e10f4a1efc1cc83ab15922abc1df835507d223fc4809215112a02f4025831d1ede1d840af8b591f721f848ab404b861e127c01c808102b6035c71f867703ea012c43b47a593c22cec242847501022d7c2c7856b201e056c7dc4797824209e40db815307520ebc1cb81d3011a2abc5af8ac9247a221c1aa88310ece1ea41f4889911fe23ec47e921511de254c18e924322764d3a262c03904f2005c00f81f100e6054c126808d111623049da432f84f22cec0408fe72132127c19781f103de2b540bb8181212a3e342a2897e865f02047f38121025a3e340ad80c3006e2784a7083af02f6221c5af909511321594071408b94da022c19784c50d9f0a148fb44c594da021c4f080831676022c197808500fe132c05684c514822c44098812d0d9e295c76e92891e3d1b3e59d807f0d3e05ec2ee8b1718e23ce2262cb3b098e2c042658b5529fe2b940db8263098a2abc1aa82f300e22a444d781ef07820fa447d92392a2a2d7c94a853116b1131600b801f2a1e2c0403a85230d3e2c5a197c029002e) (ReplayFast.packedGroup 6 0x26140cb928aaa4f1e443c98061088554960c8814c8d47128435b86a30d79548e26784ecaa43129c38585e90999547e33d88cb123e04e413a551d89c6546e046921d084d545e156819b013d5456037807a914b4bc445292ceaa27185c851550f850239daa86c12d24dd542e14987e90d6d5426978921d237d416625384a320b141c62e585e320e1541e81995058c2e53fe0fa86d2a9fb01bc97f82ad0552261425d841d00aa01fc021929b24de2874097938325ba2e563c8844280df4bfc15689850976500402a8263172a01bc21f843d0e96046c89b4b9584c64bfc15682a9130a12ec20e940100aa01fc50e86e525ba110c3c8862b172953ee02a804329eb116c03b54ef852646a2a75d02d20d64d860fa9360a62b128498a51af88da46baa74c4a70e0e1332a72c2811f19535e2a588eaa6f714fc33d937aa94709749cb549f8a8a14fc808549b897e01549d2549986220c4c1dc5473862e0c4c0a74fcb894e3f2a08ac115021e2e6a88ed02d02be3f522ecc5d90bde4472a29c0a103424a2aa23c4bf288b0694050543f82de06448c2943b80420282a1ac26100e550ce49185a4a8631df42795419893200ec143944522a94fd60648171008e0ca408053ed8aba4c1a9f5c055135d4f9e23893e189061af249ac7990a75234e4698934a78b00740188222a75317e40f6539f8a1217129cbc32104494e46236847b0d794d8e1d9816d070d4d3e39e874d0c4d4d0e030898526434b7422152e793f64b9a98cc6010b1d4bee33f8638a5bb1e4c08d8350a5ab0ecc0a183baa59b1f7c9ea52bd89421fa40bd89caa57718c42eb9251099a2494495528789624a1a958c45515c92e5602a807f130e01bc5ca4f2f91a23cba954c7770c4d4a8e1ff8308a543138ca19529b825249ba94cc10f02654a0e194822496c7045c5b146d380821b4a92dc16b2561495e01c93c4a4ab00fc966519f807e467a4a7c4ab129d0c7e8f7831e811720ac0455251896251ca924c54b268548860ad9220a4831244a18523d80824b522bac4690ae9240624b890090ef125443b49eb82a627aa91dc5f529ad48b6257941898f750d463d48e18086238290fc04125f5018e03192dca43700fc950521780865262077c35b01dd47b6022949a8b2712bc2c94ba589722e928f5c5f728a5477e24b939ea3ab0f2c9f651cd89824fd28dfc49d254525f60ca897ca37b0574941407d892e01f421451b990aa455a34fc36b0d3d46ce089921e93e31e4c4f84e138ee21e72588cb111c2546be23d86baa35725a436c42758cf609d28d4c4a129c9451e2028308a277112c9364fe1821e06ca7efc55302de163a77fc3d3057d3b663f48b009d93063c0f34e598a7e169a71fc44500b626ba5fbc28125692d8e089850124c52d7e26f844929112d663bf862096ab010c4d7812d02d62a448bc94a2931f010c096898e96a346fc378426d808a09b259dc19307f607b2596c047293d2c5e0b991aa962302b47644b018aa605d42c84ae5891a129c38392fb15a326fc2664ac982c64e5a557c16d0702064c0a44a91952201d494d80769523016402b9143130e01ea536c1950ab2295e0b6814a9483074c5fb4a0f8baa13ec25585a693c34c0c27188a9121a52224d7c043235d26ae09691dc933301148a3490189c64e7a473c3df057123561bc91f8918b18c433548bba9420d42450c545113f125492d489588f20282440d155117a233243bc4df258d21d6024836290bf12842c5483f81d600ca3fac11708851fce1c8922c8f8f13e429c47ad9102260c3e347a5883e47523cfc15526c51e5e0aa934e8df31dcc3cd46f3882e14fc25588ea8ddf16cc40546eb8ab24c82369d3a90851168e26785048ad310549c84523889e49b2262c6750dfe1a6223ec6f908f61bca1f8c0c902910e4620e806525510d8e2559318865f044c099431f901a26341eb83b685431bac3778488846f1dac18e4189890e11f403f9257057504ee08d81b481ef23bc46e40c587b20ada048c7670639022e1b0875d0f520fb490b87c48097022c025848708ea02440628b5901ee04ec5aa86b529fa0e94913883515c904ee07b829500fe1abc5af813b15ca20ac91382d305c62a449088a4082771abc5af875d01ee1a1436f838b07460e7456489e1155e1ea41ad925103121f1409d8989152248544d5831b04a229020c4caaf13c2020400b802700fe204c4148b631676477c92381dd1522079450789af01f2025409b80d91db104ee3d487c51312485418e80d505360fc207bc685090e121423a88110fbe1ad45af872301ee2b941d18865073a10244f0858f16762abc8e6856b06b650fa07bc07f05762a445af875d06c2541c1e083eb0f3e23f44f08953072e1f143d48ac8818b0244045804b0d0a121c23a80c510221f7c35a8b5f10c2217c391884715ca2cec5b19507039e0f143d3879f07de278447e83a912a650ec55740c5a316005c00f94cc8123012c2438475002e007c35c86bd0fbe02445ac929522ae01ca048ca6d29fe022c025848708ea1af43ef94fa8117012c24384750586022c52080910d721af439487e90fca1e6c5ac8363018a2b9417f93e316c60f1440f83eb11fe23ec90a923901ee0e5456494ef0b2a17e45018b3a81ef0d8c5578a5701df1d8418d40c594da0e9c3f9409790ae0dcc8fa408b80960a4c23a84870096)) (q (ReplayFast.packedGroup 6 0x56e427d90bcab372e9c07295ed218955ce4f895bcaac3006498f554d930a065cadc537992ce3f8a939c0b72049253e380956081cb0a140728453120300ec449c6770ad11fce096959081cb2e9c24c803b00aa039483d828d0fe63e74480891112262344446808d02c2056c81d8ff5032255e404f47f3974e03947448043129e2e9c83d828d007612648b38913111a02340a9829722d103965d387f3050a3e740228e89129e138c0ff84990076023c97e9509121e244c860889b127a2234046816102b640ec05e8ff52b22583444995bd0242171c90a80bf0a7603bc07247f3974e011474482850fe6253e22284490dca42da3f9c07f174e01540228e8d1d1256d481d894f093200ec3f9951a929f3a34744815702ca3fd486080c926d64fd4b00838524e51fce5d38e8d1d1256d481d8045093200ec26e84df2182253c3f98ff502ae4de24a7cba709ba3a3474495b52076011402a90b7298e553486185d509f6253c9fa8ff4aa9b04a40978ba71d1a3a24ada903b008a015424c803b097e02840d481a506a255ec7fa81f702ae55cc992c08d0c1e4c926adc00922b12e9eafd80b909324cd4b0a8ec51d8e4444b0e90990c4a115c30b82512b02580c4888909222e566c3978879124612c438489850ce2356c5d38181032214c4290954d2025133eab28505099e587e0bb957eac3b4cd48888ec71d8a1264ac884572c2256d409591171f7a56e497e91012c372424b0cc4fb122a4ca2a08c15b26fa5042b0bc0552b8d56e602a9435008a4cd420e95271fba56e2afdd5fb2c2b0a2c01d84570cee08b2afdc0b92bf5584e1be936aac230154a1a932ea8a305f4a28560f8cea1bfc8b8560daa1243040a9960d02b611b423c8ff50b1e06440a6838f03d95836a84815b218250fc7fa560b9f764df47b7560982de5522a92c16f0aa65492b03c1670f862862b02c4ab29ad580e7638ec500aa1264997943504fa42640fa93aeac0310840fc8032abff0c4407f55fd8896440aafdc0b520c119e633c854911d557e6123863cabef1ddc31455d5894e5752afac17b0b1957ce1b38350abe33a4c71a91271c3957be30b86d28ad31c4c2b455ed816e4102af5c449216d49562a29254abd3018425d843f2bcf4bfc12388e6abcb0c8c07e55e3898257860c88b7a928b251443b52fd807e4bf2aefc0cb09d957762f9854d12f5576e3df83b4abb306747618ec113f5575e02a809e915f572c45792ceabab19d436b558f8e02563aae9d189070d574697889452b95573e0c08984ab9b19dc03e55cb8a8a139c0ae8570a61f4c3c49655c9937e5022ae3c45b135d42e685c8631219d571605191cd09820c441b392e6ab870a7433d81f5256957063188b66ab7f185c13d94fe923f247c4b4442589be17742468415288224b42129426a7a312949e842bd908a0af2adec191283556ee49794409ab71894098932f0e5e361c6ad845b03b22612adcc07f083a12ec97f8985033627ec12082472b6f27c4221559180aa50d402294c700e6107425d9527130a09647ee819b25cd50d602281312869356e6ad959105c64fec64a55b5808a0154a86812d04b20984a6389fb130956ce24b8429231e1a72ad8c02d173556be33a84ad11d51e5e2718796ab5b0f5c40646f38cee1bcaa12d2f109ce058ca12890eab5718d422155a9830216a29d8c1f90c191a1e2a693b08adf17c42c4442588d2242c4a084250d0e15baad3c8030f7956963078424ab47107422d40058e2a0012ad0c1a5130955b6097956cab3f049449c4155818605548cf559d875208a2a45c0032282522aacdd11721324404312872f04a2185c38486311bae44d464a55998a8a4902acbc4ef12ed534e1a394d2ab2b24442e18696ab27186436955919a3a0b4c6ad558f8c325582ac6c1f32731562e02a94c6ab130334019558786220c5411455858946129485d55838c262d5a49cc03f09c624e2aa1c6312a85560602092f2aaff010c09480c701f555f61a281aeaaf7098412c8350aaf30a648bb557789d61d62abac171029d55ce1948228aae30b5c1638c5aaadf043c1a8556d864e2e6aab5c45b13fd55a648a926caacf18c46c555658252031c08f5563a2ce244446891778cee0a0c96440058c2619dc13f9177000a01f2ab0c67500f9557eaaf9440a73726fca205177a2ee474c9cd555f925a242c950555d87b20ae2aa1c67b2a85553e02282612a9d556e15a89968fe701fc0b98b17019204040d081a30fe5549e25d9526a87712fc0d2943b02a1556613f914caaaf1124880522b82aa48aaaaac4491d71554e33b93b511861a728c2c10f019a4612898c2b5035244c2a22c4bf00aa5112aa8c5530b21553e1938222aa9b152c2d3479f8a964b8c3cf52df82c64b7aaa5c0c902e22e6a96fc4e725bd55262a9814c85131864144869891cf261447392feaa8f0a6497f554582ea0532aa1c29d0dad4dae2a9936aaa83138c7c6553f89c63efa7eec07f00aa011450e4f69855a02941ea83049147228c7b4816102ce3f727b4c8a31ed23dc29b2c22126c9040e00c8102aa7b0c4418a822aaa7701fc20e8061130a4bfc244917f0b6e110aa9cc617205554de30b8f8c834f01740d34ac9a12a2b2484b55358502399aa99c54502be15caa98c6171fcd54be30b909aaa5b42549b0910caa5710141dd552988e2120c35d528b80c2) (q (ReplayFast.packedGroup 6 0x184c2148913111a02340a9816102ae070c0e38b8d01ee53ec17b8d4900e22e425c6c6130d0a18946618b8d00e253ec8b4506ba802598c831494f816e01f402a9401050a026424c803b0c2610a44a789111226243481985c311a2223449787132af202348b3964323021efc2e3856b08da11e4840906aa56b3dbc95a8fba81ef03dc7c65169a2d23e32992c3ff253145c67bc8901893200ec9508913121a2234497808d2882054c0ad902f120e3f5203ec90101521a14142807d04be3b5c48080b7093200ec771861302c24dda76bc28f093200ec76b95ed02a64c92480c03b09320a143098429013201f414789110b86097c48080ad0cee45c437e87110612101c8324901850a02644808f08aa3b0584a8e518382c202321e3c171230503de214891111a22304ab1867703ea4ed4ad99161280a1d9c1ab831d0f520f1c07b9242aaab1d0c8fc407dacda0a1424c803b0c26555405480b7085219dc488807d11822344388959b080e3d4ab36c2850132126401d8613085224442e188c111a22404815959b0cee101c8b8871120c959ae2038308acd34dbcb33c45b2c934dcc4c292ff021e0ab409994c506420ffca5186070c421cf43bb92d5070e0ecaa7dd4fd29f558961888315044557ce126929aab6b0abc1a85555815202dc78d5125815a3c02870d1f523f21dcc2c85023aa1240b27e9c3112be53b5e02383292bda2cb401681f92322040276ac153029d2e7e307965c8133115c04c489388aa555204cc09900aa2e7c97f88931cf7097c02294f4912700ec1428e7b081e438444995b49cf70a1404c8055173e027c0c8818128024cd4b24803b0932184c73d966308523b548929023121252942a591412a1a4c0c7e94b9f8132564404c8299280259245cf840f21c23b5cadac2850132500401d96652b693b5e1428900973f00ec24c8613085224444688b9f050a598a73dced11cf6563c76b52ef82da079a853c1532c492e7e8bb90a6901f4bbc9f88b9f0e7a203ab32c03b2cc719d430986ff00f959864649360abab18c4aea565f8a962782b24c4572c91545602a9517280212eca9392ff2a2a10fc154874b228556469b7959108b604acadc52b58a964ad2b2ec28f2945596e7378e7125cd596630c95b2acaf114c22490feacab0a64206c4050819594ea9089bf25f956d6ada909aaca3175c266521d893246fc90e921aa403237c900564f896623aa971c17b0769026622b80988d3b1a744ad40e9921e226c074514d8a964b8c918444180b6110204cc03b09320a1430984291222170c04c828f080a483437e914cab2b5654214564da6a2140c221564b824203a2b22c047025a097c93091dc81330264b228285015a1014309964900761264214891111a22304acd909cac9300ec24c8613085224442e182852c91566e33b959b0dfa01f2b24c711229959163428099007612643c284291222170c46088d1080a5914b2456479dea056c7715645ac8a591ab24d14d0dfa1c44acd8f22ac8f0a3478d56458e2600ec24c86850f0a10a448885c3050a4532b21c69908ca1332b1cc3292c7159061ca814eac7f00b400d8100ac7b06540f3563b86220c4c1d85639ab622cb2b1bc37d28ad459e30c959522cd58d6470927eac6317a438b84ccac4b02344dcc9b9099949961be9264abdb0a3c941554b880a552aae6c90d125e548204cc457013150363c6878f10dd4ace50e914281330264870c6fd16770a1459d4da7ac6601ea59dc03b0ac7184cae64099abda4acc14286850c4a00ec24c8415015a184c2148b3b0bea17dc6d3891111a219dc2b18099096645dc84b4da7807612642148909122a244446888c1212a442491690fd00b643842778fb909c6369c37f96252c4d438601d849908522444460812d008655440394b3b8076126430984291226223404681530d0a189420781f103da04b487084ef167654240af8f6f09be06546cf85c91f75438601d84990c2610a4489888d011a054cb184b3b807612642148913111a02340a981f1025a3af475f8fb909de056c2718d6b1b4e403c03886ff16760c1c8709626a5670a1401d84990d0a57b43c2842912262234207808d02a624047038e092c6a17dc7a5950902be3b8c77a812d00860324557940d256558d60a981f1025a3b8ca8496311e9558ce02d845aac631f84b14562fac5e07c28d0c2ab234158a6b14858cac5f043c0f6562d8bee58ae2c681f12c5353644385627a21a54247df4ad18946114c24c85dd15a22d7a34ed175262d158e48889091226170c475888d0d3a158c04654afa95e2442b12c67725924ed414c824d254d588e33a87010d35588633a87010d3158769f68150ac1b114c2248f42ac07183cac6d58d0451469609691a4abf7450c95c55ed881e0a3c90655b58c32459c48888c111a2566eabc83072aa309349da554b851e0c22869c0610879420601d85890b1e13740a9951a9ff7137c7c04fa38aa605d42c74ba78652552a3f9c1732aa103965d380e50fe6420414080e5174e126486290d31f46114c9508913111a02dc820891111a21fcc840803b2a120234866815b1ff601540c8943f013e130414c936121b1434e0728ba70fe64204140959b01ca2e9c3f99081218a114c24c950d049a541285ec9bf29d11fceacd8ba701ca43142298499266a56443f990d3024204ac7d185d11272) (ReplayFast.packedGroup 6 0x460497f809f08f612fc81082790d9e40c4572824d04c6096c89a80b71c8a010c1408119205240bc819850b267d40c6a00845700fa4dbc02a918120421b3c13c84bf08f6027c97f849920622b9489a952f00860464285828120dd2b9602a809f29f601ec99282fe8d9f12fc97f803b0d9e2b92810d061016e418402a809f230212fc97f936f08ae1264a009021049a44d4a83917100860464285950520524cfc817517189321c1ca829170a0c301548c084bf013e4bfc9b7845728024084126826304b644d4a7f80430232142c830906fa136424499f9096a0c31264a825021a042015404f94fb00f6043c099837120af0a4c17f5031a0c640ac82a905f2c365602810c055230212fc97f936f08ae01f424c803b28022b94810931f29f6093405b911721324404a2695ef21312b96830903120e641bc82b85d115c954be13c94e5159255e4a7787e9269e53b417e83b325aa3f561ed83869c8b09e40c08499007659a414090291c8e39148198f790c6249dc3838fd50cd6229430795792bd953fe24c95392a5e3e34a9b94feaa5f126401d841502c20234443890d085254bc33d95811cd2399c84b9277282254c2a9cd02b2a7253fa564c28115913e8e3f48fa29dab126401d84151f1a3efcac081f50cf6244448489132c1623444468275011a0df476a54c18fba4202a26c0092479408624c803b02c20234443890d016e407eac090989f7b407cb2990209f073e0c7de86cf816e1b3a7ded44d016e3ef2a26c499007654727c1c49920623e0c83995b526c2232497e53ad811a02dc0b08e24a63f3ef405b8f82a57f19eca08526b851a19d437f89f2a38b02348a293608faf1f5ca605167871e053a2ecc5e50bb142962f39108a12705840b28fb89ecb1d148e24f5daa7e4d84aa04f57821e0dc40994f1f88aa112c14090909df705dc19483b09dcf13a406580fa98f331ec6c88d8b0ca231e22d8c7290b62180276bc77d09da223e3a986268b033e4ca8490a081373b9c04d807d24d5026e849858104be3b5c77384990076097c056840d05321014147807d1f7a5424885817b257e056c27192fd1212243c44789151136026cad94ee78b02424c03e84990076097c76b8ee71df654747874efb80fa424c2c0825f1dae3b9ca848f57008a0a3c24c803b080a552c37e967909c64bf40ad890f121a3d3c77d889b125e510498f8f5c9d8f46443a984f28b0301f478f858124d536a69d6814e973b0ea407f45819e3e424c2c0458589c6137c7e245818c4a01f424c803b015a4264ac08617122223042c0910b2a1242947de458180761264ac08913111a02340a9891111a2230430b804b121201f40568ec7080a10548528fbd02b6138c8098553255a07d488b91610632035c439804f01264404964826f0ce60df49479609076a053c0ca87e70fc216142c080d10f3636a45ce8d9e9e3f01f478f8785007612648499581122622340468153121e24f448888d100fa3d3c05b8f0f080a459c77395091eae138c0fa916106320364a268f632aa23d943f087270bee58a456a55518bd224d2a26d65304ea3d941be944ca2cf560448888c1214b5544b19509380fa424c93590a4a223177c49a50a580fa572c849c087214a09e403e8499007610148b380ad2d32424cb20825f008a442c97884e72956243c809889b22d64c7c43b9110ac835a64202807d0c4a126401d90992216185c27394ab2c82404a849d0a5010e459c056969904f201f424c803b21264afe202825f05fe0a640bd92fd09c62424487888f122a226c04d91012b66016c06192bf23b9424e8499166ad3301f47de569785023e4aa54c24d0ce1459e2028087214a09e403e849900763b9c8b3804504be483437e96791eae4bc427394ab121e3bec44d916b263e21dc7ae531f82da29b40ca94a9263d59e697e84e3121e243444d892f2cf23d74a208f4eacf305ec20285f315aa07b4090819501c6030c77d564b84be005411291dd0632592ab20c16d09de301aad9c25f081a01147639013220202042a991f7083a016ca50943523ba0904090931e84bb0894081964084af097412b8350a3ef064c1c09608a14b01f4b3c926b214a09e4ad950a5acf2424e05691f6928b428484990a5128a2d7a8fbc07d23ed59e603e95cb04f256cc8b3c07d22cd572eb3c8f0ea9574bc4487916b1136139c45280c32b960604a5580e2a5af0d8c96b92fc8d4710a4213860f09ba1a8ab4ac17b080a0a4c3f483bb2a1653b48a3569385025422b48c0ad01523dfab47c241048a0d42935c0ad0152418204dc09b245a06049359110ad1b14ac2938ce2ad170a4c8355689a2ae025c0f85687869a0b02b42c177080a07c2b41c29328ed5a0635a967f89061642b3ec4a71ebd59ee14c92c8acf302dc7a75677819259d60b580f8ace715542e2567185024472b37d16b10ed39d61408e74acdb0a048504fed85023fb2b19c12d008601ecb198072acd30a04815564582524ae2affd5ed0bc60a0481a55ed850240b2adac281206156ce1949644ab3702fca1655798fd2128435e535b850242528b4c74909d9459e1408f1ea0d71fa43514d49808601dc9ad807a972302b47884b8d92ea47e43b88228929f0f5c37b41c3855656d207bc3172bfd01f6342809901ee0a3c03e828504be3b5cb3440f78076126404c828500fa253c83586850c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x96c4a24ae5a5364e124a2c11915ca0a6422b807d28023e0a12dd4fd1289046657282ad0552006c12d82790232097ca7d88c984be0114b12937308b638cc4644ac99872331a08cc01b1ad62b2402a84bf0142069412d811908ae126405b94e502aa0a047f34ac980362b246b5d4fd08b52b2612d811908ae35ac6bb8ac929c935de05b81189ad7096c13c8ae50036331e15682a92802116c0378e311712180212dc01b04b6097ca7d8cc7052238ca663c25b04be0114572937300360a44b1282ad0552331a12dcd6b02322b9414c801b08ae500422d94fd1c2e096a6b5c29302322b9415682a90532006c22b940108b601bca7e8b891aee096e05b84990076424c046888b110e23444868f5d084d046600d825b04f2046412f94fb1ad638ce25f81a726e6500422d8133294651d435086a92a7535ae08c825b04f22b9412f80452c4a4dcc15682a90036331e22d88c9aa4e261408781af1c660d4208cc01b1192096cb34827915ca0ab4154801b08ae0154a008b8929f6046425f80a1034a30e4aff967102fe180c2778d6b180930e602a84bf01420694a7d940100fe1fa42a684a108b61074244867f0d0218e41c384430b5e13fc2c484f30e861e0496e83ff07650466b348c3904f2126401d8cc70c0238c4af695ff1ad6109c487890d010e45ac497857108c60462718c985097612847d181af06760d0c9a1917f0c721824abc4cc7acd230e482c8cc698731c1c38e907484b7006c12d88c980de116a12dc01b08ae01544649373008a0a44b128c3929f6096c718845b09762614a298e33a9460c84a3a83710d4e4b5261cc8c905220114b12937315ca0ab4154801b08ae500403f84a129f62e2422d8d772a4e12ec4c281a70a9a4dc461c94749aef116c3008d769873116c099841d06d61224350822491932b9414c8457093200ec02a9401119212fc05081a51c2e53ec61c88a31e5d38c627788a302fe35ac5e84e1780aa12fc0508ae50552006c22b8499280201fc250854d0fd242042d7845b083a110c97d84889203153425084990be25302464cae5055a0aa400d8457280253ec1498b890532126422d86011aee240461c88c92b0135de4c284bb093212843f48fa3210206bc241833b068655e48bf934297130a4c5c44d6b89c63fea61cc90129d6542461c4d4b8502425a663c4992cd20a0481a903320524aec8174ae5a5fe251622d801a9203408c7bc4119899a41c408c425b9c2e542472a4119a0ce5944836409d8e0e19aa00dc45700fa0154a00936f02324cd4a8b89af2a2a006c13c890104c6096c89a8ae505e60bc466380750032352c6598d6b013a02840f381ef128a46bc2c187df0bf125160a9817b128902760c0809d13f6596c70d965f1c6535ae140801a9a97543ca9a87070502362c3188e64998f01544d7807f00d604ac7b28cc722862874a8795350e0e2c1a663c2790e761d1c8da8627198e02849748e74998f09e40c881d3070e0ec2572c4570232006c4808055135e4cd49b7807d2302027c236847b0302064457294a50502386c719965f1ce12b9613c87430eaa189c1408e731c621af43f48e6b114a3862480c2792a2a0154a8b936f280201ec5728055013e076417f401b8232545422b9401003644d448082f305d6331c66286490c8233248cb8cc299670644050847914ad2406a00824d00aa26bc99a936f08ae126401d8415013e06446598901294932ce0c8849900761054a828e1b1cf238cc95f8e7080370464a8a80552a2e4dbc22b940100f6006c572c2a90c7a2b9200dc119266a545403d812b0a16015403b801b003204c44d7951726de115ca009181013e11b423c819103b2076c0e983070dfa32cc1258ae59f0a450c3a1875519122b92659d4b30c6e1d4c39f8c89236a13cc2c58cb31ad654246968d4b2a2535ae6b586171f162b447c74d6b9aee35f428c8d889a97126401d84152a1234b430b909f257e3fa2696cd2d17f6037c6b54cb3893200ec20a8ed52c4e5424620c67b201e50448844901aa0a386473b8e6f257e38c208cd36f08ae500408c8901196601bc89a82f3203e02dca00845726de04641568901196601bc89a82f3203e0bc413195350502426c73490912936261c31890971a9613ec0e08d790236310280fd669050240cc81487072acd32ce480811905524dbc22b8055280253ec03d8cb3016e1264a72815502c24bf48cf8909000e2454140909b1fce49b484884bb130a434c21f810f034a4c327c2c73b0e8e1e345724cb3a9f6240413c936f08ae01f424c94012b6a59a414090331ef2594c81a8b898e5259aa480c11926de115c24c94011712240412682f305d6331c05b87072a0d3136094807492032e2408c829926de115c03e940129f63e0c05b936f08ae500462690331ef21c1c4804c4d8c2e0a4c6268cc322fe33143268651198e332439494d498734d847c24b8982320a649b78457093200ec02a940100fe407c12682eb05e254e45318cb30382072c0e38c3917120234035888b143a27fc4688e6926c23b3280fd4010932115c03e936f02320a64367803b29f601ec090901f05263134810951d1f19408614c84990076185cac08cc31222243c489917f11a224f44468cc51eba023432881c90a75407e831902b1c8b5984ac04ae58c4e4f62367d1172132598480f4119a6de115c03e80552802) (ReplayFast.packedGroup 6 0x10140bd914303cd074e0d0801b03a6124c7d5842d08b62fdc22893350036015424986d521ce400c04f94a502b613ec9c08a4100f5074e0d0842d08b6114402a81d30daa167c04f46d58c6210b402a951728020aa48a1863d00f60bac1408cc48b3f01540d095170036065c4c3807b228630e40ec82a920ae35ea0e9c631095a105c216933500360154a0086850cea1bfc14186150c4a1a646c38cc31b0a256c17c82ef0c7a18dc48a89252b5e01ec04f83390ea61cfc99486d503a613cc8da859f1a5a3eba5fbc0552a2e2a4400c8cb2959319ec0fa8bf68d8710c436194408343006c0d0908700363dca507c01b210d068614081a0923301dc89a8d8b05f233122cbc44f0e0e3d5c0d1445da24e4032183c07306724a620d1c4512681068600d81a1204e02dc84341a18b2e11740d092ff055a0aa414c806f0976129c00d80550e0e02dc7be904f0cf64b2446888cb111625a48df86d7209618b421f82931591068622e801b0b2e24645078055013e06048c084bf0926006c22780b71efa413c82691271fb2068c0d08987209a116c2858d6b060e174427d87290c0235d248cc2991232283e05b904692331c1c25386658c62175633d94b726c1117600d8e790b2e0154a00807f21d241247d581610cca107425d898525fe060414c82a926c2233c46888ab12a2222c8df808d21ca117422f848b2456400ca23855321ce122433f8639088613e42ea85a68ccb006c8248fab0b2e43a473c90dd0cca006c02a9181097e439c04f818102c2114448c845f09f6283c968932892330234b0c88828ccb006c86e8631095a0a64156867b26c2233446588bd123225a436b870521da199499484fb21ce12fc0d389871711199632b866527693d5e48c95ba8b2f0a1400d8f950b2e3dcc24886750c2a58844ad91751f09165e00d8f950e0212442cb84bf24660a647e786152c42256c8ba89252baa3d5a2cbc4910b2e588430a8f728b2f1244253895b0b8624544998fd1016e411c20b844f248253a4318859708613f4605b904c9f9f39e433a90271f12421437f849f02c212b4318808d28421b5a7e5c6150b093ef652c820514dd3e5e30a926a9f2b41248438fab0c2a058493545eb8bd617748254f938e021244253892d12d21334a90927d0b8e17ac3f6886f20a53e46089850a9f1f3e3c7c8844d20013cbe803936102b63cba7c8cf8f11a63f927c7c15b2822023420b888b11a23d5a469d36111a651027c5c40500aa545c0c8940b18813e16b3d92fe9f0707d413a4f73816e409a7aec6011b9d30e602a951722860aa461c4f57a6c2421276ac293254539e601c80371f1139de14193b49ceb18c45a94e7388aa112c8484e7188aa57f2737c4552aad39ae25f81a6813b18c430b809c9ccb0104ac74e558c1e4ba2719c7470c4d38c60c88a569c2f108423784810d764aa435c4d77808a58926b5c45b1eae01ea462c6171189352e020938f26c133a6486842a98a704cc03948c985224dbc22d92ff05520ab446446cf915a4b222c2cce918a61944676458182be503a192c6bb0d6e19fc313420dab02185c106425b82ca447208cc3bb25aa05fa00dc25b064a046400d845700fa1b3c2c0845b130a06040cb81912b723fb4b3688a52d2d160636783250232006c22b807d093200eca008585084e24444688d4b08b6261497f8197053256e49b085809a973f3ca84911e8d9f04642028325003650040bd86cf04f258ec22d9527097601bc94583090262251439546cf823205ec202832500aa545c99a801b08ae01f424c940108b6549c25d898525fe50fc0c0819705320aa4adc8e170d9e450c4a28d4b1ad63f3cb2f91209ad7129c03e8499007610540f8894503ce171c6a581811ad624b4266870b1fa2597c8914d6b910a02340ad8f9303ea547a6a5cfbd1ee50c9600d8d6b0649331e38e965098830644977432580aa0464a8b93350036115c24c940100fe116c20e95270976261497f806f032e064415495b9198e385c945840b188209e418487291aee53946a592fd064a243c56a81f122d64d6c0a989489aef046400d845b2a4e12eca008055266a26140cb8e172516102c0378c4104f20c24394807f2a2e107497f82a9198e56e40c88457093210546bb832515aa0a047ca82811f2e3e3c7c8952126f624aa6bbc1190036116ca9384bb2802015499a8985032e385c945840b00de310413c83090e521bf403f9517083a4bfc1548cc72b72064422b849900760c9456a81f102a635dc14090a329563fba6bbc4a709324a84486892f14061332620c1190036116c4c281972b724bfc14c8191266a126420a94011aee31047c68fbf1f7607d433d84b1256931066bb940100aa046499a801b08b612ec4c281971c2e01bc03f9517083a549c97f82a9198e064422b849900761054a848b89064a2b5462096269aef046400d845b2a4e12eca008055266a26140cb8e172516102c03f9517083a4bfc1548cc72b720a640c8806f08ae126401d8293228e2e2437e8d771f9638c4192c2932a4e12ec945840b083a01fca4985f90fd2515ca958387064a1d3c3a693149c632b540f88a03214d385e3ab874b28b135de24c803b25fa2444489890d11a22234497808d2882056c7f593612039331e03692b29873015404f81d9060d251620785f703e1046612d89450232006c1479666928b)) (q (ReplayFast.packedGroup 6 0x224c4528e5d1d36015403f8341067e0ae433d9181282211dc5fb8e1c914b01541a0833f1fba0ae423b91809127006c05c8c4d00aa133c71a93351d26152c74b8fcf007612342608b7b03023fac72e8087008a3e3c7c588931d1e172c452940f1c3a137407b4feb86220c5caf88fe9825a010c0bb80f89fcb018425d843e9fb311547e74fd180863f427d7c1771f5d3f461888317025a59d27e7cfcf017239fa7e7c01b1bff02b46ff4fb38086458a7d7c3130622101414983b09d570a4c7554fa3922a164a7cac7e92be93e4e12895be9f1f0a547554f8b80fe0c5418b841d29793e160b78c389ee719f425093d29eaf04b427940f7825a03da797c01b01c9392618983110526392275ac2c105fd3ab61898317032205b40a44eab86260c443f4817b0771133e1898317099d397613e82811cb93a8e0358067006539862a68590989b02e462680ad1cc1313600d8c4c9cc302dc6f84e55888e026a726c453013535d60be8d749c931f7c1d94d8f852235de12f8d769aeb1fa4a4c4d6b89424d1a698c315062e10749624d2d883a0c5418b80432589342e2ac943a99d3492c4b64cc58e861d5c2764cb382ea30e2626c0b71c9130e62a9947297ef010c50e4b9f893a126487247b189421ec43f186b695cb03241c295748f8f18b432887c70885290697285908c13182431c4a0f8efe1d622e7d10f0b9e44524dcc77d23390006b31960f000255a44ad407d888e01f248cd135296618ac11348c988f21642453c049086503a607484268f5b0694053469599d2221a317c4bf274915be394856e8a6f124c29b45ab89423e8a2b7c7dd0d6d152606192568a7315342b745378bba26e48df41d38ab206940a5403d819255d201ad26d24521a6200dc03d03a600d400d9401016e4142272c4a309221c4c266892f124e24ac48a8417125a4e749268677284e15242a384fb086214dc29c862f09ca190c3cc87ad0d2900f648c8035806a015401e95271cf500f601e81d3ab2200d201ec03d0b56124c01a936f088a097c02293730036074c823898525fe53f494c829911920dc41b58379209e0a144538f9305de5922453d24d1196580cb1041a7a64655e201ec5ab0036229c01e803504be006c0e9904f29f6232401a403d8b5600d400d80550e0200f40e9904d288e526c0d38fd91efa056c5cf928883a702dc2d5403d8b561c0433a8417092600d49b78445003602dc142803d288224ac48a960506c63f6400481d2807b16ac05b801b050a124c33a84171efa00dca088fd90e0200d49b7844526e601542e8944100de00f4496904b011a49340a99621230a183cb2e81328b5716ac01a825f008a4dcc00d90dd2092261497f94fd25320a647d588c906d600dc0b090e929c21bfc14292891116183c468958c807b19ec4458883007a234448a818106c6027c00492668b5710b49a6803484e300dc8c1403d8cf613ec256888b1106234448a892306c610c42d580090da209c201ac01b280200d401e8eb692bb0df4a92403d806a006c01e93351d5e3aa4a938ea50926165a01ec035003600f472749258502471201ec035003602dc75440358036500401a8eb50079246600d940121d5234e461869888bb0a0c22e46cf8a964c04981445d8cee1854389895d099900f601a801b280200f47d9845d2802006c82880b721d5167e2a5912726061184367403da802006c01a908f21d60a04a00801b016e414499a90f5092600f4878806f82ce46fca098888807b500400d933521ea0154a8b8f8b2016449c0c0859f013d00d600d805500fe01bc730803d1d46107497f94fd143a0a6401a828126c223444458e21237e3aac18b945b275a0234726815b2b7a38e201ec01b00fe015401e8043143a11dc91982991cc200e4140936111a2222c0218311062e3a9ca2d808d016e054c8b18e4c807b006c7308e2100363a9c02a945b007a3ab49e188a7816e393201ec41706260c5c00d8055007a38e405b8e4d099f0644050847902a100f601e867b050250420d0c4ad0fde174c27d85aa80df0684037845d29fa006c82394fd003602dc86e445d834e010ca7e80552a2e5434942898725f2133a0d3c4bf034e526c19b9382834301bc02194fd00aa50040d0809f0c621144a7d845b226a500c68583db07c634c46c782670d9624620e9c67b082e02dca20892d1196509c13a96132095068602194fd00aa0aa41568ae5130e116c626406f83a6068400d806f1f563e24249801b1f564cd43838fa91f5e4bfc22c944105020a6449688cb26c101be0e981a1003601bc84387070926006c8439335210a422c4c28459288206040c8892d1fca229c996406f83a6068403784930342074c037805503424cd400d845d25fe027c0c0819121be400436ac281224d11763838299007a068499a801b08ba261422d90df0cf60a045fb8f8e88bb0154a8b82a922860a6499a801b032e06444c3807b088a0a0401e88d31e5d01be00d867b00de4bfc86e406f80aa4cd401e81f505021b5422e849d093e117ca8b801b05320aa49649143119a233c45e88ab124a4bdc039833b049a01bc17582f325ce4ed472a9100924b006486e90e5130a56f40c0930320051176046888b11a209c414c92ff013e43fc0c0819108b91b5600d815b1f16400a0e9c6d509261b540e981a1266a006c2cb908a8dab074c507459f8552) (q (ReplayFast.packedGroup 6 0x2f1c3298c2692e725cc90c8d8d0caa362a461c60f1826230a6ecc0a9240d375e0568f0499372eec32e8c009927324c9ec4c9783ee09b2649cc930c8a197c32d8c9a9927324c3278653192d324e64986671bb136166c292251bae19846ec52258c9e192c6ed4d859b1236143248d86a433195c32d8ddca25f314432e8ce29b53309c3238bc6829336a40a44bab84862eaa609c65d0caa2922461ca4d16e219645ae48ad915a44bc6ed88c31bb12ebe2b6856b16292eae124883e9753115c22c8ea88b3b021c61d459b9752166c60785a11835166e2ce859b18252ea65d58ba90b322eba828d0511dc92f6e5ed91a38172510a5edd0ab015a3c9238dc71b21661c04855471b8e361c0c8754635849618d4a7a4bd397a62f6c2b28bd0907f03cc41f4239847a08e26bcc42d0c6213ec228863d1f2235e2864c53f0b96432272cc12d1cb1459637382b8a1b71a0c24450d78c5a1102864c167217f124c01b844709ce503a85ac4990851411624a815c9f4f1e6c8be876f0d693cce2608055014601d403b8e9302225342750c25f2c6508e611c80329d3f181c01947b58f6a201a674c17d20d5336e27d85d30a69335e20a849526f5325603f84c122c905760ae90a6987f181c0fe457789be51ec2bb4c3d80825962594c7530e7e13b2523c10f144316cc0d748c38c9a325a456c8ad118632543218c98918719743288dd6915b198c324865519251d861b0876119d110e64f8803308720474285460b8486182c0fe413f830e0a6c09f45819cee230caac426f84de435c86480b7115a4112137c26f093242d2137d225165242fc25d806104de434486485cb0a7e291c7d38043016e1b940509045088a064485a8fff09be00ec2c0426fa19242d451080e504dd28865238fa7165242fc51090451d3e489c750826f0942010c0bc812d1dce016c20e950d09764bfc74980a104764b9c84f836f01fa4694275857926b92ca6864826f165210b452396171f4d291e52390b48d9f061c3674b37a63a2522594c0b7208929ce061803f02b6468ca444a47948e43242468a7321a22ca47ff92191e664cd4a1f90d7098212ec86d8597217d2ca653990d102b64324246803f082a458c4848913015a2234799808d266a039413c90d7094a535c7c786730dfa46a254bc449245929ce5238a73266a4892539d0d70a7e059c2738499007e29cc2e4940e94e7114c8644a47a08a288605b90c8915b4cd4137c0ad1e6504fe09f88ad04dd1f3624b95928f931ea43e2943924850fce3e487370f990fbe188836906a10cc61f9833107dd28364239056941703b48e042db85b62d3459485a114190b6e5058b370b362882168c59514050b2e16882db144e0b2c52342db85b60b1454b42d194e6288c1688a52987730ec66b8c3d0b42339a61dccdb1876166461f4cdb8b36167466d4de99abe464c6f48d60915f125445750df891a437a6afc7ed1abd408e40f90228d2b126434a500b8942402a000c44b000101be24e806e9f1f114c7c752298922588a90dc4952ba141c624793d08bcb179483851c5851e51d26f7d5271bdd022e1df808aa30b105c9d346e59f161b928c1c49524a909ee13d94c283f318740fc517f81924e2a07bc04301ed39262038e489cf300ec73c4b9f89262e7a8b8c7292d0545be0cf95dca2d3015cab2516388a64a82891c4952435434e08d90d29ca331347284ec5899e3b124b5c4b112d544862589494a23f561ca46400380064d9a0c1c183113f178426f84950a8a227ca07948b127d4406064938b19892b962558ae4a1f71e646c450f589f6114499e489580aa064444a93048c1b105cad741f983f218cc30650f184a21254adf4d9588f61ad221dc43b1b2a4b9286fc447290d434e2d792e4a14f00fca5550a380324b2a84fc31106d227ea849c12d02ee079a847c16722de46fa845d08b21f61c7c858508b8e2a1c4485a508581563b8283ac97501f141be228933098e3138c26f8f9f015631c2830d59d044d41661439508a0af1b9c829c3e1101141460558f9ea09b02ac79c5047850e0a2c85050359d260ae2819c2f324a540c66f49193205f37a48174d5fa062464c6f48d5ea063206c41188151ac540be4178dea9bd320d440f8de89abf206c4098d5e9bd320ac6f45029902e3552811c813103a355a810ccb719ea206467b469580761a54046501f851a0a2c83b501d85e64fea72cc04324b51ba624a92de8c131ba4123860895cb13ec2e48b5f284639622aec55d15c9402e3ee932aa00f55740525001832a506a7fdc5f525393fbe3ef94489fdb1274a994feb89424eda7ecc2430c1618ea7e7c27b2b853ebe43191f8865f07941b8832e998b13bc064956d01023aac6629189008a49fc7d780f502520d44abd81f7045200cc3be87a49f5f2e9c2774eab8e7645a274bce971d5635544118dd29f1f1234aaf4eab904220e46b24e97906a20cc40d8d589953011c194822a8223043c08880a098b732a462882c918b532a616782d91951183633f860c9d2746041ef80a09c2301149ab80789c17011411383692af649fcac44df589421f74a244def89764a2a08bc4d7022e034a5fbc77323f1224e2678c4d013237fa267cc4d1f9e02b42678e111bf2363c6fa8fd911263ebc6f74893850254247558e0a899f3f3c01d80b9091a1054626801b00aa4cd42678e931c6a) (ReplayFast.packedGroup 6 0x2eac12086fb0e5622b20fec3a1073e20fc0f28bad11920e240fe878f1b5211c468c801b1a92279c2e24d1986d620fc0f2878d069a0d243c88d189b530dac1d0883f03ca2eb41cf81fd0f1a0d341a487910b2215346a48d199a3204cc1948265115935260f284070c0107f641f81e503fa0f5c1cf836b10a2104418889871bba0e845d6858511920dac188927f0266352422d841d1756110a0fec83f03ca0dac0fe832d0265325e2088735068a099463a41fd87420e7c41f81e5175a16144648473073a0e241b58311192e07f48da80f303f60f541fc92410a9a18026cfc27d235907ee21083111fa649fc0fd8032993b08e47e983f504c9161623a8c9c83fb1d342108753008a447c2c281fd193b12142c84c97a4ea489241fc39f0742163434f839d008a20fc611c25924cd20fe1cf83a10b1a03d4188883f07ee4f6c8a1483f873e0e845d6858c8b0b11bc23a81fd808a019c99c40e1865207f441f40a586220e841cf839d01c237742c286b7014a21945d6906b0c052eb61b580f5026510e61948132847b12cc8a640a5873e0c441b583a1073a03846ee8585047a0f541e983f907ea2eb407980f5065233a44ba843f14064e440528d3d18861adc39982650cfa361462d86fb0c16307404384391876430a5d6c36b01c20c441d0839f073a37742c281328bd7011400a8076847b0e7c6ee83a1073a4f9c9c886b707123f4c579823d0366006c02a841123021c8c15c423d8f26053411e85eb0b363a5472b80bb1d8517ae3c980871876390c0ab8e56847b1e4c17e823d0f1a1e447218e5702ae2f022c2d39103ca10140ec83f722862dec21f85851d2a02ac70745858f2608f62ce859a81c30e740708c9701c20e741cf869f20d60e241d086b7193a1014203823d27ce34f46218bad175600f43018bc1010e161489781c9223a185c2f59048975b0dac07084050265017e02f8c22830704dc3e440e1847a0e74070869f03ee011411340e187420e7435b8c9d073e0dac1a28d19047a0e24090831920d6060c05187230cfa104435e81d9025a11c40a68bdb01c22eb46cf8da909c6137c7b84da9810e334a6cfd01b02ce1e647bb4bad975a36a480d4bad978e30c45ec8c0b18320b642b28ff681c31adc3918d9f01c230645018bad0dce10fa070cd9f17b603846d4cbd309be30146068bbd10520b6413740e19b3e360c01f80c301c2226c48791630f32443a6cfc15f02b6360e7dc80b91f3d35060af815b1f9134f623a84870d79308e1a2834d1845344e83381572031060e1ce834506d60d3418883a10d6e08f4a4881831a9204ca0c1c34506d60d34188927f00da060a621c46f09021af20c1c39d088a0dac1d086b729220e7c83583451a320d349c883890266116c075841d0306279c611c07f048246020c1d3910b820fc45ed8c15183a060c05a80ab1e11060e81d8f291fea310c0c14c1d816e02e40568f02982b49f45fec0b5016e43025fccdbd0ada021c66545c180be028221fd39124564f842e0423d80d608f412c869e847b0e841ce86b705fa4e441a2823b047a46041cf836b1a3208fc8358c2317f20964038843f17fa10443918bfb24fa072405a90b920fa185c6e34bfd84b20e841ce839f06d60e240ec812d236a1d045fe8471183a05340694bfd8d6e1af433e949097f742b405c90e497f301c46118345047e08f41d0839d272210fc35b8c9d073e41ac1b582fd1a322f6c5fc8c1518022ff43218bfa982b131c22590fc97f3306460a865b17f1308e1ce839f06d60e8435b834505fa346411d823f047a4e4412c8071230210fc6118d129a33079443284109a272f4c5fa8f1f17b5308e11e823f07420e749c88071087e08ec8c086b7193a096417e834506d6344c2088865188e2f6c30b8e731846360c2b68d689a270e741c483a103ca326e64d856b0ace34f466a82671a25326e64d8d37199634361338d0c993715b46a08ce504ce3462611c56b0ace36dc3218db09843308c60385651829307623a846f04710dfe1e4837e93c7278c0258032975b302c6188be3175a2f1c2b282cf1e552f065e08da918412f0660e8bc10c862f0a60ec6510cba30723b2c47729591d7e3af87651861304e6cf8c9a97772eec6094bad975a02545f14d9f9b3e197c9894d9f9842199c5e04c9b99362fea6c2cc19182a19745df497392e63612464c46d1191311e62385670ad636aa623cd9f0ada3722621c1bb0392310c2b68c46a4fb40f4935d05d01663c2a6decda51ba2144c6de4c7f98fe15b4648501b8f32406a915c46d08e217027d7c2b726be0ae2122c3d3048a3f4a4f3c1d92455275e4eb89e680cb019425c95aa985b30b44138813185d275e4eb852513b9143e4ec94db13b6144c28789e91f5e277a87bc01b24553f367e6950921ed499e0fb8226a4af11bc23f858aa4ab03ac09952418b8a180264ec86112e911ce239967e9933261c6a44441888210f425c862a985b30b4618881b18692fd65fa8c030aca2fe263ccc9d18f231ec3278667193118e61c88638984f309c6128bc30c922f12612c6631849309e5e38c2b0c9a309a919c6bb2a524f32915c3d51b152eee5dd864f0cce2f0a913c24900b618ea5ddcbbb0ca22ff2912c4db0f7a1d62903c6a70c4137763c783d71fa536361e98791048e3f4a64ecc7918f637743298c9c9b1705240d54c139802)))) (q (q (ReplayFast.packedGroup 6 0x15b46408071047635bc7e987930a3a36623afc8651b6a327c03885291b25188e311856d19ea348c1338d428c47334468782671a7116160f28bad10ca143c0e8885107f2101c1b5824d0266199c32886230ada35bc2c28dac8c470934428886507f2101c0f285f08a1f21940f28bad009a0e741cf83891172143c5eb862304ce2f82311c39f10ca01340f28bad0a1e30ac6048d8d184a2f14038852917fd143e1cf839d009a07945d6850f17a22f643318bb100e214a45e7450f8a1e0e841c4839f009a07945d6881110ca22e43118c31181a22fc5e480710a52300a311c7a90d221f143af875d1815143e1c4839f073a01340f28bad10ca22e4287824d0c46198c1338be31b1a309a45fc24d10a221941fc840703ca01341cf83a10be230c2311c66317b1143e4c1923906220dac1d08389073e0e7402681e5175a20441fc886510a222e4311850f17ba2ec41e593e9226e1b1c5ea4623979230d489b83cb0f561fc43638c288a1f260c91c8389073e01340f28bad1022219442888b90a1e2f2c31183cb27d236343638bc28a1f0dac1d0839f03ca2eb4203806d0efe0874a7680f301d6143c17086df047230fc75148b997d22f9c5f58663176e01c42948be48c47099c5d945f187420dac33186670ca2364c6ef81330b0b01a42f841d183a2101c0f2836b02660ca42c289e683a307941b5813303a21616194886507f207945d6806d0efe0e741cf83a108e646a42c287470c5116161d0839f0b0a0ca407580f300da1dfc1b581fb0c4507460e881e511711da6a6d8768917302e405a905c83a307941b5832901d603cc1fc8407175a171c036877f0c1e0e7c1c483a107ca048418c83110dbe41f481e8e9103ea00e40fd820b1a3222fc7fb88b902ae143c0e887b7182a0604aeb49e784fa0a0483e425b8502096a4b9c59518761ef61eb880a8f6f0f4c12282408ed3108423792330c5113c6140909a87e30f5c425841083fb1edc8ae406d873a01b434f805f01ea1e040fe84f107e23f4a2f5cbab1c9602e472944f180da03d41b583f702650fc63a484f080bf0114611403d87e200f44f3927708f211fc02f418383063eb40b0904a830705940b38f7c814b0f541e995d680db02940f2804d00da07f41b583110c060fe44328c75226e25ca052c39d014a01340368183198633342948cec83070e74052804d00da060c6608cbf0a4a33220c1c39f073a0e840528741009a07f40c184230bd6101482580b721c917ae0fe8bfa8307332c2968cd2814b013403680a5073e0e841b5831103061da40438bf50bd60fd4609864505fa44dc90c45eb810e17ac21185648bd730142968c0a8acb0a14a65418380da07f4052818303fe30820c1c1fd014a0e7418885650f7a2f4c05a8183051641a42f583f72af51ef6823907c8acb07f41ce84050036159481680a91e39159612f85ea80db0134036418385163b4a041c0e5174101b603687bd03fa0e741cf83a10306020c3a0418380d201b40c187bd03fa02941ce836b0aca311c0f28c36988f433474890d100d20dac61b90c10bd202b438b8f2b19c257143984c37882240f41ea83d30152027c7954565888a07f405284050036026c6ec8f3880db060c3de856500da07f4052836b17a61014099832917f32fe4610c28d2cd92fe614290a097a70a14866456583fa020e0f2860280db1114052839f07420dac0368133065201c42b291ad0ed2080c00d809b01062ef60548f168ed3311c610406d880a0294038806d235a0fdc202839d24ce3f4c1428e988e832f4c3a08c9d19c91d062b6856b1995060e3b483f703b2079416187bd03fa0e741cf8389074201c403680690e82499c7d78ddd013e315416482d9030630dc1e48c568e830e743b4812d00e20fdc0ec81e50f7a07f4052839f07120e841b591b50e761d045fc904705b2159662c8c7f0ad615945de4c59990a32442b38bc897f304b4034806d00e211146578c9717a6034c0a693f915de329461d8fcd17f2316464e4caf858602ac05c8f4b01ca439262accd518b6256462c8c55059e32ba62cc829102e33ea4acc0ab1eb51da616187bd03fa0e741cf838907420dac208807100d20ef41ea83d707a6027c4ac818385920b646328c59186e2ecc6318c5d18ae31843b488130d26060a4acc9590c0633565e98cd518b5256605a926a8f7b07f4052836b081204cc07980eb00e201a43de839d073e0cb419483f9080e10241c483a1062225645fe8d9f17a6325c4f5816502be07ec7eb8d19807a15749834c7f98fe2efa64bcbd313d6325c66ac56b193b159c66a4c9798b629ac1204bfd97fa40f405c905c975702d405b8e8c92b31e445e08959188e2eac30a8e5f016a391a5d5c1651cb525663c88e911da639b41438fca8f7b0dac204813307f2101c4288865115a17c619680eb01e60e741c483a106221e446c68fd3048617c441f87bd0f4a2eac165c2cb0dbd20fe24390088be3121423f8032865f02dc78241ab87aa0cbc0d541fd907e07941b5925503f90cbe00d841083fb0dac1d0839f107e07945d6858503fa1e4ca6d832f065203cc64e804d014a25642f88f910c02016c43283f900663f4c12188ac8be307942f88735192e22b421b845a92b30dac1d0839f107e07945d6858503fa1e4ca6d832f065203cc64e804d12b2232423980a50622101c1fa8fd324fe) (q (ReplayFast.packedGroup 6 0x47e47678799195916363118e0705b61bf417482a50c0e399c98b917512b6234444588cd121a12d42ea8039067e0b3c1a082c10e860cd417d87411d8a1ca48fc859d28b616323a0c313062253848d381532bb50c9619282e88c47224c1744607851e35da16dc2cf1d96133c34282e905860b6c449460598de328440c882b1062374a2cec6450c9e32b43558d1e8837204c40b8d1685d337e417482cf06820cd420d44398a963f3a20dc8a504c910663188b04862b0ebc0f842e983f60ba416783150e5d0c2e18883171f6507ee6fc8e89099e1a140fd42e9859e1bf4189831105d2204421c8e9b1d123134267944f08123a3c18583b50f7e214c9148965111a3a2462691bf0832057c71a8ead1bf110661898311178e2ed45db876117710c2e2678675189a06dc2488ded0616054c0b681771c6a38742a291bf13e600dc9108883143256643b187a908361064518895711fa0cc221cc2cf0872133c342872e88730b3c39782cf08723b2a2c6d5811d4d10e6167874b0e860d0419f8335053a0ae46258c5f0d56317432187a118c10ba6167875106820cfc40487310d0a133c7658e891d9e0ae414e82e918960a5473342e9859e1bf41a0833f053a09ec15c8c4b18ca45d435788db18c6206417443cd899e3a2218ac685099e0c54188824d04a2399c02291d704450b3e167824b9d8a092c16d8df91126381c192c0a91ca2026475342db803607ea125d15f0172092a167c341066a0c4418b86850e4a133c6fc8e8909820154a2d80b5014239440c095e12bb238f48938fe91c490b2e225815c84b7193c5ae424b9e5e3a9a0fdc0e51cfd06c622684cc83570a6c70341498b720f8c08d880b0e9e1432075c3cd020e23a2070c6f5101101b66868d36807b0384036839f07420dac188803d07ee04b48e080eb0b1a05249ed927e829316343bf84f3083e153c269858f08ea4d92075c03d025a13bc188836b07120e7c01e81d907ee04b403691c1042a088402680e1080a10241ce80eb03560e840d8814904de07ec7cf824b03a217a4860424b82b63fdc9fc814d194a167486541fb84de1d042ef808703a330146078513183106c6188836b07120e7c01e81d907ee04b403691c1042a088402680e1080a102407581ab29da31f20d5c79329b649fc01989f127f2045a0a4c39f073a03841d0803d08120b9416c874106d6101418880ab01723afc7a59335265e280c3998ce081d753b41cf83a10dbe13bc4eb8a3713d601fc16c81b112b100f61b58439007a0fe420380e1009a01b43bf839d073e0e841b5831123821a7ca2880f3029203ac719927e8293275c4f589e714ca29a42928a7881e7108431340eb86d601b48e080eb01e600cc303877f0c4d00f61b58439007902960528bb105922eca052c2cf05b22f32035c41f08de163c27a406980360294208406780ce5a4476d4067ad2202dc771403d80da1dfc3138389073a01b41b5806b0a1e0e7c8e080eb01e61a7c03380e1009a0e8418887470ea610843a686050c0e00f40d581d107ae0fd40fd806900b651ac2df8bbb0b1a052464d89e683f70e7c1d080e10b1a013401989d713d6493c57782db1a2507461888fd324fe092a0a4c58d0e8225cc689406b86d601b48e080eb06220e841ce877f009a0384033869f01e601ac0e8806906064e8c3bf883f0c4e0e241fa839f003605241d0858d073a0c443a3874d03f6070c404847513ae493c35d825b140629a20e8c3f523820c440e8834d193107463db8fd280d710441a283d3059601ac034805b233631e2035c3450c45019e036877f073a0e841b5821d29da07440758067064a1892033c06700d611d423780330c0e189a311c3490ed230fc01941d185fa10441a2826481c303840f28bad00da0e7c1d0875f0c4607423afc1e506d61d7c09947b78f2231e23afc39d07420e7c03681e5175a0ca43af80e10c051d7e23991a90c49096e12d8bf88c47180c30086a91cc117c623991a88b0b3d4c05b8f128a1f0f4c17a841083a30794036836b02660ca431240e18c46074428780e10ada1614428881103ca2eb4026839d07121d7c348815f0be2319c3318d3a8be31edc3ae8db90be247546d788f11b1a26444828d108f6f1f241e58db90cc6321a3afcc4f0cc6334a311c36b07f20c4489b81d10a1e03842b681e5175a0e743118087199d188e1ce806d29da03ac0798071043a0fe418881d10a1e03842b6858510a2219440881e5175a01343bf83890742188c7e987690472192458f46238ada1e4c0af86230be234d4697851d1a75188e6dc8d9d0a3a35ca2f8c3cb0d8e475495293e881c30fe40f28bad00da0e842f88b23164a188c64294ed01e603ac11c8fd30e8e019c0704623874207945d685f1009a36dc33185848be316140268389074217c46a286230cc631aa311c3a1071217c40268d4500e214a469945f190a20fe40f2804d074217c46f586231fa61e4c2898dc48c470dac099834d07422e0c5c2839d19fa0dac07980eb0f6e099c69445f18b0a143c0e8885110ca0fe4203881103ca0f2c3d585f10fe22644478815f23a917c602683a10d961b1c311824d0be2349c6c68de28c470e741d0836b0c46021c67846238622363489b8c628b0b143c0e8886503ca2eb402683a10b0a37942b68db28b0b143c0e8886507f207945d6839d07120e842c286230ebe) (ReplayFast.packedGroup 6 0x21ac3fe87ff03e207b4098932f17452dbe8f584090bee29963b994b88a6b10243f085f70e5e58aa150cbc302b62f4c7fa816111720a8499a8bd485432f0c0ad901117a62f240b088b902a6400c3cc85d31fea1264271890508ae2444487894b127a336c29d8535201a048427c805b16de29943f482a094cb1c7c7208e3d07ca100441e87ef202a4cbc5ea42a196de204415089750df21e8c3cd83370e7a29925b7cff501ca2f52150c4a1083a1e647fa871f1022079c0f88bd91aba2dbc6d9919305a615e4a2f82a11a412f664088ff50e6612e45d2844327fa46045eac0ab1de92f4e5e18bc902c2056c45c80d502a6400c04c90130fd24af4b4a829320221ca4392952b063e405c80a89750f321fbc5e8c08719f52f0e5e4816102b622e45e580ad003603547798bc3257a5a5477c86fd1f1d2f3e2048ffa97972f2c0ad80ad01723bc47978ff097972f240b0815b1172054c34284cf015a02e47788ff1266a3fe47c78e370e0e1c747fe8fff265e17dc20492929793059c0ad900f01723fdc00d80ad1ded2f1e4b49286918b09444624bc59ba637544158d58978739347794bbb8e9e1cf43dd8688863b037c18e408583c20212352c6a50d6212220a1c3370676075c0a181ae976b2ed465d881319712ed640f881919f12ece67e8cbd105633ea5d5c7e90be12e765ce80fa964711642ee94e8963f2ed45d98b23163d2e0e38495c0963f0a9c7848b1f0c1e2eec5d58c4305f602e47814b1f9e120a9c240846f163e2e0c35c83a50d692e0e20e8f07084230743928f110c6e39d258fcf05093200ec214890d125e244443c841d1e0e3c242518bab17061bf435584cd183a2c7c39487251e263c44414927a975737cc6f888b697073c24153848108de0074012841d0d7602e478182f729e9236645b86ba854f0a9c78446998cee520a153cbc316463c145d58f0100822e0c24684291222170c46080b9178a3c3c73b86770506558c1ae8c3d0d3239941e08231054e2364a814bc597563c040fa80b91e062f0c5918f05008212342148913111a37cc6f88281011a45840a98319052622dc1dd4bc39e0a2eac30b8f009777183c240846f1be637c445b86b497730074012807697572eac5dc8bb5976a3c0a5dcc29117652eae5d5860f1e0a2e0c24c803b164610a4486892f17762ee47818f0917660c2420e8f0709461bf439486a7099a3c4c4188b1e9777183c7828499007610a4489888d005e087412f8f0304fa298c52c808d00e2054c4cf8b9b01b23b6a5dcc27d05c628925d5cdf31be22eac45b829518852ede14a8ca8976b02e47844bb39e0a2c8c04d4bb1889609fa5c1cb8317573c14787841d1e0e112c01d809b04fe3c0a5c1cbab14c22e0c13e8f0297072eac240846f1be637c445b86bb0e4a1074783842117063c425d5cbab05263c0a5c1c63717052eb63bc84ec975709e4782841d1e0e0a54780849903ea4e4a5c1c63115d12c8e782841d1e0e111c7844b1f883a3c1c240846f08421aec3928f110c6e18c45b548b78faa1f943d2427f8cee09fc11645b78b6e51fa0c5c3c92486062c45b88f494f30f540d94a6589422c0451bc387076915a622a85689463139c20a8571127e250c475890d0ce64b8489149ff85de46024f5c7a906fd260e91a8f0292e702cc787495982ea4f224abc4d7088524c6065804702fa0ca4274810092530dbc287490588ae4bf2478c8f11866209460c48f1903e20dc60d48db89064d2c9ba40058536001246ac48f24b2133245fc97122b122e645c8fd701723f6a45ccfdb003602b4776410d821a04ca452c67d0e4a53ba01ac6750dfe114401a4893a636244241fc9ff01411f262ee8493189a114c26f94891212243c8b587b70f9202e481f8e4b1fae4b1c60e815302ce01547bd80c911c2335c82184c1014649dc050480981ca30723e4c4930bba114c26f87b701723f5ca228c1c8f6f00ec0af8545281d1dd63ea87588ed319f42fd8603097a1c8c8ec4761a30201741818f6904ad1d7e1b991f88eab0dcc4318bf68e970f7cab747418ece0c6a369c77311a91b362ab85ba8d87010c03a46238eea0db48da411d823a36ea232c7b523de1aea230c8990c1e592a218c4fb08d21184232844d0ba2188c4a885a50d8a1b34a2093b30861188e22684fb08c2119448d89310d85181e2078ffa8bab133c753459d8afa13b21e6c67b095a24a2160c62725d1012e0fd8607067e012c360834103f6006c16085d5059e1d543a186270e960f342678e071cce0a94a2d86170502347468d864b1c890f361e685d48b1b126407bc2812a09012e2ea80f7079a133c7628ecb03f6363c733828103ea516c16787550e860d0419a86270f42115c30b86d300960934456863b083a34b47b98e252a123af21e6c1fb0b1a313400d83cc8b1b02640fd40f78b1a07ec00d859d28b6175404c84cf1d82381c73382810c2e188c712830b01ee054c26e86948c47492490e8e3d1f0a3af22eac1fb003637fc753459d8c0e07ea2c6ce51189a02a40fd801b1c0d0f3672880a91c0d0c966af90311acd0ba60ee80a0859f0b3c13e832505d21a141e642e9859e0ba41928685099e54d2192cec5050a0b3a174c2cf04f235da167c2e900360b3a16dc4cf1d710b3e3118e07059e0c9476242cf8b1a188c16d8e07054a0ba419f82cf06820b043a183350e52))) (q (ReplayFast.packedGroup 6 0xad420e89290c8e364a494c01d004a290c32194cd14990ad646c809d004a11dc35586a7056a36644948a4f149a204c528873317b61b9c8c04929883a116c4944dad81ba3e22494c6510ca62c2215ac2b51b5a384c35386ab11b2009423b8db1059e1b9c494826118373a0c8558bdb016e4cbc81b4929813a009423b8c1b16fa29ec5c091a305ba205c0508af1168e07744944c1b813a009423b82611b6a29fc5c291a305ba20740508af51696077460d4db5813a009423b8813105620a45a78af923460ba460d4d399a72298a15ac4210c4e1dfc9a788d91b5a1a9c355862d056a1b9c46c802508ee36c68c08bda856b120401284770df6484411d901d056a0dbc1d9838725aa3eba6d7cb091616204c5864dad91b21cca6d5cc29150d36a620e90b30c6242a26cecd2f149d36662108031003a4ffc3b886269b27194c22d8b029b1b190c5844d77883a108431b8ea51d6e18c43828b669ae700c400e8c6a9a93384c1114d4584ce2a726a1c651149134ce240846f23ea47e43b886b49a4f0cd4aaa4af788b62c1a46cc09d090211dc46c8af71d6e1c946cd4af7883a3a943c7878d069e1e4423f8477005e18c45b48b6d1026207c3f78b6b15d23abc202838f074e43dc57b48d985260274240846f0842009423b841d11b20b3c39288b70c6e1af469386270ee234cc17982fd230234a469dc41d1a7618c486e80ad1e6934ee87580ad1e7d34a66948b6a9a7329ec3278a709a67007401292af0526120423788d9059e22dc35e84210c4e1dc420e87250c6e116c6994d3594f629c43288a249a6728d45848651160934be519882b149934a65b4882b15d1349e20e845b004a266268fcadb161220ac58548d98586012c46c4d1da28601ca68dc7af19e1339e6738b7516e220ac57642ed804a11dc17691809a27344c5a38b4b104e2d0a68cc9ed13ca209c4f44d139a262dd44198b7c9a2720b44148b709a1b1ebc6788b79103e2dc267eca8114ee206c53d45e78bce2b8a678ccf1104620d45c04cfb90362a8a67cccf9104620bc5c24cf996f220645ba4cf195f2206c5784ce799ca2bd44138af099cb20d44178b7c99ab20d45a34cd39c2e1ebca4b4cd186de306a667cccf0a5a145c5994ccf9612146457e4cc988de108420f87d71601331e23f847729b6171265ec6490c9a29324e5d05b015202d44e58f48994308fc31f409d813a32ec65049ff804a11dc4ff4cbb815a161400d8cb9817209ba650c09d20ca02d4054826f003616125c1c57f01e213ba344cb571486198c5ae42eb933e272406c8a58813b2e0c137809d00363d0405690ec813b1a246508b8304de0074012841d00760baca7a801b049a097c056848d1ece3d2404e8f2285d71a246508b83009609bc012912d013611dc24087251b36108400e8025083a53d488391cb05d52366240846f05262362656c78109e5272e00d826e85d71bd41758e168d131a247e0841d004a571a344cb8304de02640258cad01aa126465c82a102f64464768841d220a11bc20f86890f4a1f9c4e591150a0a13ec4ed4cb9883a441401795bd20023d4c88a8caf809e112496b468988fe1cf43444cad81aa2e0c13780992232443c0b384e7195a05b45c1826f090211bc00e841f004a10744ec84f50efa1de435a86bd05f253d2656d10f202e059c5c1826f0932107488284050896429a650c41d08a611348714c9f81563d4a5c1cb83017243b25c1c4991706107405c80ab220a3b447678f53089658447c9909c970702e41618733083a108431b91051706446a64ecb150a622c8264dc01d004a533a298c41f083a14c428c89a928d62c3a64cc4df0f6d325e91893872459321e24c9080990b007420f802f025a498a2ccc59913dd320625f807f0aae436a63fc2832aa531f619d922e98eb02042a98d6a8fa717cc8d2468989421d3c3e9868898df03f4aef80f898d7384c9ff4317862e0344a4b4c67894a5942632c4a5198d318e7e485d71f85318638e826e98bf2f249028fac98bb1254a124c5997d2466c3784c578aaa525a62ac557292d312e2718fb8988f311c6258ce71036338a627d0b305363cfa625c821106633ea623ccf319ee20746704c4384fa487261fc4211d3d30f6256923697b30dd45ec4c3b81ba2fea61bc36f05fa491a606c2c706aa365c8e48c0c986b1dc43104c318efa3b1a614caa110562a72612d54f005a55b21b5c261008a01ec8a7836b04452486a3c89208e970dc41e9874b06a2044c2e24c2390fa049a610d24b0661306e1e982f1082130567ce81792181304e98885a8981f1dac18d4c0d87820faa605ce130d6d30162a6858e82d354640b488b111e9300e1508f7097ff0a840b4418b826e062a5fdc35901212fe62b68f7097eb037c06d89a297d70a848ff4be98de2091c37b4be79fb218ec210803297cb43bc30a908897c701049da4bb5889643c25d9cbb517652f763ef8329052a52725ecc23b0e952f5614a86b697a7184c22b95948be31fa42f841a7852a069a2f8d1a911b617c25e1c5510b212dbe6e58dcd1056354a29ac5f729e10a865e1815b17a62f240b088b902a60a8480b91eb08121f842fb8535201615445b78bd510d61dcc02687a1076a0cdc1c34bd5a016154495e91eb08121f842fb93cf25da07ac1da9457052a1a7a5b7c7232c5914d620487e10bee390471e853516de) (q (ReplayFast.packedGroup 6 0xad404e8031003a1dbc3f587b3075a0ebc4f189ed0456258c24d8e9b14dd126e1d683af006200743b789ed0456126c74d8a588937208c1d683af006200743b789ed04560d543b58beb1d3629dc52e9295144a38d4844831b093619dc46e869b11de25848ea916b28512fae6bd908d040e29da4b1c947056a0eb41d78031003a1dbc4f6822b0fd61ebc5408abb12c62d943478bea93db108431049638ede0ad43f587af128e0ebc4b149e38ede0ad43f583af0f5e027441c882512c72a045bc82851af5251e07082b5013a275475b89e313d2251c418882513da27bc3b787af0fd5251e4f189e9128e25d44e7494793be278c4f48eb701c2275415a809d090211bc00e841f08ee00bc18c8ec7133603e477689ed0ede13d43f593ef13b247843d989ef01ba0ec44118fb11f5a3db413c849b0a8a15cc4a3867712c53bb618c89e313d23adc07089d5056a0274210841f0f7e20bc40c89e513de0ed46bd91b70f861dcc7d680dd13b13b1e4f18c8b13d1278e75b80e113aa0ad404e847f006200740128477005e0d844158837103e20d44f689df13de27949f793e322721ebc6bd91f30ef21dec05389cd029627044f18101139e3b1c153c1c1012a0a9a763c3c1036e127c169809507d23bcc79c8ee111fe151490a8d97211d3ade07089d5013a108420f8eb71d8e27a440f883513de27943c78ed29d8f03844ea8eb7013a108420f878d1d8e277c41c89e51da70b3c3eb4ec781c2275475b91b9133615f44ec847f08de107c20e90e10676142428a89da9d6f027423f846f003a107c01789ed0b2220ac4f486d312ea1dcc756c0f909e53a965b88b7910262dd2751c81d16e101ae23f877300d5388671087d69a27027400e802f01f204040f286d31a253a6e1428e9a9cff120423b894f87a6253a68cc01d004a01d2663ccc70c012fae103908c8e631a34537465d94f6209c53b42ed8dce1cc2070c2b501c235ec8c682ed05f60bf4747828514f6289432e8a6e85db0ad439a80e185da03841d38beb14ee021c4f24beb856a0274012908b080a3a8a070c2b5013a3a6424082ed17d60e7c8c682b5013a10840128477083a2dd45b88d191cfe204c3108e8f01422de439e91cb23f60f5c0704ea38e221c1482790f9015244b479e4e7f97d60e7c04e918d1a260bb415a842116ea2dc468c88130c422de439e8e7e9d3f16cc4c64d199d3e29da5f5c09d231a34641768beb010e29da5f5c2b51d320272176d18d056a027423f8421003a00bc1ce83a307160e940a78d131a322fac06a80f902020dc40f2919105da422c17b868885db02746898ab316ea2dc45678b5710260d6c11b8b7911ba0f5c477841113d60bb48f48a1697d72fac20282e917b53a7e5ba8b570062007411586931d370a048464dc9884210746e44e998e221c74874465f949e2c2c32f8b6091872d5c3498b748d13230c3444e8f884200c400e86251d13188419582229cff16cc3de4e759cea39fc5a78813169539fe40e8829170939d65be8b81102e2d1a174c02508ee0ba2736c37100f139962958b1c9cc32c8458e881b164d395e1268e47803a009420e94f49c870b645304e3788421074371912a9c6b3ef410082031561387670e8b85104a2d2a70ec83110322d3a70bc3dd23c9383e418883716f937fe3338b7d106e2d2a595c513165537c651f8839104a29249f18a509bdb167458e4deb811e06322cec7790b3937965c0881916f9378e04e866710562064a2f8b80989f313c152829d1e49377e54382e71531377604a8f249b63292440d8d99812e2932669ce131b3128362898adc91b320a45714667905620c45a34635936e20ac4d342b591b20ad46698a0d0c6a1abc3538667084200c400e841d16d22d7453d863723961b8c5268227153a080c16290768ccf334c31a82cf056a23646d8865d0cce1e3c45b4dc98dc218da333c6a70d5e0b3c04e8dc7103e37143338a451b921d943994dc986de00c400e83a1045640726e3c421083a2db48e58a509b8b108420e8ae9239628ca6d8c6a7059e2d4c333c791116d18d6669841d08420ad45068db10cce18dc371863b049a00c400e80250c69199e20e8b690cce116c5824db1941a334c15a809d1b621e645b44db1884210746d886369b7b108420e8b532396290a6d8c421083a472c3708a4d149e204c5284a0d88421074506863b06721e8a598ca4f10322942506c78d19a60b3c45b82b5013a2dac5068b6d103246345744a0d856a2dac66988d9004a11dc5988ae90ebe1cf45068db09663027420f841d10622cfc64586f913662c6c28a8b311b7716b42824d4396d219545a94cd391b202746dd809d1a860ad446c8421003a009420e8b67239618ec1a08339068a34cc4618cd315da104445b8d1303ca01ca15ac09d11b20ad46ddc71f0e3a42aa6bbc21b04c90ad604e82b51b7636f43cc8b709a87120423b8d9b1aed32f665e8d4316e136f66998db906e62bb43268a329b770ad4240846f1f4e0ad466986430c822dc2669c3e511b202746db8cd29b730ddc6994cd3883e2dc46738b5d0e3e33c43598e7f1d06334a6dbc799013936d63c787af0f4924a6578864315cd0ad615a841d1252116c12d4aa79b6a2a9c3a0c3550e8136d65b086451615364e53d864314dd36362408477186e0dbc28786fa84b7363412d8b029b1b19146c64929a316) (ReplayFast.packedGroup 6 0x8ac53d82bf840e3e22114c15308fe00bc0a78c5e8407054c23f846f003a00bc4f18b470f1e1ebc51d82cf0f4a1de43bd858b02022c8455a856701be3eb2077c6930bfa0afc0ff820301de251c07082b5013a108411486210e7a1ddc67389ed156a2df46f283550e82372482b88e31a5230a446389ff1b3a086c53d826715a60f740ba838693ff08d4166825493db0ad404e85fd01c208a421086210eee339c10182bf1056207c50f8b85043637246ce86511a5108a634982bf006200741158947075e0afc00e8693006208a42fe822b01c20ad404e8ce705f21cd2349c2bf128e0ad4018801d0d2641842108b588d270ad404e85fd01c2251c10183ad19ce35ec15f821d042e287c4158b5d0d2629ea4d8c031003a418234bc4211869197e4d8883910462d3a2fec9ed057d160e018801d1a9208aa15fc0ef128e0afc2c1817d0c45160e15f8203128e0ad404e858310560eb41d485fc8b070afc4a382b507520bb674d8a7a857f080c077894701c20ad404e82bf0cbe160c6738dff1af60bb45be8ab51bca1a4c53d8dad02f61a5c6978205177a409a176c65f057e183c2c1894701de02741018dff0afe1e0c0708ce7056a108420f882b103e2e148db83b30d2e0bb22c1c65f040603bc4a3809d0b0627fc527ca3b19aa2d0a51dc839106e2dc24ffc09d0406197c4a380ef0b06278c4fac78f0842107c76949e393c62d3c40f8b4693c720dc4128b80933f28fc41b8a4c8cbf267c32f49b196f220945a1499f8f1a03bc210841f0fae0cd48fa46678842107c3eb465f857e183c33395a32316197a333ce570ccd1dae1268bb88ccf080c04e883101de251c8c58a3f166215fcad18573147228d42888a3a857f080c0778947056a0274210801d005e107433382bf133e1dac5b08ab1148620c440c8b3d16ca472c2bf95a30ae62d4c6458b1916062cbc4d880ff1ae5267e3128b6110562d72333c4210b06199cafb8963967a20dc5ae46678842107c3c6876b167a20e47698b56857f0afcad18b03049a007401292ae857f0ad43124203856a0afc31280ef128e038404e8421083e2b9c10182cf0cce2bd42c18ae312c628cc94a8af1103a2be43c787d692c70384573866715ea0ad41018d7b059e0afc07789470842107c1d789630fae38d47314667856a080c6bd82bf01de251c070869314c2267c3338a32933f0afc15a869785f20a5a333cd7b0d2629840bd8697204e02a478b89ff016a41da101c2bf01de251c07082b5013a2bb43338af519ce1a34846918b0405199e210841f0b062b8c4108af90f1e1f5c1d78eb1050a298215fc9470062007415f899f0cce0eb41d7822a933f251c01882bf003a41840708ae7056a35ec4b1896123162bc24b1c3ad07522bd43498a6092c32b9c2108031003a107411491cb0c862ba2333c0e1057e02744f18ce6857f0ad415f828f0e6a038415a908b15d90afe4a380ef02ea038415a8421057e199c19586208ccf2bd404e8031003a0ecc1118e1315e2204c70b8af8857f1084a3140ef928e038415a809d0062007407782bf15ea0eb41d78667044608ac3bb91d11c261fac68d8aec8ccf038415f8af5056a0ebc74d8a60857f038415a809d057e18945738be50f8635ec57686410cb23712101ca33040a080c33346978d260814333ca6107522a9215fc2bf013a0ad43df80e119ce2bc44098af91b922ba43288d9d04be1cd215fc2b5084230d4018801d23164182077c94701de326c15f809d056a20ac3df80e10cce339c6bd87c30d2e46c44ff82ef1e7230a404a80a91436075c9f24697813a0ad43df80e119ce35ec3e1882b1bca199c6d6904c8ae7107c20e8dba872f007401294cc857f027441782b5057e0e5c3b5849b1af61f0c8448615050629ba24dce9b14ed0e5e04e882b0f7e038415a8ce714f635ec3e1828321110afe15a8031003a0afc7479060857f00c400e82bf1c26258a15fc09d10561efc07082b519ce29ec6f28a5918520b1c12f91b081df251c07082b5013a00c400e849b01de0eb41d782bf04561ddc8e88d0d0fd50afe15a83af01c2027401284771d3629ec41b881f106a29ac5408a7722724fbc9f189f5014e1de452a8a670a56267c0f082a681df126c4a380e1056a02746728e0f19ce2df46bd82bf143e2d2c1478a4f04f207fc018801d07520e5c8308ab915ae127c30780ef077e1a5c46e896111de45ac17190ad0ae63fb49bf4b4b96fa108420e821b23962d843218d28943f0ad453f8a1f04be159252cc3e10dce40ca50fc2b5084200c400e8e89044d0afe15a82bf0bfb3a6c53f42bf813a2df440f8b851c1e2d2c0708ce7004a11dc17682f90bfa0f84373823b28be028415f45fd813a038467382ed05f22df440f8b851c1e2d2c0128477185217f40eb9181143e0b4c6ee45fd81c236b41538a1f0b6617f2176c09d16fa207c5c28e0f1696038467382b514b226ec0f08dad05da30a41538a1f07c6043c2d981b285db0bbc1764dad804a11dc05091810dce517a52cc1210d37007401280728937251c24d869b075227b48c58a589ae703742178fa894b32ae415a876b16c2293c1028c8b083e29645f5c77309d929664dd801d005e2c945ce8dac8ed710843b549ed856a108461a89e380620074a80469b8062007434d8d7312c725d4115476b8ee218a234dc49b14fe0ad474d449b928e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ac50d822987c6076c52342038f12027461a8dff07ca339c415841f09da46243c093df20ae2ad45998dab061a0d5404883c1046a2374474810b14360f8c377410582a6027441583e501c211fc237841d0406326c0828591164215b47db844b0ccd041604e882b09de041415a8ab4820b054c04e8dff186a32b41f28ce71056108420f841d061a0d5404888dd057e18d48d98b3309e61e2c39e877d20ae2d746d583c1045236748e583751a52041411a88e8857f0d5404888e510fa02744158dff186a107c0e284f327be2ccc08481268407080c4ba809d1056038415a82bf09c62c8215fc41f0f0213d215ac15308fe11bc20f8be48407054c04e882b07ca038423f846f0842107c20e82030b1e164415f8ce7186a2ad4656830d06aa036431a91b3166613cc3c5873d0efa415c5ae8dab078208a46ce91cb06ea34a411a810511d2237430b8740820b0414085813303b6286a114c3c10f160d54186820504620b343a088dd11be23a447e810502160fa450d81b707c62882101c09d040613bc1144237955a037c58a42299916060a101c82b156a037c2778b2083072fd455480d9135103be58e80df1565038604e82b501de054c0c1822904060bb41d582bf01c233e46bd8237170a1f0c7d684ef13fd08de15a8183013a0eac070869701de054c17682bf040611fc0178819078a2ae45b083550f8226ec0e280d91efa08dc46f88fd18be0fa40a5819121091f0615a8183013a08a41d580e10d2e2d841018ab905da03bc018801d06f21b4c592918b171a037c59882051f110386077815303060eac17682bf040608a407082b5013a2be457a8aa5102a2bb46bd87c31f5a036406f89a70da62b72349ce1d15f22bd440b8ae28bfb197c57c882115d90eae1d581830f1a03bc0a9847f08de108420f90e1066a1f5a1d5c1830ede0bb40778153056a120423784770fd6478462f42ed8406060c0778153003a00bc08086d301f108a6114818301de054c15a847f08de1dbc3d78db50fd60cd48704229830603bc0a9847f08de0074017820305da1b4c2c8810104510bb607781530306080c00e802f01f208a415fc47f08de107c2c8877309e508a656b80ee840725d40c1c0ef02a6038415a809d08fe00bc0c1814f05da17f41d58ad3061e0efc1018ce71bfe2df46bd8dc90f8634a43c48229185203546d681c702d204dc50d83e328be16cc5d181b50dce18d40828dab06be08d416991488453054c1da42038bfa03bc0c183ab15a60bb4017815308fe053c04e82032272286c09b8e391b6a0afc3bd8228875717f417686930756287c188877b1b691a4e04e82ed01c210746738dc91a52193c333c45b1a3d17f6176802f01de054c23f8183029e038415a809d08422bc42fe8ce715ea35ec6e487c10f8620a46948ae319aa28141f185b310161cf431089288bfb038457882ed056a02745978db50ef62d2a1d5c3ab16950bb601780ef02a611fc0c1814f01c202741768af115f2204c57a85fd0cce2ef462f466781c20bb42fe8aa515e2027457c881315ea23640778153003a00bc2be81010ccd17f604e80e105da2bc457c881315ea0eac34942ed813a03846788c3505da207c5bc82cf0bfa108420f87d728c61e445b2864316d917f62fe8bbd143d17f601780ef02a611fc0c1814f0756317a176c09d186a038446c8cf1005e03bc0a9847f0306053c15a8b71059e0afc11482ed18bd08a620f8bad04510afe07781530842007420f802f128e15f43eb8ab502022c8406f8e22830703bc0a980e1056a027400e802f030633c446c82bf186a1ecc1ca94610202287c5908ab516e2037c4f685fc857f0274070818311b233c40778153056a00740178af115da2be44098af50f660e54a308aa502022b7433380df23e60e644b08ae7057e298246cc9e324bd060e070809d0842107c8db898d19ca060c6ff8af111b22bd20c1c0ef02a611fc237801d005e0e543bc81010b16317c536818299cb03bc0a98cad1c2d335655f815308fe11bc20f813706fe401447a83b50b2222c45ff81b912f2269a196c421083e0cb48db4cad88fe00bc0a78e9f029530d66f2882b103e2e12614c15308fe11bc20f8c5f17cb32b42c84693805e03bc0a9847f072a053c3498c5e87570ad4070809d07560ca45f28e9b103e29825f2c3110ef636d41d583291d362a025a5c0ef02a6038404e801d005e10745a5810101f21de48d98bbd0afa2f9441b883513c62d0c3d2c78f0f5e0b3c3d24be595be14645714bbd81de054c00e802f02022d663bc841f09d92d2e0708a1f154a199c2778add0a56144c4d394db15bd199e04e82b501c203bc597866715f22074571857d15ba037c4f64b2f859e3ac45768b198e32012a333c78f0ccd287e04e841f103e20d450f8ab18ef213ca50fc0ef143e2ac44ff8ad7830603bc0a9847f005e317c0a78a6d13192ac60778c5f056a3ec4077815308fe00bc0a783810732060c536828527aa2a0250fc0ef08fe11bc0a9858b0842107c01787e713da27fc3c79139236e1f5c0a582cf1c72285c09b8ace93ff2c9c06f8aba93db108420f8e231c41251e0778153056a11fc0178395029e0bb4349c3110842107c3eb8e3b02b6388a176c3ab06520bb2114c153003a00bc08082288bfb2c8415a80ef02a600c400e802f0fd647cc3bd8b5d156a040406f82290732) (ReplayFast.packedGroup 6 0x11fc0a5810713fa268c4e78aa9026e036c5fc4107861e00bc00e80fb024e060c828856d135228245878359020e2fec1e4810a824f0c3c4ec89c11336276c1e48359020e30ec085c78b229501ae035920301b101ae20280d900d60274093848108de1aec0858d9e824f29ac4168a7680d7036423f846f07460e742c78d1300d60dcc070809d0ebe34cc3b88127105a27940778b57175e184c7e241279686277c11b8b3d175e1a347e2410b92ea160a06ccdb701b1042629089a6812300bc23f815101ea281455f87a913aa0dfc09b88f311ea48544588bff0ac215b456e8109134e0bb455284ef06b60354048410987920c3c05380f515f2027467381bd06c9036607a8af101b20e7453d839f01d7021c4f440d981ea2bc420280f515e22ad407587670212042c4db835917f6484c18d80d501b22c840ff89e9090211bc20f83a302f629ec27a8d9f0efa1af2085cb4701ea2bc40538b81036e11fc237802f03b2077c50d814b13d2163c2b5810b15a60f2409b8c0301aa05a2085c3d723c9042607a8af1014e2e041eb847f005e23744778109136e07640ef8a1b029627a44f591e515a504260538b81083a042c083810914360524599410b91ca21f455a8359036e049c06a80dd01b22c844f4817b09dd029e07a809d0fda0ad473a82bf1d4a0a9c4098af103162ad405380eb836e07740f281e3143626dc4f4810706b203640488c2311c9029e04e8813156a042c3d380eb014d042e3b382c305f60bd417e8a7b153a2934118835704020c6c47188c704a903ae1e88ab50ece00c400e802f08220e2c1c6836f06e229ec4f48a4d044626dc07c83330402036443f8f871ef2262c0b2828b0f95029e04e8813156a1e9c3c3847f0842009423b802f083a2b4c1e5832d06da0e8c4f4814f01d629341b791cb1b1a143c2088b69153a0f543688a1b014e04dc7fe829b1df903ae63e8767061a10741ab8233153a08c4075841107aa286c1bf813711e622e490a887b03720c7408589b7164246cc59940eb861a0cdc1b889b701b2024446e80eb075223a2119c357061a0f4c71b850f16d20dc411989b701b2024446e88ef11d20dfc1d4c10914362ccc2d781ae86db02744098ad3065a31f455a83cb0ece0c343d38787083e107453d836d153a0f4c71b850f16d20ce41a9836f06e20ccc15c8a4d136e2374360823324721fdc474859502121434599436d813a204c1b3ca7b06bb099c569433386a60dbc18d820114990cb617d82f51a8a29ea0c5c2b501ea0274153881315e21fb415f8ea51cea0d9c0c5850f071202744098ad3153a0e741338a7a8317027440981b703ba07940f18a1b136e27a4083818b07122b4a0c5c7a7083e10740c585950b42141459942ed883e25e2153c09d056a1fb420e82ed164a2df400e80252b4636bc153807485df116c58542ed813a0ad43f6841d08b636bc15a852916f90afe40d881516f90ad68c687ed01ea038404e8af50d2620540e28aed15ba041414fd5a315ce108c56d40f587ca326c07a95a316fa027468f841d053e14a459282a7a366147459a429f96fa027468f85331375071600e841f005e1b4c3b98bf7038a0db47564229961a2d942118b26820b08a466940f581ea04148c580f5072e0412114c6ab0d2d071620f857f17d506fe5498423151506ce508842314110636210841d160a472c51a4105813a20ac1f2802508ee27a46738c35020a286c0c68ad30f72415c05383e51b5630d41ee87b9070e05b4153418d820a027461a83e519ce20ac0c6863503660d741aa8d9d156a0ea453d8a5904ce36aa0d9c09d038a0c3c1f28a1b19ce06fc0d98a7b05de009423b820381420aea0d9c09d186a37fca8885ad1666042c1f2841d084244cc69481b30786339c52c8d9d04660b5c43d88ff03820fa20dfcdff03c2286c1f2802508ee06fa0e2cdff03c2286c61a83e519ce009423b86e7037f36ac05382a6831b0c3c1f2809d105637fc61a81b3020a286c1e18ce706be041c0c6887b037b06f437086e71a5208d46d541bd845e02746738421083a18fc6948235046636ac6ce83e1206506ce04e8ce7084210743c4878b1a522ccc370863f0b5a0d14406418d813a20ac0828a1b020e06fc1af83c3186a0f9467388b511fe0fa4161818d0dce544415d85951bd506361f282d31b55041604e8c351bfe0f94673882b083a0f8c0eb8de31d3e16cc0a493dd0dce2b4c5998d291b8236ac67f830f046a04144db835f021221ec4799519026a36b40d64105813a0f946738dff186a16cc1f1810f1b5a06ca07ac09d10560f9400e802f02a6041406a82bf19ce37fc61a80f501f226dc99b80fb065a071456983bf031a286c1f185b327ba080a0c6c41f026e05a42b084ec81eb054c04e82bf1bfe30d465683e519ce0354415841d0452286c0de82ed078603d48d98ab5056a2ccc186835501222b4c3c5810b11ba237c3dc898d11d222cc47e90570b2a06341f4829f1b550bb60de80d502a60074017810116420cb42b68ad3077e04dc0b442bf82a6007401782bf0da625d408042bf82a600740179074840734a4101878902a602746ff8c35195a0f9467380d51056108420f856109d646dc569830f077e0ad407a89b706be07140b481371436378c86986e7166636ac084823518460cca15ac0d502a600740178ab501f20d5404888dd11de)) (q (ReplayFast.packedGroup 6 0x18c454a43cb883a42dc855845708b61062177c0b301e62dd41778aa116ea0b54240847701b21bd41e58b6a85df107426482ee87971b2486340b3ab4602cc58583cb166a147c28e851113762df4a6c8b248797007401294db00e90d5e64e83570a56149c5a34357935a0d5c4db43758476520212dc41f083a046c28640b3883a116c059418d804a11dc7b281b504764602059c3cb01661fb40358421083a472c12680f3003a00940c6833d069a1e34132886b00ea096c10e821b0bd607841dd4203907e46020c6c2cf01660934079802508ee0fc40c683750d821b445448d1917b2080a1bac01d004a01d405983cb01e6108420e91cb07e22b6c1e2806b10224fa44c888df0fda1204012847706ea109421791810df6110679880ad218d10be4ca91cf00d620441678bd9140e07041984425849a063416e82d314c62a2480e81ff0436085c55343f188a2115c20e845921b90f2ead1801d004a03cc03a82cf08ee0f2c8fd80a103b217ac5ec43cbab46009407980b30fda108420e91cb049a120423b91810df61cbc5ed84570d0a01ac43087a7102206345848a890eba0db49c4899084b7096c6de8b050cb62da21b6c6d127ed02ce035841d01662184432884f17022d3c22d852d161902ce1b6841d049a0f2c6e3845b01e60074012841d161a01d4a6d8457167210bc8548f35016643721e5c41d08b647c4035884d108e108420e91cb01e60074012807507960fc45b4852d167d0fc61f88af10a5a2b8a1f8c64f168e2a7426382d3079b115c85543cb883a2c2457f852515f646cc667436d859e03cc0128477230208ecad1836d08ee00940509181003a2c3403a8ba917b107361e581cb039a2b8a1e5c9a7039e26b21e1d03505750f0679284471e510d7e81a918081e7391c12f80f281eb03d40358af4814f01ac0538b8481e70074723835f05f20bcc23b802523020bf4210841d23960934ad1807501e634e41e086250e5202740708f1f1a3d0f06079848108de1af412d83c11a520272079c48108de03cc35e8c8b078310741e08b0314de3c7c74d43c1883a1e1405683c108ae114486e43c18e4e063404d8d3a86bf391c1268421083a472c1f883cb04be0f0c1e0807106be350c5b483cd13650d7e161848108de1084324864116fa26dc5ae806b0c4a189c40886bb0eb61df43bf82f716422ad41af8af08797391c12f8e4707560f2c1f8848108de1ad420e8421239609341e1844086bf072c1af842487e30f2c20e84211c8e472c240846f16ce0fc45b883ab0d6a2d5c32284418036026a1d5c48108de1084079877104360eaa1f8c41d0842391c8e58b670c9e190c5838b5704be11021e5c41d0842391c8e5825f07962d9c1f88b710c9e190c5838b57088301c431389b50efa39921f8c41d0842391c8e583cb16ce2dd412f80e110220b0c00e802f01e62d5c3228763160e01c452589b5163a0fc417b8b9d15da188c0e5835f1566109606e8c2087e3120423786b509350f36313877d0a562c6a1e5ce47083a10848e5825f049a0f0cad183c08793132c59f43c38c96198432b8b6901e636f21e0cb050c92190458480f316050eae35d862087530ea453f873114ed0ea646186910d1e2d821d1c10f14f10e763648b6c86ff1a3488b40f38ee203ca0dcc34303710dce02092b086db0f848b2435b8b8e17f21acc84d1b590d5e2928530866732cc664432d82f614d218ec48f16450c3e3b6831c861b1c9c30342ed8526539a15fc417079907f63c781fc857b016c220418b9046062a0b4c45302d1042e092810a856b00ec85a42a786e60fc214dc4d50b6d0a261eb82bc80d71efc03542558ba2139211bc3111c1508ce32987c684631244b21422f806e5042106c54f2631078e01d898081d300fc07441df892211720e2c041041906f624a940e837700dcb0341b9867659320c5c6fd205d05660ac889e83071164aa84169891a594a0a4c4b10cf104de24b8288824f114c212410b807e1e5a083cfd116a90366210841d23950246563810714d501aead180d9012201ac053809d003a0094085812707ae04dc208836f1cd904de06c810b026e2dc4584809101c20274240846f083a1dac52682f70cba1aec3488e6e826f042c00e802500ee024404e80d9104e2c1c09b80e1083a0bdc32e825f1e3d04de04e88270122029c06c812707ae01ac20883710a6626d2093cb81104e2de2085c0d9012201ac053809d08fe107c23b841d17720dbc17e8c3718fa10445c08daf07aa4e7c286851d1671042671a8a431456081c512410784ce2a3a06cd18d0123326c04e80f500d62bc44148ae30c0203d404e8af110522b8c0538af90b5a2b7c06c8abf0122042206cc0f515e2027467380a715f2108420f91b7271a1b8469486430a262b9c3be8adc812303d40538af9013a2bc44148ae30b5a2b7c2d9809117062832048c37d01ea281457889d503760242035c0f501b201ac0838ae31916269c37c852715b9041e03580f501b207140538af90ae62b7c6458add0a2a269a035c0d908fe11bc00e802f06e601ac0e281e303ca0ba42c880fb080a042caaa8106821711bc0e2847f0b22029c4ba8b2713de2aec2b680df20a1041e20283f703c600bc0e281e508fe07740a582e906e61e340128573023e0d4411791e5021625d4083410b838a269456085151585041e017801d01f6) (q (ReplayFast.packedGroup 6 0x2cc210841d05de0ea41d5886922660dfc3488b7116ce0f063278af686ff29c453b83698c9229ea177c143014e08ec05980f3090211dc10d80d906661bc405980a7015e03d41e7806b10920f841538685047603cc00e8333056e0394ad182ef1d4e3cca199c02508ee0f0a0a1c0b301ea1a1407982970c4a0ea207ac0a7016602bc03583c1090211bc0a186b5075621a41f0842110e20a9c07a823b01e6107c01282b71f5e494c2d987f906d20dfc1da91b7070e1df419981910bf50dfe210841f0622283a1b4c5b304ca075c19d81af02ea17ea0a1c3c101ea0f2c1b4837f02860eea1bfc0f3052d050e05980af00d60f041e5837710d221c41b480f3004a11dc1d9837f0b66050a1e5c0a7047603cc07a8264878303d4053823b01e64cea07ac0a7047602cc079848108de03d410d86bb07820dbc1e68ba0878311bc059848101ea086c35d80af00d6029c11d80f3054e2e8413083c081eb02cc057806b07960a9c240846f0d6a029c11d80f308ee03d41e780d906ee2d441e082b6879f01ac210841d10d244cc1b642a78f1a1e3c43440f588421074895823b057603941e090f921d203d41bb82a681eb1c3c07a43cb890202cc23786b5014e08ec079836f07963bfc1e6c0e51d660f021e5c36f090202cc23786b5014e08ec07984771b3647ec1e0cec5004a11dc05080e513f642c4a5390e886ff02845d0436d846a0a9a1b2c235079e2d9a153c3dd16cd08d61e58d4283971bc415c40af81662dd420e8421014e0d948998b6b01e602bc0e582e715ea08d41b784770902366c42582a71b720274693932f0e322e821b2c0a7016611dc24080af0476108420e863b0de1072e07980b316ea568c58584c9079903d6072871b216102be0538421083a44ac5b580b316ea02bc1d58234815f029c210841d22562dac059836516e9029e059848108ee03d437b825b015e0eac1b68481016611bc05783ab0d6a11dc07a86f704b603cc05383f103962de45b68aa308262d920e5c0b301ea11dc24086f704b602bc1d580a707e211bc35a80f303960dfc5b38b570da242cc30990d886ff03cc0598477090203d437b825b015e0eac23786b5014e0fc40e586cb21b21c4c86341cb95322a5454986c7098d029e240846f0d6a029c23b86f7004a4604079886303960f0454c8a8f152a2a4c36384cb06fd0f0623b8025230203cc2128b670da210ba0e5c47709021bdc5bc8b4f07822a8a057c0f5014e02cc23b84810dee096c079846f10d2072c35a836d015e2de45b68aa316ca0b54209c6c9098d02be23b80252302104c54c8a9515261024363868d1ec6436405790728827104c5b38b5305aa1b2c263c68d21b1104e1e583dd96e20f3e3218b56879719043248b5c86db2dd45b583658c822d820e5c0b308ee120407a86f704b6072c5ba8b6b046b19245be41cb81ea02cc43380f3102211dc24086f704b6145423b84810dee096c012918103962d9c5b88b79046a1d743d386d1079e0db458889911326254c1e581e503ba26d41b28a16879711dc01291810f8a1a140a882c9247e29da0a8c1511e61072e12d82d507961b243248f31012a072c50d43cb85aa2db43658f31012a284c0e5c1dd02a302a482140f583960f5c07a83cb1092171c40087ff07ba00bc23f83e302a211dc0129181016603cc1f884c708262a1c54c8aa1153a27e454181c10e26022a209c41d11f2096c017847f02a2104c627848d09da02547968f311e4e3bc433d8447030a152c9dd86c90e022dac5748b6901162b32276c25b142e284c3248a1a898f0fc423b802523023fd48638f292186061c24d89f88797072c1eb80f50ffe096c05980f32b460fc417783cb218d072e0598481084211dc20e84e503950bbe1778b43098e2c1a177c4c909962bfa0e5c25b01660bbc03581cb10a2212c276851595322a743248a948a2302a481d44ed84b601ac23b8025230203cc212842f09da02b405980f316ce11dc0129181083a0a743188f2689db11dc012918109370a9414e8f28885f10bc22ed0c7088302ac7a8442f815a3cc405d8409163d109623b8025230203cc16a83c1167e1b2422043c9815a3cc21e0c2d50996431c1528f2884b7108420e8ca0839711dc0129181016603cc20e83f1079210940e583c1163e40e404a8a05085e40fc12d84fb15bd10be57685b32076132c57143c181e6107424d83c12b462b6a0e5c42501660fc41e480f308ee00948c0841d09da072c22e83c1878202c421741cb89da072c23b8025230212042888f2901b21bd415290c68a2311dc0129181090202c406c86f51e6214440388b070d922c12288c9b50d9226ca276c477004a46042408421083a2c7c152904309cb472c37a449ba072117679380b1216d109605983f1079211dc012918101e61074543845d207207040e7842513f216cc547445d81662a641f880f32b462a24264842f889242aa212c1cb038226847f089f887e3377c16982d515d90f2605982ef00d61fb423b8025230203cc20e83f10792171c2fa85f72b0a10945ed80ad1e5a3cac5af853f09f650cc4844425883a10621e4c0f3016611dc012918105de0fc4240841d01b21bd41e48419815a3c9a1e4c0b300d621c406c83c901e6120423783ab0d6a10621e4c3c916cd10663188da921b21c4cac143f1890211dc20e90b71e52036437a90c7054a) (ReplayFast.packedGroup 6 0x3cbc0488eaf0b32276a048c1b51e5e317a042c091067e0d24172808500d6108420f83a50fae03fa048c09105ca01ac23f8421083e00bc1c783a5029e03c41bf8411067a0cd407980970fae228c4e440f180d60e941d0809105ca021420f840901e2075407fcbad01fd07560ea806b05ca11fc237841f0fce3d5c2c541d58812038403583a50742024400e82e5010a108420f802f01f203fc3bc84f50fd207546cf862905d629bc17486191c5e38b43eb41d580d60214172801d07420e9401880ff0ef200bc07c841f09ea1fa42108621045503c607880ff93b2021c53340f3803a00bc93c40f18ef2007420f802f01e615f407c84f4812f0e941d0833d06de22dc9e28d9e8123101c161806b009603fc3bc8db503aa0bec17a838f01222a04551826715b10246048806b013a207404b806b03aa0bec17a838f06cd024603581d505f60bd41c780f101210756078809d03aa0d34144882110362d1a144cea31685075607882c3009601ac07f87791b6a02745a78b791066025c5c040ff81e20b0c025809d010a01ac58a80ff163a20844198b27164207263b78db481e30b0c025801d05ca02140358421083e00bc0e480f104b62c9c4ec878f195a0e84080840503a9096e03581d9883e16720e4c06b083e167407fc06b05f60bd41c780851582299c1338a8a81e31fb4161804b013a0074172808500d611fc210841f005e03c41d0838f074a10140a781d90fae07243aa91b913b203fc45141c9883e07220ecc81b0fda1e344f4808719f907265d68e6082a32d6403540f1810a01ac20f8dec81df03c406ec779083e161c27a408580d60e8412d84dd00d611fc00e802f05ca495c08080ef010a054406e91671145037642d89cf01ba266c1b8850f139a0e3c1d283f082a30214077801d09ba00bc172810100d6216c1ee8066810b054412d80ef003a0214126841f004a1074039812b240614245958b4682a301ac077885b003a1374172825b24ae0214126847f083e009423b841d00e6076409585090b7a280a077c01d09ba00bc172810104b6495c0a8806b004a27940778b430392159c1448fb91b063e047148e2b015a318c205862f1dc90b961d3806a8513216c42b8b430a4a2dc212dc06b074e01ac1d0801d09ba00bc080806b10ba0544042824d08fe00c41c783a5029e088c12d828903ca0b9445182a105d3108420f8e191c361f5a172c08502a20a241b889e513a22724287826713990a26126869a84b70934018801d0446108408487770c521a9c559820114ed07563eb88a28167108420f80b30d121e4405787772385063629589bd0a26536c59c4151869a021417286fd0096093403581511b6a1ddc3444151869a021437e824d02a202be210841d015e18da0a8c6fd01650216240842108ee10741d58811010a0ba40a8818d05e213920c6ce7f06de01ac23f8025005e10441d3838f029e075411d91fb1f5e4f0c0cb818d0f7a02ba0eac4770902108420e84e482a32044035828904b60d7417b8375079e0e74408835d05ee11dc012829923021e54035828902a20e9467e415185923cc40a8838f012a021c1338a0103aa274217bc79500d60a2417b82f119fa0e3c1e78267159e206c56c43cf99f62a621aec06b09ba0f3c17b82f1084a0e3c209878d06ba2a72209c2f705e20b0c0258412873b10bc1ce8b78885f1b2c3688b66884b476c53d441388fe108400e841f005e0e8420283a70fae04040a788a3139a0fc64e8826713910f3e1ba806b074a0e3c1a6836786ce2a721a6c09700d50ba60358085252a0bf4210841d23960b3c1d5881109ba107c01283cf1b6a0d346c6876507ee08ec8fd8faf27860ba40cb81d9286d0d3603583ab010a0bf41b788110062007420983f107420e941a6822b04c9104e353872c87e30eac042881105fa0b3c03588b70e590f3e035877b0eee1cec94a82fd084210748e582cf006200741d288b70456367c1e5cd9314e102161d5806b0842107c0428a510f1e1ebc1e78a3f07e20b3c3ac876f07950fc651f806b149220cc6cc43cf80d6021452883d7075620443c78421003a107c012807303ca03cc30182c3079b012c3eb4085875601ac6d883ab102201ac1e78a3f079a29343f6808503ca14ac4ce408580d60074012802f07ba01cc042838f198e0f540878d8a87bb0b3c070806b004a11dc8c082f50bd622dc07243cd81c20414ad183cd14850f3e40e8d98879b108c51a43cb8a4a29321e1c24b0fa10eae1bf809c875351546fd80ad1d190dfe20e842100d6216c42280af0c6e215c1b683698eee1f7c31042ef8a322b7a10dd0b70c62431a0e5c0832161050e19881c713d103d60728f3081e707948a840d980764dda059ccbd148a2d9c3318b68815f120400e802b004a11dc017841d17d22f9c37840a7814e29241718aec814f0b941738a3280d7391c079848108ee02cc053823b015e01ac0a182ef07a603d410d836901b2212c0e543698842107411ac369239608d21b4c421083a2dc41b2d1cb06c903d605382ef07a6050c07a8685015e08ec05980f30902108423b841d07520eac1b4837f16e218848c88c590e761d0c58e957b1dfe14ac08889b486ff120423b841d0e2a1c4c37f8c59218d0da61d4806b0842107489988510d0a10848c8837f0d220da4538437f96862dc42928b1c85df03d4057806b014e)))) (q (q (ReplayFast.packedGroup 6 0x2bc1ca8ad2815f0f143d587f1132a473c1d68142812f00c4035884310aa216404b80af16d1025e018806b1086216404b80af16cd025e03584210caa198c1b48dbc812301ac0188859010a2bb442a8af10cc619246e24031810a01ac04b8091013a00c442980dd15e100c60358031012202743e787d901b60214210841f281a092c3ac40dd810a025c048809d00d600c43e787d915c6108420f82cf0eb21e4c1774091810a00c40358421083e03c476980db012e0214576809116323b1206dc0310fd201aa04bc0db010a03c4018806b0842107c04b83e70799025e04b80db010a03c4018806b0842107c3eb803102f6394204bc0db10220214035809701ba0b3c728968902110376035803108fe11bc2c58779010a036c408801d004a36d404888d9252a1b4c03940db806201ac3f0809c812f071c0e789de8063395c04b8031003a009420e80db29ea0b3c0358db5010a10840128477083a0be417992952396460446c809d0e52188412f83cb083a3a6c78f809a81b70374042806b0ef21dbc172806b0ef61dbc3bc80dd01b62aa42928ab481b703740e7806b0ede1de43ad809700620b0c07780df05f2036c04e883701d629ea06fc355147227144cf80df184103be035839b00d61dbc3bb80dd012e00c40778a2d15962b4c17c82f3106e29746068a8281df0374035876f0ef203bc5268525147103be1aa83bf01ba073c01882c307d223fc90a806b0ede1ddc39d8097059e108420f82f90fa2027441b89631b2e29ea06ec097010a01ac57180dd039a071c4ef80ef00d603fc429915681bb025c018806b01e62ab406e87790ede03fe1448b4681bb02145718355059e0b0c0358db5169e0f141f488ff242a03fc06e809d11b24a540828a3f167a081460740ff8d5e1a9c5358d97167903ce04b82cf00620214035877b1b6a03fc39480f281ff025c167806b0ef636d4042803101ba03ce04e897511b10376210841d0e4e214c3108637168e2cf43218b3e812f00c4161808500d6108420f804b01220274a0687d08123021403582eb03920422018c08501e60274018940d00d6108420f87df078500c6079809d01fe02440358421083e0b3c429884102a2075401882f1012e29ec0bb87df0fa203742b28e911c3e139c5904097812e2d641ab409781de025a178c1b700d60e6c17882dd05a629ec5408a5d14aa1eac11d836107da0ccc47d86c129ed0bc61e283bf15b100c60358091075a03cc0ea809d00d6214c1678031003a088c04e8421083e1f7c3e88d9f0f2234d20eac06b075e02420a8c06b01220ebc079809d00d6108406d9207010a2984079809d012201ac018801d075a1f7c1158d9e81e70244042806b0062007440880f311b21ebc1d68109059e0ebc8f98db5045607540a88a6083ab01ac04288d902120b3c6da81d5106e054453d41d580d629ac0a8c7e51b3d04265278ae315e220cc57640f390220244042806b090211bc3b780f3252a384c17587af23fa1faa079c06b012203cc17b83af021103ce035876f102202140fd8db505d604140794109810a390c51940f380d61dbc04280f1102203fc048801d004a042457180f300e5042640880e10cbe0bec0fd8177075e0eb445b80dd0212367c83e8f8709ce299a07fc15101fe01ac40881d5010a0b3c6da82f111b10bee082929513610bde16982e31be228a2178c06b252a0e5a0eac08500d607546da82eb86b6197c57141d583f631347288ebd07ce179a07fc0ff012202140358421083e02743ef81d5281a0f0a0eac06b0dfa0b3c42982eb03a90ba616e82e714ed03fe0a88091010a01ac3ca80ff013a0ba47288db510de1bf40eac1530f7e108420f87df0fa2392c7278e5b04fa00eca6e40ff8f2a021403588d903aa36d4419883701fd0ba60358091010a07340778795012d0546035876f02a20ba4175c08515e2073c5a342e982a201ac3bc876f010a025c0e6415180d61dbc3bc80db02a20a261ab8097993a536c04b4151810a027446c806b15e22d1c51d93e3153a0b4c2ef903c81b71f6c03540978a4a2caa048c097010a02440e681f11ca201ac2f58421083e1f4204bc085012207340f88e5100d611fc210841f005e027407880db15c6277c04b81d51b6a1d6432f87b3252a053c51f88b905c62a6a04bc06b0ef21dbc3bd809681b70274042809103e20734035801d005e036c0a880fb05d21dbc3bd828911b10ba6412808501e239440358db505d627bc59389ff05d10bae240846f0842107c23b83111b6a1d648f088a313dd036e042809103e207340358b59134e275400e802f01f62b742b380db1f010ba62b38f808123021403580910ef21f6c3b7877b013a236404b828905cb2b742928af0851300740178101147620dc9f18b2113d22ad454e856701be0b4c7cf4097810a23640358ae313be2c545a38aad038e0d8441a830f1686237c9f188fd151e0b4c8f1409180d6024404b809d22ae07560428ae300d623645a38db5106a0b3c5a1409780d6108420f87df04961f443c8878d167e2d1c3218621167902460358421083e025c04880f3810a01ac04e80f311b22bc46da883301ff0b3c57640f3a2ae01aa04bc06b012e02748ab808500d628ec3d288d881e31e343c788d8812f01ac210841f01231f7c12587d11b6a11fc23b8af3010a17ac0f683a903220d241a78793190a) (q (ReplayFast.packedGroup 6 0x16fa263c7d70eb20d441c183b8898b097c2064489865205dc5cd441d851e1072240c12d280d11fe02a835e88cf58443a2846688ef05dc5db8329025a56c2237c8f117dd119eb0884c105f64cd43a495e10abd10be0968ba6884b1fa45ea442389423b62210c4eb26e9107e49893f50aba55da20ecb2d02fa0ca4b1f44138fd205f414a832907e30ee41dd83d1070d0fb614a957887d719f439186f087d30a541e043dd8e4a097caa5436989421c8c1b443cf865205dc5cd80fd005a1374ad28bb686e71a041b943cd8cfe4ec2059c0b317cd0f2e157835122863b221e2d3f127790f0e2fb85aa87831c8ca3b43bfa28646ea1d7c01b1e390eae20287d2874b0a4ca0f439da32e21c21cdc4df1e55066e0cd95d6873319dc0ea424b8c62092a1cbc0cf2af50e5600a94f486ff10140ae41c9839205742f1840904dd0dd6238846d100a067c2e2436d897a0db21b9c55704850dc625f87ac848b0a5494140578046015c122822286db155c341824286d319f497a43678a8e1ce21b2c10d00e50d862a684bf04850d7678b801b20ed0d6e79e801b21610d6602a820286af55fc1a8812f2bc90d3e668841107aa2af21a6c4bd1b364574121434988aa4bca19ec03b040901f603e8335003602b4783433580fa02e481c43338e4a0cca048c675089e1c1c24984a30c2a02440eac28d03a9092e027824a86670a4c3ea93d6803b0074640431b803a1a92188c01d0d150c3e00e968e823b007408e410d803a043211cc01d04710bee00e8c9485ef00748ad4237803a08da179c01d1ee50bc600e936485df00747ee42e5803a4c5212dc01d1439090600e82408493007427b421f803a087a121c01d0911086600e82188067007401942358cee45dc8e981d4826f1ff42fd407d826e08d403e8242846b1a1406d4143892258c209bc2e5026e09248274137826e090c172413785ca0a4c2518c4d088e02b400d8df302861c9409b8f0104be471418181c300ae39ea09bc0ad09265604486892f026e1c7465d82019712093407b41378e4a19f4a778f0b099a41c42f18f0d197612f409b414385ca02b400d82931e2208d47858143224a097c12d41438fd212843838631015a00ec22384930c2e560491e83730cd6243c00385c7049a226c5c481430a9a3014643858902a605f410084dd01ce019a11ac447015a006c7888707007608d2176c5e520d90b9606d801d092631342f58c1d03b202e403f8055045212843f482e50cfa13047b98c9501423a4c81f854f0aa2154c0c081af1172044417691271ef6116c36142ed84f20a0435e949720490b960ec84470172124c82186310e0e0b9481286172b020dcc488890910f22454334851926510b9605c90430bd6307402a8493189a0a54022845b0b2e0dac03b903f04b20b92175c28112010ba64df82b485cb4dc49d0429f88b63cca144c0cf292d096e73d844700920054291860f122e242c15a424b854a19ec61e424980363952121c01b241108feac095ef121219347d1423589460812114c0b904131f2481e420589be572487941d9817240da0eac4910e2644f201ac6150069073e1528664839b15140d941c9888e486a008c01108ce234c10441c789ce15c20dfc041118906ce26f85dd0379063626c949682a3069468584bf0b82401a0a1cf0d0bae3c4a09bd1710ffa3162084c1f5050619dc46b9176820b06040d292cf117103fe11f919a81e7135426b93470c7103c685780e51e5903be07790ad09c63e7a077c4df09c23e62075c453099903862bf857d0775037e25087e90fe503762a9885e81b7036c06e80b9015641240728f0881bb036c81d8809206d036e05480b7016a3ca479790aa816700741218249006502be00e83e12d1d029e01b82a10119027627d85a4812f127c262409192b6257c2e18915127624cc994927b0a321332042ccdf19ba191c628406b881221c2018c01b215100be3b38741287a1f12015c2c72402365a012d1df231e04da00ec031005601acad1801d004a46e403a402b812e021404880e1013a568c017802b0452207c0538b20805701ac05789f5005500be017806a815f025cad1809101c201ac0578b21014e00be3bb802e815f025c0428091013a207c057818d164d02be04b95a300560b3c048803100d61ebc89c93e306b236d49ef91f3015e025c04880e1083a06cc05980952c1902ce04b8091037e0382057cafb0a262bf2053cb0908462d72042c08500d6029c3bc8add012203843bb829e814f568c042802f15ce0244070803100d62b6c21181d915b900be015806b0842481a015c08501b62bb403580af01b62dc40598091013a021400e802b004a00bc20e881f16f236d419a834100962f9c16180a705d235dc1b640b3884210743a1877706ca02ca06dc0af01220274042806b0842107438f8cf1009636d40598777046902be0488c9a812f096c01840918122025c018806b10b210741e080910c92025a048c097012200c4035884310aa21644088b7117020b9c36383c5015e2ad406d8ad30f5653e44b640db812200c40358855015e210c5c0809710b22dc436382e708ee120431686f107321ecc1898ab506aa0f14408848108de108420f8a7b07d623fc47d92152472365c3f88b5d0e6e1ddc18d875903fe3a741768628815f00c4035884310aa2e0404b885916e21b1c04882e71022) (ReplayFast.packedGroup 6 0xa4c39282691bb2126405f8043000502fe0a0831b04d2376422584992b02244c446806701520dd482e40038896560448489150b26244446086170082013c20b81f5050203dc11f88730ae6458432880bf02a60c64679800329b203e21bac281237d0c6e0a0842d060b02dc03e426b8a2215aa134cf1b015240aa0e4c2af07f60c120a0c1c907d6050403f84c1239a006caf1933505de2decb0881810e8a3aa47618e411d1a0e1c24c827d224e389c096832902ee122414a84130a3a0ee4284831a82830fac0e4867d0282128445283a917b637e424c803b04d2112c14a92bd07da1fa40bd8df51e9a187430f86a31ea649d44878591127a13742908cda84d307240a088a517b600ec24c83eb08960a5495e87e902f61a8c48489150b8105061f581c907ba2f6c24c81411e523d2c22582690b0e3b8a134c12d174e147413e8ef50c1e179a0a0c1c907ba2f6c01d84991bf20ea41f58417009e02ac860844b0a2609bc135852d025a12241e78ba70a3a02fc48489131fea183c009914102be15140a0826901b109ae1f580ab0896013c257803b082e059c97895091212450448a941709f208e486183751fea1514061826b23790dd60e48045085a0dd211cc5cd0a7e08e2289c3eb03920f745ed80ab0896430424c8bdd088e14b486181670a250dd617b8a6d06ea0084066862087d7072434284cf0aba130400d93352c2211343c8878f07d618dc05c84931d063a541378c65007624b448582950fd205ec351463789821a14267961116f6060499a801b01723a0c74a8ae51d2115760e480b9015a124c226855d114a2f6c01d8295257a1fa40bd8df51e5a1a8c1378629937e31922dfc3691bea183c13c80d88abb02e405681c9008a113424983dd1e562f6c2ae832917ba05dc096967701fa09bc77884dd0bc61eda2aec0b9015a3cac24984a32416157497890c9121a3cb4497897d0b7d1886abd94f48473139c01f81bc839308e431484c1085a578c99a805516f646040c082992c2e0724310907b1f1a421c7f3909704fa1264893462189822dec0c093352bc6181c143859f04a2188415085fc8b3f400c873859f1f55181e8558ff521863e7424c86d4839310b411c86292c2e13045bd8181266a578c047844f0c0e02e41ae8f871fc641fc2498e7917960724061854b224e04f483e827911521fa40bd890d0d45181e05c842d0472585c34284cf047213045bd8181266a578c31480a3239a10b4317848d0c0e18d6246861705022f2c06c46079c3e03dc8a186068c5f3e647f890af09261b52314c01b0471188e202829322e21f7c9a793632a550b063758ef484730b0411c8725085a19f4a7783a502ee0abc09680430586012c22d90a315223aac07d4607849a501a2a4c73b1c650c461888350859749fc0678032858308e4161804b0e4a0b041499147049a0b2c251844f0e4a0a4c8a38263074a101433e94ef0586124c73c854906ba3b746fb83af02ba0f2c777454989261c941499147049a19f4a7780f70a910f2e0b683ca8a93124c7708f39050246fc4458885118224b49da84cd0c1e45c47a042cb9e6e181c78d42c184720b0c02587250cfa53bc1498405074a451c1268263059605b41e5873b0e8e0b046cd43cb85560f2a165c2cb015a0a8431042cb809e02b43108b9f0a923f9c84382cb2129152620b8b9f0c4615248014623889603da310cf8d1f56181e225858c8bfb112c2b9c6170a4b126406c44e5881217e2223c7230fbe2f3a11cc4e517b614945ed8447091a37e41d480ad017200ec78a921f1212245411c8ef10ae63cac0e6c15f039916fe13784cd8bc61c742664573885a4af4796845b10ea26ba292c4e5088e123405680b91dbe3c5490f8913121a223449785250ae63caa292d2bd1e5a31941378df5078609e405344e597b6139424c8df90752149411c85bf1e523c6c7a58ef50896185c14385e782be03622dfc239015641ec86085bf1fe908e60bb812d008602040648aaf11c24ae411c82648b7f112c30b815f0b6f0a0406c45258a4a3ca478d8f4b1dc6112c82c45258a5a02ac83d90c10c2e1652272c42d02f616dc29292bd02f62f6c391842d08b653542df842309ba115c24c9489121224542e084e51e51170602780ab06c6430a2dfc5bf2c8e14842288c008b7f02ac2968ff52186114464b4525894210b433e91a90fd205ec13c86b50a4a16de096845b135e01ec851805911c20992292c60f17b616dc29284228b6f126422580d9054214b4b23459d852a4e5a2ccc49d0a8a057ca154595850248722c5c81f185d161e13e95088b0714cc0e1457f8942154c17d4573888e5a4a2b6c0b504fa417c8938f7e8ad7260c92e80bb00f9159e4f38f9f179202322aec0b91de23cac0e4920a8a8f09348b945359f72403c893910882d70114096898f02d6496c0c98cc48393123422381c88a67010cb22451181561442298c0ab218649247fa452d81563e72294c4e71dc513b62f084ec8a4f20cc5f945258efa223c27945218f323d4a28fce271c4a1d6228ec295091200b46544519a18614563758ff486db067c4bd434d86da0d32289cb372459143e5d982d71ac640a46b24509819603242af44f78102032401944f58dea2d4415b44c989923292276c4df037913967c98f1a89971364069401d85f6007462b44c9868a466c5a841fd83fa))) (q (ReplayFast.packedGroup 6 0x57c2cf808d111205dc8b5930906ad076600d903b2182578c7fa83692155073605780670036000c85b81cd03b202bc001909100ce07d425082fb0a7a15fc806801b216e0a1c2608b7b0302437424c93af12fe11149f58fb4839b02bc001909100ce006c85b8287007243f40e681d9816a41520e6c49d1d763ae426095e3266a2dec997900d293e06040af897f011a3ed444181772282566c47040d980fe15fca93805509820762057c00300ce02bc05c8685099e006c83c80d920ee11540e692730036397c02a84c100fe07668e68b7b265e09a48c041cd803641dc01d8fe3039a41f206cc01b2bc649ca057c0b700ce006c03f81d9015e4cd41798228815f02e40ec806701b202bc2498055003613042298335207e082430b958112222434460892f18ca32ec6fa85bf01423a4c13c82a1035e2f8caf98f7a866b549c34284cf00aa130403f91cd16f64cbc8c0826908a600e424986172b020cd448889131182223420c84f684d335ac2a8829b070e09a227bc01b13ce159c5f1824d2a19106601c849302be4d1219ac4932b02244446086170072006c14093b50c6a0934a868f6a83b3019c00d8335266a076219ac0b90832019c06c9527015e1a1426780550036130403f918101423a4c81b8c1b215a065c19a441981b202bc03380b90d0a133c01c84932a4e015400d84c10146028474990371fe2450c0c0815f050218bc046950d0086220c84f81772282566c07c43359ad615442a783870a0e09a66b5854f094219f45d2844305ca49c49fe86b50efe100497140d980ce006c06c80b706690366057806700060a0406c848d017209a2155c44527d509a62608b7b03024cd400d90bb1fe6449cb0b8f9a81b3006c05c90a8815f02dc033857f2bc6006c0ec801b0451019e057806701b2229420b40af855602bc03380d904d21064276c165040110660548f4a882f144492e89828783115c27642ab80ce03646ec8f36815f0364033905d20920aac8158f090cfa144439280af11720da60af820185020722057d02b2092185c82e8e511ca612e402d8081050248747bf804302e2032419d88e10c16110c37886f516c602ba033c0d900ce02b405b80b9114a3c0a033c0b704020da424680ad0d0a133c06c8df31e023c2c020845506921f242ee84df12261c943db888d11721564149828101ee07248df824d02a6019c1818ed522fe160a100c369015a036405b848d1e023c2c786804106921154252890d125e02e42668983040216121b4c0ad01b20cba19dc04309ed0c6e5c4919710d10c1600181408557036400183051e8602a482a426b88a606ca132c0ab1e3508fe7a5921d1dc5036620c823f00b60364452836917b609944528c750972126430b826b1ea6148479484570e3e0944449958084d702ac30b8499257a016c1378ff521861e6422b84b30ba6152c0c3958113c224444848f9d10f2248c2d384f9088618b42a3866c84cb142478d4263807612640468887121a24147c681c988ae15ca06cc419047e07247038f1b1e963cdc1e08b9f08ae185c794828701b254240af8ee3082e3bd20e4c419047e144c24c826b0392142422b80ab2b0207ec13790c11226177c26f888d0f6e3fd420b83751f39072611f84190a2609ac25c867d05861c9414983a5228e012c6cd81c90556098c4c3914304ca0cec18d426b893212e433e8723088e366c135803b08ae02ac0fd90c12186137c29f85c9037a1edc0b38ff50a3b105c7ce426b9c9209aa289c419047e421c2898bdb21da1e6487285df1d4e3aa43928293074a451c0e482ab2316261c8a18281067617e4671451388323a9c7548bdb04d71c8c149914704d607244c34509815641ea20cc23f00b6106405692bd114a0da424983cb17b600ec05c842d88aa3c54796939b06910da63f4817b257a31d41b487230bee10245c9886d10e2189c64487ff174a04ec0f544198d0a133c11f80ad0782106211cc167047110662498bdb01720e6c78a8f2b08aa185c2ee87b71de2105c2ca8ede882f05b4021812d24b659dc4c780c9266e064c0c783231d56548c1f5c06506a10f3e22289ae87971c8463043c1847e12e433e87251b360a4c1d2914703920aac13189872286099419d8725052607248a3826b06350cee25c867d1b3606e40cc85030c661bb403185c5004e11c4a9487e506990c6e8c584050bf25a140f784ef027625da135c725052607248a383c10c463b5cb0f94ec847f000c0a087250cfa53bc001823f017f02fc75d423f8006116c11f909121fa437414084572a1215cc7da815f020e403211fc7250526451c126823f015a124c79a845901ed099620283ca847f02b478c4203a33611f20a0c14123ce42da0a0c0b9083102fe0568e048163366c3b040038162000c2608141085a011400d82ef00aa17ac05f40b18006130402a80a103023a4c058831b014601fc0a085eb040615fc17981af06760d0c1328533047e02d4303907a847f40ec82488b9093215b2101c203016a41ec86090ab050205942fe4203a056417481d8bb5209102fe22d82028163006c001c141085a000c18d826b0e4a0a4412f83030612015c72980a91c11015e12f804500ae39ea001c141085a02c4001826a81630504216807d016215ac001c8a502820c6c13480031e963c2424e81651e6e112c30b85b6800710b40a0831b04d6) (q (ReplayFast.packedGroup 6 0x11c423a861f0972151c14a81f90cfa074410e821f0766044c06580c70443525c1c1957a83a312e402d8547008a01dc0398509029604cc1a881f71659052e28194708233019c062810d008a016c52d86b10c3e12e42a3829503f20ce419b8261298a0c8493483b30776044c17681712ba5044e1dd83b309de04640bf922b28fa46da086c04500b6296c23884750972151c22383dd06da173c8be8803292e13fc03285bd228608840cc957b06a210041bd40c5818a043427285fa821b019c30f85bf0f4219f425c86a9018a253c022805b14b61ac423884750a8e190c086841110ce0fac3fc802d03ee084ca4b83510a02136c29984ee821b190c2df867d09721aa4062894f00ce011402d8a5b0c3e151c14a801b04be04341948327165a47b41a882ed025213b45d381ac821b019c2df80c5080e280c00d86430c3e1e84022805b14b611c423a84b90a8e07e4277864507460434099802d0226182c0a588a303a1191691180668c87019c30f85bf0f4219f425c86a9018a253c022805b14b611d42a382950b8229f410f957b13e2031cacb45c1825600f48f691428b7f0314033805b008a098493442e79b9617046e640c580ce011402d8a5b0d621aa423884750c3e12e42a386450f4203142fc85fb10d22f741f587f90ffe13bc01681f7292e4d541a840c580ce187c32287a1008a016c52d86b10d5211d425c8547052a19f443885bf05ce097c10e8259043e0ecc1dd8145131a05fc37b80c705660312173c0670c3e19143d086a90d6221c4501859f052a192c137864704de0b9c321464b80ce1aa49e345bf80ce187c32287a10d521ac44388a030b3e11d402d84b90cfa0f741378649043e27c421e844300e216fc0f74649852a191c17082e71969191602d80670c8a50d42fd464580ce1ac402286a90c3e191430388708c8f354c67082d7191919160338645052a1ac419083b304c20cdc35484b900b6151c022867d131a45f4289837b0a5a04bc08c89848c8b019c35491c48c87355463686631aa519061c985568b8b19f46cd86b70fca1dd22ddc2d704dd15561ef88050b89036625c84ff0aaa16f494785bb003e036200ed527003918de2aa8c5486230dbc2ce42218642085411083108b9f1aa423884b90cfa2fa491586f72502483a052c605014907660ec85cf20c917be2ed85cd20b9005e00b802918d62ada2f2c5ef0bca175c83345278a4e18da31fce130611149e2938c2b106e2fc2293c8390a4d18e687285cd21cd18de60c8c17106a2fba31ac56b21d918ce6c086551afd18be55788ba8c0b35041508f768a1f2ecc2ae86050bc6143c16b90231052359a2f1c62f0b9a178c861462fa196175c86043eb8ff21ffca4b93510066033c26b83ea8c47280c2cf46219b9e373440c8d528c1705fc1c6961c8c0f322402d919700e5063625c805b0a8e01146988033031a4d1a265c2f109964d1a03cc4b900b6151c022807916fe084c08e957a8bfb011463745e785aa105a09bc871026e21a207bc4b900b6151c0408d3101ed1766280811e8b83204c6e740f7810203da15ec07115de0af216ac4b901423a4c16a424980b612e43708249088516fe1ef91868b6f178c2eb80ad1ea9169e25c83df2ab5167e5b7859f1ba220d46ab459f905e20b44138d548b2b20544168d588b2712e42a382cf03ce15fc1c485570eb1161e6348c6d191e022c648458380b612e4370917b088515fe25c84ff0aaa110c37085c4827f445480b8f53027e443a017caab005e2d222b6c03b2a3515ae24c90170f6e443a0d9c0ad017200ec0d98f2a8acf016c8b945578aae569a06cc4b90dc203622aecbc52046374440c8d548ab3261420b45478f262e5229ace93082d0b5616784b925fe028c371932085a70b4c17082dd0592340a169c2d519560b4c65b42d585ce0b54653452d9f16584220bcc1d082d04ee96e813b0b722fa2289cbe9056e1bda10bc211042e00cc23a86b88a23062437b450989720f7c402833487bf0f8c1ef86f68a0f4fb40a544f785221c9418444edaa46047a20cc7fd0bea21ba1b4ce97232a372c40f8d52866b12e437884370b890c9e0238021005a031c12b8223064e0d440e19290864b0d445b191688317357c1928de90316209c6b242298e4a0abc11442eda8de485c8e342698192011c880810084534eac1eb830083b3176417641cd8fca1d6207bd3ed268d03662dc8442815f13e42d2406781b202d403380af003641ec14080d900ce07342bf80af00363fd40ab907b039203da0e6c0d9016a03dc06c80af00ce006c83d84ed218103de06c80b5015e019c00d90aa81b307340578067003603dc2bf81d901b240ac81d827d093209441b4801b20760a8413440d9839a019c03f82f30afe02bc00d84c116f603640c0945b1cba38f46968ec1224e38920ecc0f7039a019c05790491d4e036207bc0af00ce006c07b902b20f64254af19335093a3f9c84b827d210e057c01d833481ef0734057806703b208a424c828701ee41741288617243a0da67bf804303ea57bc22286e481ef1304af18b7b030203da19ac08d2cde222207bd335050e03dc29a82ab85563e4a07bc251066a4fac22280f6866b0a1c30b921d1ede057c134c1f5283108a603380af039a076414390490072549c02a84c12bc64cd48e68b7b0146460487381811d4e400c5cf90e50532) (ReplayFast.packedGroup 6 0x9ba017c46f18b62f24905401d80ce005c14a81030b3a0114a9e805f0972016c2a38471003a05b4317401d80ce005c1f485f9052a089425c867d003a00bc35683ad07be07b2017c01d0916019c00b8245008a0fa450185f9052a08944ba84b900b6151c29683dd036e1a1435b8065131a1b841f094b50886111427c8085005e04845ed8c5b1272482a032ca030bf225d40db850f04de18146c283930b0e0b641718cb4803b019c14a8017003900be277802f2ae203bc6d28da3011634da017cd551a9e14ac5c7401d80b6019c02284b90a8e017ca9e8d1c802f12e402d854700ce011414a81f90c3e01947f780f7005e01e48be8603002e097c03380c5003a105a00bc2950cfa589431b928f0052088c59688a3002e0e7c27789d680f300bc0338065052a3fbc03c80c704be09840868410818f00bc03c80c707ea04361ea955b082d03660ec85e50bde429482f40c780ce0a5402280651fde01e4017805b018e49a420840c780ce0a540328fef008a5894501861f00f21d7c01785ff03f203dc25c805b0a8e19f4392801b07fe0ccca2e81ad0f7a0e9c5f4832511462efc60b8663183101e6033829500ca00bc03c825f043a084c06380d9031a01fc20b40d98faa0e0c1d940c780ce0a5412f82131fde17fc25c867d1406031c3ea86a7259a14440c640c780ce0a547f78e130426087412f83b3131a04dc5628ae114d20b7413740c585de37e203cc067052a01947f7802f097219f48be80790452031435385a7082d031625c8067052a01940178fef03f2187c02280f722fa01e41148347140617fc02d93d7021a092428780c503a20eca062c4b900ce0a5411480651fde09bc501802f0bfe046203cc06703f2187c02280f700f20a54b1284b900b6151c33e80c50faa1a9c966949717d21bdc1a880cf070e0c24289818905f60bc426883b1242e05fa062c06703f2187c02280f700f20a547f78a030bfe016ca2e80c7021a0ca410a836480f3011414a833706420dec063812f0faa0e1c0bf83b0805f019c0fc861f008a019407b82951fde1a1403c91f9005e03641fb80c50226133c2ea945b1d7a38f476784570bbe3262089c4b900b6151c33e85c10c6e55ec9478199004e018a062c3f70189036603383dd052a07e430f804501ee183c25c805b0a8e1a1406c811303ae0c4c3ab8751099e012c2ea8ebd1df6310c28f41d784b2011425c805b0a8e14b433e8637251e009c0eb87d50d4e525c27f8555077e16cc28941d78cfa12e402d85470c6e4a3c013821d052a4f5c1dd83b303c2075c031857f0441044e14a8fef0cfa589431b928f004e00a41118b2d09de4da4a4b87d50aae200c1c98ac504de18144e189c705ae274a06cc067052a07e430f804501ee12e402d85470cfa005c10e825902260b3c35380d90c6e0ecca4b836d236e1b342818f648227019c02284b900b6151c0fc861f01ee0a5400b821304b214b41ee8fef0cfa1aec3ea818d090a2bac1b6826f056e0b4a00bc2951fde19f4b128637251e00a41118b2d09de044c35380d9002e525c30285570726275a089c6bb15d60eb430289d6805f019c14a80651fde187c03c91f9005e17e403384b907ba011402d85470a5a0fdc0ff86a7052a3fbc0898a0305be1b9c1248a690dbe0b2454642df80ce0a547f78a030426087425c805b0a8e0fdc1ee80450a5a07fc16785c10d4e19f416f83b923f605dc37d807509de10dc4bb42df83f2187c02280f7052a3fbc1c681370bfa2d245a28b4d13ba204c30241ff852a19f435d92cd0a25044e1fb8067018b011425c805b0a8e0a54b1285c100e500be033829500ca3fbc2fc8067008a12e402d85470a5a0f7414a80651fde19f401786bb018a1f5419f880b0a2500be033829500ca3fbc501861f00f247e40ff86850d4e044c10e8213076626342ae813715c22d245a687a7005d04de9a387bb0319044e3538067052a01947f78a030c3e01e48fc83dd03f2011407b805b021a09242ae826f02260d1c09b81d18652132a09bca03076604661ec8c5a82270f7414a8fef04de011425c805b0a8e14b40fc861f01ee031c19484cb06960adc62d410d94d22b8451e80170b75031e14a8223076600a41c387bb268d0316033829500ca3fbc501861f097201e48fc83dd00b6151c33e86bb0faa525c0628213031a2d045348ae115d60b7c13740c580ca19f403382950d761f543df8fef1406187c25c807923f2011402d85470a5a0f7430780c515d60da49a3818d27aa263426884d5042a0f8477d83b1087a054c2228bdb05a612642bb80ef21820f2c6d040c58c9209ba03cd17d01950196033861f0972016c2a380450cfa11d423886a90d62296c06280c700ca1da430187fd17d204343d08137129e101c3a58079066a4dc4907410d818a031c033847508e21aa4358804500b6296c03286030c3e100c303813680cb187c25c805b0a8e011414a81f90cfa01944a785c103ba01d40398335043e55ec401828880cb12e402d8547008a019410e821f07660eec0f081d700ea0cd42848397236d019625c805b0a8e011403b80730a12076c8a183350b5a0192065c26106421004098837a818f031435886a900ce187c25c867d021a04643d080c7129e032c50a8410819719f435480c500ce043408c804500b6296c238829504be0742063c067008a016c52d86b10d52))))) (q (q (q (ReplayFast.packedGroup 6 0x366cb08406d80da13dc03340ff8d0a000c00b82db00ae019c33e861d0c3e1a9c3588111097a0d3403f810f01fe1bd411d825f09e9043e33e86850006005c16d80570d4e1ac4033861d0c3e04441a6807f021e0502088c0170d0a000c16d80570d4e04443588141022719f426082fb09923162088c6850006005c16d80570d4e019c359920c821f005c342800305b64c9c02b410d80aa4cd489880f786221042079c07d20a9033e1a283d707a6080a063d27f29e90316022826104260b2cabd40a5808a01dc1b5927e80e325d422d918b1916384202bc067008a015c00b800300e20a7c045ce8501723aea042c045072901c602b806d802e0c1201ec04506960ce412c91ed007a4ae2034c45908ae437200ec4d70039019665c910480af005c033867d0e4a0a448d786b71b361874022825f061200ac37a8fd90c76489c111834b08b600f49a9402b80ce0a4400b8056804f1d7c31f401d823a143200bc0170fd2005c00e82f300fe1284033945d082e005c95e801d80ce011400b8c750d0a00740138343067e0d04267804b05de34c47608e3d1c0e06ac0da82b713ed009e00b87e9003a009c25c805b0a8e019c00b84a103f219f41f6861f24ea0bec20b402780ce12e402d8547002e00ac33e80651ad6009c02284a1052a0fb40bd83f70b22163c2e081dd091201cc4dc811f2af5019603380170972016c2a385510a9e525c33e83ec80c71744857402f84de32e464f402d8ba617a4861402b803a12e402d854700ce005c25081f90cfa0a541f687e91fde46a430f92751ad60bec20b84b922fa016c0bd9457077616444c68329043a4674562844304de1b8c015802d14460b1c513402d85ae0b34529402b94be28bc1628a84803b229400bc06703f212e433e8295008a016c2a3801707d254f400e802b0c0600b4188802f04be10441eb83d5129e019421f857f039900be14a867d044a091408183a1071213bc9f3855726d2447a016c06707d2180c02282952a7a12e402d854703f200b44028065005e1d6427f94be805f0a5419587e507660f6c21f402d80ce0fa4301802d04c2097c02282952a7a017c25c805b0a8e0d447358416805b019c02282952a7a12e402d81f90b3a0894122832b00e604cc94c850303fa052a015c01d00ce005c1f485ff01b200ac1888069005a097c20b402d87d20a541128245020625d41d08389073e4f9c0a7802e8057019c00e84b900b600ac016825f0a6900b60158337068e007400b805b00ce01141228c52805700ac033801707d2007406c85ff008a0a54a9e84b900b6151c0fc867d005a097c130957b00c610f4222807100da1f943ea92cd0eb2033c2ec9297010a4a3c26d86ad09ba13bc1b48ba7197618d2042c55b27960b540d6406d8bce1ada031c11b0ab100b60158067002e0fa400e80d90bfe011414a953d00be12e402d854703f21674112824502060d441958073021e044401683ad0a0e00be4518d84805b1adc39284168057019c14a801707d200a200ec067008a0a5400b953d00be0fa425c805b0a8e07e433e8477003a13bc01480cb005601b48a18351005e0664031802d019e08ac2e283a1073e164a036c4b9100a067c032875909fe59ca032c67d0faa0e0c2ab402f808a0a54a9e805f0972016c2a381f90cfa450c1a8819900c600b4067822b0eb2079c3ea8640805325d48c58224803b00a400e8067008a12e402d85470a5a005c8fd829508ee0fdc1f4918d00ce011425c805f2a7a13bc2fc805b0a8e450c4bb805b0972151c033805f008a54f48a1807509de280c2fc852d07ba19f421b86fb131a2f6c0178c7100d900a6033801707d217e4014402b86561f943c1402980ce07e425c805b0a8e005c00e802b08ee0fa450180288057011414a953d010205b4015832b04224fb411b838103260532015c16d008a0a54a9e822b07760ec401687e50702141c0c7957a8053021400e8067008a12e402d8295002e0fa40328605005208440158033022e10f40389596805734f41d689dc8053019c00b83e9052a019430283dd04de021400e80450972016c2a3852d036e54f402f81f90cfa08ac0f9802909de03140389143057a52d45bf83bd01e6122c01586ad014a116413e8f530a623f02015c06707d20a5435b83b30dc60df4045802a818b016c25c81ef00ea483c4bb843722f61bea052c6331af9022e22c827d027d0196042801d00ce005c1f4829500ca022c03881ef03e20eb4052408b8422016c02284b90cfa52d45bf81170066085c37085b480cb021400e8067008a12e402d85470a5a0f7414a81b7002e54f402f81f9045600a40628071228652d45bf82bd077a022c27c80f30d5a0da41f0802b17b60b4c2298064818b019c0228017052a08ac014802d010a007413084b900b6151c296953d07d207e40f784ef014a1f943ea8759018a1ab49a384d512ed031633e93cb07be04ec26d40a58d6e160c2ae408b8d6e1b842ae408580ce007400b83e9231501e668288171a0d00ae6be8d2b1a8e34241aa802b1981019679490c31fea3e7425986ce803b019c02284b900b6151c14a80172a7a017c00e83f71a3900be5c5968d199500760338017048a01141f48a030bf20a541138029044a25d419584b900b6151c29683dd2a7a07e433e801d0d721af407b934704921f541d6875909aa110c371802f014a) (ReplayFast.packedGroup 6 0x6ae86180ab1e9906660bf802703321fbc25881ab0e1a06b424d80cb8cf6032c13d41ad902202ac70380231e3506ae0cc817f004e42ac0d584a11022012c011907b0932105479484b10fde1fa40bd849b0502067433d93170a7a152c8ba88cb1fea078c4b494a1088a1b74af58a4121ad06ae013817f1022012c011907b2156126420a81990962430429f819d89362b220ccc17f004e000c22e418f815a3cb20bfc0b902fd06266e795ad1aa505fe001802702fe06240568f25092612843f4817b08a65484496890b056a52240c6c4dd0c1e5a020bfc02702fe02b405c8f2c82ff05fc013818d015a02e438584a502223caa0c6c003031302b405c8f3082ff2f6c013c003004e04fe40887e929de05ec14984052a561ed44ba818a819725c436c407988aa18a4067402790220b0c0258003080a0e94a888027027d00bea1391aa804f0a4c01391db228d009e0118003004e00bc06595ad0bf2000c062807881a70a1c132407985ce0aec03c40cb8bf2188a017c023004e463400186bf018a00bc2fc862080f316dc0a3849b1a46106c692402f818a0aec2db81470936348c4188078804f000c14984050d6e4d3c403818b0ee2009a011c0cb005e008c3f4802301a6032c00182bb23de280c2fc813f071e000c14a8c47018a34541338d3e821f02b479540d381a6476c08740d3808a1acc70991f512ea034a0a7ce9706d2053c41b88251bcd053e1b48e971ac220746ae40c587960312065c00305220114065920c829705b40a640cb87f6097c06596870605032e1fd840b0195051e88685cd222504fe50185f906d104ee7e3815f1ee904de615858b17e1047e25084830aa2153ca4b86b4805700ac61540d3a4c250d2065c25f028d0316382871f218d02962368d948047008c08f83a8804704dc14a86b70c3e008c8d4817b08e6121c99186f908b6032c1fb80c50149032e14a86b708b6000ca5983bb043a31e2011c02307ee0a5409b8045080249fc2e094c680470a5408f86b70c3e000c011879d043a09641d9938d03164d2409d4023852a04dc08f80450006255435b861f0c1e008c1a38337057647e4063813b03162a7c976880708ca0c7c1d9874f091605b410a80d3006601240a08bdb05a6482c22b803f085224244868915125e10d410d811b2171031e0bb812d2c71008e09b80450046032c0634023852a011435b861f23f2531401194f4826f04dc14a91af00b6151a09bc2950d6e187ca948003026e12848d4817b08e6019c232848726461a042c784d30df25a5415d813f08020fdc0ee8a5726a20e1c17883b8827f062c09dc2d304dd04de14a86b70c3e18748d78003026e121c991813f08020fdc9a8813b008a051e2e092b8827f047c00181370f6a0a5435b861f2646121c30e91af0f36280c2fc818b04de016c324813ba252255c10f4137852a1adc30e91af00061aec23a813708020fdc9a885c114fa44a410f87f52af504de08f82950d7611d435b861f0c3a46bc001879b140617e42cf826f00b6192489495b7043d047e14a84052419047624a81c68237123c26641198e12550a08bccb3083d044e00d847e8223114c19e40eb891a03aa082c19d02090436229820480cf35d4033401d80320072014d17d005103fe417859481ef12642b640cf891a0d22066c283046902fe25b81b881670bbcb0840b18c3a0f32045c495146102163608d7880db116412a406782fa17c2032c49717a5015e24e87b680571e54616401780de3ed2001c6850006005c16d80570fbe1a14001801705b6015c3f480650d0a000c00b82db00ae019c015807f01160214036810c810b019c3428003002e0b6c02b80650056022c05880b30d5a0214233836f069d02ce260867d129e366cb0880f6810b1abc04240b18d4e1ac4089408b898219f43928291056202c2015c003002e00ac0a0406d8cfa187430f86a70d620d32015c06d097a01943428003002e0b6c02b80670cfa1c941488d9b008a097c01583a10dea3f64111406d8006005c0a080650d0a000c00b82db00ae019c148825f00da02161d0822480db019c12f804505221c9403286850006005c16d8057019e4f541d082231fb211f405f802a80cb1a14001801705b6015c3f4806501fe1a14001801705b6015c033806d008a022c03f933500aa021489880b31cd617acabd40b3819a1abc356822502060bdc12283ad0166228c5e040cd915a3f6414a82268117000c00b806d028102168fa91db0b3901b607f801700ce1c94148825f04da08947ec8975115901960328003002e1a1416d87e900ad019608884c10d0a000c00b82db00ae019c33e80650bfe119cb0886ad1b350196088805500da019c13080450d0a000c00b82db00ae1f54042806500fe476c08b86ad05f6119c08c811b006613642af80cd028e2af404582b282371a14001801705b601540338045098219f47ec86fb014217acab5411789821a14001801705b6019c33e8d9b2c22036408c83688223000c00b8141010b01b412f806680db019c07f86850006005c16d805700da1abc042406d81fe1a14001801705b6015c033867d00da044408b4119a7aa0f8c1f08abc822f0a541f68245279608944e585ff075a097445185268223019c3428003002e0b6c02b859d23e9043e022897523ea519c1bc807280db1a14001801705b6019c33e806d0982)) (q (ReplayFast.packedGroup 6 0xf425084150006394c72887e9052653bca858067038e19cc34082811efe12648159497041a05d445c823d00363c22057c8110c01010640885ff01b2000c83187ef02fe00f6001870520c5009e05c8026805f236c121402b9b9e062440683e303823112013c00d000600ac01780410036009c05b84a50bae01f407584bb00c21fbc25285d700790106015800d003602dc81b403d925602bc8908923053218b44cb942f088500be015800d00061c2c01e402b805e003438e802b008202dc60e803b0fde128424985d7102202b4089829100f23c02089c00308ca3d72020c00d016e375a017c5d7001a204400185ff005e1fbc385817e805f0034001802f007b006c013402f801a00ae00180b71721009e05b9042801b009c017800d0056439c0cc84990006444c861870d082a3b0c76084a110221fa413e819b0082255401e909704f63f3c8ba853d2cae078a01ec295204246bc1fb803d022501068619113053a2614af481972b72111472290968057009c006818b005500b62f480ea805702e40068003027e00bc0138811215e43540cd802d02f61c2c253867b082a3a547fc87e90926204402080672a1a4fac13c8295088a462c075907f277600ac49681f5027223da020c1691f4100360178027001a01048848003222606444088137218609f4af08479260a052c7dd837d237e45149f9413782da064420293a8801b00bc013804121ce4424808949f2212125420a803b0006444c0af8137218609f433d808d1116220c468914111d645644aa800d2b9e50b209bc00322263b0c76083a503720a644929096808302e402084a7026e00bc0cc90cb022242ba020c02f004e000c0204137805e009c001870b0083006c86a402f9022051c3f784b1005e0104386813703ae07442508003093206b414a827d038d075e09b80270317204400195bd12ce5494068938d02de30e43f4842327b613cc3be87730f620e2c0c541d183a2105409b84a1008200bc0a3814f8e1a12c43f7881100060a7413e814f0196071c2a582951fcd074609b814700821c3401784b10fde009c75481d12b7a54941c281ad062e10920e8c02f2006051c020854b0e1a12c43f781ad052a09f453a814e835b421c0a6c29d019504de0a38041005e009c5cf8137082a06b40c8816d0e1a12c43f7881100060a7413e814f019614f429f9095029a0a549c68cf6835b10540ee814f8e1a12c433d829d029d04de5cf802f21ca18e40178027028e010429f809d813a4374386867b053a46145e3409d8976018438687ef03b101060e8802f004e051c0d681372156075c24c90b709421fbc40880030fd205ec04e853d0a9616447fa85a32a4a4e34020409da16e12c43f79185129a00b404e41d78976018425080030fd205ec0eb8ff50aa6549498594a12aba2904123844283af19ec3f484bb0076126420a84b10a964df40eb88ed121241ec4b7829524a22eac351862d088a10ea0e8c003027e04de0178137033243040a381d121550776a4f854b201d053e48f9286826f06b4025802f028e1fbc0138061097604dc2f1814f2181076633d896a826f01843f78811000637bca8b880d026d053e33d853f12d504de20582931daa33dc1bb8087029e524c09b41d789321054aa38ac883a342dc66b81cd92122d7a0d6c705028d0636ae788ae815f12ec030870b0bae12c43f78933125644844b789230c5a4a1c2218469015d00be05c802e808313ec6e1402f828e00bc0e681ad00821c2c250848d0fd205ec2298c67125a242c214818d281107360178147004e204400181ad0332066c38585d70fde124c5bb84b102f630bc043867b03ea073463393bb125a152c4658ff112ba09d20e6c445089a57a485441c788ca33da0cdc80d2a22066a017c493028e1c2c2eb84b1004e000c0e38415039a00bc09f867b08a605a49dd8f870a964de2017c1cd038e10540a3870b09621fbc013802f022241f2017c4b1011e0ebc1d282990cf600ba0e6c1470e161fbc4088003052a0734250817b08ca07420e6c295028e1c2c3f780271022000c00d81cd02ee0c7c0e8ccf7010e30ba0e6c70b0bae20442fc80ef09de36820e3c027011e0d740a3870b0d0a133c3f780271022000c14a81ad094204fc0bd8425235211947418bab0c3a187c3408c2f00ce1d647cc84d303a106b60a3870b0bae1fbc40880030bf205fe0c48dcf07ca47bc35f859e828f071c0bf80270006073484d81ad028e075a0d6c003050e43ac24c81f5035a54349f5824d088a57ba0d6c00321d61fa414384991f7e07640d680a683b3000c24c82c3110e243497e8449088a57a488141d7838e000c013817f039a426c14390eb0932443429f811d05563efa08ec167237e45b408e41cd838e05fc01381cd052a000c7668ecb058620440bd84252352019c5d5861f26463efc062827d09a62f5c0e8d5bd054107360e38003004e43ac8868045039a08e47df832902ee11dc096861f18dd073602284450dca39c20e3c0b902ff000c0bf8199218d06e61d282ad05520a4c202830900fe471412b92e700ba4ba48d7821f0faa0a220ccc01b004d05fe001817f027e42cc246803b033201e484141ada87e56f421180a501a250c20ccc0031d3a204414a8067018a3e3c7d2417f804e1294001817f0036433c0888811079505fe001801b2165009e0bf8199004e) (q (ReplayFast.packedGroup 6 0xec20a84a509260f24056839b1e56502402b853f0222242477888eb1246064c72c40198172005e01e80030116005c13790ab218e430c00c81372181006626f85c9035a1114af593eb09763e74af0818d1fe9005e045803d0006045c00b91150e1204dc8738457221201dc26f8fbb09de54246b7828708b6553484b40178116005c00c813721d9006601e81170962105424c803b003204dc00e90172a9a152c7e7909c803350fc2a9816f0976402c00e4017807a022c08b8003173e005c87690e50e1201dc2e48fab09de059c2708c0920de3684a4990dc802f2e7c01e808b022e00ec00b8a03221e007422b84df097657842b5401780aa000c00c8077023e0114aa694f508b6115c12c80af002e0b7417084091a99047e0cb8287212a3f9c22b811e832f115c13182a11f723dbc08fc4df0b92015a03bc05500fe010c09693eb24de096c22d952709764bfc4c28e930476065c1f783fd101e524c07e80d9165244a4221401980aa064472c95e1130a11b423d845b00320114057807704b2005c13c92c2802f021400b4019abc211e402a8191013e454c00c8e30822f000c88d911321d6115c08b81372219045e875803b0a7e137c2e48057037a40540b381911cb23efa045c03d0116327c137408b8006045c85590c7218606e486085f709421f747ef8ff50116152c22b90c10bee12843ee8fdf1fea3ca425a8499082a3a340fd89e1182a402c08f819d20f506e60dc90aa822f07042fb84a10fba3f7c08b41c1800611040558f4b1e6e3d340dcc4df08ae06b6a448cd7121106ae34a82a12415064e36295a8803b3b3c768911521da4414001911b08961c2431881bf213a0114011807f00aa066ca1a94f5049a44d412c866b1bc227ec3078c4901424ba42d08219041e00746df41278a523d2a045cf29030e3fd201ec03d0116072a08ec44f08aa42a201ec0db007a064c045826f026e102424881ab024e047407289852a9a06447cc8181203e449c7f8411d815a12442528bdb1e56482c20a853f0b96059c273811d0ae215d42354127825a05dc09380e52a9a310485690770c4a3fc4389861502be307a093c0ad17b63cac3898126835702b40d581ad01ca42b47cc856500dd06b60568bdb02823cac864920a8357102484981812c2e2f6c0a08ae51e55064e0c980da833305dc0f84193811609bc01e90ab01ca3ca409b818b896642ac01d90c10a7e172409f90b72156430426f803b082a127c025861308ae24840de80570cea059c7fa851d218d032e23684790659022e065808b2991045e0bd85f70fc210240f6962f10da0f8c0da408b8172022a064c0c92c02045a045c0cb007a022c876818b1e6e036c24f828b0bee05ec20491a503da3eac0c08191224e400a0c5c08f01962f6a0c4c51b1821032e05c80cb01ca105a0bfc45704fd032e0728c9f026e022e04580cb299102ee05d8972827f125426f8a9708924b62065c0e51742022e05c817f01ca04fc01e814101b602ac7a58185039a02ac255891501965834453808a830b03940558f4b02820a2c0a581cd009212ac072891501965834219417f827e127c01e90e521da4374145853f17b6036c0bf908700721bcc44191bf29be3eac0af900308120644849417fa1ba0a2c75480b321d6183444191bf2c2e3eaa09fc0b9027d051e30a829719d504fe01e805b027e0a2c0a380e50296105a0a7c2510b01052e0558f1b1e96186411f89af22e6111412687cd0a4a07cc0af833b1de9051e24f90e517b6421c06d84bb130a00e4af081812006057c89394df1f56222c441950d11824504126942d0c2a4a7a09fc05b027e039420b808b851602ac7a5808b09be17244d7816b088a015c77a413f97b6553406d413b8c2608fa09cc0610976239caf395b7072100ae0158948826f17dc0bd840900d629948f54101a5da0ed206cc9f101b20402089c15f182d005e00b90fc80d717dc3f0806a81ff064c1c0814a81f3090c304844281d717ac1ac40d9a33203e2065c4fb1e8502be02a807481173b8c0378f4a807b00f404580ad01e1022e05c803c80830a64066403da1ce03940d5402b854204ea013c02b004e003401e905f016a430a01ec0b7001a00ac01380b9207d00ae013802b007a02a400d8f4c807b02dc015c00d004e417c056801b1e19009e015800d004e02bc2d54027804e00f401580410196044c250867b09621fbc20a85db0932022c0a78ff48197010401e8027016a42aa020c02b007a009c00688110006176c06587ef0c020102045c54b030a304a020c4a110220a4c23287e92a52542c07585891baa1df441380ff1ba60ffc8fc402b804e00f400688110bfe010400180d902261fbc2ed8b9f005620442ff811309621fbc2ed870d218200ec0b2808b04f2023466b8882811714fc0b280a91e52000c0458f9d026e25342d285a909f206040c28ff502e20c7c2cd4137928221da045c1650a7e1ba4045893f08da248c02a936d0b51044e00180b5218d03662ed8811215643ac38683e70fde0622020c00d102217fc01e85db004e000c14980d901d61fbc02040eb902206246e783e523de54442cf8c0b0601036601e80270e0a032e00180418152006c7a8403d804e0034408800320c61fbc2588041007a40ec38684a10006418c14e827d0196071c14a902a807b003401390490082000c83187ef1022) (ReplayFast.packedGroup 6 0x1678d90991ce60012032d145237d00963f7814c802f1cd40018732801b00348728b9f004a015499a90e700ca000c8758017008a553486e845b00d653d200bc06500064cd48739087050e01bc00b8faa80cb3aa400086fd0e5e43a40598064804b468c006c025001901ae03a82590109009613e845701ca0094aa6845b27d613bc01f8295197d009622b80e50006009401f962729122444468829d04f6043ca96402581ca000c00bd3eb2a1a116c97f823b11cd0036000800d002e13bc01f802529220b7416482bb1a01009600b80ab1e963b8c22b9508802f2e7c006801700021ccc5ee872e802f034c000801701563c6c30b823e802f1bf4069812d008603d402d80ab0d8645cc7a58f1b088a09340e481c502be0c64b3b8ef4801b000c5d0828b004a00340b58017000638fc5d080ab1e9601ac77a40178006005a012c0ab02750036001800d00b601da006c0010e6a2e5c1458613015608fc012800c821f54247c640f584ca02ac7a88f43089606fa03bcba11e5e0a2c0a54065a10e185412880390b01005e01d8ba117620502006cba1234602ac0c28f4c8003005c000800d257a01dc00b8001001a4cd4032800301ea1c2c1e440f58002005c006933517b601940008017001a01dc99a8003021e031608884a7079101de00b80010006204406280170002003403290c1022e01dc00190c700b64cd44088799022641eca1a849b0f4603d2089c201215502be1269173241501de00b8001001a4af403b80170002003499a8065000604745ed814109260f24a90892d121602b41cd90de80ef005c000800d257a019485b90ab002e000c8638001001a4cd479490c1022e57ac26f85df00ee015c27780af1fe903d615d8d2080cb005c000800d257a02e400b8001001a4cd40018bdb08821c3405580f5024e0aec24d806481eb4cd47a580170002000c220870d0dd63bd40af82bb093605dc5f0409f82be059c7fa842f1f39020e6458975231645f4a324071894606c2016c7990c2a376a00bc0830396020c00b802d013e000438b881108b21e6403880ad2a9a3c9204fc02d002e00042f484530076011438b88110c261e64a2580711222243402d85c310f224bca1a86710cd208c43d1824d0c5a021c6e5807303c2309a016c0170002020c01680ad1e4a4cd404f80f081473c947418e811cfa07ec859932f06a6042204fc4a50bd241dc22c81de805b3cbc00b800101061c5c22c8613056a244448685c3125e02b478a9485005901c622d8d9122fa01c204ed4a922e5020e05c8017802e43140008711002e43141428017215600ec86284570ac501de01d84df0bbe04fc02b851880d7057c03b403f80d6312a00bc017010643a200bc0010e3202ac1458017007e3cdc04e954d0c4a051c843409d8156005c01f80010e323cdc7d5828b266a439c03790e502f63aa440890dd09f6027414b80b321d6066c14e87ef1b863494a69850a813b2f5c66c9573054100fe1458f2f1dc619dc01f401781560a2c0008719093e204409681770616585479b8ea9266a49bc44a90e72006174c2a58017013a43ac05984c101464cbc8e6829716f6427c1ab840101c2338200bd0e50bf2044a000c001002e4cd45ed811f013e000c0568f31094e1c1c08892bd1e55027e00b93351742005c99a811f0002027c056920b04de2f6c2299163122622340c480f5050a59920c4c49112fa0a14053411f8172000204fc001002e009465c4001802e000404f826f257a430408b85f50006431c99a90ab09be1f7c2048871023e3e7427780af1fea057624e815c823f05dc021812d009a03f43b98c6e813f000400b92bd002e4cd464f809f002e17d42049335173e02ac5ed811f1e963b8c77a815d88ae057204fc025002d01ae27084df1f55000600b800104de17d404f8117218247ac03580cb0ee600947ce919d282a0a8208bc16702be14547ce409f8002027a057c16d0576126c5ef409fa18a42ac142809e80cb13bc687403f807e115c11640258bea102401e4001802e4cd464f8017266a2e8403280170bea4cd41458001096e02bc0558f4b1ea215343818675247610243f091eb02f601ac43684dd0ee61fec79b80251e36045c0c49647233a50520c4c4090dd60ca451b411789ba305c08b80f70a2e467460840afa66a02ac0578409093e0a2c2fa9335023e3bd42a2803d1dc600dc8df84e1018625fc443818111324b0208fc19502da07b208bc12d02ee07ac5c38c170b720622000c28b266a02ac7a88f4300023cda057c16702be0b04771409f88ae01de309852480cb005c99a84091ff61efc5d0828b01561c5479b803b00c900f60968198803b172c29f90be803300e4143808c802f005c00c813704dd005e00e8055002e00f400180b904de116403b80ef0056018c856948f215e42cc7cc87070a7e059c46a402b81de116401d9409121a24bc01590d5063a432a015c03b01de1164a04890d125e243c8b584932882027c0c887071f4a00ac867409f8926116401d80ef28121294487916b121210542778985013e116cafc8d6d217214fc43b816711d63e942188f9a803b00f400b801d0942006413785f70fba3f7c5ed818f082a11642498003094a02b47988ef10ba253a42a5930e811712a4b3e401d802e00f400c818f17b6000c229801d015a482c79581670a7e06ca00ec4530ba2)))) (q (q (ReplayFast.packedGroup 6 0x1f7c1ce8b8881774af4031c06302063cbc06682c3000202ea084c329126205f426340cd816e042406681028213018c0009040820702e403180ad06b5018e03180c901b6018c066cf2f1c99032604c800080c702e404880ad00c60cba036c0810191018e03180ad1e4a097c701806d00b6012ca1a91dd0256033479f81c308190336056806d00c63c9402d91dd13560a14389812b13321114770943504be380c0228491094e14dc79c80cd1e7651044968885249a029c04b808123ee183c14784c502060902066c0ad00da018c792805b13560a1477087131332111425385371e721b0412f8e03009612dc147954b02761caa036c063009602b401880b701660004226801b1c0637f4700825f0946011422d963329ea1c4c548807b1dc2012409080cd1e7e0a1403685371e7645bc79c40cd8e26000412f86750c62595461e40918036000406d4063816e018a018c0311e69018e056809100c602ce81b801b1e09018e056835d0072000400d878500c6000400d8f3f097211643898dfd1c02016c06693b907320a641268253049e256c4af92a72c6645d4493893b1e823b8408487990bd2048c08b406388b21c4c000801b051a12442538675012e018c2e1893302860c74a208f411e723cec20783ab022602ca048c0ad06ba0a3403e80010036024479f80ad00363cd422686250f0a116c3898cc31b0e0be4393807b1e82322c87d40918002006c79a809106b904ee2a6825f008a26aca1a923b027657ea015c17100550456548811508b504fe6d39172827747ac6189266826f000420b410d821a118c13541338586012c0218020824f0dc40ba81a524ca552208fc25f008a01cc08e8132817f0d1c1a580bf0c564bac113411d851e097c00d8339066e0ffc75a4117846619a208ac05b0586012c022825f286a4684afd41138be64efa010c405212605dc096819f00425072080c727080a0c3420c81010fb63222087c727026d04060808405061a17d418a4021804258d2080c727081e1ff42fa83c481eb01549d084bf035246049298307057103c68f684c681df01dc2fc40dd8c12090a069c17b05261fa4a958ad50d3e3e5203bc29300ee1f7c394831b22e1034600182931d69032e80080d10be605bc37584a101ba2ac47ef402f8942154c0b9802f0fe5028e2a684a1097e01fc121867f2a4e261403095e70842028c22140c58cde324a035c67b00d502ce779815b1dc102be1a5957c8147153427f85af05ca027e3f18588808302dc02040958e0e1c747b34077a5da0c7c3ef83b680eb13840c1406b854a4a1a031c039051a44fc0ea4053812a1b6a028cf4700063d12020cf0f00063c4201ec329052a4fd40b8803d198a2ca49f683810fca0ee201ec32904d100ae1948c25078e45fc8f6811506a1003622492aa800b0a140374001800a00ac855800d266a018c01e8493000642cc85784590002165ca7490a9125a01ac4a08040805700f4001800d266a0154002805100a6553403b806b0055014e028803d0006003499a8055000a116c9f5802b0003000400b803d00060034065807680a300f4001800d000a0144aa684bb130a41ec03b95e10302185c8608ff5230601ac7ce40518932001485b803d0006431c00693352186116c9f581a31f3a245c485890480833e6485680ef02ce4b1a01ec00d1e5e001401e90a9266a023c07890ab023a000437e90b109225104495891506c6014c028892d11963a0c39785970166028c83b403d800a003479790ab2162553497f804120ed00365ed8001002e001437e800d007a02b403a8003019603147954075807a001401d81cb0cee0a142b4403d800a000400b8409001a115c01e800301962f7486390c11f3a126c04f84e7208a3fd40b692b6807b115c00086fd16764312006c03b0932000400b80050dfa003403a85f702f6102405681ed007a3c542168edf050207240ca82a080eb0034002807500b602b422a8f151e560a042c69509015d01d6006800500021bf4056814115a23caa006c03b0932000400b80050dfa3ca483d8617050201d485b800d0bee10248f584dd085624442e188d1007a1a6495681ab039631d4863400d800a000437e84991e5241ec1408075216e016c30b90c1243a3e7400690c709360f3c6a540758c2e12bc90f81cf1222431c2e180030d324312006c00520f6430400190c5051a072408b818b2185001605c800500ea553402a804529ea096499a800d1d52439c86e80b321d6116c042958a80eb468c006c00d000a01d407280030002032c00b408b894a022a065c4a10fba17dc1678295257a5244196945725da15442a793e710d61e34a4b407581720014006800100ea0aec0558f5104fa126c00b872f0bee1f742508fdf02f60a545ee9647179901d601d8003015605fc7a74005801a01dc8d180b9000a016c006800104fa01d407284bb130a000c25080172bce17dc3ee845708860a6c643407580ea09f413281f50882220413d407580021bf40018265174200ec24c8074800b003400291a300ef000400b87e1081247ac0bd85f7059e4cd48d281f127b604c4a6c869f265e04044354005801a000400b80050fc210248f580cb02f617dc02a80e52bc23a4c0f8900b0d3e154451b40058dfa02e401d849901ea000c5cb800500eb184c0a7406b80aa12ec74992ff24a65432006c0b90019) (q (ReplayFast.packedGroup 6 0x80c02881b90e0a00b207ec9750df203f2029c1790d8204f409680750756101410189450276079c095945f004e04ac3f7879900a6052c02d917323160be4055cbd1186501ae0ea8099027901260358131000202ac024903682630004055902480d70b0c025806b0262081421193db01a203fe02481b281a30a4c21187e902ea154c20294a101fe54ac4c3878101a20ce48da4205840606e414686150d3a025a098c06b040a04c41048f7d0093126422b8617054a0122104c2a1040206ca098c2930fd21284202817b2a560edc5dd8fd503ce04c434f91c12d15081610181ad05423e5c0dc420388ae026a035c11b04061014089810d027604f422b84e32912026c4889695078625bc37e806b0255080e0868171027a115c27194890136242495e9141246204ea0fec45103fa07da0ffc5ed126907f648e887924f507de2289468807f0cec58b936b03ee52ea00ec01d007d07ee00e852083f3007427841ef803a445a0f6c01d1d7d07ae00e906283d3007476541df803a3b320eec01d1d85076600e8e5283af007470441d5803a42620e8c01d2155073e00e90c6839b007474541cb803a3a1a0e4c01d1d19071e00e910a838b007488741c3803a44220e0c01d222906fe00e905e8373007487441b5803a439a0d9c01d209106c600e8f36835b00747d541ab803a3aa20d4c01d1f75068e00e8fbe834300747dc419f803a3f020cec01d1efd066e00e8f9c833300748754197803a444a0c9c01d2219064600e911a831f0074861418d803a40ea0c5c01d20c9062600e905c830b00748014183803a3dba0bfc01d1de905ce00e901482e300747f3416b803a40420b4c01d202d056e00e8ff4829f0074881414d803a43fa0a5c01d2121051e00e90fc8287007485b4141803a3aea09ec01d210d04ee00e90968267007483d412b803a427208dc01d2055044600e9094821b00747c64107803a426a069c01d1ccd033e00e8e68817b007405e40cd803a3b8a05dc01d1ea102e600e8f08816f00747a640b3803a3c6a056c01d1e95028e00e8e06812b00747a7408b803a3d4a03ec01d1e51014e228804f24da246c4a8891d12de18c425a87050fde014c0d0407985860002038c01d21c9018e22f813c80a300748764041803a4372018c01d000240ea00ec031003a006c05b800100c6000c05c9042803b00c405680630d0a010401880ad00c6000c0388f591e7e00ec000801d00b60144790825f052226ac08b8ee9012a059c0864051815a018c0018f3f0076033c486892f12262234487916b0002115424985dd09be015c77e805101163d7c08d92c71ece054c207807680a302b403180030dd60dd4774401d800200c40568063000601c47ac8f3f08aa1a1402884a3003a011412f829129ea045c00a8f670c1e0ba408d401d806202b4031868500a2128c00180711eb23cfc22a803b1e42033c486892f02363d9c01880ad00c61a14028800100063d6470a8f3f08b6177426f80571dfa041c77484ef02ce00746b485f51ebd01c6056803100c61a1402080ad0062018c0018f3f000201c402d807904be0a4405d89ab022e3d7c77480951f1d01e6056806300063cfc01d84931e4201f47b38079257a3d7a038c00100c6128405680310006385434284cf00a201c4022825f052253d448c801f002a45e4058861f241a49d43508243257a130a038c0ad0062018c0018f3f0076124c79080cf121a24bc038807d8002018c2fb80d280e300c40568063000602547b385e900e100c605c80b7015a00c400084590e0e02cc10480ad00023c0c03e80cd204a0114088804500fe018c34284cf0006028c09c4111815a000478180b300c6000c7bd8f8f01ea40fa066c0ad000202cc2468f0300fa185c97f829900930a046a54031894e02b400d80310e0e012406681111e150336056801b0e0e129c06681111c1a04aa066c0630036129c05681111dca05a47c78f5b1eaa17d420780cc8093114c024813300c60a4412f807d00b602b400d8df30d0a133c8ee813b1db604a4097817d048a0ca4498861f0c3a03c209dc0ad0036018c0b48b890b0904ce056801b00c61c1c2468f012b0224344979521288216141758f0c8093018c024825f0522045cb1980ad0036114c383848d00764af40bd87e902661a8cae68eea826702b40b48f8f1ec101d620291a4809300ec0318453091a0124096817905261fa403a9684820705e4096801b234a07a41fd81b480eb171c85e86a28093018c056801b08a6123402480751db90126031848d00924bf203ad5810093243449794e90b8e034a018c01b094e02b40318f050e0e00c402d80491e720c7449789270206097c14891dd1356045c0908ee100ea3d02081c01b015a3ce4701835d02063b84095c12d00c6000c202813302ee03be07796848207116409540498062016c00d80ad08b2018c2498707094e000c0248f1704be0a4405d91dd022e3cec0908c8b1e821744a2087990fde24cc497896f1296249c41d883d03061efc1f284dd05fe0a64a8886db0aba328c0f088c90465012622c870705020124031801b015a124c05d8f3b288224b446581031f05012614980628063006c056845909261c1c253845b0062165c79d80bb1e720c7449589150a4601244cc89af06ba3b84095c2810a6d048e09091dc822f1ca49de410386fa538a066c72922e2) (ReplayFast.packedGroup 6 0x19dc009807100de007c0da810100a1004e00e808f002218540fa84050cee0a3401b8203021e05ec0288e990f321a644f9895b12be25948ba88bd27325014105809306fa0c6406b83b5002602245ad402183560b0c0258045022a0abc262401d8152001400e81ea803f1c440dd401d8152023c00181b30406105a00ac5530102090c21080de801705f420e8329051e58e42758c2523da04a40844005801600140478416801702a40054011840606e2006d579084233a2005c00b011e004400a82c30096001425a81d90366097c20a803b0932115c006805b0cf600740c484df084e24244758545007a22e200ec2910586012c8ee81d9025204bc01f817d1262104c194873d0e9a03c2006c0050366115c01d808f00220a4400a80470d8203cc22d89190c6207dc63b8917123a242c43c800d056a062430786590ade031200ac08f0022002c14880050d8207640d9819d008a097c24c845709c619ec15289051222242448788d1122a226c0fb80f300b600540c48cd7037e02fc08f401584be0114091803b14e6558445c8081006607cc13b837d12b1002e0478005040606ca002c001000a06dc0478049002100163608021000a002c0db808f0022158427780150a7e172400f801c804719ec9e0401f89be00ec148856104be010408b805b0bf226646658445010e06f200ec00b004200140db808f0022158427780150b9212d4148849d035a097c33d84e102ce045c9e085f91625005614885610352097c270811700ca17e450192d30381002e00581b7011e0044002802100020124148825f022e019402f801505a217e40e2801d09de4b4a00ac05f000206dc04780110d82002c002829104be045c03280490042005402d899923ba111409082a5003e07840f281db05fe544401187ef0f3202aa011c4990076067c27192fd14e6243c0b4889b2ac2506a00fc0010522097c08b86c1003e174c3f787991ba6544468b401f8002016c8ee812113321114148825f022e067c2718a730b5605a200ac4a10002363c148825f022e008c02286c1098653d422d8919003e016400a807b0162187c35080850486050493a405f800a00040db808f00220a4412f81170016012424c8021038607040d4879909c6115c4828909121e245449e9469029a016c8ee812114e614ec0b585c70b55002e00581b7011e004400280210d8201c4000829104be045c01480510fde1e643f4840502f60c7c102400b804206d2002c079000a023c1018000800b012c0e881b7011e06e401081b50022097c0058071051e031c00281ac801706dc047801104be01140dc8675093e06ac01081b5096a1b0475081ad023a1314147954b0532002c0c291f72572450c02f8c3123d61caa005c187047a48c400588908043023c0db802080cb01140414053991603f2006c495001900d6256811880430044010803509be00ec24e85610d820004024825f09de010402d899923ba1114090809b084e0a4408b890f113624f4888819f06fe558453681688083000412f804508b6115ca7a820318e6016414881170c7a020c6b686511ae100d62b080450002012412f81ad09de13840b3803500b6477402081b90522045c0418051009f177c3cc94b08083059c01b86ff29c24a24443828f08c100d6360845b008253d4228863100b218f46b64021802200d402284b50002097c0248021096e016c4cc91dd088a048404d8291022e020c95e84ef003a0714152867b29121c143cc8911121e34446d98c8312de24f417a86d70db208cc4128d508043000412f80450d82116ca7a820300b20a4408b863d01064af463d8021028d01267508000806b00040388ea1035a0a940248035257a06e201ac67b0dfe00d2024c405022500d6142849f006e061415080a71432220c3df8273051e1014b1b402188a2092a007c949127e250c9bd8899001e038a008c053000201ac03280490586012c069803500220a4c0bb80210356152475584df0c2e33340438c0680431b0403b4011893a00e410181b9035619d414686150dfe025c021812d00b600844ad8073036a093429f80112c9d00d622d803502ee1014021812d214603ec0f88eab1dae00848b885f8806b080c0dc8041051a013c01a40d38586012c03280490d8201c404c81c703da01de021812d080a05dc01080ee806b127c01a406b80ca012400080d3019e1b04021812d080a05dc01096850bf201dc035406581fe01240c4819d00ca046a07fc001009203fc081810d035a115c26f94af2911043608180658502019498b4103834201c45cf8457295e4bf207fce7902220434270849d02ce04f422b92f1121e226c8b5894902761014822817102da0654536935903cd0126024805381fe046a024c04900020b0c025805302f204b44a280fd02564af4098810300d311144d7805b08a201a2081c6c10296016c8b9824d02f204b44a280fd0d8207f44c7957f020607543cc80270fde0bf417c81e728be02aa0fec05b22e605e4096894501fa1b040fe8799004e1fbc17e82f9234a079c2be945f040b2ecc0438c3283fb016c8b9824d02f204b44a281d58b1a01420a5c4a102f204b44a280fd00863b9c22d8481098614144d790a3049a14bc00f80fb0af2090c46d858d035504c60da81c10932115c30b87050f3256040fe8911029a027643c805b013904ae36086250e56))) (q (ReplayFast.packedGroup 6 0x9e4021800b00aa006c00c80051e5e000c014817d0fd212840068329184a0ee41dd83d108221a1c06c804b00ce2194024404b8f22077ca93804703ba116c87a400d84f200340e48287019d00360018029094213a4275807f04b64c8c0068067007e0124300886501c2189c1918a0b187d012625084eb00fe096c00687e902fa16ac2c7855124ea30fc07683f0803b002c00d81b7003a002c00d80b5036e17ac021801909ba015401481cf000a036c02480f702ae056c036802d02650126005801b088a11243728142808f549c0a040419e5e001201fc07f06c100d605a819a803b000c06d40058366001405a81d0800b006c00281b08033002c00d801d00063cbc0e8800100310076005801b005200d401881d1039e10547978499007619ec01f818f0962108c0ad815726fa1e7c441819b011a00741408132807f00a42a6800b003600d40e88f2f0942126401884230fd2056c2c8817d03360554222803d889257a40a14035807a002c00d8001005e02d4005801b000206cc797803d006a005c01340358052002c00d800103663cbc2508035008a015403f84bf06e6511c20980f4806b00f4014800b0036000405a81b303d6046c01a818b1e5e054c01284a1037e15343f48590807b002c00d800101b600a421180290016006c00080391fd600f405a81b303d6046c45c81bf082a12642588438807b002c00d803904fa00a400080b5036607ac45c81bf082a126433d822f003a067201cc091001500d60d981eb02361264008402589621c340124033816a07aa017c0b5031500ae3f08b010a7206ba009c01305420672009c2a102ae060a005c137000a00d404a8003002600140d8800b016600d404a8033000a06dc0eb80a305261fa4100816102ae03340bf8067010216ac58b85b1005d002e00281b1006a02540018013000a126401d84570056183c214890f127a00d404a861d04be00cc0eb80a300162e24066808b024a138c0ff402b800a115c01a8095052200ac12f8499000600cc13682250ade18ac4ba8bc102fa05d4066815502fd00ae002803303ae028c0b0815702ca03340bf80ad0aa60a3c0154035800a1a1410181b08067001405c8033011600d404a80030176008c20282930fd205ec95e831f2a5607ec05b804d0fde081201ac005007100ce00280b9007a001405c8035019a1ca40194035800a00d40098003007b025401cc099036100d62fb80748067001405c80d52d2a008a016c42309ba00e401688cd121a074424c8617085500b6002828103ea19ec03e80550062108c26e85ab0aa604d413a812706fa4dacaa2819b21a607440028161050201f40e5841509321a5407b82710c22186c2228883111a51b40a181cd031e07d4140936104ea0afc0a482a306cd00a60028012804700140018012804309f445f8034803f1d4c39f861d034d0076250817d08261fa45e14013801e004c0d88203001e0074066801f004202e409280ad0bc206c40b3803b09be127405d86850782115c482853f0a82150c62e919f2b3e03a4484890f000e03043b38915127a44443e2926d131224dc27e4021801e02b4066816709de06c426f849d00260b0c0db840502da2fb405e8457120a225c4878903127a45ac1988877222202dc090963c803b003c0d880130406007c00780ad0362028c0eb801d0172059401e82010165007e00780ad0362004c0bf8021019a007c05c840502b90086007817f0362004c05680210172026400e80948043057c2a2803b0781007600780130146075c03b4013826e003e00d800117fa000400780e503a200040094019816a06ca009c0b50032003e00e8013033600dc24e818d024a058c27081cf03a2007c0ad800f288a063a009c01d039e06340b2849d03a2105426f80430026056c5b9818f0962008a009c4df02ca178402b84490026050a00fc16302162274450401d816a00740ce827d237e01bc44181bf22820414999401d816a07ac24e8e5103b209f40d984150076137c00e859911722dcc0df84b10a7e00f47e7811a803b137c0218e5104fa17240df84bf16e622e40af80f7088a03aa00cc0e50365004e4c286e50302074422281590076137c0ad93952b42063a008c0191116234413d4005800a0044009801d011e007c0d1800103d2077c03b80010092041c0cc8499025a07a41d58179128a064401386fd00d2560430b879902960274488401f800a0044009801d01aa023c0cc84e3003e15840b384ef0042041c22b81f90ae500860cc80010522097c020811700b60644014804f23b9007e00880050332004c00e8193003e008495e81968043004400281730186007400082a109c6126401b8caf0a96061c9249231029e2784454805b088a2264486899901ce10ac1038106803f004c00e80cb002200140098553003a05bc80581910332138c000849901aa07a40ef808f032e32bc2e9814f00b6115c4828799121e24f429d812123ba0342009c011003a00140f780c903310046001801d0002023c00e8011040606e424f81b9050a04b4024813d0c2a004c038813f00720a140d582c30096093473b8c7f11821f0c445805129be103c849815f251a0612009c1b9009204f430a862500d204b40bc894500a2014c74c87991b1200b4676845b05f2159a008c01d011e080c00881ad093e008409e8625011e00441468203003a) (q (ReplayFast.packedGroup 5 0xa427180f7002616ac0168b008007000c006800703d603cc2288008800b00340028001005e0004006800b016a008a005c00300020034019800d016a0034001800104fa1c3414e800b0236009413d81bf119e234400780511156222c00988b900c2029c061818100c5002e000800500061fa42508295004e00d4655801d07ca414c810400580021fa400c82a71022000c00684a10d0a1584005860f000e00c401181eb1ca200dc14e80050022046c14a861f0d764c8c3848cab196e33d4028860907e633bc4c48631242a03cc3a080151962135c02d40118932003413d8011119a004c48694f30845002e00387e90d6e09e425086b5090619cc05284250006003400581eb02360a74964917500a2019402b804f007601b494c807b000a11140f140198812000c00381eb001a0a7433d803107f2100c00c8069003e046c96488cd117a07d48aa8004803f01443f484a1052a007c212861f008a46bc02c802100ae013c01584d300d500ee19c833700a500b62bd802c805747ac015401f8e8e007a018c27d0019004e00580128053000400240238016067200cc0070002394200ac04b009a110a006c0070061002e006800b00020062005c0670002010c002805f00361284001804d001a00fc00a805d001602bc14d803d0b5e13fc210809f2645006e00080050046017a00cc00701e500360008007000a112400c84dd00be000c0f584ad00aa076472880290942108401e827d093200eca4481bf122213ec4688d5b25b5002e006801b001500fe023800a806b003401a403d807e002a016c03d0059007601e801d001500c6006803080db0034929406b807a0c3a034c00d0bd5019e01e8d2c80cb3a4c0054061a742002a02fcf2f0015017600688e70015016e01e82f080b300f41724057a302002a00bc00d002d0156006818c80a7003415c405180aa002a027c0a10015013625d800a809701840054021801600340104049801600f425d946d1fca4bfc4c2829b01b900562508014808726140054041a5fe002a007c00f02a2002a007c00b034a12fc0208b99001d01060058d0b120e0514005817503a500f603f800a806b32dc65583d3248a5202004c7090cf60a743188008805b15e486980f880430d2c02e835e801300840048c3c80030034000401d897e0dca00dc0612bce110a006c01b0015001e00e800b00fe006c0db8029007a00147978499001a058405a81cf005a04cc0228457120a467c4849445000e245409c913b02850036005801b001a00d201ec0b5036e001424c800b001a006c0ad819b02aa111424c800b0036056c0cd803d02a900760db800b00060102006c1b7003a) (ReplayFast.packedGroup 1 0x1b0072000425080050006001c011800d04fa010c020804d00a2005c02487dd088a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39089 : (runProg 6 (evenMask 217) (s39089,get4 s39089 0) p39089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h30 h44 h52 h68 h70 h85 h94 h98 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s39089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3247,(R Z7353 u98 98),(R u1 Z3 1)⟩,⟨Z894,Z4208,Z894,Z894⟩,⟨(R u94 Z1644 94),Z5154,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6131 u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3341,Z7509,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R u6 Z1101 6) 21),Z4368,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u101 Z1899 101),Z5386,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2734 101),(R Z6455 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z510,Z3617,(R Z7773 u104 104),Z510⟩,⟨Z1249,Z4566,Z1249,Z1249⟩,⟨Z2211,Z5533,Z2211,Z2211⟩,⟨Z2862,Z7068,Z2862,Z2862⟩⟩,⟨⟨Z724,Z3868,Z724,Z724⟩,⟨(R u94 Z1476 94),Z4728,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2369,Z5771,Z2369,Z2369⟩,⟨(R u121 Z2982 121),Z7196,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3272,Z7396,(R u65 Z25 65)⟩,⟨Z929,Z4250,Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5180,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6194 u98 98),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩⟩,⟨⟨(R Z348 u72 72),Z3434,Z7554,(R Z348 u72 72)⟩,⟨(R u21 Z1160 21),Z4416,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1939 101),Z5415,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2780,Z6492,Z2780,Z2780⟩⟩,⟨⟨Z565,Z3663,Z7846,Z565⟩,⟨(R u94 Z1344 94),Z4612,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u44 Z2233 44),Z5581,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u52 Z2878 52),Z7093,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z761,Z4068,Z761,Z761⟩,⟨(R u94 Z1539 94),Z5029,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2401,Z5798,Z2401,Z2401⟩,⟨(R (R Z3102 u108 108) u116 116),Z7233,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3292,Z7431,(R u1 Z45 1)⟩,⟨(R u91 Z973 91),Z4290,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1815,Z5272,Z1815,Z1815⟩,⟨(R u52 Z2648 52),(R Z6264 u104 104),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3495,(R Z7661 u104 104),(R u1 Z408 1)⟩,⟨(R Z1200 u85 85),Z4480,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2000 101),Z5466,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2806,(R Z6610 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z643 u5 5),Z3743,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1384 91),Z4658,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2281 37),Z5691,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2933 121),(R Z7136 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4124,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1558 27),Z5082,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,Z5829,Z2432,Z2432⟩,⟨Z3160,(R Z7271 u104 104),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3308,(R Z7465 u104 104),(R u65 Z127 65)⟩,⟨(R u68 Z1029 68),Z4328,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1876 37),Z5337,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u52 Z2664 52),(R Z6362 u98 98),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z480,Z3566,(R Z7738 u98 98),Z480⟩,⟨(R u8 Z1217 8),Z4526,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u44 Z2130 44),Z5490,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2837,(R Z7043 u98 98),Z2837,Z2837⟩⟩,⟨⟨(R u6 Z682 6),Z3814,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u27 Z1401 27),Z4688,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,Z5749,Z2329,Z2329⟩,⟨(R u57 Z2950 57),Z7166,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z816,Z4166,Z816,Z816⟩,⟨(R u91 Z1597 91),Z5111,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u44 Z2448 44),Z5865,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u94 Z3200 94),Z7306,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3259,(R Z7359 u98 98),(R u1 Z10 1)⟩,⟨Z906,Z4220,Z906,Z906⟩,⟨(R u94 Z1648 94),Z5161,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u121 Z2525 121),(R Z6140 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u8 (R u6 Z262 6) 8),Z3376,(R Z7525 u98 98),(R u8 (R u6 Z262 6) 8)⟩,⟨Z1108,Z4384,Z1108,Z1108⟩,⟨(R u101 Z1904 101),Z5390,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2760,(R Z6462 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u27 Z522 27),Z3632,(R Z7803 u104 104),(R u27 Z522 27)⟩,⟨(R Z1253 u72 72),Z4580,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2220 u108 108),Z5544,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u52 Z2866 52),(R Z7074 u104 104),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z745,Z3876,Z745,Z745⟩,⟨(R u94 Z1527 94),Z4956,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2376,Z5776,Z2376,Z2376⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7205 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3276,Z7402,(R u65 Z29 65)⟩,⟨Z933,Z4260,Z933,Z933⟩,⟨Z1735,Z5185,Z1735,Z1735⟩,⟨(R Z2592 u98 98),Z6210,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u8 (R u6 Z355 6) 8),Z3445,(R Z7643 u98 98),(R u8 (R u6 Z355 6) 8)⟩,⟨Z1180,Z4436,Z1180,Z1180⟩,⟨(R u37 Z1962 37),Z5424,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2791,(R (R Z6540 u98 98) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u68 Z593 68),Z3670,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u94 Z1350 94),Z4622,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u44 Z2237 44),Z5586,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨Z2900,(R Z7110 u104 104),Z2900,Z2900⟩⟩,⟨⟨Z770,Z4088,Z770,Z770⟩,⟨(R u94 Z1543 94),Z5065,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2406,Z5804,Z2406,Z2406⟩,⟨(R u57 Z3112 57),(R Z7248 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨Z88,Z3296,(R (R Z7445 u98 98) u104 104),Z88⟩,⟨(R u91 Z982 91),Z4300,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u44 Z1820 44),Z5303,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u52 Z2652 52),Z6302,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3517,(R Z7666 u104 104),(R u65 Z437 65)⟩,⟨(R u8 Z1204 8),Z4490,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2030 8),Z5470,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2813,(R Z6621 u104 104),Z2813,Z2813⟩⟩,⟨⟨Z665,Z3749,Z665,Z665⟩,⟨(R u91 Z1389 91),Z4666,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2290 37),Z5711,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2937 121),Z7144,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4132,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1565 27),Z5086,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2436 44),Z5841,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3182 u30 30),Z7282,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3312,Z7476,(R u68 Z176 68)⟩,⟨(R u21 Z1047 21),Z4342,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1885 37),Z5356,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2668 52),(R Z6372 u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z485,Z3572,(R (R Z7745 u98 98) u104 104),Z485⟩,⟨Z1223,Z4536,Z1223,Z1223⟩,⟨Z2150,Z5494,Z2150,Z2150⟩,⟨Z2845,Z7051,Z2845,Z2845⟩⟩,⟨⟨(R Z694 u30 30),Z3820,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1422 91),Z4700,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2343,Z5754,Z2343,Z2343⟩,⟨(R u57 Z2954 57),Z7173,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4180,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1627 u30 30),Z5134,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u44 Z2452 44),Z5871,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u94 Z3204 94),Z7314,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3264,(R Z7372 u104 104),(R u1 Z17 1)⟩,⟨Z911,Z4232,Z911,Z911⟩,⟨Z1657,Z5168,Z1657,Z1657⟩,⟨Z2551,Z6158,Z2551,Z2551⟩⟩,⟨⟨(R u8 Z305 8),Z3384,(R Z7531 u104 104),(R u8 Z305 8)⟩,⟨Z1134,Z4398,Z1134,Z1134⟩,⟨(R u37 Z1908 37),Z5401,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2768,Z6472,Z2768,Z2768⟩⟩,⟨⟨(R u91 Z546 91),Z3639,(R Z7809 u104 104),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4594,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2225 44),Z5556,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u52 Z2870 52),Z7080,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z752,Z3882,Z752,Z752⟩,⟨(R u94 Z1531 94),Z5006,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2380,Z5783,Z2380,Z2380⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7210,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3280,Z7408,(R u65 Z33 65)⟩,⟨(R u27 Z941 27),Z4271,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1786,Z5190,Z1786,Z1786⟩,⟨(R u52 Z2600 52),Z6238,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u8 Z362 8),Z3456,(R Z7649 u98 98),(R u8 Z362 8)⟩,⟨Z1184,Z4448,Z1184,Z1184⟩,⟨(R u37 Z1972 37),Z5439,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2796,(R Z6558 u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u68 Z608 68),Z3692,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1363 27),Z4632,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2242 44),Z5667,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z2909 u104 104),Z7116,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z774,Z4100,Z774,Z774⟩,⟨(R u94 Z1547 94),Z5073,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2417,Z5809,Z2417,Z2417⟩,⟨(R u121 Z3136 121),(R Z7254 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3300,(R Z7451 u98 98),(R u1 Z103 1)⟩,⟨(R u52 Z1002 52),Z4312,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u52 (R u44 Z1826 44) 52),Z5320,(R u52 (R u44 Z1826 44) 52),(R u52 (R u44 Z1826 44) 52)⟩,⟨(R u52 Z2656 52),(R Z6318 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3524,Z7677,(R u65 Z450 65)⟩,⟨Z1208,Z4502,Z1208,Z1208⟩,⟨(R u121 Z2096 121),Z5477,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2824,(R Z6628 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z670,Z3754,Z670,Z670⟩,⟨(R u91 Z1393 91),Z4674,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),Z5722,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2941 121),(R Z7150 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z800,Z4144,Z800,Z800⟩,⟨(R u91 Z1580 91),Z5093,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2440 44),Z5850,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u94 Z3188 94),Z7291,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3316,Z7482,(R u68 Z187 68)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4352,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1891 101),Z5372,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2673 52),Z6384,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z498,Z3591,(R Z7757 u98 98),Z498⟩,⟨Z1232,Z4544,Z1232,Z1232⟩,⟨(R Z2166 u108 108),Z5501,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2853,Z7056,Z2853,Z2853⟩⟩,⟨⟨(R u94 Z703 94),Z3825,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1426 91),Z4712,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2351,Z5758,Z2351,Z2351⟩,⟨(R u121 Z2974 121),Z7182,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4190,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1631,Z5144,Z1631,Z1631⟩,⟨Z2464,Z6110,Z2464,Z2464⟩,⟨Z3233,(R Z7333 u98 98),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3268,Z7383,(R u65 Z21 65)⟩,⟨Z921,Z4242,Z921,Z921⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5175,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2560,Z6178,Z2560,Z2560⟩⟩,⟨⟨(R u8 Z310 8),Z3415,(R Z7543 u104 104),(R u8 Z310 8)⟩,⟨Z1148,Z4408,Z1148,Z1148⟩,⟨(R u37 (R u6 Z1912 6) 37),Z5408,(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨Z2776,Z6484,Z2776,Z2776⟩⟩,⟨⟨(R u91 Z555 91),Z3645,(R Z7816 u104 104),(R u91 Z555 91)⟩,⟨Z1307,Z4600,Z1307,Z1307⟩,⟨(R u44 Z2229 44),Z5570,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2874,Z7086,Z2874,Z2874⟩⟩,⟨⟨Z757,Z3951,Z757,Z757⟩,⟨(R u94 Z1535 94),Z5021,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2388,Z5792,Z2388,Z2388⟩,⟨(R u52 (R u44 Z3069 44) 52),(R Z7228 u98 98),(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3284,Z7425,(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z964 91),Z4280,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1811,Z5212,Z1811,Z1811⟩,⟨(R Z2642 u116 116),(R Z6254 u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u8 (R u6 Z369 6) 8),Z3472,Z7654,(R u8 (R u6 Z369 6) 8)⟩,⟨(R Z1196 u85 85),Z4464,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1996 101),Z5461,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2802,(R Z6570 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z628,Z3726,Z628,Z628⟩,⟨(R u91 Z1380 91),Z4648,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2248 44),Z5676,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u57 Z2929 57),(R Z7131 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z778,Z4114,Z778,Z778⟩,⟨(R u94 Z1551 94),Z5077,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2427,Z5815,Z2427,Z2427⟩,⟨(R u121 Z3144 121),(R Z7266 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3304,Z7459,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1018 68),Z4320,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u52 (R u44 Z1835 44) 52),Z5331,(R u52 (R u44 Z1835 44) 52),(R u52 (R u44 Z1835 44) 52)⟩,⟨(R u52 Z2660 52),Z6339,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z471,Z3540,Z7685,Z471⟩,⟨(R u8 Z1213 8),Z4512,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2109 121),Z5484,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2830,Z7037,Z2830,Z2830⟩⟩,⟨⟨Z675,Z3799,Z675,Z675⟩,⟨(R u27 Z1397 27),Z4682,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),Z5737,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2945 121),Z7161,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z809,Z4156,Z809,Z809⟩,⟨(R u91 Z1590 91),Z5099,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2444,Z5854,Z2444,Z2444⟩,⟨Z3196,(R Z7297 u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3326,Z7503,(R u68 Z191 68)⟩,⟨Z1095,Z4358,Z1095,Z1095⟩,⟨(R u101 Z1895 101),Z5378,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2714 37),Z6396,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z506,Z3613,(R Z7766 u98 98),Z506⟩,⟨Z1240,Z4552,Z1240,Z1240⟩,⟨Z2170,Z5506,Z2170,Z2170⟩,⟨Z2857,Z7063,Z2857,Z2857⟩⟩,⟨⟨Z710,Z3841,Z710,Z710⟩,⟨(R u91 Z1430 91),Z4720,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2356,Z5763,Z2356,Z2356⟩,⟨(R u121 Z2978 121),Z7188,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4200,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1636 94),Z5150,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6122,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3239,Z7338,Z3239,Z3239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3251,(R (R Z7354 u98 98) u104 104),(R u1 Z5 1)⟩,⟨Z896,Z4210,Z896,Z896⟩,⟨(R u94 Z1645 94),Z5155,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6132 u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u8 (R u6 Z258 6) 8),Z3372,Z7510,(R u8 (R u6 Z258 6) 8)⟩,⟨(R u21 Z1102 21),Z4376,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1901 101),Z5387,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),(R Z6456 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z511,Z3618,(R Z7774 u104 104),Z511⟩,⟨(R Z1250 u72 72),Z4568,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2214,Z5538,Z2214,Z2214⟩,⟨Z2863,Z7070,Z2863,Z2863⟩⟩,⟨⟨Z726,Z3873,Z726,Z726⟩,⟨(R u94 Z1477 94),Z4730,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2371,Z5772,Z2371,Z2371⟩,⟨Z2998,Z7199,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3273,Z7397,(R u65 Z26 65)⟩,⟨Z930,Z4254,Z930,Z930⟩,⟨Z1726,Z5181,Z1726,Z1726⟩,⟨(R Z2589 u116 116),(R Z6196 u98 98),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R Z349 u72 72),Z3437,Z7555,(R Z349 u72 72)⟩,⟨(R u21 Z1163 21),Z4420,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1959 37),Z5416,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2781,(R Z6534 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u44 Z569 44),Z3665,Z7847,(R u44 Z569 44)⟩,⟨(R u94 Z1345 94),Z4614,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u44 Z2234 44),Z5582,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨Z2887,Z7094,Z2887,Z2887⟩⟩,⟨⟨Z764,Z4072,Z764,Z764⟩,⟨(R u94 Z1540 94),Z5033,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2402,Z5799,Z2402,Z2402⟩,⟨(R (R Z3103 u108 108) u116 116),Z7235,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3293,Z7432,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z977 91),Z4292,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1817,Z5278,Z1817,Z1817⟩,⟨(R u52 Z2649 52),Z6276,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3496,(R Z7662 u104 104),(R u1 Z411 1)⟩,⟨Z1201,Z4484,Z1201,Z1201⟩,⟨(R Z2009 u104 104),Z5467,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2807,(R Z6612 u104 104),Z2807,Z2807⟩⟩,⟨⟨Z647,Z3745,Z647,Z647⟩,⟨(R u91 Z1385 91),Z4660,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2284 37),Z5703,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2934 121),(R Z7137 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4126,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u27 Z1559 27),Z5083,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,Z5834,Z2433,Z2433⟩,⟨Z3172,Z7278,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3309,(R Z7466 u104 104),(R u65 Z129 65)⟩,⟨(R u68 Z1032 68),Z4332,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1879 37),Z5338,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2665 52),(R Z6364 u98 98),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z481,Z3568,(R Z7740 u98 98),Z481⟩,⟨(R u8 Z1218 8),Z4528,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2132 44),Z5491,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2839,(R Z7045 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z684,Z3816,Z684,Z684⟩,⟨(R u27 Z1403 27),Z4690,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2339,Z5750,Z2339,Z2339⟩,⟨(R u57 Z2951 57),Z7170,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z819,Z4168,Z819,Z819⟩,⟨(R u91 Z1598 91),Z5112,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2449,Z5866,Z2449,Z2449⟩,⟨Z3201,Z7308,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3260,(R Z7360 u98 98),(R u1 Z11 1)⟩,⟨Z908,Z4222,Z908,Z908⟩,⟨Z1649,Z5162,Z1649,Z1649⟩,⟨(R u121 Z2529 121),Z6146,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u8 (R u6 Z263 6) 8),Z3378,(R Z7526 u98 98),(R u8 (R u6 Z263 6) 8)⟩,⟨(R u6 Z1111 6),Z4388,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z1905,Z5394,Z1905,Z1905⟩,⟨Z2762,(R Z6463 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u27 Z531 27),Z3633,(R Z7805 u104 104),(R u27 Z531 27)⟩,⟨Z1254,Z4584,Z1254,Z1254⟩,⟨(R Z2221 u108 108),Z5546,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2867,Z7076,Z2867,Z2867⟩⟩,⟨⟨Z747,Z3879,Z747,Z747⟩,⟨(R u94 Z1528 94),Z4959,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2377,Z5779,Z2377,Z2377⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7206,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3277,(R Z7403 u104 104),(R u65 Z30 65)⟩,⟨Z934,Z4264,Z934,Z934⟩,⟨Z1737,Z5187,Z1737,Z1737⟩,⟨(R (R Z2593 u98 98) u116 116),Z6212,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u8 (R u6 Z356 6) 8),Z3446,(R (R Z7644 u98 98) u104 104),(R u8 (R u6 Z356 6) 8)⟩,⟨Z1181,Z4442,Z1181,Z1181⟩,⟨(R u37 Z1969 37),Z5427,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2792,(R Z6546 u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u68 Z596 68),Z3689,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u94 Z1351 94),Z4624,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u44 Z2239 44),Z5610,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7112,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z771,Z4094,Z771,Z771⟩,⟨(R u94 Z1544 94),Z5066,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2407,Z5805,Z2407,Z2407⟩,⟨(R u57 Z3118 57),(R (R Z7249 u98 98) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3297,(R Z7447 u98 98),(R u1 Z99 1)⟩,⟨Z985,Z4302,Z985,Z985⟩,⟨(R u52 Z1821 52),Z5313,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2653 52),Z6304,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3519,Z7673,(R u65 Z441 65)⟩,⟨Z1205,Z4492,Z1205,Z1205⟩,⟨(R u8 Z2031 8),Z5474,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2815,(R Z6622 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z666,Z3750,Z666,Z666⟩,⟨(R u91 Z1390 91),Z4668,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),Z5712,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2938 121),(R Z7146 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4134,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1566 27),Z5087,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2437,Z5847,Z2437,Z2437⟩,⟨(R Z3183 u30 30),Z7285,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3313,Z7477,(R u68 Z181 68)⟩,⟨(R u21 Z1051 21),Z4344,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5361,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u52 Z2670 52),Z6378,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z488,Z3575,(R (R Z7746 u98 98) u104 104),Z488⟩,⟨Z1228,Z4538,Z1228,Z1228⟩,⟨Z2162,Z5495,Z2162,Z2162⟩,⟨Z2847,Z7052,Z2847,Z2847⟩⟩,⟨⟨Z698,Z3822,Z698,Z698⟩,⟨(R u91 Z1423 91),Z4704,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,Z5755,Z2345,Z2345⟩,⟨(R u57 Z2955 57),Z7176,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z826,Z4182,Z826,Z826⟩,⟨(R Z1628 u30 30),Z5135,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u44 Z2453 44),Z5872,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3205,Z7315,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3265,(R Z7374 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z4236,Z913,Z913⟩,⟨Z1659,Z5171,Z1659,Z1659⟩,⟨(R u52 Z2553 52),Z6161,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R u8 Z306 8),Z3394,Z7536,(R u8 Z306 8)⟩,⟨(R u94 Z1136 94),Z4400,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 (R u6 Z1909 6) 37),Z5403,(R u37 (R u6 Z1909 6) 37),(R u37 (R u6 Z1909 6) 37)⟩,⟨Z2771,Z6474,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z548 91),Z3641,(R Z7810 u104 104),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4595,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2226 44),Z5557,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u52 Z2871 52),Z7081,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z753,Z3883,Z753,Z753⟩,⟨(R u94 Z1532 94),Z5013,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2381,Z5784,Z2381,Z2381⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7212,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3281,Z7409,(R u65 Z34 65)⟩,⟨(R u27 Z945 27),Z4272,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1787,Z5191,Z1787,Z1787⟩,⟨Z2632,Z6240,Z2632,Z2632⟩⟩,⟨⟨(R u8 Z363 8),Z3460,(R Z7650 u98 98),(R u8 Z363 8)⟩,⟨Z1193,Z4456,Z1193,Z1193⟩,⟨(R u37 Z1973 37),Z5454,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2797,(R Z6560 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R Z614 u108 108),Z3694,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1377 27),Z4640,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2243 44),Z5670,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7117,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z775,Z4104,Z775,Z775⟩,⟨(R u94 Z1548 94),Z5074,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2418,Z5811,Z2418,Z2418⟩,⟨(R u121 Z3138 121),(R Z7255 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3301,(R Z7452 u98 98),(R u1 Z104 1)⟩,⟨(R u52 Z1004 52),Z4314,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u44 Z1829 44),Z5321,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u52 Z2657 52),(R Z6320 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z455,Z3525,Z7679,Z455⟩,⟨(R u8 Z1209 8),Z4504,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2100 121),Z5478,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2826,Z6664,Z2826,Z2826⟩⟩,⟨⟨Z671,Z3756,Z671,Z671⟩,⟨Z1394,Z4676,Z1394,Z1394⟩,⟨(R u101 Z2311 101),Z5734,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2942 121),(R Z7151 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z804,Z4146,Z804,Z804⟩,⟨(R u91 Z1584 91),Z5095,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2441 44),Z5851,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3192,Z7292,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3317,Z7486,(R (R u68 Z188 68) u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4354,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z5373,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2700,Z6390,Z2700,Z2700⟩⟩,⟨⟨Z499,Z3593,(R Z7760 u98 98),Z499⟩,⟨Z1234,Z4546,Z1234,Z1234⟩,⟨(R (R Z2167 u98 98) u108 108),Z5503,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2854,(R Z7058 u98 98),Z2854,Z2854⟩⟩,⟨⟨Z704,Z3830,Z704,Z704⟩,⟨(R u91 Z1427 91),Z4714,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2353,Z5760,Z2353,Z2353⟩,⟨(R u121 Z2975 121),Z7185,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z830,Z4194,Z830,Z830⟩,⟨(R Z1632 u30 30),Z5145,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2465,Z6112,Z2465,Z2465⟩,⟨Z3234,Z7334,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3269,Z7387,(R u65 Z22 65)⟩,⟨Z922,Z4244,Z922,Z922⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5177,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2561,Z6180,Z2561,Z2561⟩⟩,⟨⟨(R Z326 u5 5),Z3417,(R Z7544 u104 104),(R Z326 u5 5)⟩,⟨(R u21 Z1151 21),Z4410,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1913 37),Z5409,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2777,Z6486,Z2777,Z2777⟩⟩,⟨⟨(R u91 Z557 91),Z3647,(R Z7817 u104 104),(R u91 Z557 91)⟩,⟨(R Z1329 u30 30),Z4604,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u44 Z2230 44),Z5572,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2875,(R Z7087 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z758,Z4052,Z758,Z758⟩,⟨(R u94 Z1536 94),Z5022,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2389,Z5793,Z2389,Z2389⟩,⟨(R (R Z3099 u108 108) u116 116),Z7229,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3285,(R Z7426 u104 104),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z967 91),Z4284,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1812,Z5214,Z1812,Z1812⟩,⟨(R Z2644 u116 116),(R Z6256 u98 98),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u8 Z373 8),Z3488,Z7655,(R u8 Z373 8)⟩,⟨(R Z1197 u85 85),Z4468,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1997 101),Z5462,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2803,(R Z6572 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z634,Z3727,Z634,Z634⟩,⟨(R u91 Z1381 91),Z4650,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2249 44),Z5677,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z2930 121),(R Z7132 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4116,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u94 Z1552 94),Z5078,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2429,Z5820,Z2429,Z2429⟩,⟨(R u121 Z3150 121),(R Z7267 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3305,Z7460,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1021 68),Z4322,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z5333,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u52 Z2661 52),Z6340,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z472,Z3545,Z7687,Z472⟩,⟨Z1214,Z4516,Z1214,Z1214⟩,⟨Z2112,Z5487,Z2112,Z2112⟩,⟨Z2831,Z7038,Z2831,Z2831⟩⟩,⟨⟨(R u6 Z676 6),Z3810,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u27 Z1398 27),Z4683,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),Z5739,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2946,Z7162,Z2946,Z2946⟩⟩,⟨⟨Z810,Z4160,Z810,Z810⟩,⟨(R u91 Z1591 91),Z5100,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2445,Z5857,Z2445,Z2445⟩,⟨(R u94 Z3197 94),(R Z7299 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3327,(R Z7504 u104 104),(R (R u68 Z192 68) u72 72)⟩,⟨(R u21 Z1096 21),Z4360,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1896 101),Z5379,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6400,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z507,Z3614,(R Z7767 u98 98),Z507⟩,⟨Z1242,Z4556,Z1242,Z1242⟩,⟨(R u44 Z2175 44),Z5507,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2858,Z7065,Z2858,Z2858⟩⟩,⟨⟨(R u94 Z713 94),Z3854,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1446,Z4722,Z1446,Z1446⟩,⟨Z2366,Z5765,Z2366,Z2366⟩,⟨(R u121 Z2979 121),Z7190,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4202,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1640,Z5151,Z1640,Z1640⟩,⟨(R (R Z2483 u104 104) u108 108),Z6124,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3240,Z7340,Z3240,Z3240⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3257,(R Z7356 u98 98),(R u1 Z6 1)⟩,⟨Z898,Z4212,Z898,Z898⟩,⟨(R u94 Z1646 94),Z5158,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2516 121),Z6136,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u8 (R u6 Z259 6) 8),Z3373,(R Z7522 u98 98),(R u8 (R u6 Z259 6) 8)⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4378,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1902 101),Z5388,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,Z6460,Z2753,Z2753⟩⟩,⟨⟨Z512,Z3619,(R Z7775 u104 104),Z512⟩,⟨(R Z1251 u72 72),Z4572,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2217 u108 108),Z5540,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u52 Z2864 52),(R Z7072 u98 98),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z728,Z3874,Z728,Z728⟩,⟨(R u94 Z1483 94),Z4732,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2372,Z5774,Z2372,Z2372⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7200,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3274,Z7399,(R u65 Z27 65)⟩,⟨Z931,Z4256,Z931,Z931⟩,⟨Z1733,Z5183,Z1733,Z1733⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z6202 u104 104),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩⟩,⟨⟨(R Z350 u72 72),Z3441,Z7558,(R Z350 u72 72)⟩,⟨(R u21 Z1164 21),Z4428,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1960 37),Z5417,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2784,(R Z6536 u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u44 Z578 44),Z3666,Z7848,(R u44 Z578 44)⟩,⟨(R u94 Z1346 94),Z4616,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u44 Z2235 44),Z5583,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2889,(R Z7108 u98 98),Z2889,Z2889⟩⟩,⟨⟨Z765,Z4076,Z765,Z765⟩,⟨(R u94 Z1541 94),Z5039,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2403,Z5800,Z2403,Z2403⟩,⟨Z3105,Z7236,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3294,Z7433,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z979 91),Z4296,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1818,Z5294,Z1818,Z1818⟩,⟨(R u52 Z2650 52),Z6294,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3510,(R Z7664 u104 104),(R u1 Z417 1)⟩,⟨Z1202,Z4486,Z1202,Z1202⟩,⟨(R u8 Z2021 8),Z5468,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2808,(R Z6618 u104 104),Z2808,Z2808⟩⟩,⟨⟨Z650,Z3746,Z650,Z650⟩,⟨(R u91 Z1387 91),Z4662,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),Z5705,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2935 121),Z7142,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z789,Z4128,Z789,Z789⟩,⟨(R u27 Z1560 27),Z5084,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,Z5837,Z2434,Z2434⟩,⟨(R Z3180 u30 30),Z7280,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3310,(R Z7467 u104 104),(R u65 Z130 65)⟩,⟨(R Z1037 u116 116),Z4334,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1880 37),Z5339,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u52 Z2666 52),Z6366,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z483,Z3569,(R (R Z7742 u98 98) u104 104),Z483⟩,⟨(R u8 Z1220 8),Z4530,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u44 Z2133 44),Z5492,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2840,Z7047,Z2840,Z2840⟩⟩,⟨⟨(R u6 Z686 6),Z3817,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u27 Z1404 27),Z4692,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,Z5751,Z2341,Z2341⟩,⟨(R u57 Z2952 57),Z7171,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z822,Z4176,Z822,Z822⟩,⟨Z1606,Z5128,Z1606,Z1606⟩,⟨Z2450,Z5869,Z2450,Z2450⟩,⟨(R u94 Z3202 94),(R Z7310 u98 98),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3262,(R Z7362 u104 104),(R u1 Z15 1)⟩,⟨Z909,Z4226,Z909,Z909⟩,⟨Z1651,Z5163,Z1651,Z1651⟩,⟨Z2537,Z6148,Z2537,Z2537⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z3380,(R Z7528 u98 98),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u6 Z1114 6),Z4394,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u37 Z1906 37),Z5399,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2764,(R Z6464 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z541 91),Z3635,(R Z7806 u104 104),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4588,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z5552,Z2222,Z2222⟩,⟨Z2868,Z7077,Z2868,Z2868⟩⟩,⟨⟨Z749,Z3880,Z749,Z749⟩,⟨(R u94 Z1529 94),Z4960,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2378,Z5780,Z2378,Z2378⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7207 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3278,Z7405,(R u65 Z31 65)⟩,⟨Z935,Z4268,Z935,Z935⟩,⟨Z1765,Z5188,Z1765,Z1765⟩,⟨Z2594,Z6222,Z2594,Z2594⟩⟩,⟨⟨(R u8 (R u6 Z357 6) 8),Z3447,(R Z7646 u98 98),(R u8 (R u6 Z357 6) 8)⟩,⟨Z1182,Z4444,Z1182,Z1182⟩,⟨(R u37 Z1970 37),Z5428,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2793,(R Z6550 u98 98),Z2793,Z2793⟩⟩,⟨⟨(R u68 Z602 68),Z3690,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u94 Z1352 94),Z4626,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u44 Z2240 44),Z5611,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R Z2907 u116 116),Z7113,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z772,Z4096,Z772,Z772⟩,⟨(R u94 Z1545 94),Z5070,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2414,Z5807,Z2414,Z2414⟩,⟨(R u57 Z3124 57),(R Z7251 u98 98),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3298,(R Z7448 u98 98),(R u1 Z100 1)⟩,⟨Z989,Z4304,Z989,Z989⟩,⟨(R u44 Z1823 44),Z5317,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u52 Z2654 52),(R Z6310 u98 98),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3521,Z7675,(R u65 Z443 65)⟩,⟨Z1206,Z4496,Z1206,Z1206⟩,⟨Z2032,Z5475,Z2032,Z2032⟩,⟨Z2817,(R Z6624 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z668,Z3752,Z668,Z668⟩,⟨(R u91 Z1391 91),Z4670,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2304 101),Z5713,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2939 121),(R Z7147 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4136,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1570 27),Z5088,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2438,Z5848,Z2438,Z2438⟩,⟨(R Z3184 u30 30),Z7286,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3314,Z7478,(R u68 Z182 68)⟩,⟨(R u21 Z1057 21),Z4346,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1889 101),Z5366,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2671 52),Z6380,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z495,Z3578,(R (R Z7747 u98 98) u104 104),Z495⟩,⟨Z1229,Z4540,Z1229,Z1229⟩,⟨(R (R Z2164 u98 98) u108 108),Z5496,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2850,Z7053,Z2850,Z2850⟩⟩,⟨⟨(R u94 Z700 94),Z3823,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1424 91),Z4708,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,Z5756,Z2348,Z2348⟩,⟨(R u57 Z2956 57),(R Z7178 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4184,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1629 u30 30),Z5139,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u44 Z2454 44),Z5907,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3211,Z7317,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3266,(R Z7375 u104 104),(R u65 Z19 65)⟩,⟨Z918,Z4238,Z918,Z918⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5172,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2554 52),Z6164,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u8 Z308 8),Z3395,(R Z7540 u104 104),(R u8 Z308 8)⟩,⟨(R u94 Z1139 94),Z4404,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1910 37),Z5404,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2774,Z6476,Z2774,Z2774⟩⟩,⟨⟨(R u91 Z550 91),Z3642,(R Z7811 u104 104),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4596,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2227 44),Z5568,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u52 Z2872 52),Z7083,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z754,Z3886,Z754,Z754⟩,⟨(R u94 Z1533 94),Z5014,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2382,Z5789,Z2382,Z2382⟩,⟨Z3052,Z7213,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z35,Z3282,Z7410,Z35⟩,⟨(R u27 Z954 27),Z4276,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1788,Z5192,Z1788,Z1788⟩,⟨Z2639,Z6246,Z2639,Z2639⟩⟩,⟨⟨(R u8 (R u6 Z367 6) 8),Z3463,(R Z7651 u98 98),(R u8 (R u6 Z367 6) 8)⟩,⟨Z1194,Z4460,Z1194,Z1194⟩,⟨(R u37 Z1974 37),Z5457,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2800,(R Z6562 u98 98),Z2800,Z2800⟩⟩,⟨⟨Z618,Z3696,Z618,Z618⟩,⟨(R u91 Z1378 91),Z4644,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2244 44),Z5672,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7128 u98 98),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z776,Z4108,Z776,Z776⟩,⟨(R u94 Z1549 94),Z5075,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2420,Z5812,Z2420,Z2420⟩,⟨(R u121 Z3142 121),(R Z7257 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3302,(R Z7453 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1010 u4 4),Z4316,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u52 Z1830 52),Z5325,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2658 52),Z6328,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z459,Z3536,Z7680,Z459⟩,⟨(R u8 Z1211 8),Z4506,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u121 Z2102 121),Z5479,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2827,Z6710,Z2827,Z2827⟩⟩,⟨⟨Z672,Z3763,Z672,Z672⟩,⟨(R u27 Z1395 27),Z4678,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),Z5735,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2943 121),Z7158,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z806,Z4148,Z806,Z806⟩,⟨(R u91 Z1585 91),Z5097,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2442 44),Z5852,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u94 Z3193 94),Z7293,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3321,Z7488,(R (R u68 Z189 68) u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4355,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1893 101),Z5376,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2703 37),Z6392,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z501,Z3595,(R Z7761 u98 98),Z501⟩,⟨Z1236,Z4548,Z1236,Z1236⟩,⟨(R Z2168 u98 98),Z5504,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2855,(R Z7060 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u94 Z707 94),Z3833,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1428 91),Z4716,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2354,Z5761,Z2354,Z2354⟩,⟨(R u121 Z2976 121),Z7186,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4196,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u94 Z1634 94),Z5148,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2471,Z6114,Z2471,Z2471⟩,⟨Z3236,(R Z7335 u104 104),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3270,Z7390,(R u65 Z23 65)⟩,⟨Z924,Z4246,Z924,Z924⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5178,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2574,Z6186,Z2574,Z2574⟩⟩,⟨⟨Z346,Z3420,(R Z7545 u104 104),Z346⟩,⟨(R u21 Z1152 21),Z4412,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 (R u6 Z1914 6) 37),Z5412,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨Z2778,Z6488,Z2778,Z2778⟩⟩,⟨⟨(R u91 Z558 91),Z3649,Z7836,(R u91 Z558 91)⟩,⟨(R Z1330 u30 30),Z4608,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u44 Z2231 44),Z5573,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u52 Z2876 52),Z7089,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z759,Z4060,Z759,Z759⟩,⟨(R u94 Z1537 94),Z5023,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2392,Z5795,Z2392,Z2392⟩,⟨(R Z3100 u116 116),(R Z7230 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3289,Z7428,(R u1 Z43 1)⟩,⟨(R u91 Z970 91),Z4286,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1813,Z5215,Z1813,Z1813⟩,⟨(R Z2645 u116 116),(R Z6262 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3491,Z7657,(R u8 (R Z378 u4 4) 8)⟩,⟨(R Z1198 u85 85),Z4470,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1998 101),Z5463,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2804,(R Z6606 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R Z640 u5 5),Z3729,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1382 91),Z4652,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2276,Z5678,Z2276,Z2276⟩,⟨(R u121 Z2931 121),(R Z7134 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z780,Z4120,Z780,Z780⟩,⟨Z1553,Z5079,Z1553,Z1553⟩,⟨Z2430,Z5821,Z2430,Z2430⟩,⟨Z3155,(R Z7269 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3306,(R Z7462 u104 104),(R u65 Z125 65)⟩,⟨Z1026,Z4324,Z1026,Z1026⟩,⟨(R u37 Z1873 37),Z5334,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u52 Z2662 52),Z6354,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z475,Z3563,(R (R Z7733 u98 98) u104 104),Z475⟩,⟨(R u8 Z1215 8),Z4520,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2117,Z5488,Z2117,Z2117⟩,⟨Z2832,Z7039,Z2832,Z2832⟩⟩,⟨⟨Z678,Z3811,Z678,Z678⟩,⟨(R u27 Z1399 27),Z4684,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),Z5747,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2947 57),Z7164,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z813,Z4162,Z813,Z813⟩,⟨(R u91 Z1592 91),Z5101,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2446 44),Z5863,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3198,Z7301,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3337,Z7506,(R (R u68 Z193 68) u72 72)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z4362,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u101 Z1897 101),Z5382,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2729 101),(R Z6453 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z508,Z3615,(R Z7770 u104 104),Z508⟩,⟨Z1245,Z4560,Z1245,Z1245⟩,⟨Z2196,Z5508,Z2196,Z2196⟩,⟨Z2859,Z7066,Z2859,Z2859⟩⟩,⟨⟨(R u94 Z716 94),Z3861,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1447,Z4724,Z1447,Z1447⟩,⟨Z2367,Z5768,Z2367,Z2367⟩,⟨(R u121 Z2980 121),(R Z7192 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4204,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1642,Z5152,Z1642,Z1642⟩,⟨(R Z2484 u108 108),(R Z6129 u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3245,Z7341,Z3245,Z3245⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3258,(R Z7357 u98 98),(R u1 Z9 1)⟩,⟨Z901,Z4216,Z901,Z901⟩,⟨(R u94 Z1647 94),Z5159,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u121 Z2523 121),(R Z6138 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u8 (R u6 Z261 6) 8),Z3375,(R (R Z7523 u98 98) u104 104),(R u8 (R u6 Z261 6) 8)⟩,⟨(R u6 Z1107 6),Z4380,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u101 Z1903 101),Z5389,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2758,(R Z6461 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u27 Z518 27),Z3620,Z7789,(R u27 Z518 27)⟩,⟨(R Z1252 u72 72),Z4576,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2219 u108 108),Z5541,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u52 Z2865 52),Z7073,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z739,Z3875,Z739,Z739⟩,⟨(R Z1499 u85 85),Z4917,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2374,Z5775,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7203,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3275,(R Z7401 u98 98),(R u65 Z28 65)⟩,⟨Z932,Z4258,Z932,Z932⟩,⟨Z1734,Z5184,Z1734,Z1734⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6204 u104 104),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨Z352,Z3443,Z7566,Z352⟩,⟨Z1173,Z4432,Z1173,Z1173⟩,⟨(R u37 Z1961 37),Z5420,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2790,(R (R Z6538 u98 98) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R Z586 u4 4),Z3668,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1347,Z4620,Z1347,Z1347⟩,⟨(R u44 Z2236 44),Z5584,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2894,Z7109,Z2894,Z2894⟩⟩,⟨⟨Z768,Z4080,Z768,Z768⟩,⟨(R u94 Z1542 94),Z5043,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2404,Z5803,Z2404,Z2404⟩,⟨(R u57 Z3106 57),Z7237,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3295,(R Z7444 u98 98),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z4298,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1819,Z5296,Z1819,Z1819⟩,⟨(R u52 Z2651 52),Z6296,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3512,(R Z7665 u104 104),(R u65 Z434 65)⟩,⟨Z1203,Z4488,Z1203,Z1203⟩,⟨(R u8 Z2029 8),Z5469,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2811,(R Z6620 u104 104),Z2811,Z2811⟩⟩,⟨⟨Z657,Z3747,Z657,Z657⟩,⟨(R u91 Z1388 91),Z4664,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2287 37),Z5710,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2936 121),Z7143,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4130,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1564 27),Z5085,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,Z5838,Z2435,Z2435⟩,⟨(R Z3181 u30 30),Z7281,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3311,Z7474,(R u68 Z175 68)⟩,⟨(R u21 Z1044 21),Z4336,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1883 37),Z5354,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u52 Z2667 52),(R Z6370 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z484,Z3570,(R (R Z7743 u98 98) u104 104),Z484⟩,⟨(R u8 Z1221 8),Z4532,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2135,Z5493,Z2135,Z2135⟩,⟨Z2841,Z7050,Z2841,Z2841⟩⟩,⟨⟨(R u6 Z689 6),Z3818,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u91 Z1421 91),Z4696,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,Z5752,Z2342,Z2342⟩,⟨(R u57 Z2953 57),Z7172,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4178,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1626,Z5129,Z1626,Z1626⟩,⟨Z2451,Z5870,Z2451,Z2451⟩,⟨(R u94 Z3203 94),(R Z7312 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3263,(R Z7371 u104 104),(R u1 Z16 1)⟩,⟨Z910,Z4230,Z910,Z910⟩,⟨Z1652,Z5165,Z1652,Z1652⟩,⟨Z2541,Z6152,Z2541,Z2541⟩⟩,⟨⟨Z300,Z3382,(R Z7529 u98 98),Z300⟩,⟨(R u94 Z1132 94),Z4396,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1907 37),Z5400,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2766,Z6470,Z2766,Z2766⟩⟩,⟨⟨(R u91 Z544 91),Z3637,(R Z7807 u104 104),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4592,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2224 44),Z5555,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2869,Z7079,Z2869,Z2869⟩⟩,⟨⟨Z751,Z3881,Z751,Z751⟩,⟨(R u94 Z1530 94),Z5005,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2379,Z5782,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7209,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3279,Z7406,(R u65 Z32 65)⟩,⟨Z936,Z4270,Z936,Z936⟩,⟨Z1773,Z5189,Z1773,Z1773⟩,⟨(R u52 Z2597 52),Z6224,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u8 Z361 8),Z3449,(R Z7647 u98 98),(R u8 Z361 8)⟩,⟨Z1183,Z4446,Z1183,Z1183⟩,⟨(R u37 Z1971 37),Z5429,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2794,(R Z6552 u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u68 Z605 68),Z3691,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1357,Z4628,Z1357,Z1357⟩,⟨(R u44 Z2241 44),Z5663,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7115,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z773,Z4098,Z773,Z773⟩,⟨(R u94 Z1546 94),Z5072,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2415,Z5808,Z2415,Z2415⟩,⟨(R u121 Z3132 121),(R Z7252 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3299,(R Z7450 u98 98),(R u1 Z101 1)⟩,⟨(R u52 Z993 52),Z4308,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u52 Z1824 52),Z5318,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2655 52),(R Z6312 u98 98),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3522,Z7676,(R u65 Z447 65)⟩,⟨(R u8 Z1207 8),Z4500,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2093 121),Z5476,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2821,(R Z6626 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z669,Z3753,Z669,Z669⟩,⟨(R u91 Z1392 91),Z4672,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2307 101),Z5718,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2940 121),(R Z7149 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4140,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1571 27),Z5092,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2439,Z5849,Z2439,Z2439⟩,⟨Z3187,Z7290,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3315,Z7480,(R u68 Z183 68)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4348,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1890 101),Z5370,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2672 52),Z6382,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z497,Z3589,(R Z7756 u98 98),Z497⟩,⟨Z1231,Z4542,Z1231,Z1231⟩,⟨(R (R Z2165 u98 98) u108 108),Z5499,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2852,Z7054,Z2852,Z2852⟩⟩,⟨⟨Z701,Z3824,Z701,Z701⟩,⟨(R u91 Z1425 91),Z4710,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2350,Z5757,Z2350,Z2350⟩,⟨(R u121 Z2973 121),(R Z7180 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4188,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1630 u30 30),Z5141,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2455,Z6102,Z2455,Z2455⟩,⟨Z3219,Z7318,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3267,(R Z7376 u104 104),(R u65 Z20 65)⟩,⟨Z920,Z4240,Z920,Z920⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5174,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2557 52),Z6176,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R u8 Z309 8),Z3397,(R Z7541 u104 104),(R u8 Z309 8)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4406,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1911 37),Z5405,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2775,Z6482,Z2775,Z2775⟩⟩,⟨⟨(R u91 Z554 91),Z3644,(R Z7815 u104 104),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4598,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2228 44),Z5569,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨Z2873,(R Z7085 u98 98),Z2873,Z2873⟩⟩,⟨⟨Z755,Z3891,Z755,Z755⟩,⟨(R u94 Z1534 94),Z5018,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2383,Z5790,Z2383,Z2383⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7214,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3283,(R Z7424 u98 98),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z956 27),Z4278,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1799,Z5194,Z1799,Z1799⟩,⟨(R Z2641 u116 116),Z6248,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u8 (R u6 Z368 6) 8),Z3465,(R Z7652 u104 104),(R u8 (R u6 Z368 6) 8)⟩,⟨(R Z1195 u85 85),Z4462,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1995 101),Z5460,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2801,(R Z6564 u98 98),Z2801,Z2801⟩⟩,⟨⟨Z621,Z3719,Z621,Z621⟩,⟨(R u91 Z1379 91),Z4646,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2245 44),Z5673,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 Z2915 57),(R (R Z7129 u98 98) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,⟨(R u94 Z1550 94),Z5076,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2421,Z5814,Z2421,Z2421⟩,⟨(R u121 Z3143 121),Z7259,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3303,Z7458,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1016,Z4318,Z1016,Z1016⟩,⟨(R u52 (R u44 Z1832 44) 52),Z5328,(R u52 (R u44 Z1832 44) 52),(R u52 (R u44 Z1832 44) 52)⟩,⟨(R u52 Z2659 52),Z6332,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z465,Z3539,Z7681,Z465⟩,⟨Z1212,Z4508,Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z5481,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2829,Z6712,Z2829,Z2829⟩⟩,⟨⟨(R u6 Z673 6),Z3795,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u27 Z1396 27),Z4680,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),Z5736,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2944 121),Z7160,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z807,Z4154,Z807,Z807⟩,⟨(R u91 Z1586 91),Z5098,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2443,Z5853,Z2443,Z2443⟩,⟨(R u94 Z3194 94),Z7295,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3325,(R Z7502 u98 98),(R (R u68 Z190 68) u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4356,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z5377,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6394,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z504,Z3596,(R Z7762 u98 98),Z504⟩,⟨Z1238,Z4550,Z1238,Z1238⟩,⟨(R (R Z2169 u98 98) u108 108),Z5505,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2856,Z7062,Z2856,Z2856⟩⟩,⟨⟨(R u94 Z709 94),Z3835,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1429 91),Z4719,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2355,Z5762,Z2355,Z2355⟩,⟨(R u121 Z2977 121),Z7187,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4198,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1635 94),Z5149,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2477,Z6116,Z2477,Z2477⟩,⟨Z3237,Z7337,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3271,Z7395,(R u65 Z24 65)⟩,⟨Z925,Z4248,Z925,Z925⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5179,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2585,Z6188,Z2585,Z2585⟩⟩,⟨⟨(R Z347 u72 72),Z3432,Z7552,(R Z347 u72 72)⟩,⟨Z1154,Z4414,Z1154,Z1154⟩,⟨(R u37 (R u6 Z1915 6) 37),Z5413,(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨Z2779,Z6490,Z2779,Z2779⟩⟩,⟨⟨Z560,Z3661,Z7840,Z560⟩,⟨(R Z1332 u30 30),Z4610,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u44 Z2232 44),Z5574,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u52 Z2877 52),Z7092,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z760,Z4064,Z760,Z760⟩,⟨(R u94 Z1538 94),Z5026,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2394,Z5796,Z2394,Z2394⟩,⟨(R Z3101 u108 108),Z7232,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3291,Z7429,(R u1 Z44 1)⟩,⟨(R u91 Z971 91),Z4288,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1814,Z5221,Z1814,Z1814⟩,⟨Z2646,(R Z6263 u104 104),Z2646,Z2646⟩⟩,⟨⟨Z406,Z3493,Z7659,Z406⟩,⟨Z1199,Z4472,Z1199,Z1199⟩,⟨(R u101 Z1999 101),Z5464,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2805,(R Z6608 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R Z642 u5 5),Z3742,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1383 91),Z4656,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2278 37),Z5689,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2932 121),(R Z7135 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z783,Z4122,Z783,Z783⟩,⟨(R u27 Z1554 27),Z5081,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,Z5828,Z2431,Z2431⟩,⟨Z3158,(R Z7270 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3307,(R Z7463 u104 104),(R u65 Z126 65)⟩,⟨(R u68 Z1027 68),Z4326,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1875 37),Z5335,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u52 Z2663 52),Z6356,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z478,Z3564,(R Z7736 u98 98),Z478⟩,⟨Z1216,Z4524,Z1216,Z1216⟩,⟨(R u44 Z2128 44),Z5489,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2834,Z7041,Z2834,Z2834⟩⟩,⟨⟨(R u6 Z680 6),Z3813,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u27 Z1400 27),Z4686,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,Z5748,Z2325,Z2325⟩,⟨(R u57 Z2949 57),Z7165,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z815,Z4164,Z815,Z815⟩,⟨(R u91 Z1596 91),Z5106,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u44 Z2447 44),Z5864,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u94 Z3199 94),Z7304,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3339,Z7507,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1099 21),Z4364,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),Z5383,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2732 101),(R Z6454 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z509,Z3616,(R Z7771 u104 104),Z509⟩,⟨(R Z1248 u72 72),Z4564,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2207,Z5529,Z2207,Z2207⟩,⟨(R u52 Z2860 52),Z7067,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R Z719 u70 70),Z3866,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1470 u30 30),Z4726,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2368,Z5770,Z2368,Z2368⟩,⟨(R u121 Z2981 121),(R Z7194 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z883,Z4206,Z883,Z883⟩,⟨(R u94 Z1643 94),Z5153,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2485 u104 104),(R Z6130 u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3246,Z7342,Z3246,Z3246⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39089 ok39089)
