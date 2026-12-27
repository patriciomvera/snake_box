import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s26364 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 53328528777241) (lf 7084333436405832597532) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311901) (lf 1071931485487415304) (lf 68723839311901) (lf 68723839311901)) (lf 131956832239784)) (node (node (lf 7527046286980775231620) (lf 1135014318682636312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15503515783) (lf 8855220874082240544808) (lf 15503515783) (lf 15503515783)) (node (lf 12953559225) (lf 8781343811501069385742) (lf 12953559225) (lf 12953559225)) (lf 8121131109)) (node (node (lf 117108525703317) (lf 878300895061114926) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403519221927) (lf 882803942382665736) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731143) (lf 8781442897289941483546) (lf 7449731143) (lf 7449731143)) (lf 17114816751)) (node (node (lf 33537051025421) (lf 1144052856904466556) (lf 33537051025421) (lf 33537051025421)) (node (lf 466983) (lf 16577331248) (lf 466983) (lf 466983)) (node (lf 1794203) (lf 8781641067768174051376) (lf 1794203) (lf 1794203)) (lf 3244321))) (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 12953329817) (lf 8412553052910864777244) (lf 12953329817) (lf 12953329817)) (node (lf 106115557073053) (lf 666609715362562060) (lf 106115557073053) (lf 106115557073053)) (lf 69826438291503)) (node (node (lf 10805698697) (lf 85771235885084) (lf 10805698697) (lf 10805698697)) (node (lf 101716705222821) (lf 8855247897879028072492) (lf 101716705222821) (lf 101716705222821)) (node (lf 1459221260487139394) (lf 114358739402766) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 991351)) (node (node (lf 10671562903) (lf 1135014320561684532) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446959) (lf 1071955127001006092) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 8781641055673546145818) (lf 14430150867) (lf 14430150867)) (lf 17047617728)) (node (node (lf 121506840682651) (lf 6641584554839210524696) (lf 121506840682651) (lf 121506840682651)) (node (lf 1368215) (lf 114361222430790) (lf 1368215) (lf 1368215)) (node (lf 995415378645057692) (lf 114362363281476) (lf 995415378645057692) (lf 995415378645057692)) (lf 3309867))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 10773132750418941878306) (lf 85769960816668) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 8523341883) (lf 7674566187574735667212) (lf 8523341883) (lf 8523341883)) (lf 202317723713616)) (node (node (lf 792721504878035080) (lf 1026927928028200990) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 1342130966965354530) (lf 810743596881182766) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 180325276237892) (lf 8781370836397368541204) (lf 180325276237892) (lf 180325276237892)) (lf 8523833451)) (node (node (lf 10268893321) (lf 1080971125838446656) (lf 10268893321) (lf 10268893321)) (node (lf 11879686313) (lf 846775146168942612) (lf 11879686313) (lf 11879686313)) (node (lf 117112149942421) (lf 936836688792567840) (lf 117112149942421) (lf 117112149942421)) (lf 3244301)) (node (node (lf 8117288054694580748428) (lf 83570937561112) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12416622745) (lf 1112519963803762768) (lf 12416622745) (lf 12416622745)) (lf 193520556703776) (lf 3359035))) (node (node (node (lf 92919001325703) (lf 3506559) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412526037914533249156) (lf 810734800788160542) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356162593) (lf 936825693676290060) (lf 35738356162593) (lf 35738356162593)) (lf 1007699)) (node (node (lf 46730922074131) (lf 1135014319756378152) (lf 46730922074131) (lf 46730922074131)) (node (lf 103915460010125) (lf 98964100350004) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925315) (lf 120956211920916) (lf 1925315) (lf 1925315)) (lf 14020088513050675216444)) (node (node (lf 10404369013426501156891) (lf 131954482479200) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 64324987297813) (lf 16577151002) (lf 64324987297813) (lf 64324987297813)) (node (lf 1753300) (lf 8117504231320823922724) (lf 1753300) (lf 1753300)) (lf 3408153)) (node (node (lf 87421577519247) (lf 756690507358601244) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126003273486450842) (lf 8781370829800298774536) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16443547813) (lf 3342661)))) (node (node (node (node (lf 1161964990027153414) (lf 3277149) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 10625756950164884652056) (lf 8855220867485170778140) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95509714830349899919622172) (lf 120955406614536) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16107995304)) (node (node (lf 1216014782356905990) (lf 878294296783290396) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 26940786663433) (lf 1080956277062631464) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953526433) (lf 8781370833098833657870) (lf 12953526433) (lf 12953526433)) (lf 8389566549)) (node (node (lf 117110136348821) (lf 107214061436974) (lf 117110136348821) (lf 117110136348821)) (node (lf 131404458745999) (lf 936847137911209992) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730831) (lf 103364428267546) (lf 16040730831) (lf 16040730831)) (lf 17114718399)) (node (node (lf 33537319477269) (lf 7084252369413516525592) (lf 33537319477269) (lf 33537319477269)) (node (lf 319511) (lf 16577429564) (lf 319511) (lf 319511)) (node (lf 53332555817045) (lf 107764756545596) (lf 53332555817045) (lf 53332555817045)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 9371783744745506291740) (lf 319523) (lf 319523)) (node (lf 139100905971885) (lf 8781316788803793485836) (lf 139100905971885) (lf 139100905971885)) (lf 110621361578709332299202606)) (node (node (lf 14027071631) (lf 1080949681804935196) (lf 14027071631) (lf 14027071631)) (node (lf 12416524453) (lf 8855274919476792344620) (lf 12416524453) (lf 12416524453)) (node (lf 954875284410613892) (lf 130851414065166) (lf 954875284410613892) (lf 954875284410613892)) (lf 2089207)) (node (node (lf 14429642887) (lf 107214866743354) (lf 14429642887) (lf 14429642887)) (node (lf 62126769446953) (lf 806232303759261710) (lf 62126769446953) (lf 62126769446953)) (node (lf 8043744303020015894674) (lf 792721500045443104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227907)) (node (node (lf 103914386186381) (lf 7084324427007554584600) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543157) (lf 135804450734150) (lf 4362543157) (lf 4362543157)) (node (lf 1135028616360984732) (lf 130855037943876) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3244337))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 125905424130211) (lf 9298185919634883772444) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575611) (lf 7674584201973245181964) (lf 12953575611) (lf 12953575611)) (lf 1974511)) (node (node (lf 936845490254889096) (lf 1135014319085289502) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 4094042157) (lf 954858784957300782) (lf 4094042157) (lf 4094042157)) (node (lf 876623) (lf 846758098504220692) (lf 876623) (lf 876623)) (lf 16980599019)) (node (node (lf 10268876937) (lf 116561319559252) (lf 10268876937) (lf 10268876937)) (node (lf 16174686377) (lf 936847138716516372) (lf 16174686377) (lf 16174686377)) (node (lf 16443416773) (lf 8117504229121800667168) (lf 16443416773) (lf 16443416773)) (lf 3162383)) (node (node (lf 8117414157133615890572) (lf 6420178592157042720796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 864792845361676440) (lf 7674476113383164837896) (lf 864792845361676440) (lf 864792845361676440)) (lf 15504023779) (lf 3309885))) (node (node (node (lf 756688309476966532) (lf 756688304778575896) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3154452519) (lf 864777996316704798) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238779568176) (lf 8117504218126684389388) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 2007267)) (node (node (lf 46731190542357) (lf 878304193461829676) (lf 46731190542357) (lf 46731190542357)) (node (lf 103365905588364) (lf 105561170116672) (lf 103365905588364) (lf 103365905588364)) (node (lf 8634058124478226382986) (lf 720660607472500762) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980598973)) (node (node (lf 8043492070650799079562) (lf 1035953271707844708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916265447573) (lf 936847139521822752) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 8117414165925346115632) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 12819095707) (lf 6641602571436743295004) (lf 12819095707) (lf 12819095707)) (node (lf 35738222026797) (lf 7674638242969750470664) (lf 35738222026797) (lf 35738222026797)) (lf 13208400242012121219142) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 6862999529118679597084) (lf 10805829789) (lf 10805829789)) (node (lf 106115557187741) (lf 639588117598289932) (lf 106115557187741) (lf 106115557187741)) (lf 1007723)) (node (node (lf 10671480967) (lf 878297595318222876) (lf 10671480967) (lf 10671480967)) (node (lf 10920688686960707141640) (lf 6862972516317008347180) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 565315) (lf 7231970431693979353102) (lf 565315) (lf 565315)) (lf 7852433461)) (node (node (lf 7822230218758660702340) (lf 878304193998700596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071961176731410574) (lf 12013600776) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 936833390257684506) (lf 16040714383) (lf 16040714383)) (lf 17114718399)) (node (node (lf 51131384602653) (lf 6641539518842936737816) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515687) (lf 936856486645727300) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 114361826410556) (lf 68725987057693) (lf 68725987057693)) (lf 3375401))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 1017911383462019235) (lf 954848889352650780) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401697948) (lf 693631313126834188) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 140203773452463)) (node (node (lf 14026907785) (lf 1134992877333479452) (lf 14026907785) (lf 14026907785)) (node (lf 12416524425) (lf 954857685445673004) (lf 12416524425) (lf 12416524425)) (node (lf 6912860231) (lf 693635711173345300) (lf 6912860231) (lf 6912860231)) (lf 1693419988264583224)) (node (node (lf 18143619751945) (lf 107214866939962) (lf 18143619751945) (lf 18143619751945)) (node (lf 11216124835161333678120) (lf 990890333842407438) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 64327672045589) (lf 7231970441589584003104) (lf 64327672045589) (lf 64327672045589)) (lf 3514795)) (node (node (lf 121506840682645) (lf 6641611576436974796824) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362543145) (lf 2023494) (lf 4362543145) (lf 4362543145)) (node (lf 139652608213150) (lf 14764703814) (lf 139652608213150) (lf 139652608213150)) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 125905692598437) (lf 1134992876326813724) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325103) (lf 8117360102938608271372) (lf 12819325103) (lf 12819325103)) (lf 16175194289)) (node (node (lf 10134659219) (lf 878300894658461736) (lf 10134659219) (lf 10134659219)) (node (lf 4094009357) (lf 1135002771931267118) (lf 4094009357) (lf 4094009357)) (node (lf 1679555) (lf 8117450179329202356244) (lf 1679555) (lf 1679555)) (lf 17114816731)) (node (node (lf 12416458905) (lf 116561319755860) (lf 12416458905) (lf 12416458905)) (node (lf 483379) (lf 16577101844) (lf 483379) (lf 483379)) (node (lf 134705007206549) (lf 130852622024736) (lf 134705007206549) (lf 134705007206549)) (lf 3293455)) (node (node (lf 10551681742394114621454) (lf 6346436651858344083484) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 8254873627) (lf 6936642379230459625480) (lf 8254873627) (lf 8254873627)) (lf 8634112179769926238370) (lf 3440961))) (node (node (node (lf 1155085) (lf 878300893584719896) (lf 1155085) (lf 1155085)) (node (lf 11342766243) (lf 86869472444446) (lf 11342766243) (lf 11342766243)) (node (lf 11806208974138999439392) (lf 8781641047976964751372) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 2056419)) (node (node (lf 10182981046451145187346) (lf 107213927219244) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3288719375) (lf 1135032458745249888) (lf 3288719375) (lf 3288719375)) (node (lf 14832738501) (lf 8781370839695903424538) (lf 14832738501) (lf 14832738501)) (lf 16980353213)) (node (node (lf 1286173) (lf 1144039662764933220) (lf 1286173) (lf 1286173)) (node (lf 134702859460757) (lf 16577200160) (lf 134702859460757) (lf 134702859460757)) (node (lf 6107586587) (lf 107763951239216) (lf 6107586587) (lf 6107586587)) (lf 3293467)) (node (node (lf 1318945) (lf 774704904257503260) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 103363220307976) (lf 68723570860085) (lf 68723570860085)) (lf 15504007335) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 12953329823) (lf 9297969746852769595420) (lf 12953329823) (lf 12953329823)) (node (lf 139100906021021) (lf 5682263784414951669772) (lf 139100906021021) (lf 139100906021021)) (lf 62129856929839)) (node (node (lf 9597722761) (lf 878307490923020316) (lf 9597722761) (lf 9597722761)) (node (lf 92919941079177) (lf 783720901215895596) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 8781532962685419290638) (lf 1728707) (lf 1728707)) (lf 16443547861)) (node (node (lf 2080579607) (lf 1026927929504596020) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365801) (lf 1112496869495832588) (lf 26941189365801) (lf 26941189365801)) (node (lf 7584096337) (lf 8117504225823265783834) (lf 7584096337) (lf 7584096337)) (lf 16980517057)) (node (node (lf 51131384569869) (lf 8855148807692109463576) (lf 51131384569869) (lf 51131384569869)) (node (lf 1466519) (lf 13154803780) (lf 1466519) (lf 1466519)) (node (lf 12839492372788973043740) (lf 990899676335620164) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 9298113862040845713436) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 8781343810401557757964) (lf 4362592303) (lf 4362592303)) (lf 9372026984762097385646)) (node (node (lf 11879587977) (lf 878300893987373086) (lf 11879587977) (lf 11879587977)) (node (lf 7181131823) (lf 1135001672419639340) (lf 7181131823) (lf 7181131823)) (node (lf 5436399685) (lf 720657308937617428) (lf 5436399685) (lf 5436399685)) (lf 8523849851)) (node (node (lf 10330428900450345582600) (lf 954870336271843392) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879702697) (lf 1071955127135223822) (lf 11879702697) (lf 11879702697)) (node (lf 14832804051) (lf 882793492593016864) (lf 14832804051) (lf 14832804051)) (lf 3211529)) (node (node (lf 121506572181645) (lf 8855247886883911794712) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639529) (lf 13960110160) (lf 8120639529) (lf 8120639529)) (node (lf 53332555735073) (lf 130855843250256) (lf 53332555735073) (lf 53332555735073)) (lf 3408183))) (node (node (node (lf 2751668233) (lf 3383707) (lf 2751668233) (lf 2751668233)) (node (lf 125906229436549) (lf 756691606870229022) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 103363488743436) (lf 17114325167) (lf 17114325167)) (lf 16174948529)) (node (node (lf 14161240211) (lf 107213658783784) (lf 14161240211) (lf 14161240211)) (node (lf 33538124849165) (lf 9297996781644673400884) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695939) (lf 9932685332) (lf 1695939) (lf 1695939)) (lf 9372081034554964132026)) (node (node (lf 32437673631771) (lf 117660831383638) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466531) (lf 936847139119169562) (lf 1466531) (lf 1466531)) (node (lf 1761491) (lf 96768029491236) (lf 1761491) (lf 1761491)) (lf 3227925)) (node (node (lf 10805829787) (lf 7822176177757792567324) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844221082) (lf 6936696422425988169736) (lf 855787295844221082) (lf 855787295844221082)) (lf 1603345245797105700) (lf 3178821))) (node (node (node (lf 147337511141389) (lf 107212585041944) (lf 147337511141389) (lf 147337511141389)) (node (lf 11745419427) (lf 774711501327269928) (lf 11745419427) (lf 11745419427)) (node (lf 12953575601) (lf 8781316789903305113614) (lf 12953575601) (lf 12953575601)) (lf 1728691)) (node (node (lf 99516071190675) (lf 107213927415852) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 806229004821676040) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 7231916395095520575514) (lf 1695823) (lf 1695823)) (lf 1720444884832141422)) (node (node (lf 51129505521691) (lf 131954482544752) (lf 51129505521691) (lf 51129505521691)) (node (lf 9002857885867424759956) (lf 990890335318802468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846135515) (lf 11811733552) (lf 16846135515) (lf 16846135515)) (lf 3490079)) (node (node (lf 35736342749209) (lf 9297933718055750565916) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221977645) (lf 107761266884616) (lf 35738221977645) (lf 35738221977645)) (lf 15504023721) (lf 3211601))))) (node (node (node (node (node (lf 286727) (lf 3490139) (lf 286727) (lf 286727)) (node (lf 53330676293661) (lf 7822203199355556839452) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570810925) (lf 8117504215927661133832) (lf 68723570810925) (lf 68723570810925)) (lf 131956832239784)) (node (node (lf 1171471) (lf 1144021517937393688) (lf 1171471) (lf 1171471)) (node (lf 8486285992611741450374) (lf 864783495485456424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559217) (lf 720654010402734094) (lf 12953559217) (lf 12953559217)) (lf 8121131093)) (node (node (lf 99516071190661) (lf 878304193596047406) (lf 99516071190661) (lf 99516071190661)) (node (lf 131404458762415) (lf 1112496869227397128) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 7231970438291049119770) (lf 5302181903) (lf 5302181903)) (lf 2089211)) (node (node (lf 51129237069837) (lf 5829873772398985314328) (lf 51129237069837) (lf 51129237069837)) (node (lf 466967) (lf 1112496872717058108) (lf 466967) (lf 466967)) (node (lf 14698569883) (lf 130853695766576) (lf 14698569883) (lf 14698569883)) (lf 3277089))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 864779649745649816) (lf 8855274910680699322396) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472877) (lf 7674512144379207122956) (lf 139101174472877) (lf 139101174472877)) (lf 61029808201775)) (node (node (lf 11879440521) (lf 107212853477404) (lf 11879440521) (lf 11879440521)) (node (lf 97318121808009) (lf 9297969755648862617644) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 8781587005880947834894) (lf 125908377247941) (lf 125908377247941)) (lf 1040503)) (node (node (lf 14429659287) (lf 878307492936286266) (lf 14429659287) (lf 14429659287)) (node (lf 35737416605737) (lf 1112519959240359948) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 130852219371546) (lf 14698586323) (lf 14698586323)) (lf 16913400000)) (node (node (lf 86322065875085) (lf 756688306724732952) (lf 86322065875085) (lf 86322065875085)) (node (lf 2023575) (lf 114357195898950) (lf 2023575) (lf 2023575)) (node (lf 1135028616763703452) (lf 8781587035567761784900) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3457327))) (node (node (node (lf 2617319431) (lf 3473785) (lf 2617319431) (lf 2617319431)) (node (lf 10773348923201055662114) (lf 1134992876326617116) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4228243487) (lf 8117288045344570212364) (lf 4228243487) (lf 4228243487)) (lf 202317723713584)) (node (node (lf 936836692953890952) (lf 1035935127282958366) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1342130966965370914) (lf 8855247898978539700270) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 180325276237832) (lf 7674584206371291693076) (lf 180325276237832) (lf 180325276237832)) (lf 8523833403)) (node (node (lf 88520954912905) (lf 107215269593152) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953460909) (lf 1112496870032703508) (lf 12953460909) (lf 12953460909)) (node (lf 14832804037) (lf 990879885126320160) (lf 14832804037) (lf 14832804037)) (lf 3260685)) (node (node (lf 8117414157133615939732) (lf 1080947481506611224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526441) (lf 14765416540) (lf 12953526441) (lf 12953526441)) (lf 1585320401323032608) (lf 3178813))) (node (node (node (lf 10268778629) (lf 702645114081869848) (lf 10268778629) (lf 10268778629)) (node (lf 8412526040113556504708) (lf 810734802398773278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222010417) (lf 990868890010042380) (lf 35738222010417) (lf 35738222010417)) (lf 111830139851395718072385586)) (node (node (lf 29139004465171) (lf 1144021519011135528) (lf 29139004465171) (lf 29139004465171)) (node (lf 846773498580074636) (lf 864793389479493690) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925339) (lf 130851816718356) (lf 1925339) (lf 1925339)) (lf 1711436586065559612)) (node (node (lf 10404369013426366930962) (lf 13087211616) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 93091568025198314593337380) (lf 806234503990509600) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14363033752) (lf 114360215797796) (lf 14363033752) (lf 14363033752)) (lf 3424537)) (node (node (lf 10671579287) (lf 9297915703657241051164) (lf 10671579287) (lf 10671579287)) (node (lf 1126004372998078618) (lf 7674584199774221926408) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15369543845) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919820312) (lf 783712105122873372) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 95509714830349899516968988) (lf 8781641045777941495816) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1925227)) (node (node (lf 1216014783430647814) (lf 774704907143184412) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 31339370061861) (lf 92367030583336) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953460897) (lf 90169483231246) (lf 12953460897) (lf 12953460897)) (lf 8389566517)) (node (node (lf 6641530511650192507012) (lf 1026927929101942830) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855780697969049742) (lf 1112503466297262088) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448463) (lf 8117450182627737239578) (lf 14027448463) (lf 14027448463)) (lf 2089151)) (node (node (lf 51129505521685) (lf 702645111196188696) (lf 51129505521685) (lf 51129505521685)) (node (lf 93696104730989123072213014) (lf 107764152582212) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057755) (lf 8781532987974186729532) (lf 68725987057755) (lf 68725987057755)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (node (lf 811043) (lf 864776896805077020) (lf 811043) (lf 811043)) (node (lf 139100905971869) (lf 5903651734897633214476) (lf 139100905971869) (lf 139100905971869)) (lf 110621361574202983892762670)) (node (node (lf 14027202703) (lf 1080971123422527516) (lf 14027202703) (lf 14027202703)) (node (lf 11342749833) (lf 9297996777246626889772) (lf 11342749833) (lf 11342749833)) (node (lf 1026932878448541828) (lf 5903651739295679725588) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023655)) (node (node (lf 7895918115861830975622) (lf 1026927929907249210) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11215908654132681343016) (lf 806234502782550030) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1744981) (lf 8117360113933724549152) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 121506572230797) (lf 774702705234247704) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639465) (lf 573491) (lf 3825639465) (lf 3825639465)) (node (lf 17114521759) (lf 990906273405468742) (lf 17114521759) (lf 17114521759)) (lf 3260721))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 99517413499043) (lf 9371972895929856196636) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 90169349013516) (lf 12953575599) (lf 12953575599)) (lf 16175194321)) (node (node (lf 936845490254872712) (lf 1144021518340046878) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 3288702989) (lf 9298113871936450363438) (lf 3288702989) (lf 3288702989)) (node (lf 876635) (lf 8117414150532183326740) (lf 876635) (lf 876635)) (lf 16980599003)) (node (node (lf 12416393365) (lf 1026937276360065108) (lf 12416393365) (lf 12416393365)) (node (lf 16174817457) (lf 1112503467102568468) (lf 16174817457) (lf 16174817457)) (node (lf 14295802005) (lf 114359947362336) (lf 14295802005) (lf 14295802005)) (lf 3211535)) (node (node (lf 1302559) (lf 7084261378811794538524) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 76974940848136) (lf 1531963) (lf 1531963)) (lf 15772459235) (lf 3350935))) (node (node (node (lf 1155211) (lf 774702703288090648) (lf 1155211) (lf 1155211)) (node (lf 6912548903) (lf 864777997927317534) (lf 6912548903) (lf 6912548903)) (node (lf 11806208975238779568160) (lf 114358605185036) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 2007251)) (node (node (lf 46732801155093) (lf 878307491996762156) (lf 46732801155093) (lf 46732801155093)) (node (lf 846773498580074636) (lf 1144019866924875840) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432133) (lf 7674566195271317061658) (lf 14027432133) (lf 14027432133)) (lf 139105067049149)) (node (node (lf 8043618172539944263818) (lf 1080989267981631588) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 101716973625493) (lf 1112503467907874848) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869907) (lf 103365904662576) (lf 6241869907) (lf 6241869907)) (lf 3195163)) (node (node (lf 10671546511) (lf 6862963500321660567580) (lf 10671546511) (lf 10671546511)) (node (lf 68723839311931) (lf 96766150443016) (lf 68723839311931) (lf 68723839311931)) (lf 13208400242012121219110) (lf 3490121)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 7084360458003596869660) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399665309) (lf 8117206980551277395980) (lf 103916399665309) (lf 103916399665309)) (lf 16040943843)) (node (node (lf 11745222791) (lf 878300893853155356) (lf 11745222791) (lf 11745222791)) (node (lf 10920724715757726105608) (lf 7084333445201925619756) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 581699) (lf 103363622961166) (lf 581699) (lf 581699)) (lf 16980549861)) (node (node (lf 7822230220957683957892) (lf 878307492533633076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715618958) (lf 16577003528) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 990876586591436826) (lf 1712209) (lf 1712209)) (lf 17114833137)) (node (node (lf 33537050976269) (lf 7084261376612771282968) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515671) (lf 1112503470323793988) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 120958896275516) (lf 68725718556701) (lf 68725718556701)) (lf 3424553))) (node (node (node (lf 13221601413) (lf 3473779) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 8412670146501176623132) (lf 1351717) (lf 1351717)) (node (lf 9298010295745849426076) (lf 7674539165976971395084) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9372026984762366017742)) (node (node (lf 11879587981) (lf 1135014318951071772) (lf 11879587981) (lf 11879587981)) (node (lf 6789194545579406164104) (lf 9298113870836938735660) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6912925767) (lf 7674539170375017906196) (lf 6912925767) (lf 6912925767)) (lf 1693419988264583224)) (node (node (lf 10330320810210796666888) (lf 1135009370007896122) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11216124835161333661736) (lf 12013649934) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 64327135043605) (lf 846764695573987360) (lf 64327135043605) (lf 64327135043605)) (lf 3547567)) (node (node (lf 121506840682637) (lf 8855220865286147522584) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543129) (lf 990906279244038224) (lf 4362543129) (lf 4362543129)) (node (lf 139652608147614) (lf 1071977664975962182) (lf 139652608147614) (lf 139652608147614)) (lf 3473717))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 125906229469349) (lf 1144000075715772444) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325087) (lf 96766418878476) (lf 12819325087) (lf 12819325087)) (lf 132507191877809)) (node (node (lf 10403094675) (lf 878304193193394216) (lf 10403094675) (lf 10403094675)) (node (lf 33538393350181) (lf 1080959576134516782) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794253) (lf 107762072190996) (lf 1794253) (lf 1794253)) (lf 17114816699)) (node (node (lf 12416393353) (lf 1135023667417153620) (lf 12416393353) (lf 12416393353)) (node (lf 417827) (lf 806232304564568090) (lf 417827) (lf 417827)) (node (lf 9003002017000365523092) (lf 7231916400593078714404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 10551816850933027127310) (lf 6420223628153316507676) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 94905178124558541550665754) (lf 8117233999950018412552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1876069) (lf 3506497))) (node (node (node (lf 17985404941) (lf 878304192119652376) (lf 17985404941) (lf 17985404941)) (node (lf 11745435815) (lf 1026907584512950302) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421873) (lf 130851279847436) (lf 106115691421873) (lf 106115691421873)) (lf 2056371)) (node (node (lf 10182981059645553156114) (lf 1026927928967725100) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7449485359) (lf 126451891093600) (lf 7449485359) (lf 7449485359)) (node (lf 13758931085) (lf 7231862351899992031258) (lf 13758931085) (lf 13758931085)) (lf 139104664395965)) (node (node (lf 18143888236565) (lf 126456924405862) (lf 18143888236565) (lf 18143888236565)) (node (lf 134702322458773) (lf 98417297113124) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388745191374874) (lf 8781532981377116962864) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3326235)) (node (node (lf 18144022470681) (lf 8412490002516081475612) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064438813) (lf 882780298453483528) (lf 33539064438813) (lf 33539064438813)) (lf 16040911015) (lf 3293515)))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 10805813401) (lf 7084387479601361141788) (lf 10805813401) (lf 10805813401)) (node (lf 106115557138605) (lf 5903624713299868942348) (lf 106115557138605) (lf 106115557138605)) (lf 62129856897071)) (node (node (lf 10805698701) (lf 954848892238331932) (lf 10805698701) (lf 10805698701)) (node (lf 11342766245) (lf 6862999537914772619308) (lf 11342766245) (lf 11342766245)) (node (lf 1859779) (lf 936826793187917838) (lf 1859779) (lf 1859779)) (lf 16443547829)) (node (node (lf 2080563219) (lf 1035935128759353396) (lf 2080563219) (lf 2080563219)) (node (lf 35737416622125) (lf 1112503466565697548) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271053890756686) (lf 114359544709146) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17047716080)) (node (node (lf 88521223397525) (lf 711652312061558808) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564839) (lf 13154312260) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 13153910852) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528357437477) (lf 9371900838335818137628) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592287) (lf 6936696424625011425292) (lf 4362592287) (lf 4362592287)) (lf 9372022478413690945710)) (node (node (lf 14027071625) (lf 878307491057238046) (lf 14027071625) (lf 14027071625)) (node (lf 1342104577880981538) (lf 1144008871808598060) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 4765294601) (lf 7674566191972782178324) (lf 4765294601) (lf 4765294601)) (lf 8389615723)) (node (node (lf 10268893333) (lf 107215269396544) (lf 10268893333) (lf 10268893333)) (node (lf 12953460911) (lf 806229005626982420) (lf 12953460911) (lf 12953460911)) (node (lf 14295916741) (lf 8117450185926272122912) (lf 14295916741) (lf 14295916741)) (lf 3227913)) (node (node (lf 121508719730837) (lf 864774697781821464) (lf 121508719730837) (lf 121508719730837)) (node (lf 8120639513) (lf 13959618640) (lf 8120639513) (lf 8120639513)) (node (lf 193520556802128) (lf 130856648556636) (lf 193520556802128) (lf 193520556802128)) (lf 3424567))) (node (node (node (lf 1188972293469052934) (lf 3408255) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 6641602578041397330052) (lf 6420241643651337650206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 7674728317161321299980) (lf 17114325151) (lf 17114325151)) (lf 1007733)) (node (node (lf 7748434236364146507923) (lf 1026927928699289640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915728511141) (lf 8412580087702768582708) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794255) (lf 1071938082557181972) (lf 1794255) (lf 1794255)) (lf 2072701)) (node (node (lf 50031738740763) (lf 1135024766928781398) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466515) (lf 1112503467505221658) (lf 1466515) (lf 1466515)) (node (lf 14430134423) (lf 103365099356196) (lf 14430134423) (lf 14430134423)) (lf 3277077)) (node (node (lf 10805829783) (lf 756690505747988508) (lf 10805829783) (lf 10805829783)) (node (lf 1126004373065261234) (lf 720650711867850760) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15369789637) (lf 3195205))) (node (node (node (lf 11611119757) (lf 1026927927625547800) (lf 11611119757) (lf 11611119757)) (node (lf 15503515811) (lf 8855211866882985787432) (lf 15503515811) (lf 15503515811)) (node (lf 12953575585) (lf 7231817309306648477710) (lf 12953575585) (lf 12953575585)) (lf 9224480056518695862450)) (node (node (lf 117108257235091) (lf 1135001673426501676) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468943) (lf 806232303356608520) (lf 7449468943) (lf 7449468943)) (node (lf 5436465223) (lf 792718201510559770) (lf 5436465223) (lf 5436465223)) (lf 14093884496544902529086)) (node (node (lf 15944730714125) (lf 1135039060579942512) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002839869819446395028) (lf 12013830180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853147) (lf 8117504237917893689392) (lf 14832853147) (lf 14832853147)) (lf 3522847)) (node (node (lf 53328528793625) (lf 9371720694350722990108) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221977629) (lf 8781532959386884407304) (lf 35738221977629) (lf 35738221977629)) (lf 16175128745) (lf 3293521))))) (node (node (node (node (node (lf 286739) (lf 3178845) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 783712103512260636) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810909) (lf 114358336749576) (lf 68723570810909) (lf 68723570810909)) (lf 15436906664)) (node (node (lf 25840603750407) (lf 711654512359882780) (lf 25840603750407) (lf 25840603750407)) (node (lf 1384489) (lf 954855486422417448) (lf 1384489) (lf 1384489)) (node (lf 12953559201) (lf 8117288046444081840142) (lf 12953559201) (lf 12953559201)) (lf 8121131061)) (node (node (lf 117108257235077) (lf 878307492130979886) (lf 117108257235077) (lf 117108257235077)) (node (lf 131403519221903) (lf 98415418064904) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 846761397039104026) (lf 7449731087) (lf 7449731087)) (lf 17114816703)) (node (node (lf 51131384569883) (lf 6198808653873847435288) (lf 51131384569883) (lf 51131384569883)) (node (lf 516135) (lf 990895284127760444) (lf 516135) (lf 516135)) (node (lf 16846119067) (lf 882808885755805756) (lf 16846119067) (lf 16846119067)) (lf 3293473))) (node (node (node (lf 7158066364012550996100) (lf 3211631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 837755300651417628) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 8117234002149041668108) (lf 139101174472861) (lf 139101174472861)) (lf 110620845065368920025317422)) (node (node (lf 14026924169) (lf 1026927927893983260) (lf 14026924169) (lf 14026924169)) (node (lf 11879653541) (lf 7084387488397454164012) (lf 11879653541) (lf 11879653541)) (node (lf 125908377182341) (lf 120955809267726) (lf 125908377182341) (lf 125908377182341)) (lf 974951)) (node (node (lf 14429642899) (lf 954870335869190202) (lf 14429642899) (lf 14429642899)) (node (lf 62125695672361) (lf 806225706689396750) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 90170691190816) (lf 14295916691) (lf 14295916691)) (lf 3162371)) (node (node (lf 103914386186389) (lf 6420241640352802766872) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653869361316282518) (lf 135803645329478) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135028616763637916) (lf 120959433146436) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (node (lf 10773348927599370608674) (lf 1144000075715575836) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523341871) (lf 87970325725196) (lf 8523341871) (lf 8523341871)) (lf 1657386792661942320)) (node (node (lf 936845489046913160) (lf 1080971123556745246) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1417261) (lf 7084387489496965791790) (lf 1417261) (lf 1417261)) (node (lf 180325276221448) (lf 90169885884436) (lf 180325276221448) (lf 180325276221448)) (lf 8255135803)) (node (node (lf 10805780629) (lf 1135014321366990912) (lf 10805780629) (lf 10805780629)) (node (lf 16174686381) (lf 98416223371284) (lf 16174686381) (lf 16174686381)) (node (lf 16443482325) (lf 10737991712) (lf 16443482325) (lf 16443482325)) (lf 3293453)) (node (node (lf 8117414157133615939724) (lf 6198817663272125448220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526425) (lf 16577691740) (lf 12953526425) (lf 12953526425)) (lf 6913040483) (lf 3195197))) (node (node (node (lf 11342520453) (lf 878287699444989976) (lf 11342520453) (lf 11342520453)) (node (lf 8412526040113757855876) (lf 837756398552432670) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738221944865) (lf 9395814412) (lf 35738221944865) (lf 35738221944865)) (lf 2023669)) (node (node (lf 46732801122323) (lf 878300894926897196) (lf 46732801122323) (lf 46732801122323)) (node (lf 103365905588388) (lf 9298023806540972556346) (lf 103365905588388) (lf 103365905588388)) (node (lf 1794187) (lf 6936696432321592819738) (lf 1794187) (lf 1794187)) (lf 1711436585662906428)) (node (node (lf 102815008792731) (lf 138551552344160) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568025198314593337364) (lf 1112496870838009888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1753240) (lf 120957285662756) (lf 1753240) (lf 1753240)) (lf 3490073)) (node (node (lf 105014032031887) (lf 9371702679952213475356) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 90169080578056) (lf 1548349) (lf 1548349)) (lf 1099004218327990436) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516225564) (lf 9297942725255005323292) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557187765) (lf 130851011411976) (lf 106115557187765) (lf 106115557187765)) (lf 909419)) (node (node (lf 1216014783430770703) (lf 878296495806578716) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 26940786647049) (lf 1134999473396383784) (lf 26940786647049) (lf 26940786647049)) (node (lf 7121298999747529801888) (lf 7231916388498450808846) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7852564565)) (node (node (lf 7822122132367603810436) (lf 107214061633582) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1071961176731410598) (lf 990890333439754248) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1958095) (lf 107762474844186) (lf 1958095) (lf 1958095)) (lf 17114816751)) (node (node (lf 33537319477261) (lf 8855139800492854706200) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515699) (lf 107760126050372) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 990895278289109052) (lf 68725987057749) (lf 68725987057749)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 8855301932278463594524) (lf 11208532131) (lf 11208532131)) (node (lf 139100905906333) (lf 6493947545257412608012) (lf 139100905906333) (lf 139100905906333)) (lf 132507192058031)) (node (node (lf 10805682313) (lf 85771236081692) (lf 10805682313) (lf 10805682313)) (node (lf 12416589993) (lf 8855301941074556616748) (lf 12416589993) (lf 12416589993)) (node (lf 1026937276495052932) (lf 6936669407425293664276) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023639)) (node (node (lf 1253401) (lf 1035935129162006586) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126824) (lf 98415820718094) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 46734814781461) (lf 96767761055776) (lf 46734814781461) (lf 46734814781461)) (lf 3318163)) (node (node (lf 121508719730843) (lf 8855211858086892765208) (lf 121508719730843) (lf 121508719730843)) (node (lf 3825639449) (lf 1466438) (lf 3825639449) (lf 3825639449)) (node (lf 139652608213198) (lf 13959299142) (lf 139652608213198) (lf 139652608213198)) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 125906229436579) (lf 1080949680529866780) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 6936768482219049484300) (lf 12953575583) (lf 12953575583)) (lf 16175194289)) (node (node (lf 1204243) (lf 878296496611885096) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 1080959575597514798) (lf 4094009381) (lf 4094009381)) (node (lf 1486246157188972610) (lf 103364025614356) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16980598971)) (node (node (lf 101715631349897) (lf 1035944475614822484) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497320616) (lf 990890334245060628) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443416725) (lf 120957017227296) (lf 16443416725) (lf 16443416725)) (lf 3244303)) (node (node (lf 18144022454287) (lf 711654509474201628) (lf 18144022454287) (lf 18144022454287)) (node (lf 4094124059) (lf 78074452492296) (lf 4094124059) (lf 4094124059)) (lf 15369789603) (lf 3375425))) (node (node (node (lf 1171595) (lf 878296495538143256) (lf 1171595) (lf 1171595)) (node (lf 6912598055) (lf 1026907583170740254) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238779502624) (lf 8781587004781436207116) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 2007219)) (node (node (lf 46732801187861) (lf 954870334929666092) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 1026937269984690260) (lf 1433647) (lf 1433647)) (node (lf 14832771277) (lf 8117288053041151606810) (lf 14832771277) (lf 14832771277)) (lf 16980549853)) (node (node (lf 8043618171440365453450) (lf 125357412778084) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103915996881045) (lf 990890335050367008) (lf 103915996881045) (lf 103915996881045)) (node (lf 8255152219) (lf 882802288686039088) (lf 8255152219) (lf 8255152219)) (lf 3244315)) (node (node (lf 12819095695) (lf 7084324429206577840156) (lf 12819095695) (lf 12819095695)) (node (lf 33539064504365) (lf 8781442887394336833544) (lf 33539064504365) (lf 33539064504365)) (lf 13208400238163494748198) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 10805829785) (lf 810733701276532764) (lf 10805829785) (lf 10805829785)) (node (lf 103916399599773) (lf 78074720927756) (lf 103916399599773) (lf 103916399599773)) (lf 16846282987)) (node (node (lf 11745353871) (lf 837755301926486044) (lf 11745353871) (lf 11745353871)) (node (lf 10920724719606218145800) (lf 783720899605282860) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 811075) (lf 882783596988366862) (lf 811075) (lf 811075)) (lf 16980549845)) (node (node (lf 7822230220957885309060) (lf 954870335466537012) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1071961176664227982) (lf 846775145632071692) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223439) (lf 10335338522) (lf 6510223439) (lf 6510223439)) (lf 17114833089)) (node (node (lf 51129237020685) (lf 711652310450946072) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564851) (lf 990899682174271556) (lf 1564851) (lf 1564851)) (node (lf 12839366271999406669852) (lf 130854501072956) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3457321))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (node (lf 29139809902627) (lf 8855392004271011168284) (lf 29139809902627) (lf 29139809902627)) (node (lf 1564735) (lf 8117261023746805940236) (lf 1564735) (lf 1564735)) (lf 8855513644349823500462)) (node (node (lf 14027071629) (lf 1144021518205829148) (lf 14027071629) (lf 14027071629)) (node (lf 3959808045) (lf 1080958476085887020) (lf 3959808045) (lf 3959808045)) (node (lf 6912794631) (lf 8117261028144852451348) (lf 6912794631) (lf 6912794631)) (lf 206716307161144)) (node (node (lf 10330428900450345598996) (lf 1135014320964337722) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11879702701) (lf 9530433550) (lf 11879702701) (lf 11879702701)) (node (lf 12544200348022960848916) (lf 8117414157129253093408) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3383707)) (node (node (lf 121508719763613) (lf 783709906099617816) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120705081) (lf 1112510068198965328) (lf 8120705081) (lf 8120705081)) (node (lf 139652339712158) (lf 15972810822) (lf 139652339712158) (lf 139652339712158)) (lf 3522869))) (node (node (node (lf 747680011046158471) (lf 3539325) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 125905424130181) (lf 9372080982320913285148) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325179) (lf 846753700457709580) (lf 17114325179) (lf 17114325179)) (lf 1974481)) (node (node (lf 14161191059) (lf 878307491728326696) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 7084387492795500675124) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925325) (lf 936830091722801172) (lf 1925325) (lf 1925325)) (lf 16846250171)) (node (node (lf 6789122479188201341064) (lf 1144030866671910996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482931) (lf 806234503587856410) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 792723699068698660) (lf 1761367) (lf 1761367)) (lf 3178773)) (node (node (lf 10551816850933027094542) (lf 6862945485923151052828) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 105016045559963) (lf 81372987424776) (lf 105016045559963) (lf 105016045559963)) (lf 55531981545509) (lf 3522881))) (node (node (node (lf 17985536013) (lf 878307490654584856) (lf 17985536013) (lf 17985536013)) (node (lf 11342766215) (lf 6420241649148895789096) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421857) (lf 666610814874189838) (lf 106115691421857) (lf 106115691421857)) (lf 1859795)) (node (node (lf 10182981059645553180693) (lf 1035935128222482476) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 26941189316623) (lf 131949449314400) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832738445) (lf 738675005982015514) (lf 14832738445) (lf 14832738445)) (lf 1139548161054572732)) (node (node (lf 18143888236557) (lf 1135033563021803622) (lf 18143888236557) (lf 18143888236557)) (node (lf 6936804533563976614036) (lf 936847139790258212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810651) (lf 936845484885590064) (lf 1810651) (lf 1810651)) (lf 3359007)) (node (node (lf 35736342749213) (lf 8855211860285916020764) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860077) (lf 7674728314962298044424) (lf 68723570860077) (lf 68723570860077)) (lf 1108016365720846502) (lf 3342667)))) (node (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 106113677893785) (lf 7822257242551085383708) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138589) (lf 6936642381429482881036) (lf 106115557138589) (lf 106115557138589)) (lf 69826572574767)) (node (node (lf 11879440525) (lf 954870333855924252) (lf 11879440525) (lf 11879440525)) (node (lf 11879653543) (lf 7084360466799689891884) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 9530032142) (lf 1613893) (lf 1613893)) (lf 16443416757)) (node (node (lf 2080563207) (lf 1080971125033140276) (lf 2080563207) (lf 2080563207)) (node (lf 35737416622121) (lf 12013633548) (lf 35737416622121) (lf 35737416622121)) (node (lf 16174948557) (lf 8781587012478017601562) (lf 16174948557) (lf 16174948557)) (lf 139654890127552)) (node (node (lf 88521223397517) (lf 9297870665461944008728) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564823) (lf 16577495108) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 1071964470836248644) (lf 139103053717661) (lf 139103053717661)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 1026906483659112476) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523358271) (lf 7231844329804901122060) (lf 8523358271) (lf 8523358271)) (lf 1974385)) (node (node (lf 14027202697) (lf 954870333990141982) (lf 14027202697) (lf 14027202697)) (node (lf 1342130966160048162) (lf 1080958476622889004) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5436399625) (lf 8117288049742616723476) (lf 5436399625) (lf 5436399625)) (lf 8389615707)) (node (node (lf 88520954929289) (lf 1026927930309902400) (lf 88520954929289) (lf 88520954929289)) (node (lf 16174686383) (lf 806232304161914900) (lf 16174686383) (lf 16174686383)) (node (lf 14295916693) (lf 107762877497376) (lf 14295916693) (lf 14295916693)) (lf 3178765)) (node (node (lf 121508719730829) (lf 864774699392434200) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526453) (lf 16577593424) (lf 12953526453) (lf 12953526453)) (lf 1585320401323032608) (lf 3506487))) (node (node (node (lf 10268778631) (lf 3441023) (lf 10268778631) (lf 10268778631)) (node (lf 8412526040113757855906) (lf 774706003769131038) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 8117450174931155845132) (lf 1581121) (lf 1581121)) (lf 958547)) (node (node (lf 1220629) (lf 1080971124227833896) (lf 1220629) (lf 1220629)) (node (lf 97318390243469) (lf 9298023803242437673012) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695883) (lf 8117504222524730900500) (lf 1695883) (lf 1695883)) (lf 1711436586065756252)) (node (node (lf 10404224882845128286226) (lf 125357412614240) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 990890334647713818) (lf 1482805) (lf 1482805)) (node (lf 1761431) (lf 107763145932836) (lf 1761431) (lf 1761431)) (lf 3211543)) (node (node (lf 10805829775) (lf 8412471988117571960860) (lf 10805829775) (lf 10805829775)) (node (lf 9224227824150620029082) (lf 7674566185375712411656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15369789605) (lf 3227973))) (node (node (node (lf 13758734477) (lf 1080971123154092056) (lf 13758734477) (lf 13758734477)) (node (lf 11745419399) (lf 774711502937882664) (lf 11745419399) (lf 11745419399)) (node (lf 106115557171377) (lf 693632412638461966) (lf 106115557171377) (lf 106115557171377)) (lf 2007157)) (node (node (lf 86321931657349) (lf 1135014320024813612) (lf 86321931657349) (lf 86321931657349)) (node (lf 91277957943850287122137102) (lf 806234502379896840) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747535) (lf 8117360110635189665818) (lf 7449747535) (lf 7449747535)) (lf 1720444884832141374)) (node (node (lf 33537051025429) (lf 138551552344184) (lf 33537051025429) (lf 33537051025429)) (node (lf 9002857884217955877012) (lf 16577232932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794259) (lf 114361021104176) (lf 1794259) (lf 1794259)) (lf 3178785)) (node (node (lf 53330676293663) (lf 6641611578635998052380) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311925) (lf 936823494653034504) (lf 68723839311925) (lf 68723839311925)) (lf 16175112361) (lf 3342673))))) (node (node (node (node (node (lf 548883) (lf 3195229) (lf 548883) (lf 548883)) (node (lf 10625612834976808796184) (lf 8412499009715336232988) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570745373) (lf 8781587002582412951560) (lf 68723570745373) (lf 68723570745373)) (lf 16108011688)) (node (node (lf 1215997190170861574) (lf 756690508633669660) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 26940786663461) (lf 9298113868637915480104) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953526449) (lf 87970459942926) (lf 12953526449) (lf 12953526449)) (lf 8389566565)) (node (node (lf 117110136316053) (lf 954870335063883822) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403384938639) (lf 135798813409288) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712335) (lf 8117414153830718210074) (lf 1712335) (lf 1712335)) (lf 2089199)) (node (node (lf 18143888187405) (lf 6346382606463792283672) (lf 18143888187405) (lf 18143888187405)) (node (lf 516119) (lf 12617932860) (lf 516119) (lf 516119)) (node (lf 1810525) (lf 8117450201319434911804) (lf 1810525) (lf 1810525)) (lf 3326241))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 9297996768450533867548) (lf 303139) (lf 303139)) (node (lf 103915996946589) (lf 81373255860236) (lf 103915996946589) (lf 103915996946589)) (lf 110621361578709332567638062)) (node (node (lf 11879587983) (lf 1035935127148740636) (lf 11879587983) (lf 11879587983)) (node (lf 101716168319113) (lf 837764095133827116) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026937276964839618) (lf 8781641049076476379150) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 974935)) (node (node (lf 14429708439) (lf 963877535123947578) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446957) (lf 806229005224329230) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 8781388857392947822624) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 121506572230805) (lf 6862963498122637312024) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515577) (lf 120958292295750) (lf 1515577) (lf 1515577)) (node (lf 9298154428528259072156) (lf 8781641078763290329156) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3211569))) (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (node (lf 99517145063587) (lf 1026906485001322524) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341855) (lf 8781370831999322030092) (lf 8523341855) (lf 8523341855)) (lf 202317723467824)) (node (node (lf 936845490254889100) (lf 107212987891742) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 3288703013) (lf 864786794020339758) (lf 3288703013) (lf 3288703013)) (node (lf 745551) (lf 96766955749396) (lf 745551) (lf 745551)) (lf 17114833147)) (node (node (lf 101715094446217) (lf 1144021520621748288) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953460905) (lf 135799618715668) (lf 12953460905) (lf 12953460905)) (node (lf 14832803989) (lf 1071944679626948640) (lf 14832803989) (lf 14832803989)) (lf 3326221)) (node (node (lf 8117414155484147122316) (lf 6346391615862070296604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416524441) (lf 16577839214) (lf 12416524441) (lf 12416524441)) (lf 106993846205060452603936802) (lf 3277117))) (node (node (node (lf 11342651529) (lf 878288798956634136) (lf 11342651529) (lf 11342651529)) (node (lf 1368103) (lf 837756400163045406) (lf 1368103) (lf 1368103)) (node (lf 35737953509409) (lf 1071933684510670860) (lf 35737953509409) (lf 35737953509409)) (lf 2056437)) (node (node (lf 29139004497941) (lf 837764098019508268) (lf 29139004497941) (lf 29139004497941)) (node (lf 96768634421388) (lf 102262635233338) (lf 96768634421388) (lf 96768634421388)) (node (lf 1925259) (lf 7231844337501482516506) (lf 1925259) (lf 1925259)) (lf 16980599005)) (node (node (lf 6862900449933387776138) (lf 139651063988320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916265447589) (lf 98417028677664) (lf 103916265447589) (lf 103916265447589)) (node (lf 1736856) (lf 130852890460196) (lf 1736856) (lf 1736856)) (lf 3522841)) (node (node (lf 10671579279) (lf 6420241642551826022428) (lf 10671579279) (lf 10671579279)) (node (lf 35738222026805) (lf 792708305905909768) (lf 35738222026805) (lf 35738222026805)) (lf 1892455) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516209176) (lf 9371729701549977747484) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187757) (lf 5903597691702104670220) (lf 106115557187757) (lf 106115557187757)) (lf 876643)) (node (node (lf 9961593105864873598982) (lf 783712106397941788) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 10920724719606218145828) (lf 6641611587432091074604) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1597507) (lf 96766553096206) (lf 1597507) (lf 1597507)) (lf 7852564533)) (node (node (lf 7822230220957885309074) (lf 1135014320159031342) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1071953480082833550) (lf 1112510063367127048) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1695887) (lf 8781532969282489057306) (lf 1695887) (lf 1695887)) (lf 140204578824383)) (node (node (lf 51129505521677) (lf 6198817661073102192664) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564857) (lf 135802839941188) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 12617039932) (lf 53332555767837) (lf 53332555767837)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 9298023790048298139676) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697964) (lf 6936669403027247153164) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 140203907735727)) (node (node (lf 11879424137) (lf 107212853674012) (lf 11879424137) (lf 11879424137)) (node (lf 11879653513) (lf 9298023798844391161900) (lf 11879653513) (lf 11879653513)) (node (lf 8412670172895966150788) (lf 7231817312605183361044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 206716307161204)) (node (node (lf 18143619768329) (lf 1080971125435793466) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124835161333678124) (lf 135799216062478) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 51132995510293) (lf 8781442900588476366880) (lf 51132995510293) (lf 51132995510293)) (lf 3326211)) (node (node (lf 103914654638229) (lf 774702706844860440) (lf 103914654638229) (lf 103914654638229)) (node (lf 8120639541) (lf 974918) (lf 8120639541) (lf 8120639541)) (node (lf 119861130412190) (lf 1071971067906097222) (lf 119861130412190) (lf 119861130412190)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 9372026939125384740892) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 7674638245168773726220) (lf 17114341567) (lf 17114341567)) (lf 16175194321)) (node (node (lf 1812111379) (lf 878297596123529256) (lf 1812111379) (lf 1812111379)) (node (lf 3020201997) (lf 95665565466670) (lf 3020201997) (lf 3020201997)) (node (lf 1695949) (lf 7674728321559367811092) (lf 1695949) (lf 1695949)) (lf 17114816747)) (node (node (lf 10805780617) (lf 1080980471888609364) (lf 10805780617) (lf 10805780617)) (node (lf 434227) (lf 12013699092) (lf 434227) (lf 434227)) (node (lf 121510330671253) (lf 8781641058972081029152) (lf 121510330671253) (lf 121510330671253)) (lf 3260687)) (node (node (lf 86440483642843358226989070) (lf 8855148809891132719132) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228341787) (lf 5903624711100845686792) (lf 4228341787) (lf 4228341787)) (lf 15504007331) (lf 3408193))) (node (node (node (lf 1269899) (lf 878297595049787416) (lf 1269899) (lf 1269899)) (node (lf 6912532487) (lf 1080950779504492574) (lf 6912532487) (lf 6912532487)) (node (lf 11806208975238511067168) (lf 120955675049996) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 2023651)) (node (node (lf 10182836931263069331474) (lf 963877534184423468) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288719399) (lf 9298185950421209350228) (lf 3288719399) (lf 3288719399)) (node (lf 14027432077) (lf 87971265249306) (lf 14027432077) (lf 14027432077)) (lf 16980549821)) (node (node (lf 8043618172539877081226) (lf 1135032463510175844) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 134702859460773) (lf 12013797408) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869851) (lf 8117450194722365145136) (lf 6241869851) (lf 6241869851)) (lf 3277083)) (node (node (lf 7010483411371519295630) (lf 7822194192156302082076) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504349) (lf 7231970428395444469768) (lf 33539064504349) (lf 33539064504349)) (lf 16040911075) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 106113677910169) (lf 8855247889082935050268) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021037) (lf 8781289767206029213708) (lf 139100906021037) (lf 139100906021037)) (lf 1957999)) (node (node (lf 7600842271574514024582) (lf 878304192388087836) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318121824421) (lf 8855220876281263800364) (lf 97318121824421) (lf 97318121824421)) (node (lf 1614019) (lf 107761669537806) (lf 1614019) (lf 1614019)) (lf 16980549813)) (node (node (lf 1237015) (lf 107214464090164) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 882803942651101196) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 1071941381092065306) (lf 62128917192783) (lf 62128917192783)) (lf 17114734785)) (node (node (lf 51131384569877) (lf 8412426949922274918424) (lf 51131384569877) (lf 51131384569877)) (node (lf 1466535) (lf 13153894451) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861148) (lf 936856480001867844) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3522857))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 954848890963263516) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592315) (lf 84671790792716) (lf 4362592315) (lf 4362592315)) (lf 9372026984762365821102)) (node (node (lf 14027202701) (lf 878297595452440606) (lf 14027202701) (lf 14027202701)) (node (lf 7181131821) (lf 94566053838892) (lf 7181131821) (lf 7181131821)) (node (lf 98531217821735768159698950) (lf 7231844334202947633172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056315)) (node (node (lf 10330428900450345598984) (lf 1144021520219095098) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783081) (lf 16577052686) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262509764628) (lf 103364830920736) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3178761)) (node (node (lf 103914386137229) (lf 810731502253277208) (lf 103914386137229) (lf 103914386137229)) (node (lf 3825541145) (lf 13959299123) (lf 3825541145) (lf 3825541145)) (node (lf 1144034166482518174) (lf 120960238452816) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 756691605259616286) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 8117414146134136815628) (lf 12819226783) (lf 12819226783)) (lf 1974449)) (node (node (lf 10403111059) (lf 954870334661230632) (lf 10403111059) (lf 10403111059)) (node (lf 33538393350157) (lf 837768493180338228) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679499) (lf 990873288056553492) (lf 1679499) (lf 1679499)) (lf 16846119099)) (node (node (lf 1269787) (lf 117660831187030) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 98416626024474) (lf 1532083) (lf 1532083)) (node (lf 12618104419007622332438) (lf 7674638258362913259556) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195157)) (node (node (lf 105014166282395) (lf 7084306414808068325404) (lf 105014166282395) (lf 105014166282395)) (node (lf 138001394393243) (lf 84671522357256) (lf 138001394393243) (lf 138001394393243)) (lf 64328208785445) (lf 3547567))) (node (node (node (lf 147337511141389) (lf 954870333587488792) (lf 147337511141389) (lf 147337511141389)) (node (lf 15503532199) (lf 7084324435803647606824) (lf 15503532199) (lf 15503532199)) (node (lf 12953575613) (lf 81373390077966) (lf 12953575613) (lf 12953575613)) (lf 1859763)) (node (node (lf 86321931657363) (lf 1080971124496269356) (lf 86321931657363) (lf 86321931657363)) (node (lf 61026184060943) (lf 806225706286743560) (lf 61026184060943) (lf 61026184060943)) (node (lf 990906280989720716) (lf 6936768489915630878746) (lf 990906280989720716) (lf 990906280989720716)) (lf 2089087)) (node (node (lf 33537319477275) (lf 131950724448368) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857885867424759972) (lf 1112503468176310308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 990888681219342384) (lf 14832853203) (lf 14832853203)) (lf 3440927)) (node (node (lf 53328528793629) (lf 774704905868115996) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860061) (lf 8117450172732132589576) (lf 68723570860061) (lf 68723570860061)) (lf 16175128805) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 12953329821) (lf 837755299040804892) (lf 12953329821) (lf 12953329821)) (node (lf 139101174472885) (lf 7231790286609372577804) (lf 139101174472885) (lf 139101174472885)) (lf 62129856700463)) (node (node (lf 14026924173) (lf 963877533110681628) (lf 14026924173) (lf 14026924173)) (node (lf 11342766217) (lf 810742497369554988) (lf 11342766217) (lf 11342766217)) (node (lf 6778691653) (lf 1071934784022298638) (lf 6778691653) (lf 6778691653)) (lf 1135041811574325428)) (node (node (lf 84023517438318590189256710) (lf 107214464286772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688745) (lf 16577036300) (lf 62125695688745) (lf 62125695688745)) (node (lf 131955422773452) (lf 120956614574106) (lf 131955422773452) (lf 131955422773452)) (lf 17047716032)) (node (node (lf 103914654638235) (lf 6346436649659320827928) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023615) (lf 114354578571315) (lf 2023615) (lf 2023615)) (node (lf 1135028616763703500) (lf 8117504248913009967172) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3260715))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 55528894341157) (lf 1080949679992864796) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 720652910891106316) (lf 4228341791) (lf 4228341791)) (lf 62129856716849)) (node (node (lf 14027202721) (lf 107212987695134) (lf 14027202721) (lf 14027202721)) (node (lf 1342130966965370924) (lf 7084360467899201519662) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436383241) (lf 87970862596116) (lf 5436383241) (lf 5436383241)) (lf 8389615675)) (node (node (lf 10805780631) (lf 1035935129564659776) (lf 10805780631) (lf 10805780631)) (node (lf 106114751766697) (lf 806234503185203220) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510330785941) (lf 8781532972581023940640) (lf 121510330785941) (lf 121510330785941)) (lf 3195149)) (node (node (lf 6936696433977169445004) (lf 1080947480969609240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12416622761) (lf 1071971072536854608) (lf 12416622761) (lf 12416622761)) (lf 193520556802080) (lf 3522871))) (node (node (node (lf 11342520455) (lf 3473791) (lf 11342520455) (lf 11342520455)) (node (lf 8412490009117514285188) (lf 774706005379743774) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356260913) (lf 107761535320076) (lf 35738356260913) (lf 35738356260913)) (lf 1007715)) (node (node (lf 29138736029715) (lf 107213658980392) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915728511117) (lf 1080962874132398132) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794243) (lf 114359142055956) (lf 1794243) (lf 1794243)) (lf 1711436586065756220)) (node (node (lf 10404368998033204142098) (lf 126456924258400) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661720085) (lf 12013748250) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150809) (lf 11006427172) (lf 14430150809) (lf 14430150809)) (lf 3277079)) (node (node (lf 12819112095) (lf 8855193845887406506012) (lf 12819112095) (lf 12819112095)) (node (lf 1126004373065261210) (lf 87970057289736) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16443547845) (lf 3260741))) (node (node (node (lf 112711552966797) (lf 107212585238552) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503581351) (lf 783718700582027304) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171361) (lf 84671925010446) (lf 106115557171361) (lf 106115557171361)) (lf 8389599349)) (node (node (lf 99516339658901) (lf 1144021519279570988) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524477583) (lf 846775145363636232) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465167) (lf 96767358402586) (lf 5436465167) (lf 5436465167)) (lf 1720444884563640382)) (node (node (lf 51129237069845) (lf 139651063988344) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 12013928496) (lf 516153) (lf 516153)) (node (lf 2056411) (lf 120958090969136) (lf 2056411) (lf 2056411)) (lf 3211553)) (node (node (lf 35736342732825) (lf 6862972507520915324956) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311917) (lf 9127378952) (lf 68723839311917) (lf 68723839311917)) (lf 16108011748) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p26364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33640dc802f02150f7e68a832f05da192431b861507be288e1e68a2300f62aa2762c0570a260c5c0654ec389fa36d2748c4ff1d223272760c6490e413aae2638eaa9d23363c7568e91013613f427c8db50e0e16cc271858118ca3afe68a80750e8a203c3d08ebe9d3b38a412d4e919a8a3a442328db10b723a7275ec32f05da3af2755c5b91d553a767568e9d1b613a4627e84f91d223aba75fcebb1d7b192431b4ebb89920bb475cc3cd057d3ade04b8eb58096032a759cc011d6315d47414eaf8aea16ca756c2c91b1d3aae0c885969d53125c27980330bc612aa753c0d31c013a960368d8f062e13e46328e9b10961e9c197833305da0a1404b80150016005c0258bff051a01d46af8745101e1f247518171033206046d88e011a293a8e205835d05d2096a750c18d00ed3a7627f8c9d00da363c74e8171030a065c68a8cd91d3f034c2c081689d3b363c6f98c6509fe327426385971016201c407884b0f5a1dfc199809901362ffc6a28059041d37ce26381991be53a6e39f807518c93a6635686a90b6d3a5e26984cf1d2b1ab435485ac9d2705ec72f4e918e0e36d2747c4850e3d3a360ba8cf7019e395a3b7c8270edd3a2e39e88491d131da4743c3cd02c11e8e3288636823705840b1811b0f460752742c1dd1d071c1c2d94e81805a01a2377c6e90dde19ea73fc54b021939f636d86490e4539ee23d8489074939e626884d71cef0d6c1ac80248c5f1c8c317871e9cdf203c3d64e698e0e1c6a70fc1dd0b5d35a6158814700d1153e01b84f10a9e12a267bc18700e5313627980808b6b00e425645b18b6a136c2d848e7805a12b2442c35501fe0f041bc4863844e373a3fac5f305051d963fa84cc8d631d1c3e587fc89bb139426b806b1c3e087c2d28cf709ba1ac43b28185030631323b2cc51030235a2358c06f00d6239a26ece1f0432088410f8e6909ae01ac26e806d1162218c44281191cde1c5c45686a10cfe0eec3588845102e1d9409b80571ceb147c0624cf7890a387a616c8390e75239e67b8c2d033233f244ac8e7112a0fd444548e787ee101c4734e73861609fc3194e1f9c3e01ac03680c70e2e3922738c3c300d138e671c88569cdf139426e85b29cdb049c0f74e699cd219547244e1f89ca01bc26e806d0b6616b42ae8e1e9cd7151c0df4e6983e201ac03680c687a70d440ac83d29ccf0d441e9439387260e3c0f74e6580ce0302731c7cd1cc3216442b4e5f819e057a72ece5300e91f6e42587da9cb7150c2544e598c96147a72bc15f1baa1cf272ac5470b41394e3a387cb0fc139466ec80888f6321043d84e4f81d60d923e0c8590f811ad635086b49c9b115c1854e4b8896392a1bbc69307860d5420f825306ed388e71183648ec31d841b24e4b84e60cdc1854e4989ba135c28f4e47859e358a712c34f0d0a3892722c14f0445390e29c867a9c4b1a841d78e249c830514085431588b218bc13983149c7b116431a47a387161e8c3bb4cbd832e30d200dc01b001a38a41bd841b04bd1ede3db8cbc8f6b09a471b47338e661ed21b2c34f06c91ffe42887fe8f6f0374037806b0f6e01bc0358e3c9c7f05fc6734e3d830e05cc0c58c349c770d5420f83bd0d2e0de271cc859107538de1dc8e2d8d4238b23cac82f0f2938d61ab86d307c538ce3e8883f908220fa718c1370e6221121bec35506f938be317830e9c5b0a543598e2b8f2a20bc4214e2986aa0ef41bc4e2787721a841a786850472389635983631c471ebc41e4e218a8e044a70fc44d03dd1ede3db81951c2705fc6154cbd80de01ac7098cbc9c2b082439f8ccb90961dfa656ccad0306332a3eac7330fa932f6037806b1979384e7098e14997b384c65a47b780de01ac6218cbd02f633b23b1c8410ec51d8609a87610f5f21443d747358e6a1edc1c54e1d8fa21e4e4208792903f216440f482d905e20b2655c18f1955386e2f983a49c331a6c1bd4e17829e01a270accab031e3062709ce11183605e46124e11830605d465e47318e621d92707c3570d521b4c33d43118d4a17141884e0d86aa0dda1bdc35506f5382e0a480689c133564703c2cf18a53816036806b018a053c063480190b22002188c4b30bd90c3e187839b0621380e11682828eb7209c3ad4e018af605a21bac35506e937fe1ab86cd07c10f661ab83d89bfb1a5437a4dfb81a605a2243c48708f20e923eec8390fb9371e0198dc68f4721043dd42fd8d46111437f82fd10be20bc3d14df985aa01d4196873f10961e9a6fbc3c71b9537d642487989be701dc2cb8df18e86202641388088e5b1cb43d04def8286042a3c7c80f0f1d37b6425879a9bd70bdc04547899bae1e226e8cdd10f3537a62c084e89b9f373c03a4de78c1a0bcc15e4de590a220c23f1c8490fc5378e09882089bc31e64424873c9bbf011c0454ddd8116376e26482bc9bb31cf46ebc8490e9104f609e83a49bab21243b44dd38ed63746425874a9b9f090c6e6c7410f1b20e43c648158b1a1a2437040fd902e205207bc0f701fa009231cc50d0c71372e35582770749372622a86d307b9095628880968493092412a80249b8f13cc2554dc5887607f42374dc38d5218c46e0c27f0be92b6e1d783b515b536fe03d821b03910d061a0807b05d536f61d4834f047e0fe41b1429d855a0a741d245eb8b8a17aa569c32706362b4a357c6a10d5d) (q (ReplayFast.packedGroup 6 0x3a1e32a84eb0a3d344e08d84ed09f233a632a851e8fcf21043f34cdb8c9e39a23acc8390eb1320e067816298fb20fc4094a238ed221243ec478584e60c323c0c35707b5046e08d8dac87bf04c472f82070ed221243be411b823613fc64e809b09fe1e0464e84fd1d5a046c27c8a23039607b40f38d451b6236d423285b903221c1c2318785101e1eb41ef4c758e0e192438d4a238f0213f4756811b09f235146d88db508ca064438386491da22eb427c8d151d7618dc30a83e114451e0608d873b0db613d43c081b3174715d42d247878f961e1a3c0c11b09ea13f427f873b0db613e42ba8781193e3ac438385a50b5a06ac09381ef089a1c7a3c0c4fd02361cec36d8781039607b40f384f500d60c5c27c8ba3182315d4383859f0b5a1ab429085450e3e12341c68bfd09d2126c33d83d90db12ff630a86130cf52e8e2ba84f51a8e345c23281770b4a06e466d8e5f0ed221243be82070262026460047818e761b6c08d84f91d6213e427e80991d6615d427a8d4708ca16942cf8171037206ac2958cdb1a2e04c406780f10eb220e43c08515041d046e27c8ecb18ca36b427f84fd023632746da87071d0a138c2c08ebe8237046c6328ecb062e13e426384ff1a8a11940c68ea10e8a1cf439f880f1092212c3d687690efe0cbc1768c9d173e072c0f384630b723a1c6894b9f80da3ada231c4650419046e39d8c8302363b2c36d84c70aea16942cf8171036206842958b9f18c233542318d10973f15d476584f909fe13f45cf8c11193e31f463a80770e7a3a0c42481cb1d9d2e7e27e8ecb173d118e03b80cf0e7a1d0442488390ed21d642314b9f89f207742ba8ebd00ee1cf43a0884910721da43ac8eb1098e336c68b80cf08c7058c1f880f28237320c765873b1dba318426986db09f201d43a2873d0e82203c42488390f5a1da43ac811b1936141476d8dae823713e404181dd01423ac45fe8daf05e60cbc2008ba3173e134c26b81f10b0e1b6c263832f065a118c1f5845f07fa0a2408d8d110342168c67481690a5603340794edd89fa13fc27c8c9d1b6a07747584e898016005c7444edb9d061c1c10c871e9d7b3a0c6334e8985d2097a735c497005a12aa641ce891d961cec36d83170aea320c6308d411d42063423287450e7e203c42585a50f5a1dfc197833305da0a146a084f9018e032c036804b012e072c0f38207037e04b4014806899071cec27e8e891d961b6c18b84f9018e032c0258d45190615d46338eb10b4a167c0f38e6a9907119403684ff190613e475087450e7e203c42587ad0efe0cbc1768097039614541064e899d9613e426a8e8909fe14146308d411b5e3a842328ebc9d1336b46418ecb09f2131c27e8c9d18ca36d403b8eb10e7a072c0f388491d123452641cc3f190606346084ebd8e0e1d1440787ad1d793b6627c8eb08e771cec6c74cc989f239623d5c0cf01dd1cee3d5873b19923b2c05a8dac99931cec76c80b519913b663d58dac9dab1c442d94e9b8cd219c437a4cc999923a6c42587a71daa1eac6648dad193a14146da845d0f513b5e3278ed38e0e18da762c64f0f8b0ba44fa47a98c9e1e6e38387208e770b2439d8d45031205dc23281711d8a01ac6648c9d09920bc419787a710961e6c15f8d1519b216041e580d302d91e6636683da8e93126c33d473b85923b1466487ab1a8a1cec178874909de13e41798e59193d1d261788c9a8e771e64232806b09920cbc3d387a50f52212c42488390f361f143a4873b0812102c64e8dad1a2a0f2c1ae80b1057a2ffc0018225044e16040438d5f039600c40b5807b0346096c66c82850262016a3ccc4651da61e62768c5810b653b166648317018e3b440b88d4503120644762818d1842318c276857b1ca93b467658cc91a8a1194768884b0f4e3b561978ed385e23272768c73f00ee3192767c7691cbd3b363d3884b0f893ae61e2848c8f330f3475284090f3221243e14ea589923ae272fc4c71cbd3636176845d065d332666487ab015236b26a1c6d307b534ce3278d0589da147a65cc17702fa32e2674cd1119aa3a9c6d54cc999921eac04f8dac999301b47528171187e34cc62a8175030e063c6828cc91b1a079c7534c3f80da350c0f38ec519d2060461f4d4382e2350c61f8ec5031216046fd8c209a8705c40c681990302064c6a18ce91d4e32e2752cd8f1d4a072c0f38c651d96351423287ab098e01dc3a2873d0e7e203c424884b0f5a1f243b4877f0666102c1038dad1a2a0d740af8e8d019a336476680a517fd3b36096828d1abe00d408581110a8e0712752cd4508ca3a94765c2d718c93b261e684088e8f1f2c3a347ab89fe1eac64e4e918a8616823d5ce9103ba1eac6c74ec78aea13d46f9c1b91ca91eae3d58df28f07209c3c14df39d22079c6a28df301322ffa75dc2ed1d760cbc755c79910921e926f9c4651d22072c7568ec51d5631946d885b91be53b160c6817718613aae68a84c718ca2ffc746807719b21d1439e873f0052203c424884b0f921da43bf840b02be081c1ae80cd025a151c08847ab9d22079c761870703da3b143d58d451d5605dc0c88d129d57119475684f91b620f7c75587a71553212c40347ab9d22079c7628ead03963b0c38381ed09f2131c6a28d1508ca05dc1ef87a70f56212c413876b0f8a1e0c0af840b040e0334067835d025a) (ReplayFast.packedGroup 6 0x198c6f287b8855313ec6c7426585520e9212ec265002209723b8c6930de915de0f083a48a2f15dc33d44f9800a058a1efc2b107490f6e3968770832f0e2c3eb87be82370f7c04d81dd03e20f6c041806d023618f418b84f90a2e065c6d6850118761c1c74182c909c6160417487c507b21c8410f8221138e27ec4c389eb023210fc35188608a2f0f7c04d81dd023618f418b84f909f6145c75687a91d06138c2c082e90f8a0f64553476b90961daa1efc3df0e0e0f6c08d863d062e13e4734880703da025431b86150f91202e4058185032233aa405cd4902ee3462403c4f902360f6c1ef83170c7a39a438385b309c615fc3e287c99bfa1c8424683c50acd1f0e1e1848c8f43217441f86ae87bf20c41ef479f9996201a39fc5670c1237dc2ff44098c12181c2e485f487bf36b408d87a91d5a0f6c31e85171b6235142328d4503221c1c27c84c71cd21b6c2cb880b100e203c42587c90efe102410681cb0b6616041e68d1487b713e42ba83df0142026c08d8e850f5213ec2808c0718da0b5c03a873f10961ce43cf831f0a0213e42ba8e8509f62efc0ee85b30e061c2c03687a103420f6c0b547a189f215d474284fb0a02026c63680750e8a203c3d08ea51a391e7e022805b097604b46d185430acd0f7e3e180990aea046c31e84f918e21c1c7588e6918f216b40e581e7012a1b6c37686e70d5a3b1c1ee83df09f60b24548879f19022d642ac8bfc8f3f1ab427a8b690f3e2ff403d85210b410f7e1ef8cb91a290f7e6a28d1517fe336423283de8f8731c461f84fb059215d408d863d062e13e43838eb11cd231e42d681cb03ce025436d86ed0dce0f741748a910f3e11943e18d1a95231ab426a81710b4214842a38bfd19662da23cfcceb079a1e7c1908a90987f31c418b8c3f1d960ba427c811b1d62079c0e5863d1cd21b6c37383dd1912145c553cd15079a2a9a644cd411a22320623287c298f31c1c75880950c6d31c641887a8988f125c278802d1cb530ee2808db88f533b0c6d644c9892e13ac254411b8236140c3d484c91925305e60b8c3b185e05e462b4c17982e05d40c78d06982f34d40c18ce48f5b212c39f44c9823613243d480a50f5a13e45f8864b0a3e13ac25d8d88981f125c01c84aa8f5b14046ca47a98f5a132405a87a8967301bc74f485786ae37223d4c4f90236140c26487ad1672215c2808c0f0f5208647418581182a060463f4c1384321c82607c171182e06040c98199190231e4653806f03b23a9a4c6c5750b41215e3d684c90236140c2808b39195213ec0f887070c9e263410c8211145a293c51f845f0d461bfc42b8859102217024c6c64f0e0e07c43d4821f0442293c4e7898d0d46111c08c88618dfe21840ea4b39899202a43d647c58e120c2431b43dd86ae114c1ee47ad8992046c280850309f21eb43e28b39188e303c2778e58981f303c0c681911825303e6428199181d311e0b88c47013e30ae615818d02ee064461a4c478b02079c036816902d616cc76a835b1a8530ae6238199030a30aa623cc43030233b259ccb39013e32240c88ca696732ce46a78199188d2ce60c6819118e11f160b884ed0aea169472c857502e233040c6817703121f1459c8c17190231e403580d31c0205b40f487988f8b15d404f806d18721f146144cc18aea3224660809f188d330603681710302064c6788cc10f8b079c6fd47ad89921eb42778cc91ca91eb672a84c90236140c27c87c5182a321c16b807708ca1d1440787ad065e0bb43278ed709aa147a3e2cd331caa0b2426483171d461f12699ce55099213e46994ebb86ae0f72759c67b17fa126c2744ea383ce071476247c5862e13e4383864f0b6616040e287c49cfb11941974e55823614042818ca90992046c28080a5181a140427c8e87097636a2264c11b09f6364408d850309f613246504c238aea3952264cc2301361322411c8411045308e26481dd023620c403684fb1cfa3b640cbc1711d4631a40c2819718663a7c6114ea382e206040c981991d6539f626480a1023613ec602811b09923aec27d8831059201b418b84f917722ef463580770e8a203c3d687c9065e0ccc1768285051a025c6b1800b002e014c0288ea31cf639f275dc11b1062344e22e8c118e0e3b02418c50109f636e23e3c5210cf5132608d84fb099236423b4c8310cc51326608811b0a0613ec6db8ca11a96064423282c90992072c0f38d1b0ed21f0e1e6879f898e344a3b4cebd0235132627d82c91b6e13242c084fb0a0236e427c8e82899313ec68d83cd1a9611940c884c9098e3af420487c70f86209c424879f0ed23aea75ec6db09f6140463a8db89d77058c00282c09d6f04b41034eb39a323a7c66e4e8b802e097a430c8610ef3205c3bc4d8d8b023a0a689c40902c237543e14c118236140428184fb062e13e46508db91a963ac423281cb03ce346c0bb8d1318d613d47638c1119be1b6c72f876910921f0c1648ec89a2705dc26382d71d163a82659c177031232ca608cc1103ce3ac208dc11b1b1d336e6c68636982301b475881ed18211cee36d8c7482371cec36d811b1a2632742828cdb1b69344e08d809f1a251d5e42587569a27046c32a811b01521cec6898c651b62066476580790e8a203c3d686db1a8a1194199871b0e0e0a145d883170e361c8c30386090e1612342e483910be9))) (q (q (ReplayFast.packedGroup 6 0x112475d4f7d8d120ecc1fe8e4e9ef710ec2354f7989d639aa7bbc42b11093dd634b888487bb05941ee4f73876a1a9c719846a9b7b15d46de4f7185ba02027b7c0731edb37647964f6b85f61d2c63c4f69845209b415e47b38f2a1eca794cf291981308e0d88c229ecf15ec2d04f6589c616827b1c6a71c6611a27b0c02f037202027afc5811ebb068c6604f5b831e01ca7acc57b02d93d5e0a8813f074937de2868df69eab060c2b785949d070b3c1138e829ea7072c2d94f518ade1d7c3fb4de5819e37927a7c1cd0111218e16788628487089c1214f4d8a1e16ba7a5c56f0f7939560ee8e549e93375c3d24f47802a01a279bc58102d92ce60f38b3899971a6c79b47bb99961eea7a2c6cd1d753d0e2e98c3a9d8314047604f41851a267a79fc02f09e6380279ec57f09d13cee023850301113ce60a485669be715d46f94f3784ae383279ac7070c653cce17b808c9bbb05b46ee81689e63001415e4deb8a0a37aa797c3af0d4d3cb617d8c789e57089c0044f2988a605b2793c7f10dbd3c960e582089bbf0bec6ef4f238c260532790c75310193c7e01f8e5e9973073465c4de58926011c0e680091bc93c7601984f30a8612a21efc29f07bd3c6e0a9814107493c663d68cf69e2f0f041bc4f15893e24f2789c30706120e92788c1eb03da0e922dac5b51d02094c0874f0f81a605b2786c4e902da1b543c04f0b8aea167a784c4a90956176c0a64f0786ba0912782c63d0c0d3c0e12680249e03178c2da4235846a1c9277fc60d057915de0288053074907960f285769dfb15bc0e6876f02bd3bee06680f09df3005c1304ef797fa370231dc6370bee18ea77ac14b02760e92779c1cb0111382e0148e0a9cbf073472f80889de3033c0784eef81a63bb60148eeb8a8e052408645298ab214a2774c0470a0607340ba8ee781123b966ec80729dc7179c3024dc180de3702770c5a702da377622987988f5313642d743d185e2089c6ee43cf879e0f443d44edf844e0b1c12080df0e51394e7298ce49dbb1d6c3a14edb85aa01d2640cc8101e53b667688c78848f091c0124ed782161a740864ed5877e3832768c74b0f5a01d2767c10b021a3b2e34e8e0c9d931a6c1be4ec59d4601d2761c2cf1ad318341138d689d8318343de4e7f806e39fa08ac01f04bd043e08a800f021d3afe3a58ebd8f5a3ac61658074833707640cd4ead88a21e62753c2cf00ea3a9639e8dd719113a8e419873c9d3f376463c48358e8a1cf43968dd710693a4611380791bc2379a742ce5b105d3a0e392873d00f139a66448e5b9bb201e272bc211012d376e6ed8858991314146444da38a0a368a72ac50f0b65053629d85490cf504f60a6813c9c3f1f84708c74700e5381e0168e018a9612a2511ca231bd137ee0178112996719244078707196537de38385ac9bd3033c0bf815e8edf1dbc3a780889bcb1d2c0444ddf811e374415e4dc98d32154a511ca2319c9371e11382bc9b8314346f44dbd8a1a13a26d1c03f1bd532ce2718632904308bc65947698ed220820cdc19b198135a617d82bc9a8718ec2d88d358bce34ce2aa84b69a3b15bc0b04cf1832a01e2428c19b10a133ae2c0880e99cb14bc2504ccb90521892003cdd50ade001c0af4cc98eba21720b1cdd50ade058c003c0070ebd33060698168997300fc0444cb38bba329e2f785d0991300fc17d808a990308dc3924859807e022a428c0d30219213e17882be90970aac03448498b66210636984550f0120e617b8c78906f000404448358116000c15e48339bae20be1788c788b7b03f42de4827807e2076178808a80370ef400d47c58a221f1240dc0291ad1205e2868ed6901f143474148038a223a123ebc50d1da91bf61638e068d6705ec70845eb8d4a17aa2f6c6a50bd917a635285e88943124425046a78d421aca2abc6a70aad1a8e35186fc8dff1a8c37f46f98d461be237dc6a30df512de24984b686c70d3c1b1479986ae1e623e5c50d1d611e5e3eb87968ef71f5c3bd47678fae1d9a3aec8410eb91cbe3e5872e8ee71f2c3b947538f961d4a3dec84b0f79002642580088f17212c3c54573902e15ca3f5c8170fd51fce417881c8fd320bc3f4476990a21da23f8c851109d1dd642c87748b8f203c2e3411f904e047a394c8390e511f9641c87e48ebf21243af472590921c92331c8370cc51fbe41a86628fdb20cc33145c79036171a2b9c8030ae513363f884cc8f7b1fbc26647bb8fe613323afc7ed09990e2e3de838a8ebb1eec1c5411f8ebe047a393c75d023d002639380088e5f1cbc004472b8e560022394c72900111c96392800898f3140c6ef48e7892e239a626c06b189916d624b85b482d701bc0b5416780de059a0b6c06f02d905be037816e84ab01b412a409780da025a1f1c35707c50f861ab83e082d301bc0b44529893214a2040c06b010112a624b84a881b70d6c06d437986aa0de2638c6ab1b8117d635585f4987f1a3c6de45d189361742253c497094d12be24b84ae895b125c25644ab892e12aa118c3590461153e24b854e9877125c6e34aa782f6033c72b8078952315ec4e345178af2145a4e3c4f11d21218626784db0b4120a640788289063143c70f48078bb6177c33d4235846a03ba3e4c4f10a8626323dfc04d009e0e923dcc49709e2150c01c84a88553157473d411b82360aa46c847a98716) (ReplayFast.packedGroup 6 0x171e34086a6828f00a40a34495892a171a803c3af200d40ee21e8ffc9c0300dc70045298afa14a2675c1d919d5401628781ed08b2025a7b0c4f51ec13fb627a8fec9c5310747144fb9883e40127bbc0331f7112be27984ae86f70f041bd48218d2e3dda1a9c61310410d461a88353207318341605011a0223b0a777c1a71ddd40de2258312a06b1ca43a64e3d9c7a18ca7e2c0351f89394e7298f8ea067152c7804c4d80663132808c72d202140c62838d04a05f179c69985ae9dd73c6c0344e9d82923baa358cfdf0d623a72419c8330fed40b63c6879ca05703e4012474989321d22770c4f50372034c2bd8ee11eb93bc60b98ef09f7b178c7de419b8b02066a7b3c4f51ecd3ab60b5816f01a6072239bc65901810f4639b8dd70e7237b41e84417882e3ab2814c0d302cd409e2ae85aea04b1afc370468f8d1e0d92811c17b02fe31ba80dc687203530ae037806b182f30ac60b50218d3a041c78b4f7581fe3dd200dc69d020e006a80fc3b90d4d4076201823f06c5406e35f83f50dbd40661dc86b4a02f0ed435a4ff388823fca80ac6bf0dbd404e7308ffca0231d1403a4f638d0a3d8a807c059052940361d4868b06c61ccc42a86dea01709a414750098d160d92803c68506c540161de90038d2e3832800c0ff037d3ffe09081ee9ffb1ae43514ffb88a20f8a728c4ff1beb394403944f98f9a398437d42bf9bea375415f82bb099613e27fcc6a70dc23fde3f8883c9b9b37341224f738cfe3dca7fac6f10b493fce36186a29fe30aac0604ddb8e7a375c3a2872d1bb538a634e81091c513fbe3c9828e9fb330b402d4f7580de01ac0df8f75038d3a161658e849eeb03fc27284d7078206d41bc8f750d3a167a7d8c70b03be16ca08fc655023d3bae0148f471dd53e062a385669e9302347a4832e9d3b063c03b4e7d836e043208fc649023d37ce19683b1065d047e6d08da909fa195c7ec8bf91ae218f46cd811f192e011c17b808b0e961d446eb8ded1cde1fdc7c08027015a34f46f98d5d1cfa36247ef8da5020a0b146b44e7d85a639f26f9cfd917f202b469e84fd008e195c6b882f70116375c3fb874f0f061d343f287511cde18f45cc8b9d0a3616e46d284f51be63a740968fb11fdb06f47ee4fb189ea34f47ec8bf9004e195c6b8863d1b123ec42328207065e07341628d0d1fd706ac0404e9d89ea37cc2ba82ab004e01a42b38565002e151429c8555096e179c30285dd0cf61c0c373871f0b4a01ec0de8e9c9f0336846d486571b36047c64b84fd008e35c417b808b0e9a1f943a587ad1fb22fe45cc8b9d18be031c76d8d5d00560aac0a780690aca159c026804f0aaa148473d84b70bce18142f085dd0cf61c0c38f86e90dce36246d282d7033201da08fc11f18be3f64664c09917f1047e6cd86571ae23fac3a2872d023e357416a8b9b844e379a08fc6571ae23fb43fc8feb0e8a1cb43a1863d09fa146c41287a71fb22fe40258b9b172e00ac1558069014204b469e82cb05e618347c08de7065a0cbc31286270d861104001800504520ec40fe84b30d46047c6644fed8f5a3fae32b8eb11ae11bce379867a9fd30a3416a83328083010402d4fe780ae03227ecc6551fb13f9640e8f4906593f760188fdc9fc719ec5fe849b1b793f8637881bd09ea2e8a7efc5b90a353f7617080809bc7062c6f14fdb8c1a3e027eccda1097a366a7ebc3a105653f561e0837482c70f3430681629fa704b41074fd189c20092745cc5f05a236226f0c00b1d1533c61678ec31bc233c27e7c2cf00e93f361658c5e9f971d2c3d68f8e9f931cb416044c7839a08343bf877d0ed6375c0468087098e00040af4fc7877e0dd2231c19108c53f161b6825a9f87069459c4fc19f223e3a0cbc351087e065a7dfc26b0b8b17142f64fbd89d6303a1b7c25f04ba08bc1b7867a9c4315bc0bc815e9c23009c7dc480d8a863882334c4ed19d1197633485528a6f063c2cb8e11101914d633a86690a6a13ac2a945358cea19a42e484ab0aa504e629b865d0a6904ce09c838302653eee35c86f89f7313cc2544f6783563d9a7dbc067078e0552257c033095d3ed61478e2b0d4d3ece32c851e9f63362469e8faf8312334a7d6c3470c113eae1a586089f53002c77c4fa1839a0572710c4f1094d2abe0dd810e95571a0c353410589ea06f404040fb820a03ec0124aa386aa0d6c7104a9d953a356c7d04a9d9ab6314a54dca9b155e2a8c1f38aaa95372a6c55283f115392a6e1f583fd15350dee083837a9f4f13fc0454fa58c9218226fdc35506b637ea7d1c12500490dee34e837a9ab7356c6b582d91ab1356e16b82d51ab53e8662c82d318951b2e21c831d04d21b2a047c0470a06023a797c6851e5d3e7e41f882a909b1f044264f9d89c6136c7cdc6ab0d5218ca7ccc03502153e5e5998c7917593e563df80689cb3142472c4e51807e39423d1c7070f4537c641b815e8b5337c42ca45a38b46134c2d44f938b0207642d74de98ade37a23b9c77310193e46358851a828f051c1b4810a9f1f06540394f8d830601ca78fc13102e6033c07887551bae375478f46cb87621b2a3f6c7950fd93e2e13582929f131a0435747678ece20627c3c58102d538760128e7704f20e92365c2951c3a11ba09bc11903f604da364c6c90d9613a27c2c4450df53e0e176803d012d3e0617982be9eff)) (q (ReplayFast.packedGroup 6 0x172434986088b93182430385c90bc9021e17681cb010d1b062f086638bba19ea312c14b0a9a159a308c5451c85175e2768e588ae7195430445718e461174107453386da416a24ac4770e161c82115c22b092914b68028eae879f06040ba8d3680931b040248d7c85df052442541a18342415a0cfc485033e088a143cee3065906c60a28547036108a63248cb280930124360906e809302840244225893608bc01241eb8aba15920adcb7516ee0f7a024c6c1009236e48308d4b00e2143c0f58b9f02b60aac114415b85da1b0402590611b5a36e42808bbb176e01c42488e0b19be061c67b87450e7a1d043d68e6f10521cb43ac8287025a018c16590830c1a3f6c15e8d630ebe1b140028225045603c4077852f0a5a14cc1ae87ef04c215cc2ee815b18e23c12143d0610d82012c7058cdf030e0a1c6dc41eb977a2ee402581cb03d6079c0f683df1a36382c0ba8cdf00e63a3406787410e8615bc3ac87831b6e0bbc096828685df072c07882070a5611742328d910de20a2e8398560850f212c7488d628453358c76d87450e5a420a072c57b02dd012628890610d82352c6d68bbd177201c43128d631db61d0c3c18d13009204b40a48cdf030e081c0e5822880931b046a58d1320c201c45de8bb90c4a358c76d87430f061d043ee87590e8a1cb43c78e6f0e7a0b542888bbb176e012c1778b9f05da089c6e382bb0c22183c197832b0c7a0a1414582871c16337c02490af094101260c38491093e14b429982450cc603ac0728207046a01240cb42ef9db61d043ee873d1baa1d1439682d5177a2ee45dd8bb7009612440e581eb03ce07b41ef8d1b1c1601a40ba8cdf012a004455380cf0fea132c2b8815d074a0e9c2b3852b1b8e0bbc74184a10092175c1e74aa78396079c5538d1a8d831b0425c8d788d8312e425f86c117fd1bb634985e48d83028483084b90dda18fc75887450e5a18f428c86c095771ad437cce390df51b065d88bad1b6a01c463a87070c4a1c846af82e705963ee41138ab715762a7c797883b1cc21be47f986c10581379e2f387698ed23ac25d7c36707911bb625c86ed01422eae25f8bfe955f052455747cb82923e02376c4b9097e2ffc83082cb0dd91da683a87448ddb418403a87450e5a1bb425c80711b6a1da48418d5e8ed312e483080750dda42145d78bab1b6a1d043ee87450e5a20a439e804b0922212c0a48cd90f96128429685330c1a379c82a8fdb1ed21d7c11585ed0d8a1da23e5c2ab0e8a20a483f46ed897212fc8308bff059601d43a287430f5a39bc3c187f90a22351437685151a2635140258071065e0ccc1768285173e382c0e58cd9030e0832312c04b0c491bb65d88bad1fbe36c43e585750c9231d46fb81eb03da1bb4373855907be19ec2f78606a1730b546af50b7877a0e92312c625109542d61558fa4a16715542b050b19f3a3a62857c5d30c11288e2b78a22879f17541e747d78aea1f5a855c3cd1fb537a628781dd012d0dce2a6837302211dce85587731bd13b8e1428ee2a15b112c39050ab8ade14bc0bf8594a1531ab435485b0a14f0da41e44cb383ba1c1c65985b10e4217cc15441b183620432852c4851821428e1e689eaa13f40841bc86970b4540fe37887229f8b0a7c81f85648f5705dc098835f0f55007e0db836d1f8a007c7cc453d8a7a427a557c547155d42862ac867a8dab1b541f0509f81aa14a284ec22f0ba1426e2be90998ab237da84bc3cd02ee286a7f1c6e70dda3f8a84ac07b1bc1424e23282f305920cba787c1a31e1d42462138260909700ac425508f87fa3892846c0d70049422e7158292a1130d541ac8260a10f093c1df842706e9421627e84fb1b69420e11386fd1bcd420631e8608a0ff174c30285e720a90a9e1538299074941f65fe8636a0f7154433d5079834a05b283bc121074941d6414905488a3114418642bf85920afa82ac60d20a941ce2d5871e9d6f00ac1538eb6955f0db45575071960e2c2c25d8ba4960f12fc25c8b069b1b14440f38d8ca0db1cb43c78243063e371a7b3c56f1ecd4186830906d20dd1e7e3cf859aa0df36b425d8c04a0c700140794ee18a8e3fb47704f6782f21652655ccab0dce1bb47218f6683cb07942f990629fd713d47f5506d81324184635506b861207b412a472781fa16ea312c50f20d608a65cf8309060e3c6a0adc50105e63f6c6f3875f0c4a37cc0ad8003045215c42598727079d41ae155804b03da025482e8f1aa0d33c6c2b35067853e41962f98606a0c7079404a8e02a0c312fc25c906117fd3f161708fc484cb0a6c13250618972417e04c8c64a0bb17cc7014eb786d6096a3d2ceb70acd0afe2328177079a0cbc15f87a4a0b7034c0d28f98a0b306ac82bc57b02d532ae27a81ab1955410e2c09042a0ab0bcc3124ced889a1232655c5a50b46151428b46b38d6632ac0c3819519d932ae3598cab19693c0e12c8f02822b003c08a5053831a06646a450518392410c0e2504f8ade060c2cb504d802a05ba09dc05103d61574068813b02553bfe1138efea0970d6c1ab816ca093034c0d2803506da044a823c1e7012d3e467c88072a08b004c011825aa087034c0b750418d36383281fc6ad024e0e9281ec36d04b9058e0c281629bcb140c6f24e5f82e6397a77ec1791df90f4616383d09d230b2c7484cb38a1a32ca80ec6872039) (ReplayFast.packedGroup 6 0x2c16582828d16e52bfe2a58dfa83732dfc87c8b6f03722cca56bc06b092e00cc73b41b983722b5c0ba8b8515fe2d040394aff858a2bfa5c2c1b915ae05d403b81cd0e7a375c79d8bac96832b5c0e681b902ea1cf46eb8f3b1ca22c1256bcb41175a011c0dc84ff170a2b5c39e4b8596be01dc0b8904a968306e4162875516222bfe68390d48eab01c42898057018506e60dc8755220613fc56bcdd70112072c87f8b5e8eab441458e81b90eaa1df4402910915ae412c5af4ad782e22b5c5ae8b0d034606a45a68b85026212fc5ca8f771d5214ac5bc835f01e92b5e5af85b902e20d5c1ad81a303522c047bb852b0b2a166c2b4816f039608241068ad715fe04c45a05109815e2c72883c2271b99441658e81b917873a845af41b983722c745e19105169e02bc58884bf1e7e2e62882c4ff019e3bf4881c047175906e61ca8399072e0e3458e81b92196440c0578b10a2073c7c25f852b1eee2e620dcc02f037144061138de4a1ff0d5c1ad8a2ea09716048254ed385a220d2551c50d1da506e60dc8aa2a1fb1d143968ec29a0f0a8c68350f996fe43e487dc4bd175943e60518b10960343dc58084bd171543de25c8baca1c7072c689820c9d4306ac75050d78096435a517c58102dd286e51783f1143506b60d68ea0a1c3435c7bb804b018d41e63459024a0a3033c77e4f258b0206a48254ea18af6412a56bc35706aa0fac1fe8ad68e7f1c2c39f4c5d81a60f5c83c4bd199ee1d0c3c181871e490b6e34d867a846b062c62e41638146058c5ef84bd1a96058e04e82db046a3a8405190e121c6391c2f18be5059e3804269854b0a9e140405180750e8a1cf4396865717a22fc40b1903920a22f5a871c54f181143860518bca9d433a8416d80a321b712e45fc4ea1a1c20b6e04e82da9c8f00dc2a584ac85b712f430684bb008a08d428084931d420b6c8718c6b1c8e358c2a78db71eb6063c3a2873d1d061cb43af80cd207215a42b783cb20f2346a16dcda1054a178c16d4ea1846a36448718c6b05a23a843a08c2d0e7a1f8c280854b21b543d62c08849208543ce25c90f1897a2fe286ecf1d17f1427e2958f76846b027411a4ccf8782427a62dc11502d908d686e8ccf01462f2411a84bb18b508d68698234a1db079c2d94ccfa1ba028c60284bb046a43740518ccf21a62fd2667c235054a4374876903f199d43b611a90dd21da011415285010c2e028c67b873d0fc643bc2f18b930cae181c20485e707420e4425b81550aaa1592877c2a5205943b686e8d4a9e9b16040f38f4ca1bb12e486e50eb81b214a286ec235097a4372873c5b91f8143760518bf921a70a9481fc6570de7178c3044235846a127437990e2942b195c81f46f3897208d611a8d630146186e25e8be4846b285425e8234894b186c77f42359a9631ac66f90e7142a1bcc723813121a6011428084930c2e01e439e87410fc630b43ac805b050a08d40668497014601b432b90750c12181c20485e707420e44029827b096e05540128555094a158a379c4f10a8643ac6c890dd16962d2440685db0952003c37950dd9c8e061c2a180790e8230b439e87e321b943ae2a1850105b23a8439e87410fc630b486d50e98e0619ea710c00f0a51285687390e1014643a45e58501014628545ea8bdf1c42302467b85b90e863f04404863d09062f4429587ef0b352f4624180a316222c4c39184950ace158409185590e7e176c3774a15814607245e88bd517be2fc4604835f0b7243ac50a8fd50acd43ae2a4837d14291bce78585290de543a605184f10a862c4c58890a1901a3c2c2ef85db0ac21b9c850504da09a025a873c0a321cb2fe425e8da0a0a30f2c0f390511671438e6d084bb21c3028c60250df81a641e286ec50121b7011432b90d98ac2159c2aa812d096e016c2f382850c0d42be32b90ae851f0ee414750d7892e00b473b50cd91ca08f44795039844e40e26e6c35f04890f6e0c9835f1b9a01e20aec3db02b9432e5a88b4f0749341e015907c996b05ec6834cada19606548664181995a06040cc8cb49ddb06ec77650d5859e2dea379c6eb0de532ce35586650cde32ca869c187031e33725ecd07508112f465e88bd9179d05860ae8161000a132c16043cf879e06040cc8d1e879f34240c18d9285430f3c684818d19dd0a5e15082970749075e0eb83d5034138865ea818717bd20de0e688371c414346868818d03323532868cd37031e364a13ece1d04fa0e925eccbd103262f62867c2d11b2143360c98d92a19733340cc8ce0965f14ac2b34b2d965a2cbc33d48358c1a20d2864c0bd17e1431e2818d8ea18b060c67750c3859e3592860c1490a6542fe1678d5ea17b0b3c69250bb9012413a85bd075009e1022842c44f0c6d41be180906ea1070694660507f88e61efa83ec35506b2096a83ac6ab0c0d40fe241903ea0df0c0c1d24bd1830e06345e84bd3831e061c5e950618ba615ca82ec29d0c11415e1aa90b686d30dc41b490570749416e38384870e41415e388853d20f940f6029905ca05b195c3044fb589060d3231cc63909c617cc243855d1bed3e062ce86f49ed340b41214f178332060468c4ee387723ed2757c00101e5390e3ef875b01e932ce2f2860497771a6c78b4bb78d5218e216dc2db20792dde3548720954f116c39048358a0a0bec3fac83500e91fbe36d87228d8b)))) (q (q (ReplayFast.packedGroup 6 0x1b92238c355077e0e92236c47106fe11b256ac40307ea2b52527ca0f063e293a5b9c68516df388c7974ad987d20ffc1fc8ad896db0fc483c429b853640f21b9c03506e52da62498ec0969b0b1c5cd409f813e2d32307c0d31e5108ae307822a8faf077c3eb4b678a1a42c25b1c0e316d12d7e02a8bb896a714346a14a9180de3c321b7d08906dd00de54880371b2202945f880371b222a442858e871b1212ec6c74a919b1e00dc6c88b53152213ac6c480371b2212ec05d8bf096bb1cf40394b53806e364454884eb1b12324c5a98d8f097643225a9c0371b2213b42778c5921a201cc39e8d6b218e00dc6c887e31bae135426984cf16a6072c2d78d8f0aaa011c63c8839096e0bb46ca85e70c9618d25a9cf3b1b1d2d3e3a587ad1db52bf62838fb28f1320bc3c48b4e952300dc6c888518a0e33a2402c28d1db6373c3a080031fb1043601685e3055612b412e90211d010226163906c806f00dc62c8089021a0264649410d96a636246c7803718b202242798e07188e38442958d93015a34dc2dc810d0a76152424b8b89170e3bdc6ca85b5015e35aa2dac4fb15fa20e2086cd93199a34dc0c58d090ade165404c88051926375c56b4089821a363a01bcd8f006e2144044810d897a2fc2044cd3709f604346668cf70e7a1d0c6eb88090b6a34245ae8c93008e02240e58581101e2a425aeccf70e8620245a98d89188e364c27d85b51a12439c0518d6b0c7e36346ca45b589f62d4c6c48c471b26439c2dc8ee9209e324c36d80a31ad618fc63a8d94821b2d4c6c48d37188e00b4038854b0292239c5ae81c5021a043c00a869b00d216d476a4b5d96a636242a588e70292311c6c9802d09f6034c088869b16ba38342b183bf00e61554705873d0f5a00f43f187f9096e3f7c2f38f0496bb2d4c6c4854b16af178c4734a919e5a3652428c0371b1e12f45f880a1192602e47428d6a806f2d5c69b8b531b1200dc68483cf02f613c47008ccc806f05c45488cad006e05142a5885096af05c45a98d8903e20a8454890d096ab00fc17d8fa696a712e46c74007830614140e680070e7a3d6a3d1c50d0f4520de3fc88370fed2d3e14682c71e86090a5a6c09d00912d0630a8f08967f063c7424b3d9d4a3d6a595c03716552cee2828f329667193c1874b31a122097a189c45706252cb670f84a09657152c2644b299e321d2a593c57b034e1682592c58518b92c760c38e1519ed2c3617b832e960b01240624aff814e058a57ec63f1bae1fdc7ef48378ed6375c41b4afb892215bc3af873d1f192be62ba8df70e0e15647f1871a95ef18fc27e851a95af073479d4ac598ae30740bf8c2e957f125c2788dbc954b00ac77c806894b70c8c23441258a4e049406d4a2b80623dc24e4c0e31721269e0e5880e82bf1dac0af49a1805237ba41ac2cb1069166639d8598904f053c2b3405581c643ec5888055015a2c7202ad0fb1622038c05c8055173201c428990fb162221ac5998b7f05e2209c4e48074904f209c5bf486b8146012202ac397073221ac04184ff13422dfc17889a7162200fc045874b0f5a01545bf8b1d104e01d24e4c73d1bae3e5a02ac05515ad269e43589a116fe0bc404180e3015a2c7475f8f9693432eb407180b9097a2c42435cb3310d221aa4c4c09b163921ae87d8b108cf33aac19641b9851a0bcc53a40e38a2606e418b80e30cf201245cc80cb10d301b486b482785962c7239cc83d0d4d19e628981b9062e038c06343599d6a095215ccdc30c0d098e27f882681c7038c87b8b9881c70d641aa80331312038c17085e304c5038e0dc8317131200cc56b8397072a0e6415c80e300960c2c79281ef0e7219e45b18b3f16562d541788173039a01ec4e4473986aa0d6c0db805d021519e64c48ad701c6012c7928b6f072e0e541c6839921962eb4599910116bd038e5b781b9062e0ae45bd838d072e0acc58881b907320e344c4867902aa2b5c1468b4f007a0d54098805b10d2268403d8739130a038c7954679836e2bfa15ccaa50a2606e418b898915ae00cc1cb838d189a041451581a9036e19e415980c90126296c1cc838d02aa06e415c8afb097a2d9a15cc5b9057221ac57b84bd168921ae0988b1085730e341cb831705660d5c4d3899f10d6269415c828d160a0c7c57c84fb1ea2146a52dc399071a05545b68b4d161a04c47a04679931231340db81a902e200cc08281b9062e2b5c01e8397072a0e64025805d03de0c2c7bb852b044e296c33c8b5d169a2e9c6f28b3094b7089c5b38b2916a62cf4249882f019e40d233cc5b90cf22cec59281cd05e2296a33cc22706aa19e45938b5705e2124c41789a5151e1d2c06f80088cf319dc339866d0cf215bc0678595100a375c6ea87251cbe124c5964aa583720b141638a2b931231340db81a902e200cc0828ad716c62de45aa8b3f0b7215bc515909f0b2928ae01e88051bae375472f8b2b00962bf425e8b7293132e1c55f81b916de0c5c1ca838d091a2b5c28980c901222a920f9c98903f607cc5154989937607dc4c44aa588ca19cc336835706aa0b24562807b15362a9437a83cd17852b161ab835b02ce425c5af4abf83722dbc2328317072a0e342468ad70a260e5c1ab835500960c2c59982c905e22d045628abf07de2e1603d8a0096830e541c6848d00d619cc336835706aa313454d8f8121c1) (q (ReplayFast.packedGroup 6 0x8cc38c827500ba04e44ea89d9141e278209cc2fd02721ffc5128a530d860a423ffc3b9155504e641e88450ffe03f409c85bb013e144c06442fd940628ec51b8a3514660ee43408c5880fb06045bd844d086a30746fd83d920420f0403e86971042400c11986f50e321adc521893305fa280c51d8a37146a27647f9826907720c7c7f7885c8df329145028a31148228fc4ed86830c3a1be480f42fd80fa1a5c41083c120061bd435b871906aa2dec1cf8e7b046606042268435183a37ec17f83d91266290c507829194a6282c52689e11fe61874134831f10ba191417e87930a26020c7f38290941f1a0c357883b108639843ca8ff3141e27945278269051d290e41083c1200600c43728d94926728a451286a310ba20fc7c490191442094c4ea407d80fa052403e81030782408403f835516f60e7c73d89331a6237ec17f8a430566093c04084ef0192027c08f871a94870d545bd839f1cf601f4081807f126611346fd82ff14860f0438d8933204234c42b980c90092047a562cd9117de12f46c24a438782332c6ca4a2f943e2b14521407d80fe0d545bd839f1cf624cc0c08c1d05fe0f647ea866b11620f040aa805706f21a6c33e8233204234c403e42939f4a11e203ec07d1f6e0a4c4ea89d3056a2742149c293146e291c50589f7093e0c646b842938d5e0ee4421883d0f2a1fc41498269140e27fc506901b13cd22c61e0815500ae0de433e8fd5006208cc0358fb70102092c02e88b1112222bc44482690d5e0ee4845493381fe070a03fcb7b089a0bfc1ec8a2f09a605ac0b7888501fe24cc34d8fd500fe0ba46734d87806e0b24629407f80fe339e1558114945f2dec22683d92042339c10e8821110a03fc34d8fd51f6e361c6df8115145d361e2bd859e99cf0f645bd844d1f0d32d65208a1f148a2bc635788959c723fca0c0c17116f611341ec8cb5030240a46738895006d2bbe6c38037032206146774aed95da163c2c88aee95db2bb42c98af09b0f00dc6a681771a3d34c62578ccb1899339e0c0814919cd340e033860499cf373c0b890211b1e0f645bd844d030240a40818cb51bf60bfc1e08c2b02e2168c04080c9199612bc0248d0319ce34ec0bb8d0a9a07361c68181791a61373e6c78dfb0caa1c6a6c7c1710782400c5bd844d0302040c6fd8d8f049e36526c7cdfb16f611340c081710206363c6cacc2b0101339e0c8818519cd363e38c83c1199618220c0ccb516f611346fd83d907823f540aa802b02e2333c3db805d0301350e17882be830305c46678fd51f0e30ac33581810102092c0128cbd89b2137c2d94cb588f62dea542ca850b262a32615c4cf09a616ca5bdc3c105fe2dea60ec2ff0782112c5bdc48d1b2a415a458c3c104ea00947ea802b02a919ae1e080f90cd5085e10b88b0958b0fd44f849338782373a456c22d04bd226e26884df0b4122561508d8e830332f444a8181032a32d244accbd15890bfe81082ff09ae13947ba8221112a1684615489586760d0c1a382ff1eea0c5c1ec90210782226c443888f112a400c11984db1159225644a803691f709a477144db84d2136a430c16317b5121e355860488f317d430242ff8cae0bfa204c9ef143a0fd451c42ff85fe1a6c33283550c1211e414e42ff87820de40a283c11c1a0a9417f833b2042221460e886120ea0f041bc8e0d06aa182430385dd0a2e168426885851bf618dc20442ff87823834152907507820de44428e0d062e0d54243822d11f624cc17f805304ea1d24455889111121c0c45788a3116a18745bd493387820de40a483551266121a60bd0191c560a3a499c88507820de470686070b0a13642688ce91456030a47dc3c11c1a0d54243822d06f203e4081888507b20d0c499825f11f6305c51584d10b0a181a47dc0af11f5305e0618c1700a605b426f8d42926702dc47dcf37182d22c62268dde912b225447d893307e622c26fdc6a9089e415a6f7c44b0d5609fc82b497792ee25e47814ddf9e6e07ba6e7c21d01fe05526cac665028a0de26c9c8e702a903960e480e5037d363e61b8177188932f66c78cbd183206146124cbd82fa32f26c7c193030119ae1bc866b01b536265248a2107ea27ca2c2c27b0b0933062c9859112911616140827487b30f0422483d9091a21043cc86570e35136e3418ee287b3085c10e8d890892136c66083d889b7136c26f85849b130f0422483790cce1e026b5c9f113f216344f74d439e06410213ac103205509c613a8270862709cc04a83129a6f0f1c7db80671fad34ce3618e6105e63e12684c06b174d341e30a84e884131e1c1044ccd87be3e52656c4ef10a1324e1728c4c8b0b134c2c24c5d8092031a334c5070cd10aa63248c110aca419c15446e5849e1b92138c2710049316630e84450dff1a9c71c86fe98af152c79c4c2f8e16115c2d94c1d89aa3d925f8c6851e5e3c9c41e4bc38c1a377a118c5cd046119c633386710bc9217e36186fa8c8b187437d8645105a217a2c2c3d90f02034c2c28a9097730e6c1c782b290931604821908310912e9e0198b9b968213cc2868b86957f2ff455f4b958a0e147a5c4c0471a652e1e24b8f3d1e112d0626a8b4084ab0c2412a45838b0a160c40345238a4a148c0b64b7b8a3240647cf8644909b1afc36f884d1ccd2de611e908e8dcb0efc80146e38e0e36ea32dc6e30cb6) (ReplayFast.packedGroup 6 0x6c34d836d1e06102403e836d08361074013808109aa103402e801b00d6134478184d30d36107c1aa85610d5a0494293816b0b561b6433146f99cba128236ec499092e13442d285528d67228c4508f028b470964126869b06aa3c0c36e85a30c051a2600d83c102923862301c6d90e9116fe2c090de895b173413a4473892e17921eccff704390bfe34186ae852731342f24271819222c4060423599ca14bc72142258f6a30f411a8c1e80c31acc3718c35184a05cc621401b80fa106c1108061020e3edc1bd83c102aa018c4568de100360454112829281f303e471f8cb681f305e40c58cae80c301f420f841d083601841e08689020603e41b683d9010211cc13882ff0442180c0a488fa88e701f420d841d0d12040c1ec808109a201ac256836d068e32cc239427180ce09c415942ff80fa1074030841f05fd0f66030807d083a107c17f807d0d120db42df8103078203e41ec80610836107420f8c4b0c071be411d885a8b0b029443540618d12040c256807d0b7e018420d841d18de22d46d244738d1201f423983470696415c2c28602916b02042778db7097e052460446e38dc6384c60d46e3831605e460c468d9afa0b1c6b146898b7e018403e841b083a0f0411081551b261a2434680af078201f41108fb702aa018c20e841b00c216fc6c986890d1a107c45a808109a60264058840d08ba1be46708d7f1a9a36dc652817309fe347c0b581cb0dc60bc47a446e38c7a18fc371871a916b27cc4f7849f13a91a366228c6f18be309c297818b13dd1a261e0822102aa018c02b8d931f6e16fc030807d08361074206841f13b2020405784d308361074206841f0c0a18246f7811f116a1a3434448b593ba216c45a8319198e062c69649dd99c235fc6a682c702e6359462d8d1e93b331146378c5f184e14bc0c589d9146521767fb90248d1327745238a49140e19fc13483191c6d16fe030807d08361074206841f078208842df89e31f6e05546c9860906961a223dac7b519a2061c69d47b5831e065465b468980ae117430286091bde1c5c42e89f713e627444f386890d021ed242ec6f90c7a01c442e8d3b1a56317403a864b014a1d146a78c851cde2c3242ec071030e217466849e3844201c403e83c1020603e41b684ad07b218241a580710c12278608f885d8caa31721ecc22100ce0d1c1ec82b30196142c1388ce88b7f01f41e085bf06da01c442e82988d1b127c4ec45bf8d1a08841e0812d06ba3edc6c985bf1f560b2c66345bf8b7e14bc4eac11f0c1121761aa89e28d1b2754110806100fa21747db841d0836103420f86050c1237bc1a587170d1a35fa42ec06110ba01f24eac22113c227524f1c4730696091a4f0c22113c2063c110807d06da42f24f0c18f032a32fa4ecca39143a28dc80d8ff71f112756030807d1a9a061c42e8ce09267408c68f48fb989a020427780c9013e357245ac8b515a2163c56548b58b26164456448b189de020244dc0491ae121761b690c285ff2bb417f46f99ad6217437c8ab890bb164c2c88ab090b7217442d85910b1a276242eca87151a163c4f1485b950a276a37cc58f15651b762738fd08b47139426f8024848f091c304436f804e041214cc2cb1c11091e6e585fe80c301f420e841f0782168c0838061090a0552030c07d083a107c2d1837b083600ac03082991159018603e841d083e168c1bd802b020e106c29c836f09ca137c2bd857901b60184123436f80fa107420f85a30abe37ec2d284cf0b59091e243836e80c300ac03082468d1b0b2c344466b818e017404b4525824a036c29285608b7f06547c78edd01e91026292855287b3088473242ff949228cc2c68a3c84e3135c268827080fb0f0417f807d0736088424643d3887e0f4a125c4471ff908761fb902483031abc63e85be80ff225c44e88b5115e1a0c578407d85fe01fc71d807d16f611341cf8dfb06aa39ec38c8149019604e66158b9480ff01fc03e8139030237ec1ec902107820874665824b1442292c5198a4705fa2bc2125d021030201fc03e813904961a043468a36849740841ec82ff1bf62dec21a818100fe01f409c821d0812092c12782ea8497408436e90210cd6092c51c466b8df2289452886bf1fe61634335885a8df31abc578883b2026289a36eca53147628a452a86af0b1a1afc41e866b8fe21b72204ca310d1a32d2125ca3713b2407c809883a843b01fc03e81390302307417f83d9006e087481084090cd6168c517824b0b1a314467e82d12145092e51382b513f1087601b82c9049640841ec818100fe01f409c8dfb006e10243468b7b086a0872125c24b006d1a264fc89ef13f627ac4f389f713a21a24699883b203d092e03f807d027206041ec8d8907824104129823320420f640c0807f00fa04e42048b7b086a30746fd82fd049519ae4ff8a0d07ea279a125c21d049627fc1fa8a0c85fb1a0c3448a50849708741258a2507ea2942125c6af049620ec4ea89e5052339847f9421d93f227ec4fb87a11ff904e610e900080fb408403e84f502722084785424b863223ea09cc22100fa408409c87190b4504e603e8c1d030201fc33584f511623d8409c902116f610d46fd83d90b46287c52286e50d861be209cc07d0b0e01ac0c08b7b086a30746fd82ff07b240841e08ccf0b46226c06e8f612006088466586e50496))) (q (q (ReplayFast.packedGroup 6 0x1a9c33f868112dd2dbe385871e9667125c6ab8d550972354a586c3fd07d62442578c43707d611a256ac8d107fa2352322c4450c8927ae34386de8eab07c43aa4603889e180a45ac2c92155021622180848d231a444f548ad867622d2272c33d11590fde1d68e4e87a7124c272436987fe2b5219cc3f707a50c4e19c831285370c1c14d41e586aa0da2048c09103c92bb61588fc48f1b1e3476f475581061d521edc2d907b5056e155815a95a33a8465542b5926223e415a890c91b7012406442398472236c468823f119907de46b890711da07dc48a4aab955625220fbc3ab03ed076e26f84d903b6409a203c407111a0fdc4744407880e0fd444b4acb843e228a301c4e109be0e7c22486029593254c24f896e92ab25c424f89549573242c24f89069567230424f88bc9557127c4ae496b92d6127c4a74a8d892e126434e855290ef245c076894881d303a448a80e710ed2a1e4a780ed12390566010817109be05b449a896502b22322542c8b901da22f252dc69b0bc929567e68d70946321045184a5389c21364225c44b210929462688013043e0202316c6950aa508ee24d862d18e108e6866823904762462527c8411261292e00980191c2d289651282fb05e63232524c0551721291e35486c70e911ace1d486b2948b16344514a4383963b9a520c49717ee125c6cf84bd1b3128a61658ec4914f137c514489f914e12cc44f427784ee17d251ec69d06f928ee48983f1124528e678a8938946f28dc1f483eb11f928de47583f5128928d651a88eb07da244a51ac3e907ce2392519ca3111ca24841fa8910946328c44748403126928c61f683f111f9146e2dc851a87933d5c1e44a2f9132248c1fb8944944f143c036857f1a0d286e50d83e707fa289a3b3c767026528a60108169082a05ba512cd7305e23262109c6171f7504762268213091903ae075811c9443112c19d8a1e93ff0eec4ff4a1f84423ae247dc6cd0de91ece037804d21191b662c0850f21d916de1e2844b0db20e9409185b683ef1a2c11c83630f6607da3b0c3ad01ce1a2c2028760866f0cdc47d4a1d8b1a196a1f1c16507c51b9634e85668b9b16746fe445382ca114c2e6442988521b92507c24f1f8d0cfe1e1833f0919283621c84688aef0ef420d848c863309ac14a41f78632402a0e7c577012d04761d69008810b021408e81ce81d303b4074887082b305640fb8cee81f32224449823d11490186030809f01f2334469d81731a15281e352826d00b9065e08c8196940738c435349ff8d0a039c5b749fb8d5609fc1d24393872633b23d1c63304fe18da31cc2d900e90a5e1d282971c0609ec12d451b89fe20dc28d45518c9a1c1c60886390f4514fe29f85511d6527e67b48b4c8dfb1afc5f8429985321bf462549f7805a13224f7c6ad0ac924ce0ee8222910f121439143c1828a152c2b3417b82f60f045eb8933030e05ec677819302e200dc3788485029e15948398e448f93221c76d43c1830e05ec67787c9078202a463f43c1878205ec68d47c9878205ec68d893302f61f243dc8d15097634323e4c93302f605c44f789f70f9233ca4fbc17b13de12ec67a49ef9266061c0bd8cef13ee175c05f89ee93ef020c02b8071062e27dc31e89f90a120b5475382f11db2345a4fcc4ed1ce927de14682f11bf127be7538d009267065449943c1832a0f04499c07112650f060c98037030e05ec67783c113dd27ce403880c900b0b5440249ef82f612fc68649eb81da0d924f2c58d16d9278e1d78b7293c306a416f8c4c93bb09b431085ea8f331e64420871e93b310e47b949d58b0205a24d0c50d1d2926361d88a5a87a71afc1e948fb878609cc15948b58432025406048b18a0e147427448ad812a38ba0afc15f0e9522a67de81bb9a7a12ec6a240d581aa00d40dd836d0a7e044a33cc679169922863fc888f9bda2d32445c4eb1cb1221e3a2872d1699216e324870719b630423ffcf0702211efe2838e868f6f19fc7fc47b583ea3dea39ac1ff1ee519ae33580ca8db3115c83b46b38d160ff41b1438187020e14344c20508d5198e2bf85ac8bbb34dc1198e24825304a47d145cd88323d12293c2c91fb51496149841f1731139630685010ec9107e20f84dd89762eb220fc41f162112b617d82cf0fe9107e5af80bd16fd0a4e1498b5e8783150c27881b513190bf684f8f1e852713ac12c8b9484eb157c2544271969a1cb43a8883884b319545af424d85ee14147f2410386aa0d6c4d040d99ba23e9a03ecded1b8d017622181190e69006e1e0807d083a106c00d869b00ba08840aa810706da036410b810304e201b423b812520ae014c13a85cd0526032c59585e4842f1ab42b040d9890601f202ec14f003601f420d841d081a107c241805d0d120db41298217049a036403684d709ca13747fa87b7110e222c19283191152223c5998e04849b094c1b6869b07ca008426884df1fea1b740b680610d66227445788b3112e222417e87ff0b1a217206cc21700fa1a241b6801b04b2093402e8483083e0094129869b06aa178c2ee89e10e3641d429280d921d110266698c5f030e34f210bc3c100fa11dc20e840d06aa005402587bf042e42a2092c4970936179202ec01b0d3601f420d841d078201ac013808100ba13440928e19095a0a4a092c07d08361074013808109a201740828c4d00d6) (ReplayFast.packedGroup 6 0xb6a144c317200e278c11980dd1a6e2384191828d11fa130c03d851318b908461da8713062e1aa424d84990da6383c16d867d0d3224844a989e30d220fdc06e88b31102086c2ee88e106460c7447e826b121d076e38983e503b624d422a879883b70f9c51b8c351241059612c871312fa25941da86b5108e1f5441e87af10761aa424d849912de127c4a981651242065e34e90e882cb0ed43898317187e23f40b2900713c608f406e88e1032e11ac21c8437121e09ac49a419783e208142ee888082cb0d3c40f83b5003213641f2846507f60f9c45989350da609ac1ee890f1192025c18e88e10bf625d41368a070bd6220417b821b190d039612c80e5128a316c2368a3881cb24ec4a186a102421b6c33f833d127a127c7c48939107620f442288470f5e1fc4398816512460c4480d869d03b623ac1f28a2f01ca2214084821110ea283c45d8bf7026e065c14488d482cb207c49e849f127219fc31e849b091e12643698e0f08aa1a7448983af203a23ac135890502ca401c11e88d506661b7c32d85fb0f4e1aec49f87bd04da188c2f5433d927619fc36d849b09321abc41e87f1067a1b4c70784550d3224e42c6865b02cb0f943c0412184b2137c268849b0932048449d894302ca17dc49f846d128a19fc357883d0fe20cf470786991272167c2c685fd0cae23546bb84bb18850cf64a2867f12460c440ed8c35146d076e35f8815204a24e42c38591151a042444c4165824224ec4a182590936126449e849f0d0224e462d89451f1220f442287f10e62059434e83491c1e248c80d88eb067a0f9451790210422042484388751176235402c8bf7026d059649d8259093e24e462d8f89108a03f441e87f10f5e25143548913062205941d7901d08aa23ac1a281da8693096462d894512861a0449d849b09321a747078923203623ac072833da04a00dc2c884271131039601083e5145e4084084807b01ca41cc2b2416584b2316c4a2893b09be136448983110da6115419e83e5080a3aec44c8165117616bc0fd855f10e90cf61d7901d11d600dc20a865b0b222262188c913124628ec37e426b8da621047fd84e5114d048624d849904d607c4389812112c625941da867f062219244ae86a7093e211c4a487d515e224a4707869d122e0ff45bc8a0d11b224241a4827308a10c464b1871312ca19fc1da82590d520cf43538949107a211c3d787d515e224a4369845505b6245c1fe90091efa11a4506887710f210ec48488bf012a05947ff41218e2609ac0f886a9093607f410283b1118e21fc22d90730242256418885f712e612cc32b8655009231746ba81ef15a216e46bb4311876209ac0fe88c7040a21fc0908203115e07c418881011f6e116c24d86570caa18140248c5d1b8607bc03d816505690ec6135820503fa080c12c871303e21aa424d8499076a1ad4421879507621b2c3d4845b0e0619ec34e86990cae19540248c5d0192015c01180130aca3c6c033826704c20a54599888900f608e2411c1210ac91ea626f87a88d9741cc2af886687630ed435a88470faa211407e883d0fe220ec40f826b03fa1c4c18885f707621a6c2b09073119222f446188b90b1a0ff42dd8469102a12e41c2865f0bd90ec612c86a90936126487443118e2609ac0fe828b85162aca135c25904d6258c1da8311067a252434186a7108e1f541d8446d8d26291a1d8c46d08de0f9421b884112510cf64b183b50936126462d869912ca383c33f89290d4e38cc578431192c60ed412c895d093e1a044a48c5b16e61a9c1c2843b087220ec45f8909103e41cc11d89570622257a135c71304d60ec41da8bf70752237c4be887f123e0c6449886bf07d611b43e787f1102a25441bd824f04a623e480d896c86331aa424d84990da6383c16d869d17b909ae389826b08da371423783e5087210dc18c890f116e240c20086d307ba224218cc26b08da11bc21b83190d6a211407e843504b21aa419e81db8b8212e425f8d2917ce076c1ef8a4a86330f94527426b8fa2208c41f87930d6a09ac4b6849b063225cc2fd8dc311be195c32a890d0d9612fc6be4319863212ec7df8cfc86330c6467ec8df069219540248315121a09b42e284b91af909ae38987d1107e1ad44be87d301fa1e4c2fb897304d633d418c85fd11bd33d625f84bb0caa3502135c5fd11be09ac807829510fe12fc10d85c30b2222ba212c55f0b59108e2688013084a108c2428cf381023172676c2730c0d339e303849b0722336e38385f499a30d1c033822111b5333e303830b0be60c3a61ec3b50cfe30f25eeccb712a12f6e5ed84b917b932de24f896c92e309442f2469786aa1a5c33d485f92e2217c4954c85990a3cbc3538683122924de49b83e911fd32d621e8437126d31660848c58995f211c35a4cab892e004c24c80211c82154a642c10118fb1a5462c4c5b8d2a291a62cc497093216742a9487790ee228a628c44d0242377a621c3b904d638b261ec6a71076398481d47bd8b161ef261ac25714b5309635c8bf095ab2b544704c1f92de24641fe893c91ef23dc201891c94b7126c24b8a5a85b7126c24c835505b5213621b884c94772c3451d489b8c7e226a60ec5190c81306e24d82769833137c010816f023a05b25fbc3bb0766250a5f7c68b0cfe247a310c6211f092dee139903696e70ed423787d1107e)) (q (ReplayFast.packedGroup 6 0x126c24c84d9013e037c227851f042224745f78917123e14643578843107a211441687f101fa03e46c8810911ca0fd4323891105a6383c2f08d628213004c00c8343143e21c4084889302cb087c090c07b067e01a406541098b2208042e140f981f2108420788931222164410e40f9890a120c1f284d10026317404086df08221afc48840e587220efc5ec40df810a1c8a04fc0850d52126c4bd897d12420b6c04f89450e020ed406f83e501ca370c60d890f11c20c845068e332031037e06f80e58d36126c23982530c0d037e35482db0e021b4c49a849b0bea0e446658a37006d027e35482db0da624d434d808512f625f424d83bd013e0f947068ccb0466094c47e88e10c0e0fcc1928dc31166243c71484db12a5027e042897b09a2004c26c89650a3e14646c88483090a106c20e8cf2810b1c5c0728165013e0ff41f58085123e0c64498408582ca039404f83fd07d6100406f83ff0242119422f83e50e2618f407c8b0d11ca0d24369885707ba09ac41d81571172240440f8775063a021456a85fb123609b408485eb0bfa307a084c24d03a503e612c86a909361264084819701f10426354849705b61b4c338825711d103e633f8aab062203e42c6818081f323b41358907063a235c127834081bf1aa424d84991126225c3698e0f05b61a74144409f82ca03940848bef013e037c1da80f91146245c0ed82371e4e1ce211cc6990db908de66083b504b21aa424d84990d6e1afc33d89290d322574353908f13c608fc423818b11e21f54235826b087224220edc1db1e5d03e607281650212027c06f83b509be134438985a517de18f424786b5107620f4422881f0fe203f407c8893040616447b989d90b861b841c289010972145432f86bb0d7a18bc2f687bb1b6503e6072812102ca042404f80df076a1ad442387d5107a1ebc26f871317de0c5c35983650466037411b85910b1a227436e8699114a03e461f888d17e21afc44b826b112210e44ec828b03e234dc43242378d6a076e1bd883c81bf258c457891f040616441d480df0f6a11ac463843909ca243206fc37b0f9d027e0b2810917de039409083170d52126c24c81db013e258c48f834f0752037c49886d31c1e115434c896d04de08dc11c83130fa21f343d886b3187e08f447c88df0cb6105413585fb0b0e0f7448689731b7e231c503887e84df115436980e5087609ba189c46b03fa09be1f188c681bf10dc35f80df12da08dc36f82398752214c42a87b10faa1acc235828b046608f40f8887f1a6e237a11bc3a901ba0404347887f0f5e1f3c14540df886e096424d849709321a6433d867104661acc3d787330f9e2154145902510fe161c0808552813f05940848bef01ca0ed435381db02ca04245f7825901ca1aa424d8497093220f442387af0fe21f5404f86991c1e19ec35b86710dc208cc2c386b30aa6245c4888101086e0a2c438409f908e1f5441e87f110861fcc07283b503b605940848bef0e2604841bd83fb013e246436f865f0d7e176448880df0472239418d89010c5e0c4c19e88b881bf1b4c20a826b07ba24041a288b8813f162c41e87f10f5e0ed4359836501be394c67287d9091e1b7c35d86bf0ebe24ac1d888f304720c6c2fd890b12d20c54258809f18c9037e41e87af076a0d9435987f11076207c2478b79187e08dc36f86610d761afc13783b111a617ec4968381096612c425a89270eca157c39780df10e50e0642387d51076200440f85c507120e042ab88730abe249a137c5d5046e0c5c31e82390bf623d420985c50bd209bc32a824d00923272209c48f096612c425a88ef099a1ca42af80df10d90fee3f887af12ba245c61f88f10dbe1afc49483b1882a00da1bdc7f10cb50d160fe89d883b705940848bef01ca1c4c090849b0932076c24f83450d3e2aac65b8adb1c1e163435a885d06210d1609080e502ca04240ed834510a61ec441f83491efa3cbc43f821b062e17f432a88df064623e403d8c5c8693405c48f434581ca0594084812103b6196c2c6852f12c6278c48b41db97de096438983170d52004c00c8951076a1a9c41e87f103b617f432a88d7064623b403d8c5d160a086c03441db97de126c24c869f0cf61adc36f410982ca096407281210422076c0848aab069225441da867f0d4e20f442387f10faa405418886d306890d2665b8683076a1a9c41e88470fe21f5480a881506221adc1a2c41307ba2acc19ec1fd1ef50c46492849f12550426354849b09321a740848e0f0cf62a3435b87050e02161c18883b50f6d0c460848a8d0b0e1a7418b80230026258c498896d086e1a1c37088550faa0a2c43f888506f6109c59888f90f0a0c6c486428b97ee1a220edc21102ca039438984df09a216940ed8963115e0c644988cb712da080c2c8843712a21a1c812810710aa21fc3ea8bf708d5076e0728713042205941da867f0d4e211c3ea828b0dca0964354849b0932383c33d86b703b50a2e1da84df09a2169408382890f6a0a2a144c89d093e2292108c6a90621041e0838a8c83b7076c4948879114610dc39a41db8cfe0ed435a883d0fe21b842c8889710ca10dc1028f7282cb039438981210d5225f44b283b50d6a210c41e88470fd21ebc3ea81650bee25d40ed8211126a10dc23581f1040607f410288b311922204839895b09660a2449083118e06) (ReplayFast.packedGroup 6 0x70a083c05d03021c6c38f834b11b60f9407584df09a2008c00985a503ee08540838067143e098422482e5080d085626f871b0e3e0d2c009801909b201a41e1848d042711342d941f780ba1c6c38f834b03020f94009801912fa25bc4c0896511661a04357883b1cc23fcc49a84491d72123444083c3040201a467a8bda8303017426f84d90e3e04de10c85b281d707dc02e895501d6060432b8ac917ba004c00c81370caa01240648c3d14723e2441d883d1cc21fc41258ab3089a084c1f28eb91ce21232109c6b913d504de5ee8181159219fc4a581370a262aac2c686af0e4e211209bc05d03022f74564867f01d6255409b86570d5e012441d8e6104261ae42fd89690c420c3c55c421380ba06045ee8ac90cfe1abc41d8e6112aa1ae4075860504762ae422286a2830306040fbc05d03b7137c26c85b3042a159a0c0cbdd01d61c6451c83b5155601744aa84df09b2159c2d9818104060a244108453190a225418841819a8a12e432a8d4a826f076c5ee818112961a0c30b80eb00ba255438c81371471076e5ee818112961a0c3d0805d12aa084c56441818c2e03ac02e895517ba127c0c08ac90d723e2441d881f1cc21bec7c28385120e17ac11d894c830303ac02e895517ba060438c8a3883031a0430b8137876a10f437f40eb80ba25545ee84e109b225ac04280eb14720ed421e809f0c2e3e6c31b8137093e171c41d883d1cc21ebc37d86b70d86056c1888915082e30fc4764137887a0ed44a582ff1076398437d885f0d6e105c0ad88f312320c9c1fc8f6281d7021402e84d909a2147c270809f0c6e0cec2118a210acd027e3048c1b0bfd021638d805d80ba021407584d109b2147c0fb872319a2159a02ec09f010a134407586a90936126426c851f0e46060422781db009207dc1e18cd10bfe091c6e18c1b0c2e1c0433d867d0d3a074c2b28057024e04dc4b18961122e242445f88790d421abc1a783af1076210c02e882d0c82190c25c82f5193904de11b8979123e231c43f8c1d075a04dc3b1882a846f1abc4218845105a1cc460e887d118a08761dd8136842325b443d895d11820eec0fd8a0283ef027c042860883b702140758723013e3eb20e9c1d3097612e460241d397fe12fc6d6415987be1822075c0eb013e021435484d10936126426c851f02b2060462d86ef12d62aac28c8d9107ce21041884181810a027c24d839719b617fa0acc0eb0d521b1c0ad809f010a126c48c891d093e245462d841f064217fc6e1890081d71aa4363815b02b203ac38a891282b7126c24c869682b31c544a140eb813e03ac62d8715147103ae042809f09360e5c38a8f2f127625044218519105a17fc2fa86170c81027e042809f02b203ac38a894081d7027c2368357010a056449786a90d8e0b6c48e80eb07ce06020acc08501d6027c236841f0d521b1c16d869309a2126c24b84d902b20ca4193851f00aa056c472897111a1056e5d084bb1612056c0c087cb07ca1dc20adc39507320d5c5d08b4909762c240c083e706be056c46941818d26126c24b8e25046617920acc159010a03ac04f846d06ae1aa436382db0d26134426c891312463cbc422851f127603f428c8ba109762c240c08b4903a624e429785ba83a7125c24c855318fa1bc444c819787de36420c0c69302cb126c24b801905de17920acc715013d03ae04f846d083e02144bc86930936125c38a894306520c9c46f897111f1037e04a8e4c813f027c04284df09a2125c26c80210a3e1c8c075897b12fa259428c8685075e3cbc41e87af02ca0f94242836501ba037c210840f116616940c0816d02b2018462840df92fa1a14797883d0f5e0ebc1f283630e461364268851f11fa389c4708cd101bd05962278d9114620d7400980210686287c07c8121821604242b340f98686287c009801902c903ae0428723089e1364268851f013e004c00c80f912c60ebc797883d0f5e074c0ed8343143e21e4075840511462b2c09040eb858a1a2c1ae85d31b220d9407584b9032e1be403d8c5483b723c4201803683a73cbc41e87af075e1a2c1ae83e506ca065c20886fd1251065e06e810910ed03e604f868b010a1c8c26c84d10a3e0d740cb8979075e1ad441e87af0fe203e41f28483090a0d8c1b2823301ba074c21088ab02122a1a0e9c4d10936004c2398c5d0d3202044a7841113ca24ba07cc085032e25e404f83af0d6a2114398872306ba03e40e988f7006d074e25f8085089e0d0c50f887d026e231410c848d067e339a0cbc08509b2134428f809f0ba614640cb81d31b220fc452741d38a321c8c26f84d10042120c24281d30842103c2d2816d115e16446d58d491a3212ec1008173180621fc0a48cdc83a71344009804918ba041404081b70352352c6db8d1b1942337c0e68a22832f1464042872309b2134428f801301f2120c2428197081e10446794197813e1a2c0428f2f107a1ebc1d7851901f20f941b280dd06c608cc3f8872309b2134428f80df19a2065c210810903a6249444e859116d9074e1d7869113ca225a0cbc3e506ba126c23986990c0e370c50e81f681bf08cc24d80df08e5060606e835d021203a444e83f710c9042626f823881f30214391844f09b2134428f809f002600646c8840507e228c41a18a1f01f2059444b40f98936126470780df8d32159a04fc08509a2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c00c80df010a195c00e85fd0caa008c61a805d00d201fc4108cf280bb037c0428657003a008c61a86930caa13440098b050102208462c85668047021406f8657003a1a4c32a85fd024a008c009825b00c201fc582807b00b901fe04280df0bfa292a02ec061010a037c32b801d09361a4c32a825900ba1264838867b0dce32ac0ed4061810a037c32b801d09361a4c2fe81250046004c12d8655009219242fb825900ba137c24c801909b2008462e88db020201ec0348ddd061e37fc7018061073e19ec37385ad0abe2bbc03f40e590163642030c08501be195c2fe80130032195446d806904b2137c26c8e951e35007626884d919d2017406f801d01d2039426880130032317446d806900c203b42248a1f01f3103c0c040ed80ba1c7a030c05d01be007407488db01ca004c00c806902a6382c62e804909be134424d849700460184076808104b6179434c859f0386306438f40ed80ba037c074807b0e3e00846288cbc81d3004c010871f0442087c0904061803a037c02e80e91d1e317403d82e100c210c2074c049003a0394042825901be126c24b80230026006412d8433085e17dc32485e519660c3c10f84770d320a0c83488da803b039406f85d300ba1344009801d003200841ae8c3514b603a42d1907100d2292c705812d18ba2eec040836f02e2045c11a8b4b09722d1a074c0df14b630d434d808504b2017400c871f0c0610341de8a1f091a212c5288b0481cb02142fe80de810b017438d808509c2044c06f8693023a411430380e901da017400c84d9026618dc07283791c1603e2099c4d109b233a4024827f215a0c2a08ec113092e1b1208bcbb509722ea2089c11301be017424d84970dda1c6a089c0e9010a017415580f98e42134426c851f00922c1452880c881d30c5c20f808501be017424d8499022e03a407c869b14b641d430382330cf61adc089871d069a1b346388617023a0ee465787d50f2e0a3c0998385128e23fc49b898c82670ee41478385157504764bf894311f224c465a83e90df6398c4c6411381be03a407c869b062e107c24d849900ba045c83a867b0d6e296c119860709c2004c00c84d900420cec31b85f50742099c00d8069182e25dc4bf890d10fe1874322805909723002074c05d01be045c18b841f010a138424d849909b2044c46f88e311ba1a6c83a86070cf6047438e833b0c6e233c30e80e8823b1adc46e83170d9a234c08e833b11b2233c28c8644823b1104466831709360d3446a8c71076a0fa430b84f908d1045e24d8497068e1c7434982a50bc9044e24b80230026233412d88df11a21b144708403026503e6042805d092e008c009828504b61b1438d408580ba1c8406f849b010a1a4c24b85e504a241d461a80ed00ba138426884d90686147c02480f917b218dc5298cce81f30d0c24d8499072e0e441cd867b143e123407c86e71956159a076c05d022e1c6a030c4210936125c03085e481d3134426c8ce90239018633e869900c2004c010811309be13442d3897d115e247c4a880ed0b263382030c40f0842018448a89211222224c17f859307b1018621080130042044c26f84d10b4e103c0b683e5092e278c79783af107620f43e087af0fe2056c34880e900c224944a98c5106722a120adc897113a22cc2979024826723844718c2511a1045e02e81170e41049e24d849907320e8c37741018092134462e80c91fba0b841558100822f134426c84830a3e108a080c42b208903ae17b8ed881bf037c32a84d901be134428f40df83a607dc06f8057026603ac080869500ba126c24b801309320064010867b0d6e1b3408b87210dde1b9c32486570b0a154c06e881b1c1605241778ecf1c1a0d04187815b196a0ad47c4883b108a398439886a312ce049c441415b9286248c4898a3513c5045e07581010d2a126c24c80df0cf6125c08b86e70aa5037e02e84e109b2096404f8637083e0c5c1cb805d09be136406f85b2826703ac08086950936125c24c813318fa154c45286f10dce06f40fb861102b60d5c48c892b00aa065a0fbc6ab1a0627ba0dec10101d6125c34a84990266154c4ae805d12da1b9c2c38c7d114a126c0de893d0e420ed410182590d6a19ec4228b070b7906f602e810109c2136438c8609013e0d1c0fb413383a603744b68057022e24f41da895d0d6a21143988127029221ea093c2050265045e00c881b0202004c01087190c12027c03382ab068e294c7dc84230216041e10f848c8203017407584df09b2109402e871f022e041c02e871f022e137c26c82130201045e26f84d9026d040602e871f0e360d2c324804916f60f0c2fd8259020203ac26f84d10026008446d8c5d091a015c0de80810aee042c36e86650cfa15941ef8127022e084411b821512fa21fc457891f0ec208044b142158d5e20ec422881f1cc21cc410a821c846f2434437890113fe22420dec0570e3617ec38f8259092e12640de807b036e10442a986650cfa15941ef8127022e084415a86af1076211440f8e610e62087410a890f049622da10ec96711060874465421593ba25d412588c283ef0124725863683031044040411d9b7212e46da410780260064034902d11b504060c083e500ba03ac26f80130032136438d871f04b20d2c46d8107020201a41e1811d0b6504061e28a1f020211243018c190a8a) (q (ReplayFast.packedGroup 6 0x13ec2498227103a0b1c178874b0f1637b415d83cb1e7e33846f291070012347c01b80cd0b0606a40b6428f815e35fa13dc4b91b49041e08080991949040625c827b020212f40768be5008e2fe41478107181a16d45f5829793c2056c01b428f808e13ec5eb90511e7e2f52083cb13020d0a2e6698f5f1a190a0e1828164820312e413d84bd01c6144c5fc8be5179a2c4c1418beb02c60404606428381da16e40718283181a0a264508af685072c4c684424b81a6183c1254281998e3cfc6b840618312018213ec50d1f3a3a5213dc4bd181109be5e6823b82c6303210ac00f1e8d065e7968c0a83031d3c3c1846282df0c7c549413b911e1d2a090c04b1c16206c14f80e3027608ea076c0ed1a89044e8578e52804b143c0718513050a0ac414f832d1e220bb401240ed822603b4326821503020abc379811301da08540c08197024234940518c87008e311c32682af20ea124c07190bd044e01d43a2873d0f1e375c3928f3b18f203340e582ed04d632fc0678cef04c2160c0b4816f03921054208834c84d700b4723854b0292174c3ff4261855e0476326860881db08540c08113055e40fc089811d0a2603b464380471aa2065c69290bd01b1097e0e582ed16a5044e089825e84773c4c11d42318c6e02546154129809600b4288806d1c0e05242a58e471036382c26a829f0bfa17e47cd8e3d0ac60e941188128822734b410a811d032e044c5ef804b005a14440718b7104c2349478082ab06a60a6c425814d1dd6157c387866284c3038c0168b711682012c16585111db60984133c63d0f8a419c78d8eeb03d60f7a130c7451cde216a12fc5130242031a009c0130f6509760098a2684b7004c4584257802609f2094c0130251094e0098e7684a3004c364424f802636f2126c0131c39092e0098a908493004c77b423f80263702117c013049108b600984e881ef004c07b40fb802600b415580690bc6239c07d822d045e11e2089c197042a04745ef823f09f634b46a881130bc60aac6f38604847f34b46a887c91a4908f62f190b48477038c2898f1106b108e62c483d2846f3afc41c4235843a031a110c0171d6d087602582ee84330b346b44197988a048609080af030104866968197024208620cbc2191a8a065c754882f0e9637b46a88b4d1a49065e0cb8c868433351410ac4b91a79084e01381a301a6052440d8ece84231fe43fb87571bae03cc0008dea8243038c035812083e71dbc68e41dba1322ff20dec6d707c1065e04c8181823a2f7a0b2c6ab176d041616f810482b70b3406c413789ce135457c41339e22073a093c0e3024b15d44d08af8820f01ac083412196e22e9a08ec4bd1a89044e31f8d5082130c142a84101802600cc5a084f300d60c14288810109d1041e0718ba681b30bec06c8d68820313cc0198f0918761b4431d40f98ace02142b240ed814621845f040e985e60a34163867881bf097c12e822f0d3a19ea04fc1f303fa07e40fa898a810b1a643e3407b8ade3a32030c35f20c63732012cb9f018d0086009827b0502009200ecf1b0ac9006e1fe900c8033192479a4013803a125c08f801d0042137c268821709b2147c03080130b3e125c00c85610ace1c8c38d8123078a088400d870b0b561c0c1d280851482055406f809f012e030c0d181b700f63dfc5198ac4813f126c6e18cec810b008426884d90a3e085c030801309be167c04f871b0ac21c0c3a4867d0e16159c0918723078a0e9413387070b56006c24d80670572021204fc01d092e027c4b180e91b3d021626c8019012e019c11083c5003a125c357883d0fe203b4241866b010a289448389091206243c4f2890081db015c00e8497091a0c5c1a180af1c6e3a2c46640618042007424b8107104e2722009c02100261d2434985610ace048c39f84df09b21c842d983c5089a091a009c49909361bbc33386c70042125c00980190ac2159c3908123197a0f14110801b14421134246834706860a5c2e4402387761ad2010c113003a125c01184d109b233a46cb8b8b01da14ac26f849b09321d240108d390e0616cc38d872103961b6c37786e708ba36146cc81910b721e7c1064021803a125c0118b8b01da0084110814501f21c8a010c01d092e008c5c584d909be008408e8c5b00c1008600e849700462e2c0768019149602e442582b10042042407c8100813f25e428c89628047134426c809f0a3e007424b81210046272452581068047182434c855f01da008c3a4412189a2136404f851f00ce007424b90e4813f134426c851f003a125c6d0809f003a125c878411d81da134426c851f020e1d2408bc7030e35041e00e849716022e4204fc49b092e004c00c806910960ac415781130bca008600e84d109b2147c07684df092e027c2ff8c750042304438385b3089a08644e48dca8043004c0108399073a049c62d80f91d9e041c39041138d2a1a6463a809e821315340b241018212087c39140f9892e126434a85530dce1d22076c9ef092e126433280ed0aa600745c784d109b2052428f8b03097a2e4a076c497003a2e3c35486ab0d5a151c5bb871b13de31f45a186f10442227c5c1818916c903a64a8858d12f9037e06f89531166163c4b240df9982291444e408589a2004c07c407f871a107c18b848c80c304dc390405d80aa2dd2011c4df09b21c0c2d6401d89a2) (ReplayFast.packedGroup 6 0x67427a806b0c92049219ccf1d03390c967d7803686333a8418ac1ab0af613d42d085390a8a09220cec071003602b48798ea900e2006c059819c85eb02e45fc419d833a01c400d80ad21e50676038801b015a01c400d84bd033a0bd2188c703100d067661d8071003612f415a808300aa2f545f5819d0622033c5eb419d97d60674626808309e600cc58982e506223c242c180cd07ae05b2189c5ef0c2617420b0c2c902c10c462498be5179a089c417804720690c0639584cb1f910bfe2dc80ec85eb026c5e6417d82fa033c11383cd0e521db46414161839a0f340bb8160856b3b1c15a42df85be06dc62642bb85a600da15cc56904590ad6038801b015a12e425e8f3f17f109ee25e8bcc84131c1c2718c13101d07de28682b881c3143c82340918106032200dc00901da006c070827b056a0aec15585e3023a144c06384fb01210436174810c8123012c14d85e3055600ac2dc80e31c8e024474086e3025a1bcc0fb863d1dd63f7c12a87fd03960822048c5e3055600ac071829b00963a040a981f71dd6024412a42bb8012006c07082b6856b002400d80e103e509ee004801b01c231ba0c0cc1106761542070cea901da0ad413d804709f643cc25c818119a6414468680e10972047c155804709f620bc3a687e50c0e179c25b8555050316046fb4181855616e406e8149015e0a0400f82ff030200da13dcea904f50ae62bf861504590ad675482b50972325a0b3c0491b49006e00d800902ce0ae427d80ed0bc631cc6378c150b6a314c1528f2d1bae1fdc8408fde8573002400d8167056f12e462f41679d5212f413d80ed05b6436c25c8c970b6a038207dc06d009603ea00dc009056a31bc0b384bd007203b42dc806d0466144c2f18c731796058c02582ab18a6239c03480fb15ee14ac0968c270ff21ff40c58aa90eae1e1c10785950b3603d42b6801a82cf002415a84bd18be144c0b342b5897212f47548cc8851f343c31f8cf8801f13c42a1880d0952177c007800d0a522afa0adc3df0d89002625c815b001207cc6238c5e83e712f45e5415b801207cc0ad407d80fa20ba145c2b517f108ee3b58ded02c107ce25c80e31e3a13d4035811f0249056e004815b09720a2c0f984bd21ba09c4057828e83e73c746ae415b8a26056c25c823b0516058c0f9809921b90a3e78e8d7085173c746d4416790d6059a11dcf1d192d07ce78e85131b5235c444d80e882cf08ec024415b9916359c78e816300923572030cc8d144a324463d863f057d002603080090972317c0ad816718a607cc0764289829a0a2447341f3989631bc25e8bcb09f607cc61b8b1f01c60986130802d1682193411f84a305120c0c18090688513143431a863b0be61c44834426b8292034c0d28e7e83e7089c023849302f22b5c0e690511dfa1d2c0f98c27019a1e2c7a582b704d5056e0768c6f02ce314c6398c4b097a2f2c157804709f60364796815b058a00dc6eb87f71fbe18f430486071f6a176c63841678106144c18b80c682570c5c54e82eb0255041e17389f08203144402580a301c6144c2c081e706b23a6408040899c02134c86f4061801203b460a84b918be018463984bd179600b40838088825700dc0e4846506be27b44f483bd06e9041e02580a3163e038c28981e706b2040612a83071dd63c6c1ef855d01ae04aa044c0ed18de12f45e580a305ce30dc14c81790b72038c09481c113e101866378c4b097a2f2c0518c530b720a22004c107020203b4030800902ce0224076828b051e3ddc29584f30b72009c27d80e305720aec0c58f2d0e96375c55487f70b363f7c36d863d015e0af65c081171e110aee24e8047052e0a0215cc0e3057202bc0358b81174d0ae60578d82851f02bc67f408981120ae203ec2c705e201f43a5428b8b72427c147408981c613cc735828b1eee14ac2da82bb0316174c2dc882f0e961d4455485950996022215dc4f31cd63ddc18b806b0576381c5a88ba685772f1c67181a305ea324a145c5b91eee14ac14785b505150a3e56b8f211ecd0a2e0358d2316c22e9a0b3c00900c203b4083810101c6059c0578d5884171fe43fe8aa90eae1e1c2cd80f507fa083a0b3cb7d00d616d45d38d668013041c0308101001212e4070c0af1ae10026076828f008e16e427d84930b6a0ae431e82db09720a2c0c590511a1a0c441f281a9044e207416382f10e961d3c5548ded00121e0c15e82bb019a132c1e585950b2e059c29880e103962134105431189f6011c8288d0d062e038c2c0880f18ea30440f486c51d722bb2145c0470b7213ec66982ff1a1a060401b8227103a0b1c178874b1bda0aec1e585be83030a2c0e581811e750bfe02385b9004e13ec56b81cd1dfa1d2c3a780cd15521e0c0a48f6708c614ac73e803685b712e46d442b989f620cc7ef428f89723572030c10702020a3c16d8099057203b404c8b3700d6038c030863f174e32a2030cf770a5613cc73585df0ba616e427d8fdf01321fe43fe8b3715521d5c3c58ded0f0e3d9c63f858300c200dc0d48227058e2d3465482f518ee062c2ca84cb058209241e5852285eb1504592880680c3118c03081cb1eba31da16dc09919150a3e1478100857302bc64742b5992e028c6b8428f8972026464b4107820203b408380e31aca09ec2798e6b056a0a3a030c2d300c10ad62e98bc5008e))) (q (q (ReplayFast.packedGroup 6 0x3cea004c4bd004a0024009806101722f2a012c4b9097a004c01280d91aba03140838be5055e35940948c57198904a60c7804703e2038c27d8cf721ce3b9c39e863d03961f8c0ce4107804a004c5f280a319150366012801301da12f405c8be4818b311c5f24025897a0b3c0838013004a0314095812909f61ac431e80750e7a375c63c82ed00260a4c0e08133008e036460641c1855e13ec358863d00ea1cf46eb8f3b03961f8c1498047033b181c69a90750c12176c2d885610e060532094c0750e7a375c63c82ed0e8a1cb41498129161e15447618c0a825301d439e8dd71e76072c63c82ed052606743268b67025106768088dba82570094083801301da02e403a873d1bae31e41768293008e036460681278c9a04ca090d02f0c69041e25e8013004a031408341098b02420a083cda5008e13ec5fc80b901da3d6c39e87e30241009625e8107018a049c009802503e20a4c27d8109031e16e47c8863d02560c14099c27d0aa104ae28980a304dd0426289801303e2058c0518293161e0424605412780260314083802509f632940c78f5b0b721d143a38f91024e2f3427d818f0b723e4431e810700260a4c1579075030232a2094c50d005a2d041444127844e0b3c396878f062e0d441e98eff094a2f3459a856d0ad60be4157902d0ba6315c1158243048a31dc1d583610fda0a52012c02501d9031616780c5002601842898129188e049c04180c2824f311c25e812b0c9a13c42a184a9001a049a095c51304dd04a603a873d0fc60314076801309f6041c023875517f2048615786570c12181c2e485e70d3242cc25b410780260c5c25e828a818b004c06283170a4a20342a185df0bb6085c28b89c70436159a062c4bd05e9009605380b91799004e25c80c5002601846294013818a00946c180c5038203146ac810702420314012812901da00b403084fb1afe3d6c0c785b90e863e443c188090c7a315c00981331ab604aa099c5db17022dfc09985670ac204b42ac820f0dde059e22e87228267176c5c08b7f0a76128c37782bc8257072417589f080272e040168b7f11ce18242ff852b053e3d9c2cd85f519fe1b6c2e787230e36004c22783de8253041c09080c5014235fc64790fd04d5048609080c50381048662381079ae2031606281210f9200946d480c502421f240628121004a12f40838c471819041e094816718ae13ec76d8dbb05aa03b4358863d0b72063c5e380e3005a1d0c3c1873d1bae0184671812b105e32a40258107092a143c1738a7905620a7c3c2813282cf3b6c39e8dd7014220bc6544129897a3032090cd5d018a00946b38121188e186a090c63f09f6048407681291ac905862dc818f1f21048609080a10c3504866458d6510721d2c3d68f8f07823312080c061097a02845e540c582c200240128061056a06741388c72804b040415f80c502ce35c40308c97045203b48788d5d1db61d0c3c181210c9209f428c86491db61d1473782d5004904865ce85750242203c20490e2804b31d401286c484530284878416782020afc06290f102ce35bc64680a101da3d6c2dc8743101231d46c686db209e33e20b3c0c5057e04048788c970452144c0b34229814203b42dc8d5d1db631d46c687430db642ec686412985961ac2083c28506523f4c0344101818a040462380610a26032c02a84f10a8612a4005880d0bb6177c62382170a2e271c13d85111cae0c1c1848f570acd040615f80c500c201540838d7f038200b45c08c8f168201b428880a1025203b46638101170e33fc26989a700f5070625e8bea820f031415f805500c213ec114802d04ce3b6c16a87450e8639bc3c1833901da041c6528bc500da14440948b4119c2061c0808b870382134c192863d15460254407410789f6099c19c806101da063c2dc82d5005a01542898107018d0ce602a80a1166e0aa2133c02d00aa35946458b7d0142012c0948b4101da33142dc82671f8108a606280610a2612f40658055179a2c4c1144107825204040e08106864b012c0718513004a01a4096815302823c4c1ac81cb040e0b9c4e8831d13cd0afe062800900c2067415ac06103e506760508c14818b031415f8c47056a35c4623819d1ab90afe15f82b51afe06746b242bf857e0ad406283251ae10a2631b86350e1a17bc144426b84d63e3467f432596fe00b45c08b410106018427d8513064a1c1c663825f0e7a3e3a135cf8f0c72331c1358036864b0f0406342bf818a0ad415f8b3f01d90afe02a814f13de0aa60a782a8856b0314004805500c2317c0168b1f0a1a3044383814f16821924244847b0c6e18cc0f589fa84bf011c6eb87e30116097c79d428f89a615f44038e6a833b3a8c76d40c58a26018404180c482c301846254125829a159a030c061067202bc87940618972018419c8d7080c312e40ce82b500e2049419c833f015a03b40048fed02c20a3c0d58060851f02641924161833a01c419f80ad00123fb40768339024a12e415a8083064a06ac512882f0e961d443b58ded1cde0afc31f828f02c2362a15fc0ad01da3fb415f9093006d0afe6c582bf1a1d0c961878a251b52047c192863f1411018604c806119310cfe25e833921b504960928099033a049405680ed00e200246238fed0972325c417803706a61d2c3b58ded067e0584686433f973a2b42092c3391602) (ReplayFast.packedGroup 6 0x1860ed813d00c1076e0ed8061056f002464e41db80c2040c004864903b50aa60048cd8827b00246324061815a0182075c2d51ac501866d08c6b10d6097c413814f0aca148429580eb027a174c6e48b2d033601841e7413d8206053c2b286ad04b200ac155822b1096013c41385210c0a3ea42fa869d0aa601841b58e9b16de04f2075cca11b5a358c0758db884bf192408142099db601cc6b08195198507ce0048d9a838f072c7224061829e212c00a8060820702b4081406985ee18fc76d8df90e7a0a146eb8069007a37aa081c1030562040c5af800918ca00240508c9d038e076e41a8db4838f2ec41544103815a040a08ac2a7022906be1558aa4833f07640a7819e820735f4050810318d636e441a8ca0826f36e439e8dd7194220e46d641038142143413e810316be1c1c6db87d7026e07ca081d0a50205057e281825e821f138c0ed410399d6040c06e8587038e02842868707041207cc11481d71c89040e66f858704fa040c5bf82a8820714f413e850d029e0284383815f090a06bc7228103021e077c5fe81f282bf066c0a781f100ae057c6c882e9057a0adc16b8d86857b087c3cd42b793e2261c3b385c0821f0dc408740eb85aa03aa047c753011d0ad66be82b1801235e214dca5500e90a560a4801e852300246d8428f8a8613c4094821713e50a2e3f184b685132a5c18e8aac84ef17fc13b8608828718d40eb8e1a80c3050c030427b8a0a32e2138c3cb0a4d09be2e98ce484d736bc6368a291945090e2ac883082ff05fc121817b19ad099e2bf828e820315fc08041298af204a20a0c14103d50216356808483cb14340f242558a0a2f0a122c3b7201d04f6155802b1f2a04f4063424382fe060c0bd8cb0847b03b46a0422b88f612240a78f9482ff318c610817f186108a622581f2843b14846e4421b843628b44ef831d1411086e10d8321063e275a10dc9d306522802107ca1b142228641f58a12821f153408741f38f460c2c31b415f82be36420ebc45b08ae18da0afcf1702be31a20e4c1c915360da456e83ed15c9072622e8ad9153507060ef87110b6106c616a822705e2376a0cec77f0efa1dac6eb8df0833316e40e6877282fb089c1e682cd02fa033c18041858d361822090c1cb05da04820afc185186501fe1ca807e803b0a3440e83d1003a1d32099c04b055600ac14d8eea820f0f7c775401d8f1a016a00dcf8d1eb633ba004c4bd0012041c00e801b0bc61ee47238c0917aa3e3c39e8dd7033230347968199003a144c5e6813302be2faa099c01d0012041c2f18e4717aa006c3dc8c09033230340ca81328333007400481070f72302400d85e31c8e2f547c7874310121cf478080390956135426984cf1626015427d8353029a1c340cc825f17990666386852b020203b42dc8f6721da2f5a0bac18317ad041e25e84b9020d057e053826e8257095c0e74107803a2fe206cce9f19ed01861b681af1f31009601085f4803b007403090330011007601284b9003a047c03080090546185c062d0b705dd01860128009054640fc00d802509720c5c00e805700c203140838f6e804b03640b880090556009474e8009004a1ee406c80550036018425c8b9d19a610240bd819302be00da06cc025003a002402b801b046613ec3dc84b9025635c2012c00901b2178c723801d003600940ba80fb01da028411b8198804b002406c85e30556015c00d84fb198e35fc7c7873d0fc61824302863d0bce439c076814f004a2e242b2419998ee065465240d9803a015c00d8009046613ec25c8d7101b204aa0bac01d00ae006c0048133846613ec095c63f0c1a0b2c17980770e8a39bc414872d065a37cc82a8627023b3f6c7c582910f21041e05c840881f7063c0c38ce081b303646d2401d801203ec16d801d2066338a00ec0fb05b604cc00d801d05b6002415184fb017203b4873863d0de503ee07d801d00120a8c2f1811c81f7007402a84b9173a060200ec01b00120074083812b020e03ec6c1410d8bc60aac744810c81f7006c742810701f632a2095c12b0f7236ea095c195031e060c0cc8ce301da04ac69140fb803a03ec099cc471b7503ee00e8009003613ec2f182ab01f6028467180ed2102439a083c01d047a002200ec0090056006c03082ab026612e46b88da9020e325c00e803702ea053c10a81b119a6064c7424175992e35c4076818d1d09007664b8d7100aa00745ce8aaf02a6334c0eb817b1d09007664b83531ae20154076801d1d09041e004829b00aa0aac0158106803b2e742048175003a34320afc1d702a70aac015814f10963e54027847f06ce0f22099c01b001212e46b88da51b5204cc64b8e8501b306640c78195030600dc0768cd301b23432099cb9d0556015401580a10536012c10e80ed1dd601a466985b904aa04b45e8412b806e03660a185328037002406c801a82531b9c2cf4107809601a40a985750a1e3a54788852d1dd5035604180c6803b03548248b2520f5006e00e81f10035007625e801d00c20ada00ec0090bc6007403090b5179504063868e54803b018400e8c7281b301843dc82b6803b007403080ed017207ca00ec0ed020212f425c8061001213ec02a8b1f18a6305462f8bcb008e20e42f182ab1cd6053c3a684cf09a6212c3f2804f0c0a3ec469a801c818b12e41454025991e02845f5401382be)) (q (ReplayFast.packedGroup 6 0x42468a4113801e067c15780ef142a02160cf800f0a2621ac0048c9d09fe00dc0c680730e7a375c007800900aa2ec4157808519b2382c01e804f1e9e3454777829102c218f40c08bd881df044c1484085833e00246af8037031a01cc3a0875901de04b45d88055010a088e0c08db4810b003c15780550002185c32b902d0c0e15945ec85670ce217c404241f38562076e00780af027903b60ed80ed0172003a077c35f01ea03bc24f800507b5076e007851301d634b20cfc00103e5056e0078001028219240ad8c7482d71fac1c5406989ea01a20b4c26d0eb904ce08782288207068c071cdd703bd018603080ec80d306ac5d14061801e000428980b900c100060348009000205a4289800f01d6038c5d88c9d009641ac099800f0a2600040b4806902d6002464e8d7901d6040c17f8d5f1db61d0c4048d8d033e34520b5c009001e417c0b541038012040a0b5cc9d02d3020c289800f00d203ac06385130002003c03480eb0012038c0a94103801e311c6d84069801e144c5af8001055e193483a81808003003c62380091b6200246da80090002003c03480a3020613f428980eb02c203b2081c63f1af101a6000905f001d0006148800101da144c00780b900d100060048db50012040c2dc800f09fa35e464e863f15ee0bdc41b87f90ff61fdc68a87ad0eae39bc6eb8b3b1bd6072c01e80011eb631947af8cd90316384429580f1025a07e474082850661040e0b4800f015e13f40048c65193a040c8698d5e81d311f483f409d9e020d4c0a6400f82d6076c0048d9b013a3c74007409d8446076c004800f0f72366a007c1db0012366c074800f001236d4004805502a5003e0ed800f0012366c111803918ca03a46da8db1176201541a985e31d621cf46eb8f010956152c26784d3029a336404e826319390276386810101da3d4c04e422383b6003c0048c65217201d43a2878f1abe0a340748db51b360c5c289822710c609042e98e4719b20d7c01b90a5019503a60ed800f0012366c1118ea903b603a400742238012319431f84fd01d2178c1658ebd05e6088a074c0090c7e03a46af42238ed21e9c14342098b0208b200cc50d0031077e00a803d1de627520edc0091755069e13981ce82bb15ec0d3824a80070f340e6823b0e963d3c001800102ba0b0208bc6ab0cca19bc2f28600801f0ac4007816a8113045c606400f801e02240f98f1d0521071e0fb8e95036b150c2788f091c4227ca007c1f3036a0224292829100122ec400741b583e6022429281b50522029c2a785430cae0a3c2b085670ab605541c882ad17b106d60448291056e002409e8db50f7200247538d5e834307640d0419f8e76413a0bfc807094d0226158808902d700245ff41278b0e2f4c0ca8bce822f2f94081c60d0959030e0e6807a811307cc04480c2813b16e40988b1c8113149409380890a262bfa044c089013a3192044c0a701da0bfc0448f5b0e8620243a08759031e13f47c8863d00122ec401b90d31abe040c68a87ab209e336436d811702d5040e8698d5f006e0b647ad87450e5a01c42c390390796040a044cf5b0e8620240c784fd1f2218f40048483011234543f7904e8113434c6af8f5b0e861e0c3a2872d217e18346e3903905da0f2c0448cd91bc6072c28785812099049e093817f01da002464e8c65007e3aa479f8d5f19b20bf414b8d1482ff00240598c64824f05fc0938f5a82ff03b41e0800919b23e3c093c73d1bae00245aa8c9c818705a406183050a4a049a0b5c53d100e391a061c1f3018605a60048db48187030c292865109162ddc39087090e0205a42ed80f9027e3d5c14e906482d3194424587210e021c245bb905d0bfe04fc2f78124818705a428980c282d3149425e8db502a72ec4684410383ce040a08ad0fd1f9d035e0b5816907aa035c08a414f970a2a4a09bc2d718d5040e2c08eac81d701846238069815a03ac034813c81d704dc034c2b500c203ac081825900d20aac2f184871cd6099c2678fb102a501a60da800900c203ac05690b904be067c1e0817f00ee1d146af872d014200b4004814f00d22d3464f4069801201a46da41b58142040c0da8c9b106a19246d741b580c203ac016810304b2053c4f781b50556212c2f18153002e11d40ef8b311c8906d60508ca1036a082439e8dd71072097c6dc41b587820182075c0a1056a02b4075810d827a31aa075c06102060964075825f029e27bc2b28009188e0b2c016810d0556212c2f1822b007a013c30285f51d361c7c2d5822302e201dc39e8dd71b6a37ac64e410d801200b46da8d5f00d23272075c06100e2043407541838ade060c2d48f8c80c306d403082b0836b01846be411d83b63252030c061023a02b409e411d815a31ac030c0a100c208cc081863d00ae06d412f81c70012327c27e8ebd0ed20b2c3068eb105e61e9c41286270e8a0cb46f9872d0239071e0da8061055600ac17882cb00ea1cf46eb8fa7007a385a0dacca104be02b441a826a80c3040c08f8061015a04f40308137815a31aa030c04900c2040c0758649026d03ae081864901d504de00490b900ea1cf46eb8137036a121464e8db5038e2cea09bc009217201d46af87410eb21cf46eb88270f9614ac1548c9d1b6a00dc6f5835f03263aba075c0ad01d604dc03a40eb81d631aa030c0ad014201820edc8351b39) (ReplayFast.packedGroup 6 0x192c13e805701060b9418b841f03010bd60f19026835b396426984d503590b9672c84ef018105ce13e8180810f021c1118bd517fe05cc5e585d718120654172417382e6088a172c64b02422d720b9c4ef1cb1004e0678173039a004a164c7070ca214343d1905a810f0b2417282f480ef01dc39e8dd7010d0bd60c882298c9614240418b9518221c1c11442e5859202f40c842c985920b9417a80bd0a120c045a38b450bae0bfa180ca29198d0bd617282c906020bd405e80bb145234b2180c2c905ca061c67b85d70e861e0c3258b9509a6426c63a8c11101e18b422e81cb0f4904862848b9509a6135409042f581763512172c2c905ca01c40758c5c85cb1934157907505c90b2617a82c885ff192c5ca84d309aa1c1c84d8c7518220bfc40b42f5817a0bd217fd0670b6e18b42b34121808e140c6eb87e31e76048463c42f59cb2192c04184d503ae205c833830a85930bd407582c90416067c15a8211041a0bfc10982b5031614bc03e882f09961d2c554859885ff0844417874b0fb633942e990b485f3033c0b98fa08593043407582b5042208341648213049e182c03e42c98a060ad41438fed04d6093c18c860b059204f217ac0af02190b9618b8525030108a626a8228837b1b540de822c849f01ac27a824e835b14343248707101e0b94551408581d602120afc15f0e7905760d6815c85e734847748db284b7027c4c1825b13950b6e7428d1684b704b410281fe83af1c4426a84d309ae142412d81d718550576276850902b906b6284857b035a3a5416d42e58f4639320ffc99514d207fc4e642e19d0a3362030c4f3047e182c03e8ea900c10b261648002810f396426a864f0e0e205c043813885b713b4284806f03ee15ec037853f164d0826283820885b33ef40cf42c1819a275208ac11504250afe08a8d5e857b3b241be869d095d06a60d4826a811b374c04642bb9e961d2c7a74165906a35c20a1c165028508c62888230848715f412141e582ca079207cc9ef01f1037e84480de846b03ac11a41598caa04e43858158856f3f2c64442b1851a00fc28282f705aa3f9431e851e855b2d3c6d141778446082c17e813c826f1964818400382ee000a000c001026d039600080e4855300045d042a380021a32150c001219d0a760009052852f00045844295800236e2148c00116150a3e0008b5a850f00045de426d80022ed2135c0011b21099e0008b4884c700045df425f80022f22125c001188109060008bc0847700045b5422b80021702111c0011809084e0008d62842300046d6420d8002352a105c00119bd07ce00084c083bf000426241db800235ea0dbc00118d1067e0008db6833b00045d9419980022fd20c8c0011b4106360008b9282f3000466e416180022d2a0adc0011975053e0008c06827b000468d413380022d62089c0011a31043e0008d108213000466a410380023182077c0011b5503b60008ba481af0004601408580022fa2034c00117c501860008d6080ab0004624402b8002313a007c001163500266508001801e144c0cf8085062e03ac000807118b900060078513033e21ac0048c9d0002018409e802b001e0214004805500d218f431f8bb11b6a30440a0848108ee419c1d2406980560b847f6800f055613fc0cf80850012015414a8bb10522336428d8fdf1a2a1fe43fb858103521f6c6eb8ce505e2174c04681cb01ad00ae00782ab0a26067c4358085062e002402a802b0c7a18fc5d88db50a1a304463a8fa50e0e1a4c099402b80d200ac27f800f00120bbc148851b1fbe345408187f680d300ac01b800f055613fc0cf8009052233642dc81910a363f7c2978d150ff21fdc10587db1bae04b4250884b0ba642540ef402b80d60214004805509ea00ac31e863f17622be46da402b9d8e021401b8465001e00ac289819f10d60c5c004805517620bc466c818901da345418a81ab1fd601a4162830f029e1c6450440ed806e350c0424001801e144c0cf886b001232740768061001204f466c8001001e05240428009176213fc02a8ec7052216e40718d15039a20dc2b78179033a2bdc1068d131b69038e0db80271ebe034c2c0860f03c6051c6664001801e021400481491762015400081410ace1534071863d0c7e17246da83df0a1a3044087844a81c7003c00480ef052213fc28d8fdf1a2a1fdc0d180e3042503be3e5800e81db03b40078513033e21ac15b40ed833e0184007851310d6021418b800900aa04f45d880ed052216e40cc818b1a2a160407781a905e22814187850d185e056a077c19f010a0c5c00480ed0522062c29781991a2a16042dc8d5f01ba000401b82bb06be03bc6da8c7521320b943168ab081df02141088af681db3f8401b8189010a00246af835f08ca0aec5d8805505e203b468a831500d236d436d863f08163b3419740ed89fe02140e68f490a32131a042c2b1001e144c0cf886b0972327407784ff001e144c0cf81db097203b40388085054601540008bb119b205241778215007a013c1b9810909ee0a440c781611dce18f40e6853d1a2a09245ec410983e23bbc77682a11a2a073477340ef83b6003c0cf8085054603bc50a819f03b612e401b8bb100aa3b4c1114085801235e40f980ed010a003c289819f10d6002464e84ff055e044c66c81491c16085401e8eed0522063c77381cb039a)))) (q (q (q (ReplayFast.packedGroup 6 0x39208bc085001e045c3df8a291b39045e00780850a0e02fc7438d72810b02140078069022312ec6da4085817e19a408880851afd044615b806881cb19a4034850510b21d2c3d68f8f010a35ba06bc11d1ad90036818825909da141c2a184c91e16003412881b4810b01a4165803f1da237aa034c111010a039405c819900d2035c278854305220c5c29290a080d3044408b80e50172048467880688243044404280e50172434c0cc41178222003c07280b9029d044605d811082273a445f24111810a1efc5fc4037806e1954443410b801e3032042c0ef010a02fc1114085810a03bc5f54085906a0212077c0b900fd03a67728838810b03a407780b901760212077c0e9093a00640a780bf17d903a618b849d0032039405d8c0c81cb03ac11140d5852a058c10840cf8e8e0f4a04ec06d025502463ab8ded1e6203c2035c61f15f500be19586190665004e14682d51fd21864195400f8032222c007801900260f041054013801e01841118013021a00bc0bd813d019e0844249803f00d63a0c109406b8032004c0868b5f04220a1c01c87b905b202745a08f8f0e1a057a009c019001e084403082230166004a030c0b901d500be675800e80270ad43c48ea90425003e030801300e2003c06a40138032222c00c802f0106003c064801900260aa40a981028027024400c802d0026043400c8f3f008e140c072806b04ce414409940e5851e41440b0406b803201ac5cd4091821a0064279828716be0442009c01300c3222c00c40138032004c017c23b16c6342412540138106003c064800f0a1a006462380ef036e09b40ce81db00d613cc7088f3f00c214ec2a4817902262ff415c8012801f003c00c802f0419003e048800f003200bc09e8ee90421024600c802f0422003c00c802f01ca02440c785810a06088c4d38df481cb00640178293050e0982048c019005e0a4c074819e801f0064017800f049600bc149823b1a1100be27586531729003e00c850d0216161c007810d00d613cc0fb802f04d6039470084f300d6070c6268a2b06860af40de820f1bfa3dda017c019015e020c0488176801f003c01786ad050100be00c82931a11003e007806f00320a4c017823f03ee184c0a690eb02fd00be00c829309aa003c0178280822300b4037823f095207dc791410b80320a4c0858111022e067c763810c822f006408b81b70226035c17e8178822f143400c84f10aea150c7858e95022e01ac12784af03ee184c349909b0cf5045e2ba89c709e2150c78581bf0dd606d2088cc47015e06da085c019052603a40db826d1a1103a62c0806f0a1a006427881c681a7311c060409185be0322043c16b03e50066324801880ef075c03b407f817603aa03bc5090e0e39cc40b404d9a7a3d6c6d2402f8aba0b2200fc18f2189006600f8071009a00bc0268e5903ae1354269827d003e01c404380831822203c40b80190392078c19d88ad1bde034c0a18a1f00523ce4246810b0a9a0e341e1881b02e21724090803d058a01da026c191009a01fc026801f00e20352027c001056901360b981910122007c038808703a614f418b8525005205241578215022e01343e584f7009e05740e2404f9dae1722026c2af1c16013408b814901d2013c853906e809f382c026804f0292085401481e5022215342e441738172038e0e981908123064418b8525010e074c15290750a7a14341a9814905de085402683730cf62ff4386863706060cd4090402f9cb2135426980bb102e3044456880e803f007c0178083017e06b2017c01f005e064403fc0eb03a500be00f80b30219007e0178229003e0642017c01f005e02dc0d8402f803e29240c68180803f020c0b9807f003e015c172801f00ae236a00fc083003e02c4172401f810e3b1c2868491005e007c09e819f0422088c1438b5f041a140c02382bb0c1630440a086490896051a00fcec7010602440a482ab042a007c1b98c7518221bd41c9857f101d00be043858101a6068c0b6904b005e3b1c111828702923b5c07188fb18e901fe0b9808300fe015c172810c80ff05cc03f8185021907266fb8e6d101d0616043808305ca39640eb84d303d606140e441eb873207bc40741c9829239640eb864b04fa07ac0a34185810e020c1728e5903ae1354177804f0616205a090c149006a0a9c70582211f2901fe0418087024216040b9850d030a0b943258e5904fa0bd426a81d7046a050c175814706aa0d5c3368673162a01fc37a81c8828f052401483df1f2a18942e4414380521604069806f0a1a16fc0d29083028e0d5c12b8142846b39640eb84d5010e020c172850d0b020bd432590c105de005c02782ab0052143418582e921ea41f475b8142830b021c090802b09ee097c081823f046a182c03e805482e7193418b841f02e50576124854d030a0442090ceef02ba097a043c08719a60c246cd8c5f023e0644090873d1f1e175c6d24309810e064408f830189de2e520d8cb1716320602043c087036212ec66c41b18612021c18080bf0c9602d418a85090bae396426981d70976124401f8db11af214bc7c78e530e7a1d043ac83190362345218ccdd50ba606545d6827d019e15bc7498c810396357c813831883633e3c72985d3175a09f417a83190362357a18cc2650c110c5625d8c6486030c04184c087060b015c0e94301810e) (ReplayFast.packedGroup 6 0x1fe15580c4806f006c00280190176003c2c380070106314c6328c2710721d2c3ed80368037006c00c406183d22122026c6550c0d00fe2ae8823204d00762b2821d0acd00660038bcb0032007462f4019800a020c00c8084806f09bc0a1401b817a001601b8019001e0a5410682fb0c1a084400d813d0b0200fc11184bb1e5a06443a58f3f1eee082c295818b0262001200dc00f00360a5201fc211001e0a5430682fb0032083401b85811e5a1d2c6f6803f042602bc15a8ea90322013410590c11e1e09c4135404d85561f6c6f68757031614bc67280050ba604b40d7884b06ba378407982c51e6100fe1198d69015e0a8a002cded0eae03d40788091019a001416183cb07da06a40b6401b8ade07340474019800e006c01f80190206018403f804c80c300fc00d80070032040c05c804d8976097a01fc03f0166006c15a403f862e01fc00d81d30031006e05a801b0032007600383148037001c05d8bca803300643df80190036003c14a803709e63aa470082110426082c249801d01660ad200ec505007e007201bc0070219006e03082228033001c62f80b50321001e00d8007006e00641058223060a153c0c840198036020c01b8007003213b40268071026e0302026cc230116331a00cc8350031006e00d8019000e00dc0268089056a082c1118191055a152c78082128113013400d8019000e00dc2838089023e2cac2758fbd17aa331c1588cc48113013400d8019000e01c40618bf91ae2368c6ec829a809b006c0268019006e20d4663404d809a006c0038071010602245f580c10032001c0cd817501d22ffa044c019106a006c25d8d78809b006c00c88351afd006e0038037003601346048ce1165601a66d284bb1b6101360cf801b803600642828007006e2f5402681cb00d2066c5ef818f1dce011c5ff4069800e01a2026c007009a01a65eb8007044602fc5ef8ee917fd0136003803717aa0224111401b8032031c00d804d167a0832026c019033601a409e401b817e031c00c804d0976035c00d873d1bae345413d8d4481af12ec28380190a0a21240e58df5031e3512026c0c716560064752804c818f006401b808b167a32fa045c0bf041500660078018810b1cdc0614019800e3034088803719c602145958da8800f003c0638295000e031c08a4007803202e406b80c7033e022c0038505018e00dc084810f02920bec306853305421fd2045c14f008e001c06b8505018e00dc0ad8cef02920bec299826b053a0b4472d808a800f031c306806101d615bc003823d16d23daa075c0c7033e035e3e580c701ad02262c090830111031e05e8018811f0bec04783d28113141c87a4019811201fc00c80c71a5a03ac7778d7f1eb61cf46eb8f2d1af103ae03f80891a5a33fc7748d78811320d400cc089093a00646c18a291b69035e01b820a818f022401b8cc7106a127400c803719c5022601b80d7018e2cac66380c701ae2cac62380bb006e022407d82e0818f059406340d998ae082a063c0710106031c0078da9001e00dc5958ce281af020c03880c781d6031a044c037197d01a67528f8c806f00dc04480d900d2003c6a34069801e00dc04480d9023a0484281849300d2034c01b808901b201a47de8d2701ae00fc00e8d2e8243006469f411d8976035a06cc0d901ae022401b8ea71a49036606b808900d200dc45440d7806e02245ef80d70112054c01b80d9046e34b206cc00f006e28a469740d7811200dc6a240c389d62e52044c069011213ac57e80c281a713ac57e400d8a0e15d474a800c8113030c04480d301ae036409b806881b300647748d0f008e140c0c380691b4e3d6c773873d0e82072c3f18c2d0a0e16042d78555096e179c05e8bfb0262016c14286590c0d035e06c80d38032030c04480691b3a02f408e8bf281870224041800f0186035c061812101a602240c3814f1d0a35ba061c1210a0a030c0c38069006e01c4041814d008e290c099414f9eda3d6a0a6c121106a35e2090c00f1b6a04847ad873d1bae31e400780c30112020c5128f5b0e7a375c79d81cb00d200dc0388083026713ac037850704122e542c090a9018209642d98f7913ee1b3c2e5814c8243003c06981871b023a146d940c3801e034c09082f30242003c0c380c305b63402090c1211eb6030c39e8dd7106a3cb467d412181a6347c0698ee91b61034e0348507006e01c404180d31a0a047c044c0890cd201a2044c1330a0612ec090814f02a6127400c808882a702f4034414f824204cc25d8cf70e7a375c24e801900d20a940a790611ca5053e03480bd032d048667b873d1bae04cc090849d0032053c7968d80829f00dc24e801900d2037403880831ca6174c0a1c5730caa03042ff829f00ca019c2fa85350acd04ce0908d79093a006409982bf1b6904ce6d88e530ba643ba090c2f1106a33dc39e8dd718f20482095cff10ae5048624e80191b69036617d80d8823b0bec2828b2910b1045e0078c89052901a601b820d19ee1cf46eb800f052a0bec03440e5801e0a5417b806998f2084201bc06901ca3a9c08b803701ca01a415b82130f72067a08bc11700d2015c01b81d2822f00dc0c840e5806e02160078294806f00dc04280bf022e01a40388fbd053239a201bc08509d62e54283817b032607642c085b30e2600da042c0bf022e02140078083144a)) (q (ReplayFast.packedGroup 6 0x10d4223843f0876055c5758e3515c5008e04d81f10912121410f826b1d96013c1718a9f135627c407381190269000601181dd2152143c00b80190abe026c05380a90022002c0f88001159e00ec574848504d6013c1718ab68077270408c843b008e1ddc3bc87630fce1f4c09a80391ef603741f28a3d15c20f9c2288ae680030774854850f002e00642af809b0aba029c0548011001607c411588130fce00e473d800080730e441cd81cf0f0a012414c82e7135e29f402c81de800307c411588110eea008c053800b0002011c21a843b061a2b1a000c0170032157c0f8822b10321f5404d80a7015200441c38119137a0cf423783e5000200ea011c1dd2152005c00c855f013615740538011014207c417684431bd2014c73d80230706046401c86b5138226f411588190faa0cf423783e5063600ee17589ae8073110c422884701fa1f5411589bb1ef611bc1f2831b004b0bac4d54023888600943bb877b0ef220fc3c988190fa608ac01c8023203209a44e08ae9063a091201cc83f177211c415983a70d6a2b84574834f007211bc57983210bf62bd201cc6a502d1008e5458023134500962218046803301d412181dd2152143c0368567004a05fc2bf80191ca900960a8824303ba42a428784d318563ec43818f57039e201c139827f0c09005e2b2800b03ba16c4385850f0b5e15f42bf80a71f26004485480a100da04fc7ab814502a2014c06d81cf13f61e1404d824d0076201c30240118152014401c800b00da178c008835b0cee096401285fe802307740378c2b0e06143c2698fb109aa178c75480170022157c053855d0142088c01c85210aaa42a40928265213a1bcc06f85e70be21c5c16283a512662ebc0b88211008a043415a821100f2046c145873c802f3c04028401183ba029c05480a10136143c2d784d3160a01bc0c8400b802a02a400b870d03ba42a403a80110486002a00bc1dd215201d40088e550afe15f4054800b8016005a03ac0a900a3029c02481908023029c0548049032207741218101002a42a48358de9060e3d5c0088f0909a6200a008d0a90022201c1898124802b012c5af400b80a2002c00a81dd2152143c0a8807516be027203ac711038230ac13a4017802e002c4038b41194e0492032c6550035017e26a805e803f05c400f8b39024d012e12c80c300962e6426e8b1080bf1c1c118404b84b2141c1cb80bd014a147c02f804b17b1017e032805f1cf101be2f18c0e80cf19d432e4063825a15c2025c51d09aa01da010c4eb0061006e11180090132019c11180090096006c03181e70b02038403780210146143c0258e810b6640143c2406f8abe3d32031c10d00ce088c004886b0322311c006801b0a96082c14a8211027a018c2b780ce80cf088c004806701320432033c0670446002443580d90321019e111800910d6064400d8c470a56018c3a087430eb22024033819f027a3bc47aa81fb00f5019e6c6800880c73e3c0cf40619d520642015c2cf05a600aa001c0031799015600181d0808f000c0ea403780063272018c003192d00b60018c8e8053000c63b40278006305200dc01b00120086435819080372d5c016801b0042384447384a9099e135400480a30532009c08682130012028c03a8745056a1cb45a68294804f025431d4021803616ac2b0401b801221a401688e70952133c2698e99185616bc2ac8310801f0b5c02a400980060022006c003194a067c0528c08800f0e445ec40058caa1c82001c003000a009c007800d1afe36ec00380211811001e00d80b1000d00360038027003600a400680b117d5003601480310036001c00680b1021500c6014801b000e02c45ff4029801e009c00180291af200846da4029800e141c003801b1e3a341425d811e804f001c05b801b8036001a006c2f7000604ec63c4007800e003408640218276368a006c00f000600140cf8295001a00843a58ded169a086415a826b020a00cc0714021801a045c111400d800a067c6238191004e003c14a860d00060844023800d04d6041403e82b4801b00140cf8ec70416000c2488227001e0a5410c82cd02fa1e7412a813d0e52072c0d582c0800700340108029041a001c0868005033e3fb4135800f052a141401882fb00063d847f5820b027a0f340e6808d05f1000e010800f001a0a5430682fb00520834003810d000a067c7f6826b0a0a020c16282dd061e0ad4232800301ca04f43a5875103563b846f68e6f04160324293832b03120f2c1428a0120b23d642268a1f042900a6010800d000e0434002819f1fda09ac0078295006213d405681b30166088c04082b51b460b143a5860d1bda213c45a83cb034204f2010ccad00370014003866918dd00360038c4b042600146b280b1001a2f946ae84bb1abd00662bf86cf0459001600c8cad0009006600287bf0032001c62f4019800a006405d8007188a127400c800f000a001c041801b0052319c2818047006e30a40c59051187201bc00ec52f093a02ec2c386550286174c00e8ce5025a018c03387df009a2f643ad8efb004100de00c80050a0e003c0038b23164202ec0418655028201fc0a3870b092a018409c83930e4100a600d8037003200a40a4849d000a02ec00780830caa159c4f78e490a9a141c0a08b9509a601fc2e4829f00be094c083870b092a16cc39081e90725) (ReplayFast.packedGroup 6 0x15ca00fc323003d013e019820503fa2664194898e806b00d4027832900af008c537404f8046295a01ac007009600cc22e81f903ea00d477a804f04f200e44ed8329147d01260248329064229fa024cacd063a2a2200fc31b064e2a02003c03308ba0044005801f000a214426986550f7e07c4007870b0042010c2e980490a56159c7db800700ad01260f884a10fc21d1c0244043807e012c3df803100ce09da00fc03f0022017c019801908c2119c3df81f10016089422e80050dee01cc6698b970e8a1d040988829185a007c6cd828506520c74026800f0bce36a42808628803f007c02d804500862e34043405f8f7e002c02380108067000410680330021015602a8289065205ba02aca7b14ea0c8453b4049809206ec7ad8046809300fc0344047862a317a01fc03f008e1efc2a184f10252085c0008b630369011e023804909da0642024c851032100fe334800303e200f600580528007000c008803a806b26ec4df8329134500ce00087bf0375002e0058cad00020832005ccad009200f400d8191006613cc5af82870016084c1468f090956174c01f805f0529002e0248060801300d400584590012034403180550c6217fa032c05300c901b64d689a90652267a032c01b0495015e02b815480a7015c029402d80ae00b2001c0ef0005011e3348048807f0b1c4fc4021804200fa020c0210b5d00c62b38609078e17fc2b081231b9500ae0108ce909a600dc32a80010e061c6c00286e9005600c201dc01b0419009e02084bb0033011c3df803c801b009c032801d007e195401b8703009a17fc00483c7078603e42b3800d00ce069400b40098076002200bc017003100de01b8008801f003c00440658db20022031c0170f09017e12e800880bb073c00440599f860022024c009002e0122005c00b04a50156005822e80a7005c065405181260022027c0530011011e00b8d708083005c6bc403d802e0ad201cc00b01ed00c600b848c805b005c159402981520022013c1e7001100960f080088047025400440218a1e002200ec50b0011005e0008021002e193418b80210a4a00740c040218156002200ec00901da058c1418240802f0354004401180120294001400b80da002600b80110012002c595801d0061004600480bd0022009c165802c803b00240058f390a5605244f78655017a02ec00880271656012c37c85d3025605040ac8147089a2a9a006c25b013e07fc10082031325002e00b80210016015c006400b80121efc00486550012005c00580110052008c2838021017a147c26b8e970096009400e400b80160022012c50705fd008e00481950162009a010c6690011002e32a800a803f04bc0204017803e00b40048003002e034c018401f80220c5c00080c0803337f43e18722801f193c010400380022f7c032800117be00645f5800f17962c4c58880030036141c0118c0d2062302400f8b9509a600fc01b802507222f641328112804b00045ef801b2062302401280c317f2000c5ff8023172a003c5e5801917d63ac43a387410fba141c269803f006e303458882470ba608e425040378a0e07b438585b280570e441e18bd8804b003c5e5800117be006c8188c0900322fac0618bf91d621d0c404878300062ffc00f8023181a2c4c588802517ae060c827852b0db6018c2b340258a0e2e54269803f1d621d043ee873d0fc61d14414850103ce3d3436c85550dee1c2c01585e7096e009401e84cb012e14dc13f89fb0db62f641e18722805717fc02685d3007612841e38b2e804b140425b8f830c55008e0008bdf0006006c010c05f1cb1006611180ab000500466568008801f32b4111400b80422e52000c001001e0044018800b002f12ec01b40118f7e003e0008008801702ec00140018016000429283170022026c173400b8016000429282cb1311002e000838d072e00440508525062e0acc1ca800b061a02a4131829703720172000c017015200440ee90a90016028428781f10aba029c00c855f0136000400780230d6a210c41e8845108e1fa43d780fd0faa08ac4ca802b0092077c02c8a57177217f45368039126629a401d83bf14c230fc52e82eb07ca1054012403b834e0e92015c0170032157c0ee800103e2143c050800b21520044054855d014e003c01186b5108a03f41158995108e1f5442187e90092077c02c8a57177200ac01cc489066e073a015c1dd03e224cc53487210e461c0c2e683e508320096235843714c9008e28781dd0142002c85480110152005c2ae80a70032157c000800f013607c4538899b0456204c40c87b10fce1f5401c8e7b126629ac01182b3077e298c01287210e461c0c34a859d0dea0f9420c846b086e299a012c5fd14e630fc1738a5e8047296402c804903bd003e04d81f1074e003c1158813107e1f9c011899b00720edc1d98e7b05662a0a011c3b91e5e3e2435783bb076a265c33f898f1322264c1bb899c801f26541dd8a7080030774854850f002e00642af809b0aba029c0548011001607c400083a706fe0e0c02387770ef620fc3f388190456003c2428e7b04d63b2c01c82e3009e3cbc54f400f801e2ba41dd89ba801f0ecc1da89c08003005c00c855f0136029c054801103e2000435a883b108a211c3ba873101fa1f541158023007626ec21d8f7b08de0f94012802b001d00ee08c804700aa))) (q (q (ReplayFast.packedGroup 4 0xcc23280dd006a27041df89e3136d00761c7803308ca001c06e820503f200d41df802314e2278c5304009800e00140a580330012007410281f900ad007601989bf03fa008c4cc400988ba001439187210d8e001c0a580330022009c23280dd003e013c1df82051372278c4e1400588ba001422e8007007200240b380330022009c232830101ba1b1c00e845b005a012c1938321004a2b3c54a89e308522b02012c00701ba00cc1028025153226944f180ff151d012e00380dd005a00cc2328301009e0814012804b06362b4c4d989e301fe2b0a025c0dd157a26b44f180ff1541009601f804b03e210b43b881c5004a091a027c03308ca2bd456689e306362b7c2148ab4805b00cc0168429009e01441018acd06362ad2028ca09063627d2027c033064e0c844f38203152900b60198465009e0c8401689e3159e080c505402d805a00ca027c033009e278c56f8203142d013e0278032803b1174003803900122ddc025801d0e160172027ca4d04062bd2016cac1040627f2004cb77002200741398005005a014401180088073059c008802708ba2ddc39086c7003e116401a80230066080c0fe8055000e012c0278051007209e477a40558046273c19489c4809300fc02d401f807e00cc008802708ba0124101821b003e015402dc42d0ee2) (ReplayFast.packedGroup 3 0x30b43c184d3001e008401b8d9b1b52124c0228501001600442b28555096e179c026800d04ca34346ae856f00261d92008c005025a157c10381cb0081002e02290d88013001c0008cad008d001e3df80018002001c0058064800f000401d80710002014a002c03303e2001401e801a800b1954003801101ba00cc22e802708ca00140a587210e461b1c0048321003a007c1df8023040a2b3c4f18ac0804726d44f189b0803b001c008802700120ca4193845d000a1c8c39086c7029600cc2328b7701ba0074012820303fa008c0168985009201b2016c3bf13c600b2011c023133500b60118990804b0074003814b071e)) (q (ReplayFast.packedGroup 2 0x14ac59685d3008615cc1428265002e42e402c8333065600bc0358d148017000400a800910a2134c01b800f005619540138bb10ace1584018812d0ab2174c36088051abd001e0008007001600a469e400b800200fc00a8007000a00246d28019023e2e740f88f5b031e1d1439e87410e861d1c4288e6f0fc6) (ReplayFast.packedGroup 1 0x6000425d80068003000400a803f000a001c01480091762009c6a28db11d62063c3a28e6f0caa2144269800f0056008401b8db50016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26364 : (runProg 6 (evenMask 217) (s26364,get4 s26364 0) p26364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h47 h52 h54 h72 h85 h99 h108 h111 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26364 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z790,Z5104,Z790,Z790⟩,⟨Z1516,(R Z6854 u99 99),Z1516,Z1516⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨Z298,Z4116,Z298,Z298⟩,⟨(R u91 Z982 91),Z5336,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 Z1645 128),Z7066,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u57 Z2948 57)⟩,⟨⟨Z498,Z4372,Z498,Z498⟩,⟨Z1181,Z5990,Z1181,Z1181⟩,⟨(R u37 Z1970 37),Z7341,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z3239 128)⟩,⟨⟨Z679,Z4732,Z679,Z679⟩,⟨(R u27 Z1364 27),(R (R Z6484 u54 54) u118 118),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z7676,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u72 Z820 72),Z5132,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1540,(R Z6908 u99 99),Z1540,Z1540⟩,Z2824⟩,⟨⟨(R u72 Z384 72),(R Z4162 u112 112),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1026,Z5439,Z1026,Z1026⟩,⟨(R (R Z1737 u2 2) u38 38),(R (R Z7149 u54 54) u118 118),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z544 91),Z4464,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1210,Z6094,Z1210,Z1210⟩,⟨(R u121 Z2093 121),Z7386,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨Z701,Z4939,Z701,Z701⟩,⟨(R u91 Z1390 91),(R Z6570 u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2377 u112 112),(R (R Z7745 u54 54) u118 118),(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z904 u2 2),(R (R Z5175 u112 112) u124 124),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u27 Z1566 27),Z6938,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨(R u72 Z400 72),Z4232,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5514 u112 112),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z7200,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R u57 Z3116 57)⟩,⟨⟨(R u108 Z600 108),Z4540,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u72 Z1239 72),Z6190,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2152,(R Z7453 u99 99),Z2152,Z2152⟩,Z3375⟩,⟨⟨Z719,(R (R Z5039 u112 112) u124 124),Z719,Z719⟩,⟨(R u91 Z1423 91),Z6624,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3589⟩⟩,⟨⟨⟨Z175,Z3885,Z175,Z175⟩,⟨Z933,(R Z5240 u112 112),Z933,Z933⟩,⟨Z1614,(R Z7001 u99 99),Z1614,Z1614⟩,(R u57 Z2924 57)⟩,⟨⟨Z463,Z4308,Z463,Z463⟩,⟨Z1138,(R (R Z5635 u112 112) u124 124),Z1138,Z1138⟩,⟨(R u101 Z1899 101),(R (R Z7280 u54 54) u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z642 u5 5),(R Z4660 u112 112),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1327,(R (R Z6284 u54 54) u118 118),Z1327,Z1327⟩,⟨(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),Z7540,(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2270 u100 100) 108) u112 112) u124 124)⟩,Z3433⟩,⟨⟨Z761,(R Z5085 u124 124),Z761,Z761⟩,⟨(R Z1498 u85 85),Z6791,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u116 Z2582 116),Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3746,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z799 u8 8),Z5111,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1524,(R (R Z6871 u54 54) u118 118),Z1524,Z1524⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4128,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z995,(R Z5399 u112 112),Z995,Z995⟩,⟨(R u128 Z1651 128),Z7080,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u57 Z2952 57)⟩,⟨⟨Z504,(R Z4396 u112 112),Z504,Z504⟩,⟨Z1194,Z5998,Z1194,Z1194⟩,⟨(R u101 Z1987 101),(R (R Z7350 u54 54) u118 118),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u128 Z3246 128)⟩,⟨⟨Z683,Z4910,Z683,Z683⟩,⟨(R u27 Z1374 27),(R (R Z6524 u54 54) u118 118),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2330,(R (R Z7694 u54 54) u118 118),Z2330,Z2330⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5137,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1544,Z6915,Z1544,Z1544⟩,Z2831⟩,⟨⟨(R u72 Z388 72),Z4174,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u116 Z1030 116),Z5450,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1760 u100 100),(R (R Z7170 u54 54) u118 118),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z558 91),(R Z4488 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1219,Z6110,Z1219,Z1219⟩,⟨Z2112,(R Z7425 u99 99),Z2112,Z2112⟩,Z3321⟩,⟨⟨Z705,Z4955,Z705,Z705⟩,⟨(R u27 Z1395 27),(R Z6580 u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2381 u112 112),(R (R Z7766 u54 54) u118 118),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z913,Z5181,Z913,Z913⟩,⟨(R u91 Z1580 91),Z6951,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨(R u72 Z404 72),Z4248,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u21 Z1097 21),(R Z5552 u112 112),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1880 37),(R Z7239 u99 99),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z606 108),(R Z4596 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u72 Z1246 72),Z6202,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2157 108),Z7462,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3382⟩,⟨⟨Z723,Z5059,Z723,Z723⟩,⟨(R Z1446 u124 124),Z6723,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u121 Z2516 121),Z3603⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4059,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u27 Z941 27),(R Z5261 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1628 u64 64),Z7010,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u121 Z2932 121)⟩,⟨⟨Z472,Z4324,Z472,Z472⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R Z5735 u112 112) u124 124),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1904 101),(R Z7298 u99 99),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u128 Z3188 128)⟩,⟨⟨Z666,Z4676,Z666,Z666⟩,⟨Z1345,Z6318,Z1345,Z1345⟩,⟨Z2276,Z7637,Z2276,Z2276⟩,Z3441⟩,⟨⟨(R u111 Z766 111),Z5089,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1502,Z6821,Z1502,Z1502⟩,(R Z2615 u52 52),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u72 Z805 72),Z5115,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1529,(R Z6892 u99 99),Z1529,Z1529⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u72 Z331 72),Z4136,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1012 u52 52),Z5419,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7118,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2956 57)⟩,⟨⟨Z509,Z4424,Z509,Z509⟩,⟨(R Z1198 u85 85),(R (R Z6018 u54 54) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2000 101),(R Z7362 u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u111 Z3257 111)⟩,⟨⟨Z687,Z4924,Z687,Z687⟩,⟨(R u91 Z1380 91),Z6538,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,(R (R Z7709 u54 54) u118 118),Z2345,Z2345⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z878 u85 85),(R Z5158 u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1549,(R Z6923 u99 99),Z1549,Z1549⟩,Z2850⟩,⟨⟨(R u72 Z392 72),Z4182,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u116 Z1035 116),(R Z5474 u112 112),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u36 Z1771 36),(R Z7179 u99 99),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z576,(R Z4504 u124 124),Z576,Z576⟩,⟨(R Z1226 u8 8),Z6146,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2136,Z7434,Z2136,Z2136⟩,Z3337⟩,⟨⟨Z710,Z4966,Z710,Z710⟩,⟨(R u27 Z1399 27),(R (R (R Z6592 u54 54) u99 99) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u111 Z2431 111) u112 112),(R (R (R Z7784 u54 54) u99 99) u118 118),(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z922,(R Z5190 u124 124),Z922,Z922⟩,⟨(R u91 Z1590 91),Z6976,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u128 Z2894 128)⟩,⟨⟨(R u65 Z434 65),Z4264,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1103 21),(R Z5570 u112 112),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1890 101),Z7251,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 Z610 108),(R Z4612 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6224 u54 54) u118 118),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2162,(R (R Z7486 u54 54) u118 118),Z2162,Z2162⟩,Z3388⟩,⟨⟨(R Z746 u47 47),Z5073,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u21 Z1467 21),Z6753,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2537,Z3616⟩⟩,⟨⟨⟨Z247,Z4072,Z247,Z247⟩,⟨(R u91 Z964 91),(R (R Z5295 u112 112) u124 124),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1632 u64 64),Z7025,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z481 u2 2),(R Z4344 u112 112),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u21 Z1151 21),(R Z5841 u112 112),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1936 101),Z7305,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u128 Z3200 128)⟩,⟨⟨Z671,Z4692,Z671,Z671⟩,⟨Z1352,(R (R Z6340 u54 54) u118 118),Z1352,Z1352⟩,⟨(R u37 Z2294 37),(R (R Z7649 u54 54) u118 118),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3447⟩,⟨⟨Z777,(R Z5095 u112 112),Z777,Z777⟩,⟨Z1507,(R (R Z6836 u54 54) u118 118),Z1507,Z1507⟩,(R u116 Z2624 116),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u72 Z811 72),Z5125,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1536,Z6901,Z1536,Z1536⟩,Z2810⟩,⟨⟨(R u72 Z380 72),Z4148,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1018,(R Z5428 u124 124),Z1018,Z1018⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7135,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u27 Z518 27),Z4448,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1202,Z6064,Z1202,Z1202⟩,⟨(R u36 Z2028 36),Z7371,(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R u128 Z3305 128)⟩,⟨⟨Z691,Z4933,Z691,Z691⟩,⟨(R u91 Z1385 91),(R (R Z6558 u54 54) u118 118),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2354 u38 38),(R Z7735 u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z894,Z5163,Z894,Z894⟩,⟨(R u27 Z1558 27),Z6930,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2857⟩,⟨⟨(R u72 Z396 72),Z4204,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u21 Z1057 21),(R Z5492 u112 112),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u36 Z1819 36),(R Z7193 u99 99),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z591 u44 44),Z4520,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u72 Z1233 72),Z6162,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2144 108),(R Z7444 u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3352⟩,⟨⟨Z715,Z4987,Z715,Z715⟩,⟨(R u27 Z1403 27),(R (R Z6618 u54 54) u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2450,(R (R Z7815 u54 54) u118 118),Z2450,Z2450⟩,Z3574⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3881,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z929,(R Z5205 u124 124),Z929,Z929⟩,⟨(R u91 Z1597 91),(R (R Z6989 u54 54) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u65 Z450 65),(R Z4288 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1112,Z5596,Z1112,Z1112⟩,⟨(R u101 Z1894 101),(R (R (R Z7262 u54 54) u99 99) u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z3155⟩,⟨⟨Z621,(R Z4640 u124 124),Z621,Z621⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6262,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u111 (R u108 Z2197 108) 111),(R (R Z7509 u54 54) u118 118),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3415⟩,⟨⟨(R u111 Z754 111),Z5079,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R Z1494 u85 85),Z6782,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R Z2563 u52 52) u54 54),Z3632⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R Z4096 u112 112),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u91 Z973 91),(R Z5320 u112 112),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1641 128),Z7051,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u121 Z2944 121)⟩,⟨⟨Z488,(R Z4360 u124 124),Z488,Z488⟩,⟨(R u21 Z1161 21),Z5966,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1958,Z7333,Z1958,Z1958⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z675,(R Z4712 u124 124),Z675,Z675⟩,⟨Z1356,Z6378,Z1356,Z1356⟩,⟨(R u101 Z2310 101),(R (R (R Z7657 u54 54) u99 99) u118 118),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3465⟩,⟨⟨Z783,Z5100,Z783,Z783⟩,⟨Z1511,(R (R Z6845 u54 54) u118 118),Z1511,Z1511⟩,(R u116 Z2677 116),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3739,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z793,Z5106,Z793,Z793⟩,⟨Z1518,Z6857,Z1518,Z1518⟩,(R u116 (R Z2696 u100 100) 116)⟩,⟨⟨Z300,Z4120,Z300,Z300⟩,⟨Z985,(R Z5370 u124 124),Z985,Z985⟩,⟨(R u128 Z1647 128),(R Z7073 u99 99),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u57 Z2949 57)⟩,⟨⟨Z499,Z4376,Z499,Z499⟩,⟨Z1183,Z5992,Z1183,Z1183⟩,⟨(R u37 Z1971 37),Z7343,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨Z680,Z4904,Z680,Z680⟩,⟨(R u27 Z1365 27),Z6496,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2320 101),(R (R Z7685 u54 54) u118 118),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z826 u112 112),Z5134,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1541,Z6909,Z1541,Z1541⟩,Z2825⟩,⟨⟨(R u72 Z385 72),(R Z4164 u112 112),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1027,Z5441,Z1027,Z1027⟩,⟨Z1755,Z7150,Z1755,Z1755⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z548 91),Z4472,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1212,Z6096,Z1212,Z1212⟩,⟨(R u121 Z2096 121),(R (R Z7395 u54 54) u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z702,(R Z4945 u112 112),Z702,Z702⟩,⟨(R u91 Z1392 91),(R Z6571 u99 99),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2378 u112 112),Z7746,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z906 u2 2),(R Z5176 u112 112),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u27 Z1570 27),Z6940,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨(R u72 Z401 72),Z4236,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5517,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z7207,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R u57 Z3118 57)⟩,⟨⟨Z602,(R Z4544 u124 124),Z602,Z602⟩,⟨(R u72 Z1241 72),Z6196,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2154 108),(R Z7455 u99 99),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3376⟩,⟨⟨Z720,(R Z5051 u124 124),Z720,Z720⟩,⟨(R u91 Z1425 91),(R (R Z6662 u54 54) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2461 u44 44) u64 64),Z3598⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4050,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z934,(R Z5244 u124 124),Z934,Z934⟩,⟨Z1617,(R Z7003 u99 99),Z1617,Z1617⟩,(R u57 Z2929 57)⟩,⟨⟨Z465,Z4312,Z465,Z465⟩,⟨(R Z1142 u85 85),(R Z5656 u112 112),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1901 101),(R (R Z7290 u54 54) u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R Z643 u5 5),(R (R Z4664 u112 112) u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1329,Z6294,Z1329,Z1329⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R Z7543 u54 54) u118 118),(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,Z3434⟩,⟨⟨(R u111 Z763 111),Z5086,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R Z1499 u85 85),Z6798,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u116 Z2583 116),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z800,(R Z5112 u124 124),Z800,Z800⟩,⟨Z1526,Z6872,Z1526,Z1526⟩,Z2700⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4130,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1000,(R (R Z5400 u112 112) u124 124),Z1000,Z1000⟩,⟨(R u128 Z1652 128),(R (R Z7092 u54 54) u118 118),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u57 Z2953 57)⟩,⟨⟨Z506,Z4400,Z506,Z506⟩,⟨(R Z1195 u85 85),Z6000,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1988 101),Z7356,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨Z684,(R Z4914 u112 112),Z684,Z684⟩,⟨(R u27 Z1377 27),(R Z6534 u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2332,Z7695,Z2332,Z2332⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z5141 u112 112),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1545,Z6917,Z1545,Z1545⟩,Z2832⟩,⟨⟨(R u72 Z389 72),Z4176,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u116 Z1031 116),Z5452,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1761 u100 100),Z7173,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z560,Z4492,Z560,Z560⟩,⟨(R Z1222 u8 8),Z6114,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2117,Z7428,Z2117,Z2117⟩,Z3325⟩,⟨⟨Z706,(R Z4959 u112 112),Z706,Z706⟩,⟨(R u27 Z1396 27),(R (R (R Z6589 u54 54) u99 99) u118 118),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u111 Z2427 111),(R Z7770 u99 99),(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z914,Z5182,Z914,Z914⟩,⟨(R u91 Z1584 91),(R (R Z6956 u54 54) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2891 116)⟩,⟨⟨(R u72 Z405 72),Z4252,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u21 Z1098 21),Z5557,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1885 37),Z7242,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z607 108),Z4600,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u72 Z1247 72),Z6204,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2158 108),(R (R Z7465 u54 54) u118 118),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3384⟩,⟨⟨Z724,Z5062,Z724,Z724⟩,⟨Z1447,(R (R Z6728 u54 54) u118 118),Z1447,Z1447⟩,(R u121 Z2519 121),Z3613⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4063,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z945 27),(R Z5265 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1629 u64 64),(R (R Z7013 u54 54) u118 118),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u121 Z2933 121)⟩,⟨⟨Z475,Z4328,Z475,Z475⟩,⟨(R Z1147 u118 118),(R Z5737 u112 112),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1932 101),Z7299,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z3194⟩,⟨⟨Z668,Z4680,Z668,Z668⟩,⟨Z1347,Z6320,Z1347,Z1347⟩,⟨(R u37 Z2281 37),(R (R Z7640 u54 54) u118 118),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3443⟩,⟨⟨(R u111 Z768 111),Z5090,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1504,(R (R Z6826 u54 54) u118 118),Z1504,Z1504⟩,(R Z2616 u52 52),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z806,Z5116,Z806,Z806⟩,⟨Z1532,Z6895,Z1532,Z1532⟩,(R u101 Z2738 101)⟩,⟨⟨(R u72 Z332 72),Z4140,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1013 u52 52),Z5420,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7125 u54 54) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z510,Z4428,Z510,Z510⟩,⟨Z1199,(R (R Z6020 u54 54) u118 118),Z1199,Z1199⟩,⟨Z2011,(R Z7364 u99 99),Z2011,Z2011⟩,(R u128 Z3292 128)⟩,⟨⟨Z688,Z4926,Z688,Z688⟩,⟨(R u91 Z1381 91),Z6540,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,(R (R Z7720 u54 54) u118 118),Z2348,Z2348⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,Z5159,Z883,Z883⟩,⟨Z1551,Z6924,Z1551,Z1551⟩,Z2853⟩,⟨⟨(R u72 Z393 72),Z4184,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1036,Z5479,Z1036,Z1036⟩,⟨(R u36 Z1773 36),Z7180,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z587 u44 44),Z4506,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1227 u8 8),(R (R Z6158 u54 54) u118 118),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2137,(R Z7435 u99 99),Z2137,Z2137⟩,Z3339⟩,⟨⟨Z712,Z4975,Z712,Z712⟩,⟨(R u27 Z1400 27),Z6606,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u111 Z2432 111) u112 112),(R Z7785 u99 99),(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z924,(R Z5191 u124 124),Z924,Z924⟩,⟨(R u91 Z1591 91),(R (R Z6979 u54 54) u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2895⟩,⟨⟨(R u65 Z437 65),Z4268,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1106,(R Z5581 u124 124),Z1106,Z1106⟩,⟨(R u101 Z1891 101),(R (R Z7254 u54 54) u118 118),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z611 108),Z4616,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6234,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2168,Z7502,Z2168,Z2168⟩,Z3390⟩,⟨⟨(R Z748 u47 47),Z5074,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1470,Z6758,Z1470,Z1470⟩,Z2541,Z3618⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z4076,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u91 Z967 91),(R Z5300 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1634,(R (R Z7034 u54 54) u118 118),Z1634,Z1634⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z484 u2 2),Z4348,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u21 Z1152 21),(R (R Z5844 u112 112) u124 124),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1938 101),Z7310,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z3203⟩,⟨⟨Z672,(R Z4700 u124 124),Z672,Z672⟩,⟨Z1353,(R Z6366 u99 99),Z1353,Z1353⟩,⟨(R Z2299 u47 47),Z7650,(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3449⟩,⟨⟨Z778,Z5096,Z778,Z778⟩,⟨Z1508,(R Z6839 u99 99),Z1508,Z1508⟩,(R u116 Z2627 116),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u72 Z814 72),Z5127,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1537,Z6902,Z1537,Z1537⟩,Z2813⟩,⟨⟨(R u72 Z381 72),Z4154,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u116 Z1019 116),Z5431,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7137 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u27 Z524 27),Z4452,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1203,Z6072,Z1203,Z1203⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7374 u54 54) u118 118),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨Z698,(R Z4934 u124 124),Z698,Z698⟩,⟨(R u91 Z1387 91),(R (R Z6559 u54 54) u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),(R (R (R Z7738 u54 54) u99 99) u118 118),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3519⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨Z896,Z5164,Z896,Z896⟩,⟨(R u27 Z1559 27),Z6935,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2858⟩,⟨⟨(R u72 Z397 72),Z4212,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5493 u112 112),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u36 Z1822 36),Z7194,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u108 Z595 108),(R Z4528 u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u72 Z1235 72),Z6170,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2145 108),Z7447,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3353⟩,⟨⟨Z716,(R Z5005 u112 112),Z716,Z716⟩,⟨(R u27 Z1404 27),(R (R Z6619 u54 54) u118 118),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z7840 u54 54) u118 118),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3882,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z930,Z5208,Z930,Z930⟩,⟨(R u91 Z1598 91),Z6993,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2915 57)⟩,⟨⟨Z455,Z4292,Z455,Z455⟩,⟨Z1132,Z5602,Z1132,Z1132⟩,⟨(R u101 Z1895 101),(R Z7263 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z3158⟩,⟨⟨Z634,Z4644,Z634,Z634⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6264,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2200 108),(R (R Z7519 u54 54) u118 118),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3417⟩,⟨⟨(R u111 Z757 111),(R Z5081 u112 112),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R Z1495 u85 85),(R Z6784 u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u116 Z2570 116),Z3633⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4100,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z977 91),Z5323,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u128 Z1642 128),Z7058,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u121 Z2945 121)⟩,⟨⟨Z489,Z4362,Z489,Z489⟩,⟨(R u21 Z1164 21),Z5970,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1959 37),(R Z7334 u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z3233 u64 64)⟩,⟨⟨Z676,Z4716,Z676,Z676⟩,⟨Z1357,(R (R Z6390 u54 54) u118 118),Z1357,Z1357⟩,⟨(R u101 Z2311 101),Z7661,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3467⟩,⟨⟨Z784,Z5101,Z784,Z784⟩,⟨Z1512,Z6846,Z1512,Z1512⟩,(R u116 Z2680 116),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3742,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z796,(R Z5108 u112 112),Z796,Z796⟩,⟨Z1519,(R (R Z6860 u54 54) u118 118),Z1519,Z1519⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨⟨Z317,Z4122,Z317,Z317⟩,⟨Z989,(R Z5383 u112 112),Z989,Z989⟩,⟨(R u128 Z1648 128),Z7076,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u57 Z2950 57)⟩,⟨⟨Z500,Z4380,Z500,Z500⟩,⟨Z1184,(R Z5994 u99 99),Z1184,Z1184⟩,⟨(R u37 Z1974 37),(R Z7344 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u128 Z3241 128)⟩,⟨⟨Z681,Z4905,Z681,Z681⟩,⟨(R u27 Z1371 27),Z6510,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2322 101),(R Z7688 u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3820,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z830,(R Z5135 u124 124),Z830,Z830⟩,⟨Z1542,Z6911,Z1542,Z1542⟩,Z2829⟩,⟨⟨(R u72 Z386 72),Z4168,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u116 Z1028 116),Z5443,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1758,(R (R Z7160 u54 54) u118 118),Z1758,Z1758⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z554 91),Z4480,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1214,Z6102,Z1214,Z1214⟩,⟨(R u121 Z2100 121),(R (R Z7408 u54 54) u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3317⟩,⟨⟨Z703,Z4952,Z703,Z703⟩,⟨(R u91 Z1393 91),(R Z6572 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2379 u112 112),(R (R Z7756 u54 54) u118 118),(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z908 u2 2),(R Z5177 u112 112),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u27 Z1571 27),(R (R Z6943 u54 54) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u72 Z402 72),Z4240,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1095,Z5521,Z1095,Z1095⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z7212 u54 54) u118 118),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u108 Z604 108),Z4548,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u72 Z1243 72),(R Z6198 u99 99),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2155 108),(R (R (R Z7458 u54 54) u99 99) u118 118),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3378⟩,⟨⟨Z721,Z5057,Z721,Z721⟩,⟨(R u91 Z1426 91),(R (R Z6664 u54 54) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2490 57),Z3599⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4052,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z935,(R Z5251 u112 112),Z935,Z935⟩,⟨Z1620,(R (R (R Z7006 u54 54) u99 99) u118 118),Z1620,Z1620⟩,(R u121 Z2930 121)⟩,⟨⟨Z469,Z4320,Z469,Z469⟩,⟨(R (R Z1143 u85 85) u118 118),Z5661,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u101 Z1902 101),Z7296,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨Z647,(R Z4668 u112 112),Z647,Z647⟩,⟨Z1330,Z6312,Z1330,Z1330⟩,⟨(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),(R (R Z7554 u54 54) u118 118),(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2274 u100 100) 108) u112 112) u124 124)⟩,Z3437⟩,⟨⟨Z764,Z5087,Z764,Z764⟩,⟨Z1500,(R (R Z6803 u54 54) u118 118),Z1500,Z1500⟩,(R Z2592 u118 118),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z801 u8 8),Z5113,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1527,(R (R Z6881 u54 54) u118 118),Z1527,Z1527⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4132,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1001,(R Z5401 u112 112),Z1001,Z1001⟩,⟨Z1653,Z7108,Z1653,Z1653⟩,(R u57 Z2954 57)⟩,⟨⟨Z507,(R Z4412 u124 124),Z507,Z507⟩,⟨(R Z1196 u85 85),Z6006,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u111 (R u101 Z1998 101) 111),(R (R Z7359 u54 54) u118 118),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u111 Z3251 111)⟩,⟨⟨Z685,Z4917,Z685,Z685⟩,⟨(R u91 Z1378 91),(R Z6535 u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,(R Z7699 u99 99),Z2341,Z2341⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z859 65),Z5144,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1546,Z6920,Z1546,Z1546⟩,Z2839⟩,⟨⟨(R u72 Z390 72),(R Z4178 u124 124),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u116 Z1033 116),Z5460,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1762 u100 100),Z7177,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z565,Z4496,Z565,Z565⟩,⟨(R Z1224 u8 8),(R Z6134 u99 99),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2126,(R (R Z7431 u54 54) u118 118),Z2126,Z2126⟩,Z3326⟩,⟨⟨Z707,Z4962,Z707,Z707⟩,⟨(R u27 Z1397 27),(R (R (R Z6590 u54 54) u99 99) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R u111 Z2429 111) u112 112),(R (R (R Z7773 u54 54) u99 99) u118 118),(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z918,(R Z5187 u124 124),Z918,Z918⟩,⟨(R u91 Z1585 91),Z6971,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2892 116)⟩,⟨⟨Z406,Z4256,Z406,Z406⟩,⟨(R u21 Z1100 21),(R Z5568 u112 112),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7245 u54 54) u118 118),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z608,Z4604,Z608,Z608⟩,⟨Z1249,Z6210,Z1249,Z1249⟩,⟨(R u108 Z2159 108),(R (R Z7476 u54 54) u118 118),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3385⟩,⟨⟨Z726,(R Z5066 u112 112),Z726,Z726⟩,⟨(R u21 Z1455 21),(R (R Z6745 u54 54) u118 118),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u121 Z2523 121),Z3614⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4064,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z954 27),(R Z5292 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1630 u64 64),Z7014,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u121 Z2934 121)⟩,⟨⟨Z478,Z4336,Z478,Z478⟩,⟨Z1148,(R Z5796 u112 112),Z1148,Z1148⟩,⟨(R u101 Z1933 101),Z7301,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u128 Z3196 128)⟩,⟨⟨Z669,(R Z4684 u124 124),Z669,Z669⟩,⟨Z1350,Z6326,Z1350,Z1350⟩,⟨(R u37 Z2284 37),(R Z7643 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3445⟩,⟨⟨(R u111 Z770 111),Z5091,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1505,Z6827,Z1505,Z1505⟩,(R Z2618 u52 52),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u72 Z808 72),(R Z5120 u112 112),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1534,(R (R Z6898 u54 54) u118 118),Z1534,Z1534⟩,(R u101 Z2740 101)⟩,⟨⟨(R u72 Z334 72),Z4142,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1014 u52 52),(R Z5424 u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7128 u99 99),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z511,Z4436,Z511,Z511⟩,⟨(R Z1200 u85 85),Z6058,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u36 Z2016 36),(R (R (R Z7367 u54 54) u99 99) u118 118),(R u36 Z2016 36),(R u36 Z2016 36)⟩,(R u128 Z3294 128)⟩,⟨⟨Z689,(R Z4930 u112 112),Z689,Z689⟩,⟨(R u91 Z1383 91),Z6546,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2351 u38 38),(R (R Z7730 u54 54) u118 118),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z885,Z5161,Z885,Z885⟩,⟨Z1553,Z6926,Z1553,Z1553⟩,Z2855⟩,⟨⟨(R u72 Z394 72),Z4188,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u21 Z1044 21),(R Z5490 u112 112),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u36 Z1775 36),Z7182,(R u36 Z1775 36),(R u36 Z1775 36)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z588 u44 44),Z4508,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u72 Z1230 72),(R (R Z6159 u54 54) u118 118),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2139 u44 44),Z7438,(R Z2139 u44 44),(R Z2139 u44 44)⟩,Z3341⟩,⟨⟨Z713,(R Z4976 u124 124),Z713,Z713⟩,⟨(R u27 Z1401 27),Z6608,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u111 Z2433 111) u112 112),(R (R (R Z7794 u54 54) u99 99) u118 118),(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩,Z3570⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3879,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z925,Z5192,Z925,Z925⟩,⟨(R u91 Z1592 91),(R Z6983 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u65 Z441 65),Z4272,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1107,Z5587,Z1107,Z1107⟩,⟨(R u101 Z1892 101),(R Z7257 u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z612,Z4620,Z612,Z612⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6238,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,(R Z7503 u99 99),Z2170,Z2170⟩,Z3412⟩,⟨⟨(R Z749 u47 47),Z5076,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1476,(R (R Z6761 u54 54) u118 118),Z1476,Z1476⟩,Z2551,Z3619⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z4080,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u91 Z970 91),Z5313,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1635,(R Z7044 u99 99),Z1635,Z1635⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z485 u2 2),Z4352,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1154,(R (R Z5847 u112 112) u124 124),Z1154,Z1154⟩,⟨(R u101 Z1940 101),(R Z7311 u99 99),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z3209 u118 118)⟩,⟨⟨Z673,Z4704,Z673,Z673⟩,⟨Z1354,Z6370,Z1354,Z1354⟩,⟨(R u111 (R u101 Z2304 101) 111),(R Z7652 u99 99),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3460⟩,⟨⟨Z780,Z5098,Z780,Z780⟩,⟨Z1509,Z6840,Z1509,Z1509⟩,(R Z2646 u99 99),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z815,Z5129,Z815,Z815⟩,⟨Z1538,Z6906,Z1538,Z1538⟩,Z2815⟩,⟨⟨(R u72 Z382 72),Z4156,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u116 Z1022 116),Z5432,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1712,(R (R (R Z7142 u54 54) u99 99) u118 118),Z1712,Z1712⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z529 27),Z4456,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1206,(R (R Z6090 u54 54) u118 118),Z1206,Z1206⟩,⟨(R u72 Z2053 72),Z7375,(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z699,Z4935,Z699,Z699⟩,⟨(R u91 Z1388 91),(R (R Z6560 u54 54) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,(R Z7739 u99 99),Z2374,Z2374⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z898,(R Z5172 u112 112),Z898,Z898⟩,⟨(R u27 Z1560 27),Z6936,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2859⟩,⟨⟨(R u72 Z398 72),Z4220,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5503 u124 124),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u36 Z1825 36),Z7196,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z3111 57)⟩,⟨⟨Z596,Z4532,Z596,Z596⟩,⟨(R u72 Z1237 72),Z6174,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2147 108),(R (R Z7450 u54 54) u118 118),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3372⟩,⟨⟨Z717,(R Z5009 u124 124),Z717,Z717⟩,⟨(R u91 Z1421 91),(R (R Z6620 u54 54) u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2457 u44 44) u47 47),Z3578⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3883,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z931,(R Z5215 u112 112),Z931,Z931⟩,⟨Z1606,Z6995,Z1606,Z1606⟩,(R u57 Z2917 57)⟩,⟨⟨Z459,Z4300,Z459,Z459⟩,⟨Z1133,Z5606,Z1133,Z1133⟩,⟨(R u101 Z1897 101),Z7266,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R Z639 u5 5),(R Z4652 u112 112),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1307,Z6270,Z1307,Z1307⟩,⟨(R u111 (R u108 Z2203 108) 111),(R (R Z7528 u54 54) u118 118),(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3424⟩,⟨⟨(R u111 Z759 111),Z5082,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1496,Z6785,Z1496,Z1496⟩,(R u116 Z2571 116),Z3635⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4108,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u91 Z979 91),(R Z5324 u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1643,(R Z7059 u99 99),Z1643,Z1643⟩,Z2946⟩,⟨⟨Z496,Z4364,Z496,Z496⟩,⟨Z1173,Z5974,Z1173,Z1173⟩,⟨(R u37 Z1961 37),Z7337,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z677,(R Z4724 u124 124),Z677,Z677⟩,⟨Z1358,(R (R Z6392 u54 54) u118 118),Z1358,Z1358⟩,⟨(R u111 (R u101 Z2313 101) 111),(R (R Z7664 u54 54) u118 118),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3469⟩,⟨⟨Z787,Z5102,Z787,Z787⟩,⟨Z1513,(R Z6848 u99 99),Z1513,Z1513⟩,(R u116 Z2686 116),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3743,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z798 u8 8),Z5109,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1520,Z6861,Z1520,Z1520⟩,(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4126,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z990,Z5388,Z990,Z990⟩,⟨(R u128 Z1650 128),(R (R Z7079 u54 54) u118 118),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u57 Z2951 57)⟩,⟨⟨Z501,Z4388,Z501,Z501⟩,⟨Z1193,(R Z5996 u99 99),Z1193,Z1193⟩,⟨(R u111 (R u101 Z1986 101) 111),Z7347,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨Z682,Z4906,Z682,Z682⟩,⟨(R u27 Z1372 27),(R (R Z6522 u54 54) u118 118),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2329,Z7691,Z2329,Z2329⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5136,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1543,(R (R Z6914 u54 54) u118 118),Z1543,Z1543⟩,Z2830⟩,⟨⟨(R u72 Z387 72),Z4172,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1029,(R Z5447 u112 112),Z1029,Z1029⟩,⟨(R Z1759 u100 100),Z7161,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z557 91),Z4484,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1216,Z6106,Z1216,Z1216⟩,⟨(R u121 Z2106 121),Z7409,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3319⟩,⟨⟨Z704,Z4954,Z704,Z704⟩,⟨Z1394,(R Z6578 u99 99),Z1394,Z1394⟩,⟨Z2380,Z7757,Z2380,Z2380⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z911,(R Z5180 u124 124),Z911,Z911⟩,⟨(R u27 Z1572 27),Z6944,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨(R u72 Z403 72),(R Z4244 u124 124),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u21 Z1096 21),(R Z5539 u124 124),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1879 37),(R (R Z7235 u54 54) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z605,Z4552,Z605,Z605⟩,⟨(R u72 Z1244 72),(R Z6200 u99 99),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2156 108),(R Z7459 u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3380⟩,⟨⟨Z722,Z5058,Z722,Z722⟩,⟨(R u91 Z1428 91),(R (R Z6704 u54 54) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2511,Z3602⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4056,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z936,(R Z5255 u124 124),Z936,Z936⟩,⟨Z1623,(R Z7007 u99 99),Z1623,Z1623⟩,(R u121 Z2931 121)⟩,⟨⟨Z471,Z4322,Z471,Z471⟩,⟨(R (R Z1144 u85 85) u118 118),(R (R Z5690 u112 112) u124 124),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u101 Z1903 101),Z7297,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u128 Z3187 128)⟩,⟨⟨Z665,(R Z4672 u112 112),Z665,Z665⟩,⟨Z1344,(R Z6314 u99 99),Z1344,Z1344⟩,⟨(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),(R (R Z7564 u54 54) u118 118),(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2275 u100 100) 108) u112 112) u124 124)⟩,Z3439⟩,⟨⟨(R u111 Z765 111),Z5088,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1501,(R Z6820 u99 99),Z1501,Z1501⟩,Z2594,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z803 u8 8),Z5114,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1528,Z6886,Z1528,Z1528⟩,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z326 u5 5),Z4134,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1011 u52 52),Z5418,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1659,(R (R Z7115 u54 54) u118 118),Z1659,Z1659⟩,(R u57 Z2955 57)⟩,⟨⟨Z508,Z4416,Z508,Z508⟩,⟨(R Z1197 u85 85),Z6008,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u111 (R u101 Z1999 101) 111),Z7360,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,Z3252⟩,⟨⟨Z686,Z4921,Z686,Z686⟩,⟨(R u91 Z1379 91),(R Z6536 u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,(R (R (R Z7702 u54 54) u99 99) u118 118),Z2342,Z2342⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z866 65),Z5146,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1548,Z6921,Z1548,Z1548⟩,Z2841⟩,⟨⟨(R u72 Z391 72),(R Z4180 u124 124),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u116 Z1034 116),Z5462,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1763,Z7178,Z1763,Z1763⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z570,Z4500,Z570,Z570⟩,⟨(R Z1225 u8 8),(R Z6136 u99 99),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2135,Z7432,Z2135,Z2135⟩,Z3327⟩,⟨⟨Z709,(R Z4963 u124 124),Z709,Z709⟩,⟨(R u27 Z1398 27),(R (R (R Z6591 u54 54) u99 99) u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u111 Z2430 111) u112 112),(R Z7774 u99 99),(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z5189,Z920,Z920⟩,⟨(R u91 Z1586 91),Z6974,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u128 Z2893 128)⟩,⟨⟨(R u1 Z411 1),Z4260,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1101 21),(R (R Z5569 u112 112) u124 124),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1889 101),Z7249,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z609 108),Z4608,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6222 u54 54) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2161,Z7477,Z2161,Z2161⟩,Z3386⟩,⟨⟨Z745,Z5069,Z745,Z745⟩,⟨(R u21 Z1461 21),Z6749,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u121 Z2529 121),Z3615⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4068,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z956 27),(R Z5294 u112 112),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R Z1631 u64 64),(R (R Z7024 u54 54) u118 118),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z480 u2 2),Z4340,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u21 Z1149 21),Z5805,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1935 101),(R (R Z7304 u54 54) u118 118),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u128 Z3197 128)⟩,⟨⟨Z670,Z4688,Z670,Z670⟩,⟨Z1351,(R (R Z6338 u54 54) u118 118),Z1351,Z1351⟩,⟨(R u37 Z2285 37),Z7646,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3446⟩,⟨⟨Z771,Z5093,Z771,Z771⟩,⟨Z1506,Z6829,Z1506,Z1506⟩,(R u116 Z2621 116),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z809,Z5123,Z809,Z809⟩,⟨Z1535,Z6899,Z1535,Z1535⟩,Z2806⟩,⟨⟨Z352,Z4144,Z352,Z352⟩,⟨Z1016,Z5427,Z1016,Z1016⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7134 u54 54) u118 118),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z512,(R Z4444 u112 112),Z512,Z512⟩,⟨Z1201,Z6062,Z1201,Z1201⟩,⟨Z2019,(R Z7368 u99 99),Z2019,Z2019⟩,(R u128 Z3299 128)⟩,⟨⟨Z690,Z4931,Z690,Z690⟩,⟨(R u91 Z1384 91),(R (R Z6557 u54 54) u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2353 u38 38),(R Z7733 u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z892,(R Z5162 u124 124),Z892,Z892⟩,⟨(R u27 Z1554 27),(R (R Z6929 u54 54) u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2856⟩,⟨⟨(R u72 Z395 72),Z4200,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u21 Z1051 21),(R (R Z5491 u112 112) u124 124),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1791,Z7192,Z1791,Z1791⟩,Z3105⟩,⟨⟨(R Z590 u44 44),Z4512,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1232,(R (R Z6160 u54 54) u118 118),Z1232,Z1232⟩,⟨(R Z2143 u44 44),(R (R Z7441 u54 54) u118 118),(R Z2143 u44 44),(R Z2143 u44 44)⟩,Z3351⟩,⟨⟨Z714,(R Z4984 u112 112),Z714,Z714⟩,⟨(R u27 Z1402 27),(R (R Z6617 u54 54) u118 118),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u111 Z2434 111),(R (R Z7805 u54 54) u118 118),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z927,(R Z5201 u112 112),Z927,Z927⟩,⟨(R u91 Z1596 91),Z6986,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u65 Z443 65),Z4280,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1109,(R Z5591 u112 112),Z1109,Z1109⟩,⟨(R u101 Z1893 101),(R Z7259 u99 99),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z618,(R Z4624 u112 112),Z618,Z618⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6258 u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2194 u44 44),Z7504,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3413⟩,⟨⟨Z753,Z5077,Z753,Z753⟩,⟨Z1483,(R (R Z6776 u54 54) u118 118),Z1483,Z1483⟩,Z2561,Z3620⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4088,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z5316,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1636 128),(R (R Z7050 u54 54) u118 118),(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u121 Z2943 121)⟩,⟨⟨Z486,Z4356,Z486,Z486⟩,⟨Z1158,Z5962,Z1158,Z1158⟩,⟨(R Z1957 u118 118),Z7332,(R Z1957 u118 118),(R Z1957 u118 118)⟩,Z3211⟩,⟨⟨Z674,(R Z4710 u124 124),Z674,Z674⟩,⟨Z1355,Z6372,Z1355,Z1355⟩,⟨(R u101 Z2307 101),(R Z7654 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3463⟩,⟨⟨Z781,(R Z5099 u124 124),Z781,Z781⟩,⟨Z1510,Z6842,Z1510,Z1510⟩,(R u116 Z2674 116),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u72 Z817 72),(R Z5131 u112 112),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1539,Z6907,Z1539,Z1539⟩,Z2816⟩,⟨⟨(R u72 Z383 72),Z4160,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u116 Z1025 116),(R Z5436 u112 112),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u36 Z1726 36),(R Z7143 u99 99),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2998 u124 124)⟩,⟨⟨Z534,(R Z4460 u124 124),Z534,Z534⟩,⟨Z1208,(R (R Z6092 u54 54) u118 118),Z1208,Z1208⟩,⟨(R (R Z2058 u100 100) u112 112),(R (R Z7385 u54 54) u118 118),(R (R Z2058 u100 100) u112 112),(R (R Z2058 u100 100) u112 112)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z700,Z4937,Z700,Z700⟩,⟨(R u91 Z1389 91),(R Z6569 u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2376 u112 112),Z7742,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z901,(R Z5174 u112 112),Z901,Z901⟩,⟨(R u27 Z1565 27),(R Z6937 u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2869⟩,⟨⟨(R u72 Z399 72),(R Z4228 u112 112),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5510,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u36 Z1831 36),(R (R Z7199 u54 54) u118 118),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z598 108),Z4536,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1238,Z6178,Z1238,Z1238⟩,⟨Z2150,Z7451,Z2150,Z2150⟩,Z3373⟩,⟨⟨Z718,(R Z5038 u112 112),Z718,Z718⟩,⟨(R u91 Z1422 91),Z6622,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3579⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3884,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z932,(R Z5219 u124 124),Z932,Z932⟩,⟨Z1608,(R (R Z6998 u54 54) u118 118),Z1608,Z1608⟩,(R u57 Z2923 57)⟩,⟨⟨Z462,(R Z4304 u124 124),Z462,Z462⟩,⟨Z1135,(R Z5634 u112 112),Z1135,Z1135⟩,⟨(R u101 Z1898 101),(R (R Z7269 u54 54) u118 118),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R Z640 u5 5),(R Z4656 u112 112),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1324,(R (R Z6282 u54 54) u118 118),Z1324,Z1324⟩,⟨(R u108 Z2253 108),(R (R (R Z7536 u54 54) u99 99) u118 118),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3427⟩,⟨⟨(R u111 Z760 111),Z5084,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R Z1497 u85 85),(R (R Z6790 u54 54) u118 118),(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u116 Z2581 116),Z3637⟩⟩,⟨⟨⟨Z293,(R Z4112 u124 124),Z293,Z293⟩,⟨(R u91 Z980 91),(R Z5333 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1644,(R (R Z7065 u54 54) u118 118),Z1644,Z1644⟩,(R u57 Z2947 57)⟩,⟨⟨Z497,Z4368,Z497,Z497⟩,⟨Z1180,Z5986,Z1180,Z1180⟩,⟨(R u37 Z1962 37),(R (R Z7340 u54 54) u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z678,(R Z4728 u124 124),Z678,Z678⟩,⟨(R u27 Z1363 27),(R (R Z6482 u54 54) u118 118),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u111 (R u101 Z2316 101) 111),(R (R Z7675 u54 54) u118 118),(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3470⟩,⟨⟨Z789,Z5103,Z789,Z789⟩,⟨Z1515,(R (R (R Z6853 u54 54) u99 99) u118 118),Z1515,Z1515⟩,(R (R u116 (R Z2694 u100 100) 116) u124 124),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26364 ok26364)
