import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s27208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353990381668) (lf 57349) (lf 57349)) (node (lf 828759099802173576) (lf 7084261378811794538524) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8043744303020015894674) (lf 129749620490291) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040055) (lf 999895880608284720) (lf 2040055) (lf 2040055))) (node (node (lf 110512261177481) (lf 878297596391964716) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751766673) (lf 9297996775047603634216) (lf 106114751766673) (lf 106114751766673)) (node (lf 16846151899) (lf 999873890375827464) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841377) (lf 1153052355081388112) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 14429642887) (lf 139651399532611) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 9298185950421209350228) (lf 16711622809) (lf 16711622809)) (node (lf 6778560549) (lf 1071933684510752780) (lf 6778560549) (lf 6778560549)) (lf 3195163)) (node (node (lf 6510092313) (lf 109961767157790) (lf 6510092313) (lf 6510092313)) (node (lf 1630403) (lf 135805658841102) (lf 1630403) (lf 1630403)) (node (lf 8523735087) (lf 8781388854094412939290) (lf 8523735087) (lf 8523735087)) (lf 3178845))) (node (node (node (lf 1138823) (lf 1008889888743620632) (lf 1138823) (lf 1138823)) (node (lf 7315234853) (lf 7822194192156302082076) (lf 7315234853) (lf 7315234853)) (node (lf 52232641470535) (lf 1071986461069115443) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980599003) (lf 8781641067768174051376) (lf 16980599003) (lf 16980599003))) (node (node (lf 6346382602072256233604) (lf 1144021519413788718) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387172460663054386) (lf 9150620980841263448104) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 9298167940976811344028) (lf 891789696731037708) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926620958785)) (node (node (lf 10404224882845128286226) (lf 1117010364661170262) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953493677) (lf 98415418048520) (lf 12953493677) (lf 12953493677)) (node (lf 131407143297191) (lf 1062934181702746126) (lf 131407143297191) (lf 131407143297191)) (lf 3326251)) (node (node (lf 88255274414894044026257412) (lf 109962706681900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486430125394151096454) (lf 98417297195044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1056877) (lf 8781541976481743814682) (lf 1056877) (lf 1056877)) (lf 3506547))) (node (node (node (lf 4630618117) (lf 1026906486276390940) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 1144024266984898588) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711868629) (lf 74772159512584) (lf 16711868629) (lf 16711868629)) (node (lf 139105067180253) (lf 129749620490308) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1204243) (lf 1116994971498381370) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 1144024268192858158) (lf 1515671) (lf 1515671)) (node (lf 8265145767599913156766) (lf 738667309266403340) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1157564758855778496)) (node (node (lf 1286299) (lf 1117018065000661092) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 135799081385996) (lf 4362592287) (lf 4362592287)) (node (lf 1925227) (lf 1153018270220419086) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 8412526040113757855876) (lf 1116998270368809024) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925327) (lf 1153019922709741616) (lf 1925327) (lf 1925327)) (node (lf 2056439) (lf 792723699739787300) (lf 2056439) (lf 2056439)) (lf 3539325))) (node (node (node (lf 13355786375) (lf 878296496611885096) (lf 13355786375) (lf 13355786375)) (node (lf 130854635823270) (lf 1144024267119116318) (lf 130854635823270) (lf 130854635823270)) (node (lf 16711950489) (lf 8191147077034557440008) (lf 16711950489) (lf 16711950489)) (node (lf 115457138711704186634747966) (lf 1153030364848586822) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 954848893111255172) (lf 1135012668542779456) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639541) (lf 1008922878186094676) (lf 8120639541) (lf 8120639541)) (node (lf 17248821471) (lf 891789696731480076) (lf 17248821471) (lf 17248821471)) (lf 3195149)) (node (node (lf 122608365592731) (lf 756690508969213980) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 1153019920293822476) (lf 17114325151) (lf 17114325151)) (node (lf 8389500973) (lf 129749620490254) (lf 8389500973) (lf 8389500973)) (lf 3195211)) (node (node (lf 2751782921) (lf 1035951069262037088) (lf 2751782921) (lf 2751782921)) (node (lf 5436465167) (lf 140749501890628) (lf 5436465167) (lf 5436465167)) (node (lf 7852564533) (lf 990882084149657636) (lf 7852564533) (lf 7852564533)) (lf 107213927612460)))) (node (node (node (node (lf 155655) (lf 136352529252472) (lf 155655) (lf 155655)) (node (lf 7181033517) (lf 9150296715071022415900) (lf 7181033517) (lf 7181033517)) (node (lf 12544308438262509879364) (lf 130849266335795) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259515448) (lf 891809488611885104) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7379454313395251101828) (lf 1008900883859898412) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 864788446912544912) (lf 1117002670025932840) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956933029675162) (lf 8191345235418162102280) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70927023808577) (lf 8781713149551467921500) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 3825410057) (lf 1008922877850550356) (lf 3825410057) (lf 3825410057)) (node (lf 8254873627) (lf 9372081013107238862932) (lf 8254873627) (lf 8254873627)) (node (lf 134156258156770) (lf 8781641047976964751372) (lf 134156258156770) (lf 134156258156770)) (lf 3178785)) (node (node (lf 1335331) (lf 1116979578671136798) (lf 1335331) (lf 1335331)) (node (lf 1459212463387459588) (lf 891811142845382682) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1076488969238724782) (lf 8117360110635189665818) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3342685))) (node (node (node (lf 1204363) (lf 1116976279800709144) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 9150359765465805717532) (lf 59926672416781) (lf 59926672416781)) (node (lf 14967038163) (lf 6051162634893771505672) (lf 14967038163) (lf 14967038163)) (node (lf 16846119099) (lf 9445732861622180626480) (lf 16846119099) (lf 16846119099))) (node (node (lf 1215997190170861574) (lf 954870335466537012) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1515701) (lf 1144024268058640428) (lf 1515701) (lf 1515701)) (node (lf 1826911) (lf 1062926485121253388) (lf 1826911) (lf 1826911)) (lf 141304359002305)) (node (node (lf 10404369013426501148690) (lf 1144031962425442390) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16980123821) (lf 74774777298952) (lf 16980123821) (lf 16980123821)) (node (lf 1108016365720617126) (lf 90165322481678) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391797)) (node (node (lf 125906229436579) (lf 1026915282704957484) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490503816) (lf 1112518861339328548) (lf 13490503816) (lf 13490503816)) (node (lf 8657936433) (lf 1071941381092147226) (lf 8657936433) (lf 8657936433)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 774706006654812190) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 8412724189696705167388) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101255833) (lf 693629114774667272) (lf 15101255833) (lf 15101255833)) (node (lf 141304224719069) (lf 1062970465587003460) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1728659) (lf 109964048818240) (lf 1728659) (lf 1728659)) (node (lf 1466519) (lf 9372080992216517935150) (lf 1466519) (lf 1466519)) (node (lf 53332690051153) (lf 8191093036038052151308) (lf 53332690051153) (lf 53332690051153)) (lf 3227907)) (node (node (lf 1286285) (lf 1117019164512288870) (lf 1286285) (lf 1286285)) (node (lf 4228243487) (lf 98415686483980) (lf 4228243487) (lf 4228243487)) (node (lf 876643) (lf 122052099473422) (lf 876643) (lf 876643)) (lf 3547567)) (node (node (lf 6912598055) (lf 123158725263456) (lf 6912598055) (lf 6912598055)) (node (lf 1925339) (lf 108863664209988) (lf 1925339) (lf 1925339)) (node (lf 1859795) (lf 8781442902787499622436) (lf 1859795) (lf 1859795)) (lf 3441023))) (node (node (node (lf 1122313) (lf 109962438205480) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 9372080983420424912926) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867253129368) (lf 891787497708224520) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304358985951) (lf 9445732873716808532038) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 954862087519273092) (lf 117661167542358) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 3825541145) (lf 1035951073020133472) (lf 3825541145) (lf 3825541145)) (node (lf 15504023779) (lf 1062926485121695756) (lf 15504023779) (lf 15504023779)) (lf 3326221)) (node (node (lf 122058542669978) (lf 109961632940060) (lf 122058542669978) (lf 122058542669978)) (node (lf 11806492703664705568816) (lf 135800692178958) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 139104127590605) (lf 1062970465587003406) (lf 139104127590605) (lf 139104127590605)) (lf 3342667)) (node (node (lf 3288670217) (lf 1117018061578109028) (lf 3288670217) (lf 3288670217)) (node (lf 7449862223) (lf 990900781685899334) (lf 7449862223) (lf 7449862223)) (node (lf 16712114389) (lf 1153011673150914596) (lf 16712114389) (lf 16712114389)) (lf 107214464483380)))) (node (node (node (node (lf 548883) (lf 139651064135806) (lf 548883) (lf 548883)) (node (lf 1342130966965370924) (lf 6420223628153316507676) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14832804051) (lf 140749501890640) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410315284664) (lf 9445624775231123537968) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1155211) (lf 1116999921515298860) (lf 1155211) (lf 1155211)) (node (lf 417827) (lf 8486457129393218813992) (lf 417827) (lf 417827)) (node (lf 68725987057693) (lf 8707863076682223829000) (lf 68725987057693) (lf 68725987057693)) (lf 8658067577)) (node (node (lf 12416393353) (lf 1117009265149542484) (lf 12416393353) (lf 12416393353)) (node (lf 16845856923) (lf 9150621013826612281444) (lf 16845856923) (lf 16845856923)) (node (lf 134156258156708) (lf 9445732841830971326476) (lf 134156258156708) (lf 134156258156708)) (lf 3195173)) (node (node (lf 15235080355) (lf 783718703803252776) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511682) (lf 1062947928685772826) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 909421) (lf 9445525683944693301274) (lf 909421) (lf 909421)) (lf 3318163))) (node (node (node (lf 1597587) (lf 711654512359882780) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 9297942725255005323292) (lf 130304007577765) (lf 130304007577765)) (node (lf 14967038103) (lf 630578719991365640) (lf 14967038103) (lf 14967038103)) (node (lf 14020102025499227619436) (lf 108857020432452) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 9961593105864873598982) (lf 1116991672963498036) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 2007221) (lf 9298113870836938735660) (lf 2007221) (lf 2007221)) (node (lf 69825364418591) (lf 6493947545257412608012) (lf 69825364418591) (lf 69825364418591)) (lf 141304224751841)) (node (node (lf 8043618171440365453450) (lf 1117015865977405536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980025501) (lf 1062947927477813256) (lf 16980025501) (lf 16980025501)) (node (lf 6913040425) (lf 1071946878649925646) (lf 6913040425) (lf 6913040425)) (lf 3359031)) (node (node (lf 125905424130181) (lf 864790094165835828) (lf 125905424130181) (lf 125905424130181)) (node (lf 1486246157188972610) (lf 891811144321777712) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 663601) (lf 8781641055673546145818) (lf 663601) (lf 663601)) (lf 3539321))) (node (node (node (lf 1105927) (lf 109964250300446) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 9298275991627431346204) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101239497) (lf 738665110243147784) (lf 15101239497) (lf 15101239497)) (node (lf 17249050845) (lf 1071978764487606340) (lf 17249050845) (lf 17249050845))) (node (node (lf 12147990675) (lf 963877535526600768) (lf 12147990675) (lf 12147990675)) (node (lf 1368215) (lf 9298113878533520130106) (lf 1368215) (lf 1368215)) (node (lf 6510338129) (lf 792710504794947596) (lf 6510338129) (lf 6510338129)) (lf 3514795)) (node (node (lf 1302559) (lf 1135043458626453624) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 135799081926668) (lf 12953575599) (lf 12953575599)) (node (lf 16846266603) (lf 108857020432398) (lf 16846266603) (lf 16846266603)) (lf 3260741)) (node (node (lf 15503532199) (lf 138551888052348) (lf 15503532199) (lf 15503532199)) (node (lf 15906611405) (lf 120952453627955) (lf 15906611405) (lf 15906611405)) (node (lf 2007157) (lf 990882084149559332) (lf 2007157) (lf 2007157)) (lf 85771571781660))) (node (node (node (lf 1188972293469052934) (lf 1026913083346157608) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288703017) (lf 8486276985408123666472) (lf 3288703017) (lf 3288703017)) (node (lf 8255152219) (lf 1062924286098440200) (lf 8255152219) (lf 8255152219)) (node (lf 140204578824383) (lf 1062970465587003472) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10268893331) (lf 125357748936804) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 1035953272043389028) (lf 12416622761) (lf 12416622761)) (node (lf 15772442787) (lf 8117459182130410602508) (lf 15772442787) (lf 15772442787)) (lf 3260687)) (node (node (lf 4362330141) (lf 1026906486611935260) (lf 4362330141) (lf 4362330141)) (node (lf 12953526449) (lf 16576446478) (lf 12953526449) (lf 12953526449)) (node (lf 1067481769849749676) (lf 1071978764487606286) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3342673)) (node (node (lf 101716705222821) (lf 1144050654458658936) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040714439) (lf 1062958375723958342) (lf 16040714439) (lf 16040714439)) (node (lf 16980549813) (lf 9445723847825856102436) (lf 16980549813) (lf 16980549813)) (lf 107215269789760)))) (node (node (node (node (lf 1138821) (lf 864774700667502616) (lf 1138821) (lf 1138821)) (node (lf 3288703013) (lf 8486258964412544385052) (lf 3288703013) (lf 3288703013)) (node (lf 1810645) (lf 1071977664975962163) (lf 1810645) (lf 1810645)) (node (lf 8389615675) (lf 1071953475720052784) (lf 8389615675) (lf 8389615675))) (node (node (lf 147337511018500) (lf 1026916381881040942) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466531) (lf 8486511172588747358248) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861148) (lf 9445795890026731372552) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658067521)) (node (node (lf 1269787) (lf 1008923973604081750) (lf 1269787) (lf 1269787)) (node (lf 12953542813) (lf 806221308240166920) (lf 12953542813) (lf 12953542813)) (node (lf 7449927751) (lf 792718200033984526) (lf 7449927751) (lf 7449927751)) (lf 3195179)) (node (node (lf 55528357437477) (lf 1026913083681701928) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023060679) (lf 806241101328810020) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056879) (lf 1071941381092048922) (lf 1056879) (lf 1056879)) (lf 3285391))) (node (node (node (lf 872488965) (lf 109961632899100) (lf 872488965) (lf 872488965)) (node (lf 11611185293) (lf 1008916278163537948) (lf 11611185293) (lf 11611185293)) (node (lf 122609976533143) (lf 8781280757807751200776) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020102025498824900700) (lf 1071965570347876420) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 96766755176584) (lf 109964250529850) (lf 96766755176584) (lf 96766755176584)) (node (lf 93696104730989123072213014) (lf 9150611975841031946284) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025162911) (lf 8707556834106585333772) (lf 123710025162911) (lf 123710025162911)) (lf 1157564759124410592)) (node (node (lf 6241361947) (lf 1144037463741677664) (lf 6241361947) (lf 6241361947)) (node (lf 1135009372759752860) (lf 1153057303420731400) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 991333) (lf 990888681219162126) (lf 991333) (lf 991333)) (lf 3359035)) (node (node (lf 8412526040113757855906) (lf 1116994971833925690) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925325) (lf 1062947930162167856) (lf 1925325) (lf 1925325)) (node (lf 2056437) (lf 8781713113267584204826) (lf 2056437) (lf 2056437)) (lf 3391869))) (node (node (node (lf 4764852231) (lf 1116979578335592478) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176731410598) (lf 900814494077648926) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295834777) (lf 792708305771692040) (lf 14295834777) (lf 14295834777)) (node (lf 16980484317) (lf 990900775847329862) (lf 16980484317) (lf 16980484317))) (node (node (lf 12147957893) (lf 1026927930309902400) (lf 12147957893) (lf 12147957893)) (node (lf 1515577) (lf 9150593972437638709312) (lf 1515577) (lf 1515577)) (node (lf 8657838173) (lf 8191147079233580695564) (lf 8657838173) (lf 8657838173)) (lf 3211529)) (node (node (lf 4228112399) (lf 1144052856904466556) (lf 4228112399) (lf 4228112399)) (node (lf 12819325087) (lf 1062947927746248716) (lf 12819325087) (lf 12819325087)) (node (lf 8389501035) (lf 1071965570347876366) (lf 8389501035) (lf 8389501035)) (lf 3211591)) (node (node (lf 15503581351) (lf 1135023663994601556) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 129754385449028) (lf 1695823) (lf 1695823)) (node (lf 8389566565) (lf 1153011673150816292) (lf 8389566565) (lf 8389566565)) (lf 107212988088350))) (node (node (node (lf 110512261111943) (lf 1116999921246863400) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751783081) (lf 9297942731852075089960) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832853203) (lf 8117459179931387346952) (lf 14832853203) (lf 14832853203)) (node (lf 9408965512754617893054) (lf 1071978764487606352) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546515) (lf 136352865214584) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 1144040762612105318) (lf 12953526425) (lf 12953526425)) (node (lf 7852630117) (lf 9445624755439914237964) (lf 7852630117) (lf 7852630117)) (lf 3522835)) (node (node (lf 6510092319) (lf 774706006990356510) (lf 6510092319) (lf 6510092319)) (node (lf 1153027620231119024) (lf 16576544782) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1957999) (lf 738675005847797786) (lf 1957999) (lf 1957999)) (lf 3490133)) (node (node (lf 6789194545579406164104) (lf 9150341748868272947224) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6107619411) (lf 1153057307581481030) (lf 6107619411) (lf 6107619411)) (node (lf 991351) (lf 9445804912619148918820) (lf 991351) (lf 991351)) (lf 116561319952468))))) (node (node (node (node (node (lf 155653) (lf 125357412974692) (lf 155653) (lf 155653)) (node (lf 828759099802157192) (lf 900806797361922076) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1744981) (lf 129754385449040) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 1062946276330995760) (lf 2089207) (lf 2089207))) (node (node (lf 110512261243017) (lf 878307491996762156) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751733905) (lf 1008916278968844328) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967070875) (lf 1062924286098538504) (lf 14967070875) (lf 14967070875)) (node (lf 70927023841345) (lf 8707863122861712195676) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 7895918115861830975622) (lf 139651400097918) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 9150621005030519259220) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162274341) (lf 1152998479011381260) (lf 59930162274341) (lf 59930162274341)) (lf 3244315)) (node (node (lf 1297089471254331416) (lf 963857191340261406) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1728707) (lf 806234503587856410) (lf 1728707) (lf 1728707)) (node (lf 140203773452463) (lf 9445471640749164757018) (lf 140203773452463) (lf 140203773452463)) (lf 3195229))) (node (node (node (lf 1204359) (lf 1008913529116033048) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 8264916049926136627228) (lf 7315234829) (lf 7315234829)) (node (lf 52232641372183) (lf 1153052355081388083) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980598971) (lf 9445723854422925869104) (lf 16980598971) (lf 16980598971))) (node (node (lf 7526974222789667537028) (lf 864790093830291508) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11363716797751741530148) (lf 9298194933431208296488) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9298167940976811278492) (lf 76971182768140) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8657838145)) (node (node (lf 10404368998033204142098) (lf 1117010368419266646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953493661) (lf 891811141637423112) (lf 12953493661) (lf 12953493661)) (node (lf 1108016365720846534) (lf 1071941381091704846) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440943)) (node (node (lf 88255274414894044227608580) (lf 954857688666898476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466154191170060422) (lf 135800692539428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893009) (lf 990876586591518746) (lf 893009) (lf 893009)) (lf 3539315))) (node (node (node (lf 4630814725) (lf 1116978478823964700) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 8412670146501176623132) (lf 1433647) (lf 1433647)) (node (lf 14430150809) (lf 990866690986328072) (lf 14430150809) (lf 14430150809)) (node (lf 16980599021) (lf 130849266335812) (lf 16980599021) (lf 16980599021))) (node (node (lf 10109185075051814371347) (lf 1116999922454822970) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 2023609) (lf 9150539919346505515054) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161129118) (lf 7305649320498383061004) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1157563659344150720)) (node (node (lf 14832345243) (lf 1135032459752079460) (lf 14832345243) (lf 14832345243)) (node (lf 8523358271) (lf 806229005090111500) (lf 8523358271) (lf 8523358271)) (node (lf 7449976939) (lf 108856349327374) (lf 7449976939) (lf 7449976939)) (lf 3408193)) (node (node (lf 1368103) (lf 1135012668878323776) (lf 1368103) (lf 1368103)) (node (lf 1695883) (lf 1153018270221000752) (lf 1695883) (lf 1695883)) (node (lf 2023651) (lf 8117360116132747804708) (lf 2023651) (lf 2023651)) (lf 3359103))) (node (node (node (lf 13355901063) (lf 783718703467708456) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 9150539910550412492830) (lf 1450033) (lf 1450033)) (node (lf 16711753881) (lf 8707655911099364409352) (lf 16711753881) (lf 16711753881)) (node (lf 115457138711704186634616894) (lf 8707854103567829532742) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 954862087519273106) (lf 1135014321366990912) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 4362543145) (lf 1135023667752697940) (lf 4362543145) (lf 4362543145)) (node (lf 17248821469) (lf 76971183210508) (lf 17248821469) (lf 17248821469)) (lf 3244301)) (node (node (lf 104464276209814) (lf 774704907478728732) (lf 104464276209814) (lf 104464276209814)) (node (lf 1581121) (lf 1153057303689166860) (lf 1581121) (lf 1581121)) (node (lf 68726792429613) (lf 130849266335758) (lf 68726792429613) (lf 68726792429613)) (lf 3244363)) (node (node (lf 26940786647049) (lf 1117015862554853472) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 140754065293380) (lf 6375989319) (lf 6375989319)) (node (lf 7852433461) (lf 999889283538616356) (lf 7852433461) (lf 7852433461)) (lf 95667176431662)))) (node (node (node (node (lf 286727) (lf 138548129915004) (lf 286727) (lf 286727)) (node (lf 7181131821) (lf 9297870667660967264284) (lf 7181131821) (lf 7181131821)) (node (lf 1531287651155091538) (lf 130853897093200) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 17249018101) (lf 8191246178216592326704) (lf 17249018101) (lf 17249018101))) (node (node (lf 7379454317793297612932) (lf 1026915282369413164) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 864788446778294416) (lf 1135017068535447592) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1810525) (lf 8707854069482969071624) (lf 1810525) (lf 1810525)) (node (lf 8658083937) (lf 9445795936206219739228) (lf 8658083937) (lf 8658083937))) (node (node (lf 1261038683667218440) (lf 1026937272601968724) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11585104751532957909018) (lf 9298185957018279116896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 129757741858980) (lf 9445723834631716569100) (lf 129757741858980) (lf 129757741858980)) (lf 3211553)) (node (node (lf 303139) (lf 1134993977180651550) (lf 303139) (lf 303139)) (node (lf 1459221259480481796) (lf 98416626106394) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1144045712696787118) (lf 8191147086930162090010) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3162463))) (node (node (node (lf 1335435) (lf 1116999920173121560) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 9297933718055750565916) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134471) (lf 6493884492663606050824) (lf 14430134471) (lf 14430134471)) (node (lf 9372081034554964132026) (lf 8781713125362212110384) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1216014782356905990) (lf 1008905281906409524) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12416622757) (lf 8265096202707324796972) (lf 12416622757) (lf 12416622757)) (node (lf 69825498701911) (lf 1071933684510212108) (lf 69825498701911) (lf 69825498701911)) (lf 141304358969569)) (node (node (lf 102815008792731) (lf 1026943869671735392) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980123805) (lf 135798813491208) (lf 16980123805) (lf 16980123805)) (node (lf 9076870067985174806694) (lf 990882084149297166) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565)) (node (node (lf 99517413531813) (lf 1116987275252531244) (lf 99517413531813) (lf 99517413531813)) (node (lf 745551) (lf 1071946878650048548) (lf 745551) (lf 745551)) (node (lf 7315529777) (lf 1153006175592775706) (lf 7315529777) (lf 7315529777)) (lf 3424633))) (node (node (node (lf 1155205) (lf 878296495940796446) (lf 1155205) (lf 1155205)) (node (lf 3154436111) (lf 9298185919634883772444) (lf 3154436111) (lf 3154436111)) (node (lf 16711868617) (lf 8117261021547782684680) (lf 16711868617) (lf 16711868617)) (node (lf 17249050869) (lf 1071977664975962180) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161207443) (lf 109964250579008) (lf 14161207443) (lf 14161207443)) (node (lf 1564839) (lf 1144024268595511348) (lf 1564839) (lf 1564839)) (node (lf 70925010329693) (lf 8707601870102859120652) (lf 70925010329693) (lf 70925010329693)) (lf 3252619)) (node (node (lf 14832345229) (lf 1135033563021803622) (lf 14832345229) (lf 14832345229)) (node (lf 8523341871) (lf 891811141905858572) (lf 8523341871) (lf 8523341871)) (node (lf 1007723) (lf 129749620391950) (lf 1007723) (lf 1007723)) (lf 3178821)) (node (node (lf 11342766243) (lf 125357748519012) (lf 11342766243) (lf 11342766243)) (node (lf 1794187) (lf 135802974158916) (lf 1794187) (lf 1794187)) (node (lf 1859763) (lf 9445525689442251440164) (lf 1859763) (lf 1859763)) (lf 3539327))) (node (node (node (lf 9740061028098481635332) (lf 109964250382376) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719401) (lf 7822194198753371848744) (lf 3288719401) (lf 3288719401)) (node (lf 1117015867118911640) (lf 74772159954952) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304358887647) (lf 9445795924111591833670) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2080579607) (lf 123158725222496) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 1117015866312949856) (lf 8120639529) (lf 8120639529)) (node (lf 15772459235) (lf 1071933684510654476) (lf 15772459235) (lf 15772459235)) (lf 3162383)) (node (node (lf 122058542669974) (lf 954848892573876252) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575601) (lf 98418102239246) (lf 12953575601) (lf 12953575601)) (node (lf 139104127590573) (lf 1071977664975962126) (lf 139104127590573) (lf 139104127590573)) (lf 3178833)) (node (node (lf 97318121824421) (lf 1135032460087623780) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989263) (lf 1112510067527876678) (lf 6375989263) (lf 6375989263)) (node (lf 16712114357) (lf 8191345250811324891172) (lf 16712114357) (lf 16712114357)) (lf 102264246198330)))) (node (node (node (node (lf 548899) (lf 711652313336627224) (lf 548899) (lf 548899)) (node (lf 1342130966965354530) (lf 6862945485923151052828) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1745107) (lf 140754065293392) (lf 1745107) (lf 1745107)) (node (lf 2056315) (lf 990888681219424304) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 1135001673426501676) (lf 1269899) (lf 1269899)) (node (lf 417811) (lf 9150539916047970631720) (lf 417811) (lf 417811)) (node (lf 68725718556701) (lf 8781650052977196253192) (lf 68725718556701) (lf 68725718556701)) (lf 70926889590881)) (node (node (lf 1253513) (lf 1117009268907638868) (lf 1253513) (lf 1253513)) (node (lf 1126004372998078618) (lf 9298276032309361573990) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 8781713105571002810380) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 1017911383462019235) (lf 864783497096069160) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027664488512300269574) (lf 1062934182441615386) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8657952877) (lf 84667764604954) (lf 8657952877) (lf 8657952877)) (lf 3342687))) (node (node (node (lf 1597603) (lf 878288799225069596) (lf 1597603) (lf 1597603)) (node (lf 11879686285) (lf 900822190524940316) (lf 11879686285) (lf 11879686285)) (node (lf 14430036119) (lf 8117197971152999383048) (lf 14430036119) (lf 14430036119)) (node (lf 14020102025499227619420) (lf 990900775847247940) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 97316510998665) (lf 1135006071473012788) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443154597) (lf 8412679162496524402732) (lf 16443154597) (lf 16443154597)) (node (lf 105784551419033653416149022) (lf 693631312992616460) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224751809)) (node (node (lf 8043618172539877081226) (lf 1135030260728823904) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16979959965) (lf 1112518859460280328) (lf 16979959965) (lf 16979959965)) (node (lf 991335) (lf 1153011673150554126) (lf 991335) (lf 991335)) (lf 3408183)) (node (node (lf 125906229502117) (lf 1008905282241953844) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695949) (lf 98418102501424) (lf 1695949) (lf 1695949)) (node (lf 1007733) (lf 9445723842328297963546) (lf 1007733) (lf 1007733)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 963857191004717086) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221927) (lf 9372062967922403770396) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711950549) (lf 738665111048454152) (lf 16711950549) (lf 16711950549)) (node (lf 139104664527069) (lf 1071986461069115460) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14295474323) (lf 1008911878976176192) (lf 14295474323) (lf 14295474323)) (node (lf 2023591) (lf 9298276008120105762874) (lf 2023591) (lf 2023591)) (node (lf 8657838175) (lf 7305703363693911605260) (lf 8657838175) (lf 8657838175)) (lf 3547567)) (node (node (lf 2080595983) (lf 1144050654123114616) (lf 2080595983) (lf 2080595983)) (node (lf 12953575583) (lf 990890333708189708) (lf 12953575583) (lf 12953575583)) (node (lf 16040943843) (lf 990900775847247886) (lf 16040943843) (lf 16040943843)) (lf 3293509)) (node (node (lf 11745419427) (lf 139651399680126) (lf 11745419427) (lf 11745419427)) (node (lf 14832738445) (lf 120958292295748) (lf 14832738445) (lf 14832738445)) (node (lf 8389599349) (lf 999889283538518052) (lf 8389599349) (lf 8389599349)) (lf 107212853870620))) (node (node (node (lf 1188972293469052932) (lf 1026927928699289640) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4362477613) (lf 7822203205952626606120) (lf 4362477613) (lf 4362477613)) (node (lf 6241869851) (lf 1071931485487398920) (lf 6241869851) (lf 6241869851)) (node (lf 140203773386943) (lf 1071977664975962192) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671562903) (lf 126457260105830) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 1117018065336205412) (lf 12416622745) (lf 12416622745)) (node (lf 8634112179769926238370) (lf 8191246158425383026700) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293455)) (node (node (lf 6509813789) (lf 1116978479159509020) (lf 6509813789) (lf 6509813789)) (node (lf 17248559289) (lf 108863664209934) (lf 17248559289) (lf 17248559289)) (node (lf 1135037413930401964) (lf 1071986461069115406) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3375445)) (node (node (lf 97318121808009) (lf 1144052853481914492) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040845519) (lf 1071965570347876403) (lf 16040845519) (lf 16040845519)) (node (lf 16443547861) (lf 8707863092075386617892) (lf 16443547861) (lf 16443547861)) (lf 13422952587)))) (node (node (node (node (lf 1204357) (lf 878307490654584856) (lf 1204357) (lf 1204357)) (node (lf 3288702989) (lf 9150341751067296202780) (lf 3288702989) (lf 3288702989)) (node (lf 2007253) (lf 1153057309057876060) (lf 2007253) (lf 2007253)) (node (lf 8523833403) (lf 1153018270220681264) (lf 8523833403) (lf 8523833403))) (node (node (lf 147337511141389) (lf 1035935128356700206) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466515) (lf 9298167911833444024360) (lf 1466515) (lf 1466515)) (node (lf 12839492372788973043740) (lf 738667307118739468) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889394241)) (node (node (lf 32437673631771) (lf 1008923977362178134) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980123835) (lf 98415417606152) (lf 16980123835) (lf 16980123835)) (node (lf 7449927719) (lf 84666958954510) (lf 7449927719) (lf 7449927719)) (lf 3244331)) (node (node (lf 55528894308389) (lf 1116985076229275688) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044231) (lf 98417297096740) (lf 127008023044231) (lf 127008023044231)) (node (lf 909393) (lf 1153006175592677402) (lf 909393) (lf 909393)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 109964250284060) (lf 2483101701) (lf 2483101701)) (node (lf 15906218149) (lf 1035937875927810076) (lf 15906218149) (lf 15906218149)) (node (lf 9076798001593970114710) (lf 9445363544462503018504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224768237) (lf 1153030364848504900) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11812348044) (lf 954870335869190202) (lf 11812348044) (lf 11812348044)) (node (lf 1515699) (lf 9298185928430976794668) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 8781343810401557757964) (lf 140202833862815) (lf 140202833862815)) (lf 1157564759124410560)) (node (node (lf 51129237069837) (lf 1035953267949748324) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671294636188) (lf 76969236611084) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 827433) (lf 999895880608120846) (lf 827433) (lf 827433)) (lf 3391803)) (node (node (lf 8412490009117514285188) (lf 1135009370343440442) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679499) (lf 1071953475719815216) (lf 1679499) (lf 1679499)) (node (lf 2007267) (lf 9445795899922336022554) (lf 2007267) (lf 2007267)) (lf 3416479))) (node (node (node (lf 4764917767) (lf 1134993976845107230) (lf 4764917767) (lf 4764917767)) (node (lf 130853696299174) (lf 8412490003615593103390) (lf 130853696299174) (lf 130853696299174)) (node (lf 16711852185) (lf 7305703361494888349704) (lf 16711852185) (lf 16711852185)) (node (lf 2089087) (lf 999907975236288582) (lf 2089087) (lf 2089087))) (node (node (lf 14295670937) (lf 1035935129564659776) (lf 14295670937) (lf 14295670937)) (node (lf 4362543157) (lf 9298167925027583557696) (lf 4362543157) (lf 4362543157)) (node (lf 8657838161) (lf 8707655913298387664908) (lf 8657838161) (lf 8657838161)) (lf 3227913)) (node (node (lf 6375596047) (lf 774702708455473176) (lf 6375596047) (lf 6375596047)) (node (lf 17114325179) (lf 1112518859728715788) (lf 17114325179) (lf 17114325179)) (node (lf 68726792478821) (lf 1153030364848504846) (lf 68726792478821) (lf 68726792478821)) (lf 3227975)) (node (node (lf 15503515783) (lf 1008923973939626070) (lf 15503515783) (lf 15503515783)) (node (lf 5436465223) (lf 130849266237491) (lf 5436465223) (lf 5436465223)) (node (lf 8389566549) (lf 891802891542118436) (lf 8389566549) (lf 8389566549)) (lf 92368641548328))) (node (node (node (lf 110510650499205) (lf 1134999474403246120) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318524493969) (lf 900822191330246696) (lf 97318524493969) (lf 97318524493969)) (node (lf 16846135515) (lf 8707754990291166740488) (lf 16846135515) (lf 16846135515)) (node (lf 2105473) (lf 1153043558988234832) (lf 2105473) (lf 2105473))) (node (node (lf 14429642899) (lf 138551888011388) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1135043458961997944) (lf 16711688377) (lf 16711688377)) (node (lf 7315693637) (lf 990868890010124300) (lf 7315693637) (lf 7315693637)) (lf 3408153)) (node (node (lf 4362313753) (lf 783713206245113886) (lf 4362313753) (lf 4362313753)) (node (lf 1597507) (lf 120958292295694) (lf 1597507) (lf 1597507)) (node (lf 8523735147) (lf 738675006653104154) (lf 8523735147) (lf 8523735147)) (lf 3359063)) (node (node (lf 828759099802173604) (lf 9150395792063801491480) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14698586323) (lf 120958292295760) (lf 14698586323) (lf 14698586323)) (node (lf 1040503) (lf 891809487940780080) (lf 1040503) (lf 1040503)) (lf 117657408987222))))) (node (node (node (node (node (lf 286725) (lf 126456924602470) (lf 286725) (lf 286725)) (node (lf 3154485283) (lf 8264852999531353325596) (lf 3154485283) (lf 3154485283)) (node (lf 51132995625029) (lf 129750358917200) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023655) (lf 1071953475719954480) (lf 2023655) (lf 2023655))) (node (node (lf 6198790635083801870468) (lf 109964250415148) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 864788446912544936) (lf 1026930677478359080) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569883) (lf 1071931485487497224) (lf 14698569883) (lf 14698569883)) (node (lf 8658083961) (lf 8781650099156684619868) (lf 8658083961) (lf 8658083961))) (node (node (lf 1253401) (lf 963886881576763476) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9298276022413756923988) (lf 1531963) (lf 1531963)) (node (lf 130307497681061) (lf 8191345237617185357836) (lf 130307497681061) (lf 130307497681061)) (lf 3277083)) (node (node (lf 1297089473536049180) (lf 1008893187614048286) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1859779) (lf 806241100657721370) (lf 1859779) (lf 1859779)) (node (lf 1144045712696983758) (lf 792718201376342042) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3244381))) (node (node (node (lf 1335431) (lf 1026904287253135384) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 8412490002516081475612) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248672278) (lf 1153057310265835630) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114816731) (lf 8707863098672456384560) (lf 17114816731) (lf 17114816731))) (node (node (lf 7527046280383705464964) (lf 109963243511860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387172460461703204) (lf 8412553061706957799468) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9298154428528259072156) (lf 990868890009583628) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304359002361)) (node (node (lf 10404369013426501156891) (lf 1135024763170685014) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16980123829) (lf 74772159815688) (lf 16980123829) (lf 16980123829)) (node (lf 1108016365720846502) (lf 90164517175310) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178801)) (node (node (lf 99517145063587) (lf 963864887921655852) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489704943750) (lf 990890335318802468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892977) (lf 999883785980477466) (lf 892977) (lf 892977)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 1134992877333479452) (lf 9463472261) (lf 9463472261)) (node (lf 3288719375) (lf 9150539909450900865052) (lf 3288719375) (lf 3288719375)) (node (lf 15101255881) (lf 1062924286097997832) (lf 15101255881) (lf 15101255881)) (node (lf 16980599005) (lf 140746078945348) (lf 16980599005) (lf 16980599005))) (node (node (lf 1237139) (lf 1135009370007896122) (lf 1237139) (lf 1237139)) (node (lf 1564851) (lf 9298194936729743179822) (lf 1564851) (lf 1564851)) (node (lf 9371950412022486253726) (lf 738667310071709708) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162371)) (node (node (lf 10537361549) (lf 1135032463510175844) (lf 10537361549) (lf 10537361549)) (node (lf 4228341791) (lf 1112473779751305228) (lf 4228341791) (lf 4228341791)) (node (lf 893035) (lf 5369266190) (lf 893035) (lf 893035)) (lf 3440961)) (node (node (lf 3154452519) (lf 1144019868133081152) (lf 3154452519) (lf 3154452519)) (node (lf 1794243) (lf 1153057306105086000) (lf 1794243) (lf 1794243)) (node (lf 2056419) (lf 8191147092427720228900) (lf 2056419) (lf 2056419)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 878297596123529256) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 9298113863140357341214) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008923978503880856) (lf 8781442887394336833544) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 115457138711701987074490430) (lf 8781641079862801956934) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 954862087250788484) (lf 1144021520621748288) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 4362543129) (lf 1144030867007455316) (lf 4362543129) (lf 4362543129)) (node (lf 140752589668572) (lf 990868890010025996) (lf 140752589668572) (lf 140752589668572)) (lf 3260685)) (node (node (lf 122056462254230) (lf 783712106733486108) (lf 122056462254230) (lf 122056462254230)) (node (lf 8657575999) (lf 98416625664014) (lf 8657575999) (lf 8657575999)) (node (lf 13429788191944845590572) (lf 140746078945294) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260747)) (node (node (lf 3288670245) (lf 1135030261064368224) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 108863664291910) (lf 7449731143) (lf 7449731143)) (node (lf 16980582645) (lf 1062939679261327396) (lf 16980582645) (lf 16980582645)) (lf 107214061830190)))) (node (node (node (node (lf 548871) (lf 138551552508028) (lf 548871) (lf 548871)) (node (lf 1342104577880981538) (lf 9371657643955939688476) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1531287650685304900) (lf 130849870561360) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712114361) (lf 8707755012281399296048) (lf 16712114361) (lf 16712114361))) (node (node (lf 7379454317793767399558) (lf 1026927928967725100) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 434227) (lf 1144024267790204968) (lf 434227) (lf 434227)) (node (lf 68725987057749) (lf 8781641045777941495816) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658083905) (lf 9445804943405474496604) (lf 8658083905) (lf 8658083905))) (node (node (lf 10268893321) (lf 1026937276360065108) (lf 10268893321) (lf 10268893321)) (node (lf 12819325083) (lf 9298276029010826690656) (lf 12819325083) (lf 12819325083)) (node (lf 134155788370084) (lf 8707863078881247084556) (lf 134155788370084) (lf 134155788370084)) (lf 3277089)) (node (node (lf 11208532131) (lf 1144001176435408926) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910645915652) (lf 990890334647713818) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1144045712428351662) (lf 8707655920994969059354) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3211615))) (node (node (node (lf 1597579) (lf 1134990678310223896) (lf 1597579) (lf 1597579)) (node (lf 11879686309) (lf 9371720694350722990108) (lf 11879686309) (lf 11879686309)) (node (lf 14430134423) (lf 630578719186059272) (lf 14430134423) (lf 14430134423)) (node (lf 2072701) (lf 9445795912016963928112) (lf 2072701) (lf 2072701))) (node (node (lf 1216014783430647814) (lf 1008913530995081268) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1482917) (lf 8412670155297269645356) (lf 1482917) (lf 1482917)) (node (lf 53332690001951) (lf 1152998479010840588) (lf 53332690001951) (lf 53332690001951)) (lf 141304358969537)) (node (node (lf 6862900449933387776138) (lf 1035951072684589152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12148121757) (lf 990890333439754248) (lf 12148121757) (lf 12148121757)) (node (lf 843877) (lf 999889283538255886) (lf 843877) (lf 843877)) (lf 3506485)) (node (node (lf 125905692598437) (lf 1135001673762045996) (lf 125905692598437) (lf 125905692598437)) (node (lf 876623) (lf 98418102403120) (lf 876623) (lf 876623)) (node (lf 1056849) (lf 8191345245313766752282) (lf 1056849) (lf 1056849)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 837756396606275614) (lf 11074117765) (lf 11074117765)) (node (lf 4228243471) (lf 9150620974244193681436) (lf 4228243471) (lf 4228243471)) (node (lf 14430052505) (lf 8707556831907562078216) (lf 14430052505) (lf 14430052505)) (node (lf 141304224653533) (lf 1153042459476590660) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161240211) (lf 954870336271843392) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 1144024268998164538) (lf 1564823) (lf 1564823)) (node (lf 6510338141) (lf 8781388846397831544844) (lf 6510338141) (lf 6510338141)) (lf 3318163)) (node (node (lf 1810589) (lf 1144040762276560998) (lf 1810589) (lf 1810589)) (node (lf 8523341855) (lf 1112497969007476748) (lf 8523341855) (lf 8523341855)) (node (lf 16040960235) (lf 130849266237454) (lf 16040960235) (lf 16040960235)) (lf 3195205)) (node (node (lf 11745435815) (lf 126457260146790) (lf 11745435815) (lf 11745435815)) (node (lf 1925259) (lf 12013142084) (lf 1925259) (lf 1925259)) (node (lf 1728691) (lf 891802890871013412) (lf 1728691) (lf 1728691)) (lf 83572548526104))) (node (node (node (lf 1188963496369373188) (lf 963877533915988008) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362477615) (lf 7895981175048344272936) (lf 4362477615) (lf 4362477615)) (node (lf 1794139) (lf 990866690986770440) (lf 1794139) (lf 1794139)) (node (lf 141304358887615) (lf 9445804931310846591046) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5838675991) (lf 123158725681248) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 1135030264822464608) (lf 8120639513) (lf 8120639513)) (node (lf 15772475619) (lf 1152998479011282956) (lf 15772475619) (lf 15772475619)) (lf 3211535)) (node (node (lf 999903581552459926) (lf 963856091828633628) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559295) (lf 12013043726) (lf 17248559295) (lf 17248559295)) (node (lf 1135037413930598604) (lf 1153042459476590606) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3211601)) (node (node (lf 92919941079177) (lf 1135033559599251558) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731087) (lf 999907980940656710) (lf 7449731087) (lf 7449731087)) (node (lf 16980549861) (lf 8707854084876131860516) (lf 16980549861) (lf 16980549861)) (lf 107214867136570)))) (node (node (node (node (lf 9518817198302440767492) (lf 878288798956634136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342130966965370914) (lf 7822176177757792567324) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14832804051) (lf 999920075568562268) (lf 14832804051) (lf 14832804051)) (node (lf 8523849851) (lf 999895880608383024) (lf 8523849851) (lf 8523849851))) (node (node (lf 1155085) (lf 1135014320024813612) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 9298113868637915480104) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861204) (lf 9445732839631948070920) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889590849)) (node (node (lf 1515673) (lf 1135023663659057236) (lf 1515673) (lf 1515673)) (node (lf 12953542837) (lf 9372081023002843512934) (lf 12953542837) (lf 12953542837)) (node (lf 7449927779) (lf 9445795892225754628108) (lf 7449927779) (lf 7449927779)) (lf 3309861)) (node (node (lf 1351717) (lf 109962438246440) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1071941381091909658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976913) (lf 999883785980379162) (lf 7449976913) (lf 7449976913)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 878294296783290396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906250925) (lf 9150422815860589019164) (lf 15906250925) (lf 15906250925)) (node (lf 122609976631495) (lf 8190984947447971807240) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025499227553884) (lf 999907975236206660) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 96766755176584) (lf 1135014320561684532) (lf 96766755176584) (lf 96766755176584)) (node (lf 516153) (lf 8412724198492798189612) (lf 516153) (lf 516153)) (node (lf 105785658228184424664121374) (lf 693631313797922828) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224555201)) (node (node (lf 1286173) (lf 1135030264486920288) (lf 1286173) (lf 1286173)) (node (lf 864793395117523100) (lf 1071931485487259656) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 843817) (lf 96761587040270) (lf 843817) (lf 843817)) (lf 3424567)) (node (node (lf 125906229436549) (lf 864793392700719162) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679555) (lf 990890336124108848) (lf 1679555) (lf 1679555)) (node (lf 1007699) (lf 8707863086577828479002) (lf 1007699) (lf 1007699)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 1008893187278503966) (lf 4764803079) (lf 4764803079)) (node (lf 131404458762415) (lf 9372080982320913285148) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101239449) (lf 8117306057544056471560) (lf 15101239449) (lf 15101239449)) (node (lf 16980549869) (lf 1153051255569743940) (lf 16980549869) (lf 16980549869))) (node (node (lf 12147990681) (lf 1008913531800387648) (lf 12147990681) (lf 12147990681)) (node (lf 2023575) (lf 1144024269400817728) (lf 2023575) (lf 2023575)) (node (lf 70925010313297) (lf 792710505600253964) (lf 70925010313297) (lf 70925010313297)) (lf 3383707)) (node (node (lf 6375596059) (lf 1144050657881211000) (lf 6375596059) (lf 6375596059)) (node (lf 17114341567) (lf 999876089398845452) (lf 17114341567) (lf 17114341567)) (node (lf 16846282987) (lf 999907975236206606) (lf 16846282987) (lf 16846282987)) (lf 3342661)) (node (node (lf 15503515811) (lf 1008922874427998292) (lf 15503515811) (lf 15503515811)) (node (lf 15906480269) (lf 122057803939908) (lf 15906480269) (lf 15906480269)) (node (lf 8121131093) (lf 1062939679261229092) (lf 8121131093) (lf 8121131093)) (lf 86871083409438))) (node (node (node (lf 110510650499207) (lf 1035935127954047016) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362477609) (lf 8264925063722461151272) (lf 4362477609) (lf 4362477609)) (node (lf 6376087579) (lf 1152996279988027400) (lf 6376087579) (lf 6376087579)) (node (lf 9445881521099734106302) (lf 1153042459476590672) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10268893319) (lf 126457260564582) (lf 10268893319) (lf 10268893319)) (node (lf 16711622837) (lf 1144039663100477540) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 8707754992490189996044) (lf 1876069) (lf 1876069)) (lf 3326223)) (node (node (lf 4362330137) (lf 1134992877669023772) (lf 4362330137) (lf 4362330137)) (node (lf 17248559281) (lf 135802974158862) (lf 17248559281) (lf 17248559281)) (node (lf 9298226494919463764140) (lf 1153051255569743886) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391829)) (node (node (lf 101716168319113) (lf 900812294651707416) (lf 101716168319113) (lf 101716168319113)) (node (lf 184724396580942) (lf 1112519963132674118) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443547829) (lf 8781713118765142343716) (lf 16443547829) (lf 16443547829)) (lf 13423370384)))) (node (node (node (node (lf 1335429) (lf 109964250251288) (lf 1335429) (lf 1335429)) (node (lf 7315267629) (lf 9297915703657241051164) (lf 7315267629) (lf 7315267629)) (node (lf 16443482325) (lf 1062971569863491678) (lf 16443482325) (lf 16443482325)) (node (lf 17114833147) (lf 8191345257408394657840) (lf 17114833147) (lf 17114833147))) (node (node (lf 1206988891270258692) (lf 1116999921649516590) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1482805) (lf 8486529186987256873000) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344076) (lf 792710503452491788) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 8658034785)) (node (node (lf 50029859676187) (lf 1026938372113596502) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550840493) (lf 806229004821676040) (lf 12550840493) (lf 12550840493)) (node (lf 6912794663) (lf 84667764260878) (lf 6912794663) (lf 6912794663)) (lf 3260715)) (node (node (lf 88253503491431971867082756) (lf 783720902826508332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093634) (lf 135800692441124) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 909361) (lf 891797393983979546) (lf 909361) (lf 909361)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 954848892238331932) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 1117002669220626460) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101255893) (lf 738665108095483912) (lf 15101255893) (lf 15101255893)) (node (lf 141304224768221) (lf 120952453726276) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11812348040) (lf 1008913531397734458) (lf 11812348040) (lf 11812348040)) (node (lf 1564857) (lf 9372062976718496792620) (lf 1564857) (lf 1564857)) (node (lf 140202699579551) (lf 9445426597056309575692) (lf 140202699579551) (lf 140202699579551)) (lf 9482770506747171569856)) (node (node (lf 6241361933) (lf 1035953271707844708) (lf 6241361933) (lf 6241361933)) (node (lf 4362592315) (lf 98415686041612) (lf 4362592315) (lf 4362592315)) (node (lf 8120999977) (lf 1062946276330831886) (lf 8120999977) (lf 8120999977)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 109964048859200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695939) (lf 1071955129416925232) (lf 1695939) (lf 1695939)) (node (lf 2007251) (lf 792723698934480932) (lf 2007251) (lf 2007251)) (lf 3441021))) (node (node (node (lf 10134560903) (lf 1144001176099864606) (lf 10134560903) (lf 10134560903)) (node (lf 130854635831471) (lf 9297942726354516951070) (lf 130854635831471) (lf 130854635831471)) (node (lf 16711950537) (lf 792708306576998408) (lf 16711950537) (lf 16711950537)) (node (lf 70927023726687) (lf 1062958370958999622) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14295670941) (lf 1116998270033264704) (lf 14295670941) (lf 14295670941)) (node (lf 3825639465) (lf 9371954901322555981888) (lf 3825639465) (lf 3825639465)) (node (lf 15101321437) (lf 8781442889593360089100) (lf 15101321437) (lf 15101321437)) (lf 3326217)) (node (node (lf 52228882915343) (lf 109961364504600) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 1071933684510515212) (lf 12819226783) (lf 12819226783)) (node (lf 8389501029) (lf 120952453726222) (lf 8389501029) (lf 8389501029)) (lf 3342663)) (node (node (lf 8486285992611741450374) (lf 1144031962760986710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 130853897093188) (lf 6376005711) (lf 6376005711)) (node (lf 8389566517) (lf 8117459195324550135844) (lf 8389566517) (lf 8389566517)) (lf 107213659177000))) (node (node (node (lf 92919001391241) (lf 1135014319756378152) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751783057) (lf 7822257249148155150376) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832853147) (lf 8781541966586139164680) (lf 14832853147) (lf 14832853147)) (node (lf 70927023841401) (lf 1071986461069115472) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10671546503) (lf 138551888470140) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 1144052857240010876) (lf 12416524441) (lf 12416524441)) (node (lf 7315693605) (lf 999876089399083020) (lf 7315693605) (lf 7315693605)) (lf 3490073)) (node (node (lf 6509797401) (lf 837756401773658142) (lf 6509797401) (lf 6509797401)) (node (lf 565315) (lf 129754385448974) (lf 565315) (lf 565315)) (node (lf 8523735143) (lf 8117306067439661121562) (lf 8523735143) (lf 8523735143)) (lf 3408215)) (node (node (lf 792726454291169416) (lf 1144024266716463128) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14698602707) (lf 135804450734160) (lf 14698602707) (lf 14698602707)) (node (lf 974951) (lf 96762392510512) (lf 974951) (lf 974951)) (lf 123154967126112))))) (node (node (node (node (node (lf 548869) (lf 136349106659448) (lf 548869) (lf 548869)) (node (lf 3959808045) (lf 8412426952121298173980) (lf 3959808045) (lf 3959808045)) (node (lf 64327672045637) (lf 135805524607056) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023639) (lf 1153018270220582960) (lf 2023639) (lf 2023639))) (node (node (lf 7379382255801213173892) (lf 954870334929666092) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 797232803100295312) (lf 1035937876733116456) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16846119067) (lf 1152996279988125704) (lf 16846119067) (lf 16846119067)) (node (lf 70927023808609) (lf 9445732885811436437596) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1677910025) (lf 1008922874092453972) (lf 1677910025) (lf 1677910025)) (node (lf 4228341787) (lf 9372062998708729348180) (lf 4228341787) (lf 4228341787)) (node (lf 134706081079461) (lf 8707854071681992327180) (lf 134706081079461) (lf 134706081079461)) (lf 3326235)) (node (node (lf 1297089473536032792) (lf 1026907586123563038) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1459221260487139394) (lf 98416626008090) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1144045712696983726) (lf 792718202181648410) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3277149))) (node (node (node (lf 1597575) (lf 1035935126880305176) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 8486276978811053899804) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104419007622332438) (lf 630578715562180616) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114816699) (lf 8781650074967428808752) (lf 17114816699) (lf 17114816699))) (node (node (lf 7527046286980775231620) (lf 109964250480692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622757) (lf 1026930677746794540) (lf 12416622757) (lf 12416622757)) (node (lf 9298167940976408625308) (lf 999876089398542348) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304359002337)) (node (node (lf 10404369013426366930962) (lf 1135024766928781398) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953428125) (lf 98415418146824) (lf 12953428125) (lf 12953428125)) (node (lf 1108012517094375590) (lf 891802890870751246) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375413)) (node (node (lf 125905424130211) (lf 1008900884195442732) (lf 125905424130211) (lf 125905424130211)) (node (lf 13490512009) (lf 1062947929356861476) (lf 13490512009) (lf 13490512009)) (node (lf 8657936465) (lf 1062934181703188506) (lf 8657936465) (lf 8657936465)) (lf 3375481))) (node (node (node (lf 1122437) (lf 1135014318951071772) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 9298113862040845713436) (lf 7449485359) (lf 7449485359)) (node (lf 16711950551) (lf 1071931485486956552) (lf 16711950551) (lf 16711950551)) (node (lf 141304224719085) (lf 999920069864292420) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269907) (lf 1135014320964337722) (lf 1269907) (lf 1269907)) (node (lf 1466535) (lf 9298276001523035996206) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 8117306059743079727116) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 14832345243) (lf 1144039659006836836) (lf 14832345243) (lf 14832345243)) (node (lf 8523341883) (lf 806241099718197260) (lf 8523341883) (lf 8523341883)) (node (lf 909419) (lf 120952453627918) (lf 909419) (lf 909419)) (lf 3522881)) (node (node (lf 6912548903) (lf 116561655496788) (lf 6912548903) (lf 6912548903)) (node (lf 1925315) (lf 108856349327411) (lf 1925315) (lf 1925315)) (node (lf 2056371) (lf 8707655926492527198244) (lf 2056371) (lf 2056371)) (lf 3408255))) (node (node (node (lf 891803995751907463) (lf 864783496760524840) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 3288719405) (lf 9298194927933650157598) (lf 3288719405) (lf 3288719405)) (node (lf 1117015867253227672) (lf 9445525674049088651272) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304358985967) (lf 9445723866517553774662) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 954862087519223940) (lf 116561655914580) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120705081) (lf 1144031966519083094) (lf 8120705081) (lf 8120705081)) (node (lf 7181475939) (lf 999876089398984716) (lf 7181475939) (lf 7181475939)) (lf 3293453)) (node (node (lf 999903581552459926) (lf 837755302262030364) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575985) (lf 98417296834574) (lf 8657575985) (lf 8657575985)) (node (lf 139104127639781) (lf 999920069864292366) (lf 139104127639781) (lf 139104127639781)) (lf 3293515)) (node (node (lf 2751766537) (lf 1144037460319125600) (lf 2751766537) (lf 2751766537)) (node (lf 5302181903) (lf 135802974240838) (lf 5302181903) (lf 5302181903)) (node (lf 16712114405) (lf 1071946878650286116) (lf 16712114405) (lf 16712114405)) (lf 98965711314996)))) (node (node (node (node (lf 286739) (lf 139647641542782) (lf 286739) (lf 286739)) (node (lf 1342130966160048162) (lf 6346436651858344083484) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1531287651155091524) (lf 135805658841168) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 17249018041) (lf 8781541988576371720240) (lf 17249018041) (lf 17249018041))) (node (node (lf 7379454317793767399556) (lf 1116987274916986924) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 483379) (lf 8265096200508301541416) (lf 483379) (lf 483379)) (node (lf 53332555767837) (lf 9445723832432693313544) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023611969) (lf 9445804944504986124382) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1253527) (lf 1035944475614822484) (lf 1253527) (lf 1253527)) (node (lf 16845889723) (lf 9372063005305799114848) (lf 16845889723) (lf 16845889723)) (node (lf 1099008066820260004) (lf 8781650055176219508748) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178789)) (node (node (lf 15235063971) (lf 774711504548495400) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1062934181702950938) (lf 1630279) (lf 1630279)) (node (lf 9372022478413690945710) (lf 8781442897289941483546) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3277151))) (node (node (node (lf 1335443) (lf 1135014318682636312) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 9150368772665060474908) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967038151) (lf 7305541231908302716936) (lf 14967038151) (lf 14967038151)) (node (lf 70926889492573) (lf 9445804919216218685488) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1216014783430770703) (lf 1026919680415924276) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16443154597) (lf 9150539918246993887276) (lf 16443154597) (lf 16443154597)) (node (lf 69825498701855) (lf 6051225687487578062860) (lf 69825498701855) (lf 69825498701855)) (lf 141304358772929)) (node (node (lf 8043492070650799079562) (lf 1117015862219309152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980025517) (lf 999897532694511624) (lf 16980025517) (lf 16980025517)) (node (lf 8121016421) (lf 1062939679260966926) (lf 8121016421) (lf 8121016421)) (lf 3522869)) (node (node (lf 125906229469349) (lf 1144008873016803372) (lf 125906229469349) (lf 125906229469349)) (node (lf 876611) (lf 96765009756208) (lf 876611) (lf 876611)) (node (lf 1056817) (lf 8707854079378573721626) (lf 1056817) (lf 1056817)) (lf 3506553))) (node (node (node (lf 1351813) (lf 864777999202385950) (lf 1351813) (lf 1351813)) (node (lf 7449468943) (lf 9298194926834138529820) (lf 7449468943) (lf 7449468943)) (node (lf 16711868569) (lf 8781343808202534502408) (lf 16711868569) (lf 16711868569)) (node (lf 17249050861) (lf 1062971565098647620) (lf 17249050861) (lf 17249050861))) (node (node (lf 12147957907) (lf 963875882702389312) (lf 12147957907) (lf 12147957907)) (node (lf 2023615) (lf 9150539925943575281722) (lf 2023615) (lf 2023615)) (node (lf 70925010329681) (lf 9445471633052583362572) (lf 70925010329681) (lf 70925010329681)) (lf 3416479)) (node (node (lf 14832345229) (lf 1135043454868357240) (lf 14832345229) (lf 14832345229)) (node (lf 12953575611) (lf 98415686582284) (lf 12953575611) (lf 12953575611)) (node (lf 15906726115) (lf 140746078846990) (lf 15906726115) (lf 15906726115)) (lf 3227973)) (node (node (lf 11342766215) (lf 136352864796792) (lf 11342766215) (lf 11342766215)) (node (lf 8634058124478226382986) (lf 16576544836) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9224480056518695862450) (lf 90165322743844) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 107212585435160))) (node (node (node (lf 1188972292462395396) (lf 1008898684836642856) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35737416605737) (lf 8412490009113151242280) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376104027) (lf 999873890375729160) (lf 6376104027) (lf 6376104027)) (node (lf 140204578824415) (lf 999920069864292432) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 5838725143) (lf 125357748478052) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 1144037464077221984) (lf 12953526453) (lf 12953526453)) (node (lf 15504007331) (lf 891789697402585100) (lf 15504007331) (lf 15504007331)) (lf 3244303)) (node (node (lf 2080612377) (lf 1008892088102420508) (lf 2080612377) (lf 2080612377)) (node (lf 141300197744817) (lf 7986511886) (lf 141300197744817) (lf 141300197744817)) (node (lf 1135037413930598572) (lf 1062971565098647566) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3244369)) (node (node (lf 97318121824393) (lf 1135043455203901560) (lf 97318121824393) (lf 97318121824393)) (node (lf 14966972615) (lf 1112511167039520838) (lf 14966972615) (lf 14966972615)) (node (lf 16980549845) (lf 8781641061171104284708) (lf 16980549845) (lf 16980549845)) (lf 105562781081664)))) (node (node (node (node (lf 1106053) (lf 878294296514854936) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 8264898035527627112476) (lf 1417261) (lf 1417261)) (node (lf 16443482325) (lf 1062970470351863900) (lf 16443482325) (lf 16443482325)) (node (lf 8389615723) (lf 1062946276331094064) (lf 8389615723) (lf 8389615723))) (node (node (lf 147336437276676) (lf 109964250431534) (lf 147336437276676) (lf 147336437276676)) (node (lf 1532083) (lf 9371900844932887904296) (lf 1532083) (lf 1532083)) (node (lf 12839366271999406669852) (lf 8781713103371979554824) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658067553)) (node (node (lf 12416393353) (lf 1135023667417153620) (lf 12416393353) (lf 12416393353)) (node (lf 12953542829) (lf 9372081032898448162936) (lf 12953542829) (lf 12953542829)) (node (lf 6913024071) (lf 9445804899425009385484) (lf 6913024071) (lf 6913024071)) (lf 3162411)) (node (node (lf 29140078370853) (lf 1008898685172187176) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504384708614) (lf 1112519960179884058) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976881) (lf 1062934181703090202) (lf 7449976881) (lf 7449976881)) (lf 3309933))) (node (node (node (lf 1089541) (lf 878307490923020316) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 954873082634993692) (lf 130304007577741) (lf 130304007577741)) (node (lf 118211661586583) (lf 8707493781512778776584) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 1062958370958917700) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9731932296) (lf 878307492936286266) (lf 9731932296) (lf 9731932296)) (node (lf 466967) (lf 9298167914032467279916) (lf 466967) (lf 466967)) (node (lf 105785658223678075989245982) (lf 8117261023746805940236) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 141303956119745)) (node (node (lf 1946378253) (lf 1144037459983581280) (lf 1946378253) (lf 1946378253)) (node (lf 1135012671697354924) (lf 1153019920025387016) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 8121016361) (lf 96762392346638) (lf 8121016361) (lf 8121016361)) (lf 3522871)) (node (node (lf 6641602578041397330052) (lf 1008908580776837178) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794253) (lf 999897535378866224) (lf 1794253) (lf 1794253)) (node (lf 111830139851395718072385586) (lf 8781650062872800903194) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375485))) (node (node (node (lf 1543626759) (lf 1026907585788018718) (lf 1543626759) (lf 1543626759)) (node (lf 104465417232550) (lf 900812295054360606) (lf 104465417232550) (lf 104465417232550)) (node (lf 16711852233) (lf 8707601867903835865096) (lf 16711852233) (lf 16711852233)) (node (lf 16980549853) (lf 1153052355081388100) (lf 16980549853) (lf 16980549853))) (node (node (lf 14295474329) (lf 1026926277485690944) (lf 14295474329) (lf 14295474329)) (node (lf 9076653869361316282518) (lf 8412724209487914467392) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510321745) (lf 8117360102938608271372) (lf 6510321745) (lf 6510321745)) (lf 3178761)) (node (node (lf 2080563215) (lf 1144052853146370172) (lf 2080563215) (lf 2080563215)) (node (lf 12819325103) (lf 999897532962947084) (lf 12819325103) (lf 12819325103)) (node (lf 1941613) (lf 1062958370958917646) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 11745419399) (lf 1026937272937513044) (lf 11745419399) (lf 11745419399)) (node (lf 129757137707148) (lf 135804584968260) (lf 129757137707148) (lf 129757137707148)) (node (lf 8121131061) (lf 1071946878650187812) (lf 8121131061) (lf 8121131061)) (lf 86871082819614))) (node (node (node (lf 92919001325703) (lf 1116985075893731368) (lf 92919001325703) (lf 92919001325703)) (node (lf 11215908654132681343016) (lf 8412499016312405999656) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967087323) (lf 891787498379329544) (lf 14967087323) (lf 14967087323)) (node (lf 9445881521099733975230) (lf 1062971565098647632) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14429659287) (lf 136352864755832) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 1117019164847833190) (lf 12953526441) (lf 12953526441)) (node (lf 6778806341) (lf 8781541968785162420236) (lf 6778806341) (lf 6778806341)) (lf 3391763)) (node (node (lf 6509813785) (lf 756691608480841758) (lf 6509813785) (lf 6509813785)) (node (lf 141300197695665) (lf 12013142030) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135037413527748780) (lf 1153052355081388046) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3424597)) (node (node (lf 101716705222793) (lf 8264898033328603856920) (lf 101716705222793) (lf 101716705222793)) (node (lf 5839167571) (lf 1153030368271532102) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 9445795905419894161444) (lf 16443416757) (lf 16443416757)) (lf 116557897359444)))) (node (node (node (node (lf 1597573) (lf 963853892469833752) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 9371702679952213475356) (lf 3020201997) (lf 3020201997)) (node (lf 1761367) (lf 1071978764487606323) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 8707854091473201627184) (lf 16980599019) (lf 16980599019))) (node (node (lf 95118293082253) (lf 1135014320159031342) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716797751741530148) (lf 9150611973642008690728) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8265136760400524181660) (lf 76970377461772) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8658034753)) (node (node (lf 50031738724379) (lf 1035945575126450262) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980074653) (lf 806241099449761800) (lf 16980074653) (lf 16980074653)) (node (lf 131407143526599) (lf 990876586591076366) (lf 131407143526599) (lf 131407143526599)) (lf 3309867)) (node (node (lf 88255274378863047984037892) (lf 837764098355052588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 891811143516471332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8657952849) (lf 8707755000186771390490) (lf 8657952849) (lf 8657952849)) (lf 3424627))) (node (node (node (lf 2483134469) (lf 1008913529384468508) (lf 2483134469) (lf 2483134469)) (node (lf 15906218125) (lf 1135017067730141212) (lf 15906218125) (lf 15906218125)) (node (lf 14430150857) (lf 74771354206216) (lf 14430150857) (lf 14430150857)) (node (lf 17249050875) (lf 122052099571780) (lf 17249050875) (lf 17249050875))) (node (node (lf 96766755176584) (lf 1026922978950807610) (lf 96766755176584) (lf 96766755176584)) (node (lf 1515687) (lf 9372080991117006307372) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194702) (lf 6493992581253686394892) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1157564759124213952)) (node (node (lf 10537361549) (lf 1117018061242564708) (lf 10537361549) (lf 10537361549)) (node (lf 4362592303) (lf 76973800013836) (lf 4362592303) (lf 4362592303)) (node (lf 991273) (lf 1071953475719790606) (lf 991273) (lf 991273)) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 1008911879311720512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794255) (lf 1153018270220443696) (lf 1794255) (lf 1794255)) (node (lf 2007219) (lf 7305703376888051138596) (lf 2007219) (lf 2007219)) (lf 3506557))) (node (node (node (lf 11208302727) (lf 774711504212951080) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410598) (lf 1026930676807270430) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101141145) (lf 8117360100739585015816) (lf 15101141145) (lf 15101141145)) (node (lf 115457138711704186634747998) (lf 1071965570347958342) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 810733705035399300) (lf 1116999922857476160) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3825639449) (lf 9372062987713613070400) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490653) (lf 9445525676248111906828) (lf 141302345490653) (lf 141302345490653)) (lf 3178765)) (node (node (lf 122606218076311) (lf 711654512695427100) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325167) (lf 1112519959240359948) (lf 17114325167) (lf 17114325167)) (node (lf 7315693613) (lf 122052099571726) (lf 7315693613) (lf 7315693613)) (lf 3162443)) (node (node (lf 1384489) (lf 1026943870007279712) (lf 1384489) (lf 1384489)) (node (lf 7449747535) (lf 135805658841156) (lf 7449747535) (lf 7449747535)) (node (lf 7852564565) (lf 8707755005684329529380) (lf 7852564565) (lf 7852564565)) (lf 94567664803884))) (node (node (node (lf 110511187435657) (lf 783720902490964012) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390276241) (lf 8412553059507934543912) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967070931) (lf 990866690986868744) (lf 14967070931) (lf 14967070931)) (node (lf 8658083965) (lf 1153051255569743952) (lf 8658083965) (lf 8658083965))) (node (node (lf 14429708439) (lf 139651399639166) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 8412724220483030745172) (lf 16711622825) (lf 16711622825)) (node (lf 7852564549) (lf 1062926485121794060) (lf 7852564549) (lf 7852564549)) (lf 3162395)) (node (node (lf 6510092317) (lf 864777999537930270) (lf 6510092317) (lf 6510092317)) (node (lf 581699) (lf 135805524606990) (lf 581699) (lf 581699)) (node (lf 7449927727) (lf 8707601877799440515098) (lf 7449927727) (lf 7449927727)) (lf 3539287)) (node (node (lf 828755251310133384) (lf 6346391615862070296604) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14698569875) (lf 122057803939920) (lf 14698569875) (lf 14698569875)) (node (lf 974935) (lf 990888681219326000) (lf 974935) (lf 974935)) (lf 123158389719136))))))
set_option maxRecDepth 524288 in
private def p27208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f52421c2650fc520b60e885268d9f1b3c397882d08aa21ba416c72f064a0cac416472f8e5e210c367487b81de0fdc213484390f62322397c6cf03361a7c397884310f7114422f88929087180c47588f68e5f1a3434f819b11f6254a367c19b0d9e23ec43d46cf83360bdc39785ed10521b3c421894e8d9f0c9419583cd078600a400c86030c3a0d5433b8ee51de616240e88f13085e1b3c06f4ef3839a09e412b472f83360ca400c8325005606fc17b8ef303f60a0c3978efb8c023c22397c72f100d3bce1e683c305960b4c0e681d10b123b944218f09129f254c345892e924b10bc2604921855a06fa488c4110b9d23fe0e6825691f71804475c2ff1e1122261af858890f73bcc34f869d11a5219e16582bd0401184630082ff0c2120a630086108e5f1a743fe419b83361a7443d872f10ce066c44488290d9e1134475488983362224397c8670e5e066a451c35b11451cbe22f853f10d11b4e369872e85430a3415048c182e21fba459c7bb0ee91ebe3d7810a91631814789489380520064070833101c9219e0cd887b0d3e224c437886691570fdc20548a5812612ec0b248a381260a5c313831290f7066c449869110f5224e29f819a91131a7c46948778e8a1eae3d687aa90df0cac19280190052037a42cc58304c1210e34e88298d0a24da40fc177109d1ebe37e87ae8e533bfc3d44307860e24cc34a88d2860f1a4c35088e085eb2224349889283370bd4183819b083224920cdc19b0122044c77d46fb81e60d840b146d18832039a0b4c35302c505960b282cd02d10c1e0cd830711ed1b3e3018f06860f1b44437819b05ea22c416e828d012600ac014801908a2116421f892f1052037c49085ff01da207c19583270632253c44781b7118217740cb82a10e521b3c37d810b09b20c1c6be481f88a23bca368c86f03360bd445882dd0052006440f86d1129e0394073845f06563bca368c8b11222178c14680290032039422f844d054224bc490872d091a0fdc3688779081520b6014801901cd207e0cd88f685eb066c17a8843029a066c17a884301aa20a41988323129e2374341869b12a624bc27284bb02ea21621b2c6d30e8d0bd60cd88f705ea244443783cb0776024c0488029003204d4070811308be1134497849f091e0d9462584d302fe07a46d688dd1b120dac77e4365826e30cc0f382ad198d0bd617a819b08a223da17ac19b125e1a5c7798325129d066e0cd82f503c222ac30083650c220bec35188a286cb179434b88b285eb078422e88a4853f18042f38f13057e18420f0c6010bd60bd4308419b8c0200a400c829d1e1a18442f4887710de207c3008f0d0c2217442f385e50bd207840cd85b9083e180414f846311f61a0447f83551e090a7e14e892483c3006414e80291e1e23aa0cdc2dd051a17fc7888f171256066c14f87290d9e1bec4758463105a03b4085836503c13c5e788869b030220b423188fa9e2b1eec37d4f1180320a7401488c91e1f118c0724f0d853a00a400c83011e1a1e6e22b80e4860f0c1c0f046d58daa1e6c2db4f0d86020bec78684531e223c3a789c4e90a4d3c46464818111d53c3e40c86a310413c3600c8301053a00a40724f0b8e863bfe3dd87289d67189c33b41e185ba0a340f381e11d660a8a398c6d50e620ae2467c45301c9207e30088cf103e1842492c02900320392467c5eb003217a401488cf089e0392467c5e5124a233c34b8918919f17a42f58019005221de23080e4903f0bec18088770882114c467881f0302246243bc02900320bd418080e490df21dc01080191e1621bc230845d0fb6022c77f4f0b8c021a8c34b886710f60bec784c5e50c213c1e1aa861d1e0b3bf433b4f038b8e0b5a780c61d0b9d3bfe04880b69dfb0f2c1e18093005a00ac010801909823b5c0b14efb816e201a77cc02900323bde19180e49deb11844034ef391ba1a8c49746fd8da21bf2778c2970c06189c2e7482d904220b434d88189ddf044c0454eed843e088466d4eeb9b8e088c65f4ee98d36253a773c09101751dee3e2877a9dcb187433a425d8446315a12dc25b05960972771c47d025d144630281d509de1492285c50b0b761442770c5f30a113b7e17e820086ef024402580a286df0ddc1b782d69dbb10bc1cf4edb812208f41ea804d01491d3e3d2874e9db30f4c025814b01450e861c083a0840708bc05241fd83fa0afc1014ed781e603c426083cb00693b560ec84e90a493b4e1be84fb007a0e2a365c0990dc61b2c3a7838a9da31b94767c7990f0d3b361be850307153b2e1be850300860e2a764c1d503a6162238fc03b03ce01ba366c6cd0e3d3b1e021837d07160684762c7530e2b1e4438a4ec388fe173a38cc7b50e313b0612480ac9d7f02b4752cea50e313af624183ce9d4700fc75180989d7701540374eb98a8e091c1074eb780860794280819e9d6b10942db877d0f3b1eec3ce47578f661d5a759c2b90e4e1f143984eb183e60222757c7170f661b7a756c05901593a761b0861d1d390eb61d6820e9d571b7c754c7b30dd51bfe3d986fe9d4f1c04752c7b50dd93a8e0cf86e30e271e943894ea1891a176c3194e9f87ee109274ec60309761a9c33b4e9b87e6163274cc60503a20b5a74bc1a7036200d274ac6030b0607642954aa18a5a14ec5504e9383a21492748c2db06d127ee16d82e513f5) (q (ReplayFast.packedGroup 6 0x64e14c8192814b024405240a38122028a21dc6070875066e33d819a9db3024476c47998806127a3c7c7990f1d3cce29081dc9e630aac06f4f2f8e9a1b62796c3f1079d11e623d84789e570df4795492587de2492795c22300e51b2e020822b0a061b2a794c05d00be0b5a36ec73f0db93c9e3b6808f8dc2025a046c08d002e023a792c055109d1e7627086c083830ae42db879d0e6506e60e0801d037111e623c85ce9e47169473b473785721d2439b47018f6a1c02790c02f01c93c7636c86e18f6a1b8278cc1ad03f93ba61c183ce91071b843da86d90f0f00e4785468791aa239434388de8ea31e1c3cc87508c4b189433b47179dd21c5a440c861110609a44404f1589b21262788c66f097d3c3626e8f109e1707a475d4efd809604fc06380e69df303cc1ae81629def00940dd4073808213ec365407180e600040384ef38dca1c340c34ee98f661d2a12cc1cd04b124be335892e8aa715542a985ce8eeb3c543ba4ee780620f3a771c10501c1130e33984c29d6719ac2c54e87879e362e1c285ce9787132c24c4bbf85560392374c73f0dd11c363cc870c8f071ed43c1492f89c2130a475c4770cd6137c26148e18126031c77148dd80720262469c6070c061312460c3b7076622963038603097d21be1da83b3074e3b7242dc4db1d0d213e01c806e90430304070481f9dee0382382c7990e09206620c814d0941204e21784be901f18fc32585ce9017095c2c747fb876a0eec3fbc29b053200d23f5c60b0b9d1e5e0208f0c8f231e443cb47e78c060d6c75946778c0619da3f1c2ff04011f3630a85fb0cfe1604330473583163a8a375c6eb0f661b5a183c735060e3ba449747c5883212923b4c76907611b6e3a6876c8d6b01041a6c09907ea0d06374873f0ee109363d286da82d3095c0ec858481af0934773880b02d20cac06b416986823b9c06b87c5069a1ad406b86a902d222923e2c6b5049a0f2c1dd87fb10891ad6773824d10160d0477380d70d6a0d366c587d486833b9c46e834d068205cc3e284dd0ff90d3677380d7049a0cac40543419dce1f4206bc0d71dce1fba06bcee70126035c0b283cb069a0f0c1a084bf0fc62f0c3e647e383021ff2367c67b0d9d0d0604880bb0126035c0b2824d1016138436784b881af0d3412680d709720d043f184b9049a0f2c1e187e711ba131404880bb089223aa3f3c6cf10b50d0606b84b9069a0f2c1e184c311ba2154427868f10b9035e1a683cb0786035c26188a481af024478c809101ae02ec47540d78cf6093404880bb177e21bc40583410d62035c06a88070fee1f9c17385d51de51cbe78582a0869b0934048834d0176202c353872f09710d3604880bb06991f8e36788e0897b12f446988c1104112f625e8813103112f60c0881e869b12f43f741698796024c1e184c3097e10c40b4424d869a024c04880bb0ffa09344078ef90f9a05dc5df835302c60c9c18c82d10fbe1fac12b82070fc53be6452824d069a024405d894f178711343f9494f87960f0c77e8355097d229604981651785203e04880bb069a18b41e583bb0fa21fee25187c4849b0d3404880bb0ffa18b41e5809307861fbc34d84bd129e060412686bd02ca1f3422784be869b02444528f190ff623741a68f1d07960f0c407837906aa13147908f23012202ec3e8843d1df13c8e048816f01761f32790cf1d07961fec46e83c3069a203c1bc83551e0f1124262480f869a12e417b819a8ff73c745df434d914a02441a68f188f8b024c0488f0719621f0e09e8d88869b1adc357867b1e3a024405d8bbf101e201c3fd85fb069a18542e986630f861f1c3e287bb0f6e1cec790430b851e046c1854f218c6618c42b087df064e0c5c3e887eb02723c7e147830a9e3b024c0b284e1114a02446c58f1981761fba789c2c1057a058a6c5c0931e2522960488f1909721a0c6c588a50176203a6c5cd8b177d3c666c58093177e13840b24f07826e04e466b4ef58f8a1f0a6c5c363012205441a08d8b0cf602ec475886f01aa035c3f387f705b6178c779c2a11e160da26c5c4b90d2a054404880bb1dea23aa5e1c8dd177f024478c48dd81261fec6c581531a751fee049815502b6346239ac30711b9199623a815d0245197e78480988973024405d824d9a822f0c5df80931de61f5432f8f070fc60934125824f1e3a1f444528165101e12a425c86650ff61f0c3e487c50f5a1d0439a8f1f0f9a03b415c82ed05be201c0f087e69e3f024c07980d502c61f9c1a98e910fdd3c760498d91012204dc66f4f1b8dda1d363da874c9e0f3bcc3ea80931e0d3bce0498ef29e3302ec3ea465f81263b9c32f87ef1e270d4c1bc82c102c5197e7738f131a821f44049816509522f0c6c883cb078612f440784bf068603fc0b1835906ba1fac3f18309049e081c32f87df0f860cb43e287e70e823a4278bc6ff0dbd3c3678680969e27024c6c8809119be0f2c1dd81350276388c788c419093d3c361c48f098dd21cfc3aa4f0786ba095c16881629e0b1d6c3d286ee9de736440a98d409daf0f9c02c809b12a73aac05547478e8e1d243e044bd812600b4015801900420f0c4a78165097a0d840b18ed70ffa06043e6494f8faa05e43fe48eb8faa05d43e648c98226021a395c7ad0e551ce63e28738902705e440948c182ea060442a489386ba095a437c7d11182) (ReplayFast.packedGroup 6 0xe2a834c0230115419e241816aa0cb02cc7b050638e9a0e22830c54d0b15417e1f584751fca417637a87689e3700f41f38f351e360e2a82dc18b033d416606282d6a0af0e2c3a987550e2a1b740cf800b00dd41567d584b2a0a73b140cf5051806a03440df504f8e223ada826c6dd00dd412e3a6838aa09313a42e750478086140c1c6504580b20f9c05550438dda41063a68ed2a07f10cc1cf503d807a0e24771806ca077077c1434ee388063b8a786c47702963c3281cc4b3083e0e7a81bc249015d0836122820ca06b151410e820ea0670914818c545041d40be0308381074e198a816c7511ee140ae12787cca05310bc29283a4a04f0d6409850258ece18c2811c0b3046e02927f6c15b099a3fb2810cf711fca1bd43c4501f82a202ba80ec1531e691c0e3ad8702a037075427781929fd3137424e4117822e3fa2743c6411f6a3a1a80cc0c702863f7a80bc3e90ded405620085cea0273ee404e4415882a3ed27b8c4cd1ee140460a1900f818e04c2806c6d90dc23ce2805c0c1001e039c14e81a0a01308c405f50078dc61d3c76941a9835200d2802c155200711d4091500189c612725dfc115177d3ffe0dd8ffd8a220e927fdc547041d1df63bc8762884b0fdc212840b11661df27fccf4907153d6623981531eb2048a7fbc1111e513fd601281bc9fe7154c75e477f822a043c16b47378e6e1dfa7f8c0390dbe1b8c3ab824d072a14d475d4fef9d4a02ba7e3c3811f8d3fb67f2818383061c343784feb9d523f92777c0471ddd21ee0a1887a810f0124043808b03e602ea7f4c10d05ad3f9e03282d69fcb0fac0ad80aa9fc7031c7f0c0471fbf106408980e09fbb10a42004fdb80b20f9c0a981371fb302ac75580969faf093c0574fd587a2194c20e84a49fa7153475ec0931d793f460f38eba9f9f014c0364fcd808213ec7e5cfb9012d3ea67d486ec9f930f5411e804d014d3f1e2a68f2c9f6f3edc3e64fc587d605740574fc38126031c06f81a500693f0606f85f701c13efe02082251f7b14047ddc0991f733c241c54fb78dda1b8404c4fb58aa2153c2e74fb3808209147cb87cc9f630e5412185130b113ebe10f8f478a8e062c7a34fad8436151c46e86e90ed13eae399878c9f53151c3994f6587ca3d927d3c1df00dd3e1e1f58f869f4b10ac7d1c0c908013e8605c81fd13293e7e01781ba8f4b1e9436b4f9d87ce146412780e9872a3c143e640e381d2006c0714f9b91ba3e6678e884e9f2f1bb47cac6e11f27086c04c4f9180163a8a797c03903ce3d9c797884e9f1b12142e74ee98db21b847c644798ca6190423c8ee90b9d3e3e7c487869f1b086c46e4f8b8a9a08c42b84f899e3a23727c3c15d01553e163d286de9f070f447c0c64d0ad91eb637386df0d9a3aa43d64f7f801602b2757ceaf1d713df63d18f7b8dda1b8404d467986b6189c33c4e9f87da3a7a79fc3e51e7d3de61d983c10ae13dde757820e9eeb1c4c371809c9ee715342b84ec187da3b02093c473024d3dc623784969edf1d547b6c6e9012d3d962808f649ed71d5c3a54f698866040a7b3c50107153d961c585190e961d5c1ca408f811e1d627b1c04b01cd3d86026822f01413d7e33584be9ebb03e407e80349eb73aa40554f598e0a1bc40554f578316083a75ec3f31d793d5612180ac9ea7018401a4f51843a09147a886ed01593d4638c8545048a1ccc009820e9e9f15143994f4d9e5e0e2a390c721041d3d2e79480848e431c843b44ec180a63b027a4c53b00dd3d1e127820e9e8b11bc3b44f43831a00d23e5c73d0f953cc679882d69e831bfc239812300221bda79fc51907293cf602481f301093cee063812e9e7300e404b4f378a8a1bda79ac05301553b761f8839e9d3f014c12780ac9d23014c05648eb8e8e18ca43dc0c701c121be12280ae8f77151412282108f7309243e647b582ba19943d9c009015507de01780de83df07bc0fb82d68f5b02b4005820e8f4b3aa43d1c2450f991e8612280ac80e70df403946cb86fa1b2a261c3f309851e7e2ff887a8f2b0864776466387de3b72101c09104050e261be8388871b0df41c6438786fa0e1a1c5c37d071510962ff84248c1317fc74f45f98bf21822213c5ff084d17ee2fd86628cc317ec330439186fe0e421cbc37f072d0e561bf8394854b0a3415242a3851a0a8a1c9c37f07251e2e19e8e908eef0184437474987e623aa061c74901851cf63a4873c8ec31eb43b0473f8f5a1dda390c73f0e411c1e39f87068deb1cfc37a47338f6a1cca00ac7b500291c463da87108ef31e543bc46c78f761b1a3b3c7bb0f711cee3dd873a8d931e94364475b8f4a1d6a37bc7b30ded1b163d986c48ecb1ecc3c545b78f4616da3b1c7a10b6d1d863cf85b687631d941d8475f8ec60ec2399c76107611be63b383b08def1d7c1d842b98e660ae2061c6f901851b1e37b80c2802b1b1c00a46c98d920052362c6c500293ab604981648f9b0f9c756434b86961f32416c60510593b963018ee49dab181476a412d812604b2098c093026104ce0498132874b0e041d2439d87020e724fdc2e713f50c4e14b83128cf3180c33c46758c0619d2097c093025d10061c18400814f024405340a181220282293c6050a4d14ae302852a8a4718142914e938c0a3a4a292c6050a4914a6302852887470e041d1439f87020e7a279c38509e5))) (q (q (ReplayFast.packedGroup 6 0x14fc0f0893ea31f085c1e683bb0ae2085c048802b00324644490918ea323087c1108d14a31f02446fb8223199d0d5e1ab8256a31b036c412518b84c609fc1b482e310e1462645f88a3128d461e07981629df3024c77c4fe78bae3f9a8c2c1f30375460e68a8221199d17ee34186150bf546062ee82a0a2ff00ac00c822d037d45f61f0895392a63ce28bdc7670f513fbe1f68fef1e8d1b26364809885eb0c8419282f4a2f3100c1c6517785a20982806c61b0bf524ce01c8053201a01ba483c4f51f95223e4838122897b3ab425e479187ce1e4217ac2f5111d241e1d580aa907b20f44998493120d45d632c85729efb0034056484584363df241ec83d091e124448a483d907a12344224853895612bc42947fd8ffe1ff401a48c9808e2322308c5e70c21456e8ad84b2a2e71bd43c9506983a207ea7efc04720d23f7a8b8c13d013545be0a480e0a2db012415381f5036d45ae0a791629d73062c75c46578cae173a8b4c4330a420b5a8b3c13f06ed44961f59124a2c701348b151658b9e154c1c290b2a2c708e40534f0d87a63c3289bc42f226d45861e3803480af015c0ab80aa9eb73d6c0364ef7802e3bda7e8c03b1fa10f961f2914ca2bf01841d0515d89d2148a8adc7930dea02aa8acc6e70d9a3eba092c47302a604928abc21f013102a60a981850e161c243808ea9015e02a41d580090245455615681b69f6307b40c681b69dcf141c28285ce820f0f6c0834ecd82b23cd275dc03d0eda1dac3b7874d0eae093475d838a9d8f024c24383111dcd1d461f387508f23016475487571f6202b22b2c0431d9a1d4c36687910a06062c11085451d8e432c2b2829d060a18b419c515388e604e40915151807a0e22872c041071140e623787651d5213347f2815b00a240e23a8c7571d5201643a880ab083e43928a7c0531e5d453602a8394a29708a404c4799826a1e628a4c13d1f99451e09e8f6d89323db43c45145890610d40668400a2871d3c1c34f179e2e025a331c3810cc54506327856e9da33b4404d513f88ee41ee1e8907aa27b03bc304440f891a176c2074fe785c217e2031c0631fcd44ee1688200a2731ed436f513788ee0fbc25f508f80a60f84847806ca26b14047e55133805e00740724f21809e3c840df4f2d87023cb2375c05307c23cd43759116a26304dc8634ee79dce04c27fac0171fe944be39482a28243054c090512d80863d9a895c04f01ca00bc0de512987ce1d42893c3e107e944960ae8f348a5f14bc4e65123829a038a890c5d50bf143e687c8d2509f634ba87cc50109fa352a84ec3d321392a2687c8a890a662a1a88fc231216d44760298f5b00dd1b4614a829b0da1446e256842481eb00f47a6911681e303d40788034a2330e2c36d83f4a22f00f4036511580820262889c3e101593d8e14a829b1ec5444632884a08f6b1bfc75483eb0f693b1627d838a83470e2c76281a2a21f02040fe4fcb80823f2a07dc0fb0069443628f83a4a2171694884c5b11c81441e02980a8a20b185485d86330ece1f1a881c4ab0c1144061f080aea1ff0f241db856ca1fb177415086390da61f0287dc7390f6d43e629f853515ed197e020865f071143de1e483bf21eb18143018584a1e701640298c5aa1e3014c03750ef809e037a5cdc4fb09fa2e6a753cea70cc943b65be87cd17e1416602780e301c20a5482c50eb9e52022a874d0e90a7614fc57950e9951214e4542446b88760e6423550e78ab21bda4a9c05312a543960a884c0a1c71ecc0914ed19da2125a870c46f07ba1cca86fc441073d437637186e10e9e1db41c483f50806131c25044a780b20e52250c4a1076e129a86dc477085e3d7a866c6e11d52433404b50d980824242811c0452045435e32e84b48ea301641c9449b8ea2126a86ac3890ea2125a869c3d506ed434608882a98552037a867c6e70de60264866c0010155432e2a282128ab7156c24c50c980aa0e4a863c041012d43161118962a0470f54811457783c206da2b7c56f077215da861c1cd03f5188601a87f703a60b5a30fc61f0c420f3a860c017004a06fa85fc61b1e3d42f62ed84930c6542ee30a8660a173176c17282a090ef175434488770bf114de29b8a89150e14bc5424537a17214f429b8af0a1732bdc2988af2a16f15342b950b58c3a19da5e1c46f178542ce23b83f3079d42c601f90af84560262856c001012d42ae04c800b1f313a6e3358e9aa15308bc0534f27827a3c9c83f507b89c641ea853c5410c5a15ca852c4011f69080e0268202a147093481e5027a04e3cea083c055007a0df436c87590eda01b41c983f5020e13440be80970f2e1b8c212874f0bbe0e2a43bc87706d1428626f8f5ea13f012c84ec14b014d426e20884171f6942662419097827e3cea84ad093068241fa849c039212304f404b508f8d8e0fd27afc3f31ebd3d6e7ad86d6a11b11cc24b46c98d921b8a845ceab1d3d422626b8153210f0f8484183f4a10b1bd43b850838ed63aa479a508182a602aa83fc4d707e91b1e36e877085731b1c15c4ebb9d760e5283bc3db20ed1cd610f8734a0fb079c10f8ea2a0f7193424e50798dce1b7c38a8757072a14d4296819ea0ef01547f88096a0eb11cc3994ebb8a623aea839cfc10b9d1c967548724a0e3137c251506f87d6056c057506d80861c5c766506b8316010c2808eb71d8a) (ReplayFast.packedGroup 6 0x4612090c4e91d25001e604800718320ebc5ae83e102421b7c3b5819d172a04dc8638bda833b050c1fa84c709b6308c20c911082432f6c0038c19075e2d74149829106fa01043628053166a04840ce81371729067609a8fe282430ebc5ae804105260a441be86c500a62cd402380071832048480c8b9482431bfc149828f0241001e00383af16ba06741d78b5d17b601041be820d17760a4c14886f90d8a1dde36f90d88df3014402c805317e62cd40f986c9874e3bba109c04f22a9067610f8baa800f0ebc5ae80070dc23a82003c76d18420ebc5ae83e1051e0a440ce85410792084c36686e7219e026404d8151000e04d479d86f9023a2e520cec3af16ba067475886df1e860ebc5ae829305220f445ed8c1906fa010436486c517e6014c59a877711de307a7a1c6e30e9e15c427a8bdb1dff01041c5420d875e2d7477f86e70d9a086c1064eff875e2d7410d8eb1875e2d74750c09900822f6a3ccd0e50f32431a379c37d0f2d0ebe0ce804b029230241d78bbb087a3a821d7cc09033a1bcc0008037075e02845ed80b3007a2cd21d7c3e1075d1bce0ce86f300a62cd405980451b07052405046f387c20674149829100960ebc05383d317b630641be86c50ed641fa1d7c293026a052c09f8c191eb22e520cec19d17761bcc59a805318120ebc5ae82371843168c61043af842e237401c821705260a3c14886e70dbe1b3436283af042523860a188e08de706745dd86f316ba085c1478291046a08b46108bab219600fc3668d828de7085c1478291051a408c1178c211756432c27e871b0e2606840218bda8d9301641bf829305221b220cec217041a1b3437386f3000206747c98b5c833b30240ce8bab047a3a862d58c20833b0a3410b820d0de6000438d8713052207940ce46f3842e083436686f30f420f84604420d851e0a441064dbb80aa445a6c5c3db2299251e23b8fe8828f11f40a384a4928708fc052493f80923ac249dc117011524ae0898fde923b01047c9490b819e00d2477c3dd09920fd246bc53b12651af61ee86bc919f014c7f248bf8316140483e48af8daa1edc3194073845201ca451c3831b15226601e8223200e0262445c531229921c60f485871da5216604c8feb0dbd215e121903a908300e43c38f1d229520961bf846f07c61bda400cfeb0ed51d161f590388e830f84841907e8df7414c1c546bd89a20fd231fc15b07d61334237915a8c2b031c09945fb87c241fa2f0c3eb0155163602580a6875b09141d687a08b0f41343aa44bd8b1a0f042c3443d87aa029a198c0c702590c261c080651e850ade30c863284cb176430c855d0c6109062f082a082e312b489e416d891e22aa05ac0b512860c2433d826511ae05b44a388a30d4a22fc49f824105ce1d143d585f90bae14fc29988af10e224ec19781d11116081c44c835f10b105b618480b5128618fc13288d7012605b445f831f062621041ac817082db099446b8343061219ec04982410c361d0439c8ef5217e403433084a90af20adc44c815510ae0d748bb816c856f186c184867b04ca235c1a182410e823bd42c0866084cb0c2404883751b75090619e824112560adc05a894302fe10f442088990666099444542b7816a250c184867b067a1e2c12088af12560cc40bf8840816b0c2433d80b5056e235c35686af127e24ac2e984bd0f7a1eac39f85f905da20944778459089a242c48e848d115512f605a8309056e235c356893f0ba61abc49588a3117e186433d86330c6212442b08841064e222a15bc2b7125612f40c08824897b0adc49580b5012605e437d8856887b06040bc88251df2215a15bc0b5114622fc19e83090cf61aac15b8241127e1d142e981698f5617e205ac1690c5a0c2435f80b51132251c0b488d706861854184867b09c20adc756885704821d0477a86610bf615e4258825b123a098c21e8447121621dc49f424186120adc33d8091097902d64a3816911ae0d0c184867b012202d415b8241097b0da41318dba856f0b9c172893f08c2209205ac30902d218b435e892b11ae251c30a867b016a0adc172882508b6113c485891d1d42440c134c77b0f6d02d6495826902d2235c25e8263100202440c080b500fa209225ec30902d218b435e892b128e235c1a1867b097a242c1b489470c2a0c2433d87430ece3a8225ec3cb0786110422d84bf097909a6438816911ae09a4171894706860c2433d836904831d0477a834a82d305a4120889882d30d440b4827d100105a61e683c302d2096a120c9470c5a0f341dd80910ada0d2c3e38eff119e035c133888b0642090445781950bba0a92467c3750613006401483090d9e250c85789470cfa1a0449f892b03c2118446750af8612066c85782f706aa0de4184819b215e0a0c40050af86121b3c4a1869911ad05c60b8885686130c240488dbb81762002184d18f11160c24400827f232245fa184d18f11160c2446b828110010c26184833d06864622184d18f1116464c4578309065a21026c1c6e701310c266c19193115e463c4458dbb0e861d9c197831d128622fc18490bd121605ec8c64dbba31620026c1d193231e222c04980911b0632f411a803f031636ec0d087150dce42ba8c9c26305b60da43a2872b231e222c8c98841066646044a15193826a0a8414e80190052175c2f1893f1216116c06f519190e2)) (q (ReplayFast.packedGroup 6 0x487a913cf2b06fa49ac7e587970806489a935c419026e48dc8818d20a44f13d491390f8a4d30e2c27a856ea4cf0f6c1fa52658c42075c16b526387a215bc8c4890709452dd65b98b750b9d498611a9140a4bf0f24252525d87be35c2900c5472401496e0208f1ca4b337cc8178dde920f04d44835257826e36ba92ad0f109ea3d32929c15322a5494610f8d7ca49f087c6f6524d822646427f1cfe3043e35fa925c2ad042600bc924c11301bd491e1f0804102de491692083f4a487087c6f2524182e605f47ad523f898e0fd2912c041244a077c878523d8cb20f442ba4857a1e2215c748523b80a643c41f08857015948e64778d2ca46f087c69750d787da11d40ae90d6a46b07cc364c0610d913fde02380891fee0232324c5130c9148ce1aa858aa457094c9154fb9845a010490f920d026a3ee2918c1411e7548060209200a45f0dd4145522d852a0a640db522b84aa0b5a914c38b071213d42019227809e08b4156814d238d0bbe14a82eea44b010490682ad042613d4017838b21de1d5408286dd1f9d488e116915aa44313847af4f1d81321b843b686df1d520f8478e8f3502ee449a90fc04f055a4834109802f031e3b84073521d8eae1b7a02dc05b0849486e27a8ef6a4330dd4142416f87c21db43b5876f0dc23aa41268f391e6a05bc7e7521786ea0a227fdc489079d1c5e38b8ffaa42b18b419b5155845a4552909c3eb0ded3d6e0298f5aa42300bc00e80e6a41f42d42c54f1d91ba3c747e7520d845a308a7ddc4f51f75482e30086030d81482611188dca2d30fc436186bf0c1e19b4031839f22d20e82903c0630cc548163aa86e92229480e1119114a4030fb48ffc24f0f5b1eb404c4f7f81321b9c36f86cd1d523dfc81850638806418a78ac2550cda12f23ccc6e10e9a1e62488c417122118be3178f149e13010424e84a3080604d47845191855a46427dcc09d09ea3ee28fec1cd0fc544460a691109d8b01047625005867a07025dfc04f177d220e02088831f253c5e09b8f17200947ee1c2818f006947e623e8132a00b04dc80250e7a1ce12628fbc2a7060547d6089919ea3e713d48ad51f18b0612fa177c2ef05ad47be20c9102a3db140437d51eb84362682159c41b056603928a8c40322a147a615580e2a3cf0f7c64951e5a02e1daa8f1c37d1e9d47863548ee4a3bf05241569195005e43ba75ac407080a3ad28eec2ad0292013407180e7020a00bc03881df232944ae036806f020a077c89551d5882647528cfc419233d45962378f4e8c93090c25e463d8c7a19248b251db88821ae28ecc5210749475e7868e24a3ab03247a151cfa39e1b62838c65120e1474e10b8eee885310a47af51b7809a46da838c47720e147467868c908efb0fdc3be88aaa39f1d3489651cd8cde18aa8e5c3d3029612928e4c04d0472052415691c781ce471601781bea01f04fc80751c387ee07028d4c113010941b68368f56822304448d444b388ea3eac259506b843241aa8e0c719206146fe14a8299037946f61ed83dd1c1546ee14d829501c946e626b8e1c8f3b19ac3ce51b78472360a8dac59b1c5546ce14a82990b7e172c28481bc821b011c08680c501c146c60fa81ed05ad46be1828214a35b050409851ab81e60b5a8d4c2ab21dd469e08680c502053d5e2a282211ead46963948fe6a347168c66d51a1805e06da8cfc2ad22450d9e2398366a33b140c401519b84720ab40a48338a3330ab419b43678272125a0c2c36709a606128cbc0c7028203828cac239042512ce0aa84750965464e063813f01c14646063814121dd415623784cd20a918562418614a02304fc19841b588fa40420d4c1b503513e7e00d8f9ea31f0a5414c81be9f4f01447d38ef6a31b11cc09d8498a3170e041d487f4a3130edc1e485729e13027478483889d4308d475051858c0a0e927fdc18b1ff545fe09e8f70a2ef0f442b683c909390f061d983c09d77015475d5175983e1af28b5c3dd08ea1bda8adc2ad1e4206e408281df00e1405e2378547202d222e371824d0dbe1d5c1f1888b1e4945560f890c2a22f0a5414b8338a21b0a6c14b81309eeb03e407990ee90b7134442d4eb7808208947ba8eb6a207031c0a0804f055a039a7c6c4871f19439632c83d10832051a868c42b0b9d430e15381b8946b16e42e2850c942728d429f8a12a17f181c07f82d682570cdc095833aa15f193c85a509f850e0a2417b81fea1070dbc142507d8bda143283bc71b0e260682829c76d0dc24362826c8250ed540ee1c586db8db623ba7e1c13d1f951bee02186fa90ef0b9c43b4f5982723d622f1c04f1f8505b62f1816c9fdf093c7f7502987b641fa80cc03920ed3d960218f64a01b0fbc81441258272049241ec1351079401e02390d09fd70bfc86140c38526030a3ddc21d0f75250e1ea89429f6301247d844a787ce129a7f4c34720193f7e1f8910c9fbb0d1c85f4f4388fe3f72777c3d3213d3ac61e9916a87830f042b94ea18cb215ba749c65907a208d42b94c23855a06e24f9c9f1138a1a544f94c2187a245d260fc6db071530660a18fe2981303cc0b54bf38e2a3ada5ddc659028d2eae36690ca972b11bc2594b5d8dbe1d9425a4b358996435a154c115055122262fa85088df304f486383af8dc20eba274c113010d0ebe3b685fa824f0a4c1478126841b22242c2419d8092) (ReplayFast.packedGroup 6 0xa6c096906722191cbe1188b6a8b8f0a5c2e381b5170e0a5c0da8b65058a0b1c16482bb168a206405b8b1d24b6491c10b8857218d171e39785c716862c6c5b28b7b167a024c3b88b7307b641fc3b686e122e2085c10f8b6b16cd2d0e5a48bd307c217ec09e876d0ed61b84754809700022e6405545c7852e171c1f08b7516322d0c5a980930bf61dc43b58b4b1d5201647f280ab16ae054430a4b7587c2010437c8b2d171a024c3b88be900b22dd45b58ba5176f087c0c5907901312dd602c83e1042e08c404c8ba50b9b062c83c45c78b96171c2df85cd16362d945bd8b3d008e024c829897f16e91cbe03480b7177200f4397821704622edc59e88bf16cd2ede5db8f1d16a52ee65b68bd3176f0f8414b8741212a2eda397c299052a2ee45bd8b3d027a22fc7e58b6709ea1cba5dcc03d17722d4c9238857012d2ee614b86f90e822ede5a1815102b618545ab4bb1854a08dc5d84bb59fca05445c24bb18292012c21e4bad89ae00f45b285fb211e012c3b681050e9a45448dd4b99852e0a6c0a8815302b62e1c4d88bd4970b0a5c14d8b8d1362305242bc03907c21b7c3718ea9049a215a5b5c1f324a12d1e32c9116963f172c16384c709b62f842178f5f2019277e1e88fc6936b168c5ac497f85320a6c1c08f528ee30e0414c829b008e3d4a152c771176e0a5414d82a5163e011c40c8bb511de1a54089876d0806037c3c181351ee1206620c8694854b1dc45db82a50b8e0b1415d82c9052e01a44da8bb5036a2e140b3815509c610641bc8bc10cee206405f897f0d1a263240cc14b1ec51dc63b88b1f10322ed44dacb6b07c20a5c84a8741168e05440a99011170926ce09e91348ee32e641ed8819176a2dac83f8771052e0a6c37a87070f6641145c281511363120c099481989ba0a92368c04b02961b4234ac047022646ea03dc07500f61fda152c2c5057649244ef869506f20a9426b84d110322ed2475c5dd056d0a9616282bb06f219ec5a38297052a26dc4d988eb13ca18642ee89b5064e269c4d885570c621ef4395821f054926d64b7813d026e2ed48d68b8493632ee411189a691d719441958bb5027a25ba34ac9df168e49244d888eb176a135c09e896f0d2a279419989a70b5a2f04327822317711cbe02781be8d2b0a544d982db052e26dc2df82bb0e5e1a543c5472f8bba1cba475d24913620a5c14a848b136a26dc4d98bad0c3217745d888eb0f152ec62df82bb0d2b19ec34a882913c52eb64f286510cb22f042d38bb8936b136c2688bc110332edc3288477103126c614b8295136a26c44df84db09ae13445e08bb5176e19444e186190bba18cc3db8ef51fd22714335859b17792e668178bb093bf492476c92490b9616fc5da84d70292434c8db8bb91732143c5d6850313bd492605d924901794a0611f843ca4930a5414d8045029249228d6c47d22190c460638311235949fe2019102a33308b48cc527d8daa1dcc206452589da149273dc5f50b9d39d673a84cd1cf549ee3a68fb8a23313d488c41f780720ab402780551e4a01b40ef810503ee084a93cc7591e7d360e0258d829d0f11dc1e8841923aa251c3298e869ed73dac79f52779e7e4874849517789c619341e89177213615b293ac4f522ed49ce326856e9e7f015479f5271928e3d0c322526f818e46b2317c473027218ba935d22d046246ca934c59b0b2239022bdc47502aa04dc1f48f17012e004436f876522d615ec25a52599e821e0292bc221044633026c1c2331b052d165a28b4305ad41f61c283b5078e15cc83e8570a4a3012491652438b36333291bc5ad1a2d489e2b9856f0a9e143290bc13d24ad3f860a68fe0a3e7087c5d351c7826e04f492850ab80821d349345053a0a640a2781c235242d1c5e20c907a8caf1c5c89646458c8a195a42dc4d710b528f626c8e6e8b8317047814a3b947614cc51e4fb9855a3ee27dec6ed0dde1d341268ff89f73013c8e348d78a5a129a3cbc8d71f7a3ee48558fbd045a1e5a855cfbd11ae42ac7dcc1f31f7142ae7de822d11ae3cac0208c450132197c3718403049a1d3c8f9838a9f7b235c8558fbd244d3f8e83381309f7b3cac7de432d865a03927dec0411f7a01046f280990dbe1b8c37087570e9e1db47f1838aa44f235c79580411f7a34ba855c8d71e56010491388d71e5642aa913c0990dc609343a7838b225a14ec8788c56a15701046228d2f21f2079c85586faa44b16b464c51ef88ee24928adc1f103d60b5a46bc8d722b607cc8f792239f9613d490651ef842e04d4935515b91ae456c10b87968f67054c3d991528f2f3cac020837d23de48947e580970f2e13d43718403049a488c64586f919054896156804f1e56010409a9227244a1b643a691c787160e2427a8403238d489e09e8c8aa3df3cac020814d2452487c3aa81df0dd21b748788097026e47bc6264fe38d7a14b4253925891af456c913912d0eaa1ba42808fcb1e56235c7f190d9249d3f8e09a81371fc5444620c9110a44f3cac8ad804106fa489c04b87970dc2100c3b68de50df2449c6f684c709b644446fb52279e56456c46b8135027a04dc7f18dec91af087c62b9243248e235c7e54821880620828adcf2b244e35a491b813d1f9613d48ad8c4524db07cc906515b9e56489c6b4837d027a1e5c2018fcb09ea4364371824d246e085c8ad526b83e6)))) (q (q (q (ReplayFast.packedGroup 6 0x16562ca8e2c9dd7386c6a08ed580b22002768cc191b213ae63a88eb387921e42748c2211e8d307603687990db1305e7e48fef1b9530562d18e2c971b2e3404b4417882e251a52cd02f1c2116361ea823f0b1924de7a78e2c9253296409d91389233473c878487f827e3f223a3ce2d0b46386a132c69906d21d1c132485d8c3218c487d8f1e8c6b18d42d9863890ab160c76a485390a624dc48c84b110a9214e4298929095a2172431ceed1dd5217e42f827104ce218a42fc85f04d621fa400c8010d79300e05e8eda8567013c1594bf184323ae22a7c5050a9d2fb60639026965b0f545964be980ba469a5eac0a91805041e8298106979b013c8284bbd8006402a5dcc24d0e9e3fe25dad0390c7e1b7c8564bb19d522b7a5d6c053049e444a5d3c0411fb52e96063813f173f120c0a8812e90df1af43b58ea907c2056c43748c9874e2322074c0590cd60fcc2c585850486144c0744b9182760fb40a98f410dbe424400080031eb12e3636f86e30eae1d3c5c4c4a70a5a0e2a5c2c13f01412cf63b68b3d0ed5153e0c7851f0a9d2e0e04a80be96fb06cc0724b7b847a15c25bac20d04ad18962c2820d0c492dce29a84a696db0fb481b4b6b844647fa311c62306252d9e7829128803b009400e808890ef08941148dec84bf0d7412f4343868621da5b2c0411ede0e325acc4fd19812d5e27d8501199509de12282770f41127e23e8143093d1e268bf813d20421e2400086e921210c46243831096a746242514b4b87e616225a4c229048a3dfa5a3cea504292d1611f909c967b1c0475487b286ef05241bb4b2f88fe12041e483f30cd642dc2b885850c8e4122596c23f1647193c85b4b0f828a458a277c1d509de149a56fc15320892b7656e8adf15b21a345874adf8d161a8c56f4add8d3e1a743428adc9243013c4904b1f8cfa270a2a7c54f09e52c7622b90de963747043764b1987a2193485b4a598276025a425c0391096085c78e4a0387b64252497c3f3125d264e02690a88bc3014c2f04991932609b44c849b581522f324d8c3e11d2125f63ab84a6924b0fcc759485784364802424c54d07a242ca418c21f1f3506f616382bb053206f23ebc24d0e3d1c9609b88448b8f01047e58099026a437213bc72504ed0a960a480a6837b0a5410081b6823f3a947ab40a98b620a94054811e824702443eb411f823e168c5be411f823e06f40a9813722fa048c41885c7218e2c82418c21716d620c41118ba6906308ac8f947f78eda43343b54123858a0b240de811902c6047c09b815307c2026c36f86e11d521bfc3da876d01564114004812308da0fd43cb84c7179224945ea45c7837a054c08f81370dbe1bfc1f08ea901560024091846d00a24114370876d0f6a45f45918b2f07c20fd43cb8b1e837b047c0de837f00b2215c3fb8831163a171c59847f790ae06f402c811f07c21fdc36f8ea9109202aa3fbc7f7013604d45a14849823e1e5c5cc45c787c20a5c14d8b43026a026c36f86e51d523b3c0558fe502a2171c09988491709215e08f82171096088c5988b6b23e5212e04a83e100d200e405b816f10ae0fd49208f38837b047c0de884b17222c74426c2231061212e0a08b42909311b426b90e6906300e478e47f7972242c45c18771845a2daa2e3c297053647e20dec11f0b8e06f43b88b90837b06f45c3877181261dc20dec299052a1fdc41885030ee200640498b8303e606f2418c0b50ee11fde2e585bf0a11171e5f88f2b1791047e2e585bf023e26d404885c71092212c059804512fe25ec418805100b21fdc5f88b9f0a1e46745e44831812201144bf8ea907c20a5c14d80ab1fca05444188b8913622fb2418c3e11d5202ac0a88fe512f60dfc4268b9110621db43a68b831d962e1a4bdc22f16d5213614b829b026611b424186f70a8a3072425c8491d52171c08f83e110962cb40298bb51e69212e08f89b50b8e213409f811f109626d2426cb43171a212e58e8bad170d21262e389b5023e1dac4248b430bf62e32424c13f0b462e42419c13f168520c6048804512fe2e348148b888b8f1b444da411f823e171c4da47d7808a25fa2e3c5a3182e360c05990891661047e368811e830f02cc76c411f96b20b14164811902c6054c1f08297030e206405b8b190fae25f479a811f07633d3c3764187829a0b14164811902c6054c418895f106602dc03d8a0281530a9416282c91762171c08c8163030e2cf44bd881902a60f845a984d708e62c6c05482351092212c03d8a58815311cc0a982970152049442687050de20ec410480ae8153085c239813902a60a5c14a820b040e3d04054878106c6485424c4b1b852e1f5c3ea897d0ee208d45a58979208a082c82e497b830e2cf40a983e1058a0b24163811902c60a5c05b8b190fae25f479a86f5046a25e4105820712f609842a68c2116a611cc3b44187830e08d4386c14d168d125e0a6895e830f04dc0c383e102a645f43868097092e1b7c5968ea90dfe1eca386c001000601047ac8bd2892f0f8409b8fdb012e1b7c75486ff0f6a1ecc60a902f17d1061e09b8b7b09ae11cc24b8403046a061c34a8b1a830f135c09b8297052a424c37186e50e9e1c34767918d0c5a0cdc1b18187020a46ec0278b6d225a2d9a24bc4971da21e2410b821f0dd22d9c8498b6b1635171e5d885c705492d0e16282c9052e) (ReplayFast.packedGroup 6 0x341a134c2ad019e0c8419180a1137626e418a8ded198e3bcc6be81372189066613480d906d60dd4226845f137626e41908315064a01fc14182ad03322bc4177828f154a1a0417a8df08d030c9418a832108be113455284fd08be3a2c17ac2f5150e2a74542428f86d626ec1418af105de0ab41ba89b904ba0884745819b150e0ab44dd89b906420c8c50b8d07014e0ed4542425d9bda37c42d38de083330ab4141836b06ea26e41908323064a242c4ee89830332097404880a7076a2a7c1778ba909f62e7212ec32506462774190890b1306066415689b906c6041412e855f09b237da12ec28f1b220972147c55f199509a64ea8325062a0c8422f844d0646262c1348e2f051e2a6c4dd89b901b202841568876851f26944d6899f134e1a046d689af0f6e12ac5794269864a0c8c22f898b153611344dd89b906420c5417982cb01b20de4050867b055a21dc4d489a5135a267c4d18dad0bfe0fdc2ec828f0c321ef4457873f09ee10220b8c9a5135a267c4d589631346269c4bc86190d2642f413481708f571eac39f8aa1115607f45364aa595762ab45528ab9156a2acc30c85d511561a4c31987790f7d2a6e06c832508be26ec4dc832106460bcc1568aab153601a40678abd1c3e15946ff4abd921627740cc898303f220ec05388629557117c6e18dc71216157c4ee4a9b88be2aac54d845f157a317c783c0bd13152af622f807f13162ade2d18e1e9557117c5554ab18b46318a555ce031bfe13f44ee4a9b8a0227747094a17942e290e115924e942f088c6f649dd93ba290a485c90b142e2ac455b4a17892612445554983942e260c248848d1429285e54a8a9b091e2872340c6930d022af243bc8771a0e089c66349839306285a558c48f156136b64d6899f1356174c15b485f8562033c06c8321062a0c9414a860516220bbc0ea8dad1e0e18ac4518a8510be035a783c3cd22c136b61e583c5006932fe022909c9377044c4dd4bc18436218a510c1cb05de0dac0fd49bb93120bcc22f8461052a0ab427190e913760dac74c8a8e93772f041bc498986460c9406d84a0831b07b40c641cf855a064c0e74985930a26224dcc325064215ba4dbcf0709c9263661581e7197d262e4c68a20930b26144c5811b12de1a4c4ba498b93761a4c4db4985930a1a4c4c5498992e626e408d8988961725bc34989729497335c10c8cc69493341409b8dac9487292c521848d149120ee1dd83b503950d161e683c703950c2e1a2830a82d305a43de4839907220ec01a4b0192d617544b94aff8baa176c5284af39dea3fa2550c2eb22412a3e5798aa093bb277424784911601277657f84931615276603e80bc93ab01fc05e498d826a27544ec4983951e124c54d44b1896227744c684ab1305277625684af13b93c7e1a9816683af0d440eb82ee9e3b01941f891d8831b06340dd4b6b87da150c5b54ef39da20cc251fc3b924bd276e0f78ff68963279c4ed84b1130928e630086030d7128de51b8a3f091a28e2776ceed0a7e14cc50c4eed943614d45264eeb8ae646248524ed186a604b2743c39d00cd38be301835505dd38b61c0852696230d4430281d905dd04b6096816295ef14e44e74af38a5a14e457b4a9d89ea14e454e4af18c0a2a1a550caf30a662bc254fca85150d04b67f1812c950b07545424a9d90f214ec4a04a87953a2a8454f8b10950b076c0e749d5892612444ea4a2b94562a1429a8af0950b2a14515c52d0a762a1a511c5730a1128864ec896f091a25aa4ecc97513b2123c4f2490b944628ac2468a20839f036448541cb839e072a12fc1cd04bd05be01c816e9c5300044004e23812a02ea5dac3eb1769386e37a88ce9c2301647ce485980822162445c88b1f95381e0aa89809b970f9c89480e9083e0f247af4d91a12604f47794d418e323d3c123801320692db60ad8b6c99bf0f843a5874f1d521d5c3b79045225212b41fa41cb839600d2251c3d108ee193489f84a3080604d43794c67855a3ec260ac37d202d2f1681287a88b9317246e181e918a917260f281e718bd17162e485c5091129a62dc85c50a1d297652e858114d113c601981930b9217142788ffa953f14d454f4a9d8a7e14cc29c8a9c8b1b05242c64bc185960af40fc4b3d82ba447252cc05310e300f443844b98972386a2bdc3e1167a17ea25ccd41097215ec7148a591e1a388a52cc3e1097215ec71484d70bf61db43b587011d521ecc6c88483212e0544843904514b2319a25cccdf1c0e386c25c8e230df2350225cce1b09720f4460a44b9978212e47084bc19c36337c20c8e07008235047ed8d9111c2127c0a884c70e8f41148429266897312e42bd8e2907de2f045e28e870e8d023e01c808f094d305e3a690a28af735042bd8e231c360f740ad8c1719be04f43fb907e982f15ec7118e1b0992350425484e5182e364409f858d1829305e0ad84a9023204e40b28985140a052405d493787d604f45da457b8af6386a2cac1371c5915ee703857b1b221af43b686e12262337c0a586bd0eda0df423a83dd126e1af43b686e10e9a44c48968cdf1f92372a2bdceeb1c2215ec71784b908fa277c60a457b9c3613442bd8d91182e16546334c178af63b422cac8e102a2386c8438d408af7055470d84d11c0e165466f80410af5165670d8eef0296085c6a08c170b2938b63da86df2261)) (q (ReplayFast.packedGroup 6 0x6bc06c80cf03960bbc0fc85c300ee073a0ccc32508aa19ec0b482eb062a2b443578b0909421e9c17a819916090bae17a8315064a0bac569830b0a7e2a02185c325062a0bac46388c506ea05c417981af01b2033c0e5842485d71abc1b682f5064a0bac58b830b05de18142998b14884b044c0fc430b85a60c944ab895906422afc17980d9019e18841038ac885d705a408d86af06da0dd433d83470c360bac3d3830b0cc21f1c39d81391fb90c2e17a83250b0215f41858aa1158e2c44589430b82e20c94179830b158a2a8c0d781cd03f201f44f6430b852a2c4474c8a7885d71ce477a830a83330bac22f85f90baa174c5714169852a0bcc191832105ea0db40b48a290a7e12c4507416983320a541798325062a0c8c17a84550cf60db43578169084a29542b187a70d2612c450e45638c360d1c77a82070cc228c42be8b11149d109630c85610c622bfc2e98a4483330c54191832105ea05a40cc81df0ac614fc1038425145d1a4e33d845505ea0c8c1928a511542291a2b1c53f145106663db8ef5052a0bcc192831506460c8433d836d0d5e05a42b18199145a283c1a390bb1d3215f45134563943a295474c83470c3619842be8a4e83331edc77a8315064619ec35781690ac6287c0cc834721762c442be8a188ac70a54179832305ea0db4258ce9908be28ea0b4c45f1465046e17a8323062a12c408d8169142510965888eec82d312c4357836d06ea1a4c0b44199840e28420b4c11b09621abc33d845505ea0c8c19281691436286450a8a1f143a17540cc416982361abc33d845505ea0c8c192842515fe29140b48a46884b14fc5268a510332294a08dc42506ea0c84191811b0ac609c42b080d9055a138c70f843d06611a4e30282ef03b6217a2b1c11b05ea0c5419285630a7e2b4a2b1c11b0d5e19ec2b187391dea0c2c17a83250d5e14fc58b430b864a0d1c30d830b1fba3fa4330811909523c7c52e8b110afa299a2b1c563023619ec17a83250f4e2a8422f8afa8ac7046c22a82f5064a158c29f8b048943186c39c8ef506163f747f484a114c9158e08d845505ea0c542b186818a7e2b3a2b1c11b084a1abc33d845505ea18640b48b070ac218d43db87391dea0c2c7ee8fe90942298a0b4c67b05d6174c0b482b6823712c4357867b08aa0bd418a832502362a4c54b8a7d152a0d1c2e991050afa16045488b1114e512c6212837502e20c8419182f3035e036406784e30ac601f4258456383f220ec053833082370c54192811a896322bc19844a1823212a478f411b8d5e19ec22f84e114f6128408c811b1e3e295a250ca8d1fba186c39e87c1217a2a2a212c171055a12b427182ad019e03641ba832105e6109443b811303f21f7c3f081ca884b0ab41ba8321022602fc2e4898e85eb118417a43319496086c10f8dc285eb036c191832502260cc417a8f068663033c19183151da2158c2128295064a0c840b885f50c02036c06782ad089e1a4c08983230942036418a82f306621a041d983bb076e130439f883d087a02dc2588e2f04ba072c143483d82e20ab4285473f949237ac2c68e830aca391a340c3250bea180419082951dd6142a33bc3550ced158e2128295064a0c840b885f50c02036c06782ad089e1a4c19184a101b20bcc1a886210122024c1dd894f107a3be45248eeb10a629a43568676884b05c406d844f0226158c3408425055a02dc256c58d0a151096191832512be25ac4ba896d12de03bc25685db08491a06192832301b61a044c5462186a2075c3104693870a0ed4775850e8d03044c17a80bc8ac70c5419180cf1da1123e6f3821f1a0109761aa86ad06f105c606d8170831b01240c642278d26269a0b8c25d02e2089c1ba828304d3078487442278646089c0b8832504d2123c51b426986420c8c06c8269014e0edc1d98171055a26ec179828f06f21adc08981fd21d10a3e1a9835506da26da134c25d044e05c41568323064a21dc13489dd08c243a2134c2ad04d226e414789b904d20ab45ab425d844e05c406c80cf04d226e41908323062a0c94050825d1de61cfc4e889690ac604e465c425d8646089c192897113ae124c4f5422782e21a044e582ad01b209a44dd89b906420c8c18a8105044e09746f68d070086029c1db8d6924de39c44d48dae84bb044c34082ad02e226ec4dc8321017a0dd412e8221154d089e34080d9055a033c13489bb13720c8419182f319ca392405383b51c7a044c11383750b4e3932113cc6d1ba202d46ff822703c629bc0e581f88d0303641568269137626e41908323062a260c05383b724de26943408e48934b04144d28ded1ce236bc6b480431353054c4d48113191526a61f08f5a934b04142818de11afa34ac1f081530226315401e8f5a9307341c6728503198d218e10e8862891f260c249848f15d9260e571849115c1242e70b82191bc922be02280a08d0313f46e8426984d20ab4340887780fa0a0c0fe468182e21a048744269864609a40b8813d12d11cfe4d689630926268a134c17104d11a06192832302e21184340898b04d30c844d082ad01b226ec4dc924f045609a2340c2f502262e0a17ac37503c105c6231817083330d1c2be910482e30c8c192845f0332262c0b8428f96b233a20b8c0d90332113422f8269055a033c1908323137626e418a832501423b440b88a430442) (ReplayFast.packedGroup 6 0x2bd2151c30108c23bec577869b15f9065e1ba867b0d6e1acc5778afd0bba0adc55485611352268c5608a4106322b3430c86310f7a1cac1518195032e3fac54642b78bba0c9c18b8a41159a124415b87bd0e5646024d4c5611346290418c89a5840e2b324d1c49121f9267e19f836893172a3414189d293134694150498780c60e924c2c031003e037a0e4c5fd039203620ecc60503b20b5a4c1c58503b2162a4bdca830a6a2ba24bac66b1ebe112c360497389de149c1c2803492e302bc8b984b4882319341e8823122ee15cc8c485071f6a104483d420f845209145a48545000a00041078ea50f41218e02185b68f2b218c5e0879519951cfe371874f1d89195e0e6865682371964610873f023525be2cd8c4e88f711ec252496d89ea49824b5c3a70a3e457a1cec6070c0a0e724b4c2c1057a05aa234c2fd05fe11a22b3c5670ad20f3a196c32d01c1259e0a4916292c724542b94961875222124abc23b1241253e230808a8c7718ec32388a2927f117446549158c86195445148c7807a415a462c3d5009604fc8b38819017921de10f8fee90bf134c86b461780821964610856d042e3eea2dbc50120b5139e2ec861709ce16da42ec54f1f4a173a429c3e1015642142fd483d8eaa1b743a58ea9247520ce3c18733214e126240cc2370879204e2a292128fa3120c09747a787e61d2c75987a6851f150c1f08223049e1eb40028001051e40c23e5ce9f0dde00e40298bb88f8f050c23e88e117da05aa3dbc0c7027e012c60b47ab9d4e44923d3c74b0e9e1d443b784c724cd1dc63da87808e7f0f247ea84148947137c251473d807a3d34878473b80ca14841d0473989ea3e0a398c061074e24fa397cef70372035479e46fb8862058a368c54d1d251a4e74f8f051e7d1a0617d88288caf0d748d545b587ee10322d9c481097d04062d985b5081503ee08080fa8c6703b408546218bb60a8439686d30ef21f0420585b50c65172e15680e4868b0f841ef8caa84c302d414b813d026e2f4c0da8b8683ff18b47b640b5816a2f5431080a9039e1a045a7823716ee07fc026865683ff02d45ea80a90d022d3c0e7823707aa188403d85cb0b7e0b1c16282bb052e2e8428681ff03ce14047b98a7f068a09841038a768d0302a45bb8621016a02a40e78bd5229e2e84118804f0caf00f40e7926b231e077c92a462180f605a230dc54307da1da205ac07b01522c9c05a80a90aae172c2df861b0a1e2e842818833171608840e782330da205245fd81391449186e0e785cb0b7e01341178509231d02d644c8b4e80f71a0405a807b136a02a45bb8b4f17421756127821f0cad02d64da807b039e25ec8118bd501522ddc5d0824f20d901ee4da807b039e02d40548bd51816408c397854d169e2e840c5821f205e2e841f985cb0b7e0b1c15d850d0a4e14042c286fb0cd6077c4148a86816b155c0e785cb0b7e0b1416480a916ee3cac5a7897b0a1e2e8428182211066058c5c581530c3501ee0548bff0baa0b24162816b0152172c2df89b516ee2f940ad83810d022e8428686210a0202d403d89868d031dc40e746218b9616fc5d0850d0a02297a2eac0a917fe0b240e782c502d602a42e585bf0baa2ddc0ad89b5169e25ec811850f17422f5428182210c3708cc52d45d581522ddc14a829b00b23f9437686e1008e206434a81130806037c3c48135218e2f4a2b1ceab0bc1149633584b189c2204a250c13702a6257a249c53311e51156029821f1f121c7a212c45708a21b0a1a5c24d09ea100c8954347858e0aec10091b2868b0b1c2b88a6f0a9a14942968a7086633ebc7528e9e861702a460542f5899a2e52177c0a917c90bae0548b76851f3a94889422781522d3a0e7c0a9176505c67ca86d882d302a4593411f8486444a07ac245023e1e8a06cc34901d61cc2067c05301e901de15680d902e20c8419180cf022602dc03b40db827232f2067c43d0a1501de0e7807705ea0c841918315064a036406d80cf01420a3c1ba898b044e3bcc0b48ed1196e261468542278c06306c5fe84db13c6279433e89e682d30bcc192831506460c8417a8077039e0364067828f06ea036c4c58227055a3bcc8e38323062a0c940b487d10fa62882113c963044e3bcc09b8db2851f0c84191811301b2028415680db039e01dc17a8315064a262c19889a3135a267c4d582270baa0adc3de87ab089a2682113c9ad044e26aa0b4c169161625d20e7c077131105a64c5896b12c225d4580897312ce0adc8bd8aa080ef01dc0b88169035e142a03bc321062a0c948c4926f064a0c8c190845500ee05a408d91890782033c06c81cf10760a3c2728e2f0892058c26241cf864a0c840b881690782033c06c845f0ae642dc1e683c709d60d14090844902263a1c0e741f9890649ba0b4c45f062a0c8c0678ed1055a05c42fa8321064a142c9138321064a46241e0832302e2115415681f900ee0eec1da89b71c5e2a140b441f9947e30842854199876a15cc287416985ea2a2208dca3f184101de0fc811b02d201dc24986af0cf6115417a8321062a0bac2b0813903321a0453e419985de174c58381991fba2c0c39d8b110f8e0d2c56142ef90ba0d1c583853f152d0bae535853f155d07e61ba8171035e044c0fe4199868e15f47ee87cb217501de1b6837508aa05c419282f305d6245448b8199152a))) (q (q (ReplayFast.packedGroup 6 0x3cf22acc9b50c41136626c84db1c79107620589310d2224d2205c6970d3a25421bdc8ed0d2e23f2196c32d0d1a1a7c4aa432d91ca1a1446f42f3828e238c34888de828f1a7c34c895081b71a7c49840a581b60cb40528381028e0bcc72240db865a02942ac8c3b007a107468a8b6316c20e041bd80db078e0ed41c183bd0ae215cc83e84f51dce1874206840b1a2d15661968559097201041bd80db078e0ed430685710ae613d41c587550dba3c2c59c8b37122918361968559097210741bd888319311566020832d083a0dec2ac8e7f1932280c02a8f2f020e3a2c6fb874d2451156613180b5065a036c020837b078e0ed42b884f507161d2c3ab85591e7e166c64345598c22188220ec0db083a1564442441d844610722acc381065a0ea223cc15b1fb110760528ced09f60294676832d187600f406d838107161d5436e896106f60cb40528c3b00aa33b401e855701b600cc8c1806f075f077c109437b814a0e0467c8e3b06f63cac735437b870238ec052837b19f10cb61c0832d075e39ac2d18e60875f0e04052832d19f238ec1bdc3bd076a2fdc1c283c717f200b41bd84791cce356c37c8e6086f70e0406d83b5216e39b42cd8e60841f0f9c107432d875e0f6c05280a906f62d8c20e8d0b20521db43b5832d0e023aa465e87b3195910760188fe086f700c47f083af06f6414c02080a918360cb46d98fdb1ad90dee1d783db015200c45f18147065a366c7f08e4d08e60dec00080031eb2353a1bdc4d701b60f1c1da837b012e3db436f862d0dee15642b98e54875f02946818e45008235947ed8dab1822304c196c01f0062044c0a083111f82228a06dc3af014a1834685838119f2107400f803101b6340c814832d0ede0414089824d1b7630ea06dc403075e02943068d0b070233e45b18b611a06135c814841b0eda228c3c18311197a036c846460d829a0e141c180a5075e2d8c5b08645078a0ed43e245cd905a20121d7c41d042e0f141da838507060e042e68bf717f2356c73083e1075e399c32286b5098e3c221d7c3810b9a356c7308217083a0ebc88a45cd883a173411a87968b9b12e410b841d222a1b8c3a785cd0c1a08ec8968d328c1b12e42e68217083a4454371874f1d8a35d22e6c217083a3e1488a441d9a9e051c0528ced070238ec10b83e700b21de425c8235045a39546ec90b1007e17320a3c0a519da2f8c5f083b5027a04dc3ba8e4d1b36228c306841d028d1de61c08e3b014a21146764775814a33b41e383b5077a04d409b8ec71b351d7e02c88588e5b14cc29a88788da714fc43a46578a5a236a295c1d10a550a962d884b8814b0ed41c086d31cc2163473f80a51aca195c25c82a5013e458c39642a5876a007c15240a5876a007c0528233076a007c05286d30b1a39fc1c08e610972359411c872d81ea37a2395c6ed182e1bba393c8730a7e2502369c5b10972195e1da801f04660a9231cc53f10110b4e30282cf05a6180c40546378f221daa308c3c7077a1842298c933011e14c47e5463380822e32310c3c7076a08d44b14611a1ea3092306c38507062f845f18644888f17b4284400f801e002c37f8ea9088d18260f389188b77011c0598b8483df07bc841457781da0bb43d785f88a53093c88044ed812611f44ef44658e9e1dbc933445b8c2215da223c153111d033614d80cd1dcd109e2d684b8881f13d47e1440d930622c42c242dd8c0a0b72205cf6b07150d6623f8ee6862f120477342df85be265217ec9111e850bce6768c75203238ea16fc53f139d0b763008a8885b7112c200426b931e09ac4ce40db81b6342a15bc5270a5213b433983f30b150a8e12a892485430fac2378f50851b30a47958c5684830df43b441d985fa195a080c6970201072617685d71311070e2f38508811b45b40178110803b07d4024808d003a0bcc0db4197a2861d7a077c3f70c661dd420640d981b21a0435b8aef01de27f40be8a4106462b2c16f819681df118457780ef1596035403b8a4101e605cc53040ef81de036434040ef8d662bf42ee867b08c22bbc227845b15ce2b941fb848d08161de43df863911d615840778acc82db1acc3404101891a18d2077c317155103662f48ae50bca182c077810101b22b52080c5eb159603bc4fe82df0bd22b9414685e715ea179457e817521721c9c39686d30ef61de40e1844715de123434d862081df17a4572810114c2179457e846115de12342278ae70ba203bc88d41018c1618342f58acb0bd22b942e8810102da2b541a9837905420b744c5416d8bd22b9408085eb1596179c57a82db04810406079844f15ce0fdc2f28afd08c22bbc246860d0bce2bd42f58acb0ba216fc300872d0da61de43e0816d081229040e481011582076432b8af90a622a320e4c60b0bd62b2c2f28afd06a60d6456a8acd054623aa080c60b0bce2bd42f28afd02022b5415184fb0c6904061938319134a2aa206cc2b7158217ac565828d0bce2bd457e85db13fa0b7c15087270e5a1b4c3bd87790f8203640e1844715de1234207810109f618da0e1c9fd0bb6100c4808ae708ca17fc1fb80ed0c12109c45584c709ce0f8c2378fab096903663bd85eb15960b7c14685bb039205dc57c8aef088e2b9c2ff879f01b20e3c0e1852681df03ac07789fd089e2b9a15bc35105f61a042f382b7151a09e41bc42b78a76) (ReplayFast.packedGroup 6 0xbfc132886a8b7f0cfc47a42ff91fa028c0e786b901b222ac2df88f4839f073c17f85f191f217b61c283810a6620b447a42ff839e0bfc2f688fd0d623bea2f6c1cf01b223d431688ab0b7f14b447841cf90d6184447c81cf11fa028c3558265867e14d447a41cf8c2223e435880a50d1e240c346816d119505fe1c283810b7e17b43f286388243073c052817f04ca04843f885f10d3e3a7440487d908c205d43e745f1839e029413287f10d1a20420e7c5f10a66073a2f8c17f02421ac4404431f852a17c42e741cf82fe0484353833f100905fe09083850706073c131817f0c021f84052889d101d05fe0198031003e009c3fe82650fe2098c09088090d4202940bf87e9052a17c43df86c082ff09943f888090d4204847f387b106ca1e2c3f6831f02fe1f4a06dc0db11aa1a7446f41cf839e1f8644887fe839f23941328121070a0e0c05283332416203c0e787f104e61f82472c2650066007c01380310fe21f4c0bf87fc9123099435187f08fbb1a2c34289308bdf17bc3df4639870a0e0c36987270c0a0cfc2f68f008a571a1434e8938867f0e141c087f90a450996090852b067e1874301826503be0e141c186390b9e17b42f287268c73156409080b504e20ca43f0452b867e029409088110d0a05b4404433f84ca0484359863884cb04843ee82650fea0cfc408880511221acc29548918242029434288fb101109963ee87f911ca099417b81210d520de2132c3c7070a0ef41c0827904c916062c0894c8a1f06cc287481b8082404a2ebc5d712d520363ab914c8eeb0c9c401412182421dd440441218242253a401c3c7076a15cc15746d38e5a1b4a33ec67d0e5a21d23fcc3c7003e00b401383bd00620e044c189730b091dd609087748fcb20b433c47c18a662242287c3850a1d17361c28383052a39ea2bbc81b11be15dc4684121870a0e0409088ab101214cc2e6457f8c02180c35d412182420734401857f0a5a201233cc7c10bd314b429989408aff0e147164121877a0f1c090858b067e20142968803115614ae29988088243203405181210d5a14aa123c247049e34da295c8090a560f1c1c283bd07020992295c7f9067f0e141c0852a824320340518963078e00cc00f8027077a00c43f887e504da17a409080d90d56162440287fd0afe38642688e2682431f94136833f078e0e141de838110120484132c82d0b11048617386790fda099440181210ff314cc40245e992c61fc413681cf0146180c1c283830cd619a42e784e10fe209b40518963078a0ed4019801f004e00c436187fd01b217a4402849d0ff215fc2468e2085830b0489d496b85c244bc7f3443b87060e0407f843a92b30e142e885d30bb214244a042ed85da17e20a3c1470146238a417c0a3105e2562455c3c7076a0e1449a85e7035a288a33ac6751156225233ac5610abe25122dcc5b90ce9258e8c58381070a258c416880503e614cc2968809126a200a4b1c94f10121dd68c5801f004e1dd24a7c53f0fb91dd63ba8088929b15fc4a6489b8afa226a1b4c33d06d124fe29a893c926b0e143bc467d8a7e19f2007c137001d0bee1f8896a84bb0bec12e491589ba47ba44fc04b2325097e13d825e913b02d44da416d8bca05b239dc3f10e751fd61aa91e0814718b405147afa41645a2074c3e701d1102e1db8b2e86f7028c0a388e306f609f4406437b814a028c49a840b078e0ef41c08589053e251406c853b10f903661c283811059028e05280a301b21072179c45110f10366052869105e6029441780a301b20d541bd8379057e0bdc33ec38507021cb4293894886f7028c40480a501461fd433e882f01b20bcc140889f06f61eba3fac0a305e61fd413e88088feb028c17980a5105e03641aa837907020e1474a894905ee1cb21bdc3550c4e0c4c18c889c81b31a444aa40a386f61174179882f01b20bcc17d825d0fea052405147f585e60dec17d825d122a24fc05b87f4927f007c013894e922b0a0c3fa437b814a0dec2318457014a24540f086971159245614e88788f37118c3cd42f3828e0294179869711a90bce1798147127d20be052882f0d0a19fc4a8482f814a20bc4b0867f014920be33f868b1269051e0a38915105e24d44b0c45d11f920be48a88fd08c60604417468f8bca191632287be8d0f1a3c34349198a8a016482f489d878a00c4098889d025d0bce17980a491130e1444440db8d46036a347c68f12721a24498468f8d421a3c4aa49158d320292480cdd51ba235e410e8dbd016631446e790891a49051e0a380a48a1f17d428748eb870a1422447d257111d23961e383bd11870d4491948ab8aba2232051c3b5003e028c14080a6913f1a44448489d89761f9a447cce9043e37522acc559014a220e2d085ad1c811c9e54e8726855f0e14019801f0a16142415781b690f3007c01880e490170f1c1da83850ae615b411d87788f8b0d8477247c1929214e449e46d38da625222acc0a50ab216bc2d68dfc8f7f180c30e88a28f7b0ea43d9c07f01c91ebe10388c28f3f0e0404083a88ef70e0470285191bf51de62f3850c8eeb118c042467d913a1a4444f4645857616fc414462191f2184629f886a8ab302941e383bd0ab2184487a8bde8c230e045e586030c020b5430283c5077a00c428c8949129a19f4344865d1296236c5eb831b06563b44469460d822e)) (q (ReplayFast.packedGroup 6 0x4f423c41018b36390206ec58111362282013c2f3059204841c2801f004e0374080846105da22ac284850d1006022c11e900881bb029401685590592037431d87bf02f60b12080c8ed0592037405288a30202239c0168559078a0ed447e9001091a0992176c02d0ab21aac162c2c511e10b2601685590c160bca162c52d0b7d040601685590202182c2f988f90a7223c2080c10108a60bca080c0dd014a228c01688ed059217bc48182c505da38fc25584af02010bb601682ff0ab10b1606e80a511460b2401685590c7623b416284c905da0bfe12f844105e723e429f82fe85db00b42d18e4e859323b406e80a511460b14016814705920bb4264859b1ca10bb606e80a511460b2416288ed005a133471f42c9805a156412f866923b50b16016841904cb38f4016814704bb166c72541c98b4638da0a3c02d0ab2199c3fc40dd805a0f1c1de86050c0643d447a89030afa2f7a052c9b5005b048401680a501020372052c27501b900ce13d91fc805b029406e802d08ba1c9a016c02d0066051c2bf80a5070a0e0436186bf0c1606042938523058e199c4514181839214b429d8874814b029406e83850a1a17d42f98121003e00c41c087bc814b060406e802d0066051c0528121003e00c4361845f0f3e2df4401419980b218fa0c0c02d0066051c30580d5901623aa052c02d0066051c21280dc80670374052817d006603540168327078e0ed41c285731dc1035601980dd08b200b400f803101aa17cc06f83c7070a0c84156819881ab03740be80a588ae00ca051c2af02f900ce162826506aa180c0168121078a0ed400f803103020be405280a30cf61ab4357837501ba127403f810f00ee039c193831902920b24019879503fa17244304033878e00cc00f83bd068e06dc16b80d905c20972052c02d058a099400f803101aa22d407382ed064e052405288950cf61ab41ba89510f2a06542eb40d583020b1401683c5076a007c06a8321062a222415684a5014e211c93789450cea485c5ab42ed8d5e028c0168961005a048406e89510f3e14fc43e42e1839a1622164c2c912b20b844898887115222ec2b08fe70c322f12170c48d126222b47f382e10e524602164c02d0242254445a853f0bae21f40ca910e84bb097470f859d1d1109762d285911c4102961aa802d014a107412e868106f616e2140c121078e0ed41408572858b037418d802d078e0ed42b685730642007c018877501cd09960168121105e099435b80dd0f3e0cfc369426581ba04841c0826500fe0ea2132c02d04ca1ae44174265805a21e4103c601078e0f1414a85eb11460c5431541c9927e21ca0c0c01f0062207a0bec385070219e4416872682f70e1422340db8302209a016c121003e00c41c080dd005a0bcc0bd80db014a1a1c22b83a903c21eca06dc17b05e6482c06d80dd02420e141c183330c9e203c16282c7016a2f54131826504ae020410e888082f70cac06d412d989a322c2bd8c4481b70bcc01681c9025a036c1ba82f3005a04b417680da825b072417980dd02420f1401886b306460a5c16482c5016a44340548b8b04c602f403f808116ee04b40bd820702a605f440a432383920c7e30083850706203a0e4c2f3005a037400f8031014a072422b846301c105ee41f882302f6235218dc79f02410bce01882f301ba117c00f845101c10bce179831b0d6203741c083a9052a037409080810c710c6e17980dd005a029422e832306590bce06e845f05e509d61c083a884db01fc06f4267824202043934265817a04820e1c0a9174100b6301861d03860374090801f00620e041d4879f00fe099401685ef01c900b600f802d004e00c41c082c712e619f2132c5e50d4a191212fc3c5077a19a425f4259828a4a02103c83504ea20da0e7c24900823eda0e4c7dd0a56255206dc0db0d8202920e1c38507060c7a0bfc26d133d0406428843b11d103760e488cb039e23b409083c7077a0374080827504da21ac44b80d90b0a097c0bc88508203073c47681c911961a8c05280dd0d7e482c1c28383016a203a06ec1c9039e23b446586a3014a482c1e383b5070a00cc00f8383004e00c40bf88fd0d86081c12c81c30aae15b445585e710d63bc42e782e31172184c1b487430ece18c408086350bba239c24888a701ba20e20e1c1c9039e23b446586a3014a05fc3618385038623c4132853b10d5099606c852d11e909660bf82070392073c47688cb0d460294361920b070a0e0c131827504da21ac44b835f04b2199c3f542078392073c47688cb0d46029436188fd076a0f1c05a827510d622ac478856d0aba2f520bfc2070392232c0e788ed0d460294352817f0f7d081e0e788ed0392232c35180a50d4a23e405a827505fd07260e788ed0392081c13383550d52099415d837885ff17b443542ed82420ed400f832b0652029c05d42678392240c0e788ed0d16029435986210d16029435985f0840f0724090827d0502225c442831b040e22e2132c6a90f7e02942f2869d11f1072609088fd0146099435688f903920a0c30841c991fa028c13281c9112e1ab447c8381070a3a5429988f4839323f405182650d5a23e42e981cf076a19ec47683c705fe207417681c90f5215cc44287670ac2099c70b84d70c690bfe47e80a304ca1ab417f862083930c840e488a685ff048414189d884cb) (ReplayFast.packedGroup 6 0x15ec4298151078d0f3e02c84d70e8e20042bd81511afe42646f943c79b2e426472743c58bfa17fc1c843bd87e643dc45243b58a961cca067cf1b02ee033a1c6c10507190e5e8148043183d0e162a68ca5070a20043b58d0524ce09b426d8d0a871b100c44f438580b220043c883f31a090e061c08e8487070fcc87a8ec306350e060a88153213236c2176c1f305d90b9601f850105ca0e2a1bdc22d245d0da611a8643216d0d9602c803f07b62eda1b1c3f30c6d007e00f856686bf007c7ae4347803e499207dc01f01f5072e00f81ca81e3007c078433f803e3f4a19ec01f109106a600f81a88667007c30f432d803e42ca194c01f17990c9e00f8ff28647007c75e4321803e178a18fc01f1d2d0c6e00f83ce806b007c01a42d18092084c01291a880ef0b4403b8fb0862b196417342eda41a13d47e5813505d90bfe11a81f305db011c92542e787b60b9c10b865f0d6a171c20184c724e90b9e855876d24ce131c93142e58eaa1ba410f911485c725b41c542c98eb21d3477f42c5a25a47b43a5853512f90abe24d8386852719cc2c7429183e61cba140cea71f0d09d6089889e84db1534074426790661bb212fc71917e1081e1ff8ee683b708cc84e41d5807618220e8c0551d521d5c88986491b1506ee26380ee836711dc85041ad8972060627180ee82ff1f5c3b741478d8e23ba097c9570202084a094c1bb0372063c2fb85ce82430a4414986c48203074445840ef8c9a0f4493182171e12171c1e4873881db11d40ae84b70f1a1e4c38086f5025200247c340dd82963bbc23e80d881b700f41c640d9818e012c807812f17da05ac079831d01bd0356341868913dd02961979122814708cc05e409f80b20f9c7ac80031fb500ce00f81d503b600d2018d0e911622a22016c1371ef62b7a013c1370f85007e00f85d1005a0484018855711d6028c01380db067e1fe4019893d0302169413f877a806700c427c801e804f007c2e88027013e00c42ab88eb08ae00ca051c01f0ba2009c04f80310aae23ac01685590d5a1a942128033803e00cc4a285df122d00ce00f85db0bb22432018c09f005a156401880330d4a1fe2019c031003e174404f8601005a0f1c1da80330ada2f640a388a28063027c300802d0ab20f1c1da80311ca62f7431d856d0067027c06c801f0ba20352018c0270242027c13a807f078e0ed401880330ae615b449a81b3014900ce0168100806300b44da809f0c02156431d8100803f027c01685590066007c35286b301b2236419f8656803f027c013802d0ab2007c01880a301ba1ab422b820701c9037601988e3013e1804013802d0ab20f141da838507060e0422b845d0c16112c24e88cd11aa1afc46883f7091a3bc42ff84091c662f4c5e888b70ee6228c30c86d5028e145c29188da8147027c23180268067009c01982e305ca0c6c04f802708c6205a019c09f004e00b42ac812101461a9406c833f0ff203740198bdc81bb028c0168559063e027a06dc0d9013e00b42ac8601078e0ed41c283830ae2036c407403383020374040803281b700b400f8bd9231e2e6c176888c81b3027c2f282c911d5028e0518295013e18042f588a30c260d8c013802d0ab20e141c1845d08961afc12f81471de2009c04f845708ba112c06c85ff070a0e0429183c5076a127401680db1c9638e45ed8e510842108c266892d117a147428b900481b7009c04f845708ba112c06c85ff070a0e0429183c5076a1274231802d01b6146428a851b178e38d471984cd117a208c484833d01da470a06dc3c5076a127404f802d129624b44878591091a202c72440d9870a0e0429183c5076a12740168927120a246c48f848d1c66146472540a588ae21e2051c027013e007c018879a813f009c01685590cf60f1c1da8381013e028c13380a501b618140d6845f0ada1aec8ae84450cce0ea445185cd00d211442e8857713f609b406c882b01de244a06cc0db0c0a0ed41e3809f04ce15b4016855901461aec1c0802722ba199c2e681ad08be19ec1d48069088a029445185d10aee27ec42a80d90bf21ec41b2853f02fe2192136c027035a111406d80d910da14fc49141ad84ce028c01686c30ab1036e05181ad004e04841c088db04da24b41d4807f01b509b60d689490146236c173802d0ab219ec133894b0ba6009c222891f0bf21ea445985b508a2243a133c2c9013d028e01685590146193c04f40a3813e009c09083c7076a0a042b9856d01460c5436940a3876a0f1c04f856d014603643ba82fe81470f1c1da83210ae5027e04f80a30636009a0bec66d0b15027e1c080270752099c10b812102fa04d404f85a3035a00b41c08e3719d2026c36f8757094e352a0bec027024201fc0be898484cf009c09081ad042e00b41368ce3055e01fc1c2803104ce1424159850a84db05f40138121003e00c404f826d07020ea401342af805a31ac1c0802d1c6215641e2805511ba1b7c3ab914d07ca0e5c1f18e43083e488471f426784ce009a0bec50f02f906b616282af0bd21cb428581ad0f810b162f4802702420b14396827f062b020478c42ff804e007c01882f381ce116406f42af855e17a2176c217076a007c016888f014e048484e814504422402164c02d0c9e1562157c217055e0b160168559078e0ed43278572855f085c01381210f3e0aba132c03902f7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c62a685848217033c1ed810b194a40a475d8c9e88bb168c683443b9d360fde2d18470824f04e41b38473024e0fda085c0cf0216309a1b1c5a3186d042e067810b05b3166c655410b819e042c15ac5a31951042e08583f3019e06b41c7854d0b62327411885ad195a19ac2c2840d09de0672085c0cf0216329a128c5b119b1042e35e80cf0eda042c65283db0875042e0678ca5019e32a41bf876d21c215242a083db019e06b41cb846f0ed61d943ab874d06c613441c780a90bde08c46138b3f16822cec64f81f3080e044c2d68cad0be245d41c38001080a0e4c1ca87610ec6107c21185130a3a14cc29a87c90e461bf4128810b13f227dc22e89f484a3098c2bc82d9056a094433084b502a22fa491584bd050a1abc53a45f1846213d4296853b033a3de42b784ef0b0a1a9c2f845f7847645021b1c0cf07b60d8c83f85d78b3634221b1c76b019e0dfc1b18caa880f13fc203838688f30f4423c4363a02e329218dc551063506b606781ad06c6175c2d18cca8baf06b406783630bae17dc66484d11936056c3a345f7835a033c1b18c9b04da17d62d68cce8bd300cc4b945d786c606b40679242891b16b465644718b5a3452232cd11067a342a1dac0cf0bd10e5e23883b486c717d424685d7035a033c1ed83970a9a17dc2fc846507ea0d8c67345f989ae12322fbced50be90e5e2cd81ad019e0e5c67545f5891a06b40678c9f072f14041cb45f38b3633aa2f8cae913c2020454c446588ca44b22e6c0430b8d16de2d88c2a891b17c402c85d7035a033c2cd848d070a3422246c5ad0b3617c42eb81ad019e17cc021912d0b9a1d4c3a587151d521d5c8228b7302a212342ec8b19042e16da2f9c5d70be216b42cd81ad019e33ac02c81ad019e33b4136880119cd17c62eb81ad019e329464f80430a0216b46568419227e45d465345ef819e17ae2d88c9c8bd316c466e45df8e9206cc0a8841f16ce41122ebc1ad019e168c6748ca90b3644b42eb8d128a33138c88841ad8bd6414c0d64365a282337c27a8efe835b177c2f483650b4614640d68d2b00b216b46f8826d100237aa2f5c5df0bd20d9469280590b4614642d685eb1bb1177e0d683650be217bc10d85de8be306b41b283db0bde16c435a84d71b8517be1b285ed8b6236f20d6c365035a168c28c86d10bd117ae13688011ba514663cb8dd4835b14642d6836507b616c40d68dbc8a330d9428c45e986ca166c1ed8dd7008217a47938dee8bd30d942cd85a31bea0b9c32685ad1bf1179e26485e3843e0d321b2c3650bc60f6c01f8f2705ca351a2f2c5a31889178e10f803f0b46166c1ed838f01320d3437185ad0e9e44b41b280a91a9613446a48b711a9a353c1f9866b22ee153420645dfa0a6370a2eec3f31d71176e1af816a8bb3033c66f87a71a21175e0678cdf0f4e34322e9c54d124917461e489248b9b2b7c37686ef0e9a1d6c5c445c98b3634fa2e3c50122e916fe2d191b48b6b0ea44ca428180b20a02067c5a3019e012c0ed85bf0b8e16c42da8e028b8f015403485b5019e3bbc0a58ed907a60e3c05e803d132609fc1d4850b1456144c6c587590eba1d3436e8ff88b7f168c2d885b5019e3b642df80b31a7a016440091d68b7f16d40678c4500b220048e845b5819e012c5a243c7867a3802067c0cf078e16d46a385bf0b46352a2dfc04b07b60dfc1ea8819046e04d409f85bf1a35170e2d18d3c8b7f135c83f847310661db22dac3c7019e16d22dcc59b18c916d62d88d34878f168c2c683c7019e39222c7c1530b03079c88e457d8b6237fa1e3c58d019e016440085a3078d15de2d88e028a3316c42d18dc68a13168c70143cf8a9a1e441f98d94819f0f3c28c80cf0527168c6b440cf8a320f3c067838f00b215dc13180b3113a166c2be822f20ca080c1d983b910020a440898f3d0046009402e805f056645b445885090b860b5c2d18e891d0648ac149457d8b46166c7448ded225a337c3d38e828aef14641e785768a330f3c0678519204616c469c4519819e408c1e780591002166c2be857f1f9204fc2d88e1d1c42362413681530a3212e22bfc5b11b8515f62cd85b1225a38743d38e20879f033c1e7851b8166360a1e7c5a3079d12de0a491b7055a01f407143cf879e163420ec5b11a790f3e067858d07b61074059907f0eda1dac3a68ea9225a1f3412183cf045e07cc14343cf8b460f3a20ec0590b1a0f6c83f88530af620043b581511d521e8c2d1841d0a350746001838a819f168c25b858d07b6322c75d859b0b5a1af47448e8b1d0619ac6b483db1d76499c01e8055019e074436b8f48896f16342d183db20fe3aec62284b700b2200464845778b622ada2b6d1e920b1159e2d88c5e8abb4134477451587e6145218dc481063515668c88d1a8aab08ec611452ba3aa0c9a293c64721fd075e012805d03ae06da291c4832441146e3d18d8c8a33136c3a345158902155418d450f9d6a0e1a27ccbed05ad12de26b8c450e8e054484c812c878f0f1c6a544af807a45d2255c54720e9126e0c491ae89230f5472443f787ee12642ed927c85ab0b54167816311a512364708cba88f315347c0446397621d2a230c045168911660a5892a88a7426c24e444789b6134474744178ca6105a1f2c0b307c910ee1bf9164883b04fc06387d11c49102612b84bc87cb08cc0a288ae878f) (ReplayFast.packedGroup 6 0x122427883ff00690ae62e284890b7a14320cdc6cf03363c6485b428f916209b213bc0c9018e1222104c093018e00d208ec1e500b20f9c3d086ed0dde1c443ad88d720b5020e02d8cd519c6020c61881e9007a1e948784083823a016c66a8ce320d6331402d80bb19aa01641f3823b05a226840ef81ed048a09dc041899d12b6224c0ba8978823b016c66a811d00b602ec66a82170a9a01641f382d103da1e84377875b094e144c13683b316460822136cb750b11048602d8d610b1a0482106c05b186233140f38fd10db21c444318ce2841316bc6814205933214e44cd41c5838a31740f28c52838b07a40f38dc0835b07a44c641278cde4754773412180b6328a08ec2191989042e01e85870715041e16588b1041903ae67f91411a05026e35e8c9080db166c6b5405b8b46016c04d80eb00da042a075c10b00aa0f6c7f8406d80720f6c79c92450216237479c803900aa0f6c1bf876d0ed61dbc7548757024209343e69045078a4324427806d038a03ac1a482e90412081439986c507f2047415c409b8216016c02a83db1fe2026a067c5511221026e0678d4b00b6042c46e82171e7204d404d83db07a21964083824d0ede0fd42638b52820f016c08588dd042e3ce409a81f70359033e2d1810b00b6041c085805b0e9a1b8488a8217019e18cc09a80391f7206b2067c10b00b6033c093805b021600e40d692290135049e3a68106819f042c04d83150839016e067805b01d2049c067809b00b606b41e78231163216b463a412780b6033c0b840e98b4631c2067c10b019e1e5c02d85a30b62318a067c10b062a026e067809b01d2212c08540e9819e026c074857d02160f6c0938f250e7a1b5c296880c824f042c5b9853b059103a60858a030137033c02d810b035a026c63681270f2e08c42cd8c8d0a9a16b464780e906ca3222093c10b00b63ecc62f409b819e016c1e3826d18e2016c1e3810b01360a3c639409b80b60f1c085813d07b6088c2a2809b0aba1b7c370812718dd09b6067805b078e09b41e7c59b18e509b602d83c707b615341e783f511de1354637826d18e90f3e02d83c7021604f43b6876b0dc23aa43c8809b0f9a0fcc104882518dd033e0678d470216280c02d8c3f019f033c08581ad07ee0f3c09a8041020e08b493d43f7878e016c62141718b623162067c10b019e05c420a813d0216033c0b8901907ed10562d58dfe87ef016c2d58c5882e3033c2d583c71a71033e02d810b035a033c09a83f7082a39246ff8c6d047600e40b881f6882b04f408543f7819e04d402d810b035a01041e38d6904763ee43aa86dd03ee159a1e3d0530215033e02d810b078e033c80c8c6c819f016c08580cf017e280c62c81ad00b631c411d810b071e0ea48f543c780b6042c0d690c71f961b8427a876d078e499a1e7d01902150f1e829810709b635a42fb8c8e876b08b490f43959dc248421c8c30f0c55016e2d1859b00b50e16908821280b7016c8fa81ac85fb05440a988e11b2d049e3b6923f0bb9016e054805b024e042c3cb8d4b00b2392404f8d971002214c72781510969049e09381ad05cf04d417f4127835a08c4085812705fa0f4417380590c662f7c4008e510b5a395c3269273227e15cc28384148237053408d42e78216353417385ad0c9a35da17ec12702160bf43198e4b00b20f6c2fd87f702a2200404f8e51096a366217ec10b1a9a414c6b54127835a08c42a68c210216049c319805910020bf4723826d0b5a393217ec10b013e01642a685fb1002214c3b58151079e1e441df9230824f06b40f9810b024e488c6a34127835a042c1ed837f20a6135c83f8f270eda1dac00087830e020e5c3ab83950726145c5b78113024e156202dc2fd0aee0bf402d85b11c0a34d402c80d710020f1a17ec05b070a0bf408585b100823f6c60c8d8c870b016c17e841c864715341e883230a1d0bf608582e70c9a025e2d8842680b7042c0d683db06fe16c402d8dff175e135c83f8f270eda1dac00087830e021d5c1ca8393072e044c28b81272322361202dc5b1021606b41ed804120a6044c17e80971f961bcc36f86e109fe14b43ab876d07220e5435e805a85fb464401342b585fa173a085c59b056a033c1c283b502160ad40678b5f015206b42089236876b0ad41da433f87a22eea15ac2b500b20cfc06783f70b4610ee4008d0c87ef0ad419f810b019e177c1fb42b5819e0ad419fc48d00b2042c1e8848b015206b406785ad067e08c47c5911f163213d43208b6319da3b9c2ec8801070e1194688840300523d0a19fc5b1091a033c19f8ed519b10cfe06780bb02160f4405481ad08ee0fcc19e833f0fe60b5419e802907e611dc2a683d10876141493884dd087e3c44488448d821606b406785ef04622c64246451d8cb2053411d82ad06720cec1a783128a1f11f40a188e101e72fb40b580f3232110ee11d923c870b168c689410b870a033c2eb838502160164067857b10a620042cd8cbb02a212d46874385819e0e1422e810b00b2033c1c2880107b641fc3b58ea90eae1f3425382430876168c686443b8a26033c21d43858a1e042c02c80cf0709143e2a6810b00b206b406783db06fe15ec83f885310021db43b5815102ae1d3475487572252129c1e285170f460e5c28e82310f220fcc7bc8b5509ea143c673451d9962336425ac4832461)) (q (ReplayFast.packedGroup 6 0x15342138ec905f6064a11fc58d02fa373c04c83f102fa338c71e8d45007e424411f902f1c7d08fe11f86de85931c2c38487011d52438a12cc3a71db908fe1d3874482fb05f4230809902fa0f54048804500c208fc12c902f0a9a3cb41f882b90aea0ccc164448b87a2153430b447989c61eba0bec09902fa119636883db817610720bec099205e0f6c0be8465008211e469585c71acd11e602090d90dc61b843a7876d1ece48e2232c17d07b6326c2e68ca6883b0184464441580860f1a1edc099205e05f464f8d251a8e352401f83dd1e4d05f604c902f013205f420a846507c202a41f88061074e0bec8af8edd073a10ac1ed8deb02b6165435e87f71afa04d420e43db808214048ba8fcb07b62922232ccc70b9a341220ac17d01321be420a4427808e082220ac3f1074e17ec3b6876b0e9a1d148968cc882fb0264817817d1c8e10546e8441d808e044c063831120e5105667281ef807e13441f085e282fb0f841f88061074e3b7420f843302fa04f45da84151ba505f60308edd083e0fc41ce873b07c202a42a68ce702b60bd43c985ad0dea16c4676910119a2090c11a817d03dd0f6e02383da882b00fc79343dba03608221e3c6db1ecd0d2e2218edc843338a48ba409981060f6c04c8e09043216bc5968e608433020c6ed818b19de08646ce81371d6e38c204cc3db01060d2404c8b2d012d02661e38098869316c46df4099869200fc04c86e30e9e3d9c1a543db8106408c1ed8ddb19de087c3688e591c6204f408e43dba046020c1ed8d271942087c01f80990dc61d3c7b38d4287b7408c04186d107b6330c6ee86f91b990f6e1f0808307b600fc368821f07f20264371874f1ece38ca1edc6d12046020c67884d707b50fe601f83f787c23c9a1edc3f50eda1d348968ce0843307940c58219010609646778ea30a0238c21e3c21f0432334a12cc04504b10e4e2d68cf885930b2424483fd1e390e3e78e82d6870716b4699434b8b6237ea1a4c5b119a50cb645884bc85a30f741f08d54841b07cc02481d70c19078e79480cb00690476280881a81af072c0fd408f8476430a041c08f0a9a3a4c041408f811e0c8c041408f8106023c02d8d37023a035c0f181f7817a3b620f1c05b198a0864106411d81ae118402d8cc520d6338a047c3d101ae016c2a6808f19aa024419680dd00b6023c2a683d101ae3354048832d1c2a370402c8d871f0e1bbc126846105a1023e02d838f011e30640fe81c5017a16d2047c3d100b6153408e81fd038a023c196809101721f6a047c05b023a07140fe8165017a25dc0ad808e823b153408e82171841047606b846100b6331467180430239059e27a847881af059c06b808303c6016c6a287251832364a0f1c08302ce078c0fb832387a2153432c823b0ae507de02d8fb31a51078e7df816780b637f402d80d701060b948fa8dc081af016c2a6816718ba015406b8dfd01060f441968e151e5e37041918d87226204dc445416782ce089417f805b18d6025405f8167032a0e3c0f181fd0b69059e0fb8083012a016c1c78167017e31ac1d4805b0a9a0f443f9832d19020f8c0208c53164a2ca41bf8323083231244e39131026e3c5c23a86df1f9600243ab86f709fe13dc1c9854b0ef9059e0418349012a02fc041805b071e373c1e8854d06460ea46c981e90fe6265419688670582059c7038e3e86931e1c7c786d905cf085c32c90aa83ef122c041413b8a2a0e0a041c05b01060b9c63f8349069604ec6f0914f1c7904ee1a5805b01060b9c63f8349007204ec70982311c7a14c409a81f68697020c02d8d5c8693020c02d858d19f50b9e041805b0276384c8118cfb05ce378410f805b1c7a0bfe902912c85cf016c041813b1c26357402c902319f6153471e82e70dbe3aa43c88fe507e639ba173c2e7218d0b4602d8fd118b9048601d8580811f0f9c02d8c811b4a378c01d858e8107048404182ff00b60b44635813d011e14d449942ff81060484023805907ce016c168809f1b26044c063813d028246440708dcf080600fc8108fd9173e38fa168c54d0eee3aa43c89045077e0fcc0a8923105fd020e02d80830b1a338a041c083024215342c682d085ff016402d8fe515be3692168c05900b630c401e82ff0dae1d2c7fc40838106048402d902319c6153417f874b225a0b4466242ff80b2016c75487911fca0fcc67e42d180b6408c671805907ce07cc17f920d028213d465a8adf1eb21bb4001904a8107016c09d8dfd02421634041805b05a20b946e042d180b6027c09e8d8724fe1bca090c557024204ec1a4834b0aae048402d8d451a521404168434b80b60ab41e38d4506963102097c4ef025d0f1e02d81f305fe3514483920c8693016c6fe8349136637021a4c05b055a0d2462e834b80aa0d2a0fbc1f7078b1b743aa8fb88697010409e90d90de63f2c1a586e2869304f43798fcb080613d41a442e9817a250a09dc2e904c61634041805b02763ecc71e413b85d2098c2c6808302763ecc02d8dcf007e089408e413b85d2098c2c680830476098c1c7813b075202e48f5413b80b63ecc422813b249a364a1b2c86711fd0ba602d855702420ba402d8d5d00b6155c0908d4500820b4427a813d21b21bcc3718403049a3c2c620834982260c5611d82ad1e410ba66a28fbf1a510b466ae8fc31a890ae651a82b88593) (ReplayFast.packedGroup 6 0xc240648ef084cb003c156823b07e215a413240e787e2153487a800f055a08ec88b833b051211340734289801e08ec156833b06720d3c88b81ad06e20594144434b855a013c1f880c7028248c45f682f3221a0e744b48166840f0fc403083f9009225fc01a82071f8d022e08b83f100c20fe4024808b1dba069c07d91b081cf006c02780e705e643bc39d8edf036e00941a540d181a2006a22ac7ef04e61f7a00dc01b2341113643382f705c1007e06480e705e60fec3f9801e87330e6434f868d13e1110e3f18f1d08961cea21ec3f121ea0d7416b8167089a3c7220bcaf71395059e39d8166881f103c586869f15b5103e34c86970d222b6206ac9f301aa2c7c4e0440b890247321fec41b01c50fe63039184875b0fc4169426f89ca02fc0a389bf04de269a1ccc9c10d0a2712102c2050a7e14ec4f4439393060e1e12b858a85c30b04170820086bb0d841ae858a870711441cf42e19d320b8219ec33d06933f2c1c38cfb205a33f219ecce31c7a35143c48e3e82e30fc40b84333816e0a2a172c4131dcd0ad601581b684cb013c8e2826485570fc42c28399098906b60278023005e03148ad81b705560b5c9158f3282e3003c1188171035a07cc05b428985ae018c219877f0205099602790ef2182039c22182f3073d094621784c4847f114433141c383e2018c18f41ad84aa41841aa828482e3095483083550511059e85f80631db9047e26c8e44813b08dc777400f8b1a003a04cc6550ae900ee025813f0879003e04c80830076047c6ed8cc518a600e40b384ed1af605c46e08d2900a6003c09b8dc104360272007cd7b0dce1b7c3668ea90436003c1d641718da2059e01d811f013205c46948c53198a370401c8ee902cd05c608f803b1b9e047c01d8cc51bc204f401d811f046a33146f08ba30106376c0e1854d218e3f2c37284f51d9e49842b78de90c5a19543218bc31bc610bc8ea85cf0a3e13cc0128fde82cf314c0e290f0823f047c01d8ce3023e00ec04c8c6b043e00ec08f81e7007e351446e86e3049a43c208fc03b01320b9461880430c12328a01dc0830076059c08f86d10691059e04c803b02ce30a464d805302e233040cfc03d1f7905c604c803b02ce30a4054811f1936014c2768caf1f0e444c6648243033d059e01d811f0da217b4245811e80770264041803b02ce099411f4167813200ec0b382650b6d059e08f803b013209940b883f107a202a40d68167067a11dc0148021082e137421788a5097e3f7c33782b4835b0f7410f86b5098e03bc04b41679f7e318201dc1670076020c67081e70a021cf4650403b84a206b408f816707ba13b401d81e7193e2cf4659425182ce00ec08f86d10b62182464e41ad82ce047c04c86d103fa02e40d687db067a0942132c6d1023d059e08f86d1043e079c1328167012d09967c88f9a833f0cf401483f10a9a43d41e890610b1219bc28f8417056905ce02980ab02a2245208fc099023e05cc6288c2918aa1be461e4173823e05cc2bf811f02e6374408f81731a56014c6638039010637741f880990a9a067a0b9c11f02e6326c13282b980a62002132ccc919363304029803d1f7a444c12185d30be905f6029826482e7047c04181731b9a1be46934173823e05cc69283e1212905ce08f817d05720ccc0b9821707e202a42a680970cd643d420584b082e7496c5b4817307050cce6e28d2d0436496a15cc3dd212905f608f83f10a9a00e404c817d00a6067e7de89b104861624290925b042e0cca0bec383081e49820b9c3f10cd611c428f803901522374371874f085e4754270838b1ebe16cc2e784f50a4d047e04c811f02fa05cc1728c6c82e7047c01f819f07c2014c0f3871f12664474126876f02e6449a0cfc11f02fa22fc6a3417d823e0fe40be811f013226cc61f417d823e079c0be82b90b6200fc84886e30e9e44b469a417d823e00fc0be83dd0bcd05f60f3811f007e067c1f880990a9a05f402990f11f361b5c10b8ea91362090c2c48521066702dc84f417d823e067c0be84d7007e424409e8f270dc60eac1268f6d0e3e16b431680511a92353c21784e10cd63d7c87f8fdf0ef21ae20bec8bf023f026408f8c33194a014c38f86d90e9a44b46724147817e13944cb411f823e0ccc2f581e700760f8402990f1028e16c404b86d702fa336208fc19f0666047c1c9803b07e2153487a80a903ce18242808ca7118e042c10b80510b5a32b4205837509c225d433143938666047c01d83c6823f327c1058ce700a61c7c2d686d719da3aa408f85d2866702646138c2d008617ec3b6874d1ecd08fe2d88c5a833f0264041823f033d0ae60298830847f08fc04189b318f2453c6a9423f8106350c22a8c688417014c0a3419f994233c40cf8c2e83f705742649086833f014c1f0871f028e1b5c1c98cf302fb3aa47aa85d2828f051c38f40ed85e207ea04cc0ed08c2026423280ed813240bc24680990a9a03b404883d51e5a0fc403082b9074e3b741fe8489066643fa076c23f02fa026424680ed1aba33ec6d18595205e39ba076c48d047e05f404c80ed136635ec6948595205e378a076c48d047e0df40be809907e201842a68cc5196a328c02185010d92107481783a703be02ec13d8cfd1dba1d142c583eb099a107c387865b096618fc076800b0416067a0c9c193084d123604c83f100c2))) (q (q (ReplayFast.packedGroup 6 0x3941bc86af096103962a683f1001e008407b844d00c6007c11d82a70036084c5df8025047d032e1f8800f07aa15a41db8507003e03942178525001e008407b83f10a9a007c07c8f1d017e080411d8829019612e4075816681f30d7433984c481d70fc487a89870b060e4a072c0210ad2003c11d82a7066e0af41f8854d0a0e007c2a791d51de20e4a065c0cb0d321a7c4f740cb93821a444e14063801e08ec2a680630ae2003c0318021003e034c07b80cb01ab141c11d854f07e21534226857302760c9402782b481a7300c00740cb803e018c007823b1646008407b800f0a9e02e406540d188fe0c5a065c5070a9a04ec0cd84550971018e010801f001e0edc03185f7019603441bc83530985034617b808e81970084007823b00c603dc00f88c1076e153c1f8854d0ade195432185cf086a13041ae80cb05c21552065c01f1182003c01083d501ee018c11d856f0caa153c32185cf086a3c7405f85f701a2155c0478edf08ce100c06584b9012e03ac72281bd0cbd03460f084430371032e06586a30d3a2702065c27113c5018e007802101ee007c46083b707e2018c09384be80c710bc00f4021803e003c2a783f10a9a098c44e90f501a6034403183691f163b9c283843508fe04ec014802104d5018e007801f04c6227406980d107e2153487a823b0a9e0edc06a856f22aa195432185cf086a3c740b8806305ae08fc065840081ab0eec007801f04c6227406980d107e2153487a817101aa0dc40319207085e08fc22f8f1d05ae039433784bb1dce032c7b440e586e20fc42a690f51e3a0b5c2b483b7055603e42008ee708160c642b640d582e20fc42a690f504c62274007823b035a0a22069c3f10a9a43d404883d51f8e14541ac8f8a81a3007c1f8854d21ea098c44e800f0a9e03441b48f8b1dce141c21a847f027600a406940d1801e007c131889d02e20edc1f8854d21ea08ec2a780d10ade455432a86430b9e10d478e84c105ae03e406940d1801e007c1f8854d21ea098c44e80d106e202dc0b883b7077608ec0d681c3085e0a1c8f8898681a3003c131889d02e20edc1dd83f10a9a43d411d8333051206c40d3915b01f203ec260409987e21cec1ce80e6803f003c00f80990476034459183f10a9a0c0c321867711860e4a00fc099001e08ec0688b230a9e0fc42a6826306d23e2c88f889d21ea19dc283804f06560c942e7858b04fa007a04cc00f0476034459184e505ca003c11d80d11646026406a83f10a9a05d41818643009e122431283ff07f614842c684b9055a039476f826f04ef216c73a4175801e08ec0688b2305ca12e42a68f2d0056024405c87ef0fbe084c1b288428133003c11d854f0a9a024c7e383ad090a121c07b8f8d1dce026207bc23b05320aec163820104250356007823b01a215342b882e5001e08ec0688b2307e2153406a819b1f8e1894007804f0476153417480f71df60af4857839281ef02e41cc90b50b06219c0b3817501ed035600782e50476034459182f91f8e013c2c682ad066e18a43f380bf091209dc18380d507f63c3a183c9d113921a6c4de4303801e08ec06890b685f30064015845b060d0b962c6800f07e2153487a8263113a03447c583691dce03241f8854d21ea098c44e800f047605c4199828922b60f2c21b80d285130fc42a690f504c62274007823b02e2070c19942718d3e14e456b426b870610020dec21b01d505d60ba84cb09aa38520bace1d099e384a0b3c99104e209aa0a3c981137a05d44ae411f89a246e207bc9e30a7e265a073c063207e0b5a068c00f009e0edc11d854f07e2153487a80d10caa190c2b48921231e00bc2e7842b01a7104c20040d187e2153487a80e7026a003c156804f07aa0edc1dd823b0ade13d4069811f037a051c18c88c3089a03441098309004a1dfc8998403163a1144172862b0cce03da0a3c3d501ce047c007804f047606f4069856f0a0e13d409a83b7055a0fc42a68337028e219c17082bf02ce100c21280970679059e1f8854d21ea21743138386828f003c156823b066e0f54073811f009e06f4069856f0a0e13d41f8854d21ea04d41db83bb0a9e03441098309004a059c2018b1d0512109407bc0f7028d059e156913310ba0c3c3bf411f81a6003c11d856f07e2153487a83bb076e0d2c156804f07aa098c0b8889d035a0c240e1877f04260ccc899802506e210fc16b8165020503de42d8349023d034e007823b0ade0fc42a690f5055a013c39d8167037a034c461844d042600941cf830322660be407b82d686070fc4007823b0a9a15bc0b3804f037a034c2268213004a0e7c2208302828f02fc4f1853f028d0c0e1ea8265817e0b7a069c0e7001e08ec2b78167009e06f439d8507055a153c1f8854d066e0994160886705c21f8c76f830300460324069839f07423bc423586bb09c90c0e0078507009e0eec2a783f10a9a0c7c2e582890d861f9c2c2839b08d10a2627286bb08263bc2132c00f055a08ec19b80e70ade059c02781bd0e760fc42a690f501a2084c012839f04ca113c22486c30fce0d5c2c54265855a013c2e5844105ca0c0c18784330b81059e39d800f07e2153487a83d5077608ec1318171113a06b40e18213004a0e7c199837102ce0b5c07b8f6881cf003c11d82ad04ca0ce41dd83b70696013c2a783f10a9a15bc07385071306) (ReplayFast.packedGroup 6 0xa600d808300320bbc00e800f046200a40f98031064a06e2018c00f03e60124118801b01060064177801d09ea032c85a8325036e13bc25e803101a900a600782310036020c00c82ef003a15341d480291ef202244618279241d00a600d808300320bbc00e80cb216a00a40808279097900a600c808305de007400d816d0245006e2c6800f0476003c05f80cd03da020c00c82ef003a006c01483f30116023c2a690f5009215c408183bb034a03940408079006a03441cc8673018a46c2072c01b001e0064045808305de007404780bb082d033600780190036022c05f80c984760332047cefb11f6023a05fc08b0036020c00c82ef003a0ea405c80bf11f6105a045c01b0032003c118808b03e606740dc84ef03c22a1a045c019001e006c11883a901060224177801d11f602dc20b408984d206e2014c01b001e1534072801b001e02241e88f8b01060064177801d0192022c10b80d10052131c075402981a223ec07d80288117006c04483d11ee50226064808300320bbc00e80f109ca23ec045808882073de42a681bf09de09b2078c0190192003c0f983a9003608c404182ef003a23ec0978a8e81931534007801b01ca0324041801905de007405f80bb040a01240f08efb1fea0c0404240e587aa2dea066c0490a9a3de42b88f9f1dee0eec0c685e904d9032600d808300320bbc00e800f0a9a08c47c582851ef23e7c77b83bb07aa095485a8585066601242f4401b81060064177801d001e153428285070ad2006c1f9813b019223ec0808589039a09b40f983a9092623da064c00f01060064177801d0ad615342b485050a0e006c072813a811300a406840758a9a42d403a83c3081901d60448ee68037006404182ef003a006c03a865909ca022c068858d005302ec01440759df60a7c15f82bd216a1022018cbcb17ce2fbc5a6804122e9006e041801905de00742b5800f019207cc145828504aa094c2a690b5081a0efc01880750786408c027850709ea1b4432184e50042006c56e8e3b05da33e200dc1e108ae112c00d80cc806315ac0f99023009e0bbc16e8117010e00940db81e100610326041801905de007400783a9020623ec08081270c8207ac2a680f1059a0b3c08380671dce0f0c064831e824f13940458ae90a662baa081c0190752020c177801d0ad60a1412988b10da21394045897a81e3006408090b5097a09ec069c9cf0a66273200ec00f003a034c11d856e81a715341f990f50032003c093840c803b003c11d801c819b47ec80a40cb85960d541a8832c817f0ea405c89cb0a76265200ec00f019615bc85b83bb0a9a0f0487a8019020e034c3338ee7017e022402480cd07aa00741b98f2900ee02ec042407780ee045a044c04903ea069c0f191b0803b003c065854d078243d42b78019216e034c3338ee7231200742128fa3088a112c361401d801e02fc066854d078243d42b78019216e041c1ea80bb0092022400e8f28817f006406680cb0ade15341d490b701a60f541e080bf0d5a113413240bf80320ea406690b707aa15bc27a8083017e26f44d082731c1237ec70584af18b5033600780cb0a9a0f0487a80f103e601242b78019216e034c3338ee7020e0eec8c483752432094c0a380cd02ce07cc90c825306ea045c8fb8f29245606a4216812b0205059e0b3845705b5059e08b860f21d5051e189919881e3032c2a683c10ade006408383a901e1048e1d480b705bd03c62a683c121ea42dc1ea83bb0ade003c1ba83330362069c8ad835f01e202dc0a340fb8b5e38242678e0a81d716bc7048cd31bf646f435a40cb8196006404180d10b5e03aa07bc049057e07b40898f4a81d7025c70440d38a9a0ecc2064021969a2f2c5f38beb00422fba068c2a51cc1032e00c800f01061534118911f078215bc1ea83d121ea13d42838107081a1f9c06584e50116034406980d5025e162206ac00f0462094c13e820c81a7103c7308e6719f238ec0108e6881a3078434083368197003c00c911f07a20f541d480b709ca022c4e44021808240ea00fc3a708f10066007832300320e9c007801f00320fc403080490476463c1fc854f1dba00842b74029937e1a7c4f140218caa190c868401f803240bc0078019003e08ec59183f10a9a008401481f303ea230c1bc40298a9a0fc401088c30051022e13b84db09a628f2031c0631a92054c6ca406382b6055468d4029801e08ec00c8049245a0fc403083f9074e1cec49d4021801e08ec00f8b2309ca0064030804900c607cc0d781a70042022c103802901223ab405d87fd0faa05e43f7408b8c860c3c19b4021801e08ec0f9808b03da07d41f8802081170124091807b12fe02ec22a40638d920062010c06107f20e9c073401f801e006400f804900c21fec2b483b707e20fe42a683a70e76039c76e842b1dce19c41c8401f8032003c15e82bf009201843fd83bb07e20fe41d3808a8033003c0108019003e018c2178f1d04021552031c00f0032018c010801f04760afc04782a71dbe430411f83148033008400f800f019603dc06a801f0042032c069800f01ee02e411d8b230a0e153c2a6801910520342072c02b0425034609d845501ca1fba00cc23b1646153416182bf057a0a9c0688f2d003200ac3ef87ef04ae06dc42187e301cb12e434f88068197018c010801f07e215341db80cb1186)) (q (ReplayFast.packedGroup 6 0x166c7104029805203a2080c05b18f101f62d19224805306a4007807d0202168c0148d4b1c920f840a589931baa0bf409041ad963602b20d4c07d020209740d3c04b03b502ae0a98183203901f603e805b0156003c08081c9001e168c7248d4b00a605bc40085ad224e393c72a84c721b501f603e80aa834b32a415c8d0c8347003c22e40ab820217cc2cd805b1c96353471c83e100a6068c055917d0dda04dc3708d9911ba106419f82231ca5068e0a8815b122a39420cdc4dd226d06362d68e6c82ff016c67a40e58c0e03920bcc5ad1d1905d62cd8d7282e3166c0b6c5ad1aed059e02d85a31c19040608081430202051e2cd8e048287003c284410d87c2043209dc05b0b3631f2097cea9049e3df480b412b9a46003c69041279ab2003c6ab4123849e151c24187d1026205441828b470a5104062cd81010245045e1db900e8203040408b85a302563534029817f024d04ae007812b1a96082c7274101822e04042d1812b1bae3534729804d045e135c1f0805307aa206409a812f1b3211cc7ac901d0022099a095c00f1a9604ac8448d968257003c241812b1a9504561dc84831e7646440af8115087904be2418d4d02571d040a890968203168c080800f1a960ae472741019ca204046a6411b807e45648ab4117822e046c074c0e9079d046e84986e10eda046c2cd81278bf63532091cc7301d3003c074411ba1261b843b6800f0b4617ec6a541178be601f600785a319d101161568149096e0e12017c239008a052415691b7124206e4017807d01bd0236156808d24622fb47d88f7505ad03ce0799230821b0f7c69f408987ba022200ec1e50039040e8178e0c80930f24024855281db0ac41fe40eb80b633da044c3e124b901e6044807f097201e408185191c3e385c69e80eb18c6016c70680ed0af63632076c061008a02443648113027e031c0e580df064203b2081c08900fe01e425c8103021a318c075ce1709a203ac69e410d9c2e134405d810c81a7050c069410d80b6383427183a71391040e03f80791c2e336c04483dd1c3e040c631817d1a79040e03f80791c2e016c040c3db1c1901e603f84b900f2168c04040fb883e041a040c5191c2501e6044807f00f203ec2d180808203056c3a040819a6e056c1f58dfd06fa11bc080841f02063864083808118b9041e0308258820734dc30d86f5048e02ba080c15b07d6151482a40fb8b4601fc0448dfd1c120df469b815b07c611bc1d89044810300f41be846f10261b5c3a58ecb071202046e040f79e6e1d2a078c2b9193903ae0ad908680f301fc03c85a31bf9039630283a280f301fc04485a30176335469b822302b61d7c03c8e09083a317203fc07f221503465f680d081ab0394470407f8b6201fc04485a501d607dc7588de501e2369c0758d61197e085c122818b01aa3f12078c0dd01d7358467f85951b4e03ac2878de481d733fc0ad83eb044a2164867800b17e5039623e8093009e050c5f685da81a73cec5f6810d02d501fe2d2807f2211020620191dc80ff1694044807f1ad221bc738407f8b6216940448d6107d6056c07280d3048a02bc378878f05ea107c8db80bd0292458c1d991b701d63974030839f010201fc8ef40eb855a044c8c890ef1b4e030409c828081a733fc02080d281cb02242d28d6102b60fac6f28d61121609140c580af01ab413c37640d39ac20fac67f80bb02fa05ec6418059083a3972068c77f23210336060903c81970fac0be40c980b6398a05fc3eb08de0a84005800d0a8a0874122872081330fac0bd40898112026405cc5a31c4902662d88088812f168c044401f874e194400f837306da0262047c13f018e305a044cf231c2902161f6901c80eb0f4432c82351d2646242294031806216b400785991cf100c6018867b001e01d2018c5ad010a166411a800f181e00c2042c58d010a16b42cc8088811730543bb4089801e02242698e731a0211bc09e8d6307d6056c5ae90c68113134c32e867f1ce634042378041228d02162d6800f1c7a11bc721865d09a60fa46a2815b049e25c2041c235006101e62b188dc80ef10546844075812e16642d78e18809313842144035877e1892018c70d023500ae1f784b080530f4c24840218072307200ec0430345006e16582b680330b4472d83eb1aa1003e041801905de0074327808300320bbc00e800f003600841958fc88043020c00c82ef003a196400d808300320bbc00e800f004200a401a8049005601d4064802b8ad6032c018802b22da0de201ac083003200a401083f305de007400d816d001e15341d480b9139e1fcc01889cb0a7a11344ca40318a9a14142838569027500a601083f30036020c00c82ef003a003c2a68231118643d4014804903e60354192858909de06da014c02101060064177801d003605b400783a9005243a414184168053153428285070ad204ec47b853f0a6621a408088f28043020c00c82ef003a003c00d802900620124010803500eb07b411d8325020500d6010800f01060064177801d003600a406480308043020c007801905de007400d8029006213d40658021006a190c03a403581060064177801d0036032c85a802909ea00842b5800f0062012403b80bb01ee021445881d7097900c60b682ef075202e44e78031139614f42da82f70582219c74c852e80630ea4069810105bd) (ReplayFast.packedGroup 6 0x46540a482ad031e0e540dc400b801616c4014400b8b62168c04980230042019402d8c7b00160f4c0ed8eb1029e00dc62b850122ea3244838807c8047168c0328023017201fa011c0650042026c05c8c910046024c119812d0d7a20040a2876d00021d347dc814281730084032805b18f6166c64b8b331662008c0968483213205140638bed0096057c21782a9071d008e2d8809b00b600840118c2f0df2040204dc02100ca179203fc26300fd01960078021027616342d8800a804316c4010400b81260084014889d0016008c032836300ca0104795809b19221db41ee84d10dc21d341a690c7042e04d47dc821f05190196032800f18720f4411a859f00e230ea032c659046a003c855876d0d7a324c1ef859f07ea06ec64a40238016024c010802900460d8c01480210126002c01181590052002c010811f21b1008e0118c33186a003c61c837d00c9008e020800f004643641a080f080cb47940784023991a167c6448c8f12da45d2005c093004200a400580d10255002e0498021001600a200bc66300ca005c01183ef073a07e40a0830d0552039a005c12b001e033c0868483001e0504063923102a202e461c8c2710a6002c09140b9801e02e2067c00f019e30cc6258c8d026e055a067c00f12de02e4067415998663cac64541578b3e3f2c4b68c8e81ef03dc1c5414797561d4a0a1cc8b18ae0f1c648412b8f2e0d8a090c66b0335047e370876d01373cac04d40e988ee0fcc16a84df03661d243358439086a058c31e80e8821b166c64640f189ae23bc8f383f4819f15ec61340b98b36323437c8c46812700845588021001e16e2010c021017202f476c80210126033c25c85a719b634f41f0816f09b60fd2067c021012619ec03c80b9019e06cc0108093085e059a074c3530d7d033e01085bf0127024c0108029001e02f476d85c903aa166c6e440938042003c0678093017200a4078818101d103c60788cd881d300c425c40cf817200840fb800f0172008401480cf19ba128c25c84db021a34fc0b783f4819f02e4010802901a2016c06740d1801e023e23b83d10336245438b8419011d033e66984a30b3e12e205cc0d1004200a409080bd156e03a408f80cf07ea1db406c803d0e9a0e2c067837d017204ac68c40d9809604fc8b380a1076e0362074c0e90286170a074c0e907c2170a074c03d06fa41fc3b6874d071603a4095c78309ae11cc2bd813920ea156c69e41218b1a034205cc0b901d3168c6c640b983f602e2068c0210052034466b91a30042003c66e83df20fe1dac7548bad1939034606880e9001e387c4268d38822b009c86340d181a21be409e8fcd1a790346007810d2129033e1f083dd1a75024e1ef83dd1c4d01c6326927309c615cc8c48a39093a13ac06740518e9a0e2c27a8ea08043008411980511dde00860288029004201c43cb800f011202dc04980d10d7a13443b682e70d690346007859b1ae1024e01e805324b6085c41e838b09ea49cc400800f0b360482038c0710b46024a038c02100a6168c21d800f0b362004687402180a200a40388797001e128c0b8879707a211dc1f08053033e3cd40a880b709ba245401083a902ee2722038c5a300e2024e654800f05b1023e3e2894680e3168c028802900b6166c038805307c2067c0b9407199ee003c0bf406d8a220d7a028c06d012600a444e8147011e168c007803d00a235bc81d88ef09ea43e43b6874d0712100c8e44051801e016c2bc812700a201c42178f1d022a2dfc2368473025604fc0684115807a08bc26b90d5080605241e291dc80e308bc0258579026a04e4053811502550146007805b0af2049c1f88b7f007a43e4697838b03ce1d542d6810b0dba35d402880710cd604148ea842f09c23f7c2d9814901da173a047c14700da024c01485a300a6003c02581570af617ec4008db50eda023c3b74157807a014c1f0800f06fa050c26b857b0e8217ec0ab8159211e2e3c5c9876d0212067c3a6839722260e241c584070496101427b81c082f311cc79b414780da003c04980290526014c00781790b46051a0bcc05307c2003c0a185a31b5e067c80e414387c200f484c81510dd63cd408286ed20c6227a036c09300da166c2d1858d1ae501b603680930052050c2cd80530af617ec4008db70eda1edc3b741438052024c036889d0b46166c0a1823707aa00f402d80910096231440c857b0bf636845cb876f03aa0fbc21791d5049a360418d8ee71f4e3ff419441438af61d045d28db880db01b4049802906fa050c6b58d670d7a1dac2d18d690a8e45ac4628d1e828701b4029859b0285051e4008e8282872004742406d8052024c0a1806d00a612a42cd819f07023cd20a1c3e107be35aa049c0290126003c3cb8093001e050c2d181a4828700a4049800f07ae00f444e81430b462d6c65481d509ae15ec665908f197204148ea80c705660c9a0a1c1a3012504862d68e8e812700a401e859b01261e5c09086f9136634c411884d7027a42547e583ab09ea07fc2b741218f2e35ac029819f1362090c05b8f0302f1024e2cd805b0b4600a401e83451a1232ac67b8d1300a607546668231016e20f426b907f0af61d0440083890716423c3b78cbb02a2343c20184f5020a013c1268093018e120c8a2861507de10bc7d391fb05663bc426240298052050c014814681d3)))) (q (q (q (ReplayFast.packedGroup 6 0x7414c41ab8296044c20c80e31dde11640d582f1065e472c834803481d310640698165029e07fc0dc820303f603a4140807681d3080c150810d0d920e9c0f98b5701d10a861be8918853f16840fa40d381ba034c0ff420f841e06a207bc4fb01ed0a6675881568527410437688ce852319ac1f9858b130648ac1b7860f0f3903d607a81c0851b1694078428b850203c20c2c15b03090a26285800b03fa2662143c93703450a160c59032850316a403c427d89f613f40684279923a014c0f48f9884ef08140ac81810b2a05fa139c54504a903d60de80f50201074e52c80ee81eb03d405441338906406c5a581d3026500b60b7802d035106ce10181af1f66075a099c89306ae04ca074c50b14bd024e0f9809280370fcc0d9874901fe058c1ae801b079a0ee40744271a3c6080a137c22103160b12136c15102a648c40fd426b842e3ee2134c6ed0e321eea133c0bd236e02e2132cf29084d097e42281a8836b02f476c80ee829f054c0a740d581aa126c0da41ad8662078a002c3ed049e2dac1118005000206b212ecfdb02dd09660eb8fdb02cd07ae90e909080cf07ac033418383063cd2055c1390155095e09c815324b20d9a12ad0750dda4202079c14101e504be1f6812e806b0f2401a4129a37e04a20cbc37d032d03e61f980f8847f0fb411f425380163e82125c3ed0a8e093c0c58247968e02ba0a7c15b029d08fe1278ebf1d21034e23e80d2847b05440a988e103f5071612f86ec8017002c0e2423b8016123a11bc00b121508d60058c0c844b002c6024219801639f2106c00b1655082e0058c06840f002c5fe420580163402101c00b19fd08060058c0083ff002c61841fb801632d20fac00b1a0507be0058c0e83db002c5bc41e58016320a0f1c00b1bc9075e0058e5c839b002c73b41cb8016385a0e4c00b1bf9070e0058e188383002c70941bf801633ea0dec00b1ce106ee0058bfa8373002c67e41b7801632020d8c00b18d506be0058e408353002c71841a5801638f20d1c00b1c7d067e0058e44833b002c6a2418d80162f3a0c0c00b1c8505fe0058e7882ef002c6424175801639ca0b9c00b1d0105c60058e1482df002c6c9416d801634720b3c00b1b4d05660058da882af002c6bd414f801636920a2c00b1b45050e0058c488277002c6ce412d8016361a095c00b1cbd049e0058e5a8247002c63b411f8016376a086c00b19dd04060058e5881e3002c70440ef801631fa075c00b190d039e0058c5c81a3002c6e740cf8016378a064c00b1b8102e60058c528153002c6f0409b80163312044c00b1bcd02060058ba280fb002c67140778016335203ac00b16a101c60058d6280cb002c6af405f801634a202dc00b1ab901460058d508077002c62040378016328a018c00b1ac100a60058d64803f34dc005c0370b3600a400f800f0aae002c6a68041006235ac8298f27024e40bc04440318052166c00f8037012a155c005805b024e0f6c014801f001e166c01b8557007634c402d81271a9a01045c080a9001640bc1d384110112111c88c8030807700a400f800f1a9a010428091751ae2128c0b640378b3600a400f800f001632ac81185b11a7d00a62d88037012a00a4005803b00c20e9c274403b806e016c2cd8029003e02a40078e391c1e1be41188e6507a201c40c640378b62166c0058029003e003c01b90231f9208f409a805b1c1e40bc71386bd0ed61ed401d8d8e806f166c014801f001e002c66e81f30d9203aa018c01f0462002c0f9800f033a06e428881e10a6d00a62d8801f005200dc018859b001e372404d8e26805300c42cd805b001640bc00f800f005100de018859b003e003c2d88e04806300c401b86f900a100de2cd801f001e014402f80371bde026c742403780be0144018859b07c200dc00f800f098e03bc223405f8b36016c00f80a9001e002c8178e6517ea137403a40518062166c02d801f001e002c71c8dd7205e07bc72840378082007c1fa80510ed900c6005801f2046166c0078ceb199a00dc68780770016007c811859b001e00dc0188d171a1e33ac5af80a922ee13d410c40378016007c811859b001e01f2012c3d100e1007e2d8800b0b46009402d8e0d07b6002c2d18025003e34f402d8e0d006e40bc712821909ea00ba012c01f0f2e009202ec1531fb1009600580650b4600dc65480b30e6208bc8328b7f0152044c79e8291004a017c02e88b10b5a45b416b8d751e2a05d2032c05b006e002c2d180b9016608bc0328731019215ec04040b9801600dc0f985a30d9205fa040c5bb1b3d00de00585a3006e025402d8081006e1e5c00f40378b4600dc6e3800b003e34f402d8e0d205e389404dc501043100de00585a301a2002c07380b300b6026c2fd876d0e9a00dc00f85a3225a377a04dc00b0b46033c00580b90136039e2d1800b003e05fc8178d0d16ae0862068c51b1951033e65481871ad102e600585a30192061c0bf401f8b62168c0058e0300b638dc00f92351ba9007e2d180b919d2352c01f801f07ee392200fc5a30016016c71b80a91106395400f859b1ca502e62d8800b0b46016c71b809b1c050126024864b0d7d02360a0808c813702cc20e40458472011200dc25500363c52049c14d076901f681780ea80cb02cc1e98202806f107400540298b62383a011d1710f5a00147bb40218472) (ReplayFast.packedGroup 6 0x404a8253006a00bc26e80730127048c52c80f080e711dc1f980410ea21b7c3a5814d04d64452016c0730032000404a83d7005a0a340eb402d822601041f38059005a072c0de820b04b205ec7df80c7039a078c159852a805b044c01691910e7e02aa039c019000200d48fa802d8d9601cc0644019803203340168001018606a40d884e10bbe00e46e581eb034900b6066801900020254089818d035200b41eb81a5013e00840b7402d800206bc60c802d0456024c06840cd8f2e0002062c4310521006600080c5019a00643cb81a3034a05f40d840cd8226011c06280010f2e06a40d181a5013e1e240b78403232d0316000851901871e5c441819e804f086c01340b1848a43b2055c04122960452037c1af041e072201ac0950366072a017c281044643cc42c8170804347540a080ed064d00661f380188007074c0e04001801e000c000910b0391000e000807d0042000c78681a5005e05bc09c80d1035e0524119850b04fa0884512402fa13205840af80c7027e034402589b5031a06bc11983e50552029c0d882d70a16088441d827d03ce29ba010c00100fa000c4da8021045e0fcc0a48d8312ce0ab41dc83b501860a0c13d81f108620cd42c5858906b63a62010c9b5031a42640b0815f22b60082001c04b035e068c1f5800301a2146c0d88053119e1bb43c18719005e05bc0d381a5099a02ac7ac8367020a0304201916e805f012c09f818b0442432c1198305022e029a001c1a307d608bc77781a508de000c0d888cf0dda1c047a7801124a6259c0b7800b876e03ca001c11303e6477a000c00f0002000c005802f006a01bc0ea81e280df00d40178069017a02c201ac02f00d202f48db402f805e03140178035205e03340b381d700de078a066c02f006a40bc2d2812d01e20324037c463225900be0ca8267205e0fcc11c8967005e319c1dc828e806b00d403780c5817a0794058c4fb051101be063813f1686012c08980df2132058424180c7027e04c402583f3200e0c7405383b902660b4c1324035827e2d0c01a80e70b4a079201ac3f3161e0ee484c815f02c2031c09f804b0122044487a91b105ae3ca41a380331d920772005c0030015006e91086fb125d002e10185a500ed000e000800b000600d400d81d503c608bc01e83f30292259c0618fb9077210bc3a5879103ad006e786803500de02c402581490466029c1db83b9014a054c2398139003610bc061850b09f62894503842f01f2058c8c38561018a038420182ae8187012c1198149014e0ee41db8d83055a00841418335067603e431140a580a613ec0ea810b014a055a037c03d00a63b4c0ea875501521b74052806e8163014c1f38ed309f61d2c08587570a6a453201ac04b04c602d409f80c7213205440b0815f006a082c00a81d503ae078c2178f1d012f1dfc7984035a132057c0b08151018e04fc0258263016a005400d842f1e3a031c00b82a905e60b5c15681d50101006e02984fb03aa042c052811e802b014c39590448007002c00080150006146c0f240038a363c3407781430006048c217804b029208cc05383b7244200d2001c4fb06fa0f9c0bc874b0f020e2c317800301d6494c27087031b950056000800b07ca079400a83e5024610bc2918034802b42640af8263016a00541de83e50b4203ac14883b904de2c3c05c4015a132057c241813f17da098c05a84e1002a006c01ac5a101d5006e059827508a2276a00ac3e50419002e005805300d202dc10184fb03aa042c04d81df0b420dec0fa400b8002002c00a81ff040606fc0fd902f09f611cc0a9810d07ce016413886ed0eb202c425382430a263a6c0fa862f0f021e1437f874f03a2494a00ac0010016080c13180b500360a7a005c263016a000400580c723aa07fc101807507ae40bc0898327021a0acc137809a801730640ff4001801e0054000803500d202f406c814f02ca46dc0fe800b12ed00d602580530292076c11980a707660edc01a8097039a13ec0ea810b019e02960ef8020812f014c46786ed0dde1c043a6824d0526059c0de8139019a199201ac1490096024401e80f324622fb40a88c0902d6227c07f80fd06be100c80d83a507121d2c75488cf208a049a00ec37d1e890056000801500a606e410181bf1fca0fac376837d22ca06e200ac1b9040608f482185e08003003c00e8035000200540db81b5017a056c06c81650286052409c895e802b00540a78097039a059c0e581bd07d611d409c82c9030a01e204bc097002a053c089804b06fa0524052846f099a0fac2a280bf0ed204b4383813904ae208480140a58502070200ac13f168602940e681bd08de13341f581cb04020894105813f0226012c06380df053a09d420984031f8204641be91910622078c11b85cf0086062c12282fb20de1c840eb86ed00b206643c18711002a108c21084950342030c27340a5812e04fc089804b018e09d4201809123220aa427d80d70d9203d423783eb0a8a065a000c51b03ca03bc0db846f07d60df48b286ed1fca000407b4035803a07fc0df81b908de0fac101837d1e9e056c1f586ed0f1a411417a80fb0219007620c80d301d23b640a5804b1dde085c0ed80bd00f2044c33d80e3053a06ac1d3801d00f219ec77783d3029600d414581d6806b2b7c377875b094e144c01a80a5094900760b3812d09f6)) (q (ReplayFast.packedGroup 6 0xb62ce81ca800f001c01681d70002384410c402d8002001c10c8547049e0fb4002902f03ca014c05686ed0dde1d3412681af06fa00f412a83891f9e0e340b340078b1a001600180230406475403a8001040a089c00281fb09060c440fc803f04da0c1420d824b0b9e00b4282809a800b000c03e837d000208141f680050002000c102808515be001a01fc0030906440c0fc826d01360c1412540358002000c10280771d821ee4003402d800601d41138483062207e413685cf060a092c04d818f12ad009e0fa8003000216641024023800600040244019818e050415484f8800f07fc817810c800b12ac3764003800a001c1f685790032000c011802d01de023c1e884dd0832048c24f80590286009c0d8402d804600640018005000e15e4016808f0f960692016c0530032000c002800707da00b41e884dd0832127c01a813b004e06a201ace11000d00b601180070d260402011c019005a008c0a180070a8e2e42011c019005a05a4106800323aa001400383ed012a120c05b813d049e151c08d80230172085c02783110282464488192311dce25940ec8128805f0fbc1284005800a00bc0e58797035d009e09b8026805f00bc2cb8006805f00640f28039000e3e5c760402d800e422c8494005800a001e016801900060004003817500de05dc0478899043100b600c80030002001c0ba84dd083201bc0bb803902563f6c0ac849f07660f443cb802c800f01bc000801902ee001c11a80030952436409e86df0dc63aa43ab824d005e04ac1f39045225236ec7928ecd00ae4534379913d0212071c39b402f800200640bb806f21b21b8c3a7802f1da60862017c13d0032000c1f78001085e01bc0bb80531e5e02244998fcb009e077c0f484f5038600bc1188ffe8033000401a8019007e1b240ef81f300de024c044403f800200d40c08001006a025401f808904760bfa01fc041000200d409581131fb646440ac4035806a00fc08d80a901a2436404586df019e3aa4817902b023d00fe01f803500ba49340a2405d80ba48d400c405d80ba00fc926813a80bb044c09e803f20561bb437090c7232205ba01fc547172200641f6803503e61b240808059026e009c0d24035a3ea00d403083a701ca017401f926880bb306401a902f074e01840728591007e07342ca8166807f020c00c4035983200d401f85d504ba06a201ac0d1023e2e9c0ab402f8f2e3f2c118921a804f010402e4019804e006404a80bb083a000401a8059005d00d6095859d01e100be000802f00f63efc044402f83863d940644027822600bc00c9191055a467c0138403062a241c07140278cbe009c379402f80d6088c04c8035003201040178c191c3e021c86c8e250dbe40bc754902b1c1900be04c8019008236340178fdb0205026601a8857003101ae00c9201006b00d410d8001006a088c715403580324454371874f00023b1410c40198392006409b813d02de30640d24019812a02ec20e825e800701ac04f800302ba02641f680348007000c00c809f01320cc40ab400380d6006404f8099016200e41f68003224a11d449486f5034a151c1204003828a000c0b740b18032026420c80b5000a02c40b340b5803202540a680b702ca1282058c3d1029a147432c847a80330064035c09f01321f2c0d14019813e0264035841902b600642f0804f0dda1b8419f9209035901ae05882070376027c01c80530132233c37686ef0dc2093418888dd042e0cc405480f322064644242841b020a173c035818f075d02c6065809e815711bc59a409f8132151c12781b702b641bc43b86ed01721b8438c81b10b2a43640a180d501dd000e1f6854700063a7a04cc06f000202640ba809f0002014c0bf8419012a09dc42c8019009e08ea04cc09f000200e4029809902fd027e0008176810f021c84840938a021cd2043c12f0dbd01ee10d81ce80e741bc3e681cd205e075a037c0010301018e3a79178809316441024013843600e41f4846f1f5a3e4c0098eae808f13843358375009203142914035826e254a010c3eb1c360072001c6f5003900060018035008e01bc0d8842f1e3a000404a800f031a26d4031807307ae069484986df0dca3aa4767802102de054c3179107033e090c2e892208043120c9378021061a1dfa039c42f1e3a106426e8121033619cc3bf846703c2448a037c001008e01bc0d18063119e1bb4370920880df00d40d88047800200d4023800f03ca1e5c13c81ca808f3cac0004035806a011c031c00f035d011e01a8003020e107c36483a7083a0184089902f07e20004023806302ca155c04a80bb010e034413e827f0a1608ac52d4047874e40bc60c8287034900d60018001006a041c20f83a7205e0fc400781cd126e16540de8c1902cd00d60008003006a388c20e40358aae000c1d3873b05f60184364841d205e00040f9827f0a1613ec0c98165029e088c52d402f9b1a1654712402d806a11dc26e87510dbe480a00cc87b021e1f1a001c00f00020064016800317b22f2459083e7108209845cc8952800700b400c80b504c6000a016c00100320a5414d8047022601ec34a80df080604d40168bd9179208a45cc8ed6805b01ec5b290c70dbe3aa427d80b0803300b400c806f000100b600c802d0007000401780030126075a001c00303ca06f409e853080074524001402f8752) (ReplayFast.packedGroup 6 0xe400a83ef085e424c09e86e3226a3f2c126801909ea00b400482311f4e0e942888956805b167401640319da6008a017c007016d00b6007801e805316442c6800c804f16440068003013a000c00381f6804b008400e816502aa27fa002c0070009000600081ec804700040ce4021800205b200fc00100e1007600080648033000402f401780020baa00ac00100a100460008036801b0004018400b800200a2004c001003d001e0008007003e00242d28030801300040078071000e167400f40078002146c01b800900be087c000851b006e001c02d813d033a002408e805e800f00040f68007010600c2004c001033a49b427a80010012146c7e580368013000428d803703da0bac09b813d02da016c23e822d0119001e000851b006e3cac0ce4005800200ea001c05b0003001c0008003040a0024000817f1e1a00040028175000f1644003400980220024131800b00d20004002800d03ee05d2008c011001b00242cb80068013000c004800d00f900460008003040900360ad800b0bc21bb43a68ed3000d0026004800b000a069414980068013069c004400b800e0004002800b0b2205d2005c00d0096002c1f584a9000e000476c80dd002202cc0e1812d0392150c23a837d0e661e3442f8519097100460ed80e6801b008c003400b800e12a42ab807e801312a400380010386164c003855700f1001e0038003000200241028203001601dc00681c50069003600181b9000208140058077038a2db2005c005000606fc03a8082801316340008007000a06f410c80090dda1c648e98f46801300240f280011d3e0862004c005037a00240e6815b030e000410c8007032a08dc7f74009800a3c340de4007800e00240018203000a06f47778001000e002410c8003040608bc01640098b1a000c0048077000600042ce8204801316340018227000a06fc1188025004d001e0f180030b1a026a002c003000e00140dc846f00160fb40048fa90006001c00281b902b6002c1f68fd68013000c003837d00f9001e00a8091009616340a482331b06029c05983b70022001c0638131212e2fb4182800902d6024402580151b0602cc0a48233014e0edc1dc8007212e031c09883050012098c44e800b002e007400691d508be0ac400c401d8096052411980a7076e0ee404880ed113e104c228801991820c4406385cf003200cc0c8850b09e500260a8800b07da0d7c0c4824f0a8e091a003c00b000e00240ab814300a608fa003c00b07da07940b3800700a604e40e68f591fda40840608ee2802300546c180b30b1a002c1f68011003a059c0f281af00a60df42a38254803b002c004816f001600546c18009016602940a14011802a012c0a48233014e0ab41db80f3001b031c00582f3002d0026004800d07da00440044015805e008400380d9017a002c00a824907da16340e680730a8e1bd400e81ae804300bc0038021005e16340e6402f8b4a0052010c01500160fb42378b6d0dda16340108d4102cd00862c684a9001600545b686f10f1e0fb40ae80ab00f1005600a858d03950026239854307da095430d80090e0e494a008c0111eb100562c8800b8002000c102800b0b1a0862005c001001605fc0178159000608142a2801507ca05dc0108180802b0004005804102fd002e01e8001005e056400583eb02fe00fc00a81c2807f000400583eb02fe0f9c095902f000e000c1028263048a087412d80bd04722672005c001005e05640018205007e002c0bf8043038609142419099201e05441828269015d010e000802f02b2002c0bf80158002000c102822f0906013404881ef06164264063813f0b762fb40a8815f02ee060400a812b0612025a005c03f000200bc0ac8003040a12a402281350086002c4c94045807e01140218001005e05640018205027e3d82022c03f000200bc0ac8003040a010c059817702b613340298183071a4082021c001008302fc0e1403f8002000c102802f02b221fc10c402f8002000c102803f009a046404881ef061601041ec83e707d604ac0bf902f008a0c148db82ad12ce052411c919b017a0edc19a836b0fea010c0174045800201041f5817f07ce04ac003842f07b200fc08c81ef0616000c10281250dfe1e04317817309c2012402284c080930134048804306c200ac022c3b712cd010e789842f02c601b44c34041800211cc020817f000e010c0bb8053203a1bb47ac80111e9d010e000804102fe001c817812b00b20dfc1394041800204e401f8003040a01040bb87711ee2100c0224041800204e401f8003040a014c3d5801112ce0004001820507aa417c2a28218807f01bc0008089007e0864281803d02fe057408c8003040a059409c81490a16281a01fc00100061634102403d80de00040448043000e140c002804b044200f40ac813902a60524020871b00c600fa020c149000202241108503050a070c11984ad144900fe38d871d0e261c145de9152807b001c00080890442062c0218503000a120c01e900f1dfa0c1414e9077219500f60038001011208840c58483000a100c8078181060a051c8234017800a0fb412780170dda407c84c4017849e001c2a180050e323d5c241804b2132403c063813f02a205840af8297060a08541088189042e08240508017055200f4926821300ce02f201ec08101a2047c79480150171))) (q (q (ReplayFast.packedGroup 3 0x8409c8473002a00740b284cd02aa2814003826306ea08cc50080250abe158424c8a0b0f0a1ac4353874f141228341a180da800f001c05e895e802b0014016800b0026003c006866b0056006c00a82a300aa21c400440378096052400383770146029a01ac00f1e560032016c013001e168400640278026007c0028027002200b4019c00d1132008a016c01f0026009c0088003000a13741e884770046023c3cc92790029004e00f8591003e004c2cc800a802700b400680330022001401c801f0046004c60a80090e960b8a016c00d006a00b400e4035800a00cc0089277003d00ce014801e805b0014011858d0022) (ReplayFast.packedGroup 2 0x5940aa8137092d00260038011000a003c01940078002000c1e9803680030004008800521261b8c3a78013001e00c400640018026003c00680010b4a0022000c013000e00dc1db8149004600b40058017000208cc0238013001e003407985650031001e01b83b9076e0524011802d0016004c007800d000a)) (q (ReplayFast.packedGroup 1 0x1c0088001006a009a000c0230012007c0148011000a000444c800c8003002c010800121ca000a005c1190012007c014802f0022007400080030042) (ReplayFast.packedGroup 0 0x46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27208 : (runProg 6 (evenMask 217) (s27208,get4 s27208 0) p27208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4026 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1040 u116 116),Z5062,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2112,(R Z6617 u104 104),Z2112,Z2112⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7647 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z186,Z4316,Z186,Z186⟩,⟨Z1241,Z5361,Z1241,Z1241⟩,⟨(R u101 Z2316 101),(R Z6858 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3267,(R Z7817 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u91 Z558 91),(R Z4587 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),Z5805,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2557 52),(R Z7014 u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3443⟩,⟨⟨(R u16 Z796 16),(R (R Z4774 u8 8) u36 36),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6164 u71 71),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2815 56),Z7318,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4094,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1102 21),Z5093,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2181,Z6701,Z2181,Z2181⟩,⟨(R u121 Z3137 121),Z7676,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z294,Z4420,Z294,Z294⟩,⟨(R (R Z1330 u10 10) u30 30),Z5409,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2378,(R Z6892 u71 71),Z2378,Z2378⟩,Z3283⟩,⟨⟨(R Z639 u5 5),Z4638,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u94 Z1537 94),(R Z5990 u98 98),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2639,(R Z7065 u71 71),Z2639,Z2639⟩,Z3525⟩,⟨⟨Z908,(R (R Z4803 u8 8) u36 36),Z908,Z908⟩,⟨Z1814,(R Z6370 u104 104),Z1814,Z1814⟩,⟨(R u56 (R u52 Z2870 52) 56),Z7368,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4166,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u85 85),(R Z5156 u36 36),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2252 108),(R (R Z6740 u71 71) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3192,(R (R Z7745 u98 98) u104 104),Z3192,Z3192⟩⟩,⟨⟨Z406,Z4502,Z406,Z406⟩,⟨(R u91 Z1381 91),(R Z5550 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2430,(R Z6949 u98 98),Z2430,Z2430⟩,(R Z3315 u120 120)⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4684,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u27 Z1559 27),(R Z6032 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2700,(R Z7117 u71 71),Z2700,Z2700⟩,Z3614⟩,⟨⟨Z935,(R Z4856 u8 8),Z935,Z935⟩,⟨(R u101 Z1896 101),Z6490,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2935 121),(R Z7504 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4256,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z5276 u36 36),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u108 Z2268 108),Z6824,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3233,(R Z7775 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u74 Z507 74),Z4546,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1398 27),(R Z5754 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2467 108),(R Z6992 u98 98),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3373⟩,⟨⟨Z766,(R Z4752 u8 8),Z766,Z766⟩,⟨(R u91 Z1598 91),Z6098,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2768 56),(R (R Z7149 u71 71) u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3663⟩,⟨⟨(R u52 Z999 52),(R Z4884 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1962 37),(R Z6566 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2955 57),(R Z7540 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4040 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1046 21),Z5070,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z2138 u44 44),(R Z6621 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z3075 u44 44),(R Z7652 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z190,Z4342,Z190,Z190⟩,⟨(R Z1251 u120 120),(R Z5379 u36 36),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2325,Z6869,Z2325,Z2325⟩,⟨Z3271,Z7840,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z582 16),Z4596,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u21 Z1467 21),Z5816,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2588 u98 98) u116 116),Z7025,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3469⟩,⟨⟨Z830,(R Z4781 u8 8),Z830,Z830⟩,⟨(R (R Z1734 u36 36) u38 38),Z6258,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2855 u120 120),Z7337,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4110,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,Z5099,Z1111,Z1111⟩,⟨(R u108 Z2197 108),Z6717,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3150 121),Z7681,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4436,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u94 (R u74 Z1345 74) 94),(R Z5472 u36 36),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2382,(R Z6898 u71 71),Z2382,Z2382⟩,Z3294⟩,⟨⟨(R Z644 u5 5),Z4646,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u94 Z1541 94),(R Z5999 u104 104),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R Z2645 u116 116),(R (R Z7087 u71 71) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3564⟩,⟨⟨Z918,(R Z4807 u8 8),Z918,Z918⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z6392,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u56 Z2874 56),(R Z7375 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4194,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,Z5172,Z1158,Z1158⟩,⟨(R u108 Z2256 108),(R Z6771 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3196,(R Z7756 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4514 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1385 91),Z5586,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2437,Z6954,Z2437,Z2437⟩,Z3321⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z4700,(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u27 Z1570 27),(R Z6062 u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7132 u71 71) u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3620⟩,⟨⟨(R u27 Z954 27),(R (R Z4861 u8 8) u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1901 101),(R Z6534 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2942 121),Z7510,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3883⟩⟩,⟨⟨⟨Z141,(R Z4274 u36 36),Z141,Z141⟩,⟨Z1206,Z5312,Z1206,Z1206⟩,⟨(R u108 Z2274 108),(R Z6839 u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3240,Z7790,Z3240,Z3240⟩⟩,⟨⟨(R u74 Z511 74),(R Z4560 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1402 27),(R Z5769 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2516 121),(R Z6998 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3380⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R (R Z4758 u8 8) u36 36),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R Z1628 u30 30),(R Z6116 u71 71),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2796,(R Z7160 u71 71),Z2796,Z2796⟩,Z3670⟩,⟨⟨(R u52 Z1008 52),(R Z4891 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1972 37),Z6578,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2975 121),(R Z7545 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4000 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4048 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5074,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z2144 108),(R Z6626 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z3100 u116 116),Z7659,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4360,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5385,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2345,Z6875,Z2345,Z2345⟩,(R u56 Z3275 56)⟩,⟨⟨(R u74 Z605 74),Z4610,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u94 Z1483 94),Z5854,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2593 u98 98) u116 116),Z7030,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3489⟩,⟨⟨(R u65 Z872 65),(R Z4785 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1786 u36 36),Z6282,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7342,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,Z5113,Z1134,Z1134⟩,⟨(R u108 Z2203 108),(R Z6723 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3180 u30 30),(R (R Z7733 u98 98) u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z326 u5 5),Z4458,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u94 (R u74 Z1352 74) 94),Z5479,(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨Z2401,Z6920,Z2401,Z2401⟩,Z3302⟩,⟨⟨Z669,Z4664,Z669,Z669⟩,⟨(R u94 Z1545 94),Z6018,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u52 Z2651 52),(R Z7093 u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3572⟩,⟨⟨Z925,(R Z4827 u8 8),Z925,Z925⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6458,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z7386,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩,Z3864⟩⟩,⟨⟨⟨Z88,(R Z4216 u36 36),Z88,Z88⟩,⟨Z1173,Z5190,Z1173,Z1173⟩,⟨(R u108 Z2260 108),(R Z6796 u98 98),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u94 Z3200 94),(R Z7761 u98 98),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u74 Z491 74),Z4524,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1390 91),Z5678,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u16 Z2444 16),(R Z6972 u98 98),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3337⟩,⟨⟨Z724,Z4724,Z724,Z724⟩,⟨(R u91 Z1584 91),(R Z6072 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2734 101),(R (R Z7137 u71 71) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3637⟩,⟨⟨(R u91 Z971 91),(R (R Z4866 u8 8) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1939 101),(R Z6545 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2946,(R Z7525 u98 98),Z2946,Z2946⟩,(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4290,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u56 Z1214 56),Z5322,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z2284 37),(R Z6845 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3252,(R Z7805 u104 104),Z3252,Z3252⟩⟩,⟨⟨(R u91 Z541 91),(R Z4568 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),(R Z5774 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2532 121),Z7003,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3386⟩,⟨⟨(R u16 Z780 16),(R Z4762 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u94 Z1643 94),(R (R Z6132 u71 71) u98 98),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2802 u120 120),(R Z7165 u71 71),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3696⟩,⟨⟨Z1026,(R Z4902 u8 8),Z1026,Z1026⟩,⟨(R u101 Z1996 101),Z6590,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2979 121),Z7556,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4078,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1096 21),Z5083,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6665,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z3112 57),(R Z7665 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4398,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5398,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2353 u38 38),Z6882,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u56 Z3279 56)⟩,⟨⟨Z618,Z4622,Z618,Z618⟩,⟨(R u94 Z1529 94),Z5954,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u52 Z2600 52),(R Z7056 u71 71),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3519⟩,⟨⟨Z896,(R Z4793 u8 8),Z896,Z896⟩,⟨Z1799,Z6354,Z1799,Z1799⟩,⟨(R u56 (R u52 Z2864 52) 56),(R Z7360 u98 98),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4150 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1138 94),(R Z5150 u36 36),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2214,Z6729,Z2214,Z2214⟩,⟨(R Z3184 u30 30),(R Z7739 u98 98),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4476 u36 36),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u27 Z1377 27),Z5496,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2415,Z6929,Z2415,Z2415⟩,(R Z3311 u120 120)⟩,⟨⟨(R u16 Z675 16),Z4672,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u94 Z1551 94),Z6028,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u56 (R u52 Z2658 52) 56),(R Z7112 u71 71),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3589⟩,⟨⟨Z931,(R Z4846 u8 8),Z931,Z931⟩,⟨(R u101 Z1892 101),Z6482,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2931 121),Z7395,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4242,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u85 85),(R Z5212 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2264 108),(R Z6819 u98 98),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u94 Z3204 94),(R Z7770 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u74 Z499 74),Z4532,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1394,Z5735,Z1394,Z1394⟩,⟨(R u16 Z2451 16),Z6977,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3352⟩,⟨⟨(R u16 Z732 16),Z4732,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1591 91),Z6090,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2755 56),(R Z7143 u71 71),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3644⟩,⟨⟨(R u91 Z980 91),(R Z4874 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1958,(R Z6558 u98 98),Z1958,Z1958⟩,⟨(R u57 Z2951 57),(R Z7530 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z177,Z4304,Z177,Z177⟩,⟨Z1232,Z5338,Z1232,Z1232⟩,⟨(R u101 Z2307 101),Z6850,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3263,(R Z7810 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z550 91),(R Z4580 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),(R Z5782 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 Z2552 52),Z7008,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3410⟩,⟨⟨(R u16 Z787 16),(R Z4769 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1657 u80 80),(R (R Z6140 u71 71) u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2806,(R Z7310 u98 98),Z2806,Z2806⟩,Z3713⟩,⟨⟨Z1036,Z4949,Z1036,Z1036⟩,⟨(R u57 Z2076 57),Z6600,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7566,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R Z4016 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4028 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1041 u116 116),(R Z5063 u36 36),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2117,(R Z6618 u104 104),Z2117,Z2117⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7649 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z187,Z4328,Z187,Z187⟩,⟨Z1244,(R Z5375 u36 36),Z1244,Z1244⟩,⟨(R u101 Z2317 101),(R Z6860 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3268,Z7834,Z3268,Z3268⟩⟩,⟨⟨Z560,(R Z4588 u36 36),Z560,Z560⟩,⟨Z1446,Z5808,Z1446,Z1446⟩,⟨Z2560,(R Z7015 u104 104),Z2560,Z2560⟩,Z3445⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4776 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6238,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2850,Z7319,Z2850,Z2850⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1105 21),Z5095,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2188,Z6709,Z2188,Z2188⟩,⟨(R u121 Z3138 121),Z7677,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z295,Z4426,Z295,Z295⟩,⟨(R Z1331 u10 10),Z5410,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2379,(R (R Z6893 u71 71) u104 104),Z2379,Z2379⟩,(R u56 Z3284 56)⟩,⟨⟨(R Z640 u5 5),Z4640,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1538 94),Z5994,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2641 u116 116),(R Z7066 u71 71),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3539⟩,⟨⟨Z909,(R Z4804 u8 8),Z909,Z909⟩,⟨Z1815,(R Z6372 u104 104),Z1815,Z1815⟩,⟨(R u56 (R u52 Z2871 52) 56),(R Z7371 u104 104),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4178,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,Z5159,Z1148,Z1148⟩,⟨(R u108 Z2253 108),(R Z6742 u71 71),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u94 Z3193 94),(R (R Z7746 u98 98) u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R Z429 u10 10),Z4504,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1382 91),Z5556,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2432,Z6950,Z2432,Z2432⟩,(R Z3316 u120 120)⟩,⟨⟨(R u74 Z704 74),Z4686,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1560 27),Z6038,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2703 37),(R (R Z7128 u71 71) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3615⟩,⟨⟨Z936,(R Z4857 u8 8),Z936,Z936⟩,⟨(R u101 Z1897 101),Z6491,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2936 121),Z7506,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4258,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,Z5282,Z1201,Z1201⟩,⟨(R u108 Z2269 108),Z6826,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3234,Z7784,Z3234,Z3234⟩⟩,⟨⟨(R u74 Z508 74),Z4548,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1399 27),(R Z5759 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2473 108),(R (R Z6993 u98 98) u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3375⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z4753 u8 8),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1606,Z6100,Z1606,Z1606⟩,⟨Z2771,(R (R Z7150 u71 71) u104 104),Z2771,Z2771⟩,Z3665⟩,⟨⟨Z1001,(R Z4886 u8 8),Z1001,Z1001⟩,⟨(R u37 Z1969 37),(R Z6568 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2956 57),(R Z7541 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z3994 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4042 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1051 21),Z5071,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6622 u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u108 Z3090 108),Z7655,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z191,Z4346,Z191,Z191⟩,⟨(R Z1253 u120 120),(R Z5380 u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2329,Z6871,Z2329,Z2329⟩,⟨(R u56 Z3272 56),Z7841,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4598,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1470 u30 30),Z5841,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2590 u98 98) u116 116),Z7026,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3470⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4782 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6262 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2856 u120 120),Z7338,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4112,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5100,Z1114,Z1114⟩,⟨(R u108 Z2198 108),Z6719,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3155,Z7685,Z3155,Z3155⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4442,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u74 Z1347 74),Z5474,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2388,(R Z6899 u71 71),Z2388,Z2388⟩,Z3296⟩,⟨⟨Z647,Z4650,Z647,Z647⟩,⟨(R u94 Z1542 94),(R Z6000 u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2646,(R Z7089 u71 71),Z2646,Z2646⟩,Z3566⟩,⟨⟨Z920,(R Z4810 u8 8),Z920,Z920⟩,⟨(R u37 Z1879 37),Z6393,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2875 56),(R Z7376 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4196,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 Z1160 21),Z5181,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2257 108),Z6773,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u94 Z3197 94),(R Z7757 u98 98),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4516 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1387 91),(R Z5616 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2438,Z6956,Z2438,Z2438⟩,Z3322⟩,⟨⟨(R u74 Z715 74),Z4704,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1571 27),Z6066,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7134 u71 71) u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3632⟩,⟨⟨(R u91 Z964 91),(R (R Z4862 u8 8) u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1902 101),(R Z6536 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2943 121),Z7511,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3886⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4276 u36 36),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u56 Z1208 56),Z5318,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u108 Z2275 108),(R (R Z6840 u98 98) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3245,Z7795,Z3245,Z3245⟩⟩,⟨⟨(R u27 Z518 27),(R Z4562 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),(R Z5771 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2519 121),(R Z6999 u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3382⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4759 u8 8),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u94 Z1634 94),(R Z6122 u71 71),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2797,(R Z7161 u71 71),Z2797,Z2797⟩,Z3689⟩,⟨⟨Z1016,(R Z4892 u8 8),Z1016,Z1016⟩,⟨(R u37 Z1973 37),Z6580,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2976 121),Z7552,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4054,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5076,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6628 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z3105,(R Z7661 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4362,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5387,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2348,Z6876,Z2348,Z2348⟩,Z3276⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4612,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R Z1499 u85 85),Z5866,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2594,Z7034,Z2594,Z2594⟩,Z3491⟩,⟨⟨(R Z878 u85 85),(R Z4788 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1787 u36 36),Z6283,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2861 56),(R (R Z7354 u98 98) u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4124,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1135 94),(R Z5128 u36 36),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u108 Z2205 108),Z6725,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3181 u30 30),(R Z7735 u98 98),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z391,Z4462,Z391,Z391⟩,⟨(R u74 Z1353 74),Z5482,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2404,(R Z6922 u98 98),Z2404,Z2404⟩,Z3303⟩,⟨⟨Z670,Z4666,Z670,Z670⟩,⟨(R u94 Z1546 94),Z6020,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u56 (R u52 Z2652 52) 56),(R Z7094 u71 71),(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3574⟩,⟨⟨Z927,(R Z4831 u8 8),Z927,Z927⟩,⟨(R u101 Z1889 101),(R Z6462 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2915 57),Z7387,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4222,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1181,Z5191,Z1181,Z1181⟩,⟨(R u108 Z2261 108),(R Z6798 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3201,(R Z7766 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u74 Z492 74),Z4526,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1391 91),Z5705,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u16 Z2445 16),Z6973,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3339⟩,⟨⟨(R u16 Z726 16),Z4726,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1585 91),Z6078,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2738 101),(R Z7139 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3639⟩,⟨⟨(R u91 Z973 91),(R (R Z4867 u8 8) u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1940 101),(R Z6546 u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2947 57),(R Z7526 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4292,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u56 Z1216 56),Z5331,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z2285 37),(R Z6846 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3257,(R Z7806 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z544 91),(R Z4570 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),(R Z5776 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2537,Z7004,Z2537,Z2537⟩,Z3388⟩,⟨⟨(R u16 Z781 16),(R Z4765 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u94 Z1645 94),(R Z6134 u71 71),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2803 u120 120),(R Z7170 u71 71),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3707⟩,⟨⟨Z1027,(R Z4903 u8 8),Z1027,Z1027⟩,⟨(R u101 Z1998 101),Z6593,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2980 121),Z7558,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R (R Z4010 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1098 21),Z5085,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6672,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z3118 57),(R Z7666 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4404,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5401,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2354 u38 38),(R Z6887 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3280⟩,⟨⟨Z621,Z4624,Z621,Z621⟩,⟨(R u94 Z1530 94),(R Z5958 u71 71),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u52 Z2601 52),(R (R Z7058 u71 71) u98 98),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3521⟩,⟨⟨Z898,(R Z4796 u8 8),Z898,Z898⟩,⟨Z1811,(R Z6362 u98 98),Z1811,Z1811⟩,⟨(R u56 (R u52 Z2865 52) 56),(R Z7361 u98 98),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4152 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1139 94),(R Z5152 u36 36),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2222,Z6730,Z2222,Z2222⟩,⟨Z3186,(R Z7740 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z4480,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1378 91),Z5497,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,Z6930,Z2418,Z2418⟩,(R Z3312 u120 120)⟩,⟨⟨Z680,Z4674,Z680,Z680⟩,⟨(R u94 Z1552 94),(R Z6029 u71 71),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u56 (R u52 Z2660 52) 56),(R Z7113 u71 71),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,Z3591⟩,⟨⟨Z932,(R Z4847 u8 8),Z932,Z932⟩,⟨(R u101 Z1893 101),Z6485,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2932 121),Z7396,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4246,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5216,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u108 Z2265 108),Z6820,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3211,(R Z7771 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u74 Z501 74),Z4536,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1395 27),Z5736,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u16 Z2455 16),Z6979,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3353⟩,⟨⟨(R u16 Z733 16),(R Z4736 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1592 91),Z6092,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2758,(R Z7144 u71 71),Z2758,Z2758⟩,Z3645⟩,⟨⟨(R u91 Z982 91),(R Z4876 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1959 37),(R Z6561 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2952 57),(R Z7531 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨Z180,Z4306,Z180,Z180⟩,⟨Z1233,(R Z5353 u36 36),Z1233,Z1233⟩,⟨(R u101 Z2310 101),Z6853,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3264,(R Z7811 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z554 91),(R Z4582 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R Z5786 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 Z2553 52),(R Z7010 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3433⟩,⟨⟨(R u16 Z789 16),(R Z4770 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1659,(R Z6146 u71 71),Z1659,Z1659⟩,⟨(R u56 Z2808 56),(R Z7312 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3716⟩,⟨⟨(R Z1037 u116 116),Z4988,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u121 Z2096 121),(R Z6606 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7643 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R Z4018 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4032 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1043 21),Z5066,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z2122,(R Z6619 u104 104),Z2122,Z2122⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7650 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z188,(R Z4332 u36 36),Z188,Z188⟩,⟨(R Z1249 u120 120),(R Z5376 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2320 101),(R Z6861 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u56 Z3269 56),Z7835,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z565,Z4592,Z565,Z565⟩,⟨Z1447,Z5814,Z1447,Z1447⟩,⟨Z2574,Z7022,Z2574,Z2574⟩,Z3446⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4777 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6246,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2853 u120 120),(R Z7333 u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,Z5096,Z1107,Z1107⟩,⟨(R Z2193 u44 44),Z6712,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3143 121),Z7679,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z296,(R Z4430 u36 36),Z296,Z296⟩,⟨(R (R Z1332 u10 10) u30 30),Z5448,(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨Z2380,(R Z6895 u71 71),Z2380,Z2380⟩,Z3291⟩,⟨⟨(R Z642 u5 5),Z4642,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u94 Z1539 94),(R Z5997 u104 104),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2642 u116 116),(R (R Z7085 u71 71) u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3545⟩,⟨⟨Z911,(R Z4805 u8 8),Z911,Z911⟩,⟨Z1817,Z6378,Z1817,Z1817⟩,⟨(R u56 (R u52 Z2872 52) 56),(R Z7372 u104 104),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4182,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1151 21),Z5162,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z2254 108),(R Z6745 u71 71),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u94 Z3194 94),(R (R Z7747 u98 98) u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4506,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1383 91),Z5579,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2434,(R Z6951 u104 104),Z2434,Z2434⟩,Z3317⟩,⟨⟨(R u94 Z705 94),Z4688,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1565 27),Z6040,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z7129 u71 71) u98 98) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3616⟩,⟨⟨(R u27 Z941 27),(R Z4858 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1898 101),Z6492,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2939 121),Z7507,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4260,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,Z5283,Z1203,Z1203⟩,⟨(R u108 Z2271 108),Z6827,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3236,Z7785,Z3236,Z3236⟩⟩,⟨⟨(R u74 Z509 74),Z4552,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1400 27),(R Z5760 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6995 u98 98),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3376⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z4754 u8 8),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u16 Z1616 16),(R Z6106 u71 71),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2778 u38 38),(R (R Z7151 u71 71) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3666⟩,⟨⟨(R u52 Z1002 52),(R Z4887 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1970 37),(R Z6570 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2973 121),(R Z7543 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4044 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5072,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6623 u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u108 Z3094 108),Z7657,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z192,Z4348,Z192,Z192⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5381 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2341,Z6872,Z2341,Z2341⟩,⟨(R u56 Z3273 56),Z7842,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u74 Z593 74),Z4600,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u94 Z1476 94),Z5850,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2591 u98 98) u116 116),Z7028,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3472⟩,⟨⟨(R u65 Z859 65),(R Z4783 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1737 u38 38),Z6270,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2857 u120 120),Z7340,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4114,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1132 94),Z5101,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u108 Z2200 108),(R Z6721 u98 98),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3158,Z7686,Z3158,Z3158⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4444,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u94 (R u74 Z1350 74) 94),Z5475,(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2389,(R Z6900 u71 71),Z2389,Z2389⟩,Z3297⟩,⟨⟨Z665,Z4656,Z665,Z665⟩,⟨(R u94 Z1543 94),Z6006,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u56 (R u52 Z2648 52) 56),(R Z7090 u71 71),(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3569⟩,⟨⟨Z922,(R Z4811 u8 8),Z922,Z922⟩,⟨(R u37 Z1880 37),(R Z6454 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z7383,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4207,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1162 21),Z5184,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2258 108),Z6776,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3198,(R Z7758 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z450 65),Z4520,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),(R Z5671 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u16 Z2439 16),Z6957,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3326⟩,⟨⟨(R u94 (R u74 Z716 74) 94),Z4708,(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u27 Z1572 27),Z6068,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2729 101),(R (R Z7135 u71 71) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3633⟩,⟨⟨(R u91 Z967 91),(R (R Z4863 u8 8) u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1903 101),(R (R Z6538 u98 98) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2944 121),(R Z7522 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4284,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u56 Z1210 56),Z5319,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2276,(R Z6842 u98 98),Z2276,Z2276⟩,⟨Z3246,Z7796,Z3246,Z3246⟩⟩,⟨⟨(R u27 Z522 27),(R Z4564 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),(R Z5772 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2525 121),(R Z7000 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3384⟩,⟨⟨(R Z776 u71 71),(R Z4760 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u94 Z1636 94),(R (R Z6130 u71 71) u98 98),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2800 u120 120),(R Z7162 u71 71),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3690⟩,⟨⟨Z1018,(R Z4896 u8 8),Z1018,Z1018⟩,⟨(R u37 Z1974 37),Z6582,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2977 121),Z7554,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4056,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5079,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u74 Z2150 74),Z6654,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z3106 57),(R Z7662 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z247,Z4364,Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5388,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2350 u38 38),Z6877,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3277⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4614,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u94 Z1527 94),Z5868,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u52 Z2595 52),Z7035,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3495⟩,⟨⟨Z883,(R (R Z4789 u8 8) u36 36),Z883,Z883⟩,⟨(R Z1788 u36 36),Z6285,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2862 56),(R Z7357 u98 98),(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4128,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1136 94),Z5135,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2207,Z6726,Z2207,Z2207⟩,⟨(R Z3182 u30 30),(R Z7736 u98 98),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z4464,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨(R u27 Z1363 27),Z5488,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2406,(R Z6924 u104 104),Z2406,Z2406⟩,Z3306⟩,⟨⟨Z671,Z4668,Z671,Z671⟩,⟨(R u94 Z1547 94),Z6021,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u56 (R u52 Z2654 52) 56),(R (R Z7108 u71 71) u98 98),(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3575⟩,⟨⟨Z929,(R Z4838 u8 8),Z929,Z929⟩,⟨(R u101 Z1890 101),Z6470,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2924 57),Z7389,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4226,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1183,Z5192,Z1183,Z1183⟩,⟨(R u108 Z2262 108),Z6800,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u94 Z3202 94),(R Z7767 u98 98),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u74 Z497 74),Z4528,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1392 91),(R Z5716 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2449,(R Z6974 u104 104),Z2449,Z2449⟩,Z3341⟩,⟨⟨(R u16 Z728 16),Z4728,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1586 91),Z6081,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2740 101),(R Z7140 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3641⟩,⟨⟨(R u91 Z977 91),(R Z4869 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1941 101),(R Z6550 u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2949 57),(R Z7528 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨Z174,Z4296,Z174,Z174⟩,⟨(R u56 Z1219 56),Z5333,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z2291 37),(R Z6847 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3259,(R Z7807 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z546 91),(R Z4572 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1424 91),(R Z5778 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2541,Z7006,Z2541,Z2541⟩,Z3390⟩,⟨⟨(R u16 Z783 16),(R Z4766 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u94 Z1647 94),(R Z6136 u71 71),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2804,(R Z7171 u71 71),Z2804,Z2804⟩,Z3708⟩,⟨⟨Z1029,(R Z4942 u36 36),Z1029,Z1029⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6596,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2981 121),Z7564,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4012 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4084 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1099 21),Z5086,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u74 Z2162 74),Z6678,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z3132 121),Z7673,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4412,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1307,Z5403,Z1307,Z1307⟩,⟨Z2376,(R Z6889 u71 71),Z2376,Z2376⟩,(R u56 Z3281 56)⟩,⟨⟨Z622,Z4626,Z622,Z622⟩,⟨(R u94 Z1531 94),Z5966,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u52 Z2604 52),(R (R Z7060 u71 71) u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3522⟩,⟨⟨Z904,(R Z4799 u8 8),Z904,Z904⟩,⟨Z1812,(R Z6364 u98 98),Z1812,Z1812⟩,⟨(R u56 (R u52 Z2866 52) 56),(R Z7362 u104 104),(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4154,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,(R Z5154 u36 36),Z1140,Z1140⟩,⟨(R u108 Z2250 108),(R Z6734 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3187,(R (R Z7742 u98 98) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z4488,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1379 91),Z5507,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2427,Z6931,Z2427,Z2427⟩,Z3313⟩,⟨⟨(R u16 Z686 16),Z4676,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1554 27),(R Z6030 u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2662 52),(R Z7115 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3596⟩,⟨⟨Z933,(R (R Z4849 u8 8) u36 36),Z933,Z933⟩,⟨(R u101 Z1894 101),Z6486,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2933 121),(R Z7502 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4250,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5233,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u108 Z2266 108),(R Z6821 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3219,(R Z7773 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u74 Z504 74),Z4542,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1396 27),Z5737,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2462 108),Z6980,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3359⟩,⟨⟨Z739,(R (R Z4741 u8 8) u36 36),Z739,Z739⟩,⟨(R u91 Z1596 91),Z6093,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2764 56),(R (R Z7146 u71 71) u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3651⟩,⟨⟨Z985,(R Z4882 u8 8),Z985,Z985⟩,⟨(R u37 Z1960 37),(R Z6562 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2953 57),Z7533,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z184,Z4308,Z184,Z184⟩,⟨Z1235,Z5354,Z1235,Z1235⟩,⟨(R u101 Z2311 101),Z6854,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3265,(R Z7815 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u91 Z555 91),(R Z4584 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),(R Z5788 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2554 52),(R Z7011 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3437⟩,⟨⟨(R u16 Z790 16),(R Z4772 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6158 u71 71),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2811 56),Z7314,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3718⟩,⟨⟨(R Z1038 u116 116),(R Z5020 u36 36),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u121 Z2102 121),(R Z6608 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7644 u98 98) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R Z4022 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4038 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1044 21),Z5067,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2134,(R Z6620 u104 104),Z2134,Z2134⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7651 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z189,Z4336,Z189,Z189⟩,⟨(R Z1250 u120 120),(R Z5377 u36 36),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u101 Z2322 101),(R Z6862 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3270,Z7836,Z3270,Z3270⟩⟩,⟨⟨(R u16 Z570 16),Z4594,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u21 Z1461 21),Z5815,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2585,Z7024,Z2585,Z2585⟩,Z3449⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4778 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6254 u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2854 u120 120),(R Z7335 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z5097,Z1108,Z1108⟩,⟨(R Z2194 u44 44),(R Z6713 u71 71),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3144 121),Z7680,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z298,(R Z4432 u36 36),Z298,Z298⟩,⟨(R u94 Z1344 94),(R Z5467 u36 36),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2381,(R Z6896 u71 71),Z2381,Z2381⟩,Z3293⟩,⟨⟨(R Z643 u5 5),Z4644,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u94 Z1540 94),(R Z5998 u104 104),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R Z2644 u116 116),(R Z7086 u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3563⟩,⟨⟨Z913,(R Z4806 u8 8),Z913,Z913⟩,⟨(R u108 Z1853 108),Z6390,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2873 56),(R Z7374 u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4184,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1152 21),Z5163,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2255 108),(R Z6746 u71 71),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3195,(R Z7754 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4508,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1384 91),Z5584,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,Z6953,Z2435,Z2435⟩,Z3319⟩,⟨⟨(R u94 Z707 94),Z4690,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1566 27),Z6054,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7131 u71 71) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3619⟩,⟨⟨(R u27 Z945 27),(R (R Z4859 u8 8) u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1899 101),(R Z6533 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2941 121),Z7509,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3882⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4270,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u56 Z1205 56),Z5305,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u108 Z2272 108),Z6828,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3239,Z7786,Z3239,Z3239⟩⟩,⟨⟨(R u74 Z510 74),(R Z4556 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1401 27),(R Z5767 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2493 57),(R Z6996 u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3378⟩,⟨⟨(R Z773 u80 80),(R Z4756 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1626 16),(R Z6114 u71 71),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2784,(R Z7158 u71 71),Z2784,Z2784⟩,Z3668⟩,⟨⟨(R u52 Z1005 52),(R Z4888 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1971 37),(R Z6572 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2974 121),(R Z7544 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4046 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5073,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6624 u104 104),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u108 Z3097 108),Z7658,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z193,Z4358,Z193,Z193⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5383,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2342,Z6873,Z2342,Z2342⟩,⟨Z3274,Z7848,Z3274,Z3274⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4604,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u94 Z1477 94),Z5851,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R Z2592 u98 98),Z7029,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3488⟩,⟨⟨(R u65 Z866 65),(R Z4784 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,Z6281,Z1765,Z1765⟩,⟨Z2858,Z7341,Z2858,Z2858⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,Z5112,Z1133,Z1133⟩,⟨(R u108 Z2201 108),Z6722,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3172,Z7687,Z3172,Z3172⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4446,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u94 Z1351 94),Z5478,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2392,Z6918,Z2392,Z2392⟩,Z3300⟩,⟨⟨Z666,Z4662,Z666,Z666⟩,⟨(R u94 Z1544 94),Z6010,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u52 Z2649 52),(R Z7092 u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3570⟩,⟨⟨Z924,(R Z4812 u8 8),Z924,Z924⟩,⟨(R u37 Z1883 37),(R Z6455 u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z7385,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4210,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1164 21),Z5185,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2259 108),Z6777,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u94 Z3199 94),(R Z7760 u98 98),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u74 Z488 74),Z4522,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1389 91),Z5677,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2443,Z6958,Z2443,Z2443⟩,Z3331⟩,⟨⟨(R u94 Z717 94),Z4722,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1580 91),(R Z6070 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2732 101),(R (R Z7136 u71 71) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3635⟩,⟨⟨(R u91 Z970 91),(R (R Z4865 u8 8) u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1904 101),(R (R Z6540 u98 98) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2945 121),(R (R Z7523 u98 98) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4286,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1212,Z5321,Z1212,Z1212⟩,⟨(R u37 Z2278 37),(R Z6843 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3251,(R Z7803 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u27 Z531 27),(R Z4566 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),(R Z5773 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2529 121),(R Z7001 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3385⟩,⟨⟨(R u16 Z778 16),(R Z4761 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1641,(R (R Z6131 u71 71) u98 98),Z1641,Z1641⟩,⟨(R Z2801 u120 120),(R Z7164 u71 71),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3691⟩,⟨⟨Z1021,(R Z4901 u8 8),Z1021,Z1021⟩,⟨(R u101 Z1995 101),Z6584,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2978 121),Z7555,(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4060,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z5081,Z1095,Z1095⟩,⟨(R u108 Z2155 108),Z6662,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3110 57),(R Z7664 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4384 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5389,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2351 u38 38),Z6881,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u108 Z611 108),Z4616,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1528 94),Z5872,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u52 Z2597 52),Z7036,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3517⟩,⟨⟨Z894,(R Z4792 u8 8),Z894,Z894⟩,⟨(R Z1789 u36 36),Z6288,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u56 Z2863 56),(R Z7359 u98 98),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3816⟩⟩,⟨⟨⟨Z35,Z4148,Z35,Z35⟩,⟨Z1137,(R Z5148 u36 36),Z1137,Z1137⟩,⟨Z2211,Z6728,Z2211,Z2211⟩,⟨(R Z3183 u30 30),(R Z7738 u98 98),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4472,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1365 27),Z5492,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2408,Z6926,Z2408,Z2408⟩,Z3309⟩,⟨⟨(R u16 Z673 16),Z4670,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u94 Z1548 94),Z6026,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u52 Z2656 52),(R (R Z7110 u71 71) u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3579⟩,⟨⟨Z930,(R Z4842 u8 8),Z930,Z930⟩,⟨(R u101 Z1891 101),Z6474,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2929 57),Z7390,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4230,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z5198 u36 36),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u108 Z2263 108),Z6803,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u94 Z3203 94),(R Z7768 u98 98),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u74 Z498 74),Z4530,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1393 91),Z5732,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u16 Z2450 16),Z6976,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3351⟩,⟨⟨(R u16 Z729 16),Z4730,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1590 91),Z6082,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2753,(R Z7142 u71 71),Z2753,Z2753⟩,Z3642⟩,⟨⟨(R u91 Z979 91),(R Z4870 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6552 u98 98),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u57 Z2950 57),(R Z7529 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z3983 u8 8)⟩⟩,⟨⟨⟨Z175,Z4302,Z175,Z175⟩,⟨(R Z1222 u8 8),Z5334,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2304 101),(R Z6848 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3260,(R Z7809 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z548 91),(R Z4578 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),(R Z5780 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2544 52),Z7007,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3403⟩,⟨⟨(R u16 Z784 16),(R Z4768 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1650,(R (R Z6138 u71 71) u104 104),Z1650,Z1650⟩,⟨(R Z2805 u120 120),(R Z7172 u71 71),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3710⟩,⟨⟨Z1032,Z4945,Z1032,Z1032⟩,⟨(R u57 Z2067 57),Z6598,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2982 121),Z7565,(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4014 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1101 21),Z5087,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2170,Z6681,Z2170,Z2170⟩,⟨(R u121 Z3136 121),Z7675,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z287,Z4416,Z287,Z287⟩,⟨(R Z1329 u30 30),Z5405,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2377,(R (R Z6891 u71 71) u98 98),Z2377,Z2377⟩,(R u56 Z3282 56)⟩,⟨⟨Z628,Z4632,Z628,Z628⟩,⟨(R u94 Z1536 94),Z5982,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2632,(R Z7062 u71 71),Z2632,Z2632⟩,Z3524⟩,⟨⟨Z906,(R Z4801 u8 8),Z906,Z906⟩,⟨Z1813,Z6366,Z1813,Z1813⟩,⟨(R u56 Z2867 56),Z7367,(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4164,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 Z1141 94),(R Z5155 u36 36),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u108 Z2251 108),(R (R Z6738 u71 71) u98 98),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u94 Z3188 94),(R (R Z7743 u98 98) u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4490,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1380 91),Z5508,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2429,Z6947,Z2429,Z2429⟩,(R Z3314 u120 120)⟩,⟨⟨(R u74 Z702 74),Z4682,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1558 27),(R Z6031 u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z7116 u71 71),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,Z3613⟩,⟨⟨Z934,(R Z4852 u8 8),Z934,Z934⟩,⟨(R u101 Z1895 101),Z6489,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2934 121),Z7503,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4254,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u71 71),(R Z5271 u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2267 108),Z6823,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3232,(R Z7774 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u74 Z506 74),Z4544,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1397 27),Z5751,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2464,Z6981,Z2464,Z2464⟩,Z3372⟩,⟨⟨Z763,(R Z4751 u8 8),Z763,Z763⟩,⟨(R u91 Z1597 91),Z6096,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2766 56),(R (R Z7147 u71 71) u104 104),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3661⟩,⟨⟨Z989,(R Z4883 u8 8),Z989,Z989⟩,⟨(R u37 Z1961 37),(R Z6564 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2954 57),Z7536,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨Z185,Z4314,Z185,Z185⟩,⟨Z1239,Z5357,Z1239,Z1239⟩,⟨(R u101 Z2313 101),(R Z6857 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u56 Z3266 56),(R Z7816 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4586 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),Z5796,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2555 52),(R Z7013 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3441⟩,⟨⟨(R u16 Z793 16),(R Z4773 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6160 u71 71),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2813 56),Z7317,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3724⟩,⟨⟨(R Z1039 u116 116),Z5058,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u121 Z2109 121),(R Z6610 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7646 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R Z4024 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27208 ok27208)
