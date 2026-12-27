import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s45069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391763) (lf 9445777921807710224476) (lf 57349)) (node (lf 6912548903) (lf 1035920282936459304) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171361) (lf 1112510063635562508) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608659625) (lf 6493974566855176880140) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 148437157003270) (lf 3342667) (lf 148437157003270) (lf 148437157003270)) (node (lf 59927477723149) (lf 6641539521041959993372) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040845519) (lf 846773494955343920) (lf 16040845519) (lf 16040845519)) (node (lf 7315726417) (lf 9445453626350655242266) (lf 7315726417) (lf 7315726417))) (node (node (lf 828750302635278472) (lf 94567664803884) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685090997) (lf 900825489865179176) (lf 12685090997) (lf 12685090997)) (node (lf 68725718605853) (lf 127555362160720) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315186360) (lf 9445624766435030515744) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 105014166282395) (lf 109962840858670) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311901) (lf 9150593983432754987092) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510223393) (lf 7305631303900850290696) (lf 6510223393) (lf 6510223393)) (node (lf 9445881521099733975230) (lf 9445624781828193304636) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 106501) (lf 3227941) (lf 106501) (lf 106501)) (node (lf 3288670217) (lf 1008905282241953844) (lf 3288670217) (lf 3288670217)) (node (lf 811075) (lf 806232304564568090) (lf 811075) (lf 811075)) (node (lf 876643) (lf 8707655913298387664908) (lf 876643) (lf 876643))) (node (node (lf 1812127763) (lf 3211615) (lf 1812127763) (lf 1812127763)) (node (lf 516143) (lf 900814493943431196) (lf 516143) (lf 516143)) (node (lf 1745107) (lf 1071953475719815216) (lf 1745107) (lf 1745107)) (node (lf 2007219) (lf 8781496940485470027802) (lf 2007219) (lf 2007219))) (node (node (lf 6862900449933387776138) (lf 139647641542782) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023591) (lf 7084360466799689891884) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344076) (lf 1112518865097424988) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2072701) (lf 8707908125872637149216) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793625) (lf 1135012668542779456) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472885) (lf 1112473779482869768) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 9445525674049088651272) (lf 15369789603) (lf 15369789603)) (node (lf 8658067553) (lf 8707908141265799938108) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740061028098481635332) (lf 3391797) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044931881915957384) (lf 1117015862554853472) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 963883583378350214) (lf 806241101060374560) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1067481769849749676) (lf 8781541968785162420236) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 98966516727954) (lf 3375473) (lf 98966516727954) (lf 98966516727954)) (node (lf 35737416605737) (lf 9298023790048298139676) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272597) (lf 999902483382517820) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 8707854079378573721626) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805813403) (lf 1116978478823964700) (lf 10805813403) (lf 10805813403)) (node (lf 12953526425) (lf 9372062976718496792620) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 1071984266676387944) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067049149) (lf 8191246178216592326704) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123705863954585) (lf 1144039659006836836) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592303) (lf 1112510063367127048) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 990866690986868744) (lf 15906709733) (lf 15906709733)) (node (lf 141303956119745) (lf 9445723866517553774662) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 900812294652502150) (lf 3375425) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7315267629) (lf 7084360455804573614104) (lf 7315267629) (lf 7315267629)) (node (lf 1679499) (lf 999897534305124384) (lf 1679499) (lf 1679499)) (node (lf 1144045712696983726) (lf 9445732841830971326476) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429642887) (lf 3391869) (lf 14429642887) (lf 14429642887)) (node (lf 797232803100295312) (lf 1008916278297755678) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8255152219) (lf 999907980940656710) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 8781442900588476366880) (lf 2040055) (lf 2040055))) (node (node (lf 12684861581) (lf 774711504212951080) (lf 12684861581) (lf 12684861581)) (node (lf 1548349) (lf 9298167921729048674362) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 8707493781512778776584) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872510601273245884) (lf 8560289146082511536176) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8265006124671624773784) (lf 1116978479159509020) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325151) (lf 1112477078286237708) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 8781695088973470040072) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227913) (lf 1044957166320730192) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548871) (lf 3277083) (lf 8707908159957497610334) (lf 548871)) (node (lf 11342766215) (lf 864785696119324716) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 1112511163147206668) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835899561) (lf 8117288045344570212364) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 148437157003270) (lf 3260753) (lf 148437157003270) (lf 148437157003270)) (node (lf 130304812884109) (lf 7822131141761518780444) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 96762392371248) (lf 14430150867) (lf 14430150867)) (node (lf 7315529777) (lf 8117360110635189665818) (lf 7315529777) (lf 7315529777))) (node (node (lf 50029859676187) (lf 102264246198330) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515699) (lf 7896161319033439420456) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 129750358917200) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523833403) (lf 1062937480238071840) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218076311) (lf 963869285632622644) (lf 122606218076311) (lf 122606218076311)) (node (lf 95507501207548606221221916) (lf 9372063005305799114848) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123710025212065) (lf 8560009900915381501960) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841401) (lf 1062952873400860732) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 2617319431) (lf 2617319431)) (node (lf 7046766601) (lf 109963646206010) (lf 7046766601) (lf 7046766601)) (node (lf 15302492360) (lf 891811142845382682) (lf 15302492360) (lf 15302492360)) (node (lf 16846266603) (lf 846753701128798220) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269907) (lf 3342687) (lf 1269907) (lf 1269907)) (node (lf 104465417232550) (lf 8264925057125391384604) (lf 104465417232550) (lf 104465417232550)) (node (lf 2007253) (lf 1153018270220443696) (lf 2007253) (lf 2007253)) (node (lf 2056419) (lf 8191246166121964421146) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539877081226) (lf 774702708119928856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639465) (lf 7084387488397454164012) (lf 3825639465) (lf 3825639465)) (node (lf 9298154428528259072156) (lf 1112519964609069148) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889361469) (lf 9445795903220870905888) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53330676293657) (lf 136352864755832) (lf 53330676293657) (lf 53330676293657)) (node (lf 103915996946589) (lf 1112485874110955528) (lf 103915996946589) (lf 103915996946589)) (node (lf 1053968771944571042) (lf 8191201120230085984264) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 8658034753) (lf 9445795918614033694780) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1188972293469052932) (lf 3408183) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7181033517) (lf 1117019161089736806) (lf 7181033517) (lf 7181033517)) (node (lf 15638012103) (lf 846764698862321696) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 1044912086343876620) (lf 1957999) (lf 1957999))) (node (node (lf 116560313417880) (lf 3391859) (lf 116560313417880) (lf 116560313417880)) (node (lf 11215908654132681343016) (lf 9150593952646429409308) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510272537) (lf 1062952878165819452) (lf 6510272537) (lf 6510272537)) (node (lf 16712114405) (lf 8707908122574102265882) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537361549) (lf 783713205909569566) (lf 10537361549) (lf 10537361549)) (node (lf 16711622809) (lf 1008916279371497518) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 1112519965682810988) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224653533) (lf 9445624775231123537968) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521223381137) (lf 864774701003046936) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228243487) (lf 1112516660436992008) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 1071931485487497224) (lf 1892455) (lf 1892455)) (node (lf 1157564758855778496) (lf 9445732873716808532038) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (node (lf 4094009357) (lf 8265006119719660945432) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 1112516662047604768) (lf 1925339) (lf 1925339)) (node (lf 9372022478413690945710) (lf 8781713105571002810380) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1677910025) (lf 3383707) (lf 1677910025) (lf 1677910025)) (node (lf 1466419) (lf 6862963506918730334248) (lf 1466419) (lf 1466419)) (node (lf 14967087323) (lf 1062958375723958342) (lf 14967087323) (lf 14967087323)) (node (lf 2039929) (lf 8117414157129253093408) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939724) (lf 954855489308098600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311931) (lf 9298167925027583557696) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838175) (lf 6493947543058389352456) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747966) (lf 8707908134668730171440) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235080355) (lf 837756401773658142) (lf 15235080355) (lf 15235080355)) (node (lf 70922862567473) (lf 1112485874379390988) (lf 70922862567473) (lf 70922862567473)) (node (lf 1908841) (lf 9445804897225986129928) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 1062977062656868432) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 9445795937305731367006) (lf 1204359)) (node (lf 11745419399) (lf 1116987275252531244) (lf 11745419399) (lf 11745419399)) (node (lf 7121298999747529801888) (lf 1062947927746248716) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1049465172316979368) (lf 8781370831999322030092) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 97317584773257) (lf 3277145) (lf 97317584773257) (lf 97317584773257)) (node (lf 1062952877965025420) (lf 6346436651858344083484) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14430134419) (lf 990890336124108848) (lf 14430134419) (lf 14430134419)) (node (lf 8657707057) (lf 8781442897289941483546) (lf 8657707057) (lf 8657707057))) (node (node (lf 50029859659795) (lf 116557897359444) (lf 50029859659795) (lf 50029859659795)) (node (lf 2023609) (lf 9150548923247225389096) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 130849870561360) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 8560280130087163756576) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581619609754) (lf 954865384912748602) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115557187757) (lf 98415686901772) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709958095008) (lf 6936768480020026228744) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658083961) (lf 8560280145480326545468) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 581639) (lf 3244331) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 1026926277821235264) (lf 128104984289447) (lf 128104984289447)) (node (lf 1468229559387742274) (lf 135800021450778) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 8389501035) (lf 8707709956493916209164) (lf 8389501035) (lf 8389501035))) (node (node (lf 14161240211) (lf 3424615) (lf 14161240211) (lf 14161240211)) (node (lf 130854635823270) (lf 8264952078723155656732) (lf 130854635823270) (lf 130854635823270)) (node (lf 6376054807) (lf 1112497972228702268) (lf 6376054807) (lf 6376054807)) (node (lf 1859763) (lf 990876586591518746) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521691) (lf 774704907143184412) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120705081) (lf 8412580083304722071596) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 1044957167327445086) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419772) (lf 8117414165925346115632) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625756967207516225560) (lf 1026943869671735392) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 7084401006900703232156) (lf 891811141637423112) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7315726437) (lf 9445579717244617195528) (lf 7315726437) (lf 7315726437)) (node (lf 141304359002337) (lf 1044943972181082182) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 110512261111943) (lf 3522871) (lf 110512261111943) (lf 110512261111943)) (node (lf 163834346455084) (lf 8264843990133075312664) (lf 163834346455084) (lf 163834346455084)) (node (lf 127556839325832) (lf 87966299349024) (lf 127556839325832) (lf 127556839325832)) (node (lf 8523735143) (lf 8191345237617185357836) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (node (lf 97318524493969) (lf 9372062967922403770396) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120868889) (lf 1153057306910392380) (lf 8120868889) (lf 8120868889)) (node (lf 16980549845) (lf 9445795899922336022554) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572230797) (lf 109961767116830) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 900825490670485556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194702) (lf 5903588682303826657288) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664527037) (lf 1062946276331094064) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123705863938193) (lf 756690508969213980) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575599) (lf 1071955126732570632) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 8707854069482969071624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227907) (lf 8781713137456840015942) (lf 3227907) (lf 3227907)))) (node (node (node (lf 147337511141389) (lf 3227975) (lf 147337511141389) (lf 147337511141389)) (node (lf 3288702989) (lf 1117002668952191000) (lf 3288702989) (lf 3288702989)) (node (lf 1810637) (lf 1112518861070893088) (lf 1810637) (lf 1810637)) (node (lf 7449976881) (lf 6936696432321592819738) (lf 7449976881) (lf 7449976881))) (node (node (lf 10330428900450345598984) (lf 85771235647516) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482931) (lf 9297933724652820332584) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 120952453726259) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950943288) (lf 8781496943784004911136) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214846487) (lf 1116985075893731368) (lf 2214846487) (lf 2214846487)) (node (lf 33539064438813) (lf 9372081002112122585152) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329633) (lf 8117261021547782684680) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358985951) (lf 9445795912016963928112) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6778429481) (lf 774711504548495400) (lf 6778429481) (lf 6778429481)) (node (lf 96718788228421268288241696) (lf 891811141905858572) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032807) (lf 7305604284502109274124) (lf 8121032807) (lf 8121032807)) (node (lf 3293453) (lf 1153051255569743952) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335443) (lf 3277089) (lf 9445804952201567518828) (lf 1335443)) (node (lf 1384489) (lf 837768496401563700) (lf 1384489) (lf 1384489)) (node (lf 9445602264933327044768) (lf 1152998479011143692) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449976939) (lf 792710505600253964) (lf 7449976939) (lf 7449976939))) (node (node (lf 96767761850508) (lf 3277149) (lf 96767761850508) (lf 96767761850508)) (node (lf 401455) (lf 8264898035527627112476) (lf 401455) (lf 401455)) (node (lf 6241820755) (lf 1044933531652653104) (lf 6241820755) (lf 6241820755)) (node (lf 111830139851395718072385586) (lf 8117414153830718210074) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404368998033204142098) (lf 125353990381668) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564839) (lf 9150611973642008690728) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 999920075568562268) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816699) (lf 8560289137286418513952) (lf 17114816699) (lf 17114816699))) (node (node (lf 18144022470681) (lf 109964048228416) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399599773) (lf 806221308240166920) (lf 103916399599773) (lf 103916399599773)) (node (lf 6913040483) (lf 8191147077034557440008) (lf 6913040483) (lf 6913040483)) (node (lf 8658083905) (lf 8560289152679581302844) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13355901063) (lf 3178801) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289417) (lf 116561655496788) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023060679) (lf 1044933530176258074) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639781) (lf 8117459182130410602508) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12147990681) (lf 3195245) (lf 12147990681) (lf 12147990681)) (node (lf 3288719405) (lf 9297996768450533867548) (lf 3288719405) (lf 3288719405)) (node (lf 1108007568553951430) (lf 135802303152188) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 1071941381092147226) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477261) (lf 109961632899100) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622761) (lf 8265105209906579554348) (lf 12416622761) (lf 12416622761)) (node (lf 12913288357932669026334) (lf 1071978764487606323) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 141304224768221) (lf 8781496952580097933360) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 106113677910173) (lf 1144037459983581280) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298010295745849426076) (lf 98415418146824) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132963) (lf 8560181037701221892104) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358772929) (lf 8191345269503022563398) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 110512261243017) (lf 3522875) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 181426532859970) (lf 990879885126164512) (lf 181426532859970) (lf 181426532859970)) (node (lf 140203773485231) (lf 9445723834631716569100) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766673) (lf 8264916051025648255006) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248956256280) (lf 135802974240838) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16443416757) (lf 8117360113933724549152) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832378013) (lf 1026907585788018718) (lf 14832378013) (lf 14832378013)) (node (lf 1126004373065261234) (lf 9298167918430513791028) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918370892693662) (lf 630578719991365640) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345131196) (lf 8560280138883256778800) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123708011454617) (lf 837755302262030364) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 1112473779751305228) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777095) (lf 8707863076682223829000) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 1044956066809086032) (lf 3547567) (lf 3547567)))) (node (node (node (lf 918820095555379338) (lf 3195211) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 59926672416781) (lf 8265105198911463276568) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738445) (lf 1112519960582537248) (lf 14832738445) (lf 14832738445)) (node (lf 8657952849) (lf 8191075029336124031002) (lf 8657952849) (lf 8657952849))) (node (node (lf 10805780617) (lf 85771571781660) (lf 10805780617) (lf 10805780617)) (node (lf 1482805) (lf 7084360464600666636328) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 122052099571763) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284712) (lf 8191246169420499304480) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4228112411) (lf 109962706640940) (lf 4228112411) (lf 4228112411)) (node (lf 35738221977629) (lf 1117015866312949856) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 8781343808202534502408) (lf 70925010313297) (lf 70925010313297)) (node (lf 140204578824415) (lf 8191246184813662093372) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1315106069726691332) (lf 109962438246440) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 106115691323553) (lf 98415686582284) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500738601) (lf 8559982881516640485388) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244303) (lf 8781650099156684619868) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 8781713149551467921500) (lf 155653)) (node (lf 6912598055) (lf 1116985076229275688) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 999876089398845452) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835915977) (lf 6936696424625011425292) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 18119639046) (lf 3178833) (lf 18119639046) (lf 18119639046)) (node (lf 103915728511117) (lf 6862900449926877265948) (lf 103915728511117) (lf 103915728511117)) (node (lf 130856783569094) (lf 1112492473865175088) (lf 130856783569094) (lf 130856783569094)) (node (lf 7315726385) (lf 6936768489915630878746) (lf 7315726385) (lf 7315726385))) (node (node (lf 1269787) (lf 94567664214060) (lf 1269787) (lf 1269787)) (node (lf 16443220149) (lf 8265006128515753967656) (lf 16443220149) (lf 16443220149)) (node (lf 68725987057749) (lf 135805256138832) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 990879885126402080) (lf 2056315) (lf 2056315))) (node (node (lf 122606352326811) (lf 109962840268846) (lf 122606352326811) (lf 122606352326811)) (node (lf 33538661785629) (lf 9150593984532266614870) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838113) (lf 720650712538939400) (lf 8657838113) (lf 8657838113)) (node (lf 9445881518900173848766) (lf 990895278289190972) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 7046832169) (lf 1116991673299042356) (lf 7046832169) (lf 7046832169)) (node (lf 15369674953) (lf 1112477079225761818) (lf 15369674953) (lf 15369674953)) (node (lf 1007723) (lf 8781442889593360089100) (lf 1007723) (lf 1007723))) (node (node (lf 5570256915) (lf 3244383) (lf 5570256915) (lf 5570256915)) (node (lf 909359) (lf 8264916049926136627228) (lf 909359) (lf 909359)) (node (lf 16443482325) (lf 1071955129416925232) (lf 16443482325) (lf 16443482325)) (node (lf 2056439) (lf 9445579727140221845530) (lf 2056439) (lf 2056439))) (node (node (lf 8043492070650799079562) (lf 702645114081869848) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023575) (lf 900818893063749676) (lf 2023575) (lf 2023575)) (node (lf 8265136760400524181660) (lf 1071977664975962163) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68727732019293) (lf 8781695102167609573408) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 53330676293663) (lf 1144019867797536832) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557073053) (lf 806232303356608520) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772475619) (lf 7305757404690416893960) (lf 15772475619) (lf 15772475619)) (node (lf 8658067521) (lf 8781695117560772362300) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1188963496369373188) (lf 3424565) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1044936279962468488) (lf 1135030261064368224) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035941177416278150) (lf 1112485875721568288) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1135037413930401964) (lf 9445624755439914237964) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 116558702772370) (lf 3441009) (lf 116558702772370) (lf 116558702772370)) (node (lf 3288703017) (lf 1008916278163537948) (lf 3288703017) (lf 3288703017)) (node (lf 8120885333) (lf 999902479355985980) (lf 8120885333) (lf 8120885333)) (node (lf 7852564533) (lf 8781641055673546145818) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521223397517) (lf 1134992877333479452) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 7084360467899201519662) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 1112519965414375528) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 8560181059691454447664) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677910161) (lf 1144050654123114616) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592287) (lf 999897532694511624) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 999873890375827464) (lf 16443580645) (lf 16443580645)) (node (lf 1157564759124410592) (lf 8560289158177139441734) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 900812294652559497) (lf 3408193) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 499757) (lf 900818891721572376) (lf 499757) (lf 499757)) (node (lf 1794255) (lf 1044923081459916832) (lf 1794255) (lf 1794255)) (node (lf 1076488969238724782) (lf 8707908114877520871436) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864788446912544912) (lf 9150593953745941037086) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869851) (lf 1112511167039520838) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 9445525687243228184608) (lf 2089207) (lf 2089207))) (node (node (lf 14832345229) (lf 783718703467708456) (lf 14832345229) (lf 14832345229)) (node (lf 35738222026805) (lf 1008916280579457088) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329693) (lf 8781280757807751200776) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 8707863098672456384560) (lf 2089087) (lf 2089087))) (node (node (lf 8265006124671624773776) (lf 774706006990356510) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1581121) (lf 792710503654096908) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 9445777875628221857800) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260681) (lf 1062971565098647632) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548883) (lf 3293467) (lf 8781695136252470034526) (lf 548883)) (node (lf 15503532199) (lf 109962706681900) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 1044912086343639052) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474212521) (lf 8191075021639542636556) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88520417976457) (lf 3293521) (lf 88520417976457) (lf 88520417976457)) (node (lf 103365905588364) (lf 8264852999531353325596) (lf 103365905588364) (lf 103365905588364)) (node (lf 14698586323) (lf 98418102501424) (lf 14698586323) (lf 14698586323)) (node (lf 8657903697) (lf 8191147086930162090010) (lf 8657903697) (lf 8657903697))) (node (node (lf 32437539397651) (lf 105562781081664) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564857) (lf 8265096200508301541416) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 135805524607056) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8255135803) (lf 1071944679627030560) (lf 8255135803) (lf 8255135803))) (node (node (lf 855771900802187414) (lf 1026919680415924276) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 95509714830349899919622172) (lf 9372081019704308629600) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490593) (lf 8707583853505326350344) (lf 141302345490593) (lf 141302345490593)) (node (lf 8658083965) (lf 1071960072789819452) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128457) (lf 1008908580776837178) (lf 57727649128457) (lf 57727649128457)) (node (lf 15302557896) (lf 84667764465690) (lf 15302557896) (lf 15302557896)) (node (lf 16040943843) (lf 8117414146134136815628) (lf 16040943843) (lf 16040943843))) (node (node (lf 1728659) (lf 3514795) (lf 1728659) (lf 1728659)) (node (lf 130853696299174) (lf 6862999529118679597084) (lf 130853696299174) (lf 130853696299174)) (node (lf 1761367) (lf 1153019922709741616) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 8560181047596826542106) (lf 2056403) (lf 2056403))) (node (node (lf 1286173) (lf 1026904287253135384) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 8264979109117012951084) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 1153042462899437660) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68727329366109) (lf 9445804910420125663264) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10625612834976808796184) (lf 138551888011388) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905971885) (lf 846775145363636232) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 8560136001704948105224) (lf 1876069) (lf 1876069)) (node (lf 70926620958785) (lf 9445804925813288452156) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 84122371432583) (lf 3424567) (lf 84122371432583) (lf 84122371432583)) (node (lf 7181131821) (lf 1144050654458658936) (lf 7181131821) (lf 7181131821)) (node (lf 13490512009) (lf 1112492472791433248) (lf 13490512009) (lf 13490512009)) (node (lf 7449960551) (lf 1062926485121794060) (lf 7449960551) (lf 7449960551))) (node (node (lf 2080579607) (lf 3473779) (lf 2080579607) (lf 2080579607)) (node (lf 97318524526761) (lf 9298167905236374257692) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120885273) (lf 1071960072789655603) (lf 8120885273) (lf 8120885273)) (node (lf 16712114389) (lf 8781695098869074690074) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684861595) (lf 837756401438113822) (lf 12684861595) (lf 12684861595)) (node (lf 1531963) (lf 7084387492795500675124) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 1153051258992459884) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224653501) (lf 990888681219424304) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 106113677893785) (lf 1008889889079164952) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 1062947927477813256) (lf 8523341871) (lf 8523341871)) (node (lf 57731273482311) (lf 1152996279988125704) (lf 57731273482311) (lf 57731273482311)) (node (lf 1157563659344150720) (lf 8707908146763358076998) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1206988891270258692) (lf 3547567) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315365933) (lf 9298023787849274884120) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 1062937480237834272) (lf 1794187) (lf 1794187)) (node (lf 7449976937) (lf 9445795892225754628108) (lf 7449976937) (lf 7449976937))) (node (node (lf 2214797321) (lf 3408255) (lf 2214797321) (lf 2214797321)) (node (lf 434227) (lf 7084324435803647606824) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 1112518863621029958) (lf 14832853203) (lf 14832853203)) (node (lf 8121131113) (lf 8191201133424225517600) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302559) (lf 963862688562855976) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 9371954901322555981888) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338081) (lf 6936669400828223897608) (lf 6510338081) (lf 6510338081)) (node (lf 115457138711704186634616894) (lf 8781695110963702595632) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 124256760676515) (lf 1008893187614048286) (lf 124256760676515) (lf 124256760676515)) (node (lf 70922862567457) (lf 846775145632071692) (lf 70922862567457) (lf 70922862567457)) (node (lf 7047274597) (lf 5903651734897633214476) (lf 7047274597) (lf 7047274597)) (node (lf 3195149) (lf 1071984262045827152) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 9445804944504986124382) (lf 1335431)) (node (lf 15503581351) (lf 1135001673762045996) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 1071933684510515212) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1117020816129196200) (lf 9445453618654073847820) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 792721505079361672) (lf 3490139) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 129754989961356) (lf 6862945485923151052828) (lf 129754989961356) (lf 129754989961356)) (node (lf 14698569875) (lf 1112510066051481648) (lf 14698569875) (lf 14698569875)) (node (lf 13577380159482921549872) (lf 9445525683944693301274) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 50031738740763) (lf 117657408987222) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564851) (lf 9150593959243499175976) (lf 1564851) (lf 1564851)) (node (lf 139103053766869) (lf 135805658841168) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 8707854082677108604960) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581619609750) (lf 1008908580441292858) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557187741) (lf 98417029079072) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564941984) (lf 7305703361494888349704) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023808609) (lf 8707854098070271393852) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10134560903) (lf 3260715) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 1116998270368809024) (lf 128104447402121) (lf 128104447402121)) (node (lf 1468220762288046086) (lf 990890334647713818) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 8389501029) (lf 8781496932788888633356) (lf 8389501029) (lf 8389501029))) (node (node (lf 10537345171) (lf 3457383) (lf 10537345171) (lf 10537345171)) (node (lf 1450033) (lf 9297969746852769595420) (lf 1450033) (lf 1450033)) (node (lf 5839052823) (lf 103359462211635) (lf 5839052823) (lf 5839052823)) (node (lf 1728691) (lf 999883785980477466) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025421) (lf 783712106397941788) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825541145) (lf 9150449846254446313516) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 1112516666208354398) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658288700) (lf 8191201142220318539824) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625756967207516209176) (lf 1117015862219309152) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401697964) (lf 891787500996575240) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7852597349) (lf 891787498379329544) (lf 7852597349) (lf 7852597349)) (node (lf 141304359002305) (lf 1062958370958999622) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 92919001391241) (lf 3359035) (lf 92919001391241) (lf 92919001391241)) (node (lf 1342130966965370924) (lf 9150287705672744402968) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 745539) (lf 98417028759584) (lf 745539) (lf 745539)) (node (lf 7449927727) (lf 8560280119092047478796) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671562903) (lf 3375481) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783057) (lf 6420241643651337650206) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120967193) (lf 108857020432435) (lf 8120967193) (lf 8120967193)) (node (lf 16980549813) (lf 6936768493214165762080) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719730843) (lf 954849991749959710) (lf 121508719730843) (lf 121508719730843)) (node (lf 105016045559963) (lf 8265006135112823734324) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 6493884492663606050824) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664395965) (lf 1071953475720052784) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123708011454621) (lf 774704907478728732) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575583) (lf 1112519958971924488) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118569510) (lf 8781641045777941495816) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293443) (lf 9445795924111591833670) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1206988891270258692) (lf 3260743) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315267629) (lf 7896161310237346398232) (lf 7315267629) (lf 7315267629)) (node (lf 1941709) (lf 1071944679626792992) (lf 1941709) (lf 1941709)) (node (lf 8657952873) (lf 7305631313796454940698) (lf 8657952873) (lf 8657952873))) (node (node (lf 10805780631) (lf 125353654517827) (lf 10805780631) (lf 10805780631)) (node (lf 1532083) (lf 6641611585233067819048) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 120958292295760) (lf 16846151899) (lf 16846151899)) (node (lf 141303956283625) (lf 9445579730438756728864) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4228128799) (lf 783720902490964012) (lf 4228128799) (lf 4228128799)) (node (lf 68723570860077) (lf 1008923977697722454) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321745) (lf 8191047997842755108872) (lf 6510321745) (lf 6510321745)) (node (lf 141304358887647) (lf 9445804919216218685488) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6778429485) (lf 783718703803252776) (lf 6778429485) (lf 6778429485)) (node (lf 96718788228421268288176160) (lf 891789700019830796) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274537) (lf 693631313797922828) (lf 7047274537) (lf 7047274537)) (node (lf 3326221) (lf 1153052355081388112) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 89070240874630) (lf 3326241) (lf 89070240874630) (lf 89070240874630)) (node (lf 2751782921) (lf 864790094165835828) (lf 2751782921) (lf 2751782921)) (node (lf 9445602263833815416992) (lf 1153019920293822476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8255283307) (lf 8117360102938608271372) (lf 8255283307) (lf 8255283307))) (node (node (lf 96767761850504) (lf 3293533) (lf 96767761850504) (lf 96767761850504)) (node (lf 7449485359) (lf 6641602571436743295004) (lf 7449485359) (lf 7449485359)) (node (lf 7852499029) (lf 1112516663121346608) (lf 7852499029) (lf 7852499029)) (node (lf 2023669) (lf 8191201130125690634266) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426501156891) (lf 126453502009446) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564823) (lf 9150620980841263448104) (lf 1564823) (lf 1564823)) (node (lf 139103322218701) (lf 1044956071842349148) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846250171) (lf 8707863089876363362336) (lf 16846250171) (lf 16846250171))) (node (node (lf 35736342749213) (lf 1008911878976176192) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021037) (lf 630578722608611336) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181492323) (lf 8560081958509419560968) (lf 7181492323) (lf 7181492323)) (node (lf 70927023611969) (lf 8707863105269526151228) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 123158725263456) (lf 128105521160329) (lf 128105521160329)) (node (lf 127007083520135) (lf 1062947928685772826) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127590573) (lf 8191246158425383026700) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295474329) (lf 3309933) (lf 14295474329) (lf 14295474329)) (node (lf 35737416622121) (lf 7822284264148849655836) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951382) (lf 990895284127760444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131093) (lf 1153006175592775706) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129505521677) (lf 963856091493089308) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622745) (lf 8412724198492798189612) (lf 12416622745) (lf 12416622745)) (node (lf 12913288357932668993566) (lf 1071978765091717214) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 141304224768189) (lf 9445579739234849751088) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123705863954589) (lf 1035953267949748324) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808193998979228) (lf 74774777298952) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15638241507) (lf 8707754990291166740488) (lf 15638241507) (lf 15638241507)) (node (lf 141304224751841) (lf 8560280150977884684358) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 756688309946753158) (lf 3277117) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 401453) (lf 9150296712871999160344) (lf 401453) (lf 401453)) (node (lf 1695949) (lf 990890335050367008) (lf 1695949) (lf 1695949)) (node (lf 140203773452495) (lf 8560289126291302236172) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 106114751733905) (lf 8264925058224903012382) (lf 106114751733905) (lf 106114751733905)) (node (lf 1794139) (lf 990900775847247923) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 8191147090228696973344) (lf 991351) (lf 991351))) (node (node (lf 103914654638221) (lf 1116979578335592478) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 8265006138411358617658) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371950412022486253726) (lf 8117197971152999383048) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345000124) (lf 8707854091473201627184) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123708011454609) (lf 864776900026302492) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325179) (lf 720652909616037900) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 8781650052977196253192) (lf 128108608413863) (lf 128108608413863)) (node (lf 3383707) (lf 1062970465587003472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 918828891648401546) (lf 3244363) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4094009357) (lf 9150548914451132366872) (lf 4094009357) (lf 4094009357)) (node (lf 15906480269) (lf 1153019921635999776) (lf 15906480269) (lf 15906480269)) (node (lf 8657952817) (lf 8560009910810986151962) (lf 8657952817) (lf 8657952817))) (node (node (lf 12416458905) (lf 86871083409438) (lf 12416458905) (lf 12416458905)) (node (lf 4094107701) (lf 7084387486198430908456) (lf 4094107701) (lf 4094107701)) (node (lf 9224371956933029675162) (lf 122057803939920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 8560181050895361425440) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375596059) (lf 1008900883859898412) (lf 6375596059) (lf 6375596059)) (node (lf 68723839311925) (lf 1135030264822464608) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 9445426594857286320136) (lf 53332555735073) (lf 53332555735073)) (node (lf 140203773386943) (lf 8560181066288524214332) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1315106070263595012) (lf 963862688898400296) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 141300197744817) (lf 76973800554508) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121032745) (lf 8707556834106585333772) (lf 8121032745) (lf 8121032745)) (node (lf 3260687) (lf 9445732885811436437596) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 9445795936206219739228) (lf 548869)) (node (lf 11342766243) (lf 783720902826508332) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728433) (lf 999897532962947084) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835915945) (lf 7305631306099873546252) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 18119770118) (lf 3211601) (lf 18119770118) (lf 18119770118)) (node (lf 130304812916909) (lf 7084261378811794538524) (lf 130304812916909) (lf 130304812916909)) (node (lf 22549364817) (lf 891811144321777712) (lf 22549364817) (lf 22549364817)) (node (lf 8657936465) (lf 7305703371390492999706) (lf 8657936465) (lf 8657936465))) (node (node (lf 17044376608787) (lf 95667176431662) (lf 17044376608787) (lf 17044376608787)) (node (lf 1098981675520925874) (lf 1008916278968844328) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725987057693) (lf 129749620490291) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523849851) (lf 999887084515360800) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606352326807) (lf 1026916381881040942) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570810925) (lf 9298167937122211463254) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010214945) (lf 8117288043145546956808) (lf 70925010214945) (lf 70925010214945)) (node (lf 9408965512754617893054) (lf 999902477678149692) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 73735) (lf 3326245) (lf 73735) (lf 73735)) (node (lf 3825541129) (lf 1135006071808557108) (lf 3825541129) (lf 3825541129)) (node (lf 125358554317000) (lf 806241100657721370) (lf 125358554317000) (lf 125358554317000)) (node (lf 16040960235) (lf 9445525676248111906828) (lf 16040960235) (lf 16040960235))) (node (node (lf 10109185075051814371347) (lf 3277151) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 131403519221927) (lf 9297933718055750565916) (lf 131403519221927) (lf 131403519221927)) (node (lf 1810645) (lf 1071953476324278320) (lf 1810645) (lf 1810645)) (node (lf 2023651) (lf 891797393983979546) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539944263818) (lf 711652313336627224) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361316282518) (lf 8264952087519248678956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 1071977669606621276) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727731888189) (lf 9445777888822361391136) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 35736342732825) (lf 123158725222496) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472877) (lf 1112477078017802248) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 846751502105542664) (lf 15504007331) (lf 15504007331)) (node (lf 70926889394241) (lf 9445777904215524180028) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1188972292462395396) (lf 3473717) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1044936280432255112) (lf 1144037460319125600) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1035945575462789254) (lf 846764694902824992) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9298226494919463764140) (lf 990868890010124300) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116560313385106) (lf 3457393) (lf 116560313385106) (lf 116560313385106)) (node (lf 4362477613) (lf 1117002669220626460) (lf 4362477613) (lf 4362477613)) (node (lf 5839167513) (lf 1112511166368432188) (lf 5839167513) (lf 5839167513)) (node (lf 7852433461) (lf 8560289133987883630618) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914654638235) (lf 1144000076588236828) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 7084387489496965791790) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862863) (lf 1153049059969204328) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224719069) (lf 8707755012281399296048) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123705863954577) (lf 756688309945958424) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523358271) (lf 1112511162878771208) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 1044909887320621064) (lf 16443613413) (lf 16443613413)) (node (lf 1157564759124410560) (lf 8707863110767084290118) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1155211) (lf 3440961) (lf 1155211) (lf 1155211)) (node (lf 368653) (lf 9150395792063801491480) (lf 368653) (lf 368653)) (node (lf 1925327) (lf 1044933530578911264) (lf 1925327) (lf 1925327)) (node (lf 1144045712696787118) (lf 8781695091172493295628) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 864788446912512144) (lf 9298167906335885885470) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6376087579) (lf 1044943977214443590) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 7305757417884556427296) (lf 2023655) (lf 2023655))) (node (node (lf 14832607389) (lf 837761898996252712) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026797) (lf 8412724209487914467392) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051105) (lf 9445363544462503018504) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023726687) (lf 8781650074967428808752) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8265006124671624741008) (lf 783713206245113886) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222010401) (lf 806241099718197260) (lf 35738222010401) (lf 35738222010401)) (node (lf 9076843046387410583718) (lf 8781713103371979554824) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293449) (lf 1071978764487606352) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1161964988953313284) (lf 3326235) (lf 9445777922907221852254) (lf 1161964988953313284)) (node (lf 11745419427) (lf 963864887921655852) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695649) (lf 1044933529236733964) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835670185) (lf 8560009903114404757516) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316510998665) (lf 3342673) (lf 97316510998665) (lf 97316510998665)) (node (lf 129754989985965) (lf 9150296715071022415900) (lf 129754989985965) (lf 129754989985965)) (node (lf 14295916691) (lf 96765009854512) (lf 14295916691) (lf 14295916691)) (node (lf 8657903665) (lf 8560081968405024210970) (lf 8657903665) (lf 8657903665))) (node (node (lf 50031738724379) (lf 13422952587) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515687) (lf 9150539916047970631720) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 130849266335795) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114833147) (lf 1153009474127659040) (lf 17114833147) (lf 17114833147))) (node (node (lf 999887088878043286) (lf 864793392365174842) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 95509714816837451367415836) (lf 9150621013826612281444) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 141302345474209) (lf 8781370829800298774536) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841377) (lf 1153024867290447932) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 188423) (lf 3162411) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582280) (lf 1135009370343440442) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15302557900) (lf 98416626106394) (lf 15302557900) (lf 15302557900)) (node (lf 16846282987) (lf 8191201122429109239820) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 130854635831471) (lf 7084360458003596869660) (lf 130854635831471) (lf 130854635831471)) (node (lf 5839151175) (lf 1153018270221000752) (lf 5839151175) (lf 5839151175)) (node (lf 2056371) (lf 8707755000186771390490) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236557) (lf 1134990678310223896) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543145) (lf 9297996777246626889772) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 1044957166320730163) (lf 1826911) (lf 1826911)) (node (lf 68727329235005) (lf 7305757426680649449520) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10625756950164884652056) (lf 1026937272601968724) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971869) (lf 1112492471180820488) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047258211) (lf 8707709954294892953608) (lf 7047258211) (lf 7047258211)) (node (lf 8657838145) (lf 990900775847329862) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 110510650499207) (lf 3473719) (lf 110510650499207) (lf 110510650499207)) (node (lf 7181131823) (lf 5829873772398985314328) (lf 7181131823) (lf 7181131823)) (node (lf 128106595147913) (lf 891811143248035872) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735147) (lf 1071933684510752780) (lf 8523735147) (lf 8523735147))) (node (node (lf 1677910023) (lf 3506547) (lf 1677910023) (lf 1677910023)) (node (lf 97318524526737) (lf 9371954881531346681884) (lf 97318524526737) (lf 97318524526737)) (node (lf 8120967253) (lf 1112519962461585468) (lf 8120967253) (lf 8120967253)) (node (lf 16712114357) (lf 9445777885523826507802) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832345243) (lf 837756396606275614) (lf 14832345243) (lf 14832345243)) (node (lf 4094124059) (lf 8264979113515059462196) (lf 4094124059) (lf 4094124059)) (node (lf 140202699612319) (lf 1153052358504087662) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224522429) (lf 999895880608383024) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123705863938201) (lf 1116976280136253464) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341855) (lf 1112518859460280328) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 8191345235418162102280) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162371) (lf 8781695123058330501190) (lf 3162371) (lf 3162371)))) (node (node (node (lf 147336437276676) (lf 3162439) (lf 147336437276676) (lf 147336437276676)) (node (lf 7315234829) (lf 963880281621315608) (lf 7315234829) (lf 7315234829)) (node (lf 1925259) (lf 1062947929088426016) (lf 1925259) (lf 1925259)) (node (lf 8657952877) (lf 9445804899425009385484) (lf 8657952877) (lf 8657952877))) (node (node (lf 3825475609) (lf 3441023) (lf 3825475609) (lf 3825475609)) (node (lf 483379) (lf 900814494748737576) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 1071965570347876403) (lf 16846135515) (lf 16846135515)) (node (lf 8658034793) (lf 8560136014899087638560) (lf 8658034793) (lf 8658034793))) (node (node (lf 2214846491) (lf 1008898684836642856) (lf 2214846491) (lf 2214846491)) (node (lf 33539064504349) (lf 9298276011418640646208) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 7305604282303086018568) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711701987074490430) (lf 9445777897618454413360) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3557138473) (lf 1116979578671136798) (lf 3557138473) (lf 3557138473)) (node (lf 70922862469153) (lf 1112492471449255948) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500755045) (lf 6493947545257412608012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244301) (lf 1153049056546455632) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3211553) (lf 8781713156148537688168) (lf 1204363)) (node (lf 15503515783) (lf 1144008873016803372) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545760) (lf 1071955127001006092) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117020815994978472) (lf 6936768482219049484300) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 87970662154376) (lf 3178845) (lf 87970662154376) (lf 87970662154376)) (node (lf 1062952877965025420) (lf 7084306414808068325404) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 981902380739747986) (lf 999897535378866224) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 974965) (lf 7305757414586021543962) (lf 974965) (lf 974965))) (node (node (lf 50031738707987) (lf 123154967126112) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466535) (lf 9371954888128416448552) (lf 1466535) (lf 1466535)) (node (lf 121510733455517) (lf 140749501890640) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816747) (lf 8781641058972081029152) (lf 17114816747) (lf 17114816747))) (node (node (lf 999903581552459926) (lf 1026922978950807610) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 103916399665325) (lf 127555362283624) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589668512) (lf 792708306576998408) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023808577) (lf 8781641074365243818044) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 1135012668878323776) (lf 101716705222793) (lf 101716705222793)) (node (lf 1468229558381068294) (lf 1112510064575086618) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 8389500973) (lf 9445579719443640451084) (lf 8389500973) (lf 8389500973))) (node (node (lf 12147957907) (lf 3539303) (lf 12147957907) (lf 12147957907)) (node (lf 26941189365801) (lf 7084387479601361141788) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 103366106153020) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 1044919782925271066) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069837) (lf 837755301926486044) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 9298023798844391161900) (lf 8120639529) (lf 8120639529)) (node (lf 12913288357932669026390) (lf 1062971569863491678) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 114852675792889672121417788) (lf 8560136023695180660784) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521357631641) (lf 1135030260728823904) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697948) (lf 1112497968739041288) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7852630117) (lf 8117459179931387346952) (lf 7852630117) (lf 7852630117)) (node (lf 141304358969569) (lf 1071965570347958342) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 110511187435657) (lf 3391803) (lf 110511187435657) (lf 110511187435657)) (node (lf 163834346553388) (lf 6862900447727854010392) (lf 163834346553388) (lf 163834346553388)) (node (lf 876611) (lf 87968916832288) (lf 876611) (lf 876611)) (node (lf 8523735087) (lf 8707854071681992327180) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268893319) (lf 3408249) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766697) (lf 6862963501421172195358) (lf 106114751766697) (lf 106114751766697)) (node (lf 1549304248956272724) (lf 108863664291910) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16443547861) (lf 7305703374689027883040) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805813389) (lf 963857191004717086) (lf 10805813389) (lf 10805813389)) (node (lf 138001394393243) (lf 8412580087702768582708) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161194654) (lf 6936606350433440595976) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104127525053) (lf 1153018270220681264) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 106113677861009) (lf 783712106733486108) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114341567) (lf 1153019920025387016) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777123) (lf 9445723832432693313544) (lf 131407277777123) (lf 131407277777123)) (node (lf 3318163) (lf 9445804931310846591046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95118293082253) (lf 3342663) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350157) (lf 8265096191712208519192) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679501) (lf 1071955128343183392) (lf 1679501) (lf 1679501)) (node (lf 7449944145) (lf 720660608143589402) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268893321) (lf 136348770959427) (lf 10268893321) (lf 10268893321)) (node (lf 1466531) (lf 6862972514117985091624) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 120954265763920) (lf 14967070875) (lf 14967070875)) (node (lf 136905641238713) (lf 891800692518862880) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6375612447) (lf 810742500255236140) (lf 6375612447) (lf 6375612447)) (node (lf 68723570860061) (lf 1117010368754810966) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838173) (lf 8559982879317617229832) (lf 8657838173) (lf 8657838173)) (node (lf 141304358887615) (lf 891816085681651772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1315079681447624708) (lf 837761899331797032) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 96718788228421268019740704) (lf 1112497969007476748) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121032805) (lf 8117261023746805940236) (lf 8121032805) (lf 8121032805)) (node (lf 3162383) (lf 8560289170271767347292) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 872488965) (lf 3178789) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 109963243552820) (lf 7046766631) (lf 7046766631)) (node (lf 581699) (lf 1152998479011700748) (lf 581699) (lf 581699)) (node (lf 893035) (lf 8191147079233580695564) (lf 893035) (lf 893035))) (node (node (lf 792721505079361672) (lf 3342685) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449485359) (lf 6862963500321660567580) (lf 7449485359) (lf 7449485359)) (node (lf 14832804051) (lf 1062947930162167856) (lf 14832804051) (lf 14832804051)) (node (lf 2056437) (lf 8560136011600552755226) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426366930962) (lf 136349106659448) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 2023615) (lf 7084333445201925619756) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 1112516666074136668) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 8781650066171335786528) (lf 16846119099) (lf 16846119099))) (node (node (lf 53328528793629) (lf 1026926277485690944) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021021) (lf 1112466082901360648) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 8707655911099364409352) (lf 15504023779) (lf 15504023779)) (node (lf 8658067577) (lf 8781650081564498575420) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 891803995751907463) (lf 3309873) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 828759099802173576) (lf 126457260146790) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 127008023044231) (lf 1071941381091909658) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135037413930598604) (lf 8560181039900245147660) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14295670937) (lf 3342701) (lf 14295670937) (lf 14295670937)) (node (lf 3288719401) (lf 8265006121918684200988) (lf 3288719401) (lf 3288719401)) (node (lf 1108003719927611542) (lf 1112510066856788028) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 8191345245313766752282) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384602653) (lf 1008892087766876188) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622837) (lf 9150593961442522431532) (lf 16711622837) (lf 16711622837)) (node (lf 12913288357382577635358) (lf 1062977067421630568) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 139105067180253) (lf 891809488611885104) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357598865) (lf 1117018061242564708) (lf 88521357598865) (lf 88521357598865)) (node (lf 1564735) (lf 135798813491208) (lf 1564735) (lf 1564735)) (node (lf 15906676963) (lf 8781541966586139164680) (lf 15906676963) (lf 15906676963)) (node (lf 141304224751809) (lf 8707854103567829532742) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 900803498022609030) (lf 3309885) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4094042157) (lf 8264898033328603856920) (lf 4094042157) (lf 4094042157)) (node (lf 1794253) (lf 990879886938439712) (lf 1794253) (lf 1794253)) (node (lf 140203773255855) (lf 8707863078881247084556) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671546503) (lf 3219847) (lf 10671546503) (lf 10671546503)) (node (lf 7084346957107568115856) (lf 900818892124225566) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376104027) (lf 990900781685899334) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 8560081971703559094304) (lf 1040503) (lf 1040503))) (node (node (lf 121506840682637) (lf 1134993976845107230) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126003273486450842) (lf 8412580091001303466042) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 8190984947447971807240) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 8781641067768174051376) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7084274890716363292816) (lf 109961632940060) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819226783) (lf 806232303625043980) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526599) (lf 9445732839631948070920) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178761) (lf 1071977664975962192) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7527046286980976582794) (lf 3260747) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7315365933) (lf 9150593950447406153752) (lf 7315365933) (lf 7315365933)) (node (lf 14966972615) (lf 846773490995847216) (lf 14966972615) (lf 14966972615)) (node (lf 7449747505) (lf 8707583863400931000346) (lf 7449747505) (lf 7449747505))) (node (node (lf 12416393353) (lf 86871082819614) (lf 12416393353) (lf 12416393353)) (node (lf 7852236853) (lf 900822191330246696) (lf 7852236853) (lf 7852236853)) (node (lf 1810525) (lf 122053777408080) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284664) (lf 8707755003485306273824) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86441664369572614550798358) (lf 1026915282369413164) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221912093) (lf 8265105231896812109908) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313249) (lf 6493974564656153624584) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881521099734106334) (lf 8707755018878469062716) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368103) (lf 1008898685172187176) (lf 1368103) (lf 1368103)) (node (lf 141300197744801) (lf 135799081926668) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835916005) (lf 8781343810401557757964) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293455) (lf 8707908158857985982556) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155655) (lf 3195163) (lf 9445804943405474496604) (lf 155655)) (node (lf 11745435815) (lf 837764098355052588) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 999876091076919308) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835899593) (lf 720652911562194956) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 18119770142) (lf 3244369) (lf 18119770142) (lf 18119770142)) (node (lf 130304007577741) (lf 900806797361922076) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 1112497971423395888) (lf 6107586579) (lf 6107586579)) (node (lf 8657936433) (lf 792718202181648410) (lf 8657936433) (lf 8657936433))) (node (node (lf 32437673631771) (lf 98965711314996) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 1135017068535447592) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 129754385449040) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 1044923081460154400) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365609119) (lf 837768496066019380) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810909) (lf 9298276029010826690656) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345490653) (lf 8191075019440519381000) (lf 141302345490653) (lf 141302345490653)) (node (lf 2105473) (lf 1044938474622943292) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3375401) (lf 1543577607) (lf 1543577607)) (node (lf 7046897705) (lf 864793392700719162) (lf 7046897705) (lf 7046897705)) (node (lf 14228750536) (lf 846775146571595802) (lf 14228750536) (lf 14228750536)) (node (lf 15906726115) (lf 7305757406889440149516) (lf 15906726115) (lf 15906726115))) (node (node (lf 1237139) (lf 3318163) (lf 1237139) (lf 1237139)) (node (lf 131404458762415) (lf 7084333436405832597532) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443482325) (lf 1112519961656279088) (lf 16443482325) (lf 16443482325)) (node (lf 2023603) (lf 8117459189826991996954) (lf 2023603) (lf 2023603))) (node (node (lf 8043618171440365453450) (lf 756688309610414104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543157) (lf 9297969755648862617644) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811278492) (lf 1071977665580089436) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889492573) (lf 8781713116566119088160) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53330676293661) (lf 125357748478052) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472861) (lf 806241099449761800) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772442787) (lf 8117414143935113560072) (lf 15772442787) (lf 15772442787)) (node (lf 8658034785) (lf 8781713131959281877052) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1188972293469052934) (lf 3359031) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3959808045) (lf 1144039659342381156) (lf 3959808045) (lf 3959808045)) (node (lf 1035945575865442438) (lf 846775146974248992) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1135037413527748780) (lf 999876089399083020) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 116560313417874) (lf 3482023) (lf 116560313417874) (lf 116560313417874)) (node (lf 4362477609) (lf 8412724189696705167388) (lf 4362477609) (lf 4362477609)) (node (lf 8120967255) (lf 1044938479656304700) (lf 8120967255) (lf 8120967255)) (node (lf 16980582645) (lf 8707863086577828479002) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506840682651) (lf 774706006654812190) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 8412580084404233699374) (lf 16711622825) (lf 16711622825)) (node (lf 123710025097375) (lf 1071986461069115443) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224719037) (lf 8781541988576371720240) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123708011454623) (lf 810731505474502680) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341791) (lf 1044933528968298504) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611234) (lf 1062924286098538504) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 1157564759124213952) (lf 8781650087062056714310) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1269899) (lf 3473729) (lf 1269899) (lf 1269899)) (node (lf 892973) (lf 7084387477402337886232) (lf 892973) (lf 892973)) (node (lf 1695883) (lf 1044923082466983968) (lf 1695883) (lf 1695883)) (node (lf 1144045712428351662) (lf 9445777877827245113356) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2214797335) (lf 3359103) (lf 2214797335) (lf 2214797335)) (node (lf 864788446778294416) (lf 6420241649148895789096) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 104576584825608357357961242) (lf 1112516664597741638) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023639) (lf 846764696245076000) (lf 2023639) (lf 2023639))) (node (node (lf 121508719730829) (lf 109962438205480) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026781) (lf 9150593972437638709312) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338129) (lf 5903651732698609958920) (lf 6510338129) (lf 6510338129)) (node (lf 115457138711704186634747998) (lf 9445732861622180626480) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8265006124671490523280) (lf 810734804009386014) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738221944865) (lf 792710508217499660) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076870068535266164902) (lf 9445795890026731372552) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 1153043558988234832) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 8781713150650979549278) (lf 1138823)) (node (lf 15503515811) (lf 1008900884195442732) (lf 15503515811) (lf 15503515811)) (node (lf 141300197630113) (lf 1112516660705427468) (lf 141300197630113) (lf 141300197630113)) (node (lf 1117020816129425576) (lf 8707583855704349605900) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 97317584773261) (lf 3227993) (lf 97317584773261) (lf 97317584773261)) (node (lf 129754184654988) (lf 9297870667660967264284) (lf 129754184654988) (lf 129754184654988)) (node (lf 14698602707) (lf 135801497845808) (lf 14698602707) (lf 14698602707)) (node (lf 7047094321) (lf 8707655920994969059354) (lf 7047094321) (lf 7047094321))) (node (node (lf 32437673615379) (lf 13422952515) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515671) (lf 8265105207707556298792) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441811996) (lf 130853897093200) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599019) (lf 8191345248612301635616) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843104918) (lf 109963646165050) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187765) (lf 9372081032898448162936) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589668572) (lf 9445453616455050592264) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023841345) (lf 8191345264005464424508) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 319495) (lf 3195179) (lf 319495) (lf 319495)) (node (lf 97318121824393) (lf 1008911879311720512) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 84670381948954) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 8560136003903971360780) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3408231) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176731410598) (lf 900818891990007836) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376054855) (lf 1153057306105086000) (lf 6376054855) (lf 6376054855)) (node (lf 1859795) (lf 8781541976481743814682) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477275) (lf 711654512359882780) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543129) (lf 8265006130714777223212) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 1044957171353976926) (lf 69825498701911) (lf 69825498701911)) (node (lf 68726792364093) (lf 846773492338098224) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516225564) (lf 1026938372113596502) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905906333) (lf 891787497708085256) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693667) (lf 8781496930589865377800) (lf 7315693667) (lf 7315693667)) (node (lf 141304359002361) (lf 999907975236288582) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 110511187370119) (lf 3506487) (lf 110511187370119) (lf 110511187370119)) (node (lf 163831125229612) (lf 7084252369413516525592) (lf 163831125229612) (lf 163831125229612)) (node (lf 15638012041) (lf 1112497970349654048) (lf 15638012041) (lf 15638012041)) (node (lf 7449960495) (lf 1152998479011381260) (lf 7449960495) (lf 7449960495))) (node (node (lf 5838725143) (lf 3539315) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783081) (lf 9298275991627431346204) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510256153) (lf 1153024870713393212) (lf 6510256153) (lf 6510256153)) (node (lf 16980549861) (lf 8781713113267584204826) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386186381) (lf 864777999202385950) (lf 103914386186381) (lf 103914386186381)) (node (lf 8254873627) (lf 9297996781644673400884) (lf 8254873627) (lf 8254873627)) (node (lf 140202699579551) (lf 5682227753418909384712) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527069) (lf 1044931877553176624) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 106113677893777) (lf 711654512695427100) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575611) (lf 1071931485487259656) (lf 12953575611) (lf 12953575611)) (node (lf 57731273252903) (lf 8560280116893024223240) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195139) (lf 9445777909713082318918) (lf 3195139) (lf 3195139)))) (node (node (node (lf 147337511018500) (lf 3211591) (lf 147337511018500) (lf 147337511018500)) (node (lf 4094042157) (lf 1008916277895102488) (lf 4094042157) (lf 4094042157)) (node (lf 1053962173398220938) (lf 1062937480976498720) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 7449976913) (lf 6493974574551758274586) (lf 7449976913) (lf 7449976913))) (node (node (lf 3825410057) (lf 3539327) (lf 3825410057) (lf 3825410057)) (node (lf 417811) (lf 8264916056523206393896) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 1153057307581481030) (lf 14832853147) (lf 14832853147)) (node (lf 8121032761) (lf 8707709967489032486944) (lf 8121032761) (lf 8121032761))) (node (node (lf 52229017165851) (lf 1026913083346157608) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 9372062987713613070400) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 693629114774667272) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358985967) (lf 8781713125362212110384) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6778363945) (lf 1134993977180651550) (lf 6778363945) (lf 6778363945)) (node (lf 96718788228421268288241712) (lf 891789696731340812) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731273498665) (lf 6936669403027247153164) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260685) (lf 1071986461069115472) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335435) (lf 3244321) (lf 9445795942803289505896) (lf 1335435)) (node (lf 8486285992611741450374) (lf 864786795630952494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595480224) (lf 1071933685114978316) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1925227) (lf 7305703363693911605260) (lf 1925227) (lf 1925227))) (node (node (lf 96766755176584) (lf 3195229) (lf 96766755176584) (lf 96766755176584)) (node (lf 1433647) (lf 900812294920142876) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1112511165563125808) (lf 1744981) (lf 1744981)) (node (lf 1007733) (lf 846761397710192666) (lf 1007733) (lf 1007733))) (node (node (lf 10404224882845128286226) (lf 123154966773827) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466519) (lf 8486529186987256873000) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 140754065293392) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 9445723845626832846880) (lf 17114816731) (lf 17114816731))) (node (node (lf 1318945) (lf 1135009370007896122) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 135805658841139) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589652128) (lf 8117360100739585015816) (lf 140752589652128) (lf 140752589652128)) (node (lf 8658083937) (lf 9445723861019995635772) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 13355786375) (lf 13355786375)) (node (lf 128105521225897) (lf 1144019868133081152) (lf 128105521225897) (lf 128105521225897)) (node (lf 12027736550504384708614) (lf 999897533902471194) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788191944845590572) (lf 891789697402585100) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295441555) (lf 3178861) (lf 14295441555) (lf 14295441555)) (node (lf 35737416622125) (lf 8264979100320919928860) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976533143) (lf 103362079621180) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 1062934181703188506) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569883) (lf 864776899690758172) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 1008916279237279788) (lf 12953526453) (lf 12953526453)) (node (lf 12913153249393756520478) (lf 1112518865231642718) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 141304224768237) (lf 8707709976285125509168) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521357631633) (lf 1135030259721961539) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808194401632412) (lf 74772159815688) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604257418583777378) (lf 8191246156226359771144) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304358969537) (lf 1153030364848586822) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 110512261177481) (lf 3506491) (lf 110512261177481) (lf 110512261177481)) (node (lf 163834346553390) (lf 7822131139562495524888) (lf 163834346553390) (lf 163834346553390)) (node (lf 876635) (lf 135800424103968) (lf 876635) (lf 876635)) (node (lf 61030076833839) (lf 8781641047976964751372) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14429659287) (lf 3424633) (lf 14429659287) (lf 14429659287)) (node (lf 97318390276241) (lf 900814494077648926) (lf 97318390276241) (lf 97318390276241)) (node (lf 12691900407449786155032) (lf 108859637760070) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16443547829) (lf 792721500716531744) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684894365) (lf 1008893187278503966) (lf 12684894365) (lf 12684894365)) (node (lf 855787295844221082) (lf 9298023803242437673012) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161129118) (lf 7305541231908302716936) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345131228) (lf 8191345257408394657840) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123705863905425) (lf 810733704497758236) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325103) (lf 806229005090111500) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643271) (lf 8560289124092278980616) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326211) (lf 999920069864292432) (lf 3326211) (lf 3326211)))) (node (node (node (lf 774704907479523466) (lf 3162443) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59927477755949) (lf 9150539907251877609496) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906611405) (lf 1071944680231256096) (lf 15906611405) (lf 15906611405)) (node (lf 7449944113) (lf 8117288053041151606810) (lf 7449944113) (lf 7449944113))) (node (node (lf 88520954929289) (lf 83572548526104) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466515) (lf 6862999535715749363752) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 135804450734160) (lf 14698569883) (lf 14698569883)) (node (lf 141303956185273) (lf 8117459193125526880288) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2080595991) (lf 837764098019508268) (lf 2080595991) (lf 2080595991)) (node (lf 35738221977645) (lf 1035951073020133472) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321697) (lf 8707556831907562078216) (lf 6510321697) (lf 6510321697)) (node (lf 141304358756543) (lf 8117459208518689669180) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1315106070263595048) (lf 864783497096069160) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 106115691421873) (lf 76971183071244) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258153) (lf 8191048000041778364428) (lf 7047258153) (lf 7047258153)) (node (lf 3211535) (lf 8707863122861712195676) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 73733) (lf 3195173) (lf 73733) (lf 73733)) (node (lf 3825606697) (lf 963869285968166964) (lf 3825606697) (lf 3825606697)) (node (lf 680003) (lf 720660606197432346) (lf 680003) (lf 680003)) (node (lf 909419) (lf 8560081960708442816524) (lf 909419) (lf 909419))) (node (node (lf 1204243) (lf 3162463) (lf 1204243) (lf 1204243)) (node (lf 385063) (lf 7084324429206577840156) (lf 385063) (lf 385063)) (node (lf 14832804051) (lf 1112518862144634928) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 8707709964190497603610) (lf 2007251) (lf 2007251))) (node (node (lf 10404369013426501148690) (lf 138548129915004) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1368215) (lf 6862999537914772619308) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 1062970470351863900) (lf 139103053717661) (lf 139103053717661)) (node (lf 9372081034554964132026) (lf 9445732852826087604256) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342749209) (lf 1116998270033264704) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 806229004821676040) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772459235) (lf 8781442887394336833544) (lf 15772459235) (lf 15772459235)) (node (lf 70926889590881) (lf 9445732868219250393148) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1122313) (lf 3375413) (lf 1122313) (lf 1122313)) (node (lf 1044936280432255142) (lf 136352864796792) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1035945575865450695) (lf 1071955127940530202) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1135037413930598572) (lf 8707754992490189996044) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14295670941) (lf 3285391) (lf 14295670941) (lf 14295670941)) (node (lf 4362477615) (lf 8412580074508629049372) (lf 4362477615) (lf 4362477615)) (node (lf 1108007568553853078) (lf 999902477677985843) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566549) (lf 8560280126788628873242) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384569869) (lf 1026906486276390940) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526441) (lf 9371954890327439704108) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862875) (lf 1071984262045827123) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067180221) (lf 8117459201921619902512) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677910169) (lf 1135032459752079460) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 990890333439754248) (lf 4362592315) (lf 4362592315)) (node (lf 134706081112293) (lf 9445624753240890982408) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224555201) (lf 8781641079862801956934) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 900812294115631238) (lf 3350935) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3288702989) (lf 900814493674995736) (lf 3288702989) (lf 3288702989)) (node (lf 1925325) (lf 1112510064977739808) (lf 1925325) (lf 1925325)) (node (lf 1144045712696983758) (lf 8781650055176219508748) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14429708439) (lf 3375485) (lf 14429708439) (lf 14429708439)) (node (lf 864788446912544936) (lf 900822190659158046) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6241869907) (lf 990900777659367494) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 8707655924293503942688) (lf 974951) (lf 974951))) (node (node (lf 121508719763613) (lf 1144001176099864606) (lf 121508719763613) (lf 121508719763613)) (node (lf 1126004372998078618) (lf 9298023806540972556346) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338141) (lf 8559919828922833928200) (lf 6510338141) (lf 6510338141)) (node (lf 9335178535360133824700) (lf 9445723854422925869104) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8264866511433774596240) (lf 1008892088102420508) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114325167) (lf 720652914179440652) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526567) (lf 8707908112678497615880) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211529) (lf 1153042459476590672) (lf 3211529) (lf 3211529)))) (node (node (node (lf 918828892453707914) (lf 3293515) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7315234829) (lf 6420178592157042720796) (lf 7315234829) (lf 7315234829)) (node (lf 16040714439) (lf 846775148047990832) (lf 16040714439) (lf 16040714439)) (node (lf 8657936489) (lf 8781370839695903424538) (lf 8657936489) (lf 8657936489))) (node (node (lf 101715631349897) (lf 92368641548328) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363716799950966136882) (lf 8264979106917989695528) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332555816989) (lf 135804584968272) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121531563521933496) (lf 8781541979780278698016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521357615255) (lf 1116987274916986924) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311917) (lf 9150548947436481200212) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838161) (lf 6936696422425988169736) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106302) (lf 8781541995173441486908) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3154452519) (lf 1026913083681701928) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 990890333708189708) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608659657) (lf 9445426597056309575692) (lf 128108608659657) (lf 128108608659657)) (node (lf 3326223) (lf 8781695135152958406748) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p45069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127c37c830f089a12f2867c065012d432e2b98f5492a301ac4a8476780d6019c74980651dc605b40dac09911f501ae033806b036a1d9c485892987a61064187818a8ecf01ac49481b51dc623e4033818d0a5a32b4749846b08ce42e44908551078a037c0c583d907ba2424482834f069a0a8c12387671e76240447383a911d2241c430901c836b01ac86181b52195433681887e8a19701ac657891511ee134c26484cf123a244c48880df09121b2c25e86f908922432864c4d311ed431e06f893aa18724a447c493b891212f2494c0671d260194712846b08c204b409a893b1dc501ae0338e9300ca3894657801500d6430c0958133025a04d479d8ee31ebe1d543a981bd01823dc41d5830104da1bf44bd897f09a624a2861c16b195a32a44788197038606dc0de8923126e0cbc86188dd0fee020c043802f005a40f2862c46b08c241ba861c0671d260194712846b08c21fac403806d00060464271893ba0de3d7a478c065013114be1ee82a9063e062a1f9c87111a21fe2035c0652192430c86589450a5e037c49d852d00ce3a4c230846b0a4e3d7c27180651c4a250c38288f102d632b4655806b08b2187c3b388e711d22184862893502360f644048357031622fc1b0819703861fec49b808707820fca862d0c311e20194712846108d6149c7af80671d26138c0358459069609348639037010d24ee0338e9308c211ac2938f5f09c6019471290c311e205ac0ca83d907ba01ac49a90c5049a1162297c93d128a11ac2338551127614bc7b350c380ce3a4c0328e2508d6118409590c2a19705ac0328e25219a236c3f490cb000a01b2866c0671d2611ac23080650fea201404180070232045c271834d1ebe3cec293815f0131432e0328e2500ce3a4c0b5806b1346431c864c1b7013101ae43b887910fa236c46e88bf0fd21fdc404808701060004003806b048e045a863c0671d260194712846b08c2149c7af813509c601c449a824b08b143160338e9300ca389423584611266430e29390c1826a3d7a85fc26d217b00c403890bba06e020a85cc19700ce005c0078467216e06342a783e1031629dc48a81a911ed42de47d81a3122926d647d819f11ed210e46c884290a723a4429492d936a06a449650b5840e0aa4185823ea1670f7415450b18a3a427647c909d11f542be03380651c1605ec6f550ad80ce0e5c83e50ab826a359a854c90b123a1e5449050a784161792167c3d1059d42962dc86b48323064417f50898dc20d1c84442cf840e0b3c15450a38d221a1c33d8fee933f1aac3ad47ab87be198a3c9c99f0f261eaa850c93d0f3e250a4d1c3db13450bfe17582fea13f1b8c386877ca13b066c485509b80ce06340328deb1bee05d447d50878a3a074c0338065210d20ae463882aa133106418682a89373019c2a4818c9347019c179871906bd1eae4d187ab1371425e43288d791b2235a848c0150e1a1d6c36886d30189266e367875a8f271e4c3ca899a91ab019c17990908323210446a418d831a0c6c0c850958fd6420646e881490d30f8484047d98fb221a2849cebf1ca604b47885091879e0d5a840c06701be4202459c8c71165423e37086cd067a1bea846c59d0bc9422e431884191c62102423c7190f011f6e3ed8847060d20a646c8828a1131b1c37d48c5918e2312843c3a702d142161a68da4a1071c343ab82850eb5038e0718324a103153c0ca507f85e61b8c38c86b492eb25d40f781ed131525d64be81f112e92bee178830495f301943bfc26504ce3882156c70d0efd0aae155831905591d8627781228ebb1d8434e875c952b2a5457c836d15f541f6179871306b941ee37380d7091212ea83cc6e10d9229ea83bc6cf0ebe1aa42e3507585e60d5a839c6e120e525b6368875e92d325b44b884cd12d140f61e083f5060e40f44304b0b8dc22c2a20dc6e5041e16942f1441788360c2c20b5073868e1b2c37f507186160c64121506f82b21294291407982ba01e2836c7b907aa1e02835c155162541a605d8b1380ca01e2588c40b07f60c92587c47902c601e2586c3430e01270e37089c294fb019423a807a93870d1c380499f938626cc3cd899e848b035c080424184820c341224a7b868e1bfa53bc0d301a2154c235801a94eb29d453b8a7b098229f2585c3490dfd2c265848b11162613045864b0996122c3c2618b0a9613131c2668b0894eb29cc53c84c314e929ce26384cd14e5419e109859d0bc5419636486f8905b236c4165063825614a2830c7ef113322fc44c505f803e20d611480448fab1f5441a505d81f20302411c8a71045416e27886b4905f237441750598062415e14e8084a0ab40d440e5053810a40b6816882ea0a313d4237504f804240ac037504d8442412e0158044a093187c14d8250a08f1b1c37e50458472017a821c345047d410647188c890db236c436503f903e23743ef483f860e20fc81ec8e9108d40ee41688db0fd140e60188084a0530f843869028a06f1fa481ac8db0fe940ce07b8324a063236c402502f900e40b646e87f6a05707e43f6882191a2208235fc5030d7e1cca814c6e30a921ec43c040b38166006a813c4810ccd4096372820b0649408e1ed871906b5408623a842896370d040ea81008bef17ac2fb8b1aa03f082c2f1423781ae12ea118c23704620c9280ec32706c60fba80dc5990ba1) (q (ReplayFast.packedGroup 6 0xe740bd8edb034e268c1e6c09300ce39bc0328e0112120d340838ed311f20e8c1d0c26512010e76049806711f60634362839d034e1dcc1a8c90505463b82049c35107ea247c1d08093032e0e9c297841687430e841fa8093032e1d9c1e6852f8a5e024c0cb87b3034e1db23b3c52f06a211ac2308937128514be1fa8351123e0e841fa8093032e1efc1e6c6c511f50e861fa809306a2065c00a87670f1a14bc0ce83cd123e24542c38517082e0e84063478d8ece0fd404983510f1a065c0d3891f074e1ecc20b478d87ea024c1a89087123d14be47c83f5832e23c21dec949128e091c4a541a788d6119c2ab878d0aa1024e1a881970a5e069c049892c836b237445c41a787ea065c0da89290a5e1e4c0328099032e019c235818d08ce154406f818b07b20ef429689151216248448481a703521b7438488f911ee1dac47787d921811e4e3c386bb0f2514be0cb806501320d4448f852f036a019c0cb818d0a8624a41fa879500d61eec3cdc91d11be23da3cac78721521aee37090468a5f0fd449081b5032e019c069818b07b2242438486dd06a2247c1de831d031a14b4297806b0ed6161c47383cd11d223e443090c08a5f1e1c4a890a8873b019c29741b587ea0d440da839d0d7626444d046bb80d60d440cb846b08ce1aec3b3855b0f2a23c44904795832e1e5447886e7136a24744a8891e8d77065c4af895d0f2a256c370895114ed0e760da806b07ea11ac23385570ece255c4a7879b12bd06d61fa846b08ce06d42ab876c836b065c032898d21221e1c1a8819700ce019404c876d036a427448f8587078605a41ce87bb017602e41b08909123a244448383310d764074845d08b05fd42460cb8a7780ca02644da492d925a26821fac351032e01941fa89b90132247c3d889908127247c04989aa87eb065c032809907e926460cb8065013242c42cb49518692411a049c06500aa024a3c6c06707a6037c0c54503927a1e344a243f5a172242a1a8c351032e019404c891507ea140c4c888f68a07254405d85028edb065c033818d0ed9264603281970132019c0d081b507a6062c06f84c912252546032819701320d44390846b08c223e449bc52707991e9600b800f08ce035c53b450386a201940cb8099122a1c8423584610a42244428185811e950fd61a88065032e026448a890b0f4a42e485b81a9034e23dc49b88f886a3065c03283f506a226323e0c63d051d0d462358351032e1f0420c83d5063a01ac390846100ca254409583cd0a52129c04c86fd123a1e24490495186a2065c20b859700ca059404c88f88f830d4403583430682065c3e0876700ca026448e88f70f1224842a088df8996244a3e0c99103691ee61e8909886a30fd40cb806506a226321e6c06700ca25446f6813b1d110d463e087b90f0e26440cb806700ca02640da8921123a05d43b386dd079a1c1435c85870ed6239c47588e911c6237c42a909102d2235447c890906ea0bb40838350a1230d8439987310c6a24041d1839111f22424098899785da0d424c8c3f5032e019c032818d0a86264404c891312160f4c3e0818b123a034c26588f69323065c1fa80650d8a263604c890a9253019c3c7c30f0616062a362c06712510fd60cb806507ea01ac3c786c51372026449046c58d8a06d24aac3bf078a252c4d1895e87eb1e1c36283f5032e019c0328099036a26e40c6852d12421b743828955078a1dac47b88e7034a0cbc47488f910c205a41b083ee92ab248438286dd00ce065c0c6852d00ca034c0c583bd07b2242449b876b05da0da447c88eb11c621541a88951825a04c470d493780ce034c0c583bd031a14b449090c10dba1c143b58861100723a447346c587ea0f8c0cb806700ca05ac1e188030f0e02644da909d02d20d8405c80bb120e244419386c5124b0bfc84583ee90070fd40cb859687eb0fd42c387a300d50fd61fa876d8ece06d60cb806503691d9e033817502da3a2a1fac19700ce01944dc818d0b0e0264035878f124106ee272817b023103c60e7841680d703c403590c50ecd01ae07880671d2601947128f5f026a01ac865893c80d73d7c078806b08ce11ac0338e9307ea05ec7b38557134606ec3b381c9039e055c79d9091069a265c4c9898d0a060dec4c880bf130d0fd60788925037503c60dd80671d260194712801501e23d7c1fa812b025a3b8c0eb895287eb019c74980f11ebe0fd40dd8065013207140e8892e87eb05b40bd8ee30b123d9a078c1bb00ce3a4c0328e25026a1db40cb81c503ae076c0e88923126e24bc065832f07860fd443288d9012e200c01f80f08edb019404c81bb88da119c3b688fb00d6254448282a31ee6255447c81bb13721992860c06701a602e40c5890707b20f4c484901d121525563b688fb00d6019c74980651c4a0054095812d026a3b8c7af81c112a7129406149518eda23ec03580671d26019471283dd05520c7c0c581950376162486088f88edb019c749817b1ece05b4771817702f232b40328e25195225442c48f5f026a23e40e681d311ee242c19783f510ca218446c88e91096239c18381fd053e241415582a90c920f7c3b6892092a3019c749817b1ece05b4771816b08d6119c8618557134624241a681571e752496035895712a2019404b8caf00aa3d54492857309a613242678f5f12b625544a986cb0dfa) (ReplayFast.packedGroup 6 0x17924aac6e5203d178e37285e28bcf1b942f341eb85ea07aa03dc06500f508de373823689731b9c25c44bb8dce12ea25fc6e7097d0f0e1e189548c13182483c48a5917e22928b9c5d70d6945c63f587dea2df11fc237512d89da44b28b6c235045e06048b5c17f064945a638686cf0b761ad28b3c44f1f0d45962578459086621e446e886ea2c7116c2318522a2c316ec2e186b4a2bf1144214515b8b1a103c8ad515d8122103c11c829305cd456e048915982b2455e07c81e68fd723743f5514181f245028aac40922911fae3f5914ea2a71f7c3fb804301064546072816b03bd45260199148a29f09b4037514d88a2239a8a5c3f9054e0b9289fc08b227d452601a8324a2834504061514784da01ca03cc47100ca023c03c5145890213a42c48552a28709b403851418022016a89fc06508f201e289ec4c500851f9e42f87e6a27708e403151398e1e44de3678758a26b1cbc28551338056255a898c0eb0aee06ca897c02b221941061838699208221221a0c411066e0d04060512d89d61ad2895c6891f89226e44d8636a25305a44e9423b84760c9287dd129027243ea894ce07026639d2893c7d510152146183886b10a143d61a68a2a900f23744034819a1ea2062892d125026e04f473a51259e0604bc7585081903243d40214897a102225a891c6f30f95448674c8e031bde04c47154e99a24204b409d8e98a2433ba409a8e70a23f1f7c88ec8dd0fd5446e888806ca08f019c823502385e6408a88cc4e90a45445e267850ca22b1c5c3c0495d803a2572883c3d3220e064a86ec3e721b90d6e17983d906b5444e00e91118fd62374887c7df221b03ac021510ba21604e4097813d1be9442e885813f026e37aa885ce09026639da884c48921c1441e1878410a1730f8c85c510581f2077a458c8d91161440e24486b49193232434c5025a04a2b02880c1490152031a1eec0d307ba062a87fc34d1add43f61a68eba902322ac40850fb825e37ca87cc6d121c143de22788e6a1eb22fc3f150f38aee1422878c0eb008d1f868508884809323443f080478092000402350ef86361042587c065161d43b6251849d21c143ae2528520a1d31fbc85481b2a18f1b9c86350e794c20dbc533435985e60d62402c80511b6204a362c4e90d89206e42f881aa1cb4384237493b8dce24ea871d0750e3d4386316862b0d69437e1f381aea1bb0a4450450db80ce11ba86cc5750a0d253e2c5894ea1af1dec2ab50d585322812869c7730cc943462c4906f88e241ba865c71306b143261a08410a18b20b445b50c381f20172860c4970a19216e45f885aa1730d341c547f390be1fca85bc13300e142c63b78664a15322fc40c50a191ba225a84ec1370ae6142a25ec6e70979424627487732121426627490918b0e155a843c13d0a151d8603380a90ec1411e05484f50245409659a8075146929de00e806e936b1b9c371855a93431b9c37185509323117c22d895f8bb2198a4aec06d0fd21fac46d88dd100a1f7c08c80070089256e0af81e68deb1bd435a4957803a0112404c8bf1011253e3b9855692931cec3a386b4928b00dc225844292870aa4334494188be116c2ec865e913722ec44d43fd87fa1034192493785ee0bd400d49358ae61604787492d8bb21124221483d914e20f2491c923125a159c2b98ffa925b248c7ef855f1fcd248e2b4857f0aea3f5a490c01508f601fa48fd025064a110c222820508ce11f400d8491097523a611d80fd00c1239e23884a5084d237e100901a9177229c45d48b988ea01fa2acc345020115562ac84630aa9220623284690aa5211e06d84ba8feb1b8c1ed88468f031b8c3c0430585e60e5418247958e0a1b743c586550ed1070e03382f303851e4e041878d80861db63fa88db0fb91bf6187830b03291b162c485268a070094209c06f0fd623743ef804288031fcc30e885f06af220422c435180de074e24281cb8fe6217c44641c387b20d5a0dcc46b08c201941a881b903b6073c29381d30386072c2008137026a3852200ce1b02663cc20e5c06700ca072a0e1c1d311aa0d440dc81c303aa073c0ed893d124624d4200806b08261edc2698940882724bc49e846b00ce119c2ab89450a663ccc1a68e8a8803250c3c386c50a060d0c1ea841283a70d440dc81db039e075400a8407080201ac0e990a112820e7436580c2873b1b8437e41d383a60d44203806b08c206e40ed846b039e149c0e181d5073a15d40338065002a386c74480c1073e09944bb8107128d0e760338065002a255c4c981071bda03041cf826512f5074e1a881b9039e07543b641b986a2247c0dc81d303b2071c1ce88fb11f2019c03280150eda24240838ded01820e7c1d0476d802a1db20dcc91f037201ac3d089148edb0e3c060476780de1fb4022870191a21f82362d0a1128114be1a68908879b1b8438041cb9d0637b409f8e8883730d4420388d500ca247c484839d079a06e40e5837307eb0a2c48041cb91f6101c1ce846b00ce119c74181cb02f6247479987b70aad0f3648a891f08d6118429388f90a0a0dd479841cb880e0e7448a88d51212041c47c81cb21910e7646a890900ce074c0e388f911f60dd40838e8286a311b4233839d11e20f341a882ab07a20aa4109865e86a3024c23684670cca0d421e6c9a313720f3447d439d80ca026404980671cde))) (q (ReplayFast.packedGroup 6 0x1f5e30e87d706ad478e06186d706762bea8f0c7dd10da10ca8efc29920a6429a8ecd1d904a1477624b8426a3b7452402d51d9906e0d5a8ebc475162547560df81551c51474e234865ea2af04d403841bf9f1209b48d491571f1209b40df91a9804201ba8aec091081e07720dfcf890c3a06fa659c40f01220792481c025090211fc7c28f750a6210ca0dfc7ef11321fc445d8f89037e3e0c13691d51eea474c48186371966125c2868507025646642af8f84996716ac6598cb78b623e1a659c4490855240e7c487e9037e3e0c8ae91d51eea474c425841f0842001481a87f10faa208c1368cb3196e18cc391872b0d3221648d48da521f245f448183c9026a475a8d4c037089621ac7c386831e5e024402f821903f1240e7c487e9037e3e0c8ae91d3109640d41368069007e45f487c83c92352025c14a8902a35332dc659841f08421c8c395869910b2002c3f490310fe21f548d48f850376475e4cb8254a3ab06fc7c187e9083a212c8e9c4db09c6474674b91cf828246528aecf891f1619c4797866b1f0e09b48ae8a771b4a4736048823901f2113c031515d9f123e2c3358f870ce23cbc3368f8d00d247348ae8da4a39b3e2c8e5c7e9239340d48c051c7812208e417251c5854609428e1c7e900e1470633485550b9246c62558436a3531c9c8d8858b1f19455e0b581bf1f121fa481a91a922ad46fe271811aa357128435a51a982d640d487c8f83235604d474b861d235146ae0b5903521f218748d551bd881e0b928ddc4570a1546e60a09178a36f13d446551b5839201828d9c6c90bfa16742e351b18e421c9c7c6840f235f1dcc3e351ad8eea03de07b894ea35705ac8d08e972353024465a8cb9030606040bf8f85129e1374425841d1eea469e01b844b00bd468681884e323420462476c80111d9469626d84970a11468e81884e3023a4686005884aa33f173421a519d804a010a8cdc34b04a9466609a90471d2d465e74b91958152048a8aac3f922a9464e6d29191803a01b28c7c589220b13a483741d981f2016a0e3c471094a10b20dfcf89037e16347c686871e5e09b433f8f870b123e140ec81c7038207140b591050fee1fe488e887114ee369411c8063089a3dd48c2c4af1259441687c823905ca018c14b844d011200c47ba41bf9f124614882918503b205647c4826d14ee06fc6d2518583b205647c487e9206a46128c6c61d1095462e22488e6a30b05ac87c81bf22af432c797495f88fe257a0dfccb5197202448ab81bf07f2103c20491491f1a19fc7c3823900b5455e0489156a1f3369446cc025010507660ac8f89196a32e446c90f90b1a3e3433f866d0d0e3e1c7c58f2f04da29dc6d280910472452c8c480ff03b203dc8c25189812207748aa805aa30f09e453b50f9a1f2441679782790d0629dc7c390f71b4943e61368a7721f23692858c0f301f60c9246cc1591f121fa481a887d11b216347c6867f0cda3e1c7c585891f0a15748589104a30b0c9415282e4a2ef11fc22050b182f6139429b84ab095e3dd423f85d9088e008c04148d99f1223643388f8b0d0e3e3442f8f8502b21fa413687f10faa45dc85851838baa16a28bbd03522ed23667c4815911b244163b08e9691b3460c79787e911b243e6048910491b321b481a8cb5197236940128083010a05ec14b8f8509d2217c2408f8d0aa6236433f8f751f0e176425a89910cc61b1487c8522a3073cbc3f490351f1619b47c6840f03c602446d29181804a45fe1518084a2fb009404248d989d223628bdd035219545e605480c2a2ef05ec865517580de435e0008084a1970a6404350b19d2e13bc092834b214f187414c8252a1231c641ed8358a03b05ec0dd901b800e020a539c5d90885253e1178235064924b6018843291c700943f488e1a06a021246fc4710851237681a88db853240e246cc553095610ca468c025119f0a6404248cd8c5a42c2465c481129d232624090d6918f1b7c46f48bf84b61dfa456c4d314e51dae36f901a8ba71b7c2e945d18dbe1742378c6db0de11b7636e876a8ed31b743b44437883a10da218c41d086110d620e84348867107421948ab877e4072453c2f3219521ae23f892c90bf1204848485990d62162400c8d910011f5e42f87d6906f217c41b482590be2092406c85f10191ffe42f87fe909f2374427400d91ba003240fc8dd103d139e45584e6913f231c456489391c62322052c8e30149224647188e090ab238c42a485d914e2172447c8bf11211f4646887d090ff2344447487191a221c2425c8db10951f3646d87cc90fb236c44f4699919e1a6243dc8cd0d3121e6465869889cf224c273445990fa116243bc87b08b1213e43c8458909b21fc22c484b90ee1162183c84f060d212642683069003212c18347cf90920c1a052c801014900363e7800c8faf1f5c00647d38fa600323e8c7d100191f363e6800ca11b019c0c649518dc2254245cc06511711e561e58794a0f31b9485348478922211a156c6e3055941b6372908ca0cf1b8c83650658dc24192586c6e1161929ee3708a7aa03f1b94833412580ce0492090c0670241049e03381268253019c094477d8dc61df21afc2f306bd0d76179835c8f0b1b8c3c2412380ce048a03ec06500f901fe032807e80ef019403b46ff8dc21bfa37dc6e10df51be637086f88f071b8c3c145e58dca) (q (ReplayFast.packedGroup 6 0x38a45398f891eea436c3f49294a52f08a482552958256499e010806ca1b700c423b81bf1dce40d481c808324ce0a8c0b681751f163a5c7c286250902436a539c1bf1dce29cc7ba911302564a4e0968e9709de465405492918896129406180c701a60cec080520b81d64672889c44b241606fc773844b1b4a444c8c95197837e3b9c227912f1b4929ce539841d0c3a09b423891970fee06d442784db094a071c294928f8b56481a8cbc031231306fc7739267010605ac0b6919694e704ac01881bf1dce09b403887e9206a020c0b6814d1d2d158e23f8a72849b158c28341bf837e09348c4807d1e5e11ec9468da50442007c01280450fba40d40df824d231201f4797847b251a23446d2528d81162c4a937c62522dd01f623d808f050e01f217cc2f903e947e614c824ea31346248fc926ea4cb1b34932513b812244ea8fcd189089e47e2942c4af25094a2e0bd80868db3030436c80c286b71c4c1ad5189a3f203e471481bf231247e423984290b8a16ac7c3824d25160244031805d046a004457d80c0a5173cbc1388223209d4a262c68526a50f0ce457d52858b9a10c2941d11d00dd49e631486270d69486e06080c323f71b6457d51d182423a5a8ccc435052e17243315189a3f238a42258f7524f246247978f830062093414c90390fee1fe488e8871086612bc7c2825f233201c28c4d1d11c5249e47c191f908963dd40df84731f0e093401080f924363e2c312826523121fa444a8073026a3a5c03380a923f641440618f85092e108c2af863d25031c842835189837e18940488031049a32d465c903510da10cc21a84af0b923e1432f86630ef60a5c8c48088a43747e42258f750062173421a886f105e486c8e2518982d6462416781dca4ff20bc8e251d19f0e47e422592791f06119c23284631eea00c40df847324fe47ec2408f85095e157c2198873114a14dc0b5817b23a149fe71491f9089600847ba8031049a3e2c24185cd086a21bc88e921b00e6466609a919903063a5a93dc4af086549e68fc844b037e093465a8cb924f249ea93ec265238b187c8e2527b838e03e42528639002a030a93cd1f91eea00c4231927921a2120a93cc4631eea06fc2398f87049a32d465c84811f0a12bc2198873111e49ec93c8497085a14a407c85bd0b8a1cf406180ab0d6949ee7ba8f85095e06fc2398f87049a149c291874f0e92127437c8f8d09721bb42b48b82a4f315742c684d50dda3e3293bd12d0d6a18a423752758b82071a939c84f114149c6239846ea4a7187c42751f9a3f2494c937c1bf24db11cc2e08428a4d710d42f99132a4d318944af526789d213bc7c292451d2d499619e839ca4c702ac24a525b8532496c81c5261886a0fcc81c525f83ea0be406451f9a3f21124929525d84e2088488fca77223e255a92dc01d0fee447492cc25f00dd495e132806e8c7311cc2de85c5084644b4294863908dd495624b91fca4a73e1c7148da5003a009411480450fbe44746d2925184ca29da927c4f70d69493623b863d24971d3c896846ea4870f5c45351f9a3f238a291fd11f14ed47e60df8f751b4a00ac9218f8b0c4a099453b87e9206a21b481c8433052e12bc8fc923ea48b05ec04152439b4a472e13291cb14ed489646e87e8849b0554126502b8992142241ad11d00e5016e4a7805a849b38a441a9225025606fc1268f7524863cbc922902b1f15492623b92478e9218f2815c03708e6112c43584291f0e16ac0108223205601ca922c02100e640ec8245243906a4906048923b81f2484291cc8db245b1fdc88e8070849b06fc018841d1c5248940958021245a3e2c31281591f0601cc3f887e90faa40d4818886d0f9a050474b84e3109648e414b824d023605ec7c28481247948e6018824f021e022291ac7cd120548b630f82a3244a04ac010922c906b055441a522f811e48a61438a7c92071fa4039483592063694714801d244a04ac0df923900e63e2c3f487ed206a1c0441a50f9866648ba41ace290c4a009400e923508fe198c2ec88351f0d240e7ba923b1f1606fc3128da51c520074912812b00e61fc43f487ef104640d44368899207243e414b8473245218f43908903247f3694015923d8cc6172421a490390da06fc312812b08ce12047c2817b1d2e051c7c191fb1206142a91dcda51c5248940959239803a460481b8072a46f1f2c3e4870d0f0942961ed87190f09227e2df90a490f3227c43c5235852e45f2919c7af0eb548c622d84650c8148be4598848a45b01cc915d03b04a148a62d585c103f208a47c35227891212ea912c1552435488e3128640a443468444a521f89ba1422819c0ff206547f626e91fca43b1fcc036521b84ca38a290cc537114a21ca90bc6d10eb5485643687dca42711cc2e08640a423112c01b805c8aa3232c3b991d281bb1dcc2a840d981b2037400d520fa06a020a906c8090ff6020a905c0251b49482623a906aa40f1c8431b52058112480e8168250a40300948f551ff8bb210fa8f4c08b20d547562d585b1204211247c341bf837e38a423a8f8923aa475c03f808f011609647978da5004a47a28fec55f0a1141462409050a3f7136c26e846f23f312047c251f7852e02128fac42723e71b542e351f1892e10b28f7c469119547b683d8440a3d709cc8f4c29923ce1fdc04251e7905e479630e829904a1) (ReplayFast.packedGroup 6 0x207c41781f9238a08a47c58f8708fe11242ec9021084e10fc33185c32211042e01285cd07b204ac45c8259037e3b9c20e912f0fbe1f74417800d206a095404f88d90696042c0b591d0a6471144810503fa07e07e2990c01f23c14c7e3768b66a63b49e4320531b8b3a1ad298cc4f309e24bc298bc4f308dd0f662e6847507b14c56018808290ef21c443b531384320b82957c1bf1dce05b474b85cd029206fc773816b02ea465427a8f84903b064c18780d324350f662e68065037e3b9c65a8cb9103a3e140ba92af1b4a15ac98981490152465c7c1859109ba2a2c9888f75006e112c00d9021084e168436a84a10d6a13e409381eb07b20c7c0c95313837e3b9c40e8f85255e36942b581751d2e063427293111eea112c96e859115c14c460df8ee725db15ac0ba8031095e14dc45492e98ffe4a8a957c1bf21e63b9a8f1c0a923c64402879c0eb255d420630e884e903b1734032908121e63a5c054881d006e112c23e84430036408496bc59d041e07aa40ed081037e3b9c2e690f31d2e02a48cb8f830aee13d40a4919502d620747978cb519723dd401888db0ff21fec43890a9035a039406184a909424af47c592ed25d149b6227926ca3bb1dcc32f519791ce12940b192d7161d43ce0df8ee702da17340328cb5197243cc7ba8037089611f496e8443088240842138f830b3a12d436a849709c615dc35a850909e622542378617234143ce0df8ee702da00c404187f70ff21fec85088712152465c7c3844f11ce109c7c1849709c643ca8cbc5cd037e3b9c65a8cb9233e10cc7c5848122723e0c27185772596142289cc06511ce12940e384e902c6148c294863908de161c89c5081837e20742e6809b16262c3c0a48f831d2e06fc773816d1b4a0094840481d8b9a20740a480a909ea475c45c9195024e023412c828702d60d2c6d28f890c3a09543ea87fd11b120762e681bf1dce3a5c0b69197011a4bd453e8b0f1f1209647c184e30aee18749888f75083a20744258f87112a113c8ee8508a623112c908930fa0d2109a40ec5b1083a00c44258357109e2074406886f023210d42f9800303f1465e74b81bf1dce36940b69311232e3dd422488e7084e03ac7c1849709c615dc0d688970a11465e01281bf1dce05b446c87f90e024c3c473801f232d4c466d28025037e3b9c0b685cd196a32e4988847d26263e0c840c57701d620140d6800321014c4e03288e7094a071c27481630c7211bc294859f259d4c466d28025037e3b9c0b68f7511b21fe4380914d261f3e0c95f8003225d4c3629b84ab08814c2e23f90e4a6130a7404353078c3a098412853058c3a0942981c12721b6048a980c47902a22c4a97fc32b0de14bf61519038a5f70f6409352f985464bde82991c4a5eb0234143807aa5db113c97652e99eea00c42e684751f164ba4797829d20721fe443892ed24da19c47c452e98b9a0234974807aa5e713e427b92f18b7a171435a52ef89561dcc2ad52eda33e3e1a975d21f25461ffc44e52e984b24b9e15192e5a38a40b481c52e3898210ca970c16d11b14abe01292aea5bf083c2d281eaa5bb112c47352db894a071c06180c70dae03f457d52d989b6212a96bc05501854b5610c85ab209d4b4e0b59194a5a3037c25f423b846608ea967c6cf0b8d4b3609684e502de14dc45088a3100e21c408c800708654b2e26281aca593124425e521f8aca487a963c14d258b02a409352c3a32644ba8f0d12f005612bc8f052bb88de049c38d8358a3271f7c88e9190a2cf02ac25a849490b3216434c511382de38a62728118996f187c1284a73a4f211ba2e6ce290042464c65b8e29037e3b9c5398f83027601b43f78899222617347ba8037037e3b9c2bb8cb5197211cc21484270b8a125c8fe85091f0a136c271847d1d2e110403384b524f249c22e6d1130b9a49b47c35113837e3b9c7c1813b22ce444c7ba51678b9a459a95cd0910ab532de7148021196d2016271816d023220140d64cb7a5723dd48c9803714e63e0c0df8ee70aee38a409d8f89222601b43f790a9258602a495d816b035a039402e80610132086413f8239196e413a95dcf83037e3b9c2bb813b22264aec2c88f8502ea2b8295dc4f525754b0e3f7889921521fa48188a731f0606fc77385771c5204ec74b816909c605b408c8509035a027c24b80e50185464e5398f83037e3b9c714813b1b4a464c960c01d2223009488852b99f1238a401092b8a57f138c0b6920d02314ae671481bf1dce29cc7c1813b00624a840368e970fd240d404192a302d63e1427a80a9025238a40df8ee714e63e0c09d92b8904f1f6c413822ca57b438482852bb82524ae61a5903b8c3a09b412a903b00e1173601881bf1dce3e0c09d92a100da3a5c3f4903510da020c9518433086a05ac7c284ab0b9a13d47c58481256f156c2a992b58ee6165a959d02d010d4ac60b58082a55f05d42b592ada5464aae0d692a9a1521fea953c7dd206a4a8a8bcc14d22f14a9601d8324a54705d404152a1806205b4096929f81064a4e81b806c94e7239c714929314e54a7623b874f094e14a294dc62520a3019c8285293a53606fc773929322254a6e0959112a53314a409390db87b2229a539d0db1eea38a45398f89231300c423b8cb5197212940e391890b7a17143fc912d10e214a4219873d09564a5693186b4a1b7)))) (q (q (ReplayFast.packedGroup 6 0x2dd29f4c2bb03fe40f29f3c03101114f96234845d0c794bfe35e92fea7c711a423193e18dca1b8c32f53df803e4f760128044a7b700e422153d988d60c5c5c1c03d126d1ede23484630f6e197a5c0c6030dfd2dfe94581bba05e06ea53aca75115a2df65be84c9098a2e025becb7f099e2e0a456c4d1115a132c5be53d78bfe41b29ead14900c14f4e3f4806ea7a3221445e53cf82d6154a9e6c7e9229d4f2e80d8118a793418428453c7910a4f0a9e2c4dd109d14ae01884348a4b149422e852aa78715cc24253c1825a09e403853a1a23a40d49d0806ca77f06ec001806ca77b017402f820720854eee44a850aa7731d9429c4345868a090a9dbc40305c54ed60c38185129d4ece27a81830aa54ec6819805aa75f142c406889ca75b12bc96643f981f20fe4201840924364524053805aa75711ec58953a9910612129d3c0fd274b0c0406053a384da0d4202dc09100b54e860008082a73f187412a52f5805610ca53dc62f051d191e23d92f48c1b183453d463f8c7e117c32350678e1a1504833539d89ea0492106c01b126e0834192470f8e1e1c44237539b87961da29ccc29b04a54e5e22680370ac54e56238846ea72711e40ae8522a0e71824839842aa7231f243e386c714f54e3e38489968e0b1c143b4538d8c4a190a9c5c70d0f014e260bd84e52212020a9c3c4e9090211ba9c2c021229d4e0e000806ca70309fc9bfc5b1209d409e3b99026a6fb118c3344f2f82763cbc45e478587c21e12422c6170e42190a415c82b10894bee97d9194a6e311a43205333828e13bc291519b88d2148a183c10b08a20c1c9b88da3083a16048cd8d55090a220c81a803126664a8c0418da902d605b48238d6aa12f1bc484b83eea6af161c06e519b890a221488e93571ad6466c6d3813b24cd4dee2509278a33702a40e3814d0b82466c6d6537982c601fa9bbc12b0a154dd69958484a6e712a48d54c81850e1704640537182160c1c9b7c581003e4db6242935f110d4dae04d91d6a6d313d49b3c14923294d962c08bad22194d8e9ae9361839622f29afc70124154d7600e935b827601b29a6c581090a221c00f8701225d483e00e933ea27316048978bada6221212183cbad060e36449948d7ea233057403e4c8180fe10b428f864698fb13bc0934307975a11441838f2d26523b92183c10b00560c1c0858c7d090a2214441882f206a21b42198435095612bc2e48eeb190202140418297054605ac77884810cce198c3b98597110132066238c4b02c644e445c848104b247147784c7d8aba15cc2b38ee91dd6058c2529118860f00ac20e85e9265231f463f8c831902483c2428883110e40d44368701010a020c2198435053e0a8415180cf095e3ce4799848122723cc418380ef003e010a183c30710922044459817d0ba2138c310884aa41f15742b985671e62441479940dd89020372868d20f0fb92eb6085845121a235546d18d7f083a4d345d58bad090a221488e93571ad60504054919b1b5a170421684a909424c749acc2592351466e417861d04da213c26d919b024d4d5e85093551b5a17040e3842d1b4e125c09a84e30a114d56417911d0c3a09b44278071021a09529a6c55d0ae6159c6d391051b51434608590d11c4e3b9400e934d26a312149a7c885223a495a9a6c55d0ae6159c7bb91051ef14346015810b08a24d34701934f090a1074441886d086612bc71690d110964d4430e84971c62170421650d189b643446f793538282060c8ca5351910a4284441841d1096185c30e8e310b8218f40e387210a0e38aa868c4db09c64344715534f8aba15cc2b38e2b220a38b29a6c10b2697007499b9256a6931b84307523584ca48d29a3c7d10fd94d162e09222a6871d242c6852708d218f29a0c16b10bd4cfe0379337a23a4cdc4428484a67b148499dc6290c4e128c99cc49d0d694cde01587e90fda21b43808043099210ca99ac40f05cd4cce0b181491b4e35ac45e816d241e220a998c57b265f05b4996d32709094cae3ff888ca653023c8355327910640d446c532582da020a45ec57b0909209641288bca6231f9c4465307814a1f3a957c7730aa949ae24a92f0a3bf099482751d58e9214828c4c7df0fba207c43681f90bd610d27c1c7f10fd2208c43684350be617ac0fc4ee7803a4a0c7734f7590e2221a797c1cb00d93b9e01587df10de49aa74bc7e10a1d36960e5806e9973138c4274cb5a06a20e25a4c5a10b3a006c222844308fa211a2e6c5870a4d0f662ed8324837f11f4221410b821636947ba80370b9a0f640958065037e3b9c65a8cb908ea475c22588e72042109c0468f830daa1284797857702620a6474b80a9003616840f586b50632083427c92bb169211f42c84f8ba06a4c527c2c01100c13dd67c28f749f1313d40c94f858062042c6d285cd255e475404680831e5e1fdc12d8299105e481498391c508ae185c7c48f8b08f646240858da507b217340df8ee7232e4c447c18f850262414474b518987b204ac0df8ee701523a5c09891891f0547562e683d90256475a853c261004a429c14c87d50ffa02028e8c26123bd042e2e684750215443e3128664a2131ffc1ab410b837e00fc2e683d90256475c085809a9f0f1b5c57d410b837e3b9c012801f221e17341ec812b11720a1c7c491d70c3a007c0858f7523aa0b3412c8cb51972) (q (ReplayFast.packedGroup 6 0x1e1c48c80650a6626c43b489bf06d2215414883a913160c9ca64c6c105fd215615982d707de0cb44b74769875e1474a72453387c61c24032855d0f8e0ebc149432f92321e1c4e086dd11de1f64475885507c60cbc49f81d113621f1c1d78532865f065c1df8367065d1c263c3891908da1184033863d0c821d2c83e8749132a537c4de94db0f5e1eec4ce89c113620efca7281970a6624fc1b386dd11d623bc42a87d9065f4e3c1f88107065e25640de892a8dbb1c241df94c90ed2261432482cd055514ce0cb806720fa265438483bf123207240db892b12b20cbc29986dd11de1f64a6c83f0a9bf019c23684610c7a1d2c83e89950e9219043c3891929c62674a7294e7127e07440e494dea9cf53940cb83bf06620d9c1f8886510c2210c46b885329ce265c34b82ff0de2262c2fd949d12dd539e48c810712b207140de94dea9cb019c0328169127e0d9c89054e388da118431e86411232019416c87bf013226c448c81d529b953860ed81d529bf26c4a6ec4d312551b4e3698afaa9b71ef41a186baa9b30d8c4c594a5137a0d8c1b3898b127e02e405f94d7925613444d654d39252534aa6ac37b132a52ec4df54d381a60402a68c24712f91cd631a87a30e69380e0328e0304da3bba1e6c86510c2210c414880305fe08b4a5786bd0bd21e1c1e689bca99f099403294cd84ce383a1eec06707b9133626689bca997057ca5954c98caa1e64384939aa98f210c17f54c580ce01946a7834d1aa952460339490a9871c1c4cb4af980ca2be4147897ca98305ec7cf54bf87ae199202dc185030e016aa5ec5f30ba552ee033839b20f952e64bb82cd121152de098944ea96b23bc04c87d905660fbaa24c52d295d4ace95991c4a68f4d1c03750cd89c651248668070a9671d3429354b1802a254aa57c7090db952b60338065075a14740b45193803a00948c98044a9570a5c16f54a98d9a527aa53c1b703a2155aa4fc33d0dfd0336066949ea94b0cf43668afaa9470eac29454a182660d34039838d10b61fbaa4fc0cb01055276236846100ca0ce41498afb0dae1b4c31e549b852e0b92a4cc7490521525e1c788d4a92b11b423094938e96190aa48c3d720e9523e3aa8642a91b097c14c8087020e093aa45c009010948e612f9238a9131b2c58554878eee061c2ab54858062520e1f9919ea8c3518429b48a98ffe22a2a40d3cf110551fe0b1921aa2f745ec441547d827601c2a3dc131110a201ca2e547984ea04fc038547780424962468c8830ea740d446840298ea61ad2013c027005151d60a48b128103010415d8080a2630f9c09e9130a733187c9cc5473910651c681a92fca8df00c48cf51a3869a187c8d147e18fc2142aa36c14d232900b60168171010551ae2b98a3aa8d305ac07281e0a8cf21d43ff92fca52f007c94b54658eca2e22a31c0370885518645487ff0105517e0b580e503b95176271816d0235516e0109256a2ff1f7481a917ea09700ac8259215233d5166203945782ae079a4adc40312b551560c081dc88a7114c005845528a20d3440587d504a9514e0ad828300ed51461a681370239513e0b681af102640d404340ad815a05fc091544d827a437aa25c0a701ea0312a24c1350231511e8308070a88b0a8c3c6537188ba4dc2a21c2ed078e2142a20c17521a14db62c0936ca87f189423b9387222a11ba8ccc031206a21b48cc8084a87b1874135834d287721343ea939ea5d3461401892e910e950e601584af243210caa1bc4e302620462a1ac13d0aca137489a5433827201caa18c57f090950be2278428a61b137443e90350aca4a8c0ba802326194f3e4369035006224b404184ab279d50b60158434a85708840225429a25a1482961c13b25854876285921d1139509e0588494a84b4334036542387fe0b7aa10c74b0c7d4756274858723a94f269e48070a83f0afc0d752a5803a504201cc0392549507623a8426a83740743f4541982664072014c0290fb5505e88e935f84f601c26d2c48504b23692444c8890909205e9af8816a3ff11fc8ff541586360c2c080541381ca50460128bad975a010a209c025003a104aa07c82d049d503616c8416a817160424254098ade1212a03c47108595016255892ca80719f480c404980921fb2a00c17b11b14ffe13d806ea7fb11c421253fb82ca032254fc5170da21d5a54ec47902ce01fa0dfc4bd037e12ea05bc0b700350e0e34486851e750df625d8a7486e30df41c1837116952a6e54e8b2115360d8c54f4b21953a0d9c1b68b20a1a300948688044963f09b41348fa0870f159c242437585e20e1c9fd8b2706ea2a6a54eca9d163e0de459453fb870e0dbc1b68aa4870f0bcc1788b2d163e0e1c54e53f197ae05ec60253ef85e60bc49f85123a24629be9f78a6ea247448c136826b1c29448e5388e208e8b1d148914b3582be0eda06ac0d5166a2c9c1b18b2c81ab0354594836f164103561b4837b163d034606a80d100354fe60ac84a5018d1e36012878d01094fde17882f7018d4fd60af93f38e9a14929f8c15f080e1d341da53ef84f229c280ed031206a40725bfc5b9225920d69458b7f0fee000c41a53ed81b6006a9f5c46908c62dd62ea866296e717742234a7184e209ec79b4a6f84e609bc7184a6d8e8a1b5429244c794da2dcc53784c714e12dce26584c916f129b65b98a6d09a6) (ReplayFast.packedGroup 6 0x6a40dc896f05b60b44302899d130a26ec33187a30ca640620dcc0f1004e49944ba41a981e2009c93289c3036d068e078846d08c219040d189bd03522674078897d004e24640dc9497132a53843dc87688373068c4de81a9133a009c48c81b9130a53843dc41b980ca03c44be91230352267448c81b9074e23c400a81d5018106e60d4899d15f203c44be82b512de0cfc4c5806522460d840d189bd004e246403381b907260f3c1af84190e06076c1d641b981e225f41238994834706a44ce80f112fa009c48c806529b60d0c93281b9073a1a7489181a300ce1ee41e881cf06be0ee20d4c0f112fa0b1457c40f18352019414780f108da118431e40f181e2267416789bd066206a4013891900ca52ec4ca82b705160eac4c587a90d7a01ac15f8985040e42d415485e907be1bc44e088d310061b72167c1a9004e005493282cf05a625441d780c085a706a4236846100ca1f02167c065051503c60d4802708da118403282d301e226f4a6d8343073a1b2c167863d05210b3e00a83a3018d03c6169898b01e206a448c82cf074a0e441d189bf132a1c1c1d681db11e10eb649f89bf0d7a0cac4d8879f0a0a0cbe39994c711c90b3e01382cf12310b4e013891924ca0e7c4de82cfa9c25032078c1a9004e24641b082cf133a503407888d503b6075449f8995136224ac1b6898b24ca1cc2167c3610352009c167898b24ca52744de82b7856e25ba167c36329a90ade16387a900d506a6013891905b226740d489bf2976265415b836306ce262c49f9265017202fca6b89bc856f246416c899d059a261416b896f065a0acc16782b7137a17ec3d482d30c5e210215bc2cf035226fc48c82d9133a0b5c4b7832d059a2614159802700ca1b1c37c85e9052618bc1698799056e2702169c3c107de219c15188c50d250b3e0d489bf12320b644ce82cd130a0f0416b896f0566009c00a83ab075e262c16089bd12a20302160c32d0bf61af43d49096856f009c23684670d8e1aec37c830b055a198c30189a68353246416c899d059a26141e082d712de0cb415980270f4606a41f788651086235ca6e89bd24ca1a520d4c46d08c21c8431e83611081009e48c80650f0e1c240138995134627040d494bb137e536416c82cd133a26141e2879511de1f6442a83610525070e70a826d1e6d06a60138995035223544ce897d2922261415b806720fa26fc1bf81c30786268c4e087870582262c19383ef10c2200c3ca42c1804e265403381a906ba1a7483a830b15f506a64be8027132a268c4e087090f0e24641b081a9056610144ce83c5058242b44df82cf12de0cb41f7886110061c1432482d307ae0ac4328821313750b4e16089190e1206a4202897d05be0b3e0138995215a26fc4d189c10e122464236806508ce0b4433289850c6a19541328e688583009c4ca89a31382246438481a9080a26741e282b306c21e1c4c5832707de21944308843100606dc16889850caa4e6c34b82fe836f25d44b741a992fa019457c81a912de0b044ce8407013106a64be8af9058a267416781a385722612013c027133a1c2448c806503460b6414741a3804e2674384891900ca25f40d181a9080a02620d4c97d00ca448ca6882d31309068e032840f080e448a013c34b0e122464033806507c6009c4be8365036e068c0d4892b065e07440e2893f0762256408382651bdd0cbe4c5832712fa0d941df878700ca0eb40cf8959296a1ed20d4c1a3004e06dc48c806503ae25d44b780530129068e013897d06ca06dc4d881a3077e262c1938787032e0fc4432884305fe1adc35e8975137a25bc30689a6834706dc4c5802712fa1c243c383ad034606a44ac832f12550eb6a67897c865f0c9c1b283bf1232019c84689290a5a0f74a6980d3130a00fc029818b056e25bc1f088ab03fe0f344e041b7804e25f41b283bf07c60d2c38487871232019c197896f065a0b041f7886110c6214c40188910a6626c41d68959036e423429694af138221a41f089af031613243d2892a836f0bc42368017037a06dc49584d3099e13244de89a7135a26bc370833d0d9a52945c08489076e16a44a443ad93620d941df83e30d7e133449f81c9075a24aca52873189a626f2266c16b136204ac08381e1271e265c4e08707017a26fc4d687af09991afe4d881a306ca019c0328e03075a24fc0838deb04fe39f21d6c9b106ca1e1c1d689bf0e0e1afc3e9453386ca0efc3c385330f6a2564083893f03a252b44df87070c6a1cd4398849b0fa702fc4d647b5838a26e48469449138114ce9c78533132d0cbe013832f12fa246486782d10ed3091c4c2453393821c1c3d889be865f246402b89a6804f1c24032829312321c2419787690a66218442983bf10ca210c46b88eb137e1c1c4cb886311220bb43c394d905660b5c166896f130a0cb40ff94dd137a1ed44d886bf135a1b2c01385e9293e1a56a64898a804f20a4421825911e608b400f94df0d2a1b04400802703f6028441187d2a9bf1ccc282893f07520bfc4c554dd8d7217ec37854d980ca0a3a475c78700ca1ebc4de88410756262c97f85fb12de0b5c147484180ca0a4a3b4c36906c60d9c4df898b127e1ec43d780b9136253744de4533877e1e1c0328855051d0cbe1df8787123201944e086dd11d623bc42087d9065e14cc49f836710aa0262299c3bf0e12))) (q (ReplayFast.packedGroup 6 0xa1c6a3801f273e1a044188d3f10421f440fd841d0b5633b4224902088ab096453b801d04b20bbc17687f10fd21f543e6845504a90e360a6876081e32394650838d1826096401080f111ca32844798d4710b6348c23b838d1826008412c82eb104607ec2d5891911e233b248cc44b085123ce4728ca1071a304c010885b1a46096417588f30fe2208c0fd85ab0b6234fc238942e91e72394650838d26b2304a42dc8e519420e346098b9705d2216c095813f027604d46658c73187a024420180f9015207749d388d502fe253c8ed485b91ca32841c68c1304b20bb4175802100e61fc488e88230faa217444281f50432216c6a3828519960e2412783e3052e0b940488d0d117a31ca42dc7d504b20bb49cf438d84b20bb41758647050602346a38ccb273e20cc42d8b0f23ae348c095872f071923c6018841d05de4d1a477c4ed25e1239612c88e50faa1fc4477800111e2496460948f185d60a6412c88e50faa1ff481c8ced11de008c0128bcf010e05ac0008831104207d410c82231a7e113402f808b18e605b40ba8c3d26d234e2477c25911ca23ae3ea87fd119d239617691f891af13bc0a9852891ab05141a98181024103de46a805d01ee017a46ac035006640cc4a78062918b0a2403d484182c22c4a3dcc56b095e14da306c16b052e0222301c031290641621c1c3831f190e4e227904487070e4c6d886031e760e0c34787b91f51180e1c98db10c1a3bcc6688ccf0122180c7d2926d089e08e47d4913b00be19bc07f8fab22964522301c603110a121443787f70c1a3bcc1c98db10cea1a047d58fa9248218947c08031207224b42958083052e1724298866309023e7a056c0ad06491ee69368fa48c074474301945b1c6918363068f9710821ee444248418c1a22f47cb47b98c0638d409d8659a23a499a306c3931b6216042428883206a21b496e8f81006246140418f9f02d605b4274946d1d45180e7c687b90c062c3c7cb46038c1a22144208197110621b485087b90cb2180c75183931b6213f409884e30af6142424b8475089e112c2168f810b2e419452084c312591836242940b0c1a15cc7cb47b987261ee46d84659872636c432c87b98216022c7798581090a180c75183931b62022c779816d011a45ec79d46598cb23bcc085858114762c3c2cb460382920e4c6d8810b0c063e5c23c84ef162601fc04682591e7623147d583831f521ee43fb8299105e093c1a592c4918b0e4c6d884791626023479d88918cfa042a444c47d08dd1ee6032926f0f71180e1c98db10c063bcc4448fa90c8e0adc79d825905324f44417824f069622f44419035010e05ac0ba939d1f3d22261c98db1070602348eb4867a27a10ca432c02522a502d605a801a8a23144423748638ac21212430c0252545215626e850a90a70094421d2a722191bc623c8163015213bc94c936687271bc41c9460d9de6057430648418cb23bca414c7170cbd200e15189f28fb341540fc47d38d961be23dcc8db1f010fbe8cc87dc87270fbc7d48e35003a453c08583ef1f521f4c7c0911d110a1ee4242857307251f4e71a801d02164cfc1f7826d1f511ee622487b88f830a5c98947b98d023e923d7c22927010f3620e83cc8f2b15243c0473588920c1a1f7c10b0f2a3e5c39a83ef1f0200ac2b98485110a220c88e886d24f63e7c3d78ef30f6b007c88647af8cb238d48c881351d461e9627a93528f3f11cc21647958e6a0fbc7c081c70b824a5c7d2473587de3e043ee90350e6a4bf47d547698e02221c9e1473582161c04443873527863e5a39ac3ef1f0200ac08587dd0e6a3bcc436876924f63e7a3b4c4e90b1212049e747358e02221ca054733a42e18f2398c02b24f51b3601587e910da49ea34ac4dd0a190fbe34a8f9702161b3423e8f9f0ac21214366802508fa3e7c2318883206a0fbc04192a31d4605ac8e78ef28e131424382c89911111b363668e350de31964779801f26da042a366c6951f2e042c366857308e63344667801d0de21284254927908de074c037919104b204d475184f90eb64bc432246f1803a11cc21384491f4a08a492886dd8fda1c049ee46cd821601940338e351d461afe09a86b7a3221a5e88e93c68d2b12940e386971f4a08a434a847319a2333c2e285bd25e244b439e85290256042c35b8065232638d234acf8d093a1a5c34a8fa48d6f49bc33a8faa8d2f11242e093fc8d2b0094275849d08e608a400f80450fba40d404282970cea3eac312926f08fe198c00a84950872109a333c44b084d198699388bc8cb30554301460d9de6180e7c684d31e760e0c7d4847b251a36c4299c221004a007c1ef44d3811e475a266c1750aca1374a3043f1815204a21f7d4c101050f7e02283dd8fba40d446743d7891212e21e6c4dd10950f163f88823078707e41d6c5ab038d0e4e4738f96867f09c4039433582ea4ab2198c17525650b4e1cd9242859f199c2328660856f11ec03f42b5815204820eac7830fea0f541db41b98cb2197423741b780ce01940d4d10b2241068e19a86f081e31fc4037402781e225f4013846d08c201940d1864104ca099c73541a381e211b42308641034626f401387a90f3a1e9c3c8899d137e26c44e090670e1a26bc54f84c31359068e078802724ca068c4df86bb068e06da0d1c46108da03c432081a312fa009c48c84670c6a) (q (ReplayFast.packedGroup 6 0x21b497a5541827e04cc758553f89f611baa9ec721076554ee2ec91ff27b6197c3d584bb0d561e02a9cc16b27392f2601b8444978f2f245e38324aa6f00e425b84468f2700943c955358dc60b3aa99c4dd0a0d526e53b911d293545060ac9140a27703e489d553182161a141c1552f85c2100c149552d8dc21b8c3e4552b84da29daa92d52503cd548ea918524aa530d2c0905527a3421fa2a92c0d303c5548ea4487caaa4300dc861456388fe17642b193db2a2208c2a8fc86d230948ae915806eaa3b01bc3f887d52609546e3fc951990e24612a8bc8a721221f1aa8ac78503c1544e09a91928ac711fc2ec85630c264f6c01d86f7064a54461538775059d543e14982deaa1b05ac0f0550b869a04cca078902a93700943ef87f712ae45f410c949aaa1313bc0a9852690cf00ac43351d1829a4742a83c29704a153a6a7484baa897145c1da52cb89721a7c24493792896055c57d404984420124a3b44c189824b2aa82c12d035921562b28854aa070d34a075501851e283aa7fc133025a3bba9f9c16527e504960a38124a9fb101c0a281e0a9f705642925425857a2812889c12d284a444aa7cc4ef0251444e0969112a9ef193429a54f5825a3ab2a79c28f141553c69f189b49193162427488c8a9df19c47ee54ed869a4e62a75d0e1262d53a624480c2a9cf12ac2ad54e58cfa3672a71c67d201d538633e9002a9bf1a047b054dd9eea49eaa6cc6811eb1535e4428862847708ec8198062a6ef1cbc9bb54d58e5e04dc28542ad8f660ab2a69c74d0f9553461a5913ca99f21b4398470b87d23c32273c70b09cd531e3388dc8a9830f543c154bd8cde3d9243dc66f1eb9139e273887aa97719bc6cf54b589ba4202a57c77326920b3aa56c297059d528e3408edc8e371c6c1ae54a182de139429c549f8bc2111a79dc12f069a3ceaa4ec5731e25525e0b18522848b211c06380c306760912a4ac28d135d523e1a6812f1569521e2b08d868b9b13a42e65483919a1ad2a36c7790e3d4b1623c81630a5122be0a492c48bdf224c45785eea8c31a0c3388feaa8bb1d8c33454558ce23932a29d39728a31a0c72454498cde3b82a19c2f705e203129fec57b1ead4fd6272943ca7d3000ca1b53d98cfa3c9a9e8c16705194ebe7b493a58cea3dba9c7c16100ed4de607a80a701850c0607e830127f54d669488e20a6a70e346fd5349852e4d0a9a3c14b024d4d0e30e826704a14c9e3408e1f272e4a9a989c6810cde3daa963c4e328794afe34086851ed94ace33e868f20294ab62b7893487b3113447483d908854a9e3378e22a5331a0470f5277a4ee4a4633e8e68a4ef1a249cb924f8d1e398a91ac12f21bd47e6139861d23cf1f5441181f9057a09428f1c4e323c5209630e81f9104a18da378d101029211e427789af29461bc28f1c1310a1147462778528a36f053c14651a982de139429b51a381520524061412589de04921f8c4f507e145ee1e98410a2ab052415a5153827a1594a1a889721bd44f627792c68afb15f4891c3eb035d442e09482f7016249e274cc06922163a62890c139027e3c0a886c3f102d1441627181350a15433e6df856d1b6d433620183baa16f11742348642a16b3bc409f8f14a15b138c26e8d72a12f19d433c9000a0cf15842bc8ddca08b100c2078382a05f0a144c24fab9e5615b478e4fa98dca111a7d2c47724ed3e7e09d921e9f2f11dc31e84690a41269e22d89a69f1b137430f884a9f03138c26e8eb29e7713940b7811a9de70bc417983b89d470bdc17981269c6b16ac31e4e0389f2493a6f7c45d08d219126d8c3b3028a0d7a6a3c6e5269134fe58882de9a7311dc3aa815f0d89239604888e481ef024407b4d2384d25282686c13723452d2619693e88d4b1a945a44ced804248d2668c131257d20160988804999f4a444734ccb84c2479a0ead09f03a90b0616382c099030a8c9594b21826a43321b8c371164130f623b9342979f478c4d64b97806247422a8c4810aa1080610094bc9703138ca284b738262517257cc58b290d2a7e00e943293870a0485b48ad81ca22b24e0c31527b126fe23d8c80814b0bbc05248c588f623124dec08f28a526ee1429494937311fc5b949b18b1a4fd2463c183236d17be2f788c6935f11e49bc49ad88ea10b2423c6e7108d269e2328642933b1fa492b49958eaa11dc14286429317187c12a49858eaa18fa4bed02f023d25d623b948e92df024420182e686630a8c198495989de051c29342af87a20aba49fc885281524ae3aa88d69253137429b46558caa14e2479c49710b523c605490c301f20504048806101820ce411f48e5a18603e40a080f722aa515242dc0f923711eae3d5865e81e303c4686480b8b3a18044aa4455a1624e921c4c4e905d7162429140f185d603c41328c1285d703c460982eb223a46a2175c885090a15742b985810ace348c63991051a7103c6078845519420bac15b8d470d123432175c45519420bb4175812b02aa05840a4816318e6332c61e8d2307ce5174405885d04ba0e2222acd0d01e211540128bcf0c8e02346a3807b00ee11e4691812b05da05540b0814918e6332c61e857b0e5e138c9d7945c904315ec284445581e2115445c4761910622f222ac2ef025605540b1814918e6348c95f8c3c81e30bbc17682eb04b2239465080f1179e009468684551826) (ReplayFast.packedGroup 6 0x63c65583130612106417889c794360bc43508309073a1ea4511418f831e026c4e3418f96b2271c0c78b5b192a3104189831705e2064c0ba8adca757507404c4b5b80aa50ca0c7cb59192a271c1b38c4101260c4c18b82f1092e4eac6488b5b184a063c0b78a1f15b94eae6209499025604c49d58c24a9333254620809305ea0bdc975802300354eae189831705e60bdc0c9812096b714645584b59938e0d9c620809305e20bdc2c38c91013624dc0258099117a221444180c1100e40d40a4901b1849287e0268936938f310404989c7143e24da4e3cc4106120c5c1788ba7020203ac4e34a1f8d420c24359831705e200dc25e8a1f143a013c22789c70dfe132c511436798820d9c5ac8b5b0b020c4c184841117ca31049d583a32c3d4eae4ef813b025a32445588c2496b731045ac8be506ce2d6c63f93ab293232442bd813b13be587452183af2c3f0994507561d85e2288419382f3145658743d188aaac3b1b04845549998820d9c5ad8c7f05e60bc42c094990e4205941da549994861d343aa8cab0d0a32729d5c581145d2d6e6208b5906ce0bcc178836116b6289c50d8a2f06d60dbc2c2857b141228d4655949919212d6e62083670b020bcc1788a2b06c628825acc36718821ab4350831306120bcc5ac841118fe2c3c648857b06f61d7c9d5814921ea30925acc367164b05848eb436798820d9c04c8b25169b0c2418b82f105ee058408080c096570a2415b4b2581260bc417b81610182012c49b4ab189de3a8a1b3cc410b020d9a1bdc2f305e22ac41bd8b6106c62d621bdc2f305e20da41bd8b4c95630bcc1788b5316b60dbc5b4436798fe0c4c184841105e60bc41b38b5316b60db41b58abd2c3a2cba1b3c2f305e20d9c5a6837906ee2adcb0e8b2a86cf0bc41b1836706ca2c94558961d80ea0262b0dcba70cfa2f42b0cc0c30676031ab0bc0c929520df2903c5ab240e14829a3c81303590d560548355268d578609e95e0ac2b00249e256138cde362ab08d0610a1d583e3378e0eac1b19d46e7560b8cde3582b04c6751abd2dfe2df8b7e8d33214417e8698ac0f19bc72a55fd84c6094265bc01f04c644bc3ef87dd105e21b4afe8cb6ac0b02ac0634ef382ca1d547799602ab1311cc2e0842d09425622b01c47302ca1d5447384a5038e18e4b00c4630a5157fe239915eabfb194ca1655fb8ec61f0aafcc66f2bef19d46ef55f58e42143a89cc01d227157ce3a48f96abe3098c6aa55ef8432183aa69c40529a556a623b95a891df13ac47755eda25a11c42c385210f8e12743b886b4abd70d2c09455e98b8210924c2c2850b822612af2c2632bc9412e00f904aabcf02a49a355e5869a262a825c229209521de20e84dd10ee1cc2af1c40505c945c600f9170abc31cbc2875171a2e244baaefc6811f99577633a8e0c91db0f9447655db8d023f42aecc0212baf4d3c1c355d58292475aae9c0212ba34d3ca0555cf8b5607e2ae6d11d110a50223b2c463025114ee3b28569095e14eaae5c66f0cea3f2aae4cd0d1105571e099935eab8b19d477d55c38c9610c259dc5ab08591aae355875895df2c9457781f11675570606b84bea71f0a0c9c755abab563c82acdce4b0cd639228d4c4af02de46a4272812f1142228c40388712b360462adfc26b2a9556f68938116ab772f645eb8324ab73098c71355b784c62faaadac57b0ac2382aad9c68b1cd956c628c80c4933f1a7c4cf55af881e16340f355ad8e92269aab0c2852ac156ae33a8f26ab531d54a8447418736049a014c7410051333637286e3059e3332ad3c49f0156030a855d0ab027604b46b8411b8236115c12a55a58bd614aaad1d5a3026604fc76055a39d3e04d47c9529d80de1fa48189035253953fea7f8e9f027239f2ad0cf89024d0ea61d480c4a86f1a2c1c1435383020d4c092501b82da406ca1b559fab3e04e409f8f12ab3f3bbc09d8f92ab3b21c44184b2383e22c8aacdc00724f508361068211064956663a4858d1f2d56461869590ab1b4f7414b82192b19565e134810aab2b55348c2425386960a8c1295593826a4072ac8c30b0561563e012917d010607fc1e487daab1b0b7c0ed82e0a53b0d340b6901b022d4a5623b929d0a521cf494a558ba6f2031c17b8324ab130a1431f875126390bae274815905d5561e1a583f0ab0b055c20181e6ab070a14a10558188d214a28a0c09122815436242950d01054446888806caaff02a4abec141018155eeab78fa2aaf305b4a1b5577825a24fc0365575872e031aab9c44d088155c639b86b4aadf19e41c1550d8aba54323e0d3dd0f8245f2ab6d0b103c142ae8558d84aad740d44419430a77305ac7c54b1589ca05ec9dc4b03962a1e64581556982ea4c52a56c5c92959559e8168252aacb12048cc555b854a556a415c14b23290fde1fb914885ff1b943708612845b0ca417f882b0459558e14b9548aac31014173555f871a55760b59314aab70a9c1925559a072194c29554e782d6539aaabc22903f147462578f1ea1b70e3489e90db23a1555610c9192aaa71f9c8ce555180de24fe88e893e834301bc88e88850fd240d428188d903421212aa7c34b273d553643687e8a12b4254036554b869a4e7aaa4c40505bd06664428883110e447481a8701232223640cc919caa8f16046c655458a3e1d7a8e3c40f238d54bea9791c6aa87))))) (q (q (q (ReplayFast.packedGroup 6 0x19c5ff857b26ea3e22086c10d05622ffc1dcd0690ec10ac618983170206062c1dc806502da1ab435082f505e60bc417b892f011a23f44f489e70036008c04187f7128e4e3c3af82b11975251e850857b0262138c42786310a1524be0b6892f177e15ec09884e320d2204c44a81ad0a120394531492f82da2364353d0350cc3220ca05441982da23643fb90a1004a15ec09884e319a2142c0058631109d0ee60b68d1f077202349988bca87731ab435082f305e227a44f3938f19921d7c158c36f13dd0436532810c84930234587410d86260c5c081818b02da0bcc608810d17d609241a6809513d1043618983170206062c0b682f302ca0ac41dc8095173223f44f488d9021a0ef684087f687730c5418983090d4e0bc4252958a8563059418983170206062c0b6892f139e025450f8a86848f069c0c78313062e0bcc17884190cc2040c0c5908b02da0ac41238249050a1d541dc83b302560f8c2028c1b0b0a513c0d7829710260ef481a8f8884932fac1a68ade848f05b408182f317fe15ec09884e32226091c124834d17d60a144a38ad684932b54541828502d1091e271816d05e656dc1238b73129a20243fd84590492021a123c25909c604c40b682f305e2092c12391a1289e22541f1953d0a15444e17988fd11f627a44e7816911560a145f889e3262a092c88442b1a11605b41898317062a040c0c582f3012a2e6447e89e911b20d343ff8beb050a278c125824713ca0ac4312897517fe138c1ab50e7894a50ca56fc2f3129627a450f8ade95af287c56b508b804255da834d0352062406a330c4190cc2069a7c5c16b05e60bdc5eb8175025213d46024f8981063a8e011893698830c4c18b82f305ee04847c48ea296b30a8c30f82692455198618a831306120c5c17982f105ee198489e95bb094a031c0958165184e24fc9af46618cc2310468c8bbf1866019c4558cdd28164ba444193b916b1346645e813b18c319644424c4185e62f5c5ff8067117a24dc4418023206a4a8c0418c05186f05ac1f84bc384ca3e0c03746618cc22ffc5c9c01d26d91986179866126c62f5c0b5817507e2301220cc1a70832063a5add2a302d62d6257ec26315a929561a68ad48833019449b8023050e22e432382f305ee295457e8b9f02a22efc45e8883206a4a8c041841917852bf60328937004605b40419035110622f40b18bbe94ab0c5418b864700ca24dc01e8023050e22e423d8a5511b24b84951808502d62bf43808887117a2d640a88c3709d20a8c9378c3e96b30bcc17b8c33033e346257ec065126e008c3da4a55862e0c4c18482f3206a220c45e8163029205840c58c33197604040b68415869a03ac52a41a7831e0c5418b81a700ca105463682870c8e2e8c01288b9126e00f457e808516a2058c62d4afd97460c5418482f3052e0a8c63a862508fe257c121866318ca08a421d8afd048e2bb25a8d035155f220c9e14a678992121220ac06508ea24dc20a88bb11161a046328a6714d702342278239283a41a40314a67862a0c5c01e8485089215cc4738c5a882b105462d8a65935e0bdc141919706120c5c17b810128fd10560328937062a0c5c20a82590506311c397861d0c6e16ac2d8902118ca113c224803c882b15cc184831714fa22e420a808d0256040424288852142143c531c4972865105617982f10e421cbc3938c4718f610141d941a797ba10545318c650d420c2437f8a6518da11cc0d38885223a516a0d3c675070e1214a188c7518c215742b98c7b0c4a1dcc3e48c5b034e4e1a532ca630d023192531d26d18da4e143f887e9223a1f5481a886d110a298c93e8c7494c71acc18b9397189a12f4018931524f605ac342848518c231ec2ae92ae882b2f745d1801d004a105411482650ecd10565ee8ba3003a009404a818f17260c4c18482e924a21fc43f487ed0f821f5481a870122fa020c8ce93dd052e0ccc06582192b1e0b94460927d14c618bc14286930f0e1052531cc6d05261a142028c7a8f8300743f487ed206a1c043e04a6188e61124af44a4f88ee49ba4e6d08110dd271e00e9113025a001c88d436785e644f20e9c1d32321063e6208093126e31040c78c9506ce15740119375254514760b193f6831f310428e8ba7031e324417993630cc22f940b5816d22aa309228ecc410126147464288ab806e24da28ec18f1922310445e888d05e60bdc28e480d864e0d8c84588aa8a3b1ffc406901b262a309420cc16b033f13d4094418f86ce0c4c18482f105ee161c20c8cab033e063c07295b10181063e0c783670aba3104179913d184a271c63f83eb025e14744e4816317ca06cc40a911d2b8d2726560836f1569271e18a831306121a9c17982f102ca512cac5451d862a0c4c18486a705e2147428b958a833f0c241b385870d420e7465583130832063c6208317174e040407589c718fe067c4e487a91399271e17982f107d6439c5338a6b06da1474527419f969a02720c7cc410d420c4c184831705e2063c20c8cab033e2e9c1ce810101d629943d48a60833f063c655831306121064178819f138d288e0a98ab0833f288c0c783130612106462082f101322d44655809305ea0bc417b801b0096298c04982f505ee006c01183eb18fe06940cf8083206a220c17888bd155e059c6484a239882024c50f8a2295bb12147c588829447) (q (ReplayFast.packedGroup 6 0xbdc2658ab9181a00843cd809104ca01bc3f887e90faa40d493e8d410c4a24cc66389271872019c00d88ab004617940428083052e05ac3b28662924f04cc493901d090234ba499c403050a0b9c96a8640924f0084358831505e60d34a858909052e22ac2f286628f3749b42658c99062a0c2411f810d062651dc3f887e90faa40d446d8ce5115600dc03382a918720a64a468933089646d402f44cb947a112c3cd84cb04ca0084037868f0cea1fa46428ca310da18948cc918509023252265c315061249b411f844b0d660c5c25e86a10dfe11cc0868ad7044627ec50f805512e225ac265892693f7112c3598317097a1a8493683090dfe0bd417b88ff13f6280c00d804f099627123cdc10d01221a849368309147a1bfc3588315089617943cd8a3f149217cc5014a3f8be217ec500479b88961acc18b84bd00a201643cd8936947b2afc936810d01221ac435083150612243445585e5147a17c437f8a3e957f11cc0868abf0d1e2b5e8f48be4957f0c54184926d047e0994010806f0d1e2afc6428ac180623e0a55fc6a1115600dc4b380610bf62c2c4d44ab988e647a253fc47314fd2726132911f241e272464243b18806055c1d84a7f8b8211242144a31844227ca513c1830251288e0a28120931b1d2c14543e9844244ca123c28f13e104360868299048d0db64428883223a40d48ba424786da091c08683e904c2097c60843e9821a0acc1238099062a0c4c154836d07470a3c502436d931a0db408686910cfa1a3c1d18d4d0c4a0fa46959361157d0fa627e8a7e874704343478ab9131a0fa41b68313062e1d2c1d184771446289c312863d0316217c2e08c391a5e0a640968834944f26341d18a23021a19f455c83e906da30fc09680710fda1c04347867d1a820acc9368a3121e2586a1d1c98d0e960434347867d1572289c1b6824705660c541848ac11a82349409d926d0b820274518823d0c7e27cc4e882bf074627da560cabf223a22141b688bd15821894086868f1572289c68d895f24723372560cab906da04ac09d812d188230ca55fcab928ee043255cc98d048e0434348867d0d1e306c60a8c0d0e9618944f74ab3917a237646e888294ff3514695875513dd289e086831505660c4c15449ef88e6170431e49e7996a0b224c6c247021a0acc145810d048e0fa415983150626026415490d487d3096c086436d821a0db433e8c750c4a11cc348868f18f631942e0874b0c790db6623810d06da0fa463d824717ba09d44f78071223a221415989e706260c2420882f305e21d2414580d486db0434159824706260c24208898d05ea0bdc00d824717ba311c1b689ef85e604fc0998c5b227a30821b6c10d05660c4c1848411048e0c544f78c4d006e0274154836c93df091c5ee923902191a9e35388da93d30aa44f7437985e60bc41a689e915260de457b4247848e11d41588ab3144d279653f807513c92ace17882f702c2210402580c0952b053c6204a35a05a4d0a513cb4d048d17b60b088b8848f04342f682470d1233221b6c299142d091e2f6810d048e0acc189830908221ab435083e706da28d4513436d86da0434159809a946b069c3af436d821a091c1f385ed05660c4c1848411062a0bcc17882a904ba0a6454a8b451686285c1b68075154d289e17982f11436289c1b78a34952b0c4c184841100ca1ab435082f305e229f445c80d5143e55149d54a3184422f424e4c221176117b6086824705660c4c1848411062a17b44e48bab047a0884154809b13df0a644f949c9a4da1a3c66345ed821a0f9c086825d05660c541898309062e0bcc17885ed047a27244f4822304422f1c2e08a3116aa2cc45ae836d00ea2afa4f4c2f305e22bac54a807513ed272615982f1013627222f6c06505660c54189830905e249b4154823f0bda16ac8108a1f139327dc0f88a1a8bdb097414c82f305e2285c58e8b45168e2d0c03a863b06da2722123c10d188e091c137861d18da17b44f782b100460434110801f207e0112123cc47021a09bc1238c6d13d227be5d1926d0d1e31924f4c5ed0562008c0868221003e01148f387e48bdb0ac40118475021a16ac2f68ba30442007c02286910cfa1c0463d8c75110e189431e874913cf4f0c62d45ed8b56408423a82b100ca043435886a1062a0c244a6942f143e014463285e50dfe088c50185ed1401091e344810c834f129428e418f86de4e7a086c18f034e091c086494d80ca22aa158c065126d0436086908b056124be096940b11fb22149d08882856323f4086893f056201c40958c4091fb099408641a1803a0682158d3851875067e17982f729f1043608682b100ca23f44a689e71d460194455903505e60bdc04192a302d624bc614819f19c124be81a808302d64a8c03288ab13d215ec046841d13de30ec4978885214206d423a861d00f609641418c270e5e578431b8a87892e298e2d589ac93df0bcc17b812909b613d4425861d1a6927a666e803116b64c524f3c94d206a23f408689e7177e00945ad88d893cf043415888fd13ce052408682b111fa279c61d857b06120c5c45e888521420584613810114c657824f3cc41186630ec35686a105e60bc48eb88b905060b643af8c270e5e04f455c8ab306c62b024a6c88311fa0ac4086892f02923102497c8bd186523f653282b1821a0bcc5eb8f8b227a) (ReplayFast.packedGroup 6 0x225444e90351036507c0434bbf82864a325d8c9ad117218ec2944bab935a18f424b9280974702144548534972b13d44154b5d8852109c36a859f0b8d2d6e13c82992a392d563148465006e199c4e4848908812d36886939c911313d40338888968f220c81a8a26968b1604a274b4385122a72599c807206a406a598c573163751cc2424af788fa2bae01b84431016017a573c6b50942125256fc7f710de556256bd11d12e12afe2c591ae956b13c4279846909021dcc9c686410cbe1d0c98d4ab180ca5074556d0ed0b6d2aae32f866504260f441544a9b851229263a5938c947f165c51d4a3d923247cc3334a3188ee47522d2c20f0b4a1792513c16d2629289603887f10fde22ec44c8a23a37618da50fc165015255d489e4a1b894a450250cc15513ed281e2579219125927de04591d68bdf4b2c25f45998dbe16642f7437195360dc44fb8aab06ca2ab24fbc37706d62ad23d6c9f70f5a2d9c3cc8b888f5b1e5c3d68b6e93f72ccc3d68b3c93ef1ea43d3879116d5276631385a893934bc448c487987061a2cabd46c389d20374863885e8b6f11c49c345458056007c12d80450fbe1f7440f882f10da07e40fa8251268650b497a85990d86188c2db84ad10f114fe2a2853f08dd262623b87492719261e0aa809a92e304d403647c193ee0afc4f94109906e0952002c3750fee1874136914f00e200040028083020e0424a1d4375a23a453c0029354820b009c086827f004225c4342866f00de1fc43f4911d0faa22141ba8d451a8218749a18255052e1f0468d837927de041461c47c1821a218c697890709021dcc61c8665026a4684234816b11950dd6013827f004201bc88e8885090a1fc43ea80690c5e043435686a126860a5c4c389891392103c201904505261d643e081cf06e92726013802104fe01bc3f887d5223a221424287e9206a4d0c14b810d0c5e01a44c389890a0600943f6870127ba0864072950d133b0b7c0ab82929313009c086861d04aa2f542b98bbf06f24fbc5cf834d1755261e04882392a5d25c634080268233201c08c496b828204824b2c2f105ee03e4abe490b828601f2483c4f505e60bdc513479b8902434a1efc40707650e86110802507bd0dee01191f686f3051c55841cd8c4a11dc9c34105869a331a013c10d05e20bdc0138105193a0a649fc8d1f039a2f2c0128b51010907360138105193a043417882f701f203040aa81571822332413a83a0820b043417882f727f2009c68f8379021a0bc417b8573020a475c0608c1101ca03e49528bca820b009c68f857306f2041408686ad0d4204ac0aa8157182233243af837b039a48440e98bca86f70bcc1788a2b14420dbc5214379804e043435686a10f36347c1bc81cf03a2055c664875f0ae60dea3cdc10d0ecf0bc417b93f886f3009c086808f182202445e5837918760bc417b813509c646443f78899018e125c2b9850886f30de40a0810c86f3009c03382f505ee006c011810d05e60484558816b0306347c0418d3506d340d416ac56127510416013810d062a0bd418b82f105ee0b540828907003600f41bc8c3b20ba0bc41798a190d5a1a840a281471992347c3af8a2506d21ca450d840f1a950ec623a814316250de616a82f1020a0bcc50c8027021a0ec460889bd06f10ec601382d505e20bcc0828a1919d200c420e8021133a40d40418107021e33b21bcc34d19910b560138ce9021a02440478bcb26963042082c02719d200c420e810d062a0bd418b82f305ee0b5400d803d06f209641d889bd1822008403787e9206a1f34041816b0eca30ec087810502ae27623b2c2f305ee288a1d8c027021a0ec460884cb88ea4ca21d8c37904b20e86013810d05e20bdc9fc80f9286603040a08d1f2b46125c61d84e30ae64f221bcc027021a1ab435082f305e20bdc53e8c1106f209946648a0706de284c9fc875e86f30bcc17883b085ab009c674806518220e8401380651822003c0188259241e2f2c010839300de3e0c69e4027862a0c5c17982f108e6132c1bc82b30f36170453f8429007a24dc2369213050a0c1c01382d705aa242448383631215009e26584730f3629fc1bc82b30b8210a418a8317007a24dc2369213050a0c1c12c802700ce10b449d810d245e1d9417982f10ece2f5c1a6898703e225923b3c01f004a0bc403785030ece44740f8888514ce26223cdc10d09960de491782b30eca007c01282e90f3630341328b9500de238c15187e90fda447481a8701110a020c4ab82250a06032cac78933918250c4349479b89961d9401282290f36249e132911e8f371d94012905f0e02221c0868379245e0bc417b93f927862ffa1bcc765004a0c54184823d06f2025c3cd826514ee1fa43f690350e02417c49388cf1931249e53f89c88f370c5418982a917ca0a645184379862a0c5c158803d14fe0c2411e831305521d9400f810d0f36326411490d102d60de441ec15511710de61848315047a11cc18b82f305ee09641448c7f22aa05548358c2524362c6c1bc479b804a0bcc178825b0532088446783dd15ce2bd457987fd20be0a2441e8cc706c60b223b2c10d05e20bdc3b2922f17320084132806f223a22149fc93c3177d1d9618a8313174e0aa414c8765056224dc04b89048ecb0c541898309062e00f453f868f178d132e9368473021a1ac418a82f505e6))) (q (ReplayFast.packedGroup 6 0x36b479b8e310d6e3a7c0a191d7011e3e6a35bc6591b5a1adc15f824b1f263e7e5a894009e6f19646d6801d04963e4c775d34f2785196632c811c8d6f047435b8dad0cb300dc22590c301223cdc77593970cb11ade35b8e3108ea092c7c993291f373cdc63dc8d127851ade1258f9318f61ada125c24b231e0afa125c24b1efb220c1c34d4181220e4a125c567206a092c7188471023a1214442911d28ee3cdc6a08dad28023e3c74f4d41806e112c0488393121a309232cc68f1f41092e03c8f37023a1a3c8c58fa0823b3df408e8e3108ea092c7c986591dde30e42528e9f05d60afc3dac17b09ca159c50346598b0212143da86591b591ed644387011efa00ac3da4659910640d41258f931efa04747188a271d3e4c0404688db1e6d092e7be811d1c6215cc2428883206a00c45e88083057e05ac9b48f7d0ae61214441886d0a5600c481a808517a20afc442841d1d3e138c42786170cae55947d3411d9a82047477785811a6904766a08f7d083a19647c98573090a22147cd911d100e3a7c036807109c6000c427824b02393e7600e8f8ba66e464232cc1591a8219647be8471110a1214a18855d0ace0e0c15f84e91f3935067c58dad1a823cca7cec52315be1b0c7d34f3382563ccc96d959e9a833e2c6d6812b1f3a568c23888e701f2129422795a701920bac9bc8fa1295235041be4f9d9efa3e6e3d28f9997a20afa7c5cf7d22723bbc7c58f8f1f264f0c3d28883299e0afa7c7c4ef094a0e3483781c123713e2e89c8eef2b4611c425282eb1a8a0afa7c4c4e927253de6054814909ea05ac0914f33815253fa775c67d1f4d3a8e0b593669d3723742424e2d80621dcc2408da98cca197c14b85c924c135363b980dd0902474a6a5c5312a8535160158bdd8ace2f7269ed0351096002495143d9806e0f6263dd59f0f4a568a53ac4a121c1224600088ce857f2244716802114ea3e3c0858573112238b42428885223a4d6c0368eeb14ea3e3c4488e2d057e042c095813518f534962e482ce94eb0afc53a90f71f3129d615f810b0bd229d42ae85811dd61294837815901f213ac9bc961694eb129415f8d3d0256042c6928f79112238b4242888310da24b42559035262a05ac2f4838d1d3604b477580f9019252a453a8d418b1a50da69ec10b112238b469acc610909349696e82be98f731ec74d4cc585460db2460c9190856116c8f64891998a3e6c46082bf0c8e22447994cc5821619bc4604b33910a2ccc4414cc38eea1f1a460c10b1f3a33147cd88c11f3a042c6628f9b19860afc535c47514d5331615f847b198a47a47754cc582160afc3238f330d1e3e649cb8f7928160afc32388dd1e6532fe0b68a8a9323007ca154545803a4cda1d0c5dd13b10afe4c88f9b057e36a40858025074232fc716801d198a0964166806f0fe21fb43ea8701238a417c7ce8f990c4a257c2a24cc5997e38b46d4801d269e042c6d482bf074232fc716809513223e6c6928473198a0e0c69793c31f1d34be3a490b71795349609581cf2322464c3f48219206a52ac8be4cc5a862042a65fc3a1057e023c7758da913223e6c143810b056e05244d78e9b26623e3a1d0cda9003e3ccc1d08da89323042c4c88e2d057e32fc775808f1985330611093de997f042c9b78da8932309b46d4801d02163314660806f0d121a14340866f1e660e0c7cc8f9d0a8a158e2248562857f36a415f84731f3626446928f9c932311d4716801d08e63e6c012810b08be116c697806f0fd240d40428297197e3de44c888c0997f007465f806e99871a247994cbf8fd221b491e48c18d023e6239ad1c911050afe15f825914fa099471642bf8e6a0afc6d48d351c5a042c00e806f223a22143f687010fd240d43f887d50c5e32fc661802501064f748ce848501960cccac788c120be49f42bf86929a6b0afc79992290e6b0afc7998da902163e6c34283830e6a103c9b78eea9a5f096453e826d1c591cd66d482bf1e663e6c39a8e2d04fe526a39acda9057e3ccc7cd810b0d023e640128a7d0e6a096481085ab0fc6086417282971a5728d404247e3803e40fc9ee42bf9b520afc3f18e2c9a4b19bc08547e38216007434786891f323e6c12f806f14fe151699b8f78857f36a4110906b1dd6475c095810b1b5232fc6618d250bd2160407580470fc642a40d982bf0d123e6c53f85449a4b042c3478f988a8b15147bc4d1f8d5e171a68dc7ab055133a632f87ab2229339614a8b3699c30fb41c14cdd88ca18f2667c7f10faa49f2664d0650fa610b2281c01d04da140a663d46728dd32ee9ed922698f74f0c441886d206a221405480f90db203043d28cb518f6107481c93150a560a5c0b585c9239e118c23484db109e195c3318f9c996b00dc225928700c131ee7bc87a51dc931d607c815703b931b609f935e98cb0fcc4964c5b89c6157c626c17b140d311e0b591ce987f1e946fc4c3b82ae0a52538c27f14e12e3e3d48b8e96db1e443cc878b16d92e3e3d18b8e8d670c5c35984ba93cf0a644f388ce987312943784c338fee432a614c4ef029a148a613cf9f02764bac44e80010fe64d6a1aac4f906a9309648c844b006e1a9451e4c11a25a4a525eed4dd09092f5e0548cce943f02a40a684a525b6235e50f88d697ab0544143807e97a3159c2428f7523092f2e3a49288978f05d42b084dd0a12) (q (ReplayFast.packedGroup 6 0x3a0c7cc908b1da54b6e03480969f33463c7cc52d582ea1e4a968d03725454b2e4968e2d095611a406e52c9894a525a451c16b071a3a0a29dc53b2a32228a6d4c0311b514b0637c90650d8e18f2874d35d027643a2490c62508f20544277828712424c0c321494782da3344041800b128e1fda95fc17526114aee7169436a567081400d47158e2a1df2957d5070cc94ab6337811ca51b16343a48524a51315cc382850ea3a31d244f74e978af63a5c45e519b88be466a2dfd1d11e0116e62dc92790e8616fc31f45b98c82190c2df85b92ae1010600f8040a50f4a1c7ac82211b9d4a1e11182291b2d4986417954aa05b40b412750c582ea3b1a838c4a913593dce2d081ea8d5f150c96846a98d5e1aa427d4a23a14206d45114f6d803e555a7b3c61d0c6e431412a4f5f823a0d3473e4f558c3a21da2d3c1eb0d5e1aa42d3953e9e9341c41724ee3a7220b9258cc5f316313a4e0ba816d1d892c5e2fd85f10bea2c5a21ec847003610f407084be9b430e0c1a68ecc94e705845954a3fa0ea0d6405484f91ddd205e18c830b047920160bd90d08ec34c64539406b80d63d52084c1091139195e098880502da000c40b81ac80d728fc3b08f6708ea01ac32b8f5f02c612942748bb08caf01ac9e188870e02195c6d0801f25023db453f8f49225e498232bd3c3110a20bc0358a3f0cae096423a87611ece286477191c507723dcc94d8e92a5034f0c929c8871ee31c04712c01f195f08a49ee4657947e195c45c4caba6324dc232bca3f02923a4c0aa83b91dc501ae9298f5f1ee2389451f806b2042195c834406ba4a63d7c7b88e25147e11d43b08f67195601ac65790690cde170c32b8f73283a120425094eb22c1195e22784491b42026c32b8f48a4a73dc471287611ece463c473809b236b113c8344f9f87565812712ca3f08ea41ac7718b0f1ebe21041c194751d260d34a3d88bc947f494c7a48e251f3e3d7c8da8f552502065c2bd9363013236842278a3ea50349846d0926d24a23dc2930c6571dc5494e8da8a7f1ee23e7c7af8e251eaa49462b9921980424e8a8dacf9f1ebe38948da92191dc5487e1149192a4333d5490c8473243d48667b68f55243e1d847b38cab00d632bc90c842d263248f433a8f72a47b18942409270a4331d847b387a51d26138c09a91f3892e47262b98708a36b3e7c7af8e25027615dc69a8f54a35f4b049ae4f9f9c4a3d547cf8f7120d23e7c7b887611ece463c77188e72316113c7a491711b413e7e03587611ece3d540e381cd0b8247247b94761a36a3d7c7aa92191d261d847cf8da08ec347cc3b08ee31eaa46bc7a4803723d2022c861847b089a487e8348f70a4331d8477191f3236a3d7c7aa856109ba46bc7a49219243e11748f48da1004a0e0c5e784972786221444390a10e02141c3978f7114fe417c7b6521fa3e61d8477191b51ebe3d548e7816b243e47a46d08b5111b1487e23a91f2a43347cc23a91f30ec23b8c0aa8b2b1ee2099c8da8f5f1eaa48640b5856123d24cb46d0521982aa2cac7b8861d056a0d2c12a87d51117222c9e151f39eaa46d47af8e2523db516c88e94d68ec346d47af8f5502ea1d84712813b11fa22f23b0d1b51ebe3d542b0852d032e164c8f68e9309ba05248f9813d07062cac7b8861d1a7a1d828f9d1b51ebe3d542b0852d032e164c8f68e93029202a44ef809b23e6487c24b80c300aa2b0a8f9c1751eaa46d47af856109ba46bc7a48895206a21f469e8ca9010e14e430b8f73052e1d8c23f8664a3db05d40cb852d020604c480e818d102622544f58a8b035e215404c807502c22b641bf8382a3cf11cc33351d5a5e210a28dacf55235e3d248da92dd1b4146d68da91d38ace4cb28dac16b02f646d28e4c6751ed947068228884a377118c31c51b5871a3a4a8d7cbd11ea9449ea428a26a1f343842db4f37a79e11a48cc4cad84ce4712654d035175b137479b4b4f89f213dc8b04b4ba37e449c12746578ae600ac20e8cad19524f0c4428883110e40d44368701285a10cc39884b31ece1e9474984e3109e166c041808502f2195c101802b003e4a5c5d6804521f217424b9c79917151af61c283731695064635e819125fd258e296892286ef0ddc16182b912c50dde4b082bd12e50d961b2837f06ee2d3a8d0c66f1e71465e186831f020145d608e82730385459e01b844b2422017c83d880b1791446e0189115a8124cac95151138b7a3e92878c30711cd413600f904c939311cc4e450ed889600dc0304a1f88e2287a5eac47b17a92f2e23b8bcaa1a71a24a3050cb8d124aca863c689262541a634492be96fb065c95648ad915a2df25e7c149179d411620e92529f1316247c4503f84b641221d8c08b07613e9e05492fa953711ec54d4fa189e2459a464c18711913e4e24094f081b7036c9644c53821a314a683c0271a0d3cce24091c09ddf019c95d491f8072247a718d11d28ed36b6110904e927f15dc9e446b789424582125c12b21e50476085811d0d6e36b422588e7023a1adc6d6893f1c62092c146865988ea019401b808d07263092125c93f1c623e4c1258eef11723e844428883100e40d480d8658927f1adc6d6824b1e66499c125893f1ddd3e8612588bd1ddd3e6e98684cd0fd24e0a79bc1751a7a193c0434e9f803e482a35bc24b26de3bba32cc1491d3d092e1258f930cb2) (ReplayFast.packedGroup 6 0xf7c2d587e9174e0c54184866f194618749a182970d0a01ac642823d15d93216a1788df272e116c22f8c91190a19941e6877319290f7e086861d03f64e7c31b83df283f1a1403543df85e60bc4390836f07be02e25d3cc8b0892113c642933f174d4eae31793aaa7ef09fc5fc53df811e29f2358c8e314ed0e4e01b83930d614ee62b28928a0bb0ebc0f3432b85e20bdc82e41918656064265accb500c54eae0138c8a8d631ac451e846111554ea60ad91d6a743056c146539d853228d446d5393889247fc22f862d084e10a424491608fb70f2406587daa70720bc840800d26ab04549cf4a67804a1f7c4378885233a299c21947618b8a1d82562cac50bf62a5a54ccedb15323b629a3c4f52bcd4c4e70a8974a3a709948e9478187aa1e02987c2651c9932fe0988cbe951f05b4547477f84c21dfa97dc27104e6395295dc46d00354ace230846b0a51424e84992b31bf204ec73d52b3a12604c409a8e0ca4cf354c1148e1ea3a7096c70d47bf8f7e105a03bc28d00ed2b1e2c88ac2953315942b08ed68bf32b2456385f91531468623d863ca33f116cb00517588c211ac2915117a22e047409e81371cf9459e2b38934a22f0474789812f1d813ce66b88d5b0266369a79ac0b9027e04dc6f64f3188b611742ab4ed384d2542a74ec03b08fe527a741c33b0da5385622f95809b2343ec0854cbd961e0b644d74c8388b6110a625d5310239106e5e4844108fe106a5c6c6e10dc61f0a58ccb191dda3a740988f9096332c6473d81371e212c6609e812f1d7d06de0db8938962f568409045f7962e17dc58c8b8c97db19bc7ff4af785021cbc512425384a62f84600813d17d9094e1298cbd0272317a129c13b027e312a104c3cf06b1077e00e83508387082495940b984a602e476992090216320c15f80b91da6070c7988f8f1d062bdc8e98d9083872bdc6c88e150216007464182bf0abe1214442911d12e23a0c036812b110640d41a8825909fa02e47698253004a504404180e502d6077c0ee91cf0b1e1efc85b81c29e5b05ec9964c8382162bdc6c880b91da61e94741918f1e62094c90486bf1c292bde05c8ed31906094c57b8f351e5a042c48686750d161a0479c8383023a07342c5946b1e613cb60859117023a320c57b8f3508963cb433a8f390c4a4aea88bcaf70d023cd257bc44f24da2bdc129829522ea282a641c10b057e2f44796844b04a602e4a908ed295ef02e450c8ed29473132449649dd82da40749a3492595ee459a451c295141902e60858581124a3cb42428883206a02e47988a2711464c52492c9251c2a042c05c8f3128164b746c88199803a0662492c0b91e62094c58740b98172042a47ec1750aca137450340b984a602e445e83b9110a3a0c88e95d51c2a4d749ad8d910002112c22788fd1e5902e612980b91b220ee49b18e832baa385205cc2530172017490880231e5a23f4936811d128e3a0caea8c8291fb024c1298f35117a0ee488a888511063a0c15f911d10da575427a919f1c2a3ce4a3e923d14e102e62bd84fd032e094c0728cb51c2a04ec45e8a3b13ba223447e8597017602e440d81730f0e28e450e81b309360c9c4924cb588ea4c3a641ce1524da15ec8ba865580420d4228ac17509ba15ec3fb88a10caa021a183c89d103606b2129c3070a2a3cc488b8885223a042c129808b1c2a320c7968bd1057e1e94741802112e1320e1298307222e221488e808b1c2a499c12983070a2a3cc40458e1501f204ac09a8e8310b602a42548cb50181094e88b8883206a14547988885100e3b4c80d8e83013211d44368307190631fc5e784a90942094c225844f1e5a3cd40189185233e0afc95e8f3884a7026488b8883206a14547988885100e3b4c80d8e83029222e412c8bcf094212a423a882f190631fc8d082bf257a13d479c88af0c3e094a8d0c5151e62445c44184dd25d234f4796861f261a11fc79c5117821614549e18f30a1e318c442a4307860e025a53ac4e3222e4412414c5750e4e4412183c3071b2214547989021021620a47968a75023a170479a8f998ed24a5a53ad1a10a2a3cc49e1802b2042507423a8065190631fc443870121e20afc2408a7508de13c427991611f3129d636a8c8318fe29d2878c885083a1454a5a8f309053042c1839021283a1b5423a8065190631fc8788a7f023a12848b0866f1e7211fc98590e10bb220a2878c10b1b223cd428a8f31004a43c415f92ad90c6446e44391138e02417a878cf3508fa042c1839021283a1b5423a8065190631fc250876126a90c1e0858d91004a14547988573090a221c380830708923e6682f8f34860f11d41834515a22614547cc8e1508f243c2889c51522363cb228ac5151e72042c956810b1e7229fc33a8f348a2b3e6470a847900ca320c63f93131e5a11fc97d941d2042128c24e930b222614549bac28d11714d56340811ca69f4bc40e352fba6263cb42248f35089636447cc8e1502164bec15f847900ca1a0408e926f09de3a0c98dc01f04522012989cf991c2a11e421788e7060e446e97d82bf02163e6470a808b22363b4a97dcf991c2a4bec79c92ff890244da97dd2fb0216161cab752fb9f3238540b184a522c644da96dc47d226f13a423c806502c6071c2528bb10a464b142c3870f226d474e0bd91d29f33042c47384a525b6112c02a8f2d22f2)))) (q (q (ReplayFast.packedGroup 6 0x39f432384731bd6008433a868b1cfe3a04312884906a215cc2b38e771cf225ae2528a30909315146b386471bd6096413d94931ce116e63408e748a8b21242a28deb08ea39d46118c210cde19d433c8e7d1cf63a0414385b90b8212844d648498a8a37ac23a8e751cfe00944b58e77152a39f41438625268a39ec82f87dd0e021a2c81a88871d020214431829710912a5673b8e7f0a8a37ac73a8c23183e308434086851cf63a042b18e73162e22e40b08e7104ce2a52591c4050f892c5e73a86811cf639fc6108c230d0a3a042b18e730a8a37ac60f8259050639c454ac72f0c3a107400f93c314ce220c44381b5210221b4380863709c2137ca1693dd0b6a16624b5ce751cfe15146f58065184630844b588b9050e39f43408e7b0d0a3a042b18e7317a239e42db85870d86466a4b5c54502c637aa459c8b323311d9e14389ae8a8b151473e87671cf617040e3896a8a8b00748a7896b0ece39ec2a2918b1ce515162a28e748ecf00743b38a8f80de3dc43f6496b92d639da3b3ce750ece19d473f47679cea1d9c13682691cfa39c453dc62513292996366952a945b49f4418887128dd262e368937a87df00ac1f7804492d70e3c73a49078802453a459c4811cf121263cd8e788ecf0e3c73b476584be4122356c4731392128433346a188e61e7c7d08760871f007477542dd871e0b72309c25f06a117c631285910f36165a28dc9d1058e276a288c51b0a210d0e1a186fa8387070c03040e181c24fb220ac715213e190a1c9c26313150da612e9398847729f49e891d680bf12bc22b856700be08ce45294f680bf12bc43995c280bb017401a80330475017602e805f046640ca199c40f157d0bde26e855f0a150bd61439230833f08a4a2041058042099491540b3a3321fa2027c39d033e00f601e8105007a008402780b31859013e0278cf306260c5c17982f700ce259458b88ab18a604ac66a935b0fd240d41999315186e33ea059c03d04ca00840278cf30d420c2409a80730fe2208c3ea927d1a1e02cc4559397089611846808429084e16ac37f81f904322b1405d90ec816700f40108265009e33cc09a80730fe6138c66a841d00620d5c30e8d0724da3e0c680404f8d420c5418482f505e20bdc47384a521ce071c96e844f018e015402793d70dfe34041b480b2866740d480e92a3185a008c0338936833f0e74199819f007a0c5418b839300ce10545dc8d010be2341c53f8b828be3007403482f305ee4fdc03787e9206a23640b5896a882b041401e4393873a0ccc01e8105033e00f435686a117723404616801d0ece33cc4b881350fd240d480e8cfb072611cc8c088e31a1e0a5c9a28625050a1e6c3ad89ee872700f400e8cf312e21fc442e813500d21ab43508d0727ee0e4c085875f0e5e42e4683810b00d24fdc17982f1052603521c9c03d003a25c43f78899026a138c17982f105ee100c0ab83b5018e0d9e39090c0833f00f4034810d012a314c5dc8d01072604ac0cf8c2d06ce10543f49190882b40d4513918b19a90d9e629810d185a33cc9ae87e9206a4b820cfc10d17720094629819f02d60d9c67990bb26b90cce199839c833f009417982f7033e04a467984f526ba4b4467d4393821a314c1898317188230b40c5812d06f305b44e74369923617c448e4333807a04145dc82e9804a0806132923f20bd05e6822886e807b05e45fc84752652080466a841d05620c5418b803d011a191c53e8d070506042caea8c2d258e0ba2100c4cb0402096445c8333152a098c085433398a625345dc831306120c5c1798c2d031605b40b08101082a042a100c4cb04020ba65328cf28403080445c8161129a2ee445c831506120bcc08583331a0e29fc1218d0104520ba45744333821613f435686a105e618bc397875f165a0ba61a681491859080627e84cb0d5a1a84189831705060a1c3af820100ea042c6298d07188204f43978c2d03162a3a100c6ad09fa1a843af847505e6042c683872f145a0d34a3a8c2c82f304342658a7b17e208040bc8b988403009c317810d01220e4a0bcc10d05e20bdc0bc93f917fd05e62b9830906260c5c18a83692b76009c99693f102f205dc3098027090a221c3808a7b17e22e4408682e90892007ca0893dd04360ccc42488b30cde1a1460a8201183617642c58b7686d300940868379120e2ffc6028b2321421d940b5836901051d96086837917fe241c60284dd0ac2009c17982f70eca04849bb8bea964704344838c0506f2535c5ff47d184ce1f5c9c187d10fee20c40418113273d29ee08684cb085e009c18a831714f600f430991cd021929ee013831506260c2417a831705ee24dc95d80672b7618740138685183619bc60a8031083a4e247168c048c271a0460643dfa83601ba1cecc8b073a0f7c53d8026873b0e741ef8c8b021a009c4fb862f27410e7618a8309047a2c8c64c8ba718fe2f94350831506260c2418b82b1055200f422485d923fe507430982cf244e1dcc1ce4c7f9916009c31783df00d20a3a5d3cc8b004e19bc6514b7196da2e3c5b843df87be3264591d3ab193a1a046454aed829222e21efd3ab0d5a1a8417982f1193a322c08683df17ca29f445c815d039e056c63f875f04fa03521efcc9d19160bc413f8021174e01bc3f888bb10461f541ef8b23193a322c13f802100de1fc445d88230faa) (q (ReplayFast.packedGroup 6 0x180617787cc8417082c300906ca1d7157431780270e9216f42e28b8d08ee44b487551f5a3ea10a2a6ed2df059d535e0bd8135253d533e3139270a2071b54881535582c626bc27783048fa30964015841d003e1f44533882f26aa420269acf4d0af6533c70e813b1a69533e7a686811ec6533c14480b9027a0ee474586751eca2f3c312849708463a5c39091a0a99f3d3445c83b902923a2aa66c4970855328e3c38594860b02a445781231f4e064c65180d30db20c1406054cb9f5a157c7d7439798fa0e5ca8454c98062334400192a09257112c5aa8888903b053427780a926063e9c1c68b0f08f23bbc2938547038a2072360c4771256436a104c2b5239e13e4104432f86723e1a10ac6c1065d083e1078215003552d62fe906ca2cb107426e9164a96704b49168a26842f00d410b549f8be614aaa4dc66b0cea3d42a4ccedd1dce3b52a4bc22104523d82a49c4070f9552363ba8664a90b157432a43ef803a0fbaa3fc139050201c29f6c13b27d90f060ba83c09eeb12147ba8434a8f7099472a546ba5d23ecaa34cbd11cb943be18790eea8cf35dc6e883b91b1551861888f86a81b0e94a065125a24a042aa25c14f165550ee09e8bc6a4671c343639232a86750ac7a790d31fd150ae86590c71ed14ffe37086e30f891bce37986b487f30cac1fc4317862e4ffa989c6912625509612e94ec9cff057c73f5345850a524a63fc58718fd106e01b841a8d7b0dfc35e4b8f8f322e3a3dec473268916e636387bc87ab11fc2dc42ad87aa0ab25d5c47b1755506e23f953a96ab117c5aa4ab588ba2ad29ffc30f2a6d19661438658976311c45d846c38b0e1b0a885c469221515f609e857c91cb259447253f982f615123cac3e10f294fde09a9238a7e33e0c9af53ed82ea4a7a9ebc92d257312ac95c53d1905e56fa9d8c34d02352d1e5a3940a9c6b38d40fc53aba8e21fa29d0c01f0f25250e372831d06421b8c4a15399a332220a912d22528ed4e567f686771fe5209613388248ec311cc3b04d3f929e34fa9bbc0372ae54cae60a8e56a6271a1433c8f6e96bb117c5ae530580ce13bc52746ab8d3e1aaa954c58922b1437e95490dea35315ac8d44845908a2212972c4bb111212f2968c40f01292d06345806a967f138c90e4b3d842641b432f4b298902197a3dec7bd06851dee3bd8b3f0f222cf23bdc7970f4e2d022f3d42513e10b1e57482c71651179664c84730851168e2f285e70b461dec2408664a4fb03141d494a48bc70c643ba85e2a47f0a9c3cd52318e62554c43a51d5889247fa8bdc7130ebd452e78386891e41439676c85731dad4306185830d06120c4418793b081af035c069855a873f147c4b64337866e0e7c20850bb89d2149a85cc6cb068542ae00a80c0907f20fca6450658196510a3c7c78f22f5084e32f82130cc9209e01093fe8c9f11cc8ea464d88e6109a2d2c5a500350f0626e857b0a2a4f14327864d010e22a429c432d878207fc196882696b7189432f44a7893e129c87248eb84f20a645ad861d000223ac12848ab915635ba829d03f1af12e7e276870f0a5122ae09588ab0a8a42ac09c8d6b173e41246bb4b9f97422e7c3aa84a52566580a824c0210b024e8a455c8ab1ae234be1328c3d80422122536c6811ae922ae09590491aea22ac3408d76915735d43478d6917422e7c23b90531af616342078bcb1a5e30f4536874908c611a427484ed225a1674a9188ab0cc60b340f350538d1635d2824d2751aee463c1368d731ee3159c32a4e8182d6077273fc58d296539de73b8bca915716343e395232a2911ae2388667093a128c48c80370896118c23584ed1cde22ac35286b49cfb41943e994069cf7101c55f4e7988e2113ca1784270b76170c24e912d0052149a73bcb7f187939d633c806a9ce701bc738d11d110a0e1a6f7cdef0a4d39be37386e5087d23be4778dee9bd74bc431e442588e213ac2769161084a128c6f54dad84e236b26f5c46308d244b42eb85a90026110a6b3d469010532d6896849d21c24e52651c30f0616064a64ec75526250ea61d480c291af11c425288d699334c6491e4c9589d2161c3618520849b1374393824c9923088400f876c991711ec0a494751842026a4cbc14f10af0a0c45c481184ca32021e3c3c7132e05f44088856990b0d7c1da4c7f89d2532a611c083265622f2422d0a1109e21142854c21850e0ada60fc4f50245306e01580450be650b2384c56109ba1c2260ac2a304ce4b92606c06508ea309202ec2390122452c02e4c058c3209b4151922b0002414c9824bff89ba48725f8c539052e1d8c3324beb806e11340304be581524c0a5d3c68f0d0202e4323811c97334cec9244b91a726257a5c1d1cf08ba2d3c214454b891e152c27d4b7784ca53324bec17b280213944be411982321fda2a2c5451ce92cb63f494768b7300ec2f084428a8b151473785b90d1e39ea58bc4dd23fa0e0428345b98b7239f42a28e6f24da14cc6b3476d804a4f743b69056952b2214459c82f207d16e62a28e6f0d1239d22a2c5451ace16e473d8239089e22cc0468cb4916739d42dc8e7b0a8a359c9368e7d089e308c6108deb004209fc03787e9152a11c446f8427093a19bc8b08e7f0c5a4e5c7398bd111652a562a28d671cea37ac2dc8e7b24da39f413f80211cee21262b983508b7339d42a28d670b72) (ReplayFast.packedGroup 6 0x14c478c4bdb84b209ec4c494371dd9291e8e58a4685c7383494b904b0fba3844436862525ea466424084af1c150ab62e8801f0a3e0b8c1568e0e85c749d40f7c5d10a3e07bc171865d9c1e3c845bb8ee685c7007c2df851f007e2f6c312809518be318c94b82291dce1f741f790d118361a2c12c886d26ae12044d3848525ea197429882e30f663c7a631c64918ce318c788817d090a218c2bc8f191c5a3c9262fc01f1c1a382494b8c1b0d16218c3ee8e131c162f7e3b9935697b7147c5ed904b239638325edcf230c963842523cf230c97099477341ef8ba2147c0f78e0f003e0ab65bb933e83df17a42e885bf0a3e00ac2e081ef0c921ef43128259050a27bc156864b148e29dc88f87e904324d5c8cc865b2466183a523d5b51c1107be2df851f005600fc04a81ef04b24be42f48f150ae6192a0f7c5c10bd207bc328cf1518e631dc2cd464b803e0d442428bdf17b605f470442ad890238b48cc87e9110629dc2428e090af2384a0f7c01f005618fca3887dd008a086417082e7052e0ab404287f910e250b43288a1503de291a2e8c51f007e174462f93230b56192c79092970fbe207c4d782591ed9317e2e8801f0b7e147c01589bf135e09641418bd518be3c9a3acc283137e11e40b18b0f038e239c25282cd0b8616ec2ff82cf16ea44b4294870d0f621d6262fc065005610745338bd1105e003478d809f0b6e185c12a834b1ebe054463e4b758a46466c8b18b752259203e5ea89ae8c971d9c2df462784c64be22e8c5d10b7e147c3138f211e264a5c82587dd0e023c9c43688870d1650b497a848510c63ca42e484ab0aba353478d462788ea019400f82870c4e4e34312864b2a6e4f0a325c62524464e3400f810d1e22317c94b8229193254dc3ee90d11e1e352c24246278c962cc4325801f2a623c8a2e8c5e90b7e147c31386492a1a31bc6358f130b374f0c0bec01f005610744428883110e40d4436870120724c54a1692f5008a080c1e480cf044a2004428880f116a17442cd884f278a138c0be537babaa1512313c51f0b7e189c7898b311e4d189e14385c1242626b431f86290c4e1b449bd8b3129f14dee0868c5f26f554de0158883110e46649ab870108c612040dc870d008a086416f87b30f0154c660d93c2aa473c4433a8f149837220c443886d0e02306aa4ec4e3083a201c42791bf0c2e05ec7168f1aa56b4ad42ad54998d0219bc7915357805640d44368085295a50b2422cf270d023c8a322c4dd10c6158442245bf8a3e16fc9ab8edf0c8a380400e93d9a66e4e129abc5bf0a3e1a2412d8645241e383a8e8c4e926ad191632291bb807e349604d8b0e8b7f191428f85bf1a4a3b8482592751db934962df851f0c8a46ec70092751dba526434582591a4946ee015806524ea3b7494b904b0fba3b8443681cd24f63b6a2dfc6450a3e496c82687df105e16fc81f8e110c4a1a443478e1323a238322dfc0650a3e41343ee886d25ea1914347867d0d2246ec31281cd0b7e17043988f188b7f49242df51bb821a54642e08b99135934964c4806a973331e45cc8f2a8ed3239c2528163038e46ec5d846458c8a147c3b48ed91dbe19bc770868500d64394242861d083a2214441882f278a21b49a18edb285a0a5c3b98d248ed3413438088870d12527424246538d124f62322c51f0c8a194c3b48e01003e43949a85521abba3842329ce091db2007412f933e8c8b147c32286252a42194ca918edd252e1f74380886d110e1a2ca16886300d617245948edaaa47413434787dd0e0221b44438691285a218c79285c91e322ca63b98b288ca7147c76c86450ca6548631280650b8254843b490e52786221444190a110da2eac39884db247a3b6aa90c5331db154762a288071701194e3478f108c8b191428f464b9e2a412c78846458c8a547433e93c3110a220c417886d285a29cc329864b2bfa02e2a8ecee10ed31da482655199dc254563478f22a9f3043463c91aa97ab096497c46459e2a19f476c451f8a3e3beca7b95151dee11c428f8efb045253e4322803f0c4a26547728bd51c0a09eca84904e97ab545477b851f1df608a4a7c8645003e01945ea81cd0a8a201477c55158a3e3beca8a8e050d023bf423994f90c4a08a432291930d1604fc78093451dc9545628f8efb29ee11d4032851f1df608a4a7c8645003e313c08682872446326477c93dd2622218a89ac13f2269147e28f8e0529f25454a8c8efd270a1fa488e9035110a1a1478083871df2217c0b588d8aa3349d4a8ac51f1c0a007c77b85732a2a4e8c77e55158a3e381477b94f90ae61ef412c81de8a3f147c77e8645003e00943428f012a2a3bdc9e188851106221c41790350e02020c042804502d60a5c10c8267273e0d2c8aa8545069a3b941419548aa2b191428f8efd08ea007c627810d2a2a26bc1418ee5038e16ac2e185bb225a063c44284850aba4b220c7c61d036a207c4178637031e07eaa8ac25904fa2a74772550d850e1ef2a7cceff29f2472c70254f99dfe19bc77e95c50a3f1914627810d050e170428f89ad1317262c31f46458a663b5228fc8b908f626b432284970a3e3bdca7c93c2aa171a3c77d55098b56457aa83c6891df953fe33e8efea9f32214850812b0ae614240a484e30a8953de3408efca9e30d34a3a8544a9db02544e954eb8152006a836c1410569))) (q (q (ReplayFast.packedGroup 6 0x2f440108f1b16ee46fe240806f06a21fa42ae8f36987b00348c18021022209940378c3d06a21fa42ae85671b0e120427493cea30724d40068d51022249b47078b770c3a43dc5e88e0b0902107470493c3110a220c4278c6f09b644a63b98597279d3cce1a59182822340b4894811124da3c9c0188f32822300c420e826500424e143f887e90c3a1f5481a87cd04aa212c98a809f02220d2c26d816b230704a42a25129a05a49b449a960f1c2140b60068d8d0062003449a8d511e67099497c4d8582d60a5c7994c3d987a36127afcc051dc13ca60f78ee09e3f1dcc2c84ee9a4c21fda0e5c1cb12e11d9641787649dcb1a2c7094369905e50941b494d10a893a8e13191c49afb1894ab24c73835244a2637c82d10da0944a56852a98930a5c3cd4a9d86964d1a0ddc1bb248928a614c83c6926b0454587811514fa096449a9229050628a477b8efd1d463b92514c115153a24d46248c731452575420e854509c642049e347e18e5e15cc3f04a29abaa29f41418ee9083a11d40328545287a0d34637871b1452113c3408f1098e729f4141922923ae04acaea811d1e2615147af84e3278631f4442949d1e5131260188115126a48a453e828304b231246be8c731d470b8c9bd4d7d97aa3c9a624cf15182a3c4a49ac9351daa541c54e893523063b5249ac11508ea210449a4c458d12528a49ac935022a0a3453e4935926a11d454e926d0c4a3114828902d189124d649a9449126a18bc3294935926a318e3298ede926b2a7493689351892318c2a24c67869622ba54ec115001a36046c28c671b1a35f49148a9d1b1535f67738d7c98cf19f46be92292c25191625185c31359045608a808d0c8a319c086875991ce1d642284c67822a02340068d8d001a045404686450cde1d9c6c54c438d023622322c115011a00346c28d810c8a362c3378d8d153b187420e86851b1e4f0c442888321024f1481a886d09b6361c98a892d09021dcca734645822a02340068d851b0210745d28065021a0a1c23d88b902562cc46c69223193219146c34115821a026c08a8a9d1daa310c6338b431dbe30547708bd11d463b6a633ca9d1daa045404d80b918ce3b7c5e88edb188604343378ee11d472ac422794a298cf00c4032826325f23b840e68ea2953b04540328c6716862a7412c95071e3e4e74018829911b61fdc3fc882f10e2094493d86170b6e3c6a633c09b18ce541c8c1d26d2a15319e04d811518ce52549368065039a40b2626c4e5189940b63478f191eeb546c46d4c678136319c3294f1f80624e7497c8f2698e74be47784c67a4da24d646d87f7105e40fca8a43c7869a40b49454115822a24d476a8ed9083a29cc76f83c709c642044428c72878f29cc76f8ed906c215140a788b904b2439430e841d090a2214441882f21024f1481a886d04aa138498a892d019e0f1a49ac11514e624d208ac11518ce312476f8ed5289231cc441903510da4c5481c852b02d60a5c2e491551df342441674ea397a23b6a624c47b1daa00c4624862525362a6456e84851eea05ac44185c9206a40e48aa9367052e42449be4c49989231ce872848498933b84a398ed4822b045449acc730d123b9c77e411598ce312423d929b022a3b9477c8ef710c62214441882f206a0524054829904ba021c0b59529049d045623d929b022a18947518863126a1212751c883206a466498a84631d45312662494ff1dcf2d4446d4c67813615146338c451dce3b5420e8edf1db24b1c05c4ee7988a3b9ca8385451e3e460c8a5c68f2295460e09b84e3089e47cca0e4f1f806247ac08e4ee798e631162a28c451daa3b6405c84e3026e31f40358d4b15323b6c2428d4da03a220a622d26d2a1649b4622854498bf3c945e88d4b1e31311662f8c449a9718947164c7d8e5215e43f0c7e1090931ce3448f1298df136c272846f09023c3a633cc670ca63b843378ede98cf151404d8c6324da319a635c4e308a64762633c67d2a29318e76a8ee11db2107430f92fd09c6442262fc25d069a317614c902d11b5316690691be989319f478a4c458d1e3bb260dc71d06b9147e26e85610a150b8e22992c683df19d476e400d8a3e07bc340800d05c63c8c3428f2518360fcc5e88f18983716bc78842e38a3e30540f7400d83de007c28f800d05c64f6434086851c262f6c70483f317a2382a5edc6490b5d16fe3a68c9485c700340f7851f0cde007c9ec8e10801b04342df82e30eb20032523c7392606127400c90e10d6a45848c14759961e071c4d788e70bfe0b34a9a875887e700ac274885f0b0e0fcc06e400d8b7e0b8c0f7851f001a197614185ec8b5f4f0c273c01f00561074273400d8d02003432e44e791061804156c88302fa21b436f942c801b192400693c3003e00ac20e88830c020ab21f9c16b0956020c1f992f4801b003408acbd11e1d003662c8c5d04fa007c015841d0a5a299c417818f210200349cf85b50b5e121c08a84e68cbb19246248ee9188a166a328c6e52a690b8e0f7851f05c619bc3428f2b17a23c7427485870b3117461418a9c8b3311e496442e383de147c33786810ca10ab6133801f005610744428883110e42040c7886d0e02137c27085b5285a166402241ef8a3e1744156865d055a07bc2e8801f0b7e147c1718a470c4a26545ed8ee714ee0d443f4903510da466498a92f50902) (ReplayFast.packedGroup 6 0x3ba69e18e83910a220c4179035273e4c541a595389a530b041df800d07723b9c6948ec91ed2381604695d49a530034974800d077234a45a8931502d629ac6c3c1490152307c7b14d7b8b76043482884810c5a26d488192b69a5329ac7474d1d84b60a649014cb7829219849ba4b1b823a1986250835522c10b061df800d05823ff49ce8f59011a29f412c82831f222c6caea8ebe858319841604c6f860a22e262fc12f057d19869ce866f18be29ac30e82670d0a01ac97486611ead317e5358f5c8cc31dcc637866096373ba45134a219c5a3fda160c031222a3fdca058883206a289c1609314877f00341df934d14422c6c60a8bc1001a15ec62f827d0e5e04f42428e9714c7221424b8a631445226e3978475283a10a424b85ab1136578262fcdaf04ce18743428a2f189f0e0c55982be9783265c0a7936a963700c44a38b1b182a35e258dc031128e099c30e8685145e35ec6b98ab38ee62a569e18c6f110528be20e84dd221255a2510c00d0062519c5108de50cfa36744cb8a2b8c4e0472510ca211b3a265c08e92e91bb2098c23a84f520a2120430b93c3110644a46374a218566026c8eb91b714f9272e397908693170524353c0a91f4e3bba176c2ed04a9156624b91e2877f00349a6940b0062220c81a92a3144e4c546e68f791ae10eae9ab87dc873712049f189a085833de47604289a2c206964d690712355066e311884e81a7003406981a50512191c93684731662066c7324289801a069406982c10736357c01588bd11060a247328625222a46642408e5a8737034c0d282c1001a0e6c312934d08e617043de91f1050a361c6aa439ba69a0a246b142c1801a15ec17a8451117a2214850941d092e478c9a682c085eb0a1c00685c111721e7c31f812b092e3812160cc8b1ae90a26a3988bc834b034c00681a50c8e00c41448b1b1cad0696069800d034a356c00f91e1225e39443ee94711afa395a0d2c00d021a0194143847b034a488ca868d1d1b9e007c8f08c991fe9069600682c11ffe373c00f81a485830a1c006810d05ea2f0416042f5850e007c2e092130f3e0bd431f93710da24ba4075912f0f261f740b5816d10da51c4761892d1a523fe44cb92b9221506960d2912e85831704909898b0f3d0a263128efd222a220c72884851a96161472c422d89021c3c74141a5a8e21f72069c00d045a1a9c14480d324da11cc0cdd2e90772396c94d8df881a7034c9a68d5e81a702742bd86250f7a27bc54a83610e960eac1cd83a5075e165c5108a2f1456277c0d283bf0336272c4f580d312a2156452082c113f92a5614587bc85130a24936800d08f62a5497483b9189d2a56559800c85130194006857b05121144775941d117a125c442888721421c045398509027a02e48268daa85130194006857b0c4a22f444290a10b821ef44f78bab0f3e0a2439084db09ba125c91e8e97027a0afa353c22d001a1a9c9368c5e8d4f0034353934d1b2d1a9e353800c845b00341168cb7152a49b4732867d1c3d2a56116934d117a354c54a8d629b0f04f474b872113dd32de0068cb724da22f444190351b0e4bf47b54d87917a2214417857b207e223440d8885214249b45998ecb28963e8c09e944d02d64d9c8d28bce996f003445e8885105e32dc9a68de1207e366a65bc00d117a220c81a8cb7269a4bf46cf4cb7801a22f4442882f2142361c2e0879f092e322c2bd91e320a508b6088822d24da3bda116ca73045a3d746cb8cb7017108b62c08485110e1c04826822c9dff17544ec4efd806244548cc8efb8902394277bcfff0cfa3d6258dc581163533861f38ce09dd7136c26e923d1ec2361c6eb4ee59b9e4a1c7ac8f91003e413413787df103e54240fc4e8389024f8482d846e9c0b1c8474b4d87917a4c448264d818c4e02e262fcf59006244547fa8d4b0d224002627cf61187b4a6c7464bc3827a04c46b54935a3463a0c88042519bda138c822422d9ba619f46cb41119c3619f472b400d801a0444a7b8251126a04447028021045a1894132806f223a22141a894311b0e3c02128c1111dee24d40888d2f1c0908b60888eff0cea0036088800d1b023bec87b8111187a3bf477d8ef7001a36045e189351c0a1a147808c5f1dfe09b411c82b3189e04349c287f11176208c3ea93491c1616ac010861d04a20a7c31b904f03f61cac397822c9c17113ca17842b0c22116c25084a90baa520a62fc935022230147024c3d822200346c0926d1df52f0e0888ed50d1e044476a800d1b023bec936950696ef220c240903510da4c54496816b09565594422c469256a2202088cbc3022224d44228c3d18be00c45bb8f21004209fc5e891bf1e31317e0888935178630f44228c5f1b1f00c45bb4d87a1d6492262fc62518be2f44a188f0f1e3130f64228e0d187a18946c38a1f0a8a1ed47058d4b1dc9361e7048bd127863c3c7054c3d8d02383a5ccc2850e7e4e32422d52100422e64422827f2b55211603787e928e221125ccd5211b0e00840868265187a01bc2d587e9223a501ca38888528622e626c3c0211dd6548a61ec26500de1fc43f488230faa21b48e28f23293e07e25e1c111001a362481686811b1618945e88d870d1638b46c74b7780422f0a088c111187a460c49a8b769e1f12049cc4b77a4da2ddc13290f700424e1488e888527862f448df8f0e96ef)) (q (ReplayFast.packedGroup 6 0x1a421785e901a6065c32485e90b5d276609b91c88f63145c013807d00ca11d477b862514e61ec42e089ef20e21f445e88dcc8f6301a421785e901a601f428b80270f621f7423a8a7300fa189428b802700ca17044f790710fa241345e88f568f6305545398625206a21b498a90390a5605ac14b85c90b821e7c4f782cf0e1a48cc3718205834a485c30789d90eea1ecc3d882052ad93bde28b8dd10a663d6a766c9ef20e21f46240808f045a1d6c2ea91dc8a2f01a421785e901a62864034842f0bd2034c2658069085e17a4069807d0a2e1a2420e87d127862f4430e88851b3232e43d28d688fa3055453388b9083a4f0c5e888851106420481a87d109b64c549698e8a94cf4f0c441903510da4c54295816b0b921544a0f49d589c627524fbc497179d2756397909c8a2f145c3448d968a2f00c4034842f0bd2034c20e868917a23d5c3d28e89003e13fe2808a66811f1204766407d80d210bc2f480d3143201f44fb8ef71e1e379203ec9f700d210bc2f480d302aa13fc03e808f271e0474018862689ff01a421785e901a63bf40aa808b0a2e0aac97e82a30fee40d44ea9045110613fc2424efd93ee3bdc77e451793ee01a421785e901a63c048f4847b0a2d3c064fb8ef71e1e374277ecf0f29c927de4fb8069085e17a426580d293ef01a421785e901a63bdc337815513ee3c02432c55d10c93bde77e866f00d210bc2f480d32412023c0cb8ef69ef33d943d28e909dfb3bf4034842f0bd2034c904808f1ef219f45988f5a9ef33dbc77390029e1f01a421785e901a6055461082b704b23bf49738f019b3e3b9c6e94efd80d210bc2f480d302aa0adc12c8c21032e3bdc01592f89def03c42998f5d055a4f0a777c8db1d1d3b36279862d08dd36063378e569a532a1caf04c4f9d224da47b24c07813657524dace5b1cba49b46ae49ab9cd2301c6b14585a006145e33e8f5a81a7003406985851a5216046278485110640d428b92e9262a396c0b5885f0d0a399a28bc00d01a616146948c4f0a2e4d3487b8d80934b4ba45138df68a2f00342c08485110640d4274848108e24d34766844f285e109c28b955d1369145e24e85c30b7612040868aad0d6a438448689a50ef2199404c8517059a26ac31a89789dd30c8c18e818b13693b3624084e911064f3c2c386851ac938563b182ce989f04346278e63181e11dc312803125d2396c2748481039a4a6c00a8df9144e1fe44388433086a12ac2e4865f094a071c3bc926a9b034ba46ae4d7ba4ea3972627d34d24ea313a694c58501a600342c0940b15ba220c0b5816d206a4bf41c68dfc9a3b189c15f4c4fa1ee3582603d26d1cc91616069800d0b0a301c974940b269a220c81a8a27262a313c9aa90f71d25313e9aa8d728ed301943b44c07801a120468e8c4f00ca12040e684e9021a301ca058883206a4f3c98a858702d626d48da8ab09a3b1204627847900ca4e1c30b81cd021a301c68e8ab1089e33847b44d1d993e338668e88da989f174489b4c07813608ea601c61702c626bc25281c71c2a09649474bb1900e20bc08d4b77890213a44d0847900ca4e1c0b184a723352c4e3129246901f0234589458581a61614337800d269a203c61c90f7168e3b2a407d40b110640d45138c391af11616069800d00621614407901516ee43dc6f24b77803e03ac3c9816d18723b3a559c031222a37642c084e915ba05ac0b693671aed161606985850ece00c45a1867d1b0116160068585156649b4974900b09d2058c2528bb0956749d46f04a9599c201ac1f580b88b0b16144d7423d8b8208f22c2c287237508f699d8311064208f46a342c18b0a15bc80940d3801a034c1608c4f1a5235ec5598a950b224d342bd80311d9a4ba46118d5d180e300c0b882671cb60acc11c844f160a28ec59b832d05b22d8a54ac031128e2ddc27a84811d9a0a5c77487730f36185c1338a949dd3165ca4093c29d9b2d4481c4b77a5d24f0c5bb8df69567026401889470af60a3c3bf8ecd141e4f0c2c885971566308a766d39d1bd935ee0068c4f1a52034c1608d7a9d0709f4397813d144535ee01889471af63a0c9e182670c3a308c442816b105e561c12a4e83982a18745178e5e9c0b1a249534d7b982a37f2694c0d30582003469492e9281639444418481206a21b45139315125a37d40b584ab09ea44a42ad4a35946a40e2694c0d305824cac627c03101a60b040068e551cc64d346b0844f16764ba49e183b9184639744418dfb02d6120427a919908be50bc6bd8426967739545988e689567220c3b9816b090213d443694050ab514061339382877f039403042c1801a0efc1608d290a022acc34482670c3a28bc59d8997029e3d84741940a9677099c59d861d145e1a146278e04967711d42bd872f027a22f474b8885092e2cec5114e05982a38147b54ab3801a0ee43448e8d011a29f412c8c150c3a1a149748ecb1d9a2acc7624501801a0efc1608d291dee003423a942f089e5074344857b021a3054133861d11361a145178eef132e053c0358ee90a02325c33045018c3a16ac018857b083a13d46bd877302d64c5490287f70ff60a5c0da908121520b3c31b8501035e46cc39083e30f893ba630e8a2f1dd23d9277bca6b0d120ee460a82670c3a3a443428a2f00d62acc745489b8c3a09ac44d4eef94d602e2775d18d1129) (ReplayFast.packedGroup 6 0x5f44328bdb1b2e366c6ce87bd004209644244bdba44a21924c6c351237e24b42988dcc90cb05f46c3807d1ac201f46af862513de1ef46a98691131a35920bec17d003a21940958f8a90cb05f400e8d8700fa025c324842f17b6496c7ad8f590f7a09644324bdba7864d8c2734579a7862214443911d0e0229dc161895682fb361c324807d085e034c0cb8bdb1c42386c5f18be702fa1214431857907570eac70e4bdb9b0e01f45ed8e550c4a33043ee886d2332461477d4bdb885e034c0cb8bda9b0f361c74d8ebd0d1249446cb4e9b82563e74324807d085e034c0cb8e9a90cb29dc0d08351223a21940064d8780fa025c6c38ebd0d12365c13f802106a21584763d1bf1b313af603e939d1aa5361e2178d87032e034c13f81a09b0f10bc0068d870c9201f474dc6890b5e386a6c3c01d04fe4e141a8911d10c91ce639c85269ae71dc48b044d38286134a6b5caad1f11353612e8baa9a6b188c3109040989f125c9444c358d024e92611c57b00192b760ad8b2a8e1b022c32dca7d27520a322cccd4d10c506ee01881ba8757352c035407d80fa16641d585d110390eae1d5807d0b3230d41cbc38d015213bc0b18b0f08f206f40e280c10a4e0e5c98143ab80fa16641c6816b0cb60eac2178add17a216047b186458f4a00322ccc069085e1c34611870d0c8a2f4434085988c8b463c03e45998cb6013c03e80790e1a325c7b081c70c8a16ec342912d00d616342cc4ab38fee201c4178baa8e1b1c34559807d038e16ac21789af04b201a408a80d29567196c1d5807d00f23a3c8c787b51ec51c36559870d186b01a42178c238d02034a5efc12f02da289c5a3c34d17621fda559c42f0e1a003432d83ab00fa2c3c559808d168e3a3a559c3ab156601f2386c65b00fa44fc03c804f1ad2196c1d58d9d006201f420e866f0c3a1a146cf938900d636642c38b768cb701f461c85330d1201a4386865a975705b41a6812f02351c361d5807d227e35dc8c787b51bb1196e217870c875701f431780270756196c5ef8bab158e26bc12c802b1b0d2f7e0b18c2119361da25d5c07d0c5e009c0b18b43161e239c25281c70ed20154a3080c8958f058c6108ba90ed1196e21780690cb61c3634780d28cb70eac03e842f227e45321d5d27500f908163a48b8d1ced0456015905f0fbe207c7b6407d87561a0432d81150756081403e842f08ea4ca4006870d1172203c12c915f1ba216ac510c2290fc51c36095814902c23b0408e816d144e1fdc3fc8807105e1c0494b8dd1011a29f412c93b08cb708141d5870d022b0eac102807d00ca10bc23d8a730cb630849148647265204ac0a48115085e457c31780270cea28846b88ec3186a007c64c822928823af2510c16d144e1fdc3fc8807105e1c0451092971b4d288613193b0908b007c0b687b18452434232dc205075611ec32d842f23d2003433a868f0d163d7403592e91a963d5a32dc47b0756081403e842f250e457c2d587b102aa026c32d8a7c8f6301f423d842f22be16ac1029287075622e432dc2590d1e1f8c6cb43ab840a01f4034842f01a611d49948f5907561a247fe43ab80d210bc0698475265201f450c8a731dc9081632d83ab14421ec4340865b011a4e3c01883ab0cea2884032842f023a11d450c91d72baa003409588bd222a308c1dc88831d8e05ac767903510da120481c892d052e12ac42284810f3611bc1028ed091bb11d4032842d034a125c315850909b611ba3d8c031085e2864006911518460ee43d888bc8cb7196c1d58a21006201f421784cb001a15ec45e911518460ee49a6888502d611d48af85ab11ba05240b08d6b1d06519a46ec68128ce411c6ec465b80620eac33a8a2111ba196c34088630d1636747b1806b20be1f745ef8f6e8cb7221c38092970cb5237634783ab80d210bc0698a1900d210bc06984cb00d210bc0698a2100fa065c1d58d9b1ed219bc2d743aba8562f4446e84850af21a2480b8ddf20121dcc1d5904c944301f45108bab0062288433a8a7308f610bc32391e9001a15ec45e911518460ee4441816b206a236c05c8c4f027a1894ab291e91a6a3a2c0a48ac6975700c433a862f004e11ec032842f1756308491493290292045488a83b9269a35cc6bc8ba11932457a5d5c68f14e602e413180310cea2eac6c38d9e97571a2c03580310c4a352c5d588631b32361e114801f2312417a5d5c883110e40d48cc8701262a118c94b816b26ce36640bd8d68944318bc013847b006201f40328069085e034c0cb815523d24ca415b82591442366c64d915f25f216ac7b584e70fc632644319496944300c45d58a210a664be46f04bab8af23a6a510c53311b6378c81a8d4b1106218c6eb47b1910605ac81a88db0d02361c777470d8d1e1a047ad465b8d02367228bcd4b011e1d6a102c4db18f901f6034842f0bd2034c10291e908f6117c22d808b0a2e01f40aa80f92332220c242855d27c2079c1fc93c31eb61a445e88a2120090816034842f0bd2034c2658ef714e601f4312847b0f62145c0138069085e17a4069815500ca17044f790710fa208149e18625110a220c850903523324c54231816b232a42b42b98baa840b2abc03e862513de17043cf8a730a2e009c034842f0bd2034c0aa903526ae466498a86e30e1a48cc32d816b04093bde3d885171dee3b9c6ce4ef780fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230c6a289851a39230e067807d17a219bc72e48018cde19e47354781aad63962031c801085e033c069811100fa018c6af8e6301221e0472993c317a2220c72d903525fa35f473240e3a066038a3c0c07d019e00c421780d30f02162469c8e2f0c4e39943128e2d039a399c2bf89148f0301f45e88e5a80c72004067807d00c635843c08d5b27862f4444189b5206a4bf46be8d628f0301f4067878080c70444067842f01a6200403e8063089e49b402e8b3a80c7200421780cf01a6044403e844f24da017423880311cd2018c97c4801885e033c069807d083a20045e88e5b1186394c9e188850c3a32e461f48c3819e01f45e88e5b085e22c68c780d2900310bc06780d300fa20045e88d5d1162463c6ad48b180fa2f446ae841d2786221430e8cb90f4a353a400c44f022210bc067913b01a51a4e9d391488a6305641fc92a8819f0994067853100422124037911d1ce62b7c7fa91bf1ffd180614293b68a63033cae98d2f04ca10bc00680210c02483c2984601a4da299a298c06f0fd240d498a886d223a2b7c4c68dd2865306cc07293d484a33e8c6a18ef2819f0994067842f047b38c400640cf84ca08f4317802102220acc20e806f06a21fc43f4911d104640d4436803115be14ac4969039262a180436f8203019e0f242bf8693118622c4400876b03f20ca40fd423d847a0994088920f04ca008403783510fd240d44369315125a51c429882511bc246fc6eb425180420d4403787e9206a4c54436892d0a6214ac2e4816b20720a5ca38855d0566013c0488251237e0b3c8048d330d0a40348de91ad196509468c7900a847b0444010823d269649b4132806f06a21fa42ae903510da51c41289315125a14c450e91bf0afe377250ec57f1bd108f6088823d0566013c12c827f04f60474238815f08062f4447384a5038e463c2e185bb0c1634dc89682e720de14a40eb95a7005127e625289b080c7024411c844f13f2018c21381ed017a287211ec1110566013c010806f06a2299c90787e90aba51c481a886d20724c5449682970a6208f48df8dd9178a1a146ee8ad7881e1d1423884a502b22dd2533c11104720244010807d00de1fa481a9039052e54ba02ec2b3009e08e417f805c84a31704159804f081e5664924952d267508f68c78dda82fb474442f81592b4e061425e411180fa10bc0be8111047a034c7118e1f14ce386c02f93c31c3a22143d2825094cf01f456b8d53005601f45334ad780fa49b47028e20847b04440be842f047a3dac0108ad71eba39d46cf9363001a4cdc6a289711ef139d67ae802124da3dbc70ac27f10912b5e088817d047a3dac21790f71b3e44e49078d45001a09fc13d8f651c2a34e405c423d9d7a08f4088842f004239d40068ad71b363d6499b805f12e23d843d28e8c9ceb16042428885223a4d6c89c8d9695af19bc0108e9b0b823b1c56b920f04b209ec05c94211ce92b5e02f85731b3212143d2888515ae35a2763c07d1b2e474c9074ebd847a044421780210cde3af40068ec724da3cbc7ac4ec79e5e3d6a75ec111047a19bc0108e9b24da3d6402f8573090a3d84442911d0f4a25c47464e9b80fa3d6c2b98e79917e0d4211ec42f047a574c0064e318042554211ec1111c6219bc70a823d2696366a11ec5c1073a19e40359599047a4922718c1112bb210bc0108e312ba20032718c0211c6209fc13d80b91cf23d8469c8f689cf3057c1ce926d1ec6327c2c48e789c634a0c56f49ab82b22f2a088c67d022209c4010817d085e26ac6c28fff1ce60d44805855d0b0213a4837800c9357496c4d590f70d1249d46f249ab84e2496c010868906a215cc6e9926d20050446088817d0cfa01f4732868924ea39a2088c17d00fa044403e8573090a2214443882f0e024134344903f1355017e02f8573090a0f3444148b391661fda70ac07d1b3a22fc9074bdd8c4a4922533cbdd231e38723e0c7430c790fce00e861282fb05f41f987c1085e299c9128f6917a218947b085b7012630f68c7800c94cf008413f868917a246fc7b047c187e605f403e842f01a6387c9ce8e630f82463c72d47c180fa1ed43488df90f82399a1f9c17d21ee0fca40bd40b1c6222123e0c4ef0c8b051c5e543f387e619140108265267e2f447634645a44a0fce0be807d0c8a354c1f98e210c4a1ef44f7875505150fce03e8bd10d0a38741f9806a8c8b10bc069807d02fa1a243228781a4ea3582322c68900fa025c0188221209a007c86887dd02d640d4436808525ea0a5c25591450c8a18942e089ef26ae492439e938b0f02205c3e04645a4f639720beca670c8a05f49128f5882fb1914533817d006249b461e839d19263d6c9c287e9206a21b40429315052e05ac5e886851eae38540354c3da4da01f497d88eb17a200848df8ff68c8b299c773864500422f447b0857327860d44442827f223a3da44b88473187919167738a6702fa2f44217926d24a23d8c9e18021110a44744b8935b0c8a3a3a70ac4810ee6233416788650b9246c42ad4d878c4a1e6a6c2c69728ed2f9e8f7879a969f113c2158b4f284e4582533c17d00fa10bc0698be71c3e386c9368e2117a2299c70e4be782fa01f47738e5324da4e7472a443790de228421b4be3806240d443680851b0a4c525edc5ab299910de21b85350b923852432c45d09e24584a17417d9b0e) (q (ReplayFast.packedGroup 6 0x125c0188059119e279c3fb83e721423c142af8b16918b2b7404d88c49a3b0acc9128c649a3709bc23d88cf05321fdc3fd882f2152093c1a68eb525362efc7f08f0702ea1594a264cc386ce18f249fc68d1fbd169e09d893e892713ec2d38493003525a658489690972123c23741b782d206da659c06729d5319602c8e491c32016401888cf0ff221c48c28c3f9c8e352c6044c1d844600c446787f70ff2207c43895a503f1306668d86629827361c3b9821321660aa42aa831b1275304659e863c97db019c979846e97a301642178d591c9208a494b801f0fbe207c0fc85ab2bfd1c2e385810a96032f445f68dc487032c045838381152d02ae05592f08e172a543858ed6981715dc0758a6898131a347274a03850a042a2fac9ff0bea280a5f6cbd1044636525f1c47b135a4684368870f0eb52f4611082291e9d2f16110926696eb1a045f64b41980a378259dd37324c52cc645581351e712c4e09a88aa8fd700743f54adf88060252533c66f1b3928766cb868f1b9d26d69b0947e934b11a45f1498d8cea3e42094c463052e04a2440c26926c201c23a2c68f1ff91bbe3478ffe8dd704ec09c8f9482fb03e40be46998d1e2d022f9c16b02da4d4a2adc8d721b514be3458e58896713d491e449b8d02395224cc68b1ac90eae30b919883ef1de46d4419b8ac254ca08ad09120d903de27194d481bb1a04732407d8c524c5a031c49b0932224a02cc0dd00c601f402c868120962f440cd80f71cd2397472a89b5148d03de0cd8bd10756018c02c92970fba40d481c829710da50b42e4803f01ba17a403e842f01ee1894331845b090239444ca82bf04c6542408a40f780c6016482580dd00fa56cc03e806300b24a5c82580dd08e62f4472f819b1cae1f7481a931502d621b497a84ab0b0e1d2444086430c7a16ac07b419b80c63e6402c40f780c6016412c811480b30374031807d085e156c31780270a5e13f42b98485110640d44368745075601643128bd1262a40e4496852b233205ac14b84ab0b92116c2318481059e30243458e61268a029c00689a5212244348ca40a78eea024407b91bd046a08bc028894f014e038a02cc3ab0e8a018c2978573090a220c4369035110a207c06e807d083a10bc5e89315207251bc496852b01e2397c0b582970792305c25984ad0b96173c02c800d166637f427a85eb0be6066c4158e3304c607dc17d869889b31f3c07684d889c31bbc3759040833713840cd405982d6397c2b980910d1639b4207858b19660b9402c8a3a875726345e883aa931b01f403180dd13191d162978573090a220c2ad80dd00fa1d146b1862517a255946ae47b58d1e354a1d5c55b00c61a2c1d5479582ae4e9a1d5c0dd00c601f434783aa8a5f156c06e80630bd201f4217852f1ab611443a28d6317a235740e68d4b1aca39f437689a88c8b19d46b1452f8ab614bc06e806300fa1d1472b868b1cb2352c5e88e508a5f11dc06e806300fa10bc32287b50c4a2654345852f001a160450e81cd2536352c2408dff070636a40b6834d21221de44c9879512952876217852f001a4ba432287b50c4a265401880dd00fa0afc1318a1f1bee2acc992452f8c8a1ed4031868b0c4a2654317802708ee037403e809117a228740e6929b1a9623246ff852f070528766048e610e9225ac207858d198603da4b5c4770e922c4c2c68a1c8f6b191406e806300fa10bc33a868b1cda456c00692e912d6397a322c4770c5e009c06e806300fa10bc33a868f0d162fa4711806b1a962c4c70e85c50b7a4ba43da912d001a19146f64a1d8b8a16f4211942892ef0d344bb498d8cea1a3c711455b81ba018c03e8a1d131a19d473493c317a2220c72e903510da4c5481c892d0a5605ac14b84ab0b92156c3b98a478d1639aa2adc4810ab611a43344a1d81ba018c03e898d1caa19d43458e691cd651a44dac85f23a205ac2558c6526292636340806291871a0471041298b9220ac77c81288a63024429847458cea018a2d7d2cf280d14be83a852e8b3711cc8758b1289ff1d542398405268a32749ff933a89cf11cc3a4858d216e2e3499e8642881b1274978876f0f861f1c156c40d0dfd04469c8933481bb363c03140db8b8a16f460840d38ac20d42067c8ef0a51018e03e842f019e034c0cb806301b6302c06e81111ca64f0c3d28df909c64704156411982324c52088c5af01bb036c03180cf00fa351472d40db89fe018c21780cf01a6065c088874501b6463c2e084731186352c24086250f7a36a44f782850ef2485c21640db8e8a13fc031842f019e034c0cb807d231e036c06e94310d0a139a06ec07d183230742cd8e5881b7033c21780d3032e018c3a28111056613fc8c7801f0056013c207858b2a5a230c3b98e2d11621f2423487dd0dee232c06e8043008a061406d893b01ca0864aad927d05bd230e03e8c13182e166c72b48b189023cda3a2c4ff00c6044421780cf01a61d148c785c1005601f4a3993c30cf2396431395831c551d16067807d0e8a51cc9e196068e8b13fc2d7c42f019e22c227fc063085e033c069819700fa13fc5e88e51166216ba273c4e71ca913fe067807d11862f446bd811100fa033c72f8c0900c6007c01582b3085e034c027841d0d0a3984207858d0e8a263427f8df6931b1634238814709de4ccc2938e7f148d230e031802b0222) (ReplayFast.packedGroup 6 0x51e23b812900b218940a38e1900ca4e1c7a687b911b6365400f91e1072e3b5a3dcc059028e189423b81291c3201949c38f4d00623a1c92287f70ff2201c43887b90e6236523dcd13f1dae2d0c79d810a828f11dc09480590f724a6c0a38ab300b22a5c1cb9354952f35644bbc01f04421cc490a93dc828f11dc94d8059028e391c46dd13f26a9051e23b929b028e4d5402c92e91c0d051e277847700b22efc0a38bcb1c9e12bc2b4825b11b6338414c87f70ff6115c41788a50a6e093c0b5834b02491ee609487b912ee3494312847702521ee44bb8065270e016454b8ab38a66370a54bc1290f7225dc02c80b315ba042a059c0b31407096c51440b380b202ca4bbc0590a6635623dcc12900b225dc89f8b430216280c4b393150ff6229412e8ce10532115c1e387b90a89280e02c812912ee2d0c085862508ee01949c3913f1d663c141378ab3152d25de02c8df324da392429f8c3e92cf05d49fc4129a44a04a229fc0310a7d22c60ac832b1862036a1f4c28b131104a602c83e91dae04a428b8c8f009e10bc45880db81f20564ad384a5038e12e406d48b188ee01a43129387119234e4828907502163a1c145959712ed0fa602c81290a2e11dc3128093270e4ba47a6412987d201640948ed70126365400e862508e622c49c391e11e9922c61f4805902523b5c6ca801d2586076a094c8b1014e11dc02c83e91b2a10bc3128241160204a43ee886d08a21cc44b38a02916349d44584a03a70e3d32458c62513de1c843de825900b20fa46ca801d0056076c03787e90fda1fbc436870111321cc40218f4d0f4a3a1c422c13514e91fd607084be87d351dc3f487ed0e020fa443680590c4a46648c284811b8508be117842c8dc71e94743464b8152050490d41db80b23d2c02c81db0a2f49b4053422f8e1e4dca0edc5331b8102ce2998d6e814f189402c842f014e33cc7ec80b31b8200ac0ed801d04524a5c86887dd136640d47eb817b25463ac460e8f0283b7029c02c80b303b63d2c722806508f629cc143922f0216488c9c68f0319161b3c28b8eb1152e3f5c3fb88071e7502ce02c80a7006202cc758822f1fae14fea8d9244845f029c02c81db1e96191c72280b31d620514781809104ca3f6423980210c4a12046a591991fbe33243f486ed00e628440998a02828b008495040b3814e01640ed8f4b19ee11cc94d8fd7230a4ba443a8f030ffe024407c8141262a0fe474040a783b601642178031009e051405380b31366008458b80210062016411794d70c9635ba117cdc31a363aca094c0591e9e4a5c6ca40b38166189442240b388e64a6c0188059004202cc7f093ed1e0d02ce0108473253600c402c80b327da192c6c140b39b863c14114813b2325029e02c81db028a14fc0278129045e0244059945b0fd240d481c82970c02042c98a816b10da24b429584ab0b920b3c25786e3014e1fd475989230b1e43d2059c625090202cca2d422f806201640108ae30fd240d411790390a8a535c14b8f050be222c2571c97126b61512094c4732536051431288450251294e60e87e8908b00841328c1d27a504a6094959528b504a605480310c4a0164782802102764d6c94f87e902d640d44369199207204a4295453f88e601647a7853f1d0e04d4a6484e318b63b5c7a680f91a9601ac66485750dda0084036921d0fd21fbc394886d1132042c496850902ae1314529454d84d24f2229fc05925363d3426e84af230a157c974887310ea281c76b88a50ffe05ac29a9039239e1d8c14b8463221d05160ed804f00620164217853f0a9a05144d988451c923ad47f08a73245e05ec0858b1915c5211602c8845245e37cc6ac931b1c8d2116422805918ca360c98d854498cb00c402c92a302ea1fe438092971ab235bc5398131210a3162571c34d18b1211602c8dc31d66211478249b388e6457c2de862509024f8459e877926e61144326414580b2051472487d3a45e322a0a2c4732536189402c8145245e356494b8c1d0fb905166458e071ab20514723454d885e14fc239915f03b6013c02c8c8f18ca36545808065003e4f748688c990fba05ac7a6903510c205ec76b8e8725e6473a29fc4730c4a01646a287d30c8e39246f98c5b1c8e12046a58da91c9e4b042ba86ed0a9a0244520891d0a7d1536703859702da26cc571854d24791f4e23981db009e01646478f4f18ca34dc0328a7323d2326476b8d4b085a1f4c2bb806b0e16105c2cb931e9a8b11cc02c929b1a6e191c5fe8e470abe13749748a071c0e05ac04880f902820fe40ee4d3788e6076c02c8c651e9a47a468ed2e91dad346e11495128e6711cc3128f931b0e32640478733085908be81a8625033f559454b4145803e067a056c09108e60a144b781450c02488c1178235054e4bcc0564c1da06a466498a8463188d2c5e75a94d71fc12c1e09b834d160b05ec62c4a97806201649518a271d6524fe0b68c588bef11cc91145058aea44121c0d2330bed076e02c81db1fb2016401888cf0ff221c493d8fd71a9624fa0edc2b303b648946328059006229cc08585331a3637120edcd1d08e60acc02c842f14e6042c58b920923d2055422882411602457c45c8a970c762c1c1c0850503b62c1258bc05914e6042c12e8b17044600c44678c1d13ce1fdc00183e72a392c5e111805914e6042c239929b179e))) (q (ReplayFast.packedGroup 6 0x40747be43778c8e029c015837714f60a140a584c11c6e3bd47d682650aee04ec551859108e64a6a260c00d050a29ec015862508e641449a285910982099420644c196fa2a8c206813b1f761a2c7e0440d9c7a1a2c72143778c8e029c0158625047e0c2471b810b1dea008409c80730fd21fbc43e90a9113211cc50f90511f5a532c7d7817523fa13044944309814e0034015862508e6287c8288b7d0caa389c71c8e3b027a4f0c38481751106223443e881b09824ee211fc2652b71029e55c80a6815b124c27d848f1d39029e239926d014e02b4225803708fe199c235917707aa39bc24e8a4f24821b0469c88c90516103415489c906120e7411f8376881b1cf4145938c815b029c936802b015a103479e8fb119aa336417c8620881b49b42068c870d1e339a206c62f004e04a217ccbdd12d616343a485c5081a1932056c0a70c4a26541b340a7a4da029c056844b07aa0be407c8309047e43b2399c3d50d8341ec300d0ed047e0c3c25d42f988e62464333844b006e45dc2de847f1cde440c24483d524da03e486190ed047e0c3c19c84bb0bca4c643bc94a7215502b601580a70c023cf471b8fad004209c403787ef113200ac9368fb1044611cc0568faf25363a94271813505f218863468fb685f3120423986250ee62cf4661879e815b008403787ef11321fc441187e901f202b409a8ea505f255fa300c02b24da029c3008f3f0d1e3eea0e5c1cb27851806697802b24da029c71e82a58d1e385a057c44b2422469c1ea9042814f49b4239802b012200f405392411f5a334c66b8e371f6233640108265054a4a6c7528601050a24040574601826a01bc3f490310fe21f5493684730c4a042c1a68ed31702095408d8297053e0a8405180a10c42188c0b5879b09c21ccc960891c854b00ac92080211f5a099403787ef11321fa466c8faf054a042c09f80ada03a47f44798ea4814f49b4239802b0c4a49040538e391f760084132806f06a21a2c3f485671f823ee49a2879b118e3ddc14b95031d4d029e048926d007a189401580a7248211cc056929b01f2102414284032b0a488c9c68c7520522cf2204cd2f1c4e37c413193c309c60d3409b888318fa503c6248e42815b00f4312802b014e4f8492082a5015a1022152c091007a11cc3129345015e163c4918914814f120423f80a71f72576471c40a788fe12042338625054a02bc0538409881215c415f8e950bab04d42cc4571804209ec42444099c4e38ec6f8836d826e1662152cbf519c619441328561052e0db424242358e420cca056c0f90c4a4f84048847300ce02b45f6864b10b60504938863d081208d4860849703ba079c26d872105ca008c0b5855d0a0e0a5c44a9035011102be0488473050a2e64300896f24460a9411a8f73015d029e054885b0282239421180a68a2f2214850819a886f1204312858b182510be31e872103350fbe3128481156a11ba1cbcdb121990d9e07c81c7094a056450d832f01910bde11a832f23f61e7a057c2a72ab64bc48a480af00350b4e3a58e7a856b05ac5034129a31e036a053c45b08c64c0c31e402b805604a414382b5135e029a15ac1292a1a00aa094c02b0c4a04a44ca80a7033f0a143de412980b21894094819f014e0bdc7228473242649b44f7929b1ab2391c00f84dd23c21cc42af84af1c0e21cca1c88a5015205040b5853526060ad43b1846305a6199217bc19f014e04a402c810b0c4a0d9c890847324da27bc94d95970e42470c02c807100421fb43f7870111320bdc782912f1b850d9e0538059021600ac159804f0c4a49b42e089ef2b2e0d9c095813f19ee3704054879f2606118c27c8da926e60fbc91985d52bdd0d9e038862514a50bde43680590e62097617b8dc083b712bc21b41bb8ae2448a0cfc129028f1294360412980b204a46f98147014e516c3f4886d00b21894ab2926d1ade1cc4759414780b2042c0948df304f60084312814721f6151403987e9206a067a0a3d18f028d0516018893e825300ac0a280a70c4a04a424092130b8227bc3cf84a91a96420c6d4412980b2042c0948e471c8a05ec1a6813700623162094c0590216565c099805902523f5c7c0945b0fde22642e089ef06ce1e7a0a2c059021600ac312814509024f8493a81bb04c62f442988bdf1c0d06ee02c810b0266565c0dd8d7d0fd106ee0108072828b0164085814721f606ec02c9597028906ee72391a91c0d051602c8129028a3c120a3c059085e49d40a38df31d663ad4acb80212a3e1fa43ee8073252e22c4455414780b2051c0188059021604ccacb81291fc200847c18072828f14fc7234129837640740018902816704dc6f9402b80b218940a380a70252019423d8a7301660e74647802b1e9a1204047846f09e20972015c059072e02cc6ca802b0252051c0ed862509ba1cc42af84af287221cc43a816b114a1ffc29a92450ec63a1c6d4846326cd02ce0a38129072e02cc312847b14e6029c032848108de13c49f0808f085e270412ec89f1d9902ce094839704ba322c0948a73072e02ca12ec059028e04a4539810b08f60e5c053842f0c4a41ac12e80b30a2e0d2c62e4517815205548aa88af037a118c27c84f727c6270432586d9061a1ad42ea8c188167016408580b3156504a61cb812900b2189470c8d59005626443ee886d0e62559472343978a2e) (q (ReplayFast.packedGroup 6 0x11fc31280ab1aa205d4557903510fa2fc404340ab80a6033453f8d5f0ac218bc01384850156220c24c847308fe18949f093451aaa03146a7806717da45bc911863d0e2213dc16682438e861ad40dbc5dd0cc5031609b901c8157014c0668a7f1abe11cc05584990c4a4d14af840ab80a6033453f8d5f093218bc01384730c4a4d146aa8a7f1abe11fc9f080ab052e03145f68d4f02f604dc0db40c588e618949a2847f27c2488c31e879f05961cdc9b985dd07022d6a055ca7f08fe18949f086630cca46f42f085dd0ede090c1a2833926e60314055879e83970a14a1140cd80a600ac06681cb28ee1fb43808d85198236d20e5ce3918f6355a066c0530056189416b802104b6072c6da8f3f061a3eec0128ea719be336c312921313de0964142872100de3ddc3268ed30fe21fa4099834d08260d4488f885d206a0e2c066857f16910c36239830c8397014c01582d70396096c206850908121afc74244098d7e189475584091d5114263128db71b2636e4204d213050a10220e5c25b00420ba40e54411804a249a0e5c02b039635b2206c02b004218942068db51e7e3a9c012817b08e64a7c18681331f763ddc1429212881b00ac010840d0ac2218c1a8888504b244744b887bd1d5510360108863110a221c88e870112e201b465788aa84b757640158d2f04b50c360128229223e1a2c13d8fc1268a3dda16bce171aae38e41868e3d004a189416b8df124260a14713834d026e2c142048e3a861b00942f4905f255a1f742068e3b05ef40d48fb8d8685af11cc0128e390c4a4a6c71d92ad1c7a27bc2e0872127862214850819b092e1e7a0dbc34d169506a69368f42815f39243768e4e80af4e5c057405380ae4b7402940a782da32fc03a8ad880a7015c029894d0bc9014e28481b700ae4e5c23f862500a634046818fd91c92104423986670612042c24b8eb504f6138c2d34053906a015c9cb8037014e112c0298411009e00f414c893701324ef4482405380ae11cc3338037089645dc244847f1cde0f5448c9397014e06a40b482d7291241ec02980990619014e01e8ac50ec2014c47c42d7836e042c02b847f089639bc01b917708e624642de8667014e4844876809905ee0b5c16d803d271a0dc43899102906b189402b847f00ce00dc2398937106a49c2284c0a7036e3c0c6298c5700ae11fc01b862508e6199c48c844b0bca0c2424b85bd22ee381c20891250a8a440c085935f09c61fbc44c85090a1a15d4390855f1e1a3c146c38773011e13cca48871e8e6720544098807206a4f2a0dbc1b70c5e009c02b85e580ca1ccc23f844b1cde1792399c62508f601948b78647272e00dc333844b09161ccc8bb48359232112c73792f28f73001c94f41b780ae4b743178027082206da2f8c02126a1094ea468d3e836f06dc02b80a704a618bc01385810be118869e18f2f1106000447045f188fe00dc31284730cce246422588890b7a45dc73781a902d2440c2f288f9127a02642cb85f10e6e0b349c645f9aac218243e241b78c5e009c0db841180ae4e5c23f8037014e11cc3338919089616f48bb83d51cde440c5cc809924220c3682191a6836f10440538057036e18bc013847f0c4a11cc22588891cde179474c830c836f18bc013847f0c4a2f84239891908960c240db8c9889674b7c65944118c5e009c1298057272e11fc01b84730cce246422585bd22ee0f54737848922062e64360437784f60d42129c62f004e015c23f80a70c4a0ddc0d4825306110dde02b80a708fe00dc225894522ee4b7c21e830d889618bc013847f0c4a4f84184816912710c262398bed1231015e936805685930c34208425b80ce12cc7dc4057814e00ac1bb805705923cf47d88ef505320c24752825b1c6e2a6c5a18fb71f5a0fb42c194b684b700ac7d8829904b6189409688350d1a3ebc7db847309021dcc3a58c108613088c14c825b0056512c71b80210d1a3edc3a5847300561894828863d1f5e16ac0ba81f920aa021a164c2c9014e003402b837700560c243478eab02da0a6404387f7223a51dc5398e3c8613003431780270056321c04996030c410b26053805706ee00aca2582c904ca096c70b42c9a896003401582c91c6238f2164c68f001a019c0158581059256a40e685951536195470b42c990923cfc442911d28fa512c70b405786ee029c015830900ae042c79e8fb11dea0f9c1118299059220ec41c911d100e20bc81a8bab049e2244752834b24b2021c71b816b22a9015e015837700ae029c00685f90f723d0c7bd8eab07ce04bc14c8b448f7301943dc81cd0d1e02e47a084c11d091ee634786219e7e0ee474245f980560ddc1848057014e003414580990f72262420b8a9514110c26131825b0171015e18480a706ee0034312847b20a200acaea881d02922f3c0548591092e015c7dd8f431ef650ec7e1405796fa2e9c02b813d0c41015e561805500ae108c90d80c1067a17e2424d3c30c431a3c79f4309805608fc1844377814e00ac32383770c4229ec14287b91c6e3a9477a8fad004204d42bb84e3243a1c84239938c8f730034ae98df1077238e2310c3770c8e029c015823f0c4238dc0858ea51dea3644010929c8c4300ac3238377014e003411f8e310c4119363f490310fe21f547538bab1eed18867138df1077238e425284c11c7628c420644c1825e) (ReplayFast.packedGroup 6 0x11dc31290511ada3b4c14b868b1b0e36fa08fc199015618bc013805300561894324847f260a08145cd8d4f023e17a493485d90f56197c17b89a3001e111c434819d1aa6025c60c891b11f624240fe82070ba605dc47f88b5043e510a0cec47f0c4a176432f87ab05ee003c2238869002e268c9828d4f14f60674a628d5d02f6252a08fc2050332014c6af811f0f69093e0e6828b12c1047e0cc8053040a18bc01380ab14f635546af93051a9e2e74131834d048635740bd84e504b60a5c12788330faa20243fe811f000e022212dd3051a9e29ec6aa862f004e11fc1a68b9d0c4a198c88785dd2046096c4a5898f211a1a2c4b58d6484b711fc23b862524de49342e2912c848729ec31282a4840b29fc055930508fe0664317802700a6081404b95d905960734274890d05ae34e47748755039a005427484770c4a096c4ba84230b8a16f42948243073251b216bc26507e90b2e6cc868f1bad081601080ab033218bc013805314f60b2c1328e7304090b2e23f862527c20a960e684e904b60b2c00a94910b8a16f4121873d28d908166eb826506a21a2c2cd8ddc833302ac0cc8345054a00ac16b8e3b004a18bc0139115001a0d1c6f8817b265a15742b68159040a390a1a3ce3b09de159c623932c85af00ac5fa862f004e189416b81cc854b0d140cc802b1c7a0a940cc8345005638f4114801f27ba1f7c40f80ab08ee014c53d823f2a123db21a2ca7f068a02ac9828199003e11dc02983470482025c5e288ff24de13b42758381100a2f621c0c62f004e4d3a1a3c34501560664029847f0c4a4f8453d9305003e18bc013834704520be434588051bfd0be6296930517ba17142de912d149e0be404a818d213623ec0b790ae868f007c6fc8e2f02f650041a682630f261fdc4be8bb101ca027c0958952868b06640558053068a090404b8bc511fe07342998e1c868b18bc0138a7b068a08a4012801f27ba1f7481a8085052e0b2c15f8263075a1f8a1a2ca7b260a18bc0138e5b1bf238bc0e682cb04c60d34a4894b8833302ac93a819885af005c4f785c10e9e1cf4a038eff267106660cc80ab00560d141c082d7068d0e0600f8a7b047e39ca1a2c1990156014c01583450482025c1a3822911fe07343478f40868f0b4c7a14345833202ac317802700a600ac53d823f14ee1fb438089b3003e32bc7e1419983360662186d4011d190b4e012925c833302ac0cc8053012e11fc31780270056189432482d30bd249a42ec8b5b0f560bdc007891b1346242415484470dbe07f410388690ba623fc47d88b5044a4194132841285ef18949f0847708de50fc5bf8bdc85a702ac0cc8053012e090416b82d311fe0884a4b809304ca3b744808d3905150b4e23f84770c4a11bc0e684ed09d634cc16942d784ca08a482785ab17ba1a62169c62f004e3d849788bdd0d2240320ccc1990337007caeb41998c5e009c0cc825b0b5618bc0138199039a003c00b819d14f6066c11491de8597096c0e6801508fe18949f0910f0cc61de42ee85c50485096e0e68017002a11fc31293e108ee18f43a7873d0742090e27486b5096a127424a419d88fe18949f092690bb20a9c5ad8317088e1de4118955b096a227c3078eff0de9066e274847f039a4c1423b862504ca29dc3f4911d206a2214012848522fa020c2ae829702d6155c6c386630aa6424496084391352263c3d38da0833329ec15982bf104e1fb4380801f195e209c88e88850fda1c043f49035003e18bc324802522fa4f748ce8083052e07fc11292691a6234b43ed8932819b1a3c05c40ab80a60334055819b033206741328f711b9906760ce85e90042287423982430d163752121c62520a235c46c39345052e3b4c6d3419d94fe373a0ccc0ab2bb202ac0cd8021019a11fc0298625004a06642f4822920be464c868911f0d161f74380812b02d6096413d9035110e45f424282970aba067433185e104b6361c34c8f170706100c121425b84b63fec15f847326890666165802524ba066453f8f58833300840cc8a7f0c4a11cc8288ebf26da15fc78890011b0e0b4c14b8ed31f210666010848506a2220c443819904b209ec81a870122fa4f7414b821924d20b7c78884031f210b2e53f8ff484b71a3c7ab41cb868e072a121c1e1068a0b7a116c0210c25066e2b985f10157033402980ab1ab600940cd8e51045a394c9348297010a40d47be422d83363944012801f180211fc31780270c4a08a482f90d10fba05ec81a8df5010a1a2c03382971cb249c42398bed27ca13e427b82428337009423f819b1ca649a42ec829716b602143b987808337009482f87dd206a021414b8d870a5d03162c889fc8157033405580c5033629fc63d8e1e833708a400f802527ba4ab434786990fba0bdc70e40c580a603340628a7f1abd031602987b5015702ac06680c5250229fc23f862527c218bc0138e5b004a4f0c4419035010a0a5c33186650bba1de49b98fa125e21e7a062c4dd0ac2033453f84730156007c23f862527c218bc0138863110a220c850903510fa03140129411280202146fc829717da199431e87630e4214d4262819a818b494c43140ab819a014c0558d5d0c5e009c2398a7f2536357c6a785730772354424c929b1a9e11fc312923f0ee60b4c2c5833320ea197c6aa8743069a17744c9822c815713742b08053019a)))) (q (q (ReplayFast.packedGroup 6 0x250c97881d1034901ee23d82b7130e01ea10ec3ef043908be23f862527c2019423d926f09e2023c6c387730cbe084c2ee82a90d6a0f443a187c50d92468210fc06b026e31f201dc47f0c4a4f8402980ab002a29fc120806508f649bc0cf86a90c5e009c0fe85c508fe4f843548065043e00ec60c843b283a4dcc38b870f0e3a1994154830b07a21bfc3e2858f12461eb4035822115fe1a646d0421f88fe02b438b870f0cbe084c33292df055210f418583d122ee1bfc21187c50b1e1eb403582211611084693485d9043e084460c40ad88fe02b210fc47f0bb22d6c22387170a950876320899b216d081e53e88b90286026a0f4c149056d073e18f84bb1d39066623f862527c2019423d926f17da2f8c0e88198833f11fc31293e1002a019423d926f09ee02ac3178027039e07a42ee819e83d311fc60c831f25ca3a720e7c01508fe18949f0806508f649bc055862f004e46840e881cf1c05074623f85dd0b5207a460c41cf8da224d20cfce030dae1b5488040ab802a014c0558c210292019423d926f0c5e009c23f862527c20a1c85b870f0c821b3c3ad83ef09f6123c74e848b184204ac39084db245e507424980230876198c32f82970ec602143fb87fb214222940cf8d711b9a459c0bd8538833f142c2bd948681570054032847b24de18bc013847f0c4a4f8414390b70e1e1904367875b07de02ac27d848f1d3a122c00f922f283a124c21d85910cc6197c14b9233115a1e32055c62527c218bc0138bec802b073c93a80ab00a600ac00a8db31c6e067c1698f3c833f02ac00a81cf00a6067c0e8420584320b8456f82de83a300ac71b8db30216209c3f788990fda1c0400f802b1f5a38dc085813f03a23a9431289ef0e4229d48ce41d18c4a27bc390847300563eb471b810b027e41447d794cb17fd073e055801500a600ac71b802b1f6236cc23982292a12477a00aca7f0029028e3c3858e802b02ac0298015039e2fe46ac8bfd1c9208a40518a7b0482025c0e840a38156042c13180ab00a6073c6ac8e490452007c00a80ab1c922ff40298bf90146090470c824f1c8e0be460440a3a60a37cc5fe8d5917f2090c05141cf802a02ac02981cf14f62c04120809714f611fc312894303a20c4c18a89e9009d074647f9602839f008400a80ab00a6042c13d81d11602090404b824f11fe293c27684eb040a04cc03987e9039e081c34683e9203a3f9a103d01d1fc1073e64781ce840b4c146168c31269d0746055810b002a4c1423f80530c4a0acc02793e10486081413d802103a208a46b78dc302660f7a102c05301560054982810b040e08146b74207821609ec0108133078a01ca102c27b00420f0c41187e527b907466e28eb51fc204cc0bd8b472801073e1ce934e802b02ac0298015039e35642998e18839f014c00a824101562c04312802108e6025c0e881cf040a37046ca8d6f04e204d44b889f113a21fc41d788231c69081601082051e9609c414c88e300dd081616995131d0d07f6239822f0c790746312847f00a6005412080ab1602025c47f927108e607f45dc8dc5177a07420fec053002a02ac580841083a32fb44ff86250bea18f42f586c703fa28020e7c01500a6090404b80ab1602099414589f082ef055c22a41158e521412050ca770ea61fa200ac47f0156014c31282b3009e4f840bb8d591c92007c11484730142096491185bd0b8a045464c9319002a098c0858a49173202bc96086b5135212d410241158156189423f82b3009e4f84239922317da37cc0298d590147201472340a1815605dc23980531ab23924114801f1c8a11fc31293e1022a41446f980a301424f72051c4730566013c31282851492488c05792c112fe3262050c7df105e207c40387dd0452007c5fb8bfb02160d347b69503170207d412a85b30b5a0a7c15080a101460bec12d4115815605dc0298d591c92391c114801f022a20146f94115804a11cc00f847f0c4a4f84159804f17da488c142944127ba434470387dd02d640d40428297022a443a0ccc473033105de055805302ee09946e084731b8a008423f862527c20acc027806f0fe21fa441187d52062081c6e190511ade04d410f85ab1932573c10e822703f609740858285149224044988dcb258202540e881cf0bf627ea12ecd6f176e2eec01082fd21fe2e0476982550142028c1508d3484b7188c820421f826a008403787ef11321fa481887f110ba1f545db8bbb05661894911863d050a1c840858b811da6348c1a691051756028414f82fb071615d481e42078fde22643f48dc1040e564c6b7420788e6370423f862527c20acc0278bed244618f41428721021604fc12e417784ca05da102c423092905de055817700422a3a0fec5dd1c0506665f687c11c0505de1328fd9004201bc3f78025113211cc23f841302ee3ad409a94d71fc246bc53a8f070e420ccc9c68fed050a1ca4085417780de1fbc44c84730c4a4f84159804f00ce2fb494d9271244618f47f084db050a1c84085813f243a133c34a411f8e5215f41f5816b2bd60e2a055c0ab00a600ac0cc811f1aae05dc0fe8d930d2236fc2e08bdc83fb00ac029862514f6368c413911d110a27bc3a494311b7d05de029802b0332047c6dc8177033b1a3c6c9417780a60664015811f1aae02ac53d823f14f6368c6dc802102ee0d442cd90ce82ef) (q (ReplayFast.packedGroup 6 0xe1633c8015032e0e141e1c0150d160f0c1efc00d14fe3c8a1e1c4730f0e0054142841507861e8c3cc858f080615b43c383db8f5a072c5c543c38f0e15b42c783c2878b008490e43c3880611cc3c38015050a10543d681fd16d2072e35d959103950ece38a877d0e2e11ba1d6c4850743220c1ccd03510c10e5e02c8d928717009431343858f0e1d544ca815f050a100c866871524ca014a1c0d40111522c521bfc01506e30dc41bf8f4f0cf63faa056c0ad0f4e1e5c568437f8ce61a347a943718d221a6433c8f6a86d71e0c3be830b0d3a1bea1b2c45b19b9096e12d8a450f222902109c71b04250d662318ce8868f431c9d74145826205121a2c06916610cb627988648413050410442c185823eaa18cc6eb216907f63d181fc80bb113c02e43178d1e30d218ac6e722050c4e23e831685fb4ffcaf642ef85de4c1a15dc2bb06590bee317877e85f30c642d142f784ce3d9a179c4490849070e01a81c285e3108c49242d788962d52154c321063a0aa432840d981b20652165ce9700190b0e15f8709021505a60b483708573003477a42b189563e6a10fc21f0bcd0a2ea5487c484bb2a642b793fc845f100c1d983db0e3208ba12dc7a70f2e292a117c403072d087e16182b913e508763e58f1f0f89069e0d387a90f32292a109d091297e41d2108c211170e1ea45b442118f461e843ce8b6683fb1e2c3d08b6a83d31b9c7d441d18152380c09341a794661e4451b419f84260aa433240b3821655040598e44833b380c09140d58ee6162c3e440ad95921e4456640ab949a2a242688a8c805700ac06a86bd16ae0dac5af405396da2dc45c7879d16dd00ee1c2837f16a500ae1f1836501a9005600a8a73005602ac01d8053033e3cf2029c03b021600ac0558263002a019402981cd1f5e11ec88c8287271a24844b3907d1d4a063452a4053802a29cc01580ab0076014c6d9819d0159067e055803b0056014c2998db2833b005414381e9015600ec0158ea50216098c1a68cd5002a11ec143938d03a248bc83e8faf031a259c56a40ad8a663cf2055c0ab0c4a11fc00a80ad128606660d38768815b0acc027819e815729fc055803b00a602b46e0801500ca11ec937810b03fa090458081991ade04dc085807b183643fc0ce41998076014c0cc81fd8076042c02980ad177a2ee400a806508f649bc143922303a248bc9798dc3183606344b390ff15f902b600a8a73015906764fa8075152502b605681fd002a0194312847f128606741178c9917c507f61088053015a00ec580801500ca11ec93786a908fe0054029807b033a18944a18259003e01949ee87df03fa207cae742118076014c05681999602090400a8053040e096401d810b03320bc41798313062a013c14c82b10552008c4f38af506c62bca0ccc19900290676299804e815b0054539801f002a0acc027806508f611fc143938d0e1e49bc01d86250216074410884fb091e122c53e922f283a02b40c6843b0b22197c919819d12ce22b43c9419d8b223f5c7598f0504c615dc053403b807649d400a8a73043a005401d805300561d9c10f819d1b71087e0158015007608743b38065039a007c10f825b04521a3c7a088051d09096e7bd8fc31d56280c7a1421f802a207401d421d802a019423d926f0c4a00ec3178027033e11fc4a184eb09da4bc4a0385132341067e032847b24de11fc0e68625050e4e349f089892496177467440cd8e3a0d62062c09b018900ee00a8a73007502ae5398014807700ec3178027002a11ec0328053005618940558db5176a368c0668481253607442378d6d09b604dc64c89ad077231f400684371b7d03360158053002a18946db80cd1b261a3c6dc85c113de26b43908497054903366db847b050e4e3491781e9031a259c6b68da304c641f452a40ab807618bc01380150056067c0e8828b002a18bc013819f03a211ec3128065090211bc27884db011e4a6c01d802b01564f8444f91a10fa21d0c0668533043e3a12066c533017102ae00a862f004e067c0e8847b0c4a0194240846f09e2023c94d803b00a600ac055821d0d1e339c066421d8c5e009c64380cda5e217dc12c835d0a6603320e8c47b0c4a0194240846f011e0a1c9f0821c833f00ec00a80530056067c0e8825d0516005401586250b8227bc4d68721092e096c152c51710c5097612e828b8a663cfa12ec28b04ba00949568b071d550a2e00f847b040e09648af85ab04ba00949568f4304421f64467425d9e821a3c7e1425b8a663d020e8c02b007600540e88fb904b654347dd425b803e08a4868944102f600344858ea683a3005423d8287271a1c84015803b033e08440e893290019074609e857b03a24cbc754424f804a4452108c015050e07a20e8c70510a9067e7bb82bf004a4ab47bd950d18f602e2066cf3f1d0a0d3409b82411e8608a454989f500ea2ba2055c0b90d1e3dea01dc015033e00ec055805308f64a6c1088065011e49bc26d847f0c5e009c3128943193228744d684970c4a250c3178027019a074434789d91ae907466cb8d69026e15cc38288dc833f014c0558015033e084401d80cd049e09bc34781d0849f365c6b4836d1b310846032847b24de11fc31282108487026c2c89167147507466eb8a291ae903360668daa80770054032847b24de02ac01d84f1011e11fc31780270c4a) (ReplayFast.packedGroup 6 0x3ac20943cd8092514402483cd25ba112c01b81ed0d06434c7838fd9056311fc8bb813b05610f3602481ed05131a0c78392e91f6101261448049079a1124a0e836b07dd0fd62c682f30e7245821f7d201298d0f5e26e855f0e5e141a1e6c28924024e746d9438589ba169a024c04903da23ac1c2918b1c890e165fe8bf9089213742af86711c9a47fc23f886b0bb24e4c255802312be197c14b8763174509ce390910480930e1414481ed079a012472783d71f6d0126024847111ce071c25281590b1a182c303919b22c608844b4404984e625dc71b8fad2996461c26e87f10fde208c44c91350216055c6d68049092e18cc28340498442007402480e524bd0f366ac8db328ee00843f483cd1b820fbc0e343cd8c3a0f321f7d4770fe216ac8fc438583da0a241f7809d04e60e142b284fd0b2254021c8c18d12ce27aa1c2c1ed05120fbc1c281c7094a0e421f7cd831c0e0ae41ebc6cd230d0e462d58273013a0e14473860b07ae57041c893211b5a38da1c8c09d1b660e4425788d711450f5e8bc839101d608844e243918ad635646d993ad1add0e167228fad22e23702144c1ed089e0fbc810941d051225341c29397072213f42af85910ce23c2c689817522a6042c33082ab031a0a6456d4391a72e462ca77428987de286422783ef283a125c81085c30b7607b433883d707ea13f42af8591094210247868c5718a63c2c15c828921c209cc257876f16721034390872f0f861f1c08591b307221edc38f440d89ba141c5c288950e261c4443e88af12ce24a2204c4dd02ea454c08585ed04b247ac30e8299001247621fad0f7273a3eb21f7c67107de4e5c4758e4c87df23ac1f5d39d1c6d0fa601a803307f90f7e227830f21da0f6c83d93771792116c2fe942e87b7199c215845b23662512187c037089e18243028c83285d090e40580f921d907ce25f830f0bdd07b60f6824303e60f16a6f8f62878705b491a41f3848607b40f9868f20110e9e83d842a848707b41218f63074e01647a0844908ea109c1b594bc874f090c0f68f631c3a01647a084490cde3d941b5842708e234bc7ab42db81f22faa121c24303da01640f982da84b711c49f78e7f080e54b41794243848607b412d81f31fee01647e2838518f637621c2c47501160b621b8c84729d10dae22485d908fe32ec8ea425b83da096c0f98ff71bb23974012857884b707b40f9805906e23f12121c1ed04b6090c1b5805923163d021b5cf631db63d5c1b58d9901361064aea8e8a868701647a0424384b607b4121834303e60dc46924343868607b21b8d39729c5090e0f6834308921a2433e900f272e090a1a1c0592255096e0f6825b1ec60d0c70e436b80b23d049cb94bc868701647a08edb0cde3d949cb8b931b31096e0f681f31e36096c72e42dba3163f1216cd42f272e0bc4333425b80b23f1433e900f272e2e4c6ec41f38d1207b60f681f31fc509460ae9374842303dc971850c83e73d349ce86711f5e3f9467f8cfb0bb211fc0f941fd8bb207ce9c9844907aa30620f6cf4d1fc61a0c7f041cb88e6246417891e6815b18e421192b28147028c3c380150d220dc433c805914fe3d1a051c787014607b42ca8015078602b42b681f30cf249d42e0862f004e11cc3c3899f03fa1eb412d82db05b2351c3bd931d03961b444d641fd8f0e267c39085c124da17a42b6862f004e11cc37086c729b6254498e8259050e0e141ef8e331cae358c1f58c0a83e700543c383c30b8218fc2ca81fc83db028c056856d0f0e005433c868b10f23c8c1f58ca303e6427c10881ed04a21dec4d782691cc907b63c3908f211216e45818b5303e207b45b2863b165d084639086790d163c8c3c3887907d615b47ff813d10aa22743f9821104a2098c3bd42518f5a1e1ca06825a84231e1c84790890b722c0c5a9935f03da39941438b2e83e715b43c381f3298208420f9c68b0cf215b43c381f304a23ffc1a1836b17161e745c4436b8f161e445c34343a1720d0c2e28f9684a315b40f984730f0e1374394813d0a162e2c4db88950f22212c5c386170686171431e40a38cf2028a108c36b0421072e13182651c65028e34580ad0ada094434580a3015a1e1c00a81cb0786163c1d343c38e2a427c4f743a78d16072c12c856d03fa1c8402c922f0ada0fbc1c2d26d03be36bc6e984dd027e0f120fec1f305b229143c58a4283e707f44b98b68814702b42b681f304a2028a0f9c4730f0e005420a80ad0ada07cc128d275002a01649178fa31cca3f349208de1003a0dda0f9c059245e1e1c0e592130b8218a431f92170eb62984363823f0ef5072e02c922f0ada3e8c7328fcd1ffe1ca492084dd027e487400e8de0815b0a141b080150cf21a2c0568985132a11b412840ad8cba0e143c3859308e6005414284150ada02b41f187a30f320f6a056c3850f0e164c2398015050a10540f9868b0cf20a14239805907be0f0c2e0863f015a0fbc09d8a7f1f7d02b60e583a729b602b20e5c78703961eb21e1c7871cca3ffc09d8cc9029602b20f9c3850f0e164c33c8015078619e42398787050a105402c81f307d2170431f94db0ef609941f7ca7f1c810fa634586790c5e009c239878721262c347328d431d963f3405689c7074e378416b864283e711cc3c38285082a15b43d681fd165e2da43a886f924ca17045a981f316c9))) (q (q (ReplayFast.packedGroup 6 0x7b470c81df1dae0e6421c874d08e236540498c8f009e071c25288d702ca3a1c294919f173e13940b7812d12ba13ac8b08b008873077c0f68049013a0e646ca8ed71c3210e47a543999dae386404c83991dae38647a5813b0aca16444ef814b07210e6696e8f3d0ad612bc46b92cd1d0d077e024809d00d607b40ef839913f23d2a1ccce191b2a00742038c8f009e13742af81570732025c01294d71d0e02a446a846b1e7a1124a9587e9206a23640b581dd024603ec85884630072176c221446ba462517ca1c43999c3209fc27d41df809207b470c81df041e4e5c6028f52841f083c230850483bf386479e918510de44749c2409d809201ac0f68493073211ac245809d03be38041278d5283bf09b428b81df08920a54505451784da01646c9800d003a15bc1a8448b8172016496e8e1700b23b54ae6947e88d711ac24983990172122c13580591c2e16342b386811c3e1124672448b8b1a09b41fa848b08920a542b38b36891709b40efc5670d02077c6cd43f584da01641fa8d9288d70e6424980b9009e0164238848b1c2e159c2358667093a128c13580591c2e2fa42c6866f1c464c2c148897a89174b7424545138dca1112282c9190896083c8fa84f188ce16744a2448b80b202e47c784f08733124c05c8e1904da122c76b85051b2a0e6454f45059dae02e470c813904da01c43f4903502ea4c5496e8f3c89f73d3c580937e89e743dc7a7448b9c3202e42458f8f1d0d126679f866f0d021262249c4f309f6141470d84930a13016470b844909ba025c9e18885121e4202249c0590926385a282c4f30a0a09b405c84bf07ea365a282c4fb09e617a405c8059097e3cfc337849889f713cc94c80b9097e5362279ce1904da02e47a584dd0abe1052278c48b1d0912fe136849489333d649cb8f5c892b13742b0841489274e5c70243b5880201ca19ec9b10d9611e473f84ed080e1d342c6815d0eea0d7c1da80bd067a078437f819527d60c7c859448f82be16343a6840703c654943e383e10329122ea0c87e9138512263478dde888f15ac2234477a72e3fa2223c4e5025e0fa221fc53f05710fa63999234832746547d3937903250dc62c6915907d20762158c00120ad08b621f93db06e1088e34186711fb24e5c7ee40d382ea332c61940498092088c116844701a643dc15840d3888e08b41118d0703da0124069847508ee003402c8fbd19d61a3c7e5844f285e507424b8bc7027a04c408e86611d5911de069870d088d034e0f68049044608b402c8fbd01a638fa223c22d0446012402c85331b750fd67388a7687e701647de42b18d1e01647e5422d844607b4024822d056210340458c0d25ba4e5c23a8667092e112c2148d070cfa194c8018d49178e04f4098811d0cc23b3a158c22d0446341c02481ed07e60ac4224941d06d60fd42b3809b23ae4c0428c818d13d6194c0b790c487eb11248108475283a12741b5815d0cfa40646a483f487e708b4111804905621124a0e836b07e619f463d8de487e737446489002856307b402482230ace1a3c6ef88d1090908b611692dd045a462c1f9422d845a0ac49cb8049044607b494893970cfa400c069c02104e2034a218c7c9246e0f840f042b184460124927804904461d140248431045a112c01b81ed21960ac48a54431845a012411181ed249e1d1422580370ac21a3c86583d522ee12ac4788ec902f604d4494901d11421fa440393be845b01241118431045a358463d8e54845b08b402443f388620124111868f1cc60fcc6ef44318092159c0f643a795d60e9a156c2ad0f85083e2258037041d091e5eb838c84471a2402440a1a726506a024c1ed009202841238f09044651ac7848c0d272e3fbc45992be883705247018c6e870b00dc24684890836006a123c0a11432088e02485331b8d02860248ff103da02841238385044643dc0f680491fe202841238fb31e1223f47ed42239f66392c7848fe904463f6c2b584af259a287c75b4223844600849ad87e910da111c25785eb0861111e138904e870b091c7d98f092642371a123c38525ba462c6e38221013a392c1388241048d0e167258f09004209c47ed84dd027615941c2935b243a125c3f4872110fa111c01b844b0cce0f6c22d844109561644afd8534888f3c24725802126b61fa481a88611b8d02860248ff103da02842238fda88ab16340af8407082226c4a4481e6888f111c7d9853f1f1e3ada223d2dd2316371c1108e4b04e209047c784a502b23adc4d8810b052a04cc54840a19c9602847d984af28ee553449640a19c960284a3b87f10faa111c9cb903f1fdd111e72594770fd221f4225803709ba3fa42af86771fde45dc1ea84ab11e214dc0bd8eb68143392c13880a11b8d10ee25284710ab510e61cc935c818b0aa435a847f21c21dbc3878aab0f8d012606280490d0648046e240c5818a012434188eb1432392220ac13f08291096045840c841f309422d8441128a211c1078425091210de1e6842a884b08dc3004415a88e44d2208c58d0e9a524a1e6c69f1a3d0a264758e44818b01240f683cd05121a0c20884a51e0e15ac1208b01018910464d685ab1b8a3c1c0758dc51602011c00f91f90fc90a261e6804903da3034144440d88ea199c48c805705e110260ba9152879b01240f683cd28a21a0c7838dc5230e0e661cc87e887df) (ReplayFast.packedGroup 6 0x4d4a6b80030231097e3018eb483bf03e4239926d002a55fca54825f2422246487681df065d097e42d84a1095225942af84dd08e649b400a84830cee340c93c8bed0c82096419e4251802a3fcc7ee84dd0abe00547ee825f1a1e344c19e82511d721fa48ab433d88e6216c24b84a909424f2493c813f02161d2c1aa8dea86731c841b2430d9c3e19d471142b18cee3922154cf650cea3d8212ec6751eb1096e14e861f04be1d9491587f70561094675c8fdd2b263f92127c0591c8508b600a9394841f19dc7f641ed82f63a1a0a8c8750ffe4f9a071c6031c91011e0f68049008e3d4406280e3041e0544692420f9ea2038c76f8f5b041e36741d093c2841f038c76f8f5b08ea3d442b78065193e013c1078f45006e112c3338919092e1b54352841b1d1e04c480e889523c5083e02c8f5081c7038c89f8d9d1ea207ce2b3932d02d605ec1c68e8e81c73d447ad85611432367401293c3110640d40aa9401010622e4747816b22aa0a341ca957f003e504a062c1ed0092011c0628edf01c607cc6ce824f1ea107ce7a8815180b24b747a24143829a064a071c049008e3d4471080c51dbe3d6c07193631b39038e0238049018a3d4402c8f4503da16442258edf1ea215bc04c8a3a818b011c024806b03da031404e8f510ace163471092dd1b3a12144428883223a40d48c8812b1c42367400e8f512822236404b9150818b011c0248f5100d607b47ad809d0ac238840628d9d003a39e2062c0c50baa3a3a062c037089603e403090c3028202a4abf86d906722bec107939707be077a04ecf5100b23d12023c04701e601240f680c501c6349496e809c81c73b5c2b58d1d1e7a4b746ca809b01d6475c095815113ba3a1a062c0f3009207b40a18059018a3b6424c81f2818b03cc2c881ed0092011c0a1822d01c609740ba80c5013627acaea818c818b050c079859103da012412e866f00d6011c11680e302ea11d4027844b0cce24640629397194a328401780b904a206345704251994e1982062c4750cce246436a844b00ca00dc3528591009e0e1406290c681c709742c880e3013628ec34084491db908b626e822d0019050e0798047009207b46468c891dae3d2c2b284dd005e05d408581431e7a16441288e87031a0e4409880a7203a18d49dd425188ea2f042828267272e32047a94143883a050a116d409222a2214004908083e715bc116402f8aca1374a1a802f112a186469e402f82ea1374a1a813d112a227481a887d1a7a206c951802d010e14e430d81af005e4e6c1e588ec828705d426e83bd262903ce0238049009e01ac0f683a701e6096c0a1887b1872159c2428883206a50040f94143861a096c23a806508fe050c2c682a904a2101c3a689b1082225643e384a3067a32d20a1c47f1926159c0128485110640d4a0088d9010a3a240b58297028602a49b3915508d213dc331866512be17742f085e320fe42c436c425b861a10946cb858d084a094412d8492861b0c341cb80591e7e159c2428883206a500461c8e84861b022c89f83b127523cfc74480b9083a4fd2079c1ed0092011c03583a7091e127c2b084dd032e03cc2249021283a16ac24b836b054a1cbc05c815b080e22e4155861d04b219bc6508ca52786007c441884b0fc650444c1899901d22d22079c3a701e6431a07dd1c51ed503ce1d3848f0d0211fc4318883206a22148508425009e0c3464d82070286009446c808502d60a5c9b3915508d20f5c331866501e603ec2ee85e10bc60c9224fc42529761094249844906d65072249c6811b35123e1d3848f09174f0c4419035110a20bc02c803f28022364742816b22aa081c1a5848a87af02a4061957f092e0e541eb80b8891f0e9c02c8a191b25122e12c939e88d7187421cc03122c90e9e1d38d95107a0964012861d25f23d4c2358f3d087221dc7a5446b991e013c23f81fd1b2a3d3c58084438b621f8a21cc53f18723a1a1d6c01f21a10e9e045913f1e964ea41d8840d01723a1c79e816f883a4b1a023c04903da05bc02383a71c0215bc21c83ad1aa510e602c83f5a64e385a1d3c1ed02de0d4e2b39218845b0eb46cb40e38d023b749cb9448813b016487b8430808f05bc0f6809d009201ac07183a7045a354c2b38407009e025c1a984851c36220c44390350e0223640ab816b0a1207740729267008d08b61d380e3013a0124027806b045a0d4e20889b10d961d34203858d0f8e4ffc0af8097091e11540f1952506a60d5489e86f7093e1e149138039137241fa116c3a701c605bc0f6809d009208b421c8d96845b013c116801d0ac24e8a116c15717521a046cd84490cde367c23f93930bb20f5411687ab21610e9e0b78049074e038c0f6816f00920fd221cc567003a4e8a071c1ed02de0274024806b0872038c993443983da0124035809d02de038c1d3c0591c2d038e4fc80e2873352a437f957f0df9038e1cc923b01c50b66908803708964e5c16c845b074e1102071c04f01c510c63408f428733013c20380f902ae038c107939707be10c40e281df10f607cc09a959302f6225492a80aa83e719bc74841df81f2055c2038431038a00dc659882b25be118c4a240e380b23cfc64385610d023d0c22780e31d0a070e09a95930fd2225403886352209038e0ab80f900ce02a40f988d5274e070c8a4916b01c505be04e804900d6)) (q (ReplayFast.packedGroup 6 0x17c0d4867f09e506a60598f3d1c323d2c02f8575270a1fa43f7911d206a226433688291ea63a1c0188085052e06a43d28f4c835313740ed417da72e3d3a0bcd447105102ce343805f9432017a03bc68f0d123f2a02fc07700be02cc00a817d02f201647a381858cea06a20bcc05f016600540bc817d88e6077a0bcc0770166005402c926d01c719f43478fcc816701dc02f80f9016601ac1ce918f01c63d6c64980591e7e00dc23e844b128a43b414d8441101612dc48c845d15f20f64a6c40e380ee017c059806b0b160e7407c817902ae101c0f0952d030a061c02c80e31e8a11f414d83d9275d038e07c858b080e055c0f08187030a05aca96839d0f4a038c02c8e851c2e09b4001417981660e74035805f0f4a03e403b8f3502f2388464f8e8f00b2138c7a2847d08962514876829b101615cc215849714e24f220bcc0b300be01dc03587a51e6a03e402c83f500b202e41ce826d00e21fbc44c866f02f200dc23e81e905362754748417993aa3a12059c07700be02cc0be80590d1205e20bed18f02ae0cac07c858b080e54b40f08185030e01640be820f01c63ef2107c05901f2162c0ab840703c2061c0c2952d231e0cac07188eb1c7105f607c858b02ae101c0f08187030a05aca96832b0f4a1a2407180591c7e3ab409a857300060b1455e40e3806e11f422590ed07b211042a79390800704d459080030f7102ce0718077016601640bccfd30d1e405c9cb940281c701dc02f918f00b2038c0598d071f7a348418694e081c701dc02c80b301c6047434b947881c749dc71f40b38d1201de0598ab9016644fc04580771fe23f7c1d8842527523aec7db816f021501de02f858b0166022c11980b30116055403b40b380be05f4059806b073a323c2c580e314621d2493684a3093a4cec92485bd25e20bf43b882ac81c73d2c239926d002a03e43d28e8709c6038c79e847d128a246487685bd12a9038e9368f4f002a3d4c0bc946e8167017c059817d002a11cc0718e3703bf11f44a282431231038e00a8e4d24da038a0cfc5d70de502ce0be805f03be04ac0598d3909d2042c5e582228167077c0be805f01663f7c09a819e816702cc095858b0e96101c3e387cb0ee21ddc936832f0425077e0be801500be077c12f8ff324da083a12fc4e91355077e0be801503be096c7f941df80be077c0be874b0b16101c3e387770ee21f2c3d2815724da084ea548c8483bf017c0be801501f21e94936847303be11f44a290ed101624620efc10b002a084c12f831f04ea077a12fc01524723ed2109cea504be3ae20bec05f02fa01ac70c8289058e3d2c187821302150c3e09986e2858f04d4371428980be05f40358e1905120c3c163433d88e2481ca03430f89d201ac2c5906e858f3d441638f5108fa00dc7a98c8f073a03e4225894521da110440584b7123219aca19845d15f20f62163cf4b0b163cf41878407058d0cbe2c5818301f253f2163c7a51d0e138c163430f9e7a00c47a58f530c32042c37182118e5e10742718cb9109621bc44a82108513323c1ce830d05123d2c42f816b1c323d4485f8f3c8513323c1ce8289061b03e414d4289918e3a1c2718e190b163cf41448407058f00c407c815703c205ac08c8003253d0a2679e841d118e3a1c7a892c7021505f60be828881671e9405942899c965154725945305110a6e9cb8773006e162c22590ed22ee0f549c884b707f90a261f58e4a8467101c18842238266067e3d28eba82fb08cc0be819f04b63fba0cfc17d033d084e2388c7e83930c3c839419f8ce20a6a0bec05f090207240cf8fdb02fa4e5c225894508e217748fa419f8392017c10980370ee61204225894522ee177411188c908e2237c0cf842708da18b449b83148427084c2038abf0e9a0a22109c2c7021609e41098070858f231c0be80b284271fc43ea8279118e0c34adf8ea48393017c3b9858b065e4e5c0e4840701aa2afc9c88747161643b20e4c05f065e4e5c01b88c70ee6162c1cd8481021609d40e48d071d6e112c8bb84b707aa0ff4148821327220d3416341c982161cbc13a84fd00be231c059832f272e01c43f7889905220cf4422844b14be2a840e48a0a867b1a0c75a432f918e23ac7d993f71d6d0c4607c9456861b1dcc2c590bd00e205ac3f489a511950ac633b9432853723ac7f742899fb60a247a5425182d642f2119c06b1fe223ac727405f808e2ae402f41df8c3e0a6c63540db80b23efa02fc04701b6017c9368015061a49b433e868f1cc906fe2398497084610ba06dc05f008e00547268e1924da0ac202fc04703be017c317802700b2071c07c84a525ba056406d80c906221b8467784111f0d017e02381df0466005407c81bf0686011c00a80f9037e077c119926d00be094433a8f4684a301640ef405f9ed63d6402f8f42846749b400a80f9037e1a3c02c867d1f99077e02381df038e03e425292dd21ce05642e2812901920c443708d1708222bea0efc04703be3d347a584dd0abe3d3400a8f5324da3d3c07c81bf1e7a1074257928510de21cc119884e83bf011c936801503be3f9433b8fe0845b008419f41df808e094400a80f9037e49b411681df063f3f643018fac83bf005407c81bf03be0cba0dfc47324da112c333891921da00dc25085bd12aa11140df831f0d810cbe26e926d0cee3ec475a803102f6) (ReplayFast.packedGroup 6 0xa8ca458f8c824304840ce81bd055a35fa0dec13f26be1fa481a861f054609a486b922a833b582c53f9608824319bc09084fd033a358408e8d772b4619e46f381bd1bb2162c0de8dd909c619e46f385732bee06fc24b854c837f2f340cf816b04f6000a0ded41902f61fa444a800300da147c0008373160906760ce84fd068a29fc132867500e236ac6ba8d0d0fd106766aa8d4f2b924f0a090c7a50242358408e817f9bb2158409f8485282e2212090c14101521e94324847314fe031c25484a1024210a42de81bf033a05fc25d81d7038207140de8399098d07060a087a5038207420ebce6f077907060c081410152031c25487a508c6049c85288a70381074627e90670b1e0e0c09f89de8383103ca8b87c503820e620cec0a9232a06742318e6e837f16f405480c709522e746aa93c303a222141a5882f072504860a080a9018e128425484970f4a108c090816b1022019c5ce8d5d037e49e4152833924e104860a080a9018e108c25484730f4a192427e91950242118c23484f9214a109431e8209147e485c185864b0dfe075c3e4442581520504090919508d2118c31e8209147e490c7a440c78f3e58647c380c6837f11a42318473173a35749e18bed110a1e7c85081be808b0b140224415850a32ac20a4421803a1a5c571441f81d6383a1dec4730b8a0ef220ac47300fa1a84a67937288230a1c23a806508fa01f435084a9094249e4978864087fb009433a83f58c4e3bb21f5c4a11f41067e224842b084e3e846b98f308307060c0cf43df997221ba1ecce2f06fe37e21ebd5d51d590f3e08e837f1d590f2e33a8e3c877b49e45f643a785020d421d0c059073f1a0471e438f84523c8214dce41245e3f420dbd14f026a549a04ec4750e1e0e7c83b89ac808b027402281b701e201641d08e41182e0e3c0128197003e1a0473284490ae64f0ca088883110e1a1407490350e0239b404293dd081e2d244cc8b630b160a6c72f43a1861e0e3a0cfc58b08fa112427a93b315f2155c25b84b504621dc48b08615033e18421c7c38f1cd2016472080252786221c53f870120be39921c1c38301460afa0dbc38f036d02861d080a087371874136914f24561fa414b903525622f9a0dbc01500b20094022809d009e0e6c0db8e3f1cba4ab40508e62836f0164012804f0d0206dc5fa8e3d1c76007c2b993c32822220c0729035010a020ca00829702d637c48e791b909f24fac9b941b7804a11fc0508c0f1cb615cc9e1801f1106504481a80e5010a020ca00829702d637e48e791b908d213e40db9372814311fc2248e6f01410e6e00a8059004a011404e804f073638fc1d08e632786220c81a808501060a5c0b58be7148d0e6e02c8025008a0274027868107360e849e186851106390c1c8d03507210e86240844923aa176473784b7096a4e4c32f87ab0ef208c48b08610873700949e188830d0a40d47338391810a020c1afc29702d62f9a171c31d06bd0286224856301410b761408414808b027404a82e3004a4dbc00680451e4e4f0c4438a7f0e02417c7914045804a13f400a8e0f003a15cc9e192a506a22214441888701ca096488e90350e024644571917d01060114095959f01520a5c0b5821901820b7409042e3813a0b8c9b7830f1c210b8e1718365a6de0032171c09d05c60c3e00e8e1485c7013c9b78be10d0238342b186851c25042608489ca813b11d4994809c85870b8c7bf409d80ca013c16184e3061e0ee400683651e4e31e414382b7025647242cc84971e3a26b47d0809c86cb00940068015062a3c8418fd11b27850c3e16184e3009e1064187865d063e3bc2187c419001a0c542b993c3110a428407b86810cba3bb2161c04f05860c3c4cb805906ca0034012839119163f421c8c475002a0474675813d179e125c25484a125d64af47e24365804a4dbc1b28c8b1e4d0d964cb8475002a31c45e784a909420c5495e8f21255a3c6a18ac449204216eca0e847500ca47541b5808f06290b0e161830fa6de1512165c4f513150b0e02782c30e5e09ac187800d184604f41658a6311790c3e135872f132e1874340830f027a0d9423a8c691e462f3c250849709524af41528f18861f1cbc4cb830e86cb112481085ab06ca18da187cc4f179d0b0e4cb861d009e2bb412c801f0d020b0c09591d7059a0e5c1c8830f057d0e5e666800d1de22e4477642c395da09641c8899713ee0b0a1c8c61d09ea4f0c442882f18ce09521bfc4e30c3e579413187d508a621321b2c8bb11150d0e012833f84ce4be2197c45d25a50cae26e8d3c863f04dc3f0430fa7864d94b0a888482130d34084430d84d60b8a17ec021199e495a163c7232986108420f8858858b2d448c042ad8546188214dc4dd231901d658e8aa700ea285a144c47d089a518c12fc0370965084e09e85650425090e13a82771c9508ce1e783d307e1088e27a8b4c842705d486f92be841f1a2471f408b81164ea20efc17b0005076e02c8e3883531d242c680b3894a53ea04ec47d0ec1017e04e926d00be1e1c1bf409d80be02cc0d48f51013a076c9cb931283b71e1c34c8f68813b02cc04e81a980be1a440d480b300be428c34684768353017c34880b31f66076c32d80b303523eca0edc0b3011606a69128e4a82fb1a1433f8f4e81671c3402f86850166017c0d4866d0cfe05f47a941a98166))))) (q (q (q (ReplayFast.packedGroup 6 0x3fda022c98d1f2900060228001010600546ce8ba9009e01646c9847f03fa1a14340806b1b361dcc2ec93930cbd07f60bf8d9c810700040228d9f14ce000402280591b26367c53f86751b3501160228001040e07f4126801500b23d147428419001a009424593c31e82220c81a808501060a5c0b5868517ce01aa126c01500b23d1402c95d501361e942458f4083fb011400081fc840f000402280591c2e07f400a830f1e8907f602c82c51e8d0426271826b021104de23a8a7d10820a32079c13d026e1512022c00101e60114027820703fa0c5400a824d0d023b7420c8e8c849b3b7c1dc8e8e83fb07f4103c045009e0c54103824d004a41a49e1839111050936103801502fd081e0128015063e3da20bfc685008d03ce00080f302fe07f4103866f1dc210647484207a6de3b7a0fecc07008905fe022809b08ea29fc79483b928ea07f2079c001008a11d4032804f02fe081c1a38449204250742dd849701e611f4737824d1d22138c8e4813726264dcc05c806b0e1e1dc4203858b0f8d0936012847502aa2f5403f40f3868a3a447b78f6528021fdc850824d01e50d160128345067e3d8a1a2c561068a19bc74743458702011a103c00102fe01141038347089250741a3902104b2013c1a28ca70cc20a321a2c02525f10aa633c804682ff011423a806514fe2b7405c817f03fa138c09b836d055211f403e8c7d00d6162c1ae8155069a15cc55b41fd9d2219d4746417f808a2b7405c8a7f040e09640bf87a507163d920bfc863004a221441792ad01f5011604b804502fe07f42109363003a005427e8edf0d023b7422491d5068a3b6c27a90e5074e28ec05c854310550d1600a834483fb00540278be91c0238842bd81fd068a38741b98e1f089247549c98889147615044a04373802a230a1a2c52d05e907f66f693311c0105fe022817f03fa00749b68f5f1dbd07f60bf804514fe4d8c794417f9c4605fc711867514fe387a022c09703fa01141a28015061e0dca1a2c015068a11fc0278e1d17d200942b993c3110640d4042829706ea11248ea85d9272628ec2a0866886eb005494c8e20868b0d1400e852d004a535c17a8e8e868b14b41a243738d7e3a3a0fec04f008a005423f83730f4a325c0fe83c486e747b42968015068b0bd4710433989560b1a17ac68501890b1e81a887d010a14d414b945c82ff19bc71040459a5e0b147114001808a00040bf41c18e560b1a0bfc17f0382016417a8d6d0672368c4de83b900190ce600a830d1b750bd600a8dbb17662ebc23a84d3178200346d1828b1b6e0a9627a848113150a2e342802e838301640bf8dbd04e648bc0e042738cde36ea0e0c2f5038105fe697817e83a301646de41c18cea36e20bfc0591aad000602280008243447440393e926b5001600a828a8003013c09080010cba00140bf80a1002a070434081d1061a35d20e0c4cb000a060e23f8475029257545e7898b00fe12a423484f5059a4f8433185dd083505fe00a84fd099605fc5e0946682ff132c00a84fd28ce00542658d8b023a04f423f8475179e262c24b84db239100160bf86811bc211240028d8d0af6226c32e8dae800b26f40028dae82ff37949178d8d02fe0ee46bc417f8fa63792002c4d3061a35e2000c04f024205fc0e08005030609cc05082a50d0236242bd813b067235d4271894702da0004001863524390ce60508d8902761874136947d0fd20cac0e18dd6854b34646c54273830605fc0e08de51b1a04ec9c287e90fde40d48188899203635e40cf8ddb03872a7481d419fa1e20caa0c1c1c105490016027812102fe070415281830142100c0cf86810d0a378c0e18dd7118e2afc6ba87210ae6138c09a850b20c200120e1c26d0ac219520cfc0a123da09cc6ec418383820a945e98de50d021a146f08de90386060c2c58d790ae609fc271813500064f240b58497033d070e3408de11bb6158419c81c31af10ce66ed84dd08922f4c9c28b830fd205ac81a808300124632156c26d223a0dd4455807082ff07040bf81d1054a04fc15682810d0201c488e88850672028445e8d88867304fc14080710fde22643978d8d1bc215ec2248a2505ab2f6caf042ad83a204fc4408d8a82ff07040e8817f054a0ab40508273027e0a04340868500e2378c3f788c70ae6226407b8d7484e7377c34585732786379c44288c7066642841398d76855b2f4c6f286810d0a15cc6f08de905ba060c2718d78854b358c145c0a1051505fe0e0817e83a304746d78681014236aa0bfc1d101420a2c0bf82810d0212546eb428b9ac208263408d5e83a3358c6f284bf1bb5070600a8d63038229fc6f0828508e600543458de9268a560c30b85ab23be099401082192ac648aa0e0c0151ac600542b88dae8243048432e81c0838b1ccc0d641c18242013c0e081c50cde04741bf8d76838b048402781c1038a11f423a82ca838b071427e84cb0cde362c6bb8dd9222e14540b683c1100e002c71441c589a611d40a4807f04b219bc6c583311bb1070691781c10fa610445d283b9174107069178a7f0cea375c16a90351b122eb46eb412185fa04820dfd3452b06171493c41bd850a1d2c14583ba833b1864151826723b200249024121809e0484b058473173a29fc6af93c3110a220c0ce847d082a019c4dd8d4f1aca332430f86ed11ea32e20cecd5d206a) (q (ReplayFast.packedGroup 6 0x7c1cb8f19031e1fdc1624225a64a4f443fb421b8996028400f86810581041e0228001020e086c03c83648437009402c8fbf0cde3ef410d8287056e0034095858101d607f46458ea68437065c10d8224820f0114000810683fb05b495592e0820f041c0fe82e1004a17440b18c391842047496d86271d9e403c09790f285c300942e8807902c630845158f2683fb4dbc0fe42259e2a48bc801421b97aa4f7a0fec1fd08ea4ca4a9141fd94fe400c00f84cb1e2603aca224107820e462c9b780792931041e9b78475265219bc78a40cb80b21a047dd408382da4312022c083008a0004065810717260032083c001008a020c0658107229a011400080830196041c02c8015009e07f48c78fc5070e220c81a94011f1e3ab20fec26500b2007453b83510d0a1fa42ae8567206a45f414b8651231e2b5c7e4410780b200547de826d00b200547de801d14ee0d4434287e90ace3f0481a83311f71032e02780a10196041c0fe801d01424db40128015071e249a0fec04f01421a040d0c01d270a09fc3f481a106a240d4342856711b23c949a08f18820f007400a810726da3c4a083c68105c1032e02780a103fa032c00a80a1231e0ba4083412586a21a2c1874107a0120e1c441903528023e3c76440cb809e02840fe918f0d024e1488e88850fda1c043f887d504fe013c050801d08264f7424286850436089430e82ed273e1fa481a88d902d60d2c09280cb22fa44744428197070e133c698900d1d8a40f42078107094a056455d41fd83fa005418f8ffc866345f41af88d8863f009400a822928f6447a0fec31f003a1a040fe8ff4863f1a0400e802507361a148004083808a0004041422f8d02394a041c04f01060d94117918f00b238ec2b38485110640d446c940102d60e346f84083809e08bc04180a1002a0c7c20f8e0f0be64e8218fc68126de3832041c04f045e463c05080150106398c72e80251f1e37eca0091130ff1020e8c780a11f1e1a040418df91e5a396a117c1db002a028424d8e52840f016471f40cf8cea3eea051c471050a1d540af80ce8107159c72d4045800201140418207014608bc02c80251c8238fc8c087f925f21c0411f905f130a38f2051c0a3045f00749b68c3c840f076c02c91cb1f7d020e0008045040e020c027822f2396462c012801d063e463c9b68f230be21a2c1c08f2a863f080480a42e1803a0b069b68f10845f081c041822f20060994012911f045229fc7ff422fa396020a103c083040e463c602918b04fe1a040d08f22840f020c00e866f040e4db478a4207804a54ac3f4903522fa0a5c88e888504fe18bc00e8685090a447c803855d0432103c4ce83928107013c04182e11b0108163b887c68107020c102801f231e4db47084205a31e462c04a819b083e007ca22419b838e12941f584e908e211f40a38a310b8a16f47748e7d24f23e9435a800f1222247439e8373098613442908165122623dc2a0941521c5020e72a8a7f004a394c82f87dd206a081a022c001009e0114041819b00b2472c7e3419b8336020e04180a380b219bc72040838106009402c8e3b1c7e007c05188430019028e1028285130a139c051420580b2390401286271c4d020e02c8fb900b23efc39a8386808b00040278045063e0b04041866f0d02462c8054083810619bc3428025222a08bc79540838106100c0af85670409020e00e862f045e020c625422f803a0e1c2b3822e863f0b04170c66f0d02462c73242c19b0200743378ff903fb159c9d14083850239ca022c04503fa020a126c6e70a2507f6160824d05c2462c0fe430f8ace4042102c01d06a2121412c8883110e40d4380917d2b1a0c3a0fec01d03fa0d4424282591106221c81a870122fa4f7414b820485c32004734424d85820cc48c5801d03fa0d4412c824c85830a144ca902f08ca0c7c0e9c1651939020e0e990030cf2020c802424d85821212041ce55003a3fdc0418387045f0d4412c82c083a729fc142822f03a61212117c2850aba459c49184030e961f2c3e394a9045d074e0128345110e0b04380909720be3ffa022c045049a074c8c5811d003a0ddc0fec1fd0cea159c80742c1910e1c044419035003a45f49ee829704320b7c96882e083a729fc0e98383003a09ec1a8855d034207a41fe82c083a700741c08da50e920e04238863f134e190c85b831f0a5204ac0e9424d849a0cc673486752316398a126ca7f0146093412c81a9004a0cc472f8e11003e214a198c67507ea0cc472d424d88e2028c3a4863f09ce56b432190b7049a418c18fc31f267509361268e5f21e63842126c0250cea0fd48798e5a8147028c33a95b28147396c0518e66808b01141c8811c808b29fc1268399008a29da1ccc0250fd21fb481a870122fa417c1518ffe87271fb438087e9206a00946b3919c868b395c33a8e5285c71d5414284ff0b2a0d12056c47311ce12940e3919f256602b45cf82e2868b11cc1a28dee83ab42940ea874b076d0e468018e55003a2d621c0c55d0e9243ac9248b8d267657ca1bacd4722e618420f4c4a502b2071c83780c722c617142de912d002207a21b9c529233e07a4896436d8ace160478d434588e6149c292846311de0c7e2118e6e861f00946b392a4858b259c46c4269894a30a2022c26900890936715838b1cad081e8c08e5683fb159c80440838ace) (ReplayFast.packedGroup 6 0x5d42b78d270002091c72b80f1006e112c01f938504fe1fa43f7903521521a045ba802d010e08e403080e5047606c42d582bb209d03760e2866f01e20004225803701ba064c78e8c770ac213749c282dd0fd2564c3408f230472018411d85ab020b4e143f887d511761fa413f861d020a4e7c8c68637054207020c9c19304fe04eca3e87e90fde1a0444c819f2015064e2f48001089600dc11c806101ca08ec2d5857b0276000401f826d28fa28943f487ef0c6240d485481ad036605d40788d3b005a477c15d810481bb00041238e1103260372123c44b011a4084178941c832715ec078810d0002112c01b824d05b208e404680611cbe305c072823b02ea0a2c7198193035a205440990a1033d064e2e185bb025604c46fe86611c06064a11dc037089623020e2c66f038a3c540008581021a011472b86891eba112c01b847d088212d425b84ab128a18bc12693850fda1fbc342887f21522dd480385db04722c4403080e5047618542e191610ee21f243e285430e7645ec18c8223035a05b476141c59a5e071211dc44b0dd20f6c24b84d68437097c4a241c58cde000402286891c4607cc0008e11089600dc23e894525be1a04732823900c203946598dfd02da138c09881c4841308e423e89450bae176c2258037088212d425b824d0616564437b8d3f0c2a0a4c8b089490ee22c8a100d07b00c107ce2b985811c110116225803708fa25140329021283a202c03092d7016d009e23f91d50bb201144354001804e1a2400041e984b20b0a09bd1d50d66003a056c2b3026d009e01381f3015a016400a81f3004e07a46de4027840207cc0f48de50412000401383150911082610081f300022f3401382b30d22379c0f48de5091203162ec939316520312100c1f3002a29fc000867d0d1e37820f9c533000107a633e800083a30acc3488048836b0a140ea874b0bf2560a0d0c61924e62c520a6c4ef029a1a9a0cdc34d02da2ec43fb9325000e56f412a418f8fee20bc12b4133997204263fb932481e703cc5e18d7e808b008c19c40058c3a0422000c045000a00046cb80591b26013c0c78005008a04cc0008d97009e066c5638d9c8337001402294ba8267001402280011b2e013c02c8d930266063e00a800f09263672099c005008a367c002804505fa354a041c015292901160028045010604cc00a8059009e063c7a2800f1ed2005400f822921a205ac345806b10be011a0c7c133002a0164032804f031e321c00f936d001a35ac0bf418f8266005423a804f001e063c234823b0136057445c828d1cfe41a20c7c01500ca16dc0bf413380b2063c7a380250cde04cc7a2418fa31600941a3813380f6066412c92f9194d020e02280050002020c00a8f5b00b23cfc027831529b1020e00280450002020c7ad88c501720e2c7ae4083800a00041a18f5c808b00140228133002a020c710801d26da3b7c8c781f31ec5020e04180591c2e54ac3f4911d206a221446c816b031e0e1c7a0418f90be507a041c01502fe063c027800f0d02020c0d0400f88e221ac8ea8449001e1b9c2138aad06d5063e238804f17d21a0470f886b27260bcc007916e8267001409980448307057c1c4413380b2025c0998183031e00948e582011ed5063e8c591cb1e8d060e70b8e231c4229fc15592670482200a099c62f254e0d1c012805904fe04cc19f8f46826718bc22494f2808b00140008e1b008a04cc00a82f51eb504ce00a8f5b2a564474442940b1db2020ea9586850fd201ac81a8330808b00040028e1b23963d72002c0450002013c002808302661d6402c8bb5033209cc6de41338002011400280830266060c0068015015a01648248d568307016400a80ad1aae463c1a98db68267011400281d100b20bf46ab40ad80b236ea041c0591b6900160228001009e001404180ad014200542e8807925b630e40998d8b023a35dc2608dd882672c3c4d782cd0ba201e462185811872071c252816325b611fc00a940b110a220c44681b510fa206c60186650cc61d8c2ee85c70dae03240728a6d02da528462f81ac820f05b464040ad800a013c00080450106174403c92db135e30e45638259015a041c6f2811d1bb235dc15183c6820f30e43378daf1bb613046bc40adac263632002c0450002013c0568083026600140508015031e060c3408d89020e502a0c1cd772116362a099c083000a02848c7801502661a04aec8dd88267375c1a98dde815b013c02280010106462c0c180ad012a063c0f4821b03360824123812b115604cc09682e31afd066e8c5819a848f318433a9547090908266c48e93125e35d20f4d18b0c8a357a056c18323163e3c0ac8209043607a420182850eaa02b459a41e983d20994a42421babf23792104d18f02b2071c2528b9d1ac2028c2e280c78b7a031c89688472529063e0a682468307462c10486811681041e15688848107020c00a8dd101421a046e74083810637446e98a7f2c19020e3378dd2808b0114041847526520d92041c107008a0004027818f043600542e8811d00f2028423f8183038e26bc89b85ab04b2007c1b682b7058208a404190d085833b24075812f03f90ade1c787e2843700540508ffd004a417c3ee903509963c4c9708ec1132e060a0c7c04f0436174403c80a108fe19245878183038e26bc89b85ab04b20b3400f936d0d02))) (q (ReplayFast.packedGroup 6 0x2a46fd402b81c603740f98009002a0a4c000803d011602842278239001a076c08882ff0306016411f802b02be16ac30a94a50f762bba0afc61d0e5e04f47418637102a22dc058882d26920b7a015c72f027a2a94578802b0b5607c421580bf164d00ae397813d000200f40048e8305ee20541a580b10056529410e408b80120054045800101ba038c0f9822f001200541d08037089645dc23f894525be177451e8461087a03845ae803d0e5e057c2258037049a03f63cd923f2ab6253c07e90ec83071a14127415f8eba165c5bd411180b2389a071c001012248ec0008a190012005402c80e3000103fe20787730b16044206ec00125ba0372071ce3f00ba0e7a00bc15f080611c424084e91192060c2c486c5094612744ad89a12a4a00a487c80ff2066253c00b955b0bbe085a06ec00121ee000402c8249001200541cf8e3e811704743408e2e8013002406e800124da0654045805901c50656004819f0002002432380dd0116070400680591efe3904a058885223a209a004c1c301160164000800921ee06520e1c08b00b2000400492dd2bb5070600481b186ce00020cac0db1f99022e02c808a832334e42018f8f02520c8c18e819518e9022e06e808b0322037400080090c8e287c0cf8367001a160411f81b1198a12120d8c1071be1067e00484a5050a074a0c8c19101ba572a0c8c00121ee002206ec00125ba002206dc471123230942788a3c819f083c70b408b8cfa19bc06e8f448013002404580db0012022c0008059032238e46028fbd24da033a0c8c08b001201640c8867d1e7d064602c80010c8e19bc7de4185811a4e3a05dc4dd0569022e045818501760164004800100be15cc31785f10535061605d808b00120164000926d030a390461185f0830b0164000864701c7038c7a340fb836a163a05dc08b001202ec02c80dd800219f40c2406380c61f3a05dc0090116000432382fd00b2000493683ca8117002405d800d0002017c02c80dd1fa203ec72083b127be022c0f48eae81f7016400093850d0a1fa47ea90352bbe35041bd91c681bb016400480bb001a000433782fd1c7e0ec404583ce817b4e1471340bb8176002402c80bd1e8e1a247e840bd80b202ec004866f0cfa3d1205dc0bb0af6002400080591fa202f4720808d14fa0a0c7bf889b089e577a05ec0590af60024000813b017a3f1c6138681092e3f34227842b0b5609fc9c28a250fd218c419540bd801201644da826d28fa1fa4818903520363abc7bf813b038502ee00480010cde19d405d805914d63f2a05dc66f0012016417e8e3e816f06b401183be81630f8c1fd840b065101f61ff83f6801302dc000926d001201f405886ef1eb902c600080b724da01f4004867d04b901f6000807d016249b40cf80092a32000403e80b124da00240cf867d03dd02c60cf800901ba318a03ec0b70002112c23984290b8a16f48f38497039649b40cf800900fa043401b824d013202c405e8131017502f605e87091ec902f63478bc7201502ee095813d1656106c75040b18002112c23984290b8a16f40cf810d006e09348f3926d0396002404c8065070a1ad403e80b10cfa19e433a806b1ec21cdc28a89a7105e096407d40b7833e002403e80dd016e07447b740b780fa002415440b1889650748108037128a1104405820080fb00240cf80dd01621614058819f00120374631819f01ba0024000847d008a112c01b8441096e02c403e813b016e3dbc2bd80010896043401b824d013248448d38aeb01fa0724214842b123e117405e80bb1f4e275c4f08ecf21460c5c0c8816989c605b4399944c816f067c06e800900020114058857b00fa04ec000844b006e11f422084b7021a093404c9211234e2bac07e84290856247c22e80bb1f4e277c33e854306f23a3a03ec07d016300040cf8045001202640e5407d833e0004022800901ba4d62004c19f001202c403e82fd1e2901f6058800900fa0bf47fc856f0be102c60048001048e067c06e8e5524da0d12004c07d033e00240588d1923da3c72058c2fd0011002e05891608013000403e8247033e0374086844b006e09340048e5f1c2239a48f38473092e10a42de9373070e2ccc3848dfd027a0d5471940098002091c0cf80dd0012383c93695dc801301f40008247033e56d406e810d001200042258473085216f48f3849724da043401b824d26e619d472d84dd0a2a4284410813d21260d5471740098002112c01b824d1cba32a40ba88130cea0f047318009001608e42668cd100c212ac6fd80e504764ddc0d6845b027a2c6c333407d8002091c0cf807d016e3c54ae98e56816f01f40cf80dd1a5e11f40008247021a112c01b824d1c2239a416b830927862ccc6fe407d816e0bf4000844b006e11f422084b5128a091c0cf80dd021a093403e8e54816f0bf405b407da4da11cc327842900fa407c1518980816f067c0008247089600dc23e8441096a0374086824d0cf219d405b81691cc6399c16b847303ae4d141ec41698002112c01b847d128a067c06e80b7088212d425b8247021a09342e085c30bb645842fe880116221dc410487c50e7645ec144811d05261b4c0b440b78cea000423e894525be112c01b8247085210ac23084731cc608e405b8060833f00040c9c44b006e017c04890c281bb0714317817f01ba07143378ff91e2a) (q (ReplayFast.packedGroup 6 0x475b420980023ae2103c001185908060008eb283e7000475841f180023aea0f7c0011add07a60008ea483b7000474341d980023d3a0ebc0011b89074e0008fe083a3000478341c980023fb20e2c0011a05070e0008fb4838300047d741b1800236ca0d0c0011f61067e0008e36833b00047d6419580023cf20c3c00119b1060e0008fb682ff00046e0415f8002372a0a7c0011b05049e0008d94824b00045dd411d80023862088c0011c9104360008bfc81c3000406a918f1c8e00047c78df30a7e0382071c619054609ac1a69567010903868c58e3681af017c11c82db0002017c0488239227e2fe45fe8e3702b203e4298837107f207747238e4f02d614ea06ac00101aa39147ec8f03099619dc7a540d5800203547038f07161e26bc12c80d71b06026c1438f0901bb16c451040d78002058c23c880f0cee3b5a06ac0d5000244fc23c932901ae3d3c6488dc481af44fc23c9329135e096406b802520be49fc3ef40d58002035470c805f1922356206ac0011c9203546ac802522fe417a06ac09101a9035e00086771b2900ae2b4802a81ab000458784a502b2392406a928d0ce6393a06ac001161e566a041c1590105033e0008fd90cd63f6a065c00100be3b5a05ec0012b35020e1fc915880ef05acac3406d93ca2b4a02cc0e5016d00f6ace8ea2805713940d0401389ca05ec0ce400d854e0be4a8840098566013c00b4001805600f400480150002004c02f800d00b201b471f88171e8901be23885be80db002400a803d0002004c02f805908ea01946758f45021a074403b808f00b7113ca1786b7283900f601e90490056016c0368009002a004c0bf868900de00240328475011e00f402c80010026017c0868c8701062214599882f1d0a053c27a82670d024e7c7a1834b089e50bc8b08127091a109a041d40b007901be344847500ca0164000801300be04340048015190e3cfc0b384e9270e01bc55685290c56113c2d7406d80b2004c3448e1680b7016c01e858100da020c0098689113602e2041c0590002113c3448013086101b602c801300da239c3448f3e80df0164000801300be04340048ab10d12321a036c05900260004227806d1e7e1a0c7dd406d8026020c004405b80b2004c0048015019d00f6000801300be003400493970002017c622402b8012000423f89450bba4e5c225801300be005402b91f508ea026200bc091080631d40ab80f9030e032c02d4013802634bc00b802b002601a40048015000200f49cb80db1e260084a058885223a51ec037403d80b2005c0158009002a00347de802b00120054009805900020084a058885223a287ca7a806c802f0004920801300b20004048800900ba00ac01e80151f963ef401081b1002e115413281248117100c19980d501161d1c585402b8026494400986810002002400a802b089600dc9cb847f22ee036c5ae8945004209fc30e85dd25be48ac8fa829708c21a14070801b200212443cd84ba8057004c132823d0002490400080910012017402c868100563eec34284551f9d02de0b6950480571a040098001001200ac9cb8015089600dc8bb847f24822c7c05b84ab017a3bb430e813b28fa3e6c62587f1057e1dcc3ea8b5d255d02f6000844b027e1cbc03887f10fde187445d88990c6e15cc2d594cd0a1d02de0008009002a004c034802b272e112c1ea803722ee11fc4a285dd0d022c7c126803d01b60a4c5ae81eb147a0084230861d2456038414b868504a64002015c0130d0201640158069000200f4004801504da0a4c34280b71ef632c405e8c4b00ba113c11c80210fde18740068c23245642a409d80b1295502de0098009000226d424a800d00ba02447e780ff1f8500ae009802b20920032015c0010012017402c868106ce3eea009c009002a0374000802b030a004c72a80b7006e11fc4a280e31c1e0ee42598dfa816f002400a8001005606140098206811703fc20183330b164172009c0dd00020024045805d0056061401e80a103b600340f98239089e17a400a803f00b22fbc5f986851c86101405b8df100ce047406b80110026008c695829705ca012c08885911c761fd45348a5d14f212c415d4111889e08e417f832d01eb1dcc11c95490f36409c22f942f23662c8c1d7874081af0284227823905fe018406b95c111d20d5407a955b02222d3a06bc44f0472018417f8481065a1dcc06b800b11d2556a005c481089e08e417f879b204e233422f92df285e002c95d411d889e08e417f80e500c23e14019814b274e030caad81118cc2382a05bc00109c604c44a3816d0e6602da045c0010056061406e808b007a002400a8111089600dc23f83d522ee2d7412689450bba28f423092df01c2006c21e84910d021a147338405247e25244a78325043a0d248764111800200ac0c283a081170004048923b01160444000802b030a100c048803d0d02303c9da8c7481170004045802b030a1a0471e846b1cb50446000802b030a100c048803d0d02303c0ab8c7503b2061c065c0110d25022e000802b030a0374117402b81c603740158001011a29f400480150cb20034535808b07e601641dc83d6811700040468a7d0cb200340658001011a29f432c868107720164aea8eaa8057002400a829301c60374000802b1caa0474707820704c6112c01b847f128a4b7c1dc89790036) (ReplayFast.packedGroup 6 0xa1a05ec4fd0026192405e8647011a197423a824728ea042c1cc80cf0aee054401880d705e2035411e415185c600140f440d785460ef2067c3af05b102f6159804f007a043408880bd08e6033c0cf82d70d5a035c142873f0c85035e151861f0216063c1318889190205d414340cf854651bc0a8886f11fa05ac0b6882f050e0c3c75184f51056042a03dc085020e05fc5358647019d004e0cb836b07160dfc0cb801301ae009402f807a87170dfc06b805f024e19dc30f81d719c229fc0d8437f81ae065c917801286d701a401e433fa146012203dd22f17aa01ea06bc0d706d6324412140d7832e0e2c03480d706d60dfc01283b7078e0cfc16143c7937a0e2a1dbc38b076e05549ba43bf8b62007c1148824876f132c1c543b38cd607621bfc12709a626f40f7837f02150e2e0cb803c86d7065c50c803c813b019404e430582920c12041c09101050d663288b9080930acc0244343856629ba18dc46906b10c4e539881c84d311c4134431186360c4a08fc13d023d0b2636d84e084b7096c09341d592e2083a0dfc4dd0abe0b720dec30d021506d63d2820e81f71714254879e81ab1864108403d807a0bf418b401782ae100c048801701f60c4201ec2fd0027004c02f83b70239004e0428013007a03540da828502ae100c18c836b021a192423995890222412c0cf81bf050e07542af81bd061602bc66482c8837f04341b5958902220fac0df8673061506fe23981be8593163ca3241b586be004c01e8343063102d605a80d903b9064628692e30a150356085803d07160c6201ec36b021a192407c8091007a100c0ab80172b0a163c0da80d4807b0354085809101f24844936819f007a044206ad1cd017900ae39788450085004e27e80d5038e004c16490f724ea462c2dd85c300560644175cc91047d00ae1c2802a8593004c23884a509fa0354164803f003a0e9c1df90d1047e0bac7c781ed04990b2600983b3029e0b240e843b380be049c0d4c67703ad004e0e384fd01aa0acc027801321ee49d48c585bb0b8600ac0c882d905724eaca95419188e212941758f8f03220b84107853f05c50646a9587e928e240d40e0940103d100ae23884a5029e0ddc17681b102b20bac7c7912d083a148c12f81ef005616340af401389fa03548e582b3009e13f406a8013029e074496e8a2d0571004e3248013035206440eb867302bd06460c8836680273e3c252847105d61924029825f03de004c1764053894a11c41758159038e4b7450d80f901220d9c2418609296256149fd95af08060ecc2ae830318ea171c0b5859f0a2211bc02984db0306281c13943bf84421db21d7c66b03a10b26324823f0132180c1d782b8832302441d7819085030a04039410781ae021408383be855f0abc1e882c88337066c0f743bf832e349461c85d1021626bc12c861f054657f40cd883103de1c0474f4107a1ee0efa03ac107041d01b61b0819702da04bc036878f00e90f060ba8200877f0efc1e081971a490f061e083c7038a06621e3ca1f078d0f3e33b83cb998e06521e3d2dd078b19dc0ca912703b50f0606d83c103b20bc49ce81a087830f04301949a878319dc0ca43bf8492174408589af1872239c12c845125b632040ba82010c3e066a1dec66b02a205b4107415182a251ba042c08505690eee00f92d482031c0410c804081a30344080419b825e066a1b4c4ef0285021606b8085023a0ee44599308810b035c1dd83690632009415180850fee20bc6568ea306be261408543bb81ae43dc1b443b982d605b41c6830e831f042c187816d069a063c04343b799220c621d7c1cb01b50da6088836925ba331c0cf436986320576012801f22fe482a01ec03d28dd035e06a80d7042e132c15f805f192205fa070c6710559035e15a80d581aa035c8c583170572038411f815d1686042c82c83690fed057611f80e38ce20b62070c0e1137e0b62070c2b9006217440858c3901c6151206bc0d501ae03840ae8479135e4ca412c83af05460edc01292f6876f0ddc1c281271cee19ec0af43af875e324423c93290763463c7c7918b049a076c29f8194875f11e49948127048719c417640018002090a0f6c00103d90e9e0008b0087430004385439f80023e02057c001015d0e6e00090fe87330004892439780024c3a1c9c00121f90e460008c2e871f00046154389800234421c3c001176d0e160008bb887070004684438180023fba1bdc0011fd50de60008d0086ef00045de4373800230c21b8c0011a150db60008cf682170004085436b80022fe21b2c0011c990d7e0008e4a86a7000467e4351800233e21a4c00119e90d1e0008cf0868b000466a433980023c2a198c0011a290ca60008d0e864b000468243238002314218fc00118a90c660008d58862f0004703430f800237ca185c0011c9d0c260008d1685f3000468942f5800233fa179c00118ad0bc60008fe885db00046e342e380023eca170c0011fc50b6e0008ff085b3000478442c380023d42160c0011ea50afe0008f4a856f000464742b580023912156c0011fb50aa60008cf2854f00047ec429b80023f7a145c0011fad0a1e0008e4684e700047f3426b80023c1212fc0011b8509760008fe484af00046e4425380023f72127c0011fe509360008f4c847f000476b423d80023ad2117c0011e19085e0008f02841f)))) (q (q (ReplayFast.packedGroup 6 0x2c63f78899027615dc57b95e1016216ac24b845f085902c63f788990fd204ec2bb80e315ee578422585ab092e10b422d91990b62068203ec01306f616c4010807d04a6287c06d82092542070a03ed3850fde42a43f887d510461fa413f80130aee04ec5128af70e4e1cac0858069041218749cf832b06964d1c12e4069827640c4010816d16e606bc40681fa800f00ec0278013000e0e0416190f7055a15dc9cb82e321ee0ab4a64820f015204ec018844f04720dc4034802126b64fb494f87f10fd21fbc170816b10ba40d4854832d105640e4085829704f6047c16d80b12a1d001e01d804f0026001c16082b7272e43dc2278021270a065415f92a10fde00c409d81db11324fb494f80e3049a05ac05c832d1055001e01d804f000e4e1411c844f21ee03945f582ff1f0a03b407387f10fd21fbc3ea9035113209b403e819d04c6289c98a832d03e605acaf5939e80fb09b4227823900c2008c81a92a317d60bfc7c285770276038c085807d017a0cb4080841d299240e498a816b02e620ac1c8829f19da463424382ee82034d0c9cf829706960b7c9a383a90ab207a205ed0350382532498a816b02b9001e9c28239089e013c08082ff272e43dc2f4803f00d21fc43f487ef10461f5481a90a9113209b40a6819d04c64c54196800702d64e7c41580bc829b09b481a8101272e113c2f4803f0aee04ec07180b7035a06cc085816b02ea05cc0b8815d065a20ac0f48391071e10740189039053e00848c687cd0576137c0a681f482bb0704100861d083a4b64415414d864e0bba071c1390aee038a080c44f21ee004c17c8253270a15dc09d87ef215222640d680b702d605d4104825d065a20ac08580e385aa2bda043c67f02bd01de096820e807701a404a803b00ee0b0c09387af03b101de034809500ee0bb40eb85b104da00849c2861d23be1fc410c88bb10461f5433f863703f64d0c9cf815f06de0a5caf1810a80ef00748d7803d038e16ac90587df223a207ca9582f104ca3db201ec2ad0f5e0a9a01dc04f002600ec16082c3024e0adc07591712a5606543f487ef001e17649c9903521520afc43085770276045c12680b7035a2ca40ed816b172a2a5201dc013007611c48c58077007a4ba40718481010e008495081ef01e7235c0a6408781d60074281808681c70b848b8825e80ef06c417180eb0a0500ee009803b04a605fc15680a101c500ee09d80f3014200eca6491af05da07bc30e826d145e42f481d807704bd00ee0d8802501d6045c9ae88e307c61fb414b803a81e704ec2bb806900260e5c1c0825714ee03ac87987ef04ba40ec854834b016e06b461b820881c745c40ce403d870245c412b403b82020b92009c03d00760574009814f01c649b433b81d0807b00ec01e8013047d01d62bb8149062629cc23d810b027a2aa42c893690a8e01d2070d0c9066e0302042ca09055e281203dd2e9032901d653982ca807701d401d8085053a29cc08583e700f601a493681f901c219dc15340e194e6042c09e83e7053a15dca27821309fa01ec936864901c2180c0798045051207a2079c28904010386539810b03a608f4137936902d6320203dca7302ba00f40098c8b00f607bc0798577289d021601d80750c9200f414e80130132090c0ae80e1010a06a493681cb04b608b4085425b84b6180c0ce8187068a580a12dc2a706f20714b01424385562412116c03d027209d41168603078a287c0ce422d834248b482c41a982fe49d40d440e1807a004c04c815d0c92038493681cb0cee06840889059027640dc11640e184b60c6203dc09b161e05fa03ac07b00d200ec0fc80e102ba00f4009857704860a5423a844f285e507414682a3021617b412c867100e90a8e14e82a2851b052445c8c41051a1984338837085470f9c33894b7041d01ee03d803a852b1924158407b807a004c04c829d0c9201ea142c13102760c3a083c16d078102fe1b08001052a31ca03dc2ab117e0e8a01dc07b050a041c01e815d024e0adc0cc926d03b215dc53980b9027a0a240ed84e302da0e740098649078a1ccc206804523ce1ab42be81af0b22063403583e3197e029c39b80bf00762b92144c03d002619240a482ab05460f3c55480450b2101ee142807b020f00f40348107057d01ee01e82c30aee18640ae8127076611d415b839d089e50bca0e849700f632dc0ed4285850a057401e80130c92049c04c926d03960f2c0ec4285807a047401e8c050585048e04d8b0f057d03360a480a9024603348aa41f989fa041a0aec03d00260574175411781d615dc87440878f2605ac0b6838d041d00b62c185770535001e9c287e9206a00b43f790a920621fc4411827f00420d1c1a481f3025a05b499280b7010e06ac00385830576045c0fc81f50b6a2032131c19d2ad20a2a123c36f0429088e17192a1041d08460d094b3047900f617e803c8337116c2338c2481ab04fc3979611228d00f606a815d0079035606a803d004a1974313810a832f1cbc09e8577003e482c3ef90a11d062a1c287418f844a07ca06bc10b09fa15141cc821081ab004c18b40cfa556236205ec34b044501ee098816d2442478a01ec07b002600f418c814f0cba042c30f82631902066c0b5817526d2097a01ec0bd24da29ac1af803d195a099c41987d510121ff460a819f1902406c0ba830f0512) (q (ReplayFast.packedGroup 6 0x15dc1454029a4720b8a006c27907dd0016009800d000a0b02003c013058100160028007001a00a427e81228053001c002800d005201ea049c47902ce4b3c2944029812611e49c3862b09d2120415b839d02c62c3c4d78b77094e161c37892c5281a02ac7cf80288157076c05c871b0742523a03dc007001a024c126809d00f5001e006800702390036002800d015609240098257070200942e8810b1872089410440ab801a001c009836480df0594202874d29a6149c3e394a909da1dd4642400d800a003423c8cbd02c61744407881d0216058c03284a5038e4bfc0c68107048a01bc0729415232e41d47b980d1067602ac0978a8515060d8c54040ab84020eec0f7406f82160324a5280ab00de04bc07581ee80df296c52b84c314b100360028007001a129496e819f00de0a1c97684db09ca050c187406fa1ee4b741af848100b6002c03740cf894a05949fd95a729620c0c87c400b88e2002a037d0f70069016e23880f280174744037885f00163252006c005000e0c641dc80eb27420c62005c0df031612f400686aa800b001415f80050126001c009811d0582002c126805b013a23f40ca409d88ea4e5c612405b8136049c12591d68017001c08e82c300260b042bb800b073a0adc0498475011e00b40ec82c3181a16c40ca803108ea016c08582a51d0604240ed405b806210740498475011e0adc1ce81611172187409981db20a213d4457862b072a4dcc880402d88ea016a005c5770136049c8eb80eb025605840a4810b01da076a002c007005a001415682b5011a29f40c286590216067401895d5031d00160168007000a0d7c0468a7d030a196408582e32baa083c1a68144800b00b40058005011a15dc53e81850cb2042caea839f02a2272c20e8eea800b02342bb801323ae29f40c2865902165754535809d000a082204ec5770216054412c847500ca1204047809d06ba15dc06d80310e5e037430e80ce81bb165c5b0867f0725036e002823c819f1cbc2d880ce8017001c016857700260d940058591050e05d406d88fd033e112c01b917701ba128421b40dd889612ec06f8ae081b7004c1b2805911fa067a026c45f0c5a18ac9b9842c8017001c0098365021a013c005804d08962d7401a80bd889600dc8bb84b701f901360cf804d0222067c01885b100260d942bb80350c3a099c05e810b0e5e033e741863710de22dc21a882d0b9252ba05ec19f0062107420280bd052e476490284db019d02f63cd902705ca18ac83c404d806210740098365006a1dcc716861716ba28d4099804d052e0c3ca6e8cb2806b0444019c67f0615002e003801306ca013c02c819f00621074086832d00260d9411c8481017a187451a8133052e0c3c0058e0b204e233405480350066170ca5a80f516221d7c10e40bd80260d9411c844f0aee0c2c2cb87270179033e0b5816d10560c3a05ec481005e2dec3ab86c70b86185205bd2ab262900b601682ad005a001c1af82ed01d6009423a8013070215dc32b820f132e042c09e8335054a0b82017c62d03ed00b600380db000e00bc06780bd005e001c07580b7033a0ad423a865d054a0e640f98a2703fa1fe42ae802d10e24b2a05bc0bd005e001c06e865d016d03760cf857701d6195c187801f09ea03ac240912f0f261f740b5886d10564f5c1f840bd805e001c02c80bd019f05fc18c857708ea197408582a5000a07ba05ec0bd054e0ad432e810b04fa037205ec0e708ea02f409580ce817b11d42bb80eb004a197408582a5017a03b60b6830701ed02f62bb80bd0479039e08880cd845216c413387e2817b16c482f8e830fbd00be0038591019a02f4073817f06320e1c09281750cba042c09e9435005e225c0dd40e7804a21843fc870101ce417c15340e790c21fdc879812b0ad6137409e810b10ae025448b9080817b0a1c145825f0aee03ac05e8657040103360038059019a039c0bf88fd0361039e879886102561fe44388731033e067423a80cf80fe04f4141810a819b1644143828b04be15dc07586570402265c085813d019e05ac0a480cd282a294206dc01304ae0d94129857701d6004c05e8657041102f64cb80b7832e042a058c12d01d6007484a80b680fb18ac87084ab1675018600e911080b3013c050403b854e4e5c0ce401b8026016410440078076001c00d82c3004201f4107812d00c20ab406d82e32526289a030c20f0042004c1c084fd0aee4d6c03482230fd21fbc072844b033600dc9868899242201845ae82e123c60b44839879b09a2165c5bc407d84ca287c15680130702038c17192e905c213d409d84fd090251f485e87e902d621b49e7892d25de165a034c16d0242205405b405982da004c2bb94c90242070c40a805921d9006e003803b003601a450f81c701b616ac1368211270a09b43f490310fe21f5441188bb004201f40b6812d2b7e046c82781fb0c3a0d3c11386370cfe085203ecac103d101a6153802104fe4e142d887f11176208c3ea861d23be18dc9cf81fb044e19fc3838246803704ec8a1807d0fe21fa43f788230faa40c4854826d0162042c05e801b042221b409d85770b622894393872b00d207a4a4f91de8037112c0cd8037128a11045ae85dd25be28f4230801b087a027cabc823d26860a5c33f879b03e102f613680e30c3a4e7c195834b268e02f2071c19b0435) (ReplayFast.packedGroup 6 0x224c26c4041943e0004014803b80260d9412e825311fa309c0e1849723cd00b6239892a805300540004005853201b2000c001000a0acc009838100920f8c0148253005a15dc085840904ba00ec03b80a9046605241a0403b8702042c39782770aee0acc04c803a8053012400080050566004c014810b082e43bc022847902c626bc02a82090f1e010412e84e90b0e173429187b32132155423e893a80ab13bc0548fa701c101160098001000a00a402483e3056602641c0810b04ee0a4414c8084805301240098001000a00a423c8167135e0e9419f90a30b9a093a014c01300020e04002836504f201140148208808b004c000800500c20112024c01300020e04002804902160f9c13b805704a615dc09e84090e5e097402a902500d201de05c820880d313d40a48be480af004c0008005008a015423c80050092042c1f380130002015c104816d025e010412e858702c62a1485d835b291d015e02a804910390156002804902160f9c159809900a901260008005002600b40248045a146093a016c01300020e0400282b304a600b4104806900ae05848eb809b008a01da02bc0010026094c016820900d204c40b6857702c2015a034c01300020e042bb800505660d9404c8279296601a405881c301ca484412b402d802600041c08253000a00b4069825d09ea20acaf3816b0696429c5cb8257008a070a03bd39d038500b60098001070200141598365013209e409d802c80931d34024807708f2059c2e640778002004c0308209070200141b2827900534f0401487f080c31d340a9806108e21732030c01300020e0400282b326aa0aac130828f0132435202ac2b301b9012e85982ce808305b4223402d82960a3c4e940298faa4792006c4b92b82569a000c00505660154014809b001a042c00095d514fa0e6412c802d0aee010440a8807105e012c6a6820e809742843978d29144501062bb9131078607ba016c2a9055a01ec18a80ae80030014006810b07ce00a402a802d000203b41af4001801a001415980290136042c1f3800100aa00b42bb872f00770a4407e402d82160ad40bf813900c1003600282b30052026c592802900aa00140068577005a02ac002805500520034159809b005a01dc1428577056600ec0b680410d0e02c40af838506ee03140eb83a72701010618c802501d608840d68819008100ee187827903de0fbc187402d800a0154014800d056600b409d80f3063100b60a5828f117e53b2014c055000a00a401d810b0732012c032809d00f615dc0168169041d01fe27183e8805b11d4032810b04ee1024056807f011e02e41038373005a033a03fc18d0b22029c100407b87ce07cc0ce816d144e1fe43fd8871215248d451c81aa8097042c00282b3013202fa01dc02900aa0014025806508ea02740b0807f007615dc03d820f05c605b409884e3016d01ee0b0847500fe0194068816d0262138c02b808f00f602de5138119016e1fdc04f80e5214215641d4407b830e0d1401680f480af06342c88a8a809700a402a800505660264025857700ae0d7c10780692992039490882e280af0014014805505660264025805700ef15dc159828f05f60344507816d13c61abc50680f709c615dc03484c50b4d012e156868300ed00a602a80050566019c0148475013a052403f804b02162f3c15283e70b2201ec18284f912da030409e8abd1596441c3978a8b02ea0b82060c19d25d20a2a025c02902923104033809d00aa00141aa803b0096040417188fd05c1012e0a4835508ea01fcaea80a9268e41441ca862b220203049b9804b064207ac65941018292310423a807f05660c142318469128600b49ce80f58d06068201dc2ad273a0672014c0050566026407a810b07ce000401d8577027a04041af947d0fde42a40d980e5242200a2080c10b00020f9c15980990e5e03f4159829081fb282450787bf142500ee0028055055a02bc2f4803a81eb00141598099015201540a580f50aee03f41af813b13be015c2c882e304e2094460f40fd800a01541598099029603d402b82b3051e0bec4e9813b01ef4e740cf40f5856a23ac15640f3804a03ac11083dd008103b608b82ec801b0ad4156800d02fd039e34381f081b71a1c14d40d1a73a07a201dd39d0075033e341823c817303dc44b83c2815f1a0c1534077856a0ab413c82b5007652cc0f94055800a0acc02a809b161e239c0e38471087602bc274807701b6114414788bf01be182c30389011422087c0dc8791142901de02a80050566026c587843b015e12948c580b900ee1a1c34682f081732c3c159858701a102be00282b3013602e42b5825f05c2003414340ab86be083c05882ec80ef0b6c0af800d0615015600288e7094a02ac24084e900b63ba403b8b0f25fe147402a80ce80ef1204238805b21ee4b7425282b30132036c73e80df07da02bc03b8165082e03761488343141101de159809909d24de42918077031615241e981a6815f05b406e407793da273c3438077015d037e16d88eb061502ae87b92dd038e1294473800506d2037c0b18b0f26f201541e680c9295202ac1be40df800a0acc04c80b90ad60a1c1708201038209e4a5940dd8d0e083a024c0490009036e15980990b0e1b0c068c85f27e6042c3c7800121b902e60c68107000a27ac055c59500931e1c024407b8ad6))) (q (q (ReplayFast.packedGroup 6 0x5048ae840f030202a407c80910566013c8b68002808b000400581d704da01140ef81ee808b157c26e82dd070e049408185b10209002e048800a8033003400082b3009e0a1c00c80a100ba067c7aa83188033044400c80cd063100d69b990b123710066006828700020244005846b033d003601a80010566013c006828b0032028402e819d14ca05fa00cc019007a05fa00cc28b06da0004048800b033a00c4257918510e621d445287ff001e07cc0bd84e5189a14f4044855d12c61d8c14b840f1dc5003e00080f901220acc027814107f2079c0ee858f02d645b40228088801b00d400082b3009e11c400c800f00ba012447381c7094a056430385ff001a09fc20980e5115a569c2c6831b0a521ac414b865122d20b3a024c00103620ddc12f81c71f1e170c2dd81ef225a31342ae906e8033006421d804100761ebc0e940418f5e08f201dc03b280100660208019010e075a00cc0010122002c21d80010122239c252836702b203e48a080490186032420194b100a20c7400c80b48093000404882b3009e071c252836702b203e48a0830107f24de44a7820b2ab607741f082ce808311c4000858d0082097c13481c7094a056483780b303de01bc36785c70b3a16841329175183605ec085951101b20a4c1cd8ad48083456c000403580020acc0278287056a01041858569006a003c0cf8c4d1f1e0c3a01ac03500830a1c00082b3009e16340208049001e067c29f8269061d012618c80010b1a0444134931b061d011614b91bc808300042c6810d010500ee3f587f6806f0004364860916160b9430681e4805b1c9c86c4003a3b60b9c3ca82928003004c0008003067100a6a9587f1104622ec13f801f0c3a238c06a863703f60a8441f401b803a461c11586dc800f21b48cc892d08d201f2002c8990321000e00380030002005462983150572006c0a780050a6608fa002c00118a6001c00183150572005416c861d000a085c00d814f10ee09ac01884750cba0a9406b401b85b218745358ce1047d001e000801505b207440038683047d001e00081d10006001410b801505b2001c04680cd029d001e23a8a7d0506042c2d8872f29e20bda001c001000600a418b4003800e000c000814f000a085c18b801518a6028415c841d003a009416c826514ee18743f887e910961f5481a84db0059001e00081d10002000c0a782e9062d000e0008317002a0b6400d80030002001410b8317002a0b641798c53000e4e5c19682b9083a00c4010827f270a1fc43f487d5206a00b698a816b231a1f349cf84e3013e3cca003c001000a085c001831704ca001c15c80310572107400a82d903a2008401b810b005a15142718135076900de010813f27e100b627a80a900ce074400a82d90b620bcc629814b268e20ac7d393a7069606248a482f7041a16943939027045d001e00a82d903a20bcc629844b16ba02f400340038002001410b83170b2209ac2af84dd0006025448b814f002a0b64200952a8007000418b801505b2006c0008005042e09ac26e8317002a0b64629800301420ae420e84012709000e0008005042e09ac18b801505b200b415c80e30a8a259c1328002805b0004002846b042d002e23f803708964844220823b079a08da002c00100260ce4002847900ca0004005848109d207349c3808f0c562c3c4d78c5305e62ab40d2913701260a0c87b809a8017000400293550a8a26bc12c8b0f094a14740e385ab001600fc135809b0a7e0b1416682b90fee0d6440f8f6d03a1002e00a800500024d542a280650002053c135809d087d001600080130672001400580010053005400d82d88017001400582b3005a00a400e80250002013c18f8323002a074416c8265001e453c30e82b90fe21fa420e87d5206a21b48c6922b0a064c5497a829f054203a407784ad273e1f343e78113014900b600a803b000a00b400e84e900020b64132861d229e1fc445d84a5067a161c003403b8002002c0a7402d8002001400580290876007413589670f6100a6000814e803723ac11f400ba1ee006c0028001002a0b64014826b001623ac065400b8002005416c81d125ba002c00340298002006c2a292dd087d006e00d848100b5006e000826b25ba0ae48c288750ffe557a003c67f045d001618b800180020014014802d00260824129800704ad000601480010026006c17c81988037000493a8005005200b4009820906ca0dec12b812d243d0016000801b0c8e29cc0028029005a004c10482530732042c160816d0aee01fa00dc005000200a40168473002608241b282530076006ca6481c30896246423e880b28c50016014802d00264b74002820906ca070c0b6812d00424c543fb911d072e01ca003c0eb0aee195a002c0010c8e29cc014802d002626bc00382590412042c15583e7000900b601680290002004c189814904a6308416082ab053201d2016c029005a0104009836504ae46bc1294041828e0002016c0010052287c02084f524da004c07882f907120ca41b2837b04a600b42bb813b038600c405480fb00424d6c94f80450fd21fbc0b5817302e2125c43690a910561e7c219852b021616f425584c50b9e172c57381b30e060f940314045806204ec2bb935b253e1fa43f687ef02d605cc0b8886d10fe226441584330a56143c08584ad0b9e172c392872d0592) (ReplayFast.packedGroup 6 0x17c1768025003a1e9410784e3026a25c43f487ed0fde21b43808899001a0b8c21988672056010a006c9710fde226468383710902112443585d927260f5459482db022a00440854007800a003c156800b1a0e0dc41af80030902000402e80a105da0b8c00e802f000e1e943f481d4801700141af800300020bc4005805f05860bb41158025003a255c3ef911d001e0ab44b881b480170014178837106be000c000800f055a002c176802305b61e9410780090216045444e87f318d9002e00087a51a36083a002c0030002002c002805f012e003400c8047003a006c01e8027005a461c3f788990066039c41480de8067461c3f788990fda1c043f4886d003a0094000803303d204d4015810b080e055caaa851a806700042c592ca805b120402782b703b606544b887e9005e001a013c8eb057d006e0068003001600140008019008e00740128481089221ac2ec83d51cde1e9400d8027005a461c3f687ef0e022264073882900560cc4085939300231eac008402d83b60124035402781b60afa00dc77300961542006c001000a0032008c01102ee00e2002c00b0006001400d803d2a561fa4016802505660164000804f090200cc0178027000e138c1b94033803a07a44b887ed0fde1c0444c80431052211411a8182805b006400e82b300b2013c240836d033a00bc9e68007800e46642e1804c803700141598059090200040cf841d00320ad400d830b0f4a0c3c271801f004e1f7444a802d139a219a013c41d0756212a00dc41d0b16231c965830f0c3a0f7a002c2b300b2000402e8319036209b4018918f02fe00140af87a503de2c4c0bc4005883a231c19981ef16261c8430e84e31972116443780048017000c005803f004e025c019800f006a006c0ec86870391006e00d867f00d500d600e80250002162c463803503b20a9c11e9187026a1fa43f687ef206a1c0444c802b0216101c0ab81e703c6276c072816b010100d600e80250002006c15f81db12e21fb43f787011132010c01580e528b2042a019c1110d060472013c00f0016000c0008027003a00cc01a8041054e072411e8049826a1c9c2ba8b3e8083002c00080030f5e009a01ec7a5000100ce00580030002231c00783330e42010401e826d2a56104c3f788991089009e088803302220ccc39083be80170004005805f008a23ac18c400b8016000c000800f004e01240d8817f083a1e940f784e300a2057c775882880a310742c589cd259501260018001004600d4024810b00a20684153816f047901460018001004600d4024810b00a219fc0c1816f03e1014633f829a8093000402481c50011012600080490012055c34d86a30dc20dcc1848757026a1c9c3768ace80930db4004403580021e940014027801e000c0008319056a1e94187810d061a00240854023812203fc0458292801f0064001400b80060004005800f00be011404b8279003205fc3d28b1304820e9c4f88c3b13a100668c78000801f0004001800b231e1e9400c800f248209b40f78b1302f2057a00cd18f0f4a0ccc920872103ae09b40bf8b130c3a01c43f888bb0b6218da007d24102fd002e0c983188007002c001800105c20d7c1928383003a003c2f4801905c612bc39892310a7e21bc439887501ca03bc10790a1111e22943f387ff1f1e44cc8be88d923720ab40ff849709ba157c3ed850709aa14d446986b90f12068a00cc00f00060d7c1708d0706e202849c9813705860ab426e855f004e2cb2007c00b00060bc4174835e8017000c00082e105da0dc402f805d00160b8c0078a1f041e31342ae8082801f000c000805f00ba002c17182e1230a21d43ff803106e20ab462d800f041d000e00180190046012401a81c1049a09e48c386b10fda1c0415e91328093008c00c8003009223ac532819480930064001804791d60004022c05f024d00d6000805f04bd008e00c800308fe00d422491d51cde1acc011824d0d0e03141394023a3aa1acc23f84491cde4e4c43580230956176409b800100be011c13c80450d620a5c1ac404582fe13742af804528ed011e09382bf09ba157ca958045858e1fa201ac003008e05f400180298d0e011a00cc0030002003608e805f24020c62001c019001a0004159804f0026000c2f480a100ba00d41a9835104da070412f8a77006200743f487ed0d62104c81a886d0e0203bc07488d910ce10cc29583c90992080c42888b50ed600a201ac2b3009e028401a8025003a535c0228a6503d10116000826d2a561fc43f487d5206a23640b5954f20d900d6000805d0566013c05081b10043008420e84dd120d000e00c800d006a074c001839f0402011409a826d0002002c0e0841d00420ed2001c019006a074c0228035001a0bd427e8001012203e40a083f903ce000c2c740458f5e097a01ac019008a009401a952b0fd21fb443687010e62255c11481a0806b003400c8045004a0074a6b804108fe00342af84dd0032011416e810b00020acc02780a906aa2354136952b0d621fa414b90350ca223640b591cf08d213dc33181cf0bba00d2022c00d0abe137400c84fd0002011402880910092163c07c958502161d743979135136e3baa028c46b03610126024861d00a205ec21c81e880a318742af84dd140e07a401081b6809300042af84dd01f205048ae816b0006281c0c3400381f2)) (q (ReplayFast.packedGroup 5 0x94c006810b027e09ec63687e90fda1fbc4368701113238941bd85c114fe10b40e18497094210cc93c841313de1324afa400d8026000c0028001245e0d9417c8329000e095cac482e906f5002e07d918f094a071c0ac80a3018d001e009800306520be4002800100be191c048836508e649b492081290386094c00b841d0062042c09f8c6d0fd21fbc81a886d1132461412e87a50412138c08a884b0322093c30b87210b16103c3e580370c7900160018013000e001423a80012652002629982c0800f004c0008003000a286412b4005800a000c0098365000e004c001825705a60b02003c01300060d940028257003a00941c08001000e094c004810b027e0a043f687ef0e02226401582090f4a06fc12e40098026000c1b2801d06520be4000840302ae0024005825d0f4a082409a89710fd21fb43f7886d0e022264414824f0b161ebc1bd800d001e070c97a8ac309924672007c3eb08fa4584214842b08ba12a49b98af906ea175c1888230801b1cec102400b8002055c1b0801d004a000c009838901e2535c26e82092a5604143f485ab206a10a419788d8801300040ab84030026000c1b2801d001609743d28209026a25c43f687ef0e0222648ce882901ca093c2c581e10f5e09fc0b5837b217a0022005c01300060d943d7802106f6002622481c2800f004c0018257000210ec8c7820900760972002c0030002004c1c0836500be0014129827f239a49041bd81c30b6200c4003810b0e5e04fc63687f10fd21fbc45d886d113218dc22b8190800f000407c805f0122000c00982f90012100cac2825d18ea157405d40058002017c00191cd00a5000e00a80050002000c23a93290586286429982ec800b00140018475000205549949374800b000c00280070a6600048c7815b117209644de8025009e0afc00f861d0f4a076c271800b062a065420e850106ae1f5c3fb8837262a043c12a400b807e0032003c003000e0004159805f070a4e740d883150d06075a003c0030002132c0224005800e0014014824c800b001c01480030002055445c82590016001c00282bf009e00fc30e8877032a0c54006c3a708860762005c007000a002c0028007000630e4014803f00020ec40f683a70759001e0018475000d002e299824c800f4ca40004005800600040028007070a0c540d8800b02fe0004006939d00890036269800f03dd002e000800704be0e1418a81b1000201e47ba8044800f017402f40058006000400381d7001605fc00681ef000a003e4de81bc801b075c26980048017075c00080790009001e0018a190001001634180448007000c000800506be002c00782ad000e) (ReplayFast.packedGroup 1 0x98003000e095c00480050006004c07d8473000e095c012832905f2000491783650016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45069 : (runProg 6 (evenMask 217) (s45069,get4 s45069 0) p45069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h39 h44 h56 h71 h74 h82 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s45069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3403,Z7839,(R u1 Z3 1)⟩,⟨(R u27 Z945 27),(R Z4794 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1644,Z6080,Z1644,Z1644⟩,⟨Z2677,Z6934,Z2677,Z2677⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3670,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1115,Z5060,Z1115,Z1115⟩,⟨(R u101 Z1998 101),Z6451,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2871 56),Z7306,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z616 u108 108),(R Z3990 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u74 Z1345 74),(R Z5363 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2339,(R Z6614 u104 104),Z2339,Z2339⟩,⟨(R Z3103 u108 108),Z7460,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z753,(R Z4382 u36 36),Z753,Z753⟩,⟨Z1516,Z5799,Z1516,Z1516⟩,⟨(R u44 Z2453 44),Z6784,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3260,Z7704,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3491,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1001 18),(R Z4831 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6234,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6979,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3752,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R Z5092 u36 36),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u98 (R u74 Z2152 74) 98),Z6485,(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,⟨(R u121 Z2934 121),Z7351,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z665,(R Z4046 u8 8),Z665,Z665⟩,⟨(R u91 Z1391 91),Z5432,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2376,Z6664,Z2376,Z2376⟩,⟨Z3158,Z7483,Z3158,Z3158⟩⟩,⟨⟨Z784,Z4546,Z784,Z784⟩,⟨Z1539,Z5968,Z1539,Z1539⟩,⟨(R u121 Z2523 121),Z6828,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u56 Z3278 56),Z7727,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3564,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1038 u82 82),(R Z4886 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1813 u97 97),Z6302,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2802 u120 120),Z7007,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3826,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1212,Z5146,Z1212,Z1212⟩,⟨(R u44 Z2224 44),Z6514,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),Z7385,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4178,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1426 91),Z5507,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,Z6694,Z2414,Z2414⟩,⟨Z3194,Z7655,Z3194,Z3194⟩⟩,⟨⟨Z810,Z4690,Z810,Z810⟩,⟨(R u27 Z1558 27),Z6008,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2579 98),(R Z6857 u104 104),(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3309,Z7786,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3614,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u21 Z1099 21),Z4980,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1893 101),Z6330,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2854 u120 120),Z7030,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3874,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1250 u120 120),(R Z5270 u36 36),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u37 Z2284 37),Z6582,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7432,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4254,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1500,Z5691,Z1500,Z1500⟩,⟨Z2437,Z6728,Z2437,Z2437⟩,⟨Z3210,Z7678,Z3210,Z3210⟩⟩,⟨⟨Z826,(R Z4765 u8 8),Z826,Z826⟩,⟨(R u91 Z1598 91),Z6044,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,Z6879,Z2639,Z2639⟩,⟨Z3353,(R Z7808 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3446,Z7843,(R u1 Z11 1)⟩,⟨(R u91 Z970 91),(R Z4802 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,Z6084,Z1649,Z1649⟩,⟨Z2688,Z6940,Z2688,Z2688⟩⟩,⟨⟨(R (R u7 (R Z326 u5 5) 7) u39 39),Z3692,(R (R u7 (R Z326 u5 5) 7) u39 39),(R (R u7 (R Z326 u5 5) 7) u39 39)⟩,⟨Z1141,Z5064,Z1141,Z1141⟩,⟨(R u121 Z2093 121),(R Z6461 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2875 56),Z7337,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z622,(R Z4002 u8 8),Z622,Z622⟩,⟨(R u91 Z1378 91),Z5382,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),(R Z6619 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3118 57),(R Z7465 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z763,Z4438,Z763,Z763⟩,⟨Z1521,Z5851,Z1521,Z1521⟩,⟨Z2465,Z6789,Z2465,Z2465⟩,⟨Z3265,(R Z7709 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z1005 18),(R (R Z4839 u8 8) u36 36),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6258,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u101 Z2734 101),(R Z6984 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3757,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5108,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u98 (R u74 Z2163 74) 98),Z6489,(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,⟨(R u121 Z2939 121),Z7365,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z670,Z4062,Z670,Z670⟩,⟨(R u27 Z1396 27),Z5443,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2380,Z6668,Z2380,Z2380⟩,⟨Z3174,Z7487,Z3174,Z3174⟩⟩,⟨⟨Z796,(R Z4578 u36 36),Z796,Z796⟩,⟨Z1543,Z5984,Z1543,Z1543⟩,⟨(R Z2537 u97 97),Z6834,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨(R u56 Z3282 56),Z7731,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3574,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1046 21),(R Z4895 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u98 Z1847 98),Z6307,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2806,(R Z7012 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3835,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R Z1222 u8 8),Z5175,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2230 44),Z6522,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2974 121),Z7392,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4198,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1430 91),(R Z5544 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,Z6704,Z2418,Z2418⟩,⟨Z3198,Z7659,Z3198,Z3198⟩⟩,⟨⟨Z814,(R Z4740 u8 8),Z814,Z814⟩,⟨(R u27 Z1570 27),Z6016,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,(R Z6861 u104 104),Z2594,Z2594⟩,⟨(R Z3315 u120 120),Z7790,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z247,Z3619,Z247,Z247⟩,⟨(R u21 Z1103 21),Z5005,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1901 101),Z6336,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2858,Z7034,Z2858,Z2858⟩⟩,⟨⟨(R u44 Z574 44),Z3881,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1254,Z5315,Z1254,Z1254⟩,⟨(R u101 Z2304 101),Z6590,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3052,Z7438,Z3052,Z3052⟩⟩,⟨⟨Z721,Z4278,Z721,Z721⟩,⟨Z1504,Z5736,Z1504,Z1504⟩,⟨(R u44 Z2441 44),Z6767,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3233,Z7682,Z3233,Z3233⟩⟩,⟨⟨(R u65 Z872 65),(R Z4772 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1621,Z6056,Z1621,Z1621⟩,⟨Z2647,Z6883,Z2647,Z2647⟩,⟨Z3372,(R Z7812 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7847,(R u65 Z25 65)⟩,⟨(R u91 Z979 91),(R Z4810 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1653,Z6090,Z1653,Z1653⟩,⟨(R Z2696 u120 120),Z6944,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z396,Z3729,Z396,Z396⟩,⟨(R Z1145 u85 85),Z5073,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2106 121),Z6470,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2879 56),Z7341,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z631,(R Z4014 u8 8),Z631,Z631⟩,⟨(R u91 Z1382 91),Z5394,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,(R Z6623 u104 104),Z2358,Z2358⟩,⟨(R u121 Z3137 121),Z7475,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4478,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1528,Z5879,Z1528,Z1528⟩,⟨(R (R Z2483 u104 104) u108 108),Z6818,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u56 Z3269 56),Z7719,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3521,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,(R Z4853 u8 8),Z1022,Z1022⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z6264 u104 104),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u56 Z2755 56),Z6989,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3787,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5120,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2177 44),Z6500,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2943 121),(R Z7371 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z675,Z4130,Z675,Z675⟩,⟨(R u27 Z1401 27),Z5458,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,Z6675,Z2389,Z2389⟩,⟨Z3180,Z7637,Z3180,Z3180⟩⟩,⟨⟨(R Z802 u8 8),Z4650,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1547,Z5994,Z1547,Z1547⟩,⟨(R u18 Z2554 18),Z6838,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3293,(R Z7772 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z177,Z3579,Z177,Z177⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4914,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6317 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u56 Z2811 56),Z7022,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3854,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1233,Z5191,Z1233,Z1233⟩,⟨(R u44 Z2239 44),Z6532,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2978 121),Z7396,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z706,(R Z4214 u36 36),Z706,Z706⟩,⟨Z1470,(R Z5598 u36 36),Z1470,Z1470⟩,⟨Z2429,Z6716,Z2429,Z2429⟩,⟨Z3202,(R Z7664 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z818,(R Z4752 u8 8),Z818,Z818⟩,⟨(R u91 Z1584 91),Z6022,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,Z6871,Z2616,Z2616⟩,⟨Z3321,Z7794,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3645,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u18 Z1107 18),(R Z5018 u36 36),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6340,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u56 Z2863 56),Z7296,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z586 u10 10),Z3903,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5325,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6605 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3074,Z7442,Z3074,Z3074⟩⟩,⟨⟨(R u7 Z729 7),Z4302,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1508,Z5752,Z1508,Z1508⟩,⟨Z2445,Z6773,Z2445,Z2445⟩,⟨Z3240,Z7686,Z3240,Z3240⟩⟩,⟨⟨(R u18 Z898 18),(R Z4784 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1629,Z6066,Z1629,Z1629⟩,⟨(R u56 Z2652 56),Z6923,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3378,(R Z7816 u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3472,Z7852,(R u65 Z31 65)⟩,⟨Z989,(R Z4826 u8 8),Z989,Z989⟩,⟨Z1657,Z6097,Z1657,Z1657⟩,⟨(R u37 Z2703 37),(R Z6974 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3746,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z5081,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u44 Z2118 44),Z6478,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2929 57),Z7347,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4026 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1387 91),Z5405,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,Z6654,Z2368,Z2368⟩,⟨(R u121 Z3144 121),Z7479,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z778,(R Z4515 u36 36),Z778,Z778⟩,⟨Z1534,Z5954,Z1534,Z1534⟩,⟨(R u57 Z2490 57),Z6824,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3273 56),Z7723,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1034,(R (R Z4859 u8 8) u36 36),Z1034,Z1034⟩,⟨Z1799,Z6278,Z1799,Z1799⟩,⟨Z2784,Z7003,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z497 74),Z3811,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u56 Z1205 56),Z5136,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2217 u108 108),(R Z6504 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2947 57),(R Z7375 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z685,(R Z4150 u36 36),Z685,Z685⟩,⟨(R u91 Z1422 91),Z5481,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2406 u39 39),Z6681,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3187,Z7641,Z3187,Z3187⟩⟩,⟨⟨Z806,Z4670,Z806,Z806⟩,⟨Z1551,(R Z5998 u104 104),Z1551,Z1551⟩,⟨Z2568,Z6852,Z2568,Z2568⟩,⟨Z3300,Z7782,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z187,Z3596,Z187,Z187⟩,⟨Z1095,Z4929,Z1095,Z1095⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6325,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2847,Z7026,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z550 91),Z3861,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1241,Z5215,Z1241,Z1241⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6572 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2982 121),Z7428,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4230,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1495 u85 85),Z5636,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2433,(R Z6723 u104 104),Z2433,Z2433⟩,⟨Z3206,Z7674,Z3206,Z3206⟩⟩,⟨⟨Z822,(R Z4756 u8 8),Z822,Z822⟩,⟨(R u91 Z1591 91),Z6040,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2626,Z6875,Z2626,Z2626⟩,⟨Z3339,(R Z7804 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3663,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1111,Z5029,Z1111,Z1111⟩,⟨(R u101 Z1940 101),Z6344,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2867 56),Z7302,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z602 74),(R Z3978 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1307,Z5341,Z1307,Z1307⟩,⟨(R u101 Z2322 101),(R Z6609 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3099 u108 108),Z7456,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u7 Z738 7),(R Z4330 u36 36),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1512,(R Z5771 u36 36),Z1512,Z1512⟩,⟨Z2449,Z6777,Z2449,Z2449⟩,⟨Z3251,Z7700,Z3251,Z3251⟩⟩,⟨⟨(R u18 (R Z906 u17 17) 18),(R (R Z4789 u8 8) u36 36),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨Z1640,(R Z6070 u104 104),Z1640,Z1640⟩,⟨Z2662,Z6928,Z2662,Z2662⟩,⟨Z3385,Z7835,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,Z7840,(R u1 Z5 1)⟩,⟨(R u27 Z954 27),(R Z4796 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,Z6081,Z1646,Z1646⟩,⟨Z2681,Z6935,Z2681,Z2681⟩⟩,⟨⟨(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),Z3689,(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39)⟩,⟨Z1135,Z5061,Z1135,Z1135⟩,⟨(R (R Z2009 u71 71) u104 104),Z6452,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u56 Z2872 56),Z7332,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z618,(R Z3991 u8 8),Z618,Z618⟩,⟨(R u74 Z1352 74),Z5366,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2341,(R Z6616 u104 104),Z2341,Z2341⟩,⟨Z3105,(R Z7462 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z754,(R Z4383 u36 36),Z754,Z754⟩,⟨Z1517,Z5820,Z1517,Z1517⟩,⟨(R u44 Z2454 44),(R Z6785 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3262,(R Z7706 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨(R u18 Z1002 18),(R Z4835 u8 8),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u98 Z1752 98),Z6236,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6980,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3753,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z5095,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u98 Z2160 98),Z6486,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2935 121),Z7352,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z666,Z4050,Z666,Z666⟩,⟨(R u91 Z1392 91),(R Z5433 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2377,Z6665,Z2377,Z2377⟩,⟨Z3166,Z7484,Z3166,Z3166⟩⟩,⟨⟨Z787,Z4550,Z787,Z787⟩,⟨Z1540,Z5970,Z1540,Z1540⟩,⟨(R u121 Z2525 121),Z6830,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3279 56),Z7728,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3566,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1039 u82 82),(R Z4887 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1814 u97 97),Z6304,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2803 u120 120),Z7008,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3828,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u56 Z1214 56),(R Z5150 u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2226 44),Z6515,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2955 57),Z7386,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z699,Z4182,Z699,Z699⟩,⟨(R u91 Z1427 91),Z5510,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,Z6696,Z2415,Z2415⟩,⟨Z3195,Z7656,Z3195,Z3195⟩⟩,⟨⟨Z811,Z4726,Z811,Z811⟩,⟨(R u27 Z1559 27),Z6010,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2581 98),(R Z6858 u104 104),(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨(R Z3311 u120 120),Z7787,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3615,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u21 (R u18 Z1100 18) 21),(R Z4981 u36 36),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u101 Z1895 101),Z6333,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2855 u120 120),Z7031,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,⟨(R Z1251 u120 120),Z5295,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u37 Z2285 37),Z6584,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7433,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4258,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1501,(R Z5710 u36 36),Z1501,Z1501⟩,⟨Z2438,Z6729,Z2438,Z2438⟩,⟨Z3211,Z7679,Z3211,Z3211⟩⟩,⟨⟨Z827,(R Z4769 u8 8),Z827,Z827⟩,⟨Z1606,Z6053,Z1606,Z1606⟩,⟨Z2642,Z6880,Z2642,Z2642⟩,⟨Z3355,(R Z7809 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3447,Z7844,(R u1 Z16 1)⟩,⟨(R u91 Z971 91),(R (R Z4803 u8 8) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,Z6085,Z1650,Z1650⟩,⟨Z2689,Z6941,Z2689,Z2689⟩⟩,⟨⟨Z390,Z3694,Z390,Z390⟩,⟨(R (R Z1142 u82 82) u85 85),Z5066,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u121 Z2096 121),(R Z6462 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2876 56),Z7338,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z624,(R Z4006 u8 8),Z624,Z624⟩,⟨(R u91 Z1379 91),Z5383,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),(R Z6620 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3124 57),(R Z7466 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4446,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1524,Z5852,Z1524,Z1524⟩,⟨Z2471,Z6790,Z2471,Z2471⟩,⟨(R u56 Z3266 56),(R Z7710 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1008,(R Z4842 u8 8),Z1008,Z1008⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z6261 u104 104),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u101 Z2738 101),Z6986,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3763,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5115,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2170,Z6490,Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z7366,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z671,Z4098,Z671,Z671⟩,⟨(R u27 Z1398 27),Z5447,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,Z6670,Z2381,Z2381⟩,⟨Z3175,Z7488,Z3175,Z3175⟩⟩,⟨⟨(R Z798 u8 8),(R Z4582 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1544,Z5986,Z1544,Z1544⟩,⟨Z2541,Z6835,Z2541,Z2541⟩,⟨Z3283,Z7732,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z172,Z3575,Z172,Z172⟩,⟨(R u21 Z1051 21),(R Z4902 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u98 Z1848 98),Z6308,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u56 Z2807 56),(R Z7013 u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3839,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1228,Z5176,Z1228,Z1228⟩,⟨(R u44 Z2233 44),Z6525,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2975 121),Z7393,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4206,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨Z2420,Z6706,Z2420,Z2420⟩,⟨Z3199,(R Z7661 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z815,(R Z4744 u8 8),Z815,Z815⟩,⟨(R u27 Z1571 27),Z6018,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2597,(R Z6862 u104 104),Z2597,Z2597⟩,⟨(R Z3316 u120 120),Z7791,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3620,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u21 Z1104 21),Z5010,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1902 101),Z6337,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2860 56),Z7035,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u44 Z583 44),Z3882,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5316,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z6592,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u44 Z3066 44),Z7439,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z724,Z4282,Z724,Z724⟩,⟨Z1505,Z5737,Z1505,Z1505⟩,⟨(R u44 Z2442 44),Z6768,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3234,Z7683,Z3234,Z3234⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4777 u8 8),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1622,Z6058,Z1622,Z1622⟩,⟨(R u56 Z2648 56),Z6917,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3373,(R Z7813 u104 104),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,Z7848,(R u65 Z26 65)⟩,⟨(R u91 Z980 91),(R Z4811 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1654,Z6093,Z1654,Z1654⟩,⟨(R Z2698 u120 120),Z6945,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z400 u71 71),Z3739,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5076,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u121 Z2109 121),Z6472,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2881 56),Z7342,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z634,(R Z4018 u8 8),Z634,Z634⟩,⟨(R u91 Z1383 91),Z5400,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2361,(R Z6624 u104 104),Z2361,Z2361⟩,⟨(R u121 Z3138 121),Z7476,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4486,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1529,Z5895,Z1529,Z1529⟩,⟨(R Z2485 u104 104),Z6820,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3270,Z7720,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3522,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,(R Z4856 u8 8),Z1025,Z1025⟩,⟨(R (R Z1787 u36 36) u39 39),Z6270,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u56 Z2764 56),Z6990,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u74 Z486 74),Z3789,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1201,Z5125,Z1201,Z1201⟩,⟨(R u44 Z2179 44),(R Z6501 u104 104),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2944 121),(R Z7372 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z679,Z4134,Z679,Z679⟩,⟨(R u27 Z1402 27),Z5461,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,Z6676,Z2392,Z2392⟩,⟨Z3181,Z7638,Z3181,Z3181⟩⟩,⟨⟨(R Z803 u8 8),Z4662,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1548,Z5995,Z1548,Z1548⟩,⟨(R u18 Z2556 18),(R Z6848 u104 104),(R u18 Z2556 18),(R u18 Z2556 18)⟩,⟨Z3294,(R Z7773 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z184,Z3589,Z184,Z184⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4918,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1882 37),(R Z6318 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 Z2813 56),Z7023,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3858,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1235,Z5208,Z1235,Z1235⟩,⟨(R u44 Z2242 44),(R Z6569 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2979 121),Z7423,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z707,Z4218,Z707,Z707⟩,⟨Z1476,Z5601,Z1476,Z1476⟩,⟨Z2430,Z6719,Z2430,Z2430⟩,⟨Z3203,(R Z7665 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z819,(R Z4753 u8 8),Z819,Z819⟩,⟨(R u91 Z1585 91),Z6024,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2619,Z6872,Z2619,Z2619⟩,⟨Z3325,Z7795,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3647,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u18 Z1108 18),Z5021,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6341,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R u56 Z2864 56),Z7298,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u74 Z592 74),Z3951,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5327,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6606 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3089,Z7443,Z3089,Z3089⟩⟩,⟨⟨(R u7 Z732 7),Z4314,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1509,(R Z5761 u36 36),Z1509,Z1509⟩,⟨(R u44 Z2446 44),Z6774,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3245,Z7687,Z3245,Z3245⟩⟩,⟨⟨(R u18 Z901 18),(R Z4785 u8 8),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1630,Z6067,Z1630,Z1630⟩,⟨(R u56 Z2654 56),(R Z6924 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3380,(R Z7817 u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3475,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u18 Z992 18),(R Z4827 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1658,Z6098,Z1658,Z1658⟩,⟨(R u37 Z2708 37),Z6976,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3747,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u21 Z1152 21),Z5089,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2129 44),Z6480,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2930 121),Z7348,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4030 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1388 91),Z5409,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2369,Z6658,Z2369,Z2369⟩,⟨(R u121 Z3149 121),Z7480,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z780,Z4526,Z780,Z780⟩,⟨Z1535,Z5955,Z1535,Z1535⟩,⟨(R u57 Z2499 57),Z6825,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3274,Z7724,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,(R (R Z4861 u8 8) u36 36),Z1035,Z1035⟩,⟨Z1801,Z6282,Z1801,Z1801⟩,⟨Z2797,Z7004,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z498 74),Z3816,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1206,Z5139,Z1206,Z1206⟩,⟨(R Z2219 u108 108),Z6510,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2949 57),(R Z7376 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z686,Z4158,Z686,Z686⟩,⟨(R u91 Z1423 91),Z5488,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2407 u39 39),Z6683,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3188,Z7642,Z3188,Z3188⟩⟩,⟨⟨Z807,Z4674,Z807,Z807⟩,⟨Z1552,(R Z5999 u104 104),Z1552,Z1552⟩,⟨(R u98 Z2570 98),Z6853,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3302,Z7783,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3602,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4934,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u101 Z1889 101),Z6326,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2849,Z7027,Z2849,Z2849⟩⟩,⟨⟨(R u91 Z554 91),Z3866,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1244,Z5228,Z1244,Z1244⟩,⟨Z2276,Z6577,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7429,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z711,Z4242,Z711,Z711⟩,⟨Z1496,Z5656,Z1496,Z1496⟩,⟨Z2434,Z6725,Z2434,Z2434⟩,⟨Z3207,Z7675,Z3207,Z3207⟩⟩,⟨⟨Z823,(R Z4757 u8 8),Z823,Z823⟩,⟨(R u91 Z1592 91),Z6041,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2630,Z6876,Z2630,Z2630⟩,⟨Z3341,(R Z7805 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3665,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u18 Z1112 18),Z5033,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 Z1941 101),Z6346,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2868 56),Z7303,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z603 74),(R Z3982 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u18 Z1318 18),Z5352,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨Z2325,(R Z6610 u104 104),Z2325,Z2325⟩,⟨Z3100,Z7457,Z3100,Z3100⟩⟩,⟨⟨(R u7 Z739 7),Z4342,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1513,(R Z5772 u36 36),Z1513,Z1513⟩,⟨Z2450,Z6778,Z2450,Z2450⟩,⟨Z3257,Z7701,Z3257,Z3257⟩⟩,⟨⟨(R u18 (R Z908 u17 17) 18),(R Z4791 u8 8),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1641,(R Z6071 u104 104),Z1641,Z1641⟩,⟨(R u56 Z2665 56),Z6929,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3386,Z7836,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,Z7841,(R u1 Z7 1)⟩,⟨(R u91 Z964 91),(R Z4799 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1647,Z6082,Z1647,Z1647⟩,⟨Z2682,Z6937,Z2682,Z2682⟩⟩,⟨⟨(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),Z3690,(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39)⟩,⟨Z1136,Z5062,Z1136,Z1136⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6458,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u56 Z2873 56),Z7334,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z619,(R Z3994 u8 8),Z619,Z619⟩,⟨(R Z1355 u82 82),(R Z5375 u36 36),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2345,(R Z6617 u104 104),Z2345,Z2345⟩,⟨(R u57 Z3106 57),(R Z7463 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z757,Z4398,Z757,Z757⟩,⟨Z1518,Z5821,Z1518,Z1518⟩,⟨Z2455,Z6787,Z2455,Z2455⟩,⟨Z3263,(R Z7707 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3496,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u18 Z1003 18),(R Z4836 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6246,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u101 Z2729 101),Z6981,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z429 u10 10),Z3754,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1181,Z5100,Z1181,Z1181⟩,⟨(R u98 (R u74 Z2161 74) 98),Z6487,(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,⟨(R u121 Z2936 121),(R Z7362 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z668,Z4054,Z668,Z668⟩,⟨(R u91 Z1393 91),Z5436,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,Z6666,Z2378,Z2378⟩,⟨Z3168,Z7485,Z3168,Z3168⟩⟩,⟨⟨Z789,(R Z4562 u36 36),Z789,Z789⟩,⟨Z1541,Z5972,Z1541,Z1541⟩,⟨(R u121 Z2529 121),(R Z6831 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3280,Z7729,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3568,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1041 u82 82),(R Z4888 u8 8),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1815 u97 97),Z6305,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2804,(R Z7010 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3829,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u56 Z1216 56),(R Z5154 u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u44 Z2227 44),Z6516,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2956 57),Z7388,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z700,Z4186,Z700,Z700⟩,⟨(R u91 Z1428 91),Z5521,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2416,Z6698,Z2416,Z2416⟩,⟨Z3196,Z7657,Z3196,Z3196⟩⟩,⟨⟨Z812,(R Z4735 u8 8),Z812,Z812⟩,⟨(R u27 Z1560 27),Z6012,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2584 98),(R Z6859 u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨(R Z3312 u120 120),Z7788,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3616,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4988,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u101 Z1896 101),Z6334,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2856 u120 120),Z7032,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,⟨(R Z1252 u120 120),Z5296,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u37 Z2291 37),Z6586,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7435,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4266,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1502,Z5732,Z1502,Z1502⟩,⟨Z2439,Z6730,Z2439,Z2439⟩,⟨Z3219,Z7680,Z3219,Z3219⟩⟩,⟨⟨Z828,(R Z4770 u8 8),Z828,Z828⟩,⟨Z1618,Z6054,Z1618,Z1618⟩,⟨Z2644,Z6881,Z2644,Z2644⟩,⟨Z3357,(R Z7810 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3449,Z7845,(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u91 Z973 91),(R Z4805 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1651,Z6086,Z1651,Z1651⟩,⟨Z2693,Z6942,Z2693,Z2693⟩⟩,⟨⟨Z391,Z3696,Z391,Z391⟩,⟨(R (R Z1143 u82 82) u85 85),Z5070,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u121 Z2100 121),(R Z6463 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2877 56),Z7339,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z628,(R (R Z4010 u8 8) u36 36),Z628,Z628⟩,⟨(R u91 Z1380 91),Z5387,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),(R Z6621 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3132 121),(R Z7467 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4470,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1525,Z5854,Z1525,Z1525⟩,⟨Z2477,Z6791,Z2477,Z2477⟩,⟨Z3267,(R Z7711 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3517,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1014,(R Z4847 u8 8),Z1014,Z1014⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R Z6262 u104 104),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u101 Z2740 101),Z6987,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3780,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5116,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 Z2172 44),Z6491,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2941 121),Z7367,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z673,Z4114,Z673,Z673⟩,⟨(R u27 Z1399 27),Z5452,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z6673,Z2382,Z2382⟩,⟨Z3177,Z7634,Z3177,Z3177⟩⟩,⟨⟨(R Z799 u8 8),Z4598,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1545,Z5988,Z1545,Z1545⟩,⟨(R u18 Z2545 18),Z6836,(R u18 Z2545 18),(R u18 Z2545 18)⟩,⟨(R u56 Z3284 56),(R Z7770 u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z174,Z3577,Z174,Z174⟩,⟨(R u21 Z1057 21),Z4904,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1854,Z6314,Z1854,Z1854⟩,⟨(R u56 Z2808 56),(R Z7014 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u27 Z520 27),Z3840,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1230,Z5177,Z1230,Z1230⟩,⟨(R u44 Z2235 44),Z6528,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2976 121),Z7394,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4207,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u21 Z1455 21),Z5591,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2424,Z6710,Z2424,Z2424⟩,⟨Z3200,(R Z7662 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z816,(R Z4748 u8 8),Z816,Z816⟩,⟨(R u27 Z1572 27),Z6020,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,Z6869,Z2600,Z2600⟩,⟨Z3317,Z7792,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3642,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1105 21),(R Z5013 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1903 101),Z6338,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2861 56),Z7036,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u44 Z584 44),Z3883,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5317 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z6593,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u44 Z3069 44),Z7440,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u7 Z726 7),Z4286,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1506,Z5750,Z1506,Z1506⟩,⟨Z2443,Z6770,Z2443,Z2443⟩,⟨Z3236,Z7684,Z3236,Z3236⟩⟩,⟨⟨(R u18 Z894 18),(R Z4781 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1626,Z6060,Z1626,Z1626⟩,⟨Z2649,Z6920,Z2649,Z2649⟩,⟨Z3375,(R Z7814 u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3470,Z7849,(R u65 Z28 65)⟩,⟨(R u91 Z982 91),(R Z4812 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1655,Z6094,Z1655,Z1655⟩,⟨(R Z2699 u120 120),Z6971,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3742,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R Z1147 u82 82),Z5077,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z2112 u97 97),Z6474,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2914 57),Z7344,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z637,(R Z4022 u8 8),Z637,Z637⟩,⟨(R u91 Z1384 91),Z5402,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2362,(R Z6626 u104 104),Z2362,Z2362⟩,⟨(R u121 Z3142 121),Z7477,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4490,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1531,Z5939,Z1531,Z1531⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6821 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3271,Z7721,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,(R Z4857 u8 8),Z1032,Z1032⟩,⟨(R (R Z1788 u36 36) u39 39),Z6272,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u56 Z2768 56),Z6991,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u74 Z488 74),Z3792,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1202,Z5127,Z1202,Z1202⟩,⟨Z2207,(R Z6502 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R Z7373 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z680,Z4142,Z680,Z680⟩,⟨(R u27 Z1403 27),Z5462,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2403 u39 39),Z6678,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3182,Z7639,Z3182,Z3182⟩⟩,⟨⟨Z804,Z4666,Z804,Z804⟩,⟨Z1549,Z5996,Z1549,Z1549⟩,⟨(R u18 Z2559 18),Z6850,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3296,(R Z7774 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z185,Z3591,Z185,Z185⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4925,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u37 Z1883 37),(R Z6319 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2815 56),Z7024,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3859,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1238,Z5210,Z1238,Z1238⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6570 u104 104),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z7425,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4222,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1483,Z5602,Z1483,Z1483⟩,⟨Z2431,Z6720,Z2431,Z2431⟩,⟨Z3204,(R Z7666 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z820,(R Z4754 u8 8),Z820,Z820⟩,⟨(R u91 Z1586 91),Z6026,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2621,Z6873,Z2621,Z2621⟩,⟨Z3326,Z7796,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z287,Z3651,Z287,Z287⟩,⟨Z1109,Z5022,Z1109,Z1109⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6342,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R u56 Z2865 56),(R Z7299 u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z593 74),Z3963,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5328,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6607 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3093,(R Z7453 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u7 Z733 7),Z4318,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1510,(R Z5765 u36 36),Z1510,Z1510⟩,⟨(R u44 Z2447 44),Z6775,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3246,(R Z7697 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R Z4787 u8 8),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1631,Z6068,Z1631,Z1631⟩,⟨(R u56 Z2658 56),Z6926,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3382,Z7833,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3488,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z993 18),(R (R Z4828 u8 8) u36 36),(R u18 Z993 18),(R u18 Z993 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6099,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6977,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z405 u104 104),Z3749,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u7 Z1158 7),Z5090,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u98 Z2148 98),Z6482,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2931 121),Z7349,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4038 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1389 91),Z5420,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z6660,Z2371,Z2371⟩,⟨(R u121 Z3150 121),Z7481,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z781,Z4530,Z781,Z781⟩,⟨Z1536,Z5956,Z1536,Z1536⟩,⟨(R u121 Z2516 121),Z6826,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u56 Z3275 56),Z7725,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3550,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R Z1036 u82 82),(R (R Z4863 u8 8) u36 36),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1811,Z6285,Z1811,Z1811⟩,⟨(R Z2800 u120 120),Z7005,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u74 Z501 74),Z3817,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u56 Z1208 56),Z5141,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2220 u108 108),Z6512,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),Z7383,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z687,Z4162,Z687,Z687⟩,⟨(R u91 Z1424 91),Z5491,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2408 u39 39),Z6690,(R Z2408 u39 39),(R Z2408 u39 39)⟩,⟨Z3192,(R Z7652 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z808,Z4682,Z808,Z808⟩,⟨Z1553,(R Z6000 u104 104),Z1553,Z1553⟩,⟨(R u98 Z2573 98),Z6854,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3303,Z7784,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3603,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u21 Z1097 21),Z4945,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1891 101),Z6327,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2852,Z7028,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1248,(R Z5237 u36 36),Z1248,Z1248⟩,⟨(R u37 Z2278 37),Z6578,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7430,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z712,Z4246,Z712,Z712⟩,⟨(R Z1498 u85 85),Z5657,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2435,Z6726,Z2435,Z2435⟩,⟨Z3208,Z7676,Z3208,Z3208⟩⟩,⟨⟨Z824,(R (R Z4758 u8 8) u36 36),Z824,Z824⟩,⟨(R u91 Z1596 91),Z6042,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2632,Z6877,Z2632,Z2632⟩,⟨Z3351,(R Z7806 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z297,Z3666,Z297,Z297⟩,⟨(R u18 Z1113 18),Z5039,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1995 101),Z6449,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2869 56),Z7304,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z605 74),(R Z3983 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u18 Z1325 18),(R Z5353 u36 36),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨Z2329,(R Z6611 u104 104),Z2329,Z2329⟩,⟨(R Z3101 u108 108),Z7458,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z747,Z4346,Z747,Z747⟩,⟨Z1514,Z5789,Z1514,Z1514⟩,⟨Z2451,Z6781,Z2451,Z2451⟩,⟨Z3258,Z7702,Z3258,Z3258⟩⟩,⟨⟨Z936,(R Z4792 u8 8),Z936,Z936⟩,⟨Z1642,(R Z6072 u104 104),Z1642,Z1642⟩,⟨Z2675,Z6930,Z2675,Z2675⟩,⟨Z3388,Z7837,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3443,Z7842,(R u1 Z9 1)⟩,⟨(R u91 Z967 91),(R Z4801 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,Z6083,Z1648,Z1648⟩,⟨Z2687,(R Z6938 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),Z3691,(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39)⟩,⟨Z1137,(R Z5063 u36 36),Z1137,Z1137⟩,⟨(R u57 Z2083 57),Z6460,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u56 Z2874 56),(R Z7335 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z621,(R Z3998 u8 8),Z621,Z621⟩,⟨(R u27 Z1377 27),(R Z5380 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),(R Z6618 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),(R Z7464 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z760,Z4422,Z760,Z760⟩,⟨Z1519,Z5850,Z1519,Z1519⟩,⟨Z2464,Z6788,Z2464,Z2464⟩,⟨Z3264,(R Z7708 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3508,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z1004 18),(R Z4838 u8 8),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6250,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u101 Z2732 101),Z6983,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3756,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1183,Z5104,Z1183,Z1183⟩,⟨(R u74 Z2162 74),Z6488,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2938 121),Z7364,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z669,Z4058,Z669,Z669⟩,⟨(R u27 Z1395 27),Z5441,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2379,Z6667,Z2379,Z2379⟩,⟨Z3172,Z7486,Z3172,Z3172⟩⟩,⟨⟨Z793,(R Z4566 u36 36),Z793,Z793⟩,⟨Z1542,Z5982,Z1542,Z1542⟩,⟨(R u121 Z2532 121),Z6833,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u56 Z3281 56),Z7730,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3572,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 Z1044 21),(R Z4893 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1817 u97 97),Z6306,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2805 u120 120),(R Z7011 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3830,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u56 Z1219 56),Z5172,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2229 44),Z6518,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2973 121),Z7389,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z701,Z4194,Z701,Z701⟩,⟨(R u91 Z1429 91),Z5536,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2417,Z6701,Z2417,Z2417⟩,⟨Z3197,Z7658,Z3197,Z3197⟩⟩,⟨⟨Z813,(R Z4738 u8 8),Z813,Z813⟩,⟨(R u27 Z1565 27),Z6014,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2589 u82 82),(R Z6860 u104 104),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R Z3314 u120 120),Z7789,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3617,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4991,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u101 Z1897 101),Z6335,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2857 u120 120),Z7033,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u44 Z572 44),Z3880,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1253 u120 120),Z5313,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2299,Z6588,Z2299,Z2299⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7436 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z717,(R Z4274 u36 36),Z717,Z717⟩,⟨Z1503,Z5735,Z1503,Z1503⟩,⟨(R u44 Z2440 44),Z6764,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3232,Z7681,Z3232,Z3232⟩⟩,⟨⟨Z829,(R Z4771 u8 8),Z829,Z829⟩,⟨Z1620,Z6055,Z1620,Z1620⟩,⟨Z2645,Z6882,Z2645,Z2645⟩,⟨Z3359,(R Z7811 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7846,(R u65 Z24 65)⟩,⟨(R u91 Z977 91),(R Z4806 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1652,Z6088,Z1652,Z1652⟩,⟨(R Z2695 u120 120),Z6943,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z393,Z3727,Z393,Z393⟩,⟨(R (R Z1144 u82 82) u85 85),Z5071,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u121 Z2102 121),(R Z6464 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2878 56),Z7340,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z630,(R (R Z4011 u8 8) u36 36),Z630,Z630⟩,⟨(R u91 Z1381 91),Z5390,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2355 u38 38),(R Z6622 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3136 121),Z7474,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z773,(R Z4474 u36 36),Z773,Z773⟩,⟨Z1527,Z5872,Z1527,Z1527⟩,⟨(R (R Z2482 u104 104) u108 108),Z6792,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3268,Z7718,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3519,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1021,(R Z4852 u8 8),Z1021,Z1021⟩,⟨Z1765,(R Z6263 u104 104),Z1765,Z1765⟩,⟨Z2753,Z6988,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),Z3786,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1199 u71 71),(R Z5117 u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 Z2175 44),Z6492,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2942 121),Z7368,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z674,Z4122,Z674,Z674⟩,⟨(R u27 Z1400 27),Z5457,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,Z6674,Z2388,Z2388⟩,⟨Z3178,(R Z7635 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R Z801 u8 8),Z4626,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1546,Z5993,Z1546,Z1546⟩,⟨(R u18 Z2548 18),Z6837,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3291,(R Z7771 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z176,Z3578,Z176,Z176⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4910,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u98 Z1860 98),Z6316,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u56 Z2810 56),(R Z7015 u104 104),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3841,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1232,Z5190,Z1232,Z1232⟩,⟨(R u44 Z2236 44),Z6530,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2977 121),Z7395,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z705,Z4210,Z705,Z705⟩,⟨(R u21 Z1467 21),Z5596,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2427,Z6715,Z2427,Z2427⟩,⟨Z3201,(R Z7663 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z817,(R Z4751 u8 8),Z817,Z817⟩,⟨(R u91 Z1580 91),Z6021,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2604,Z6870,Z2604,Z2604⟩,⟨Z3319,Z7793,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3644,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u18 Z1106 18),(R Z5014 u36 36),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6339,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R u56 Z2862 56),Z7295,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u44 Z585 44),Z3886,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5320,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),Z6600,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u44 Z3072 44),Z7441,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z728,Z4290,Z728,Z728⟩,⟨Z1507,Z5751,Z1507,Z1507⟩,⟨Z2444,(R Z6771 u104 104),Z2444,Z2444⟩,⟨Z3239,Z7685,Z3239,Z3239⟩⟩,⟨⟨(R u18 Z896 18),(R Z4782 u8 8),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1628,Z6065,Z1628,Z1628⟩,⟨Z2651,Z6921,Z2651,Z2651⟩,⟨Z3376,(R Z7815 u104 104),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3471,Z7850,(R u65 Z29 65)⟩,⟨Z985,(R Z4815 u8 8),Z985,Z985⟩,⟨Z1656,Z6095,Z1656,Z1656⟩,⟨Z2700,Z6973,Z2700,Z2700⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3743,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1148,(R Z5078 u36 36),Z1148,Z1148⟩,⟨Z2117,Z6476,Z2117,Z2117⟩,⟨(R u57 Z2915 57),(R Z7345 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4023 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1385 91),Z5403,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,(R Z6628 u104 104),Z2367,Z2367⟩,⟨(R u121 Z3143 121),Z7478,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z777,Z4506,Z777,Z777⟩,⟨Z1533,Z5946,Z1533,Z1533⟩,⟨(R (R Z2487 u104 104) u108 108),Z6823,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u56 Z3272 56),Z7722,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1033,(R Z4858 u8 8),Z1033,Z1033⟩,⟨(R Z1791 u39 39),Z6274,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2778 u38 38),(R Z7001 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z489 74),Z3810,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1203,Z5131,Z1203,Z1203⟩,⟨Z2214,(R Z6503 u104 104),Z2214,Z2214⟩,⟨Z2946,(R Z7374 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z681,Z4146,Z681,Z681⟩,⟨(R u91 Z1421 91),(R Z5466 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2404 u39 39),Z6680,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3186,Z7640,Z3186,Z3186⟩⟩,⟨⟨Z805,Z4667,Z805,Z805⟩,⟨Z1550,(R Z5997 u104 104),Z1550,Z1550⟩,⟨(R Z2562 u34 34),Z6851,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3297,(R Z7775 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z186,Z3595,Z186,Z186⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4928,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u37 Z1885 37),(R Z6320 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2819,Z7025,Z2819,Z2819⟩⟩,⟨⟨(R u91 Z548 91),Z3860,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1239,(R Z5212 u36 36),Z1239,Z1239⟩,⟨(R u44 Z2246 44),(R Z6571 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2981 121),(R Z7426 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4226,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1494 u85 85),Z5606,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2432,Z6722,Z2432,Z2432⟩,⟨Z3205,Z7673,Z3205,Z3205⟩⟩,⟨⟨Z821,(R Z4755 u8 8),Z821,Z821⟩,⟨(R u91 Z1590 91),Z6038,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,Z6874,Z2623,Z2623⟩,⟨Z3327,(R Z7803 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3661,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1110,Z5026,Z1110,Z1110⟩,⟨(R u101 Z1939 101),Z6343,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2866 56),Z7301,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z596,(R Z3974 u8 8),Z596,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5340,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),(R Z6608 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3096,Z7455,Z3096,Z3096⟩⟩,⟨⟨(R u7 Z735 7),Z4322,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1511,(R Z5769 u36 36),Z1511,Z1511⟩,⟨(R u44 Z2448 44),Z6776,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3247,Z7699,Z3247,Z3247⟩⟩,⟨⟨(R u18 (R Z905 u17 17) 18),(R Z4788 u8 8),(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1634,(R Z6069 u104 104),Z1634,Z1634⟩,⟨(R u56 Z2660 56),Z6927,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3384,Z7834,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3489,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1000 18),(R Z4830 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6233,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6978,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z406,Z3750,Z406,Z406⟩,⟨(R u21 (R u7 Z1160 7) 21),Z5091,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u74 Z2150 74),Z6484,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2933 121),Z7350,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4042 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1390 91),Z5431,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z6662,Z2374,Z2374⟩,⟨Z3155,Z7482,Z3155,Z3155⟩⟩,⟨⟨Z783,Z4542,Z783,Z783⟩,⟨Z1537,Z5966,Z1537,Z1537⟩,⟨(R u121 Z2519 121),Z6827,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3276,Z7726,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z141,Z3563,Z141,Z141⟩,⟨(R Z1037 u82 82),(R (R Z4865 u8 8) u36 36),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1812 u97 97),Z6286,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2801 u120 120),Z7006,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u74 Z504 74),Z3823,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u56 Z1210 56),Z5142,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2221 u108 108),Z6513,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2952 57),Z7384,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z691,Z4166,Z691,Z691⟩,⟨(R u91 Z1425 91),Z5493,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2411,Z6693,Z2411,Z2411⟩,⟨Z3193,Z7654,Z3193,Z3193⟩⟩,⟨⟨Z809,Z4686,Z809,Z809⟩,⟨(R u27 Z1554 27),Z6006,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2578,Z6855,Z2578,Z2578⟩,⟨Z3306,Z7785,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3613,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u21 Z1098 21),(R Z4956 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1892 101),Z6328,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2853 u120 120),Z7029,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1249 u120 120),(R Z5248 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2281 37),Z6579,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7431,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z713,Z4250,Z713,Z713⟩,⟨(R Z1499 u85 85),Z5661,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2436 44),Z6727,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3209,Z7677,Z3209,Z3209⟩⟩,⟨⟨Z825,(R Z4761 u8 8),Z825,Z825⟩,⟨(R u91 Z1597 91),Z6043,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2633,Z6878,Z2633,Z2633⟩,⟨Z3352,(R Z7807 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3668,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u18 Z1114 18),Z5059,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1996 101),Z6450,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2870 56),Z7305,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z608,(R Z3986 u8 8),Z608,Z608⟩,⟨(R Z1330 u10 10),Z5356,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2333,(R Z6612 u104 104),Z2333,Z2333⟩,⟨(R Z3102 u108 108),Z7459,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z751,Z4358,Z751,Z751⟩,⟨Z1515,Z5793,Z1515,Z1515⟩,⟨(R u44 Z2452 44),Z6782,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3259,Z7703,Z3259,Z3259⟩⟩,⟨⟨(R u27 Z941 27),(R Z4793 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,Z6078,Z1643,Z1643⟩,⟨Z2676,Z6931,Z2676,Z2676⟩,⟨Z3390,Z7838,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45069 ok45069)
