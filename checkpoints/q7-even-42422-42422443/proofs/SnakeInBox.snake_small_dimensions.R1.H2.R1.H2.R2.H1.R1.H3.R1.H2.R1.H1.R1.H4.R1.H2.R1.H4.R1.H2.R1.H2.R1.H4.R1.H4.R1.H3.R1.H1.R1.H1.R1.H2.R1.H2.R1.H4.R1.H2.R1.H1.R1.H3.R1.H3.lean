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
private def s24624 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 837755301926486044) (lf 1138823) (lf 1138823)) (node (lf 1026919682631049378) (lf 9297996777246626889772) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691421857) (lf 7231916395095520575514) (lf 106115691421857) (lf 106115691421857)) (lf 1007733)) (node (node (lf 11879587983) (lf 878304193596047406) (lf 11879587983) (lf 11879587983)) (node (lf 846773498580074636) (lf 9530433550) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832771277) (lf 8781532987974186729532) (lf 14832771277) (lf 14832771277)) (lf 1711436586065756252)) (node (node (lf 10805780629) (lf 125357412778084) (lf 10805780629) (lf 10805780629)) (node (lf 134702322458773) (lf 16577839214) (lf 134702322458773) (lf 134702322458773)) (lf 14430150857) (lf 3211553)) (node (node (lf 8117414157133615890572) (lf 7822257242551085383708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570860061) (lf 8781532961585907662860) (lf 68723570860061) (lf 68723570860061)) (lf 15369543845) (lf 3440993))) (node (node (node (lf 565261) (lf 107212853674012) (lf 565261) (lf 565261)) (node (lf 1384489) (lf 9297996781644673400884) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 8117504225823265783834) (lf 55531042054213) (lf 55531042054213)) (lf 9224480056518695862450)) (node (node (lf 936845490254889100) (lf 1080971125033140276) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 1071953480082833550) (lf 990890334647713818) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1958095) (lf 14764703814) (lf 1958095) (lf 1958095)) (lf 1720444884563640382)) (node (node (lf 8043492070650799079562) (lf 711652310450946072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466535) (lf 7231970428395444469768) (lf 1466535) (lf 1466535)) (lf 1794259) (lf 3391797)) (node (node (lf 10671579279) (lf 9298113862040845713436) (lf 10671579279) (lf 10671579279)) (node (lf 139101174472891) (lf 90169483231246) (lf 139101174472891) (lf 139101174472891)) (lf 16175112393) (lf 3359091))) (node (node (node (lf 92919001325703) (lf 1135014319085289502) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416524453) (lf 806225706286743560) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453641) (lf 990879885126320160) (lf 44535120453641) (lf 44535120453641)) (lf 16443547829)) (node (node (lf 99516339658901) (lf 1026927930309902400) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124826914795126824) (lf 12013830180) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14698586323) (lf 17047617728)) (node (node (lf 33537319477269) (lf 6420223628153316507676) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120705081) (lf 6936642381429482881036) (lf 8120705081) (lf 8120705081)) (lf 995415378645057692) (lf 3522881)) (node (node (lf 10625756967207516225564) (lf 9372080982320913285148) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697948) (lf 8117261028144852451348) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16846282987) (lf 3539325))) (node (node (node (lf 148437157003279) (lf 878297596391964716) (lf 148437157003279) (lf 148437157003279)) (node (lf 4094042157) (lf 806225706555179020) (lf 4094042157) (lf 4094042157)) (node (lf 181426532859982) (lf 120957285662756) (lf 181426532859982) (lf 181426532859982)) (lf 8389615723)) (node (node (lf 10671546515) (lf 1035944475614822484) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 13154312260) (lf 483379) (lf 483379)) (lf 14295916693) (lf 3260687)) (node (node (lf 121506572230797) (lf 9371720694350722990108) (lf 121506572230797) (lf 121506572230797)) (node (lf 855787295844221082) (lf 7674566187574735667212) (lf 855787295844221082) (lf 855787295844221082)) (lf 193520556703776) (lf 3260753)) (node (node (lf 1351717) (lf 1026907584512950302) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 107762072190996) (lf 17114341567) (lf 17114341567)) (lf 9372022478413690945710) (lf 954870333587488792)))) (node (node (node (node (lf 1335435) (lf 900827138327379996) (lf 1335435) (lf 1335435)) (node (lf 6912548903) (lf 9298113870836938735660) (lf 6912548903) (lf 6912548903)) (node (lf 12953575585) (lf 7231970438291049119770) (lf 12953575585) (lf 12953575585)) (lf 1007699)) (node (node (lf 11879424137) (lf 107214061436974) (lf 11879424137) (lf 11879424137)) (node (lf 26941189316623) (lf 806234503185203220) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832738445) (lf 120958896275516) (lf 14832738445) (lf 14832738445)) (lf 1711436585662906428)) (node (node (lf 10805780617) (lf 126456924405862) (lf 10805780617) (lf 10805780617)) (node (lf 9002839869819446395028) (lf 78074452492296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14363033800) (lf 3375401)) (node (node (lf 34636831121435) (lf 837755300651417628) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723839311917) (lf 1071933684510670860) (lf 68723839311917) (lf 68723839311917)) (lf 61029808136231) (lf 3375461))) (node (node (node (lf 9597689991) (lf 878296495940796446) (lf 9597689991) (lf 9597689991)) (node (lf 10920688686960707141640) (lf 864793389479493690) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8412670172896167502018) (lf 90170691190816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8121131093)) (node (node (lf 14161191059) (lf 900827140340645946) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 1112496870838009888) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 130855843250256) (lf 53331750412361) (lf 53331750412361)) (lf 2089199)) (node (node (lf 1286173) (lf 6346436649659320827928) (lf 1286173) (lf 1286173)) (node (lf 2023615) (lf 107761266884616) (lf 2023615) (lf 2023615)) (lf 16846119067) (lf 3359031)) (node (node (lf 7010483411371519295630) (lf 1080949679992864796) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021021) (lf 103363622961166) (lf 139100906021021) (lf 139100906021021)) (lf 131956832239816) (lf 3375481))) (node (node (node (lf 900812294652502150) (lf 878300894658461736) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12416524425) (lf 846775145363636232) (lf 12416524425) (lf 12416524425)) (node (lf 14027399365) (lf 114359947362336) (lf 14027399365) (lf 14027399365)) (lf 1040503)) (node (node (lf 810733705035423890) (lf 1135014321366990912) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879702697) (lf 16577331248) (lf 11879702697) (lf 11879702697)) (lf 1744981) (lf 3547567)) (node (node (lf 51131384602653) (lf 8412471988117571960860) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526453) (lf 8117234002149041668108) (lf 12953526453) (lf 12953526453)) (lf 1135028616360984732) (lf 3211591)) (node (node (lf 10805829785) (lf 774706003769131038) (lf 10805829785) (lf 10805829785)) (node (lf 4362592315) (lf 7674566191972782178324) (lf 4362592315) (lf 4362592315)) (lf 69826572574767) (lf 3441023))) (node (node (node (lf 1216014783430770703) (lf 878307491996762156) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094009357) (lf 1112496869495832588) (lf 4094009357) (lf 4094009357)) (node (lf 1925325) (lf 107763951239216) (lf 1925325) (lf 1925325)) (lf 17114833147)) (node (node (lf 7895918115861830975622) (lf 1144030866671910996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 135803645329478) (lf 1466515) (lf 1466515)) (lf 16443482325) (lf 3408153)) (node (node (lf 103914654638221) (lf 7822203199355556839452) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126003273486450842) (lf 90169349013516) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15504023779) (lf 3391829)) (node (node (lf 55528894308389) (lf 954855486422417448) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 8117504222524730900500) (lf 12819226783) (lf 12819226783)) (lf 202317723713584) (lf 107212585238552)))) (node (node (node (node (lf 1597603) (lf 85771235885084) (lf 1597603) (lf 1597603)) (node (lf 11342766215) (lf 7084387489496965791790) (lf 11342766215) (lf 11342766215)) (node (lf 12953526449) (lf 7674728324857902694426) (lf 12953526449) (lf 12953526449)) (lf 2056437)) (node (node (lf 14027202701) (lf 1135014320159031342) (lf 14027202701) (lf 14027202701)) (node (lf 97318524477583) (lf 936847138716516372) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747535) (lf 13153910852) (lf 7449747535) (lf 7449747535)) (lf 16980549853)) (node (node (lf 1269787) (lf 1135039060579942512) (lf 1269787) (lf 1269787)) (node (lf 516135) (lf 7674566185375712411656) (lf 516135) (lf 516135)) (lf 14228717720) (lf 3162411)) (node (node (lf 105014166282395) (lf 864776896805077020) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 120955675049996) (lf 68723570745373) (lf 68723570745373)) (lf 16040911015) (lf 3424615))) (node (node (node (lf 11208351879) (lf 878307491057238046) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 1144019866924875840) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276964839618) (lf 846764695573987360) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 8389566517)) (node (node (lf 1220629) (lf 1080971125435793466) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 12013797408) (lf 35737416622121) (lf 35737416622121)) (lf 1513271053890756686) (lf 17114718399)) (node (node (lf 51129505521691) (lf 774702705234247704) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076653869361316282518) (lf 114358336749576) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 53332555767837) (lf 3178813)) (node (node (lf 53328528793625) (lf 1026906485001322524) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557073053) (lf 9530032142) (lf 106115557073053) (lf 106115557073053)) (lf 131956832010408) (lf 3473785))) (node (node (node (lf 1155085) (lf 954870334661230632) (lf 1155085) (lf 1155085)) (node (lf 7181131823) (lf 135798813409288) (lf 7181131823) (lf 7181131823)) (node (lf 13490495625) (lf 792723699068698660) (lf 13490495625) (lf 13490495625)) (lf 2023655)) (node (node (lf 954862087519273109) (lf 1026930679290298440) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879686313) (lf 12617932860) (lf 11879686313) (lf 11879686313)) (lf 64327135043605) (lf 3178765)) (node (node (lf 51131384569869) (lf 6420241642551826022428) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526425) (lf 6936669403027247153164) (lf 12953526425) (lf 12953526425)) (lf 139652608213150) (lf 3457353)) (node (node (lf 106113677893785) (lf 837756398552432670) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341791) (lf 7674584206371291693076) (lf 4228341791) (lf 4228341791)) (lf 110621361578709332567638062) (lf 878287699444989976))) (node (node (node (lf 7600842271574514024582) (lf 1026927928967725100) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318390243469) (lf 12013633548) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695883) (lf 11811733552) (lf 1695883) (lf 1695883)) (lf 17114816731)) (node (node (lf 10330320810210796666888) (lf 125357412614240) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 93091568025198314593337364) (lf 1112510068198965328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16443416725) (lf 3162395)) (node (node (lf 121506572181645) (lf 783712105122873372) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026797) (lf 8117360102938608271372) (lf 35738222026797) (lf 35738222026797)) (lf 1876069) (lf 3539287)) (node (node (lf 125906229436579) (lf 7084333445201925619756) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356260913) (lf 6936696432321592819738) (lf 35738356260913) (lf 35738356260913)) (lf 16175194321) (lf 878288799225069596)))) (node (node (node (node (lf 303113) (lf 1035935127148740636) (lf 303113) (lf 303113)) (node (lf 11745419399) (lf 95665565466670) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 936833390257684506) (lf 1614019) (lf 1614019)) (lf 2056439)) (node (node (lf 14027202721) (lf 954870335466537012) (lf 14027202721) (lf 14027202721)) (node (lf 131403384938639) (lf 16577101844) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 130855037943876) (lf 7449731087) (lf 7449731087)) (lf 2089087)) (node (node (lf 10404369013426501156891) (lf 6346382606463792283672) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564857) (lf 90169080578056) (lf 1564857) (lf 1564857)) (lf 1810651) (lf 3457327)) (node (node (lf 12819112095) (lf 954848889352650780) (lf 12819112095) (lf 12819112095)) (node (lf 95509714830349899516968988) (lf 693632412638461966) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15504023721) (lf 3309935))) (node (node (node (lf 1188989886728962057) (lf 1026927928028200990) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 101716705222821) (lf 1135032458745249888) (lf 101716705222821) (lf 101716705222821)) (node (lf 1468229559387799623) (lf 8117450185926272122912) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16980549861)) (node (node (lf 46732801187861) (lf 1144021520219095098) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 98417297113124) (lf 62125695672361) (lf 62125695672361)) (lf 1080978823360118984) (lf 16980517057)) (node (node (lf 33537051025421) (lf 83570937561112) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639449) (lf 78074720927756) (lf 3825639449) (lf 3825639449)) (lf 12839492374438441861148) (lf 3375425)) (node (node (lf 53330676293661) (lf 1080949680529866780) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971885) (lf 130851414065166) (lf 139100905971885) (lf 139100905971885)) (lf 909419) (lf 3219847))) (node (node (node (lf 13758734477) (lf 1080971124227833896) (lf 13758734477) (lf 13758734477)) (node (lf 163834346553388) (lf 9127223304) (lf 163834346553388) (lf 163834346553388)) (node (lf 1646729) (lf 107763145932836) (lf 1646729) (lf 1646729)) (lf 1693419988264583224)) (node (node (lf 5838725143) (lf 1135017070347386952) (lf 5838725143) (lf 5838725143)) (node (lf 16174686377) (lf 936856486645727300) (lf 16174686377) (lf 16174686377)) (lf 12544308434414017740820) (lf 3326221)) (node (node (lf 86322065875085) (lf 774704904257503260) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124059) (lf 8117261023746805940236) (lf 4094124059) (lf 4094124059)) (lf 53332555735073) (lf 3342667)) (node (node (lf 11208532131) (lf 900806793335734302) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 846758098504220692) (lf 8523341855) (lf 8523341855)) (lf 9372026984762366017742) (lf 878300893584719896))) (node (node (node (lf 14026924173) (lf 1135001673426501676) (lf 14026924173) (lf 14026924173)) (node (lf 103365905588388) (lf 806234502782550030) (lf 103365905588388) (lf 103365905588388)) (node (lf 1794187) (lf 130853695766576) (lf 1794187) (lf 1794187)) (lf 9372081034554964132026)) (node (node (lf 10268893333) (lf 138551552344160) (lf 10268893333) (lf 10268893333)) (node (lf 101716973625493) (lf 1112519963803762768) (lf 101716973625493) (lf 101716973625493)) (lf 1761367) (lf 3440927)) (node (node (lf 8117288054694580748428) (lf 7084360458003596869660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064504349) (lf 8117414146134136815628) (lf 33539064504349) (lf 33539064504349)) (lf 15369789637) (lf 3293533)) (node (node (lf 125906229502117) (lf 9297969755648862617644) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779502624) (lf 8117288053041151606810) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 132507191877809) (lf 878296495806578716))))) (node (node (node (node (node (lf 1204359) (lf 878304192388087836) (lf 1204359) (lf 1204359)) (node (lf 1026919682631073957) (lf 9298023798844391161900) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12953575613) (lf 792718201510559770) (lf 12953575613) (lf 12953575613)) (lf 958563)) (node (node (lf 14027071631) (lf 878307492130979886) (lf 14027071631) (lf 14027071631)) (node (lf 1433647) (lf 16577052686) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 990895278289109052) (lf 14027432077) (lf 14027432077)) (lf 1711436586065756220)) (node (node (lf 101715094446217) (lf 1135032463510175844) (lf 101715094446217) (lf 101715094446217)) (node (lf 6936804533563976614036) (lf 5239505895649074839560) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14430150809) (lf 3277089)) (node (node (lf 1302559) (lf 837755299040804892) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 936825693676290060) (lf 35738221977645) (lf 35738221977645)) (lf 1099004218327990436) (lf 3490145))) (node (node (node (lf 303125) (lf 1134992877333479452) (lf 303125) (lf 303125)) (node (lf 26940786663433) (lf 8412580087702768582708) (lf 26940786663433) (lf 26940786663433)) (node (lf 6778691653) (lf 114359544709146) (lf 6778691653) (lf 6778691653)) (lf 2007157)) (node (node (lf 936845490254889096) (lf 107214464286772) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 1071961176731410574) (lf 12013748250) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1695887) (lf 1071977664975962182) (lf 1695887) (lf 1695887)) (lf 17114816751)) (node (node (lf 8043618172539944263818) (lf 8412426949922274918424) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1466519) (lf 8117414143935113560072) (lf 1466519) (lf 1466519)) (lf 2056411) (lf 3424565)) (node (node (lf 12819095707) (lf 9371900838335818137628) (lf 12819095707) (lf 12819095707)) (node (lf 103916399665309) (lf 7231916388498450808846) (lf 103916399665309) (lf 103916399665309)) (lf 16175112361) (lf 3391859))) (node (node (node (lf 11342651529) (lf 1144021518340046878) (lf 11342651529) (lf 11342651529)) (node (lf 11342749833) (lf 806229004821676040) (lf 11342749833) (lf 11342749833)) (node (lf 44535120437257) (lf 10737991712) (lf 44535120437257) (lf 44535120437257)) (lf 16443416757)) (node (node (lf 117108525703317) (lf 1035935129564659776) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124835161333678124) (lf 16577232932) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 14295916691) (lf 16913400000)) (node (node (lf 51129505521685) (lf 6862945485923151052828) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825541145) (lf 7231790286609372577804) (lf 3825541145) (lf 3825541145)) (lf 1135028616763703452) (lf 3547567)) (node (node (lf 10625756967207516209176) (lf 756691605259616286) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298010295745849426076) (lf 84672327663636) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1957999) (lf 3359103))) (node (node (node (lf 148439304486927) (lf 878300894926897196) (lf 148439304486927) (lf 148439304486927)) (node (lf 3288702989) (lf 806234502648332300) (lf 3288702989) (lf 3288702989)) (node (lf 1695949) (lf 130852890460196) (lf 1695949) (lf 1695949)) (lf 8389615707)) (node (node (lf 14429642899) (lf 1080980471888609364) (lf 14429642899) (lf 14429642899)) (node (lf 1482931) (lf 16577495108) (lf 1482931) (lf 1482931)) (lf 121510330785941) (lf 3293455)) (node (node (lf 121508719730843) (lf 6862972507520915324956) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004373065261234) (lf 8117288045344570212364) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1585320401323032608) (lf 3293521)) (node (node (lf 29140078370853) (lf 6420241649148895789096) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 936830091722801172) (lf 12819325103) (lf 12819325103)) (lf 1974385) (lf 107212585041944)))) (node (node (node (node (lf 1597579) (lf 954848892238331932) (lf 1597579) (lf 1597579)) (node (lf 6912598055) (lf 94566053838892) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171361) (lf 846761397039104026) (lf 106115557171361) (lf 106115557171361)) (lf 811091)) (node (node (lf 14026907785) (lf 1026927929101942830) (lf 14026907785) (lf 14026907785)) (node (lf 61026184060943) (lf 846775146168942612) (lf 61026184060943) (lf 61026184060943)) (node (lf 990906280989720716) (lf 130854501072956) (lf 990906280989720716) (lf 990906280989720716)) (lf 16980599005)) (node (node (lf 12416458905) (lf 1135033563021803622) (lf 12416458905) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 81372987424776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14363033752) (lf 3424553)) (node (node (lf 10551681742394114621454) (lf 9297996768450533867548) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 68723839311901) (lf 8117504218126684389388) (lf 68723839311901) (lf 68723839311901)) (lf 13208400242012121219110) (lf 3391845))) (node (node (node (lf 10134560903) (lf 878297595452440606) (lf 10134560903) (lf 10134560903)) (node (lf 10920724715757726105608) (lf 9298023806540972556346) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 954875284611965122) (lf 792721500045443104) (lf 954875284611965122) (lf 954875284611965122)) (lf 8121131061)) (node (node (lf 10403111059) (lf 954870335869190202) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 936847139521822752) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192777) (lf 130856648556636) (lf 62128917192777) (lf 62128917192777)) (lf 17114718399)) (node (node (lf 18143888236565) (lf 756688306724732952) (lf 18143888236565) (lf 18143888236565)) (node (lf 1368215) (lf 9127378952) (lf 1368215) (lf 1368215)) (lf 1810525) (lf 3424567)) (node (node (lf 1318945) (lf 85769960816668) (lf 1318945) (lf 1318945)) (node (lf 106115557138605) (lf 107761669537806) (lf 106115557138605) (lf 106115557138605)) (lf 131956832239784) (lf 3408249))) (node (node (node (lf 1155211) (lf 878304193193394216) (lf 1155211) (lf 1155211)) (node (lf 6789194545579406164104) (lf 882803942382665736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399365) (lf 120957017227296) (lf 14027399365) (lf 14027399365)) (lf 974951)) (node (node (lf 954848893111279762) (lf 1144021520621748288) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12953460911) (lf 1071953475719815216) (lf 12953460911) (lf 12953460911)) (lf 51132995625029) (lf 3383707)) (node (node (lf 33537050976269) (lf 756690507358601244) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416622761) (lf 81373255860236) (lf 12416622761) (lf 12416622761)) (lf 17114521759) (lf 3227975)) (node (node (lf 106113677910169) (lf 774706005379743774) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592303) (lf 8117288049742616723476) (lf 4362592303) (lf 4362592303)) (lf 69826438291503) (lf 3473791))) (node (node (node (lf 10671480967) (lf 900827139401121836) (lf 10671480967) (lf 10671480967)) (node (lf 33538393350181) (lf 98415686500364) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679499) (lf 8781532981377116962864) (lf 1679499) (lf 1679499)) (lf 16980599019)) (node (node (lf 1253401) (lf 117660831187030) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 1466438) (lf 1482805) (lf 1482805)) (lf 14832803989) (lf 3424537)) (node (node (lf 121506840682637) (lf 783712103512260636) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004372998078618) (lf 6936768482219049484300) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15369789603) (lf 3408215)) (node (node (lf 55528894341157) (lf 9298113868637915480104) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 114359142055956) (lf 17114325167) (lf 17114325167)) (lf 1657386792661942320) (lf 1135014318682636312)))) (node (node (node (node (lf 873787397950750854) (lf 107212853477404) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15503532199) (lf 864786794020339758) (lf 15503532199) (lf 15503532199)) (node (lf 12953526433) (lf 8117450182627737239578) (lf 12953526433) (lf 12953526433)) (lf 2007267)) (node (node (lf 11879587977) (lf 878304193998700596) (lf 11879587977) (lf 11879587977)) (node (lf 131403519221927) (lf 1112503467102568468) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465167) (lf 8117504248913009967172) (lf 5436465167) (lf 5436465167)) (lf 16980549821)) (node (node (lf 32437673631771) (lf 138551552344184) (lf 32437673631771) (lf 32437673631771)) (node (lf 516119) (lf 87970057289736) (lf 516119) (lf 516119)) (lf 1794139) (lf 3195179)) (node (node (lf 10805829787) (lf 9298023790048298139676) (lf 10805829787) (lf 10805829787)) (node (lf 95509714830349899919687724) (lf 130851279847436) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1108016365720846502) (lf 3506535))) (node (node (node (lf 747680011046158471) (lf 900827138461597726) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11342766245) (lf 109959216627784) (lf 11342766245) (lf 11342766245)) (node (lf 56630687899719) (lf 8117414157129253093408) (lf 56630687899719) (lf 56630687899719)) (lf 7852564565)) (node (node (lf 29139004497941) (lf 107214866939962) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695688745) (lf 16577200160) (lf 62125695688745) (lf 62125695688745)) (lf 1513271053890756680) (lf 17114833137)) (node (node (lf 15944730714125) (lf 774702706844860440) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515577) (lf 120955406614536) (lf 1515577) (lf 1515577)) (lf 68725987057693) (lf 3195197)) (node (node (lf 53330676293663) (lf 9298185919634883772444) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472877) (lf 1071934784022298638) (lf 139101174472877) (lf 139101174472877)) (lf 131956697792680) (lf 3506553))) (node (node (node (lf 147337511141389) (lf 107213658783784) (lf 147337511141389) (lf 147337511141389)) (node (lf 163831125229612) (lf 936847137911209992) (lf 163831125229612) (lf 163831125229612)) (node (lf 1712329) (lf 7674638258362913259556) (lf 1712329) (lf 1712329)) (lf 2023639)) (node (node (lf 1237015) (lf 1035937878545055816) (lf 1237015) (lf 1237015)) (node (lf 12953460909) (lf 16577429564) (lf 12953460909) (lf 12953460909)) (lf 12544308438262509879364) (lf 3195149)) (node (node (lf 88521223397525) (lf 6862963500321660567580) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416524441) (lf 7231817308207136849932) (lf 12416524441) (lf 12416524441)) (lf 139652608147614) (lf 3162443)) (node (node (lf 12953329821) (lf 837756400163045406) (lf 12953329821) (lf 12953329821)) (node (lf 8523341883) (lf 90169885884436) (lf 8523341883) (lf 8523341883)) (lf 132507192058031) (lf 878288798956634136))) (node (node (node (lf 9597722761) (lf 1035935128222482476) (lf 9597722761) (lf 9597722761)) (node (lf 103915728511117) (lf 16577036300) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794243) (lf 8117504237917893689392) (lf 1794243) (lf 1794243)) (lf 17114816699)) (node (node (lf 10330428900450345598996) (lf 126456924258400) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93091568007182266614972436) (lf 13960110160) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 121510330671253) (lf 3195163)) (node (node (lf 121508719730837) (lf 9297942725255005323292) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 96766418878476) (lf 35738222026781) (lf 35738222026781)) (lf 1603345245797105732) (lf 3178845)) (node (node (lf 99517413531813) (lf 6862999537914772619308) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221944865) (lf 7231844337501482516506) (lf 35738221944865) (lf 35738221944865)) (lf 16175194289) (lf 756690508633669660)))) (node (node (node (node (lf 565257) (lf 1080949681804935196) (lf 565257) (lf 565257)) (node (lf 15503581351) (lf 1135002771931267118) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 990876586591436826) (lf 1728707) (lf 1728707)) (lf 2023651)) (node (node (lf 792721504878035080) (lf 107214464090164) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 131404458745999) (lf 806234503587856410) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712335) (lf 990906273405468742) (lf 1712335) (lf 1712335)) (lf 1720444884832141422)) (node (node (lf 1270064576834273307) (lf 6198817661073102192664) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1515687) (lf 792708305905909768) (lf 1515687) (lf 1515687)) (lf 14832853203) (lf 3178801)) (node (node (lf 87421577519247) (lf 8412670146501176623132) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 84671925010446) (lf 106115557187765) (lf 106115557187765)) (lf 16175128777) (lf 3441009))) (node (node (node (lf 10268778631) (lf 1035935127282958366) (lf 10268778631) (lf 10268778631)) (node (lf 97318121808009) (lf 126451891093600) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 107762877497376) (lf 1646665) (lf 1646665)) (lf 16980549845)) (node (node (lf 10182981059645553180693) (lf 900827140743299136) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 62126769446957) (lf 936847139790258212) (lf 62126769446957) (lf 62126769446957)) (lf 5839167571) (lf 17047716080)) (node (node (lf 51129237069837) (lf 6420178592157042720796) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639541) (lf 5682263784414951669772) (lf 8120639541) (lf 8120639541)) (lf 12839492374438441811996) (lf 3408193)) (node (node (lf 53330676293657) (lf 9372026939125384740892) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971869) (lf 5903651739295679725588) (lf 139100905971869) (lf 139100905971869)) (lf 876643) (lf 3391869))) (node (node (node (lf 112711552966797) (lf 107213658980392) (lf 112711552966797) (lf 112711552966797)) (node (lf 163834346553390) (lf 12013600776) (lf 163834346553390) (lf 163834346553390)) (node (lf 745551) (lf 11006427172) (lf 745551) (lf 745551)) (lf 206716307161144)) (node (node (lf 10268893331) (lf 1144024269602144328) (lf 10268893331) (lf 10268893331)) (node (lf 16174817457) (lf 1112503470323793988) (lf 16174817457) (lf 16174817457)) (lf 12544308438262509764628) (lf 3162383)) (node (node (lf 103914386186389) (lf 8412490002516081475612) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 84671790792716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 193520556802128) (lf 3178833)) (node (node (lf 15235063971) (lf 900806794946347038) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 8117414150532183326740) (lf 12953575611) (lf 12953575611)) (lf 8855513644349823500462) (lf 878304192119652376))) (node (node (node (lf 10805698697) (lf 1135014320024813612) (lf 10805698697) (lf 10805698697)) (node (lf 96768634421388) (lf 936847138313863182) (lf 96768634421388) (lf 96768634421388)) (node (lf 1925259) (lf 882808885755805756) (lf 1925259) (lf 1925259)) (lf 2072701)) (node (node (lf 10805780631) (lf 139651063988320) (lf 10805780631) (lf 10805780631)) (node (lf 103915996881045) (lf 14765416540) (lf 103915996881045) (lf 103915996881045)) (lf 1540295949585891350) (lf 3490079)) (node (node (lf 8117414157133615939732) (lf 9297969746852769595420) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860085) (lf 103363488743436) (lf 68723570860085) (lf 68723570860085)) (lf 15369789605) (lf 3342685)) (node (node (lf 810742502202319010) (lf 7084387488397454164012) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11806208975238511067168) (lf 87971265249306) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1974481) (lf 783712106397941788))))) (node (node (node (node (node (lf 1335431) (lf 878307490923020316) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 900814491527741484) (lf 1368103) (lf 1368103)) (node (lf 106115691323553) (lf 8117360110635189665818) (lf 106115691323553) (lf 106115691323553)) (lf 958547)) (node (node (lf 14027202703) (lf 900827139535339566) (lf 14027202703) (lf 14027202703)) (node (lf 3288719375) (lf 806229005626982420) (lf 3288719375) (lf 3288719375)) (node (lf 14832738501) (lf 12617039932) (lf 14832738501) (lf 14832738501)) (lf 14020088513050675216444)) (node (node (lf 10268876937) (lf 1144039662764933220) (lf 10268876937) (lf 10268876937)) (node (lf 9002857885867424759972) (lf 7674476113383164837896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14430052505) (lf 3293473)) (node (node (lf 18144022454295) (lf 8412553052910864777244) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738221977629) (lf 990868890010042380) (lf 35738221977629) (lf 35738221977629)) (lf 1892455) (lf 3514795))) (node (node (node (lf 565269) (lf 1135014318951071772) (lf 565269) (lf 565269)) (node (lf 26940786647049) (lf 9298023803242437673012) (lf 26940786647049) (lf 26940786647049)) (node (lf 1459221260487163973) (lf 120956614574106) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 8389599349)) (node (node (lf 936845490254872712) (lf 1135014320561684532) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 8781505959783715618958) (lf 16577151002) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714383) (lf 15972810822) (lf 16040714383) (lf 16040714383)) (lf 2089211)) (node (node (lf 8043618171440365453450) (lf 711652312061558808) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564839) (lf 103363220307976) (lf 1564839) (lf 1564839)) (lf 1794203) (lf 3473717)) (node (node (lf 10671546511) (lf 963856090218020892) (lf 10671546511) (lf 10671546511)) (node (lf 103916399599773) (lf 96766553096206) (lf 103916399599773) (lf 103916399599773)) (lf 15369576617) (lf 3506547))) (node (node (node (lf 13490135177) (lf 878296496611885096) (lf 13490135177) (lf 13490135177)) (node (lf 12416589993) (lf 806232303356608520) (lf 12416589993) (lf 12416589993)) (node (lf 1477224663142154248) (lf 1071944679626948640) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 1135041811574325428)) (node (node (lf 117110136316053) (lf 1080971125838446656) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333661736) (lf 882803945067020336) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 14430134419) (lf 3318163)) (node (node (lf 33537319477261) (lf 7822176177757792567324) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 666609715362562060) (lf 8120639529) (lf 8120639529)) (lf 1135028616763637916) (lf 3195205)) (node (node (lf 10805829789) (lf 756691606870229022) (lf 10805829789) (lf 10805829789)) (node (lf 9298023808193998979228) (lf 7231844334202947633172) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 69826572574823) (lf 3383707))) (node (node (node (lf 148439304617999) (lf 837764098019508268) (lf 148439304617999) (lf 148439304617999)) (node (lf 4094009381) (lf 846775145632071692) (lf 4094009381) (lf 4094009381)) (node (lf 1679555) (lf 8117414165925346115632) (lf 1679555) (lf 1679555)) (lf 8389615675)) (node (node (lf 14429708439) (lf 116561319755860) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 1112519962998456388) (lf 1532083) (lf 1532083)) (lf 117112149942421) (lf 3326223)) (node (node (lf 103914654638229) (lf 7084333436405832597532) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 87970325725196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6913040483) (lf 3342673)) (node (node (lf 3020234789) (lf 774711502937882664) (lf 3020234789) (lf 3020234789)) (node (lf 12819325087) (lf 9932685332) (lf 12819325087) (lf 12819325087)) (lf 62129856716849) (lf 1026927927625547800)))) (node (node (node (node (lf 1335443) (lf 954870333855924252) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 1135001672419639340) (lf 11342766243) (lf 11342766243)) (node (lf 12953559217) (lf 8117414153830718210074) (lf 12953559217) (lf 12953559217)) (lf 111830139851395718072385586)) (node (node (lf 11879587981) (lf 1080971124630487086) (lf 11879587981) (lf 11879587981)) (node (lf 7449468943) (lf 1112496870032703508) (lf 7449468943) (lf 7449468943)) (node (lf 1695823) (lf 936856480001867844) (lf 1695823) (lf 1695823)) (lf 16980598973)) (node (node (lf 12416393353) (lf 131950724448368) (lf 12416393353) (lf 12416393353)) (node (lf 516153) (lf 84671522357256) (lf 516153) (lf 516153)) (lf 117661972889752) (lf 3457321)) (node (node (lf 10551816850933027127310) (lf 9371783744745506291740) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 68723570810925) (lf 114358605185036) (lf 68723570810925) (lf 68723570810925)) (lf 13208400238163494748198) (lf 3457381))) (node (node (node (lf 11208302727) (lf 878300893987373086) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606218145800) (lf 102262635233338) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1026932878649893058) (lf 96767761055776) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8389566565)) (node (node (lf 14161240211) (lf 107214866743354) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622125) (lf 1112503467907874848) (lf 35737416622125) (lf 35737416622125)) (lf 1513262256791076936) (lf 2089151)) (node (node (lf 18143888236557) (lf 6420241640352802766872) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023591) (lf 1071931485487415304) (lf 2023591) (lf 2023591)) (lf 68725987057755) (lf 3522871)) (node (node (lf 35736342749213) (lf 1134992876326617116) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138589) (lf 8781532962685419290638) (lf 106115557138589) (lf 106115557138589)) (lf 1080990369708572840) (lf 3424633))) (node (node (node (lf 1171595) (lf 878307491728326696) (lf 1171595) (lf 1171595)) (node (lf 3959808045) (lf 1112496869227397128) (lf 3959808045) (lf 3959808045)) (node (lf 1646789) (lf 130852622024736) (lf 1646789) (lf 1646789)) (lf 974935)) (node (node (lf 954862087250813074) (lf 954873085252239432) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16174686383) (lf 1112519961656279088) (lf 16174686383) (lf 16174686383)) (lf 64327672045637) (lf 3178761)) (node (node (lf 51129237020685) (lf 9297915703657241051164) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622745) (lf 5903651734897633214476) (lf 12416622745) (lf 12416622745)) (lf 139652608213198) (lf 3342663)) (node (node (lf 12953329823) (lf 810734800788160542) (lf 12953329823) (lf 12953329823)) (node (lf 4362592287) (lf 87970862596116) (lf 4362592287) (lf 4362592287)) (lf 61029808201775) (lf 3506559))) (node (node (node (lf 11745222791) (lf 954870334929666092) (lf 11745222791) (lf 11745222791)) (node (lf 33538393350157) (lf 1112503466565697548) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695939) (lf 936845484885590064) (lf 1695939) (lf 1695939)) (lf 16980598971)) (node (node (lf 18143619751945) (lf 117660831383638) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661720085) (lf 2023494) (lf 33538661720085) (lf 33538661720085)) (lf 16443416773) (lf 3490073)) (node (node (lf 121508719763613) (lf 8412499009715336232988) (lf 121508719763613) (lf 121508719763613)) (node (lf 1548349) (lf 7231916387398939181068) (lf 1548349) (lf 1548349)) (lf 15504007331) (lf 3424599)) (node (node (lf 99517145063587) (lf 92367030583336) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 120956211920916) (lf 17114325151) (lf 17114325151)) (lf 202317723467824) (lf 1144021517937393688)))) (node (node (node (node (lf 106505) (lf 1026927927893983260) (lf 106505) (lf 106505)) (node (lf 11745419427) (lf 954858784957300782) (lf 11745419427) (lf 11745419427)) (node (lf 12953460897) (lf 107762474844186) (lf 12953460897) (lf 12953460897)) (lf 2007251)) (node (node (lf 14027071625) (lf 878307492533633076) (lf 14027071625) (lf 14027071625)) (node (lf 131404458762415) (lf 990890334245060628) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 114362363281476) (lf 7449731143) (lf 7449731143)) (lf 16980353213)) (node (node (lf 1270046982769180699) (lf 139651063988344) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 93696104730989123072213014) (lf 8781370829800298774536) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8255152219) (lf 3309867)) (node (node (lf 10805829783) (lf 900805695434719260) (lf 10805829783) (lf 10805829783)) (node (lf 95509714830349899919622172) (lf 81373390077966) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16175128805) (lf 3539303))) (node (node (node (lf 1122313) (lf 954870333990141982) (lf 1122313) (lf 1122313)) (node (lf 11879653543) (lf 1026937269984690260) (lf 11879653543) (lf 11879653543)) (node (lf 1468220762757857351) (lf 103364830920736) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 7852564533)) (node (node (lf 46731190542357) (lf 1135009370007896122) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446959) (lf 882803944261713956) (lf 62126769446959) (lf 62126769446959)) (lf 16174948557) (lf 17114833089)) (node (node (lf 33537051025429) (lf 864774697781821464) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543157) (lf 130851011411976) (lf 4362543157) (lf 4362543157)) (lf 68725718556701) (lf 3309885)) (node (node (lf 35736342732825) (lf 9371972895929856196636) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472861) (lf 114358739402766) (lf 139101174472861) (lf 139101174472861)) (lf 1925227) (lf 3539321))) (node (node (node (lf 11611119757) (lf 1026927928699289640) (lf 11611119757) (lf 11611119757)) (node (lf 163834346455084) (lf 1112503466297262088) (lf 163834346455084) (lf 163834346455084)) (node (lf 14027399305) (lf 96768029491236) (lf 14027399305) (lf 14027399305)) (lf 206716307161204)) (node (node (lf 2080579607) (lf 1080973874818842696) (lf 2080579607) (lf 2080579607)) (node (lf 16174686381) (lf 107764152582212) (lf 16174686381) (lf 16174686381)) (lf 12544200348022960848916) (lf 3260685)) (node (node (lf 88521223397517) (lf 7379472334386467536924) (lf 88521223397517) (lf 88521223397517)) (node (lf 864792845361676440) (lf 693631313126834188) (lf 864792845361676440) (lf 864792845361676440)) (lf 139652339712158) (lf 3195211)) (node (node (lf 12953329817) (lf 864777996316704798) (lf 12953329817) (lf 12953329817)) (node (lf 4228243487) (lf 792714902975676436) (lf 4228243487) (lf 4228243487)) (lf 140203907735727) (lf 878296495538143256))) (node (node (node (lf 10805698701) (lf 1080971124496269356) (lf 10805698701) (lf 10805698701)) (node (lf 103915460010125) (lf 1071955127001006092) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925315) (lf 114361021104176) (lf 1925315) (lf 1925315)) (lf 16846250171)) (node (node (lf 10330428900450345598984) (lf 131954482479200) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916265447589) (lf 16577593424) (lf 103916265447589) (lf 103916265447589)) (lf 134705007206549) (lf 3277083)) (node (node (lf 121508719730829) (lf 9371729701549977747484) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 7231970430594467725324) (lf 68723839311931) (lf 68723839311931)) (lf 1603345245797105700) (lf 3195229)) (node (node (lf 125905692598437) (lf 7084360466799689891884) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208975238779568176) (lf 720660607472500762) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16175194321) (lf 878294296783290396)))) (node (node (node (node (lf 172045) (lf 1080971123422527516) (lf 172045) (lf 172045)) (node (lf 15503515783) (lf 7084387492795500675124) (lf 15503515783) (lf 15503515783)) (node (lf 1859779) (lf 10335338522) (lf 1859779) (lf 1859779)) (lf 2056419)) (node (node (lf 936836692953890952) (lf 1026927929504596020) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 855780697969049742) (lf 936847139119169562) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040730831) (lf 13959299142) (lf 16040730831) (lf 16040730831)) (lf 14093884496544902529086)) (node (node (lf 102815008792731) (lf 6641539518842936737816) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515671) (lf 96766150443016) (lf 1515671) (lf 1515671)) (lf 16846135515) (lf 3211569)) (node (node (lf 10671579287) (lf 8855392004271011168284) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187757) (lf 720654010402734094) (lf 106115557187757) (lf 106115557187757)) (lf 16175128745) (lf 3457393))) (node (node (node (lf 11342520455) (lf 1080971123556745246) (lf 11342520455) (lf 11342520455)) (node (lf 11879653541) (lf 131949449314400) (lf 11879653541) (lf 11879653541)) (node (lf 44535120453701) (lf 8781532972581023940640) (lf 44535120453701) (lf 44535120453701)) (lf 16980549813)) (node (node (lf 99516071190675) (lf 954870336271843392) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 1112503468176310308) (lf 62126769446953) (lf 62126769446953)) (lf 6107619411) (lf 139654890127552)) (node (node (lf 51131384569883) (lf 711654511084814364) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543145) (lf 5903624713299868942348) (lf 4362543145) (lf 4362543145)) (lf 139103053717661) (lf 3440961)) (node (node (lf 10625612834976808796184) (lf 1134992876326813724) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905906333) (lf 6936669407425293664276) (lf 139100905906333) (lf 139100905906333)) (lf 1007723) (lf 3416479))) (node (node (node (lf 918828892453707914) (lf 1135014319756378152) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1417261) (lf 9127780360) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 8117504231320823922724) (lf 876623) (lf 876623)) (lf 2056315)) (node (node (lf 10671562903) (lf 116561319559252) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827497320616) (lf 13153894451) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14832804051) (lf 3211535)) (node (node (lf 121506572230805) (lf 774704905868115996) (lf 121506572230805) (lf 121506572230805)) (node (lf 105016045559963) (lf 6936696424625011425292) (lf 105016045559963) (lf 105016045559963)) (lf 1585320401323032608) (lf 3211601)) (node (node (lf 15235080355) (lf 1026907583170740254) (lf 15235080355) (lf 15235080355)) (node (lf 12953575599) (lf 103364025614356) (lf 12953575599) (lf 12953575599)) (lf 9372026984762365821102) (lf 878307490654584856))) (node (node (node (lf 11879440521) (lf 1144021519279570988) (lf 11879440521) (lf 11879440521)) (node (lf 103365905588364) (lf 9529876494) (lf 103365905588364) (lf 103365905588364)) (node (lf 8634058124478226382986) (lf 8117450201319434911804) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 68727731888189)) (node (node (lf 10268893321) (lf 1035953271707844708) (lf 10268893321) (lf 10268893321)) (node (lf 134702859460773) (lf 16577691740) (lf 134702859460773) (lf 134702859460773)) (lf 1761491) (lf 3522847)) (node (node (lf 8117414157133615939724) (lf 7084387479601361141788) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064438813) (lf 7674728317161321299980) (lf 33539064438813) (lf 33539064438813)) (lf 16443547845) (lf 3318163)) (node (node (lf 1026915284316102818) (lf 837764095133827116) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 11806208974138999439392) (lf 90170288537626) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1974449) (lf 878297595318222876))))) (node (node (node (node (node (lf 1597575) (lf 900805696709787676) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 954857685445673004) (lf 3154452519) (lf 3154452519)) (node (lf 12953575601) (lf 96767358402586) (lf 12953575601) (lf 12953575601)) (lf 1007715)) (node (node (lf 10805682313) (lf 954870335063883822) (lf 10805682313) (lf 10805682313)) (node (lf 7449485359) (lf 806232304161914900) (lf 7449485359) (lf 7449485359)) (node (lf 13758931085) (lf 114361826410556) (lf 13758931085) (lf 13758931085)) (lf 1711436586065559612)) (node (node (lf 12416393365) (lf 1080990367493259366) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 76974940848136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14295834777) (lf 3326241)) (node (node (lf 18144022454287) (lf 8855274910680699322396) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311925) (lf 9395814412) (lf 68723839311925) (lf 68723839311925)) (lf 61029808365639) (lf 3539297))) (node (node (node (lf 565285) (lf 1144021518205829148) (lf 565285) (lf 565285)) (node (lf 10920724719606218145828) (lf 98964100350004) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125908377247941) (lf 130852219371546) (lf 125908377247941) (lf 125908377247941)) (lf 8121131109)) (node (node (lf 10403094675) (lf 878307492936286266) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176664227982) (lf 806234503990509600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 120960238452816) (lf 1712209) (lf 1712209)) (lf 17114816703)) (node (node (lf 8043618172539877081226) (lf 9297870665461944008728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564823) (lf 8117450172732132589576) (lf 1564823) (lf 1564823)) (lf 14698569883) (lf 3522869)) (node (node (lf 12819095695) (lf 1026906483659112476) (lf 12819095695) (lf 12819095695)) (node (lf 139100906021037) (lf 7231970431693979353102) (lf 139100906021037) (lf 139100906021037)) (lf 16174882985) (lf 3252619))) (node (node (node (lf 13490266249) (lf 878297596123529256) (lf 13490266249) (lf 13490266249)) (node (lf 11879653513) (lf 806234502379896840) (lf 11879653513) (lf 11879653513)) (node (lf 1477224663142137864) (lf 8117504229121800667168) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 991351)) (node (node (lf 117110136348821) (lf 107215269593152) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 12013928496) (lf 106114751783081) (lf 106114751783081)) (lf 8043744303020015894674) (lf 3514795)) (node (node (lf 51129505521677) (lf 756690505747988508) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639513) (lf 7674512144379207122956) (lf 8120639513) (lf 8120639513)) (lf 9298154428528259072156) (lf 3162439)) (node (node (lf 106113677910173) (lf 6420241643651337650206) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 720657308937617428) (lf 1564735) (lf 1564735)) (lf 62129856897071) (lf 3408255))) (node (node (node (lf 1216014783430770703) (lf 878304193461829676) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3020201997) (lf 882803942651101196) (lf 3020201997) (lf 3020201997)) (node (lf 1794253) (lf 103365904662576) (lf 1794253) (lf 1794253)) (lf 8523833403)) (node (node (lf 14429642887) (lf 1135023667417153620) (lf 14429642887) (lf 14429642887)) (node (lf 1466531) (lf 114361222430790) (lf 1466531) (lf 1466531)) (lf 14832804037) (lf 3195157)) (node (node (lf 121506840682645) (lf 7379481341585722294300) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126004373065261210) (lf 7674584201973245181964) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 7181492323) (lf 3375445)) (node (node (lf 55528357437477) (lf 864783495485456424) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 1071938082557181972) (lf 17114325179) (lf 17114325179)) (lf 202317723713616) (lf 1080971123154092056)))) (node (node (node (node (lf 1597587) (lf 963877533110681628) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 7084360467899201519662) (lf 11745435815) (lf 11745435815)) (node (lf 12953559201) (lf 103364428267546) (lf 12953559201) (lf 12953559201)) (lf 2023669)) (node (node (lf 14027071629) (lf 107214061633582) (lf 14027071629) (lf 14027071629)) (node (lf 91277957943850287122137102) (lf 135799618715668) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465223) (lf 990899676335620164) (lf 5436465223) (lf 5436465223)) (lf 139105067049149)) (node (node (lf 6789122479188201341064) (lf 131954482544752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 466967) (lf 720650711867850760) (lf 466967) (lf 466967)) (lf 14362935448) (lf 3522857)) (node (node (lf 10551816850933027094542) (lf 7379562406379015110684) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 68723570810909) (lf 8781587004781436207116) (lf 68723570810909) (lf 68723570810909)) (lf 16040911075) (lf 3359079))) (node (node (node (lf 10134610055) (lf 878304192522305566) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824421) (lf 105561170116672) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026937276696404162) (lf 7231970441589584003104) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8389566549)) (node (node (lf 7748434236364146507923) (lf 1026927929907249210) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688749) (lf 990890335050367008) (lf 62125695688749) (lf 62125695688749)) (lf 1513271052884099144) (lf 17114816751)) (node (node (lf 33537319477275) (lf 6862963498122637312024) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023575) (lf 8117504215927661133832) (lf 2023575) (lf 2023575)) (lf 68725987057749) (lf 3359035)) (node (node (lf 53328528793629) (lf 1144000075715575836) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472885) (lf 936826793187917838) (lf 139101174472885) (lf 139101174472885)) (lf 126459139653800) (lf 3449251))) (node (node (node (lf 1269899) (lf 900827139132686376) (lf 1269899) (lf 1269899)) (node (lf 7181131821) (lf 98415418064904) (lf 7181131821) (lf 7181131821)) (node (lf 13490495625) (lf 7231916400593078714404) (lf 13490495625) (lf 13490495625)) (lf 2089207)) (node (node (lf 954862087519248530) (lf 109964249792584) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751766697) (lf 1112496872717058108) (lf 106114751766697) (lf 106114751766697)) (lf 51132995510293) (lf 3227913)) (node (node (lf 51131384569877) (lf 9371702679952213475356) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526441) (lf 6493947545257412608012) (lf 12953526441) (lf 12953526441)) (lf 119861130412190) (lf 3424585)) (node (node (lf 10805813401) (lf 810734802398773278) (lf 10805813401) (lf 10805813401)) (node (lf 8523358271) (lf 8781370836397368541204) (lf 8523358271) (lf 8523358271)) (lf 110620845065368920025317422) (lf 702645114081869848))) (node (node (node (lf 11745353871) (lf 107213927219244) (lf 11745353871) (lf 11745353871)) (node (lf 103915728511141) (lf 990890333708189708) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794255) (lf 990888681219342384) (lf 1794255) (lf 1794255)) (lf 17114816747)) (node (node (lf 31338296188937) (lf 1135024766928781398) (lf 31338296188937) (lf 31338296188937)) (node (lf 93091568025198314593337380) (lf 990906279244038224) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14295802005) (lf 3522841)) (node (node (lf 103914386137229) (lf 8855220867485170778140) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026805) (lf 7674638245168773726220) (lf 35738222026805) (lf 35738222026805)) (lf 8634112179769926238370) (lf 3490135)) (node (node (lf 99517413499043) (lf 1134999473396383784) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 130851816718356) (lf 1581121) (lf 1581121)) (lf 1974511) (lf 711654512359882780)))) (node (node (node (node (lf 172041) (lf 1035913685531148316) (lf 172041) (lf 172041)) (node (lf 15503515811) (lf 9298113871936450363438) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 8781532969282489057306) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2007219)) (node (node (lf 14027202697) (lf 900827139937992756) (lf 14027202697) (lf 14027202697)) (node (lf 131403519221903) (lf 12013699092) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 120959433146436) (lf 5302181903) (lf 5302181903)) (lf 1139548161054572732)) (node (node (lf 1270064574955225115) (lf 1144052856904466556) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1515699) (lf 8117306057544056471560) (lf 1515699) (lf 1515699)) (lf 6241869851) (lf 3326251)) (node (node (lf 10805829775) (lf 9371846795140289593372) (lf 10805829775) (lf 10805829775)) (node (lf 95509714816837451367415836) (lf 7231817309306648477710) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15504023753) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 107212987695134) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766217) (lf 9298185950421209350228) (lf 11342766217) (lf 11342766217)) (node (lf 1468229558850879559) (lf 882793492593016864) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 7852433461)) (node (node (lf 46732801155093) (lf 1135014320964337722) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605737) (lf 1112496871106445348) (lf 35737416605737) (lf 35737416605737)) (lf 16174948553) (lf 17114734785)) (node (node (lf 51129237069845) (lf 864774699392434200) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825639465) (lf 639588117598289932) (lf 3825639465) (lf 3825639465)) (lf 12839366271999406669852) (lf 3350935)) (node (node (lf 53328528777241) (lf 1035913684256079900) (lf 53328528777241) (lf 53328528777241)) (node (lf 103915996946589) (lf 120955809267726) (lf 103915996946589) (lf 103915996946589)) (lf 8255299691) (lf 3187075))) (node (node (node (lf 13758603405) (lf 1035935127954047016) (lf 13758603405) (lf 13758603405)) (node (lf 1342130966965370924) (lf 990890333439754248) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14027399305) (lf 103365099356196) (lf 14027399305) (lf 14027399305)) (lf 1693419988264583224)) (node (node (lf 5838675991) (lf 109964249989192) (lf 5838675991) (lf 5838675991)) (node (lf 12953460905) (lf 135802839941188) (lf 12953460905) (lf 12953460905)) (lf 12544308438262509879316) (lf 3293453)) (node (node (lf 121506840682651) (lf 7822194192156302082076) (lf 121506840682651) (lf 121506840682651)) (node (lf 1531963) (lf 7674539165976971395084) (lf 1531963) (lf 1531963)) (lf 1144034166482518174) (lf 3293515)) (node (node (lf 864779649745649816) (lf 864777997927317534) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341871) (lf 96766955749396) (lf 8523341871) (lf 8523341871)) (lf 140203773452463) (lf 878297595049787416))) (node (node (node (lf 11879440525) (lf 107213927415852) (lf 11879440525) (lf 11879440525)) (node (lf 846773498580074636) (lf 806225706689396750) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925339) (lf 120958090969136) (lf 1925339) (lf 1925339)) (lf 16846119099)) (node (node (lf 10330428900450345582600) (lf 13087211616) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916265447573) (lf 1071971072536854608) (lf 103916265447573) (lf 103916265447573)) (lf 9003002017000365523092) (lf 3359007)) (node (node (lf 6936696433977169445004) (lf 6862999529118679597084) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33539064504365) (lf 846753700457709580) (lf 33539064504365) (lf 33539064504365)) (lf 1603345245796859940) (lf 3277149)) (node (node (lf 125906229469349) (lf 810742497369554988) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806208975238779568160) (lf 7674566195271317061658) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16175194289) (lf 774704907143184412)))) (node (node (node (node (lf 303117) (lf 85771236081692) (lf 303117) (lf 303117)) (node (lf 8486285992611741450374) (lf 837768493180338228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 1071941381092065306) (lf 1613893) (lf 1613893)) (lf 2056371)) (node (node (lf 936845489046913160) (lf 1035935128759353396) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1071961176731410598) (lf 1112503467505221658) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448463) (lf 1071971067906097222) (lf 14027448463) (lf 14027448463)) (lf 1720444884832141374)) (node (node (lf 6862900449933387776138) (lf 7084261376612771282968) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564851) (lf 8781442887394336833544) (lf 1564851) (lf 1564851)) (lf 14832853147) (lf 3309873)) (node (node (lf 105014032031887) (lf 954848890963263516) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187741) (lf 87970459942926) (lf 106115557187741) (lf 106115557187741)) (lf 15503794345) (lf 3482023))) (node (node (node (lf 13490004103) (lf 107212987891742) (lf 13490004103) (lf 13490004103)) (node (lf 101716168319113) (lf 806221308240166920) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 936836688792567840) (lf 40136939708425) (lf 40136939708425)) (lf 16443547861)) (node (node (lf 117108257235091) (lf 107215269396544) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215908654132681343016) (lf 990890335318802468) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14430150867) (lf 17047716032)) (node (node (lf 18143888187405) (lf 6346436651858344083484) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543129) (lf 6051198665889813790732) (lf 4362543129) (lf 4362543129)) (lf 1135028616763703500) (lf 3506497)) (node (node (lf 10625756950164884652056) (lf 1144000075715772444) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697964) (lf 7231817312605183361044) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16040943843) (lf 3441021))) (node (node (node (lf 1171471) (lf 1144021519011135528) (lf 1171471) (lf 1171471)) (node (lf 3288703013) (lf 16577003528) (lf 3288703013) (lf 3288703013)) (node (lf 876635) (lf 114360215797796) (lf 876635) (lf 876635)) (lf 8523849851)) (node (node (lf 14429659287) (lf 1026937276360065108) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 13154803780) (lf 434227) (lf 434227)) (lf 14295916741) (lf 3244303)) (node (node (lf 103914386186381) (lf 9297933718055750565916) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393243) (lf 720652910891106316) (lf 138001394393243) (lf 138001394393243)) (lf 193520556802080) (lf 3244369)) (node (node (lf 1017911383462019235) (lf 86869472444446) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575583) (lf 8117450179329202356244) (lf 12953575583) (lf 12953575583)) (lf 9372026984762097385646) (lf 900827138058944536))) (node (node (node (lf 14026924169) (lf 878300895061114926) (lf 14026924169) (lf 14026924169)) (node (lf 103365704188044) (lf 12013649934) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027432133) (lf 107764756545596) (lf 14027432133) (lf 14027432133)) (lf 68727329235005)) (node (node (lf 88520954912905) (lf 1080989267981631588) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702859460757) (lf 15973376110) (lf 134702859460757) (lf 134702859460757)) (lf 1761431) (lf 3178785)) (node (node (lf 8117414155484147122316) (lf 7379535384781250838556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860077) (lf 107761535320076) (lf 68723570860077) (lf 68723570860077)) (lf 16443547813) (lf 3375457)) (node (node (lf 1026919682362613922) (lf 8855274919476792344620) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115691421873) (lf 6936768489915630878746) (lf 106115691421873) (lf 106115691421873)) (lf 16174948529) (lf 878300893853155356))))))
set_option maxRecDepth 524288 in
private def p24624 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ee43ba4d8d896606846c78d7d0306363435481a7091a116c6218c1d07e604bc1b3871d13ff1ee4379811686cf307416182830bde17742e08367130f0d644c3805513fd363e01a84a7055202926c6c491194912ce24984b3176135d62f786c089673214259807b165612cc03a8d749ae3345c0fd44b3988635c41f98ca10ab212ca6c5c2c30506362a259cd7d096632826b8c491091a35c46bf4d8b8bde17726c4c45d05060d6412b4d8780e2361601480a49b072cb46c0c5191a1935fe28c85529afb09846424d7b8832121c2c0842c99d3029c6744777809a32142468b870eee1ee438e82c3050601c40148d79802a2caa3bcc39905d609f40fd4777970e1b4c6bb8053028a01ec6214761828a014a259c4931762013464284b3025204f40a78c1d17ca1b560538525024112ce64286d5170e124c5d8845b0a721de43bb87750efa1e5c3dc871f0ec21c0416284b300e601d45958c43006e070a36ac45b02a21b526bbcb2b1aeb00545c34d698a8a00846b44d7388ce118c6b7c6530c9e15326b4c48f092635a45d88485091e3284247849108ce118c2ac8d6e9ae31aa46524d6f994a1aa42a98197188535b620786be9ad7032c1d680cc9ad3123c64846f58f2e1bd26b3c6d10f6e35963788d6386b204626b0c5f70bb9355e0cb8d0d8d52154a632c68d0d2618825ffc67b0bde1b0a5b5c40908260cc25a7c46508d6205e17482e70025175636185d50d7d20063be871e8fdf1aa435d47cf832e153a3acc24902060122279c48509e610aa394c20919591556243805c8aa3155423785508ddb113c21746d985c603041a683068caf1d6423044718db21cdc3b2436188f211ac0258d0d03a615145ff836108e2195c09e813b16d5195e5b8813918c911c6027804b169d0d865ff83611a1a07340ea81d31aae11ac0258471009a208c3e787ef1002035417083d10812358435b881f0c8e18941a386570f521ecc3e287850e521bb418a80f5040a00d414e809f0ff612e4103820b0fe6167c40b4bff881e3432367c7a70d9d2d3e5ff8b4f02a23012432c86510020dfc3fb486587020e444324d59853a086c2ec4d0d9a1a012c02680a10d6e3562695c34f00911f0e69587c29ac311e423885529abf012c02680450135357607281a89aaf06ac6ab85fb1ab1343623c804f08e201342a9854d09fe34326adc4eb02ed3566235804b08e2013425c84550135355e0d5804b009a0282000c47908e200041f0854c9aab090c0fd435b85c2044c1ad431d863a0c640d44d538086026a6a8c7391a9f1f143e147458f721d126a6c4e70855352e2f884b89a93045c66586d09a8f13ac2a04d458e961e9c36f47238f5e1c8a6a1c0b705e11cbe3e2872e8cb7191c32d4d4187d20a7269fc5650ae534f61ee8d3c860b18e41a782e3075e07dc1824d119a220bc23d0c7a105e134f610782c7053934ee238846b1a73114c25c4d1385be18ac6894d378212075a69ac4dd0c41344e323833b1a2534ce08080c8854f0fac2ea820f054d34be1f585da9a13053c5ac40098012345c18483ab03f933ee6848cfa8e4f081c69446c98d921c9a178c2df05e11da63de87689a1302c4027804b1a12013c0258d2e9a6304dc5f94d2f827e04ac0a18b589a5b0b8c1d783490c7a0c1a695c7c50f5134a61a28d1b8c8e346a693cd1904591c363cf870c9a4b0b94339836a9a471cf43d6c7af0f59348607a8d1f8d8e1eca185c2e3061534762ea82a086c3013c17283609a3708b432c8d198e1a1e7c3d84d1785c60d241834d15868a191c16f862b03c6344e32c82ef1a231c843d54d0f89d6033a686c3df03513426684814d19fb04dc5a64cfb809e012c67d8cfc9a171ee43804bbd977a04ec5ed47418d921d0267ec04f0096342a67dccfb19f9342e67d8bc09a13013c0258b63179604cc5fc46eb8f5e1baa1b0c3db06c11e8637480f28d971b2c3d0860c8dd31ba4390c7bd0e41341e36587290629334639e870b8f5e1c2a3c7c7c50f1d2eee6688cc28f3b1e7c3ce40db828e2eea000c47908e2013c026800b001200042a780db039606a2682c5910661340e32083089a031164084804899ff10f45274cfd9776051c59d4cfb99f22cf40988b4899f304ec0968bca8d8f1b1c3764cf785ca193c33986208547192c2b282a299eb0b8c182430985c60c22679c105009133c662a8cef84ce2dca676c04d0096027c08480a0854710cc2c642a185420c941514ceb83b2087a674c51f02410c0e171830299cf0b94336836899cb0b941b04ce38c761a5a670c0a702411c66208840706610a3e32483d70d420a3c3e5879f0e31036e06e80db0a9e11e40094cdf86a6330238ac7b70e211b5602985390daa1e5c3bb46c58d8a1c5266ec0ff0191336e3dc871299b30a2c0324cc7998e1c4a66bc52508f933562dc828704a9334e27d8cd18c1a1dac3de87a28e8f1edc3a34ccf81da06fa666c7110f6e1b4236dc7b70db5332e3db86f099931bcc663c7b90db93316297862f0d091e0e3c28782998712ec27d45df8942177a660c65104260cc265fc3e70ce60d9265ec4a500e132ee243842c99730f340d983fa8baf193c2eb8cb78436164a511c33b0682288a65ac5650ae932ce02a81cf030132c616880550501091619a82df03d60e0c1774235848a08d41984caf866a0dbc1fa4cad8aca162a32ac6470ca9) (q (ReplayFast.packedGroup 6 0x4f40a48bf6988b311c0978c2098671f243d686548eeb342c3ba4c1f8a2216cc66f85a897ff16cc2d885690b2527f61ac89fc97e3106424284511a992f9e20c847f08552d765f38b5d16a204c45bc4be797ce04b40a38c0c97cf30cc09d8bf08da71ee43694b4d802a2c92216c41908591b5602786d48f470b9465f4791839a1b023bcc5190a811aae355829b0bb90d9617283e506c91cd639a8145025e05245ac47358e6a054409e8b4c8e6b2d8c09c8bf88e63211443482b110c11c7e1728364896718845f1841d08f912361f982c286cf008464c411986ce123c08c8c86829f16040ff411986ce125c2478bb5029e01d408c445b8f5e1e420a7c119032e0d9c22d804d091e123425981290e3e2e2c09e814f16ae1b545a3471f825204e40a5815117cd123608c807b06ce123c598836702321cc4247845b04c20134154848d15e62bd45c680530dae1df438f873505860b141418221044a01c462f8005006200bc3bc8b6b17fd1cc61b3845b0de30fbc22ec6a91ae9116e24a848f195104661b3848f0232321a1cac7a30c19046622e8367092e123c6538bb5189205241f98261072a060c0d08c230de20d6422d81188de3307c1b34395891e098465383950a4a123c24a8ca9091a34321cac48f18460d6462483f30292116c60f83950e621edc378811a983f19ec2478495176632a25f3cc210daa2fa23f7c00503f91bee3c286fa82330e5408c8ccb0e611d860978d9088bb0d9c24a8497091e0aa42468bb5195231246c083f303060684611812f0ec22e34244845d0cf62f6437887b70e6209846c84761825e116c1368d670ec1117622e81a11b010d9e1b38c8488bb01346c081a717cd0d9e22e867b06ce307c5d884990fde329260fc36700f2307a373c7b90dcd307e1b38c1f188a324264fc4530a2131160108b86983f123460dc5fb08fe112425c4c0b8bf634e23a7c7af0e9d2e26280854c8fdf17d43f74b378f5a1e023b6c7af0ed9261e107829e86c70b941b14367993a2cdc2498bb100ea124c5c48bb1092235f459b848d130e060c0d381a11886328465283f30ab205243548b5f0e0a1df438f836697671aa45aac5ef0d75261e5c484911afa2cdc2468c43194232941f981490d5217bc5aa8aeb091a30746c485dd0b820da44c34b89966e117433d8489171205ac5ccc5190a891c1e39b870697132cdc24484910926117433d848d0a322e245d98d810d5215142a6816101ca06a41ef86be9713124459b845d0cf62e240c181a70342122402582a9091a2e645f3c5190d5214fc2a68653097e13a435f8417062e2f8c23e841d0c42339433c4be38b8216fc3104b998a3212246228c1f07e604bc2a2817117ce2f6437887b70dfe06f4076807316592e2622e867b166e12346c0848d092201cc6c18519091215140b8801717cd2cde5c38c9d09262cdc5d8807b1af12cde59b8b871b260aa4246845b0926310c1f981450ec21b5c36886d30efa1edc3dc871f0de21c04161828317622e240c181a116be15646b18c1a971301346c34b5f87e6070259bc45d16be327c33d85190a8a04a40b38157166e2e0c00e8be2966f14646c9848d092612445c48b3717662e6402986d11a1a1edc0c18c0a97131244246819700f614645c480151b05327e5af8c9f170612140108c8c993f1244249848d176232940cb8d80988300146204b899a1a2e22620c27d03f930661a48416973b1064227842c96bf364c1548b5f170630fc3b0814507e61b5c368877d0f6e1c7c37882c30506123422d80a1014a013401480710306068408b8c1896bf11742488b9d1b2619ec154848d014202940148c4316be14645c48d810a8a14fc0d08d5a96bf0fcc026849316be146424687610dae1b4c3be87b90e3e1c04161828300e2060c0d081c11ad2356c29f4b9d9b2612342348b9d092612645c18c3f193e1d841f98c40973b32745af8d93091a116c2488bb1170e32940298d810da2060c0d087b71aca30725afcb5f173a051459b4c418d521b5c3be871f1b1512ce2468d8088bb321422e84b3011e3102259c4b31939320e35885528c27184c30e8696988312cc22e8c9d012a35da618c5f5175f1aa42ee47f18fe207344024b858d521b025a2c66d06c51dde20e862088bb09845a287770966310c22e8285175e120c2468287170a2eca5d7c285175d11761f9845d05861c74389c7b90e2609525c2c5f11a712d562928552968b1ddc15480a1186204a4621814102922d540a28b45170a120428f8d469863364c3bb8c4307e630c43dc871d05860a145d84c318da6014c5c34c0b8de22f62399c7b90e652fd61a8841697b3116c08b47778eee12cc0418c9c978f120469c47778eee12cc03c8c9c8eef01343bb812916be30c45bb812d027e051c6058bd9190606846744b5f809a2f1c0d08b5517ea04e45af4bc782522f1c5af8b55028214946708b44978f04a40a281510272052c6208bf519d22f1a3bbcc850eee060c0d08b871b26116c02986d10f6e1bc408b8c1c8eef310c1f987771b2709b45c34d9186b20e52259c49309662ec23cbc4e70a8112ce25981970f2e32126c6c519091235260b88d468f2f36346a447038f2e1c0a6a4c4b30342310c6a48073165536261418d8905861c4638887b70e35352625981831afa35245aac145025e2d526a4cc1d08b62e1c6a480529b1f) (ReplayFast.packedGroup 6 0x39d61ec86a09ce715942c64549892e152217ec1fd0406076c17e86209ad30fcc16241178a2e04c408b4d0f890e35a2302c44d09ce343a2a4c7470db610d403184f90a91136e2408c0a89ab136c30284d49c470ce4711478d81b21e3207bc52f0c5e136a078c0f7061e03c234dc65f0d3539c6243842a9c2305847084e6f80860d4c0874e6d88aa3772735c00d019939a61138d190cb1399e02a827c9ccb17fc25c4e6398fe30ec730c14117c1397e16b85b29cbb0b6c2d94e5b89221794257439786b20e5a72cc1870229395e1ac81149cab125c21a4d0f890a10a2501c17301a12806314865893f312240ba805c817f02fc00949f585c60ba468749f393e6280c4fc836f140127ce4f989fb06f627d24f9c375070e27ca184c0c50611394e24980649ca317bc2d94e4f8eb612ba726c0e300250c26321830899a30f2c158820719a101a624b80689c97124c2574dd38c56374a724c7ad0f35391e22c850e9c8b123c2574e4388ee11bc6f9c6510c9e176208cc2c3023220046f94e419a8e01226a5c49d1a9535863548d608a93060c2a745438a86119c2a44e3f8a4a064c2a74e3d887a37e217bc10305ee0322668c33d19a138ee104822a9c73189c32a46ef8dde1e1a71bc525024508560098817042a0cc2668c22d19a20fea07ac0d5036203d271ac3d70d3938ce002820084af0a1c12b4e31887a12b2717c3db0e3d38b6317833f070e350a715c3cf07ed38a61e683f69c4f0eec36c4e258c7a1b62711c0b701e50d9608e83649c430f3470fc3410cb2387669183f69aeb14646ba4e1b9bea1ef26ffcdff1c33006c5924e1784e2017270ac28d0dba356a709c20b04a91c9638687249b9f373c2c74e118a3e1502707c4770a81383632c8d2307e9382e0b8805c9c131494703c1590b1d381621a84f91af1380e28f81249c03042c07d83309af312846bc4dff889a31fa6fec559030e124c6bb84ac9bf71b943b2472b8a2e1cac3ad4d779aee1d6a6fcc559095937de35484a10a3215326fac74b0ebd37ce3b184ae9be3145c2304d83832e360a6f7c6db0e3537b600180489bb7149409246d583421b52686c6411bb51d4e68687529bd719b438f4de989de03326cac4951b29379e11289289bcb121c6d94de38a4611f26f0c49700c5377e0ac81830da937760828510977713345dd4d498a3235226edc1f919e9376635485d89b6711346d94dd7889a13ca6d2c1251b4a04826eac6db1ba1374e19d86589ba30a346ad4dcf87ca04926e6c7570d05372e2df8d808ef71b943bd4dc9830e018a6e3c48709ce11342154c45846e31126e2c10d01fa0cc26e1c34d060d370621088c09b7f098c66a41a5834a069c1984dbd82ba36ee05381249b7311f4092867506c536de28c853e9b6b10ac21685791b01067e0f88012805f00bc01883308337067c0cd476b897613ec26b87690ed536ce277842a8deb145c0c386f5022d36c65f18cd68ee317742ca85e081df03bc39687709b5f060c0314bd9830e2f640314dad814e36ae2758105019536a627e84c699af013c66b4da78a8e04946d2c3e50e85368e236854e9b4307b40094d9f8192190c0654d9d8cda0d926cdc0c9019636663218cf49b2f19041854d638b72358a6cac5b908c1364e00681fc9b2310dc6a28d5a82a7064c0a94d8b87c61d0a6c4cb451b0f1b743698052999b333412a4cd9893233626c1c4a30aa5360626f84ed0c4135f62778d689acb17bc3dc86a91ac935e6354854c9aef1b6c03146f58dea1b840314cd78942335a6bac4a108f935a6227842a9acf1b740324d6588ee17622b7c1db0add054e0a9858e9ac70a3412a4d578b0a13e421c4d398a4a1ee2686c77d0b9d33e666585170235163e05381208adf15ec2c7856e99df0a1412b4cc384860122657c553195b19cc1f3836299070a2c6ad4c318db62d161428d5a8abb1e0c2ae47c5850a01923dec48f1a7100261a480088d57129435547bb894230c23dcc4a11a191ede2528d568f5f128464147298c961ca23d3c25f19dd1e960998cf88f3f192c656458d8c9616322c5c64b0b1513ee32684fa8f1b193466146598c8e196234fc6490d3d1a8632486a08d37192434d469d8c921a72177c2df05dd0bce16f82f28f0b0f24657474385ca2d1239bc4a11b011c3e3a1870e8dfb1d0c37e46ef8e861bba18ac7af06291c5e39b87168dcb1cdc37244618f7211823b7c7850edd1e2e3cf878c8ea31e7c3a843958f7a0e523abc7bd0f751d563de878a8def1f1437b474b8f4e1d2a395c7b70e5518363d2860c88c31d5423047538eae1182395c75308c10c5639583149ab7125c03246ed88321bb22aac04b0aa9048e0278122823f013c08f4125809e0492093c04f024d32f60268cbc80e30134038436b85ca0daa1b4c2e506d104860278120898f106c263405d80960172215c419085502be17480ae860f0b8c1834cb78ca232da2c9c6510b25091631a82448adf10742b74429883210a2218c419086110be20c842e83bf0b9c0ef44f3883213ca65dc4191975146e28e851a8f2f12143cb479988c611bc2a0477d8efa1e623e7c4a30f9d35362bc857d0c41351e015802d066134e622084ae9a17114c2874ce989fe2daa670c4770aa5337e1208330997f18e434b419b83360cc228dc51b0c41311612483308e5b0c543a1872c8de71ee43794bf7988a))) (q (ReplayFast.packedGroup 6 0x2e3279ac29b034e32f2799c7830ab53cc66e285109e5f08dc2c885b09e5b066c0378cea9e53110c21e8f2916553cae13a8e7c99bf08cc66f4f29887a3c9e0398b869e4b1644675471b85f207ea38ac3f306b20b0c38a871a9e47029c0ad80c89e43058478fc51f02453c76244816117f13c362928f0c8b9f0a1c2e74f1b87be105a6dec1591dcd2fe62a2854309d2146a3d2c51f1b79036e3d280db027e05345fc40db8f4a036c5e04f19828a0544623417d83023c340be450b8a96142a78bc2e905ca0492070c0e101ba032278ac43d095d391621e8e449e27029c0ad82fb019d1c5e38b87649e2300440fd4f0f894601c2786c0a7024d3c2e3208cf49e13194c07283309e0f19442d54f0585f6080a67cc13d19f136d62268db497b304ac5ec46f582621bd271ec48f1c7938863128e209acb12846b24ed98c5a3b62741c5171d053c0e31386589d7f0cec75f4f01879e3ad277fc497086d0bce31582f29b5314846d44d39832634e277ec4a3034e0fac0384e0b8912382a731c4891cc53a961d68ea49d7b0ebc75e4431890e10c2184c34d0611389e31e8e268adf16fc2b74efb8b72096277cc4590b6536b60ae8dac9def0f741524d2f9a5e176277ac48f088210da779cdc5009136ae0828daa88e31c1423884be986330c43ad4ef1817a004a3bbc41b0eed369e2448171014e147c6d38e069ddf11346bd4eed82b21b520a9c52502a53bae2498d771bf138462448e109dd3139c73845ff8bfe026a6c5c4931bf10e9e1d38d8a9dcf029c08f4ee589fe153a771c6650d093b8631a82f09dbf04cc09b8b909daf18b476b4b5d809e012c39ac73516b93b7632180c51b8538960608e248013190c06280089db70d1432c4ed9871a07ac1774ed78cca0dfc3414ed5868a196a769c73d0f5a196a768c3410cb53a9e1e98ea69d9f19943414ecd9a9e3ad2765c0d701e538363158e0c9d9300dc1164ec7866a18c417786c90f821a0a762c6250cb13b0e10382269d8318c41784ebf8c560bba75ec3491d7718f467a4eb9818205da75bc0dd03513ad632f869e9d670f8c1b54eb18e72353c34e4eaf9a9e1a7a38ac71504a53ab632c86851d571d5c3d54e1f8c4a387a754c6950a893a9e333869e9d4b190c0638d169d471c2c1134e25809e012c0bb8e2502fd36261318d889c4b030423c846b069a05b41838e250c8614fa74ec6ad0332154a02bc5fb00ad36ae6f68daa9bdf13ac2884d4980ce37bc161468d968a31a225fc14700a5015e2f78056891b0b0419e82c2837b31fc1368b7e80af325464c84910bfa015c5948c690bc6324474e8bab0516019436e86e30db6336c400875b097e021c61d81bd18b2123463f8705192e27e412e8d62891b09ac24641bd80ae2ca40438c3b092217f4634828b00ca1b6c3ad86e10e061b7c3a586e31002178c56f8ae30962396c2ac843b192e12246a4868d01d606f4731c175199d06f62448c3b0bfa31a42f18c7f1cc60fcc0de82c3030e097460a8d7182c20172346c4891a92146412180490a22391c00284e909ba13e421c85850b5e15ec31086a50d161afc2a2805502ea35c225fcc95193217f46488e9d17561244634828b00ca1b6c3ad86df0e961b7436980571652178c56f8ae316fe028400f8e4518b210ec12181090092143c288802b005a13e425f8b6b087216142d7857f0af6188435286bf0d1a1a2c63f8c9704da05440294e9d9d3a2dfc02b8ea180e62ca274fc45916513a762fe8c691d3a1d7472d843b00ae2ca4014801f18b2090c024801d020a2f8274eccdb0bfa36fc634405780ae3a4e00a8b7e9d231a4474d4e8f806a028a1e2c6db1c9d015e2fe8c6900ae2eac1e28cd9193217d402b8bab0bfa31a41e28c9509261f121e2c5e30db61d6c2fd83c49cf71f146f782c093fb18845f1841d1ae91c162ac84b080af17f463485e31d3201e403a8c951876015c4fe81830e0a325c2ac83c50eca1c1c73f8e9318fe333e13a805c8e0b27f40c1805700ea30ec74c85fd18d239ec02e8d49187617f4634827518fe0fcc5f08e6301da06f43828801199d39ee094817502e2058463f8be1182a0fcc07681bd0e021bcc72b49fd80ae27f464b8e7b00ba05c44c84e7b80aa128c28c8d7f0d6615124fec075187601e474c85fd18d2178c1e28763100227f4667ce9d1d2127f62fe8c6900f201d42f18c3b078a015c02e875b0e8e32542ac8c91091e110400b843517c213e40b781590aa231fc60a87a304c227f21e2ce7b1929015e03a8c3b00f2325474c846308ce122402b8059192e15646678e8f078a264600b8be0878b30ec2fe8c690aa61acc35b899107e60f12747ce8f02622f842c78c14999f01d461d8079192a122464b855900b2015c2fe8c690bc6060c0378ccf1cf71ef46484ccf8eca1c1c73f8c7f199e2f8473d813112b225ac15681c0999f050c66742578b72095a74ec5ef050e326274dc68b0c413a6600c8c589d2f0cac1254e95869a0c0a749c129037e2d7c0768c7f02de2f82748c5fd18d2178c12e8275091a31fa6eacdd50eb533e61ac8cf89d1f04a40a18c971d1b122402e4e8b88ea004a744cb7f04d231fa1e2cc7f05f60f12743c74d0dca3742742c26316fd3a0e1ac813d02353a061a583029cff05245af4e7d85f607ea73dcc151cf3056c36a42f386760bca396c2e107a21cb273bc2091ce5) (q (ReplayFast.packedGroup 6 0x2c8c7828b169f6710f45944fb180fa2c1a7d7ce9300fa2c1c7d5c02116513a4e03b8015167e3eac7494fad8b023ea27d5cfa90b0200645b44fa989de3e9e226842e9d27006c7494f05847a16047824f0d804e3182657c525195e3c327d2c7ab0ca93e8e21e8fa188822ca27cfcdc716513e766e38be09f3710ec7744f99899239c27cbc4c91f2b11347384b3f80ee2cfa31ac34d0c693e4e6c981249f2306842a94f7789f2143a59fcf7700422cfa6d4c0ad1b512cfe7c88b3f1f1e2dfa7c8cb3f002a01f45948f8f847a3e362fe8f889f1700745e646058b0218127c4c581089a16ca7c3c01516313dde03e8b07002e2d2a59fcf7700fa2c6400a8017167d3dde00c8f769f0b1a943104f7780fa3ddc5834f83881a01f452d8a5f0d8638cc288850901be13f460f857918c93dde03e8f768dab01dc7c1417d86ae06840be86d49f073e0c00a8b8c9f0701f45984f8183423c327bfc0a71e753df61a282269ef7106440b4f7990c607a44384c0d95322a5c1984bc188b216c25dec133181904e65de813902a22f027aac267158137be328860f0c363d521aecf6517fd08e66f78c0f028a2fea117c239045e0cc20c8c19106ba055a08bc187022d38c62478e308433085410c83309eef00745854f7584d22c927b9c1051d21003617d8e7d001a04140644f7184ce30a27b7cf65005a2ffa7b6c3e10bb93dae0ad858e9ed310343614f6785c60b9c0fd4f658ca216c27b1cd5b0b8e3bfa591c145028e2c8a77ec4531df9280e1718a029ec317f42d54f5f8d521c643604f2580623c927aec5fd0b653d6e20682dc8bbf177c23b85910e3213fc6bc4f598a7a1a5a7abc15102723082734c3451cd13d562c185ae9b8719046e14f438c9e177a79cc00d019d3c161378f049e53193c3604f238ad218e42d945698b6616c42b4858280c30a0c0c180609e3f15ec3104107820e13c42884d3589d234d277ec5fb0b653a4617d8f229c67100c35686c09c273bf46bf4def827204b461a4dbb820a330a0abc1571e3d0e861ed83a10e85059e08084eb02cd1d162f787449ad310740ed80129acb13fc7234abd95762af46224cdf9e6e1422669c51f024d32d631c85829777196c5aac7c30d3915c6082857094bb04146f74a59803e316a501c349066127f61218e5081c3008407047af8a321eba3cac35904ad1e4e251819700e10c062788301019913361ee86c081c3038403a84cc8f13194c32785508e8b065c3548d650aa21b042c88ce882cf059c06544cd80361332394c40f08b919d61ac8952899b133458346359dba0c1c31e8542899b01ec070cf4301c21332306c16f05f63cac00680c88b7718343b7878c899b006c59844cb899a132c66944e185f605bc06880cf01d6003401c82211e5512f627084bc8ae313ac50140e19e863ca40708cb489f719d41b440e181c2006c58e44bd815236a2212c521084713f46bc40e1803603821ccc359025e25f2161c12f0385038652f8b1301c20b0a1c9c68b0d2227f2161c027163103860708b351cb61d740128b0b19b612442dc8cd5072609747058b3284830fcc14382610585038659580e104810e4e23085130a2e2c340d08e068483296c71e8b330a3215bc5aa40e19656123c252875d0eb61d1c07085e3004a10dc5858585048216d46ec42418e8a1ccc66d84610a2613ec28985c303c215c41208b2507e6098425e82590c5a18d41ab835907322c340948dba8483296c731827502de0bec599805d040638cc28b82411e722c32070c75b0e8e1d8c400875d0e8a1bcc595848f094a03842da85bb0b7a10d421b8585072610942118b2507e6098416182830bde176a211c4bb0992297452c8e630e522ccc06c8bba87270094585845f0ec620043ae87331b1e170c0f0857108461e4c59283f304c235a4161820904a21e24316863507251e4e52d8e6304ea05bc17d8b3300ba080c7198559048214dc79c813116191ca67318b33004a045c74840e18eba336c595848f08c2144c39480e1050601bc0128255161609747038e0b161a145c59947298eba2cac24784610a2601ac0128b0b1c0e2c3428b8d8d166512f6709878881c31d7424784610a261d6c3a3874519b632f40128435086e2c2c25e80e109f710942648f55164a098412c835706b22c340d3c1591b7503863b188010b86296c0f0857109f635a4592827502de0bec0708203034e337a27dc2090e521e4c3ca876f0e1e08ac18784fa9eab398c59980250a2e3a465858f1316192d563548d7916aa13f47484cb59e8602923c4ccb50f3e1e3c3c442f988b216ba081c10305f13d4e1db81fe998711646614f51870e344a7a7cd1904553d3617182e703fd3d2e0f9834b076e0c0a7a1c0731e853d2668c865a9e873d0c7a3c02716d13d162f18ef89e87090c0148f3f1e8300945a54d6984c235a211fc23f04620cc212dc35704b53cfe22c8cf29e7b13d43104f3b82b6049217cc2f901913bce22c8ef287c70f8c14f471584c21c522e7c5b90b9d3cde2a586be8e3708fc38d4a0385f6280a1f5c3eb07ba1afa52aca5114aa10fc5744a51888610f45284f1d8a2e3c72794cf291e6e3cea3bac7750a753cee64e843f1661369e2758e631b4d3c7609885369c233c7434586911a6a3842796c19b0b223cb279cc0a7009a119423380131c0e07640cd4d71891235c279bc0731e52) (ReplayFast.packedGroup 6 0x2a5c5bd8117090e35f45f88d0f099232240438c350ab21dcc26f84ed08322b4c5688db11916290c0448c669487123c5218c828ee732245ee8c350286303c28b853700e61dcc5d486db13f5045e592806318fe2a5c5bd84871b66045a54bcb4d152e00745ee4a97952e007c62b4a9780c631fc27785810dd9045e00b8bdc80c738640318aa11869018e031802517b9018e25384f317522a5c2498a9b191200846c58b7b0eba1d6c37986db022e018a54dcd8d1535018e6078ddf00c52a860438a9b80422dea54bc43d19092a5635484a1151717742ec82830b0a3642544c4990de92a1e2508d60950b11446bd4a4194821d7253fc07701c129e62e08db494ef051c6c44a7589f2391a537c49d181529ae2248ee894c7351472a4a618bea0a8252bcf5303f9293e1f482a4949711242778be69493147c0ae854086bf14a41af4a4781c2027a522c081162d290e2f286db0eb61c12520c6f3022d28fe36e87490eba3d8c7254a1f999204521c9c5191af21aa427e83930d7528462f284910961283e0148f0e93f7061c6f0413796f22d0409b8b5093eb0adc1fa40e3898a038c05749e384c612fa4e3c03915b124ee70d8ef4925f1134288492d9cb61d7466d8cd49253396c395cdfb19b11c46084851085cf1b745a2425180720b9c52d8251010e29c2128c25100422b7a279c07d01c10b9e128801b15bd0946190832304a2017c279871105ce2a5a388c25100be0c84191872b09e7296c01984f30e211cae01c8087003a29c2388c01514e10b9e01c80ff1bd1094653f825114b60b9c00c8ac0873301d453842e784a2296c00a8eef14e1047e38882c0807f089414389e28073129c01c82a9007e047c0708adf014a09460268efa829f1eac32c411f894e00e4154803f014103b66c28cbc80db175c2d8403f80720aa401f806d01da01cc18f83171582047c20b8aeb15be29fc21e8b450db61d6c72d845d15fd047e17382e304ea3552076c03f004e2b7a036c03f00720aa425380a300720aa425380e115bd00fe17382e3007e01b413a8581040101b601c82a9007e13cc190831f064601b40768029053a33e40d4814f023e2a9c5448a7915360a14095818700aa24ea0a7c2e305d205bc01d80c8823f0c8418f83170646008c60640ed9582006452d406d8732129c01c82a9007e13cc19083170aaa27e408f815f02de271c12580a300da27d41918317021e00e40768a45002e2a1a076c559029e03b400c8a4081db03b452d414f862e0c84154824b05ca24bc494892d04a208940a782b31486123c39584b093eb0c8c18b810f155e2a5452b80ed1bcd271e01f855502de057c01c82a909e60c8418f8323005206a414e89c700462a1a4e3c023150a29dc0c38285138d0e6601c825d04be047e01f855502de057c09489f909e62a9c55f8a9b1512156428b811f1f2e14da08fc7730db6332c5ec8a790052005c523403f95a200fc01c8ab105520c7c18b841709e6129c051806b07e6187c30b82e505c6098408f805513e627ec34b8359147d047e17282e9023e0e64551403f80722ac41f982a9063e0c5c20b84f3094e0c8417282e300520a7453f8261050a00fc5088a0f06f21bfe02a8964807f0c7c18b84170832012c30f861705ca0b8c2aa89f3007e3d64749414f949e089455c4039958e00e4558814f14fd13ce0258f7a82e313bc738414f892605c437f801513ea053c21d8a1f003a00845208a4b09e61bd452b4a1f84ba287a0a7c49302e21bfc0c38d7713ea097402884a70042362c00f809d029e2ad45f88abe93eb05c437f812d00a6061c36886db1bc22baa37fc6ff02e2124c52489f50da12926551805302521b3237fc17104ba1bfc52d8a1f829e3d5237fc051094e00d404e417182e21bfc24989f58db6018c0c189f515451bfe5308a7102e21bfc3ad877314c6287c3668aa2943f287c5508a5702b2005c54a4a1f9546362c21d855902520b94174815902be29ac73884c90a6e14ec2898127030606fc0e08a1f149203b45454a6b9eea2b7a531c08914e129865388171147f307c551417182e22bec24986f482e30c7c1918321062e29c40b88c0d002e022452d49f585ca0ba44c946cd8a4a3c5a0bec4a1175d05c60b889f4829f08ec7b3403995622b1c7828f3b0072053c2208aea807300e40a7c07d14b500e651f8a61002a0b9c17182e909de0334075817d00720064110814f14c505f6253817d14ea123c36686cf0e8e1d7c6fc8e0514dd298600a8a6a947f298403e8a3f003a2902530c015002e298267fccff1496110456a4cff888633fa79dcf051e762b1a702c48f0a3238127bac01b14b53cee538807d004200545254f0580ee2b1a6f4c2e305d237a260fc161183d3bee0148f7a93271494093497d93260dec4be416382c6307a749cf7b1ce200a4050403f807e205a6ebc6311dc533e6292815f1e2d307e28f8f16943f0b941718375070e287a3b3c6ad183d0d7e053835f1e751b2e365876709b12cfe3208620962f01dc03e817d162e2c4a591c01b18752c5e0be86d5802a2d920bec0771d262cfc7d786d5087601f47d88b231f52160458c82671b66119c27784f300fa2c5c36b86d10d8a17f47c18b2519f23bec0be8b0c964713cc59946d59f5e3a4c59f86d5092a01f46eb8fb1166637e43ae86d3162e007c58c8f051ee92c5e25f8053003e)))) (q (q (ReplayFast.packedGroup 6 0xa44282834d19ea183c1718719080e3c2c11c8529098e00cc1548edd046a3d84000821d102a208417087f503ce09fc3fc40d983c214a401982a91dba03640f6823d05c107b62b682390202163c05e852910ca0134301834d05c63bc410881ed03b21c642fe8f068adb180c11c82910a0a03640f0852900660aa476e823d05c20b2c2b68ef103b20e52301c5290b1e08e408281010522141405e84c70c32114c04e8031072b33542a842e18fea2034170862919a639a4104881885c31ff43fa8aff1019036611c85290066163c76e834d133e262406c8cd5137e0b8430186330c5e26c44de8d0d03ee25744a5839514061ae43288ea7137226dc3e485c50412116c2c5439593120f74126897085c314a401982910a0a269406c8cd5137e163c4c48edd133e0b841ef893d0f1a1dbc3e68ea685c300cc2c785290522262406c8cd5137e199c28289a505c23b744cf84bb0c9a208440f8101017a0d3450186511d4e26dc3e387c9072a1db42b2878d136224f4108861980d6219206cc0330b1e14a414889891042207c76e899f0a0a26944d58101017a02c40ec8ef10062219449e80d90f1a1dbc3e68ea7137e1ad44de862f0a5e1daa2b6c80b103e1fcc57f87fa8a530a44022851b869a32f2263c2d300b91016027858f069a0b8c11c80bd01823b9c3d2812503960f7c43284730a52101438c8235006208741088f60880b17f4307864f080908e6148834d082a2d72019c5fd006504de0ec81fc80670b5c09b8641006618643278239080b1a5c35d4239869a0b5c09b8641060e00cc2c787a510f2105411c8a7283371194239854080670b8c1a682d7026e3c2c2bd86410066146c18380bd052204a476e85050a86131c74d413984723212019c34d05ae04dc3208307017a3c2c169882302520a442c7804502720c94202805d00ee1194019819e82730a4416b834d026e1904183804503aa14142c782d3017a04a445a8823140633a402e807708c6119c432854e826f16ac78382d3104604a4148858f069a334c0ea8045021e114c09b813900ba01dc231846508d2087466a80330bba3bc42b68592827302f4094834d05c61cd404e8ee7024a066c239821c826f0d3416981291dba0b8c2a18ebb03fa076438c4135826a04dc09c814d177904de09a813696bb1164087482388f211ac027804b02523b742a084150e690a4676e829108d611e471281d5104615045ae482385960b4c16b82911c4a0aa42c78edd069a202c3f987fb10463aec0f08aff103d208e41180629a33081c7344aff840e2bfa67ccb17161d2ffe32885ae969b164c2d742918bfa0a42568c95713020dfc4d0487985a6382a148c2910c82183c17185b3080e08d2148c34d060e04041a68cf5047a0a441658edd0db22d343cc8f65069a0c1c67a82e30b6616c42bd851b0a82119410e8cd50bba2ffa148c34d19ea08f47b2834d060e1b6467a82a905c61c640ec887919f20a440188ef10eee207440487fd0fea1a944108813104e17245684cf9869a0c1c08282e319f21c62688ced51a1334647be4cf98db20d341838cf50b62087423684651816385c04e4879869a33d4171871903b20c1c05e86d90b1e0b4c45a81fd10f233a470b8465043a16c243cc08910f133a604e8735006204942398210916b024443ccddb0e6921961ef8cca9047219443c88b506fa208a672c4c70cf2188266ac64f07c2280a669c3dd0ca2086c501490d921a243c0cf4ccb9bb606a2202c3df080a3b9c39a4cbd83a203040874c8b8c1e040418346ed8dda043a644c18119a605da642cb5b025e2d9209acc85026a2cec09e8b48826b04d46844c85829604e230ac3070c2a02ba63fc9b3130a0dfc4ad421d842e087262bc5350a66237210ec21d1de1163e1a683db0b1e105c65687430bfa1aea57fc6291cd1163e0e581d118ae0f6c57f858f19c92bfe237847315fd319e1ed836298af0d341ed83070c220d8a61ac95912be14bc4ab4211833e3c2a106c2110419293e107806f149d0d4e1a98e6f00863a5a607c6671a9e0a1c71a4c0d88763e625f3c04b15a506fe38381be97bb3114720477389061dca5ecc2790aa92bfe2338afe975f03840504ba9892e395454a84f908ee35e226dc49b09b52a2e24b8a8a96f717bc22e850f1e5e33a255fc1f3157d0836106801296f317241eb86a18cb21f0c3504b5189de37725a6c4691c1d2d063158dd31b9a1eaa0efc56b03bd2c96031835917f51876308861d0b051f2e333869c8bd7172434e85eb0f3a1f2a57fcce506c6029c2948a9695f70c9418c824a95e737846fd8e3095a729e424384a115a52bae24d84b895a710646f18db494f311a453c429b853632f2293c5290a4e3532260c4c309820492568c4ab1daa39242f54ac183d23d4255fc34b1d752ae63548caa8d0f1a1c300868887fb0b8c1a5833087f30ff418683f8943b0e341bf8a1c937725d415989ba956b18ac558cd111ba528861b8838907062882557c37b1bad08ce1198f2494ff097c66a407980f229fa555c0a71b9d1ebe0cc87ae954f0d147624aa380722aaa550c25115e504662538118952f013c6dc42fd9e9a0bf2031ca9700c6321c2418b7b08fe008463f4a9b8936399254bc063190e1dce24d8c0a84071604121842f04063b7402441178d461762031ca9716f6045c03180731751018e0318c7f190a) (q (ReplayFast.packedGroup 6 0x10600083ad075e150c18483ab008208c409b404180020eb41d78543061203141d584dd0a0e18d423c84730a3e1474057804105f918d600083ad075e150c2818cd50a8a118c2a642fd97fe0bf2020c0411b4118ce050803b00e1130e07180af098614222c7c4c309ed15b60ea8d52841b26cc4cd852f134d00ce2358465041900061a6800100660c940ea841686b70f441ad440587b23ad2147c3811dc507b632a8b370abd0746401880d104e208431482908397201c404801280b301140ea84b7014900ce00080331a5a01640f683df065233541718b6b0d7204140528453026b08d4575405b8b9238d2019c05b00b2072c09a8cd50b1e3b741a680331a1a07444c289b5133626c426a829083a33b7409a805b00b2072c0e882118c4e18cc4cf41d19dba163c0008cd503da0f1c09a805b00b2072c019821103a207cc14041d19dba101476e828f03a22682147c56d131226f43328ea70a5e0a3c3e3456d8caa0a443d48ecd131510164df89a3131a270432a852f0cca1eac147c7570d0108464cc8633080907464cf89451db63b343d4403380b601640e58135042200042c7806303a23b74568856d0a8600cc147852f16e230141348674851f262c126895e83a3018c130828f1dba163c09a805b00b2072c66a806315a218cc0f683c703a10a3e14780628c07257c4ab896112a625444ae893f0c5e303c3d48eda851f016c02c81cb026a163c63f834d1e1607dc0f08edd0b1e04d402d805903962b440f683c70422335426a828e8adb258c4b9837f12a10a3e0e8828f12c60dfc4b944d58c5218bc4de428f83a20a3c4c4837f13790a3e32a81ef0f52250c4a782299a9e3a9a0e8c95f12c225746198eb48397074475c40599dba016424481cb1c4e36da0f7c2ab1a31072e0ea80591dba072c35c854283970164108813500b6072c244864d1c1607bc76e81ed078e33542c78543130626bc55f86670cd507be02c852b009604d40f683c704223354000858f1dba0d3431a8543033602c47058ebb03aa343455f81ef03c21ae4778803b0452250c4a28603129508a614784d50a3626244df86670451146e1a28a0089ab1eac3d987690f0613542ad8079094e028a147c9691346267c4ce899b068a189c5bc4059826a07b41ef83c7042233542c78edd069a016431e8e271d76078434b86b90cba15b428d828f12d2268c4cf899d128a3a9c103834505663a8c3e4466b935e25ac4cc89ab1352251c31485c916aa3b6a147c0590c7a389c1a68ebb0d2e197435c82e303da0ca45b581e1026a0f7c1e3821119aa00042c7851b0ada180c114c9bf12e226e44a58ea70b92081c15987c90bd60a3c38584a700be3a3c11446038c5219543d487b11a9e1c347538975129e26ec1038f7c8adb389c55f856c8a3726344c4869f0f921eb471c8ed5130a07dc4a1405980b204141a68edd00b60b8c0f6832916d6146c3018cd5000219ac12581f300ba120c051807900ae1aea335c2e303da0ca45b5805b0a360f7c66a80010cd60d3435d851b1dba180c77e80a301c2015a3b5cc871642110463d47199346265c21089b48cd70d34686856c8067260c01989ac80b30d3402d82e303da0ca45b5851b026a0844000858f021e011474a81cb0c9a0d340878035060e190431181e11dba180c02c422b9ca22d3202cc0591cde08ac4a18941049a24fa115c22b132a267c4d8897112ba10841558c68845719541a287b10f561c343ab822b040e25b44b189731dae2542326c34d021e00d418386231d2a07840258e6f00ba07bc01d80130ffa20843fa82070caa0d147a7451b818205ea02dc1ed07be00042c7864d08ce048c09386d90182146c3208e9500b609f433546ab80c609845b9405b80b619ae1218d928c9b07b41ef858f1dba19340e88e270db203043208e951cde19ac6598d93132519ae28f853e8c9b163c0f683df1c6d10164d58983135e0a4632a81398f863a9a09ac12903da0f7c2c78291026a3b9c202813900c5185630a8063029204f45fd46198c3214c42998a368c3328d429a8a388c2b018c625812f1849180e2188d0d0aa9101609a8105080914a602185ae880b180c0948edd080a163c0f683df026a3b9c1488cd500020d3411a81290a8601740518d0d0862038430a8529187204bc609461598fa30240988c2e8c07101466a85fb0d7510160f683df0252335476e84050f3235fa202c129069a3aec0f683df19aa10140f9856c880b33540f683df025218f434b866b0c2610142b6c23500b914a60a4813d17e5101600082910d720d340f68d0d0b66011422985ab01461aac2c94135852207b41ef8cd50b1e0d3408781290c6a33ec01d8134872b0a1438a4135825218d474a8e37046a072c09a805d03de004c170c46d08e6154a148c40903d908e64f4853513dd08d623184670aa507b61a6800103d90846000834d07ba07b620b8c8b14050006000840503961194235834d03da084411a82391d2a08741068f60847308d40008405039607b4232846b03b2004a11ac2910a0a163c2948405039608d406c8394846b0004232846b069a10140e581ed04220b8c03e81d505ae0b6c0878d731de21c6410b85aa83db000423382910a0a118c2c78529080a072c0f680d90a9d07b614880010a0a119c231806b0a9d072e1a680bd0c2903660e5886480670dfc4ac400181b2) (ReplayFast.packedGroup 6 0x30474a444b8ed21d5c22584d28e871d0c65686be8ef30f2c70f476f8a4a04823b6c4a11add1c6619e89f486b719941ad46ed869e083c1254679839a01bc04d4675893612d423e465780de3472326c5811f4d18d60b9826100c518ce4ff86dc82e7098c5b2825f185205cc5cf80791dde30ea0b9c26316ca097c61482a902e618cc5898635150a30ea31ac025179a0414121860c8c67017c747417384ba098c5b2808b0c9a2c4c0b78017179902a6054817305f6138c067411f823e29fa30dc75d0c13336c53f45ad88fe29ba2c7c49b183515ee05980f31a3e374a2b5c6251d5906b60d68e28836b06d470f45438c66029226bc3410372387450044d58c620e1c17744c583760fda261c6010c12135a24fc35303c2344a0c0c0550301039e0738e4c892b03540d88e2288f30ea46f5444b8c121a121d7c26104ad0d8610e8adf05d30ba4550434d8b72125432b42e9958e00840488a70843b0874550416d89ce12140b68778843b112c23f819f15d507c653f86c50dc6320a0cfc5fb1541036e14584991cf5036617182e919b902f676983f6815b14cc3424059998e394a01dc28514f500261ea80d51a0d00061a68001075e0eb41d580090c8200ec0ea810f018a0bec0568059017a013420180e3140600c4778856b01b60294525858280b3194c30d864f0a12036c02c86ba815b1034000403b8212002400083ab075a0e6c1d7840d0076127c17d81f701b2067c056804d08d611e41b08ea919f61fcc3fb82b90556206c3fd8a6119d9067e0fb82fb0c820db4007846508e63aa42b681250066150c4068821104a200c3fa84d50a3614bc39340ad81b2000424f82fb001207c401d840d075e004c0fb864105c616042bd84590f4a1aec7b284c3015a3e12091cbe116fe04fc61d40d9869a000420183ad07360b8c00180291a8e03643c440e3883210742c1403b8012190400083ab075a0d34025805d007611940718d03043a036a071c00107560eb402e8465007627e42aa804b0012190417d819f0b1e000417d83ab075a0174234839b007600240258465033e119c0228641075e0b8c284865301c61314091854b0cf23c7a2b6c41b083211942a284f68a87204c408819e8a3b07c432082e3033e150c28e8238893f00241a681051a0508e633c8776845714947bf421d8ad63bc2108c4190b050836755828e83bb2a9c1a28d26826f18a432a40db8aaa160a05ec0a30c9a026a019c0db0cd62d645a4812b16c5002600083ab03aa00cc0628e6f06120d3408781370fde00246c98d69008a08aa020c0411a622f12020c13102862efa019c001075e0eb41d58041069a084405e82fb093e01740ee8033041a075411c81050ed9077600083ab075a084424f805d08ca012c0ee842f05f60b5c6f7821c8067010c019824a841b00041d68041075e083224fc04100020eb41d7820d0002084417d856d069a02f424f804107560eb41d78b69047318d40f3823887ff01fc279404183ba0844217800105f601047868c96843b08440ee800107fe0b5c16d8a03043a16b2335c66b19fa2cf2335c14302622cea301cc7504be317a108c56d008200041d583ad069a075408786ed0422180c044834d00020754737810f075a0eac020856d0dda084430183af03ba19ac02e846700e6022c1cd83ef0c6a2fb463b8c4b194e2edc0958493184a048c0c18675050a352233ac5e30bca2ae435d466b92aa256c4ab84210f31180e5b28b9116fe2d2c267814312ad08461a681d5021e00d43768e6f0ada0774020800107560eb41cd83af0cea0174044846707560eb41cd83af0b5e16cc66986b700ae19ac301871904221f0c4ca829112fd19ae3b782390cd60aac5eb814318591dbe5f68c771896097c0958c611f26309233acb6517222dfc5a584cf028619d44cd47279d563b8a301c949136226cc4b68625040e0aac694456d83ba010400083ab075a0e6c1d7834d03aa1dbc3e38e6f021e1bb42d982db006a16bc2d98cd30d6e15b44ae895b127e254430186270e4d15b631a856d003a2f2a2b6c051027e15b45ef47c783aa01440ee8001069a02f417d842f093e16cc16d80510b661e9602b856d8bf62eba24fc1d500860b5c2b6824b014a127c0198c0a8edf0774000834d0f4a0bec028876f05f91f0e21086748f4b07740ea8e6f003a39741318bd68f33015c2d9476f85c60ffc16d82308ceb26844c0899f1dae3aac71c432d9dbe30920eec001081a00041d583ad07360ebc1a681d5008a043c17d82ff065a18d410681dd049608e40f386748edb155402e8483014601e462c467599aa00040ea834d008a043c17d83ab075a0ebc20186bb1406016425b8555014601e455b41dd808a075428281dc865b00040ea834d008a043c17f850500820eac1d6839b075e19d40eec1dd0d6e0cb422980a4865b02f46af805d08ca00cc10e85aa83bb075419680bd1abe011417186bb00b212dc02e80a308ca119c234803119ca0774778467588062bf4501466b8cd6286c2988a168cd714d42998a148c9b120c02e461981c231a2106c619041918d661a864d0c6a2832326c5350a66281a11cc64d047214cc29789448c9b27ac4f78531129908e611c89468c6b14c4504454388f63a2a28ec47908e6004a118c2310b650bf61318cf0846333042d4404180020eb41d7834d0a860314020840f021d))) (q (q (ReplayFast.packedGroup 6 0xfac3d5886b0eae05cc1578c750ab21a1a0eec8d9015a235c35b88d508da119425c82a5109e0acc103801b03b9268e44282d3081a21ac126869b995a22a21f5c36d0022001c00788230762225c40381ca854b0b5c02181d512f902b634d884f11b2236c32f80ad11a6235c35d83450ba6196c44287a907ae3aba056c8d911b6197c4678011000e003c46b86bb0c4a0b6c32a87a90f56353c3ab85cb080a221441983eb039a0a9420b836d1d4e02b4454839f03951a6e46c88db04422d6446a89a311ae1894619865f0b96101434d88851066170c1644b598bc61aea5aacea711512d462d8829d0b220a8253dc3410c4a29ea588cb4911c92c3e587843d16212d2646b842112012cfe0fa8582967b0b8c31e8620920b0e0c43347cb920a1f2c4574b3b86de018a59bcab91ba619643148898964f0f942a948b991720dc443e4b21879e0f2445c4ab1818e2ac2568c473083a106c2368d6f18c92b163da865a957f106420d800f1a6613da55ec473001e19b434581250e692ae60618ab78c762ac255ac63b12d92ac620c841b0a7a13da3f0c7e110252a9e1ef80dd19952a561a282091a352a1e299855e94f719643d48d4f1e0114b6296846094c307e44ca4a4f91ee34644444a458cbe2d024dec9bd10b928e6481889d070e230251bc875071a22824cac41d0832265251ac41d08360b8c59f4a1d90d20e1c4314955938225524d8c5e50c3100ee01d89b0943712ac2f34213883a084a50bc95110c52856239800f024e071c0924a0d88e611b40c9855294130d1c32c4a07868e0cfc4634a038c62189445145cb8b9638d24fac20f1ded27be1a083fb0e7a1eb432c86250c4e240a4f5c41918a6314421e8c4e93d3107420c86230c5a18942c1890093830e1c1ba8892937f0f241ba83f4937b21241c3884c8bd70f5c2f549bb83c2079a3fbc62d0d0508e61f082388f2b09843ca46378c6e1fda33cc2cb0cf1195e166865693730ce46a149b7889e2d424dac3471d9526ce1c48a1c86b70e041ad42c98592293a119c299046526c61748ac480d701ac79649af892e2a524d6c2431579080e22882029357307c70849a1916621dc126888e92fb0384051485592fa215442481eb10890cde428888710da0cdc44c47259342237219bc3370e490656239846d032a3b921c8c3910ff20e04433439187220dfc40149a983a6204a11cc47508e60ca41ed8238934f239c210890291d3236c482842111d1222e4458421110d269641c84211069268e469859d109d268621088f0933f23fc21088e2933b106420d864309ed1f8644d80b911b906be0d7889901661f824cdc8e301722282089c00f025211cc09288b711f2044c4204999905a02e441a49978832265c0118be0932f106462c41e7883a10640f181e7114a240c4cac6410b05264e7428c6892bf004431c895e8fab0d643ea498d995a25424c5c47508da26261ee8f6c930b114c575498383d63162263c465098d25fe232897e93032dfc1338c5892ff074c02e45d3883a174c65b497d9ef2078c0f3889c92eb32b44594973800e3402300c601051a0a1c5d1497184a22b624b6c64f0cd21dda26ac33509a925ae297881292d3244c1c488c692c721640f488a092c31064593841919261104647468188e61a0240cc8190866203a109c2130b25257e31e81fe92bb1164052495b85760adc46a85a510b1255e321830a92ab22541bd88a6929f370445e482f905e0dc41ba887a905f21a41bf88c8905320a44348377112920a61b8836f10c51f5641788ad03621f6a060c37f10c221144318829040e030443b894f0fa9254e4a88863114a0dfc449495192a2219c1c688b692a30ddc1bd887a929f191c1a28aa70e5a1ed227ac55909e9253615c88689297179478a49499c020d524a3c805114e0e0446446ef92fa0dbc1c3898a8d131bbc0784681801e04841d281268c0331ac1428bac8987180434f43198f561d5c3b487b10f16178c36186890d020d241b68607098615d40588318815b189432f80ac8633078418142a586320c6c03782a5128b170c34d41c787be071c20b494387ba0b2c4a04807868e201a4a0c1d517e924fe336869682e705cc616493d810a29123d0c52509463e42392c63103c60bbc392881a8ddb0ce40598631071e1e82163c2c70dd924be297868686d704741b548b58c86144243cc53d19c50f9608e83e508f10ee61dc8abe90cb07cc74042cf869e0b3c20b482787960fd2411c3490756105a40fc2090459206e1558ec28fe3113c02446e9988a1164720402f805e01c224ac7d10fe21ffc412880d0672125405b86e91d8106be05c80b50fb1044e08981af17f501063fa87ff03d22052019c03300f201045ef8c390256304a408c64b04160022396c0d50e59202e6908658900f18ac0598ab08bbf194410d8330863b0c7478d422f8bb2086c2ee4217866208bc675821703f513d62498a410961138e2f986a908ba177c54344b389c613d425947a78cca2d0217ec2fd0f4e2da23fdc6530a1d0cb60cb81d682db0404277892e826705340998051065904ce0a58063027e04cc5fd816d0266008460a47f781720bc23f9c52f155d1fbe0b78cce8f9b11942368c0a8f8f0cec55a411788ea107420d846d0afe165c08b86208f87123c2208df88f4b057c13985548f33081c1598f7c89a7082c2e5879e8183) (ReplayFast.packedGroup 6 0x37447b88f90682189411685ef11e2196421087b511ba1d044df88ad19ee190c44d83871582209c429888905b2083c1f1422d91ee1acc47c86250682067c32782a70cb223743d587b50e421d044df88ad0ce60f9c51a889b070e3b0471683f5104e1f843f183cd111220dc037811d1d6d037602d86b3015a06ac327841d036606ec116883f0fd20fb479b80dd11da0abc2ca8909086617f42fd80e1175e31b40d489ab0ab231ba157c22d015a06cc41f81bb0fd203740dc882103560abc0618e6f07da10742fe85fb0b5e03845d785d70352015408e89a0845b02b40dd81b30372016c0cf86b30356193c20e841b0682196c3d8870d07f2116c26183ed0d4a1884321863f0bfa17ec0708baf014600d4008850f1b8a010c10281ff045a27ac3fa805510a9130e2398da288b73cdc28187d287f3016c1a0865b0f6a1d043d987830f561d5c3d4878f015a06cc35982af0b2a0fe432085091e6e210441a883b105a14bc1c3855b07ea331421e83110c0e16321fcc19f0c9e0cf620e841b1f090abe02d86b3015a06cc151ccdf134902b60cf805b015a23dc1a082a3054e237431486590f6a1d0415742cd8c7225b2157c3f907f60db41e48cad11590a9e47b8341083a106c55a863f11f233dc31288ad0cb2348c4df42a391ee0d040cf88f10842189c46e8ab513de196418883cd07961ea441b88890f1e3cdc2e988eb054623ca056c6b3015a0cf41a08a07066a216c48987e9114605cc459866506ea0fe439d8757198a239418481f303ee21dc76b890082e7193c20e841b0ce633dc51a8643162102b635980ad07f232e41fd836d07960f240b98891105622041c5867306ca1ff20b9c05b015a0fe41fd83c902e6196c3d98783078e067c32782cd0397158421e844318562c6c0ca8c4512e505ce1b68974815b016c39e845b0f5a1c2c32d80ad00b6240420e8173121216742eb885b0bfa17ec4478cd1088631d20b9c1cb087e39dc0b941cb903e05ce42d82d90bf60384153888f041639cc21e8c74815b1acc39e87ad0cb6244c39f87830e16165448480ad017a207c2d1885a817b110c21f85fb187d02b62d1885b04123b2411687e90886073c2b185331041016e467805b117602b405e88d7068205cc35988d9055e3b4c0088007001e26fc1fc8cb911520db41c588330ce60d940e542af91b222ec46b83410022001c00781b90366072c41983ed0cb61ed43a089bf115219cc1b541739176233c46b83410022001c00786bf02e606e40d981bb039620cc3ef8e2707ca225c59b88a91a461e120b9c8db079e235c1a083fb0e72353c39e87ad11ae130c32c40bd80b602b405e88bb119e235c1a086b311b20abc2af865b0f6a1d042c58173106638a41b683871dba225a0b9c8cf00b622ec05680bd11ae1acc46c82af0abe0d0432d858b0f661e0c0088007001e05cc54381ca82e703740e480c302e5162e0088007001e06ac0dc81b3039620cc06180dd02e739bc42782b102e5157e46b88d911760d0446788cd0a5e28043d987830abe06cc66f88328abf157c46742af8a2222ec35988d9083a106c157838706ea225c454864319ed0abe46788d711761acc46c87df037638843bc883302e7195c44240bd9176233c46d83cf11ae1afc1a08173055e1f7c0dd80bc855f233c46d847308da0abc46684d78a061532157c341079e0044003800f1402135c3d487b50396353c3a08e2b036620cc1f28b5482e7067c239846d02e60abc2c58e27112e0dbc59388a88b170db423984650022001c00781cb0a820e141b98897115218f449f42af86da0044003800f15723b740e58385112d05ce20e80110836001c00785110c761fec310866d11520dbc1b988971562072a056c05b0d8202b402d86c2815b02b402d88bb1e52107420d896d18ca18f444b8b3b0d3502b602d88bb11aa235c20e841905c60b9430b82e9112e22a415a836f110a175c68981e10b0616a202dc0ad0d6a02b435c8173015a1194008800708da003c25c88d70766016c1718317063e225c4a0841706761f7c0d581cd03a620cc0e580d50af5016e05688db11aa235c23a846d0c921e6444285dd0b920acc157884f10d6084c1dc88d3112e082c6e987a90f1e353c2c5860700b51e66056817308da119425c88d507662b2c4d1834f0f310ece23283b50766103c566c05d175d268e46a8acb015a11b423284b902e6107420d80071599192605688db11aa11b423284b902e6107420d80070c922b2c4d18acd9eca319407089430f32012420980a2959710742e185c5196e234a4d1c34f08ea107420d846d0f3231946f98acc8f330f7446b8943082e1f7c0e683470cb620cc3d48d4f1ce9192605688db11aa11b4324817308ea107420c841b110a17742e48acd159631943cc82130b5218e400d858304862c7a3ccc8d711aa1064427835d1e46081c1a2831b064a078420b89410f3207343ef8709001220ca0b9c0ad05960b4c442886b0742093445440ad815a05cc16589a282e702b435480ad0d6e05cc442841d0bae0f8414f8b59841e16c20b9c8d9015a235c31286b707c205cc4a087df14121ea43978b59082e0d3c1f5c3eb0b612d662398011000e003c0e681d31066072c090835b0f4622a21f5c41d06360776354859282e7236405688d70c4a1adc46a846d08ca12e41f088cf06da103c0ee87df1412)) (q (ReplayFast.packedGroup 6 0x1a14188887f087a12a430386610cc617542c687531945010608e80ad0396031c0d981ad0682196c3da87410f561c8423986b314060aa426a82f103c202c40e785330a5e20342b6863f102a010412287f91682199440180dd0ffa0f2c3bc82a303560d4c3e841cf8cb606d616a87aa835b23dc41088a3037214cc19a81b5035a0fdc41f83cb0cae223a0dac2d50e7506ce0e580c71406047405682a90c9e107420d81b5039e23dc45182df066a0b24459867319ee0f9c31f890106d60c241b181b30e7a1ce439184d5048a07a443b885b0d0e0e9406e859d0a560d944478909196620fc40887e886d70f9c339811d079a0daa0d9c3f703660dae1b5883e85930f2433282c912020c243418363866a1efc3e087230e8213541fb82a303c207a40d587e906a6216a184c3350162030c77087e90e421cec15142c98792067c20e8419083618fc310861d03c2135439086c90e761f041518ee30fd214ac06184f6839f072c0638a03023a0d0432c81b50396031c501819f023a193c20e841908361eac3da87210eae1d040e7863f19ee188432e861d0d0a078429584d509ee226c44980c307920a8c3ec41cf8f6a1d043d587570f621e2c08e83410396031c50186b3015a0c241b1889d0d06181c33285751126073c42a8863055a21fc2ea82c9058a20b20e7c673074a03741b2887f039e20b21b1c7ab0e420d0401282f086131d5c39088f11136091443786830cca22b41d2806285ab1d5c34341cf83661de20dac1cb018e280c02d811d0d6602b420e841b036a10840e786450e4a2d245118cf70a5e196c39382ae839f02b408e81cb018e06d416a87bf0e461eb416c8e2d1ba61fa40e782a90b4617ec42d82b710ee01545d742d99da2228a16ac11d0396031c05681b50d0e14bc26788f70f8e226a0daca03033e1acc154864f000e23941a086590f561d5c0da85a30bf6214415b886d00aa2ebc52381cf009106d6501841d08361914310865d0d05031e0e5805b033e0474056822d036a031c39282d911ca0d0431286590f561ed43ab87411d9e0abc33982d485b3016c5a48629068219643d587b50eae1d047678cc5055e197416ac3a306ca2694162c1b31c510abe4558421115d031e327841d0836190c0638cf70c42267432e86a70d4614ac15783410ad50abe063899d0a56190c154801111ee22cc48083c90c5a1a143e0874105461fa436c8309076e295c43b8987055a223a151ca07098906d611681cb023a1acc23984650a8a06d447b882102e622cc5a48901037214cc1e488e50c5a3b8c06287c10fd21d0450383f6836b0474359822d03960d0431286590f6a1d0415188b5033e193c20e841b19ee188432e81b485470d0423984650a8a016c06282a7035a0a8a153c80d08422052116c64f05890316062899c836b08b445687e310260f240da422d8c4a0d0432d87ab0eae1a1429988030fa20f240dd8e1e8397016c08e86b3015a193c48988f90682196c3d887ab0f6a1d44390874103961654485822d054e22dc1e483f7035606e40d981bb104a21043f58f3711de10cc15788a5058b1a9451a42af85523afc3e381e101620d4c42e82b7044a21ec2228055094e2eba153c3410d660aa4327841d083619cc67b8a350c4618fc45288e70f8e18dc4dc80b1104a1fac0e7849f10ba0adc158887b01ba2242116c6b306da08b445b83e70e8508b61b7882f14c222920e5c05b033e1acc48988f90682196c3da87410f561c843d4864f083a106c481842111ce072c45282238c863e120e5c3410d660aa4122887b03963afc3e381e90162217411183f707960f2444880dd116d088e0d581bb093e1faa0e5c2df0f1e0d04003846d06da0fcc1c2836f104a22dc33980dd06ca22444208071056221742ce890b041620443cf87eb0516073c5cf411d833e016c08e88c9156a0b344a7411d917e016c4638647015a19ec31282af1182108471c88bd0f521eac3d987b50e421d5c363811d114e08b476b8643039621a41b68947054e1b6406381c50fba21944188a0701ea1cb4111884c823b1e3c4608421117a18942f1841d083619cc67b83e70c86225419d8ed910d20374441811d1d7e07a442682c50d061a1c2ce871d0cc2230c296820b0b9a1e7a157c8bf0c4a19ec20e841b0caa1eac3ab82af0ce633dc1f3863f117a14bc343811d86da0d8a056c19f00b611cc232841d083602b445f88c7023a165446182cd1192189432a87ab0eae0abc67b863f117a14fc29785a30bfa2134637843f15290abe4648625114e08b40e58a61105d072e3328cc51dc622f42958533133a031c402411d815a22fc02d88c7033e107420d88c10842189c45e8ab5119238e43d587b30eae1b1c08e864305b233dc4538ed710d20abc1b689471dba07140638f4b0fba20c44268037140e03d208ec8bf033e108445e8ab51c721ecc3c187ab0eae1c84464864f112a08b408e833b1db20f9c43482d503950b660cf8ab51192231c31388bf083a106c3218cf7114e3b5c43482a7055f3b8c0318533076e2012153c00f06da251c76e80c700aa322479b850e823b067c55a88c9117e11cc2368895045a19cc1f382a706da0e3c38f8805023a20c42a781b10a061f72153c33b1db221a403183a50d0e14cc402422d912a229c4aa87a681bb19cc6568eb30cae1a02056c05b083a106c05681ab0d66) (ReplayFast.packedGroup 6 0x11b425c81dd0d860a942884009815a010423281130c9e016c20e841b08da12e436181cb07c2073c07081dd069e0a942d482310bae084c2e186a30c42188c321811d0a1e00d407280f511ee23d444d8889106e1f8c323865505be0cec3d487b100121e742f385e9087a0a245d840f583d6243c451883f0fd2286c19c80f50dd61e6a0f5c6550f621ecc3ce86c714361f9c41e81e9868e03d20d8c9010fca23c441c83470362202a0eec0ad008216ca0e7c04102261b0c0568e5e823b047421f843d1661047659584431939044e08980ad0082193c02d8465083a106c23684b9023a072c55a8c65133e1c942558c8706de32b415741cb808202b420e832103ba16a208ec1130c9e19a40d980ad0082016c20e889d1142108444c8ab505d20ad42d485d710fd044e32786690366047408986b5112906ce20e841b1679047635a88c6822702b402d8113156a1ad44a7411380b60104056841d06421ad46e988bf118a1ec4255879d0b52164c2e185e6815b0104056811d02261ad44624113815a0b341728041023a22c43278669146a2284089836f036504760208113015a0b34174864f0cd228d431c8465083a1064236811d057a0aec25c82510396218c59f88488397016c573843f14a6072c0d98a5d06da32fa0e5c31f06460b945738a91087e294c0d9836f05da26b442541b38c72107420c8d1303c2160a08ec11d00b6010408980ad059a0b943278669146a18e4232846d112a229c6e987b3097222fc3c184ab15ce10fc52981b31522072c45e84cf0ab5072e20c841b09ee2adc34a8805036b0de464341b38c7206b620e8419000e36ec2c1411d8d6a02b2089c0ad059a0ba4020890f0c72107420c86b5118e0af415d885b167e21da06dc06f1a8102b6056804100b611cc232841908da003c25c86c3023a244448988f9095618ac19d8dd30f561c840d9836d081e0bc405880db07620e744128545035a04940898033154d036e489862b1ba61eac390833b06da0bbc361846d08ca12e443d8d1510ba0a9406d41b387c2321c4c682eb001e0b4c4a08173031b03240a7851082e70b4c4a080070319047602086c307c211b423284b9015a016c003811d11ee0cec6e987ab0e4206d40e582d3128206cc1c78813135205ca0d9c63105d6321c178843d0366008402a8b76839721bc1c68062836b374c3d58721067618c4175836d05e206cc1cf87a7115906ce058814f0fc10476056863100821b0c236846509720bac0d9890f0676196c3d587210eae04741b6840d081e0bbc17881e1016206d41d8881d029e266a0dac465083a08445d7863f00ba238c1cf87f31161047602081b3121e02b419d865b0f661b1c36182eb023a06d451b8062836b016c221804107c20b4c4a087e701ea20f40e68417059e0faa0d9c04108da119425c80ad00b612ac0d981b5190e0dec4ba41b589561b0c2398465001e103420781b507620e742a28125104214cc64d8c47184210fc0db812b165e1fa40828be8836b11945d7805d02de00945f541b380b612ac02086c308da119425c811d081a103c0d9839d073e2b320d9c0ad0c62010402d8dd30f561c8419d84ab023a0db417880b105de07843ab86c308da119425c80db054a06cc1d8814f036a22ac4068533155d06d619d86370fe6200a0d9c36d05d61074108863f0b62175c497833681b7078420e80db042106b605882eb029e06bc40689b90fa1053e23981e8823b010436183e108da119425c80ad000e321c1c7837b131a0b4c4a0811d031a200a08ec41d083633dc06dc63f0a2102b6020805b08ca107420d846d015a036c1f084b9045a2284501889b114612ac32a87b10f561ecc3ce87570f060474643814f10c60dfc2f6889304d633dc2bf8c5e829f001c16989410fb2053c3ff818d83a605ce02a82cf009202920a7c533036e158a08ec11d07620e743ff88930a660a3a08ec40f081a0db42328baf00ba1a0c1cf86651125037618d834b06b9036e02086c2818f18941a0814e815b0104327841d1222244c4528a35015a23243518341018e0db406d85d70426224442e82b5104e348c76a40c7818e036e320841d042207dc2d840c78c9e28d43518673116e10742c9831b1a1a20bc03140ad8c9e28d433988b70c8201044888913083a0d24056836d19ea34340f081f710f621742d8837d0572175c41288911d4a2bfc47340ad8082244402d846508da23e425c84ab190e103420783ab075a2b32020c6b7023a072c020838706ea02b44518173116502b602d81cb023a01041c383750716031c1c480ad07e60fc41b686b30bc606b44e0886305b219cc3d1836501ba1ea4088882d10fe1e3c37b82b1137a167444f820b01b61e7c2d18a3881b7036c0c641ad833e193c20e841b0366088c0d641b38c9e106451a86730c3a07e443341ad8c4a016c39282af035a14bc0f641ad90da037444382b110a207cc65840c78c9e107420d87ff100619cc67b8a350c860a9a020c1cb023a031c50181b3035a0d040208813113606d40e7814f9b9a053a0f4c63f0ad9073e62b8341033e193c20e841b0cba199431088ad0c7e23c432c8f510f8e07ac3da814310de1d041fb80dd079622220dac1b51ba5010608e805b0396031c0d981ad068211cc23286b30a8a280c2f1865b0f521eac3d9878f0eae1e0c02087ff037214cc70f87790ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x12e40708a4712fe028a062c2a905d2010405e8009083a106c0dd80c5036a19044ca8f650b620784310865d01ea1af416e866d196e170c0ee8345158a1d043878f7d03d20c44465887d11721c620f4c3451efa0c445dd41dd922a231c43b88b316420dc434e8d510e3103d605e80c5036a190415482e9083a106c00481bb1eca188432e899503c216c402d8475000e11b400782cb0bba164c195820500020124688890d122a223c3f485c90bd600dc21e8b2c818b002405e81bb05520ba4020805b08ea107420d846d01ea216c42f88590c823d942d8862103ba1af416585dd108e172406241dd8cba2164154866d109607741658853108e12ac2f541dd87a62114154841d05ba213465b834106e2170c75883f48377107420c82d70d7a18e411e858281eb1064008884503f6216c4248f2310ba0e3407a41b58082002420c8011044207ec79186ba8083002402086c082e70acc15e8882808302f420e80410c7210642c181f51eca298406d800908ea119423682d3097203840b9835d0bba262c5a8417385a6107420d832106360c943108941082e05cc3458abf0a21036e00480db0d7500ce1d8841d083200cc2c140c588ca11b460580c48067188c31f8033001e033c23984650a8e244c41088a311ca02e429a8bec80670e741d880331132229444987ff026e14d410640338762003c067847308ca151c1ce812506da10643e38dd306761ea43d5872f0e421d5c0d88637035e00cc45588e7154e0d6c4cc41b19006203441284cf1dc505d6159886081eb217442f8a451091036e00480db0d8103c620e841b06460cbc63240d381c211945d780a3199e09d412180d281b71194236840d09720eca069c3bb1e2102f605e85fb08da02f423284b8817b016c08e81b901b600d40ba80f5017a18ec004841d0832106c003800f0c42197433680d30d82319434585ef0bfa0ffc27b80b10eb233cc0828dbb1b3633d465882a103622c844d08e390f521ecc6a786c70d3e23ec07887ec8363231c453889510521f1a069c0f5017a18ec20e841b01b6188420c80d30d1613da06dc00908ea11b40cf80ad0bba0ba41548321001211cc23680db0aa505d607a80bd0c76107420c841b02ea2adc27b88150d2a1a2c0d881b91a6a06cc172889d115e09440da41b98ca214a43fd41b1817a03d420c863b083605d427b88f100122404345852b156e205402d841d0362230436083410372067c32d86210f6629442ae41b1801202f423a846d0d7216cc05682d703d505d602d811d0162240401a80d311820d04478865b0f661b1c07881050fc903c60dd80f081a7001c3ac80bd001e1ae42d980ad0086090c16b898b1d7a0ecc06480c383a6105a05ec00901ea11cc23684d700121afc06980c300121afc069847308da077405e40d388e611b408940bd80121afc35d82db0bde03844fa834f0b3a067c05e80f508e61194007897d175e105c01a817500ba208c064856d0c1e188c2878c4501ca034c0d881f703d2244c3f4882111461bb40db88f683d319543d487b30f1e353c36381ed03d107de44787d710fe201c3fe4175806a1aec2ce86bf033e106420d817500aa05bc1cf84f70c1e188c2878c4501ca034c0d889a10caa1ea43d9878f1a9e1b1c0f481ed1122101441541e991f61fb40f4884283db134c4858405107507ae0708d3d0bb9071e1cf805c8273216c3e38848818b32a421e8ca48187001c0248f5d12f902f609c836d001203d4239800708da1aec35f819f05b625f405e80c300920d3c0e3855281870d444a080c307b608e450a84e902f502f600481390d761afc16d897d06da03d423984650022151405e81eb018a010c4a081ff07b609e41c841eb88e61aec35f82db000e11b4024834f082e07761ef8552817b002435d86bf05b604e41b6805b000e244c481891711f2209431386550f52353c75388b707b62fd420b87eb069e06dc02480bd161d04e6004847308da1afc089c1cd0aa503d60ee805b001223a407a81390bfa269c5888007022617ec07080a314f6253c71c87a90f56353c3ab8405134a0f7c0f5836d17ea34ac20b41eb8cbe1fda089cb1100b604e44d3862511be044c25387250a5e195479987b28227002409c8b1100b6269c31280f511d2044c2fe865501c21ea46a781eb0cbe167447e85cb0542222a0f5c00902722c4402d89a70c4a19543d48d4f11d2197c07a85af0ba6222c1eb869e827304e40eec009039f11cc23685530392144209ccb1100b603d435c894f06821c9400488e908e611b42888553039e06e41538e2707ca2cdc09c82ae839f310c21e85fb1891072e32985088227073c588805b0396237c31485c301ea002447486b90226253a0e7cb110396237c3148c330012016c4748945134d072e2e180f5001223a4588805b0842072c4d3865f1c721ea43c78d4f0d3a38d418888870f3e174c47041cb80b603d400488e91622072c35c894e8397189c2e1811386820f3c35040f5801223a4588805b08ea11b44cf804101ea253c1a083cf015a170c6f985dd0226108478187a90f56353c390869d0cba199c0d982af11320e9c122886c82270f3c1a088df026e1ea46a7869d0f9619741d381b310e2227415d83831c1903d6020800908da119425c8475015a177416583b312861442056c5b3042616a2020c6bb00130024020811308ca) (q (ReplayFast.packedGroup 6 0xcc42e887b1376206c07c82cb1121030601988f9016a002428387eb0a0223bc06b80bd104a074c16b80f8817b0d1c0db857a816b038c01981c7019a044c05a88e711ca203431286550f561d5c14788ab073632b205ac0e303360304019847308ca14fc0dd83e1017a071c066811317da107420d84d1016a2094410881d026e1eac18c8757102a190467b8d1706da06c205ac0b50fd21f9c09b87eb0f561d5c20e841b0c5e0c643f2828f0c8233dc3ed4113838e038c06081bb0066049c089836d07c202f423984650a7e003c0e681210f4606d45f681af0fa202dc3ff4127838e038c1f080c1037602f4019847308ca14fc1f78127081e2f6c0d784950fc1071e060800903a603e2065c87b03ce217205ec00f017a032a0ddc0090182075407c4181876206020dac8e7101a0e0445541278182044e00480f988ca11b460581c68183066c07182d705960b4c07c8415081a002406084591bfd0306656803308e6119429f81130552254c060899503c2142c093867f036a14bc0dd4127801e11cc0938c4b0faa30920ddca4f10a506d6472886d10a207bc44340c18066044c0088cad072207f44f4850b0181044e0898912818300440fe895312a2030445888ad115622bc459884b0a5e0c6428d40f985a6004416b800901c600cc1a88045081a32b46ff8953000203e41818dc303f9066e35b80e2819b033447388250a6223e2066cc5712d62032065c00f019a032c60c411390ba239c448887b137618a40f740e3801211cc23681130066038c35d82db038d039623281ba81c700cc25b86ba8197003c6b540bd83a6032a019c03308a6002201dc73101c6216415d884c806700ec07286c1006600ec239846d017a066c0e2855281cb039401981d30012011c16b897c81cb00cc0e980e505520742072c03303a600240e38411080e0b4c165803b05d2002406d80e5011206d20e7cb0d16662c4c6fe8b08836b00442368473000e154c2a68f09043e165c0fe80d281cb1044203846d00760b2c1698033076a074c00484730022001c0078d6f0aa6153478480e50a0a087c280859703fa1ba475e809d019a1e840bb40db83c2077475e8854806700ec239846d001e036c0da86c1039e07ac26382cb05a610346d283a100662af439a86911ade1dda0f5c0db03a3071c00441cf807606d436080db063e0ba40c682a90765071e22c897c836b036c05e819b8bfa25f20c6c31705d20aa420b40db807611cc2368553007606340cd80090a0a140400780cb0ca6107420d81cd0d8228340cf8c651b3a074401280da833711cc01d846d0a9906360cd8473007611b45c4800882e717f452340f582261b02071c2b70556220a06dcbc300c604f45f640d380362c6201dc0db0076193c33481b30022002406985a50402011c23280f501c2018c52380a315f601740aa897f08f2038a07ac04705ae32b46ff80e39052229c482889281a7034c06dc64f083a106c5508c6481a700ec327866903663c440ee88550d6610742d585d7195a018c35a82dd1052268462a81b5114d00ee359864f0cd200ec0698055017a291c15482d105d21ddc4af827e81a700ec35a864f0cd206cc0048459195a37fc0698895114e0de440240d381a61ffc1b9889281a70e141b7880280771ad432786690366002420e841b18ca1a4c1de82e9055203841548321063e0c5c1b68465083a106422c809f199e160c125829d01a609440b9803b108d034e48788a11a26258c47f40bd88b2002202dc25115750106239846d0d4a1532019c7f90ffa0934401400988ca001c05e80410bfa00cc2d185fb00122984069804900b6389c56640d3817a01042fe80330012298431c85fb08ca291c02e8e2715621442004c041017a17f401986390bf6168c071801103f6034c02d8a4700aa002202dc041017a168c4b9400981a6010405e85fd0066107431c85fb033e002402d841b14aa18843458abf039d034e02080bd0bfa00cc20e86390b46038c00881fb0bf603842f78595033e0024239841b000e11b40078baf12fa034c02a80491b4a0a846738ceb01b60ca4310868b0a9a140c30a81d081bb2fdc64340db808202f42fe85a3000e17ec4be8049033e11cc2368d6f1b8900ce232846d1816002405e80dd01ea036c2328007175e25f40248033031a0f6c4a081bb873a071a0c6c0090d7d00ce00480bd01ba03d44be80db000e01240868cf3175e03842398465083a10640088033031a01740fd85830c7e14fc0bd8a150d7d063600480bd01ea015435f800f154e0b8207ac00f0d7e07540e9818c8067037405e800901ea35b45d7805504ea00cc1e040f581c2037406d8041033e02f420e84190022001c0fd83c3077e16542f785831bde0a840e984030c7e087c798897c81bb036c05e800900b6002c003800f132a037428e8a5519e60094549843d151d037605e899514c21904020819f0012001c35f823907360d244a08417198625fc52340db8082168c05e40418012010435d40c5857a2532020c04108ea06ec05e863903d63c442d880c501b60024003846d03da177406e83071e7e03d20f6c46508da302c070821b099a0a720f5c1bb08323c8a0f4c35910cd077620e8419196906ee0dd80bd0012107420c8cb50d7506ee06280410012090c07ac0f50d8106d60da8d1306de24120dac8a10576218a07ac46508da) (ReplayFast.packedGroup 6 0x2234462897f07ba306204ec06d001210640f28c5880e3107420c86171ece160a036c25d00021074021806d0c2e08442d28f6680db00042d28071083a106442e885b00da018c04e8583132a18fc424813910a22d0405c86650fea212c1cf86c2813b2164038885d00da018c004841915c6097400084651e22045c51a8c990cba171c0638847109a0b2c1d6805d132501b6004841910b201c442e8ae30002107420d838d06fe21244258641132a33dc08b806c80e309742c28001001211d420c846d0b4207742d28f6710b20b342ec806d816e217a021c5a10001010624785491c9d0006004841900ae0024020847308ca072c23684b9018602d429f80ad0832001c28485110d861aec06f835103aa0004356854b0d4a0cc40218961021e03340368071013a05640b780551c5e254c3b5406d883a175c5ac4043808202b4232846d0972072c06180b508e614fc05e86bb0a121a943bb86230d5a144406f86c306a20cc410286a90a96000420e804300da035a05ec0090832066c47b80bd1925035e236800700e2010c0ea83510012106432a87ab0eae035c206854301ca18044438889110222443f9887e81af00d40048419082e0aa416980891a523a2442240c3815a0104004841901e21c444e340b5808202d43bb86390a12144406f876708e611b4360855306a20f7c11840b58836107463286110cd2010420c80070a12144436080df05c20d440ea800112860f7c20b82d705a6085c2b440ad8082119423688cd01ae02b446b8629097202d43bb80c312da19b446d82911151030e4678041119a11cc23288d90a7e14bc06140b78b8a3262056c8d70c4619543d587690f621e2c3118041119a002405680b109b2182c05b80f511b102de31180090c7215cc46840ad81ae01044668009083202b405b8be0815b1eac3b48041119a002446c80ad01eb03dc46740b78c22185c004841d0832004420d86910c7231940d988d1112e02e405b88090fbe32cc4358201130502b63d8878b00822334239846511b214fc056836d01ea225c05c80b7071a20243ef8cb310d503d631180090c8223442bb81e11d0216ca056c009008223643d58623119a112c29788ce8083002420c80ad0082188c31d863f0c8613c446c88d711a2225c19d86590f621eac5f0878b0eae15dc2b982ed0c0e1a0a020c0ad01f203d405a8777024219b44548ab511b63a9c3e487ad0082140c46b87df024f0d1c32d412181f203d405a817281eb119423684b88187002420c8c96815b053c0048419018611942368c0b191a2b5407c84c908e6107420d8777015a30dc35285530d761b040c1867b18ca1a2c1f78c7b191e05242ac8775038102b6004841901862b5407c80ad03aa040409086c2815b002420c80c315aa11b423980ad032a2ad407a40ad801210640618ad501f2001c4b980931986092405681370242049a0cdc90f095623da061c46508da030c25c80090832066c0d689c712e603c20d6c5b30c7e140c07c80410eed066e232846d018612e4021800908322ca42208c948187119423684b90012106464a80c3001210647d0419581f2119423684b901e205ce3bb81698d4a1aea078c009083233fc56c40c3883a1064003804919860924123814f0b0602b6004846508da12e407c8473083202b42d48bb301861174354855307be07344e38cc08187003c191832701e22ad40908d9b01861b020a7c63b0c7e2ecc056413789e206b2093c14f03a61b0a090c419083618ec27b868b0eed03e63fd84190836183c07c84f701ae002456b846508da041425c8a4d08822b6a07cc0d70832002456b864f0ca2194c2758f290d761fec55b8a8d0d2a075440c8acf02822aa206bc8d5001211d420c846d0ca2193c6f988d311b6171457240b5801210644b8400980120482019c48f1c6237d421b4009806602d400481270d7e17f425b80f908b205cc02a815502d21e8c06b8062824f049c2fe800901f200cc00480b50d7e04dc0e4850a826f11cc236854f0a0a075a093c0b50066002435f864f096e166c28085fd01f2141c07085ef0b4e067c00880070542087c093813709e20cf209bc0b500661afc0eb83ed08e611942a2864f133a0d540ca8330824f11cc23681c50a9d048601980b50d85035e05a8033105e229c45b838910cd03060f1889e817b23942978912816b02d405e80090d6e11cc2368b88817b02d401980090d7602f40e98ea50182035c07c411388ca11b4605895c81c718fc20e8011042216940fd40bd88e600cc2328545016a00242838501017a1aec071840f081a03e2071c3e100c6038c40788210fa2189450487b30d8e044c3d1839110060b4c1bd87ff133a208c05881ab1369044e239800f195a0492071c06308e6107420d800f071e038c092812119ee0734321889b0a661f640db8c4a81c711cc2368615039a153a06bc2d705963d6c0318cad12a5030616983b11ccd02f60198913016a00242808473017a11b435b854c817b002405a803308e6119420e86bb0c9e0f8428387eb068e196c3d880bd0e1a15140e98ea5114a030407183b1031a1a9469a40bd806602d400485070fd6140447788f90f621ecc36380bd114a3a944ce8825016206dc4da40bd8e1a00cc00480b50a0223bc28387eb01ae0d1c35d83e10c9e23e405e882503a603040718181076213c40c6833c81c7))) (q (ReplayFast.packedGroup 6 0x4de25380a081cf113c01484a5009a35f408284ef1f521d646798469046e168c2cc8df31a5e143419881df01cd015609b84a700aa0282000c0010ce906b6000821881cf0004073419b8002205a0cac0011ae90606000821482eb000454b4173800236c20a7c00119ad04e6000847c8027000400940bf8002114412180490b0210bc05f81d903b62d3209bc0df00b22c4c01481211b763e2a090c01f1851047e228858113f9033624780cc821f043c61d411799061b74089ccdb1b7d043e01080de81f303d405040f7800a1c6a07ac0291b75038e1328d6281bf01545b240db8bc626ba065c49301b5015602a80890189015602a8c2c80e334d42a0405580e2032c25380a300aa398c5f880df1875015603880cb094e028c5f88c43187601c402a80f501be038c55980e58ade26aa071c635164a0a145a286dd19b6094a06fc0271851015602a80f480e330b406f80cb094e028c07280711886038c61d8025004e2f347b98c2881c7312c07a849317f6145c07185e3187610f44d785b508c20b9a071c0e301e9039607b8c4301ea03945fd815f0aaa09740218c4c81cb312c07a851701ca313207bc0f51886015602a80e281cb320c6ca86dc81bf30b406f80cb094e028c0728071007230ec5598025179a056405380271852090c0818459020a14945558e4081c7038c21e8c3a81cb039462180f5150a2d1436e8cdb189a29fc61440f581962e7a072cc4301962e7c61d843d01c903c60ac80a7020a1d646cd40e5968a1b7c36d874b0eb6395472d84f9187a00947238105179d01c601c804b00e1038e24783c51689037e61680cb1896310c5fd8b9f168a018c36e86f31d05036e6418dfb1295035e2118be2819f19dc1b440cd94fe1c5c4a540cb80e6031602c8b12818719447a140c184e627e205ec265008502e623b8be309fa153205bc47b08d20e4a04ec5190eda0e4a02cc6d500320162023c04b008d01c65598ad280b32c8c7778c2880ab1794626403b800229e4243804b052e129401d847c808f00e45694043851a01646b1403b890e11346da8cbb0ce21dc2008c07d19f22c52007c287044a097c08f400b892e1bd2004cdc50a1d001e1c38ec68003002c0038001001e00242d2859f008621ca004c00f000e0004008859700e2215c0008597120e21cc15c843b001210645718c9118d200ec08b8c99127a2eac7438efe8077002420c899501823162008c00f0012106400885ab03fa015462c885500761aec1a4841900123164065847308ca10742eb809d18d23d6c0318d9904ca14fc436804710dd027612f887502ea211201dc00f00aa16ac004841d08321af42eb803b05ba31a202ac00f002207f42d58f07000210ec0048475083a106420d846d00aa2b7c6488c5918ca036c42a80631d760c6c2c985dd15162eac132829710ea21140628c6880ab00440fe8009083a106433486b50bae06cc01d82dd10aa313a023c52f192d003e3e680090832003c04e8b29002a2dfc02a80b91321003e0048419192a10640048c91000e000422c8b291dea00545bf800f008e3162007c0550e921ccc004841915c60bac171825d08e6003c05b82750cf606cc6d280630d16305464b813d072d02de3a5875f0e9a1b9420c80091922123c57180010876119420e80551c2e2fe46348c97168a37e45d580751875011e20c80090002116400c8b28800f000400484190b0a02dc02b87cd000e29842d5804703e602b674c8b28800f001c05e887b10ee18940048419016e325406188710aca02b42b940c38012106402b887515c60b8c00089950b4a078408b88451932082476d85e51a1102f605b82e30c7a25b40038585001211d420c846d00ae176464c80bd14c20ee42d540bd90ea171443e40b7800e002420e8419083602dc05e80c315be2b8c0668c6500aa05640318c1519ce07a2061c0b701860154066c001001210645bf80151d3d031e00a8b28818702f40588007001221dc431887b0c56374c3e387b10f560db450e8a170f161c8417981e1018634fc43840c38832187463340bd816e1614004841900ae2b7c5718be1017a16ac06180c70c720b343bb86c10d16074c0c040c780aa000436182d303a6044a061c5850832002402b80bd0b56001c00088771e22218c0ee8c591ba60bb4071887b0f5621b43ab892f10dd02f620c80090002011c05a40b7816e02e6000800f019e141c06440b7801210645f084190012000422c80b5802e2ca2056c7551f49027622c800080db17bc6ec40078b0a001c021c25d0012119420c80570b56010c62c826500c6260402e816f132d010e20c80090002011c594825d0022080411e8419001231a4130806305f62642005c0090832015a003c06d044209740058007001e010c038809d1e2215fc05a80ad15a202dc51a80b90d4a147205cc41d083633dc1cd86bc816f002420c8ae2816b02d412e806d044201c40218585001211d420e8419083611b448782b9016e0b342ec89150b8a2b946328c80816f002420c80631ed231a205ac09d04ba01b4110807100860004004841906da02b448782b9016a25a45718c69022e0b2c64c85c7111d02d612e804306da02b4487806d044201c42c2800908ea106423682cd0bb202dc48a40ad84ba01b4110809d1e22078410483451e92097402180010876002420c822710360aa44ad82b9037a) (q (ReplayFast.packedGroup 6 0x3c06d8169091e00442c08b9317222ce45218b73047a374436d875b0f861c147a28b0682d3003c00380db00222e4c5c88b3916fe375471e40db9dde05a406d8011030a06240d78bab148607420d7c089004a10f42ac81af14862bcc6fe8c071bbe2f5a0d7ce3d004a123c5ca8ba50eba336c2dc82871b2a37c42898b9b04b6069a0c4c55916122ca4579843d004a060c0d94185836e2ee206dc16919562edc64b8b330196036a0bcc5e3178105a6008844101a6050e00d801703ce2eaa069c01b192d02fe00d8c988177038464c403b809a00a405f4007801e00ec5c880d302d200442ac804d03c2129c2c08b93160e2c5c228802904862dcc2178049017e284426480eb16961d743b281431b1e1b9c38381c30a6e14ec05d8515000d05a6069800f0076005c2c080ef9f522d2a069c011001e00ec5c880ef16fe129c069410f83b20f8a077c48f094e1f0c3ae87631002005c00d8b8116862c5c08780ef16e9043e5b685e5048103be73c8b530b7237c201dc03b002203bc2ac8eef192d03be0778eef1d4103be2478011094e11040778487095a2b745708c99192e1d743ad8b171362363c3a3893b086a005c2c38be11dda3054098810e81df3bbc220848f0022129c56e8ae11932325c58b8df918d226c43ae875b0eca24ec6c787470e0e162421a801717c21fbc776861500c630545af81b51e3a06140c480ee817b305c2f28c008077129c00d80d2801f02f4007803b16d22dfc5f8815f80322c1a05ecf47001f00ec05e800e824307a45a240ed83aa2ca2066c6f3022902f605e8d8d01da3e7401180cc81db12240258039087a146425085490eb639142f1809c817b02f401c8dc70912012c02b809c817b363405e80ed00f2022458440ed8912012c01c84a701c22a0c2f78392817b01e400b8b94801f00ec00780bd0242033400c8f9f03e202240af40cd9b8e316205ec0271b1a00945e9400f894e02f406680ed02422c5c00780731f3d057e6e38c688243371c64c40cd894e02f409080d317722c2406681dc81a713cc069412180f2005c6c68b9481db371c5d5400f9b8e129c64c8c691362003a069c1b101c102f65d08c631b8e2c5c0708c5881572e8c3008ba7172e179438a403b815600ec5b4802716fe02f40698b7300222da45c88019160e123c37a8b5b14e600e4074c1af14f217cc228814f084e03a414a82931e6103a625085db0ee216443588f30817b00445c880d316e62e4c5b48019160e091c24780431ba202f412e80630db61d6c38285e31df22f047ad8579196d034e02f84a705520282055c03b00222ce45b4802716fe034c5c98b6900322c1c090802900fa29cc01c84a7034203b414d82991de6371462284ff015603a2090cb6900222e4400c8b0700fa09ec5ad82fd0262156401c80e702f22562069cb9116d20064583807d16e615640e5404780362c1a01dc04700760044069812102be078c00881e503d6114473884c9090e1564247803903da07140a18dd10dba1b6c6c7875b0a761c1433d85e301122b240b48db4838b107c0ef81c483db00e40f6808900962b2456941ed811231e20f5c089180d07a612f82850e261b720f2c5591bfa30340f441e3807211440f18a430046121c5ce84511ce20aa402581e51afa2a6456941e596022fbc0ac81e517b1078e2ac8e71099207a452181e283d327ec3bd8f1c83c7012c6138aa515a5057e09080d30022011c01d803902be022462a415f9586012c5218ad318c50486008804701a6057c01d812103c5079e6fe8eeb0306073a0f1c02703a3022463441218022057c01380230ab2123c5f081d1182a048403187c504be0a1436e8cdb04a60d5c1154121839e060c0908de083a3123c37a41b78ab2326421e802515e637f45f781831c12309a0afc55918b210f40128af31bfa060c0e840d3808e00ec06981b700e6077400880731506012c01c815f0bca2b4c5dc415f88a239c42648487173a15f42ac848f0e0a01cc3ae87651506363c66d87071e3a2e6c29381e300c6057c12f8a7f177207945ca81430a6e117c12c817306ae13020f2c4e506be35320f1ce7f0046060c7038b94836f01cc5d040d38076129c0db80d283bb02245d241d5975601f463441b7804e01cc5d540d3974213cc62c40478076011c63080d308a205c40118bec81a7034c06dc08918ed034e64b80cb195610f424787c504be0a1436e86db19b61d6c12a84af0b6a036a023c03b00e62eda01dc01101a606dc01d81d500222c6459481dd008e2cd45218b1d03bf1e9405e806283bb123c37a8b0c808f297c02341d588823bac6fe8183002e00640e8cbd31c122ff20e7cbe11c1230520dec297018500ee06981b7037a00e42538b2916322c2452f81cf163a2c5c01d8b34839f00442ac803903922cd40e5c61b1421072652f8be682eb029c5558174838f132478e41bd803206f20e2cbd71bca31a20dec01718b237945e941bb8942390c6b741b798c2006459941b587e60b0a0d9cb0b1c12073a069c02701a506c658b8b3481df03bc3c641218dc21c0c73f410f8a2e37c478e85390b6e18bc25d86ca81bf182436e40c594ea395202ac4ef020a39aa008c055002217cc08780c508a2091c0d8812101bd06c62c085b2835f114412380598be616ca008c10f018a01541238f8d00aa01642538011173e313406f8f710085) (ReplayFast.packedGroup 6 0x4402f80bb016a0a8454280bf02822d1414286df12ce1d2c02280c4817f2f840658bee816b008c5a286df0e9605e472a40ad830a01de0d981b5008606cc03b80ad091e02d400d8c990bca0f1466c40b5803601ac0118ae301c902b659480cb166a297c011806b183e01e60b0851f0912150426e84e902e501de011806b02c2147c24485450d2a09e402e402380a2001c04380231f4602d2021c02518d1008e0118d7b087601da011c051000e021c02184410176008c58540779dde010e0218051000e021c03a8b09008601440038019036d010e0288007011a01dc0358155015a01e42aa825d017e010c63c40bf925200646314079815a03bc056807700be01e405f40ad835e01dc4948087166901de69c806b838e06c40c48035016a01ac05a8077015a1224128804b154a072a0e3c169036302340564189815a01dc0448b0c815b02b403b8c0682f313e46fb4077816a01dc0d8808902f206220d8c077038e06ac028800f015a02d405d8bd7150a05e600b81b080ef02d40e381ab00a2003c1288489009605e403b808903922a0c03581cb8be60e4a0e4c489035601440078e170252398c4fd81870dba1bcc72b806282f302b425381c5015a071c0d58051001e129c02f89fb0dbe1b6c3a5875b1dfe16140518c691c8a090c0bc41c7816a371c008808d010e02b40778b1c838b18645d240ad815a06ce6e380b48313062405a40ad815a005c05d81b2815b02d405681c517e22c320e2c0ad01762f0c0128c14815b02d40568bf10363107c7cf40ad8552129c05680e11d4102b605681b1038700945d541b1815a0aa405d8b950176129c0d840ad815a00444fd86dd0de602d4028800f1cc6045403140ad816a371c0564189883e02ec7ce402380462c62056c0b502d6122402580ad1cc601d4746806304ba070c5d58b45198e06220e1c025038502b60e18087004a02b20e1c087036b02ec58581b380362f820d8c0e117c102d60288007011a06d40d981b100a2001c0438eef016906fe2ac8010836b06cc0da802318a906e67bb8e54836b06d402880070366008c0dbc075174106d60288007036606d40438929036e005c59a41b784a2012c0e4801915862b4a0dac1b30362008c62c41b380a2001c0d980bb00ea2e520d9c1b1017606cc4948bd68367094405d804b17c22a645698bee83630144003801b004a02ec0438b0a835f021c58e4189982a0d643ca8cef193216d40ca4115830e0d6409781148177363405d4185810e05a6028800e829309cc0b78554826f144c09c40bb80a2001c0438051000e023405d843d088205a205dc137029202ec028800700362c742508c311c8a178c22e89af0d5207346704137826e05220b4cde5165104de6f280570176014409b80068293014400380750292006c584414980a2001c03a8de51755050e5848019174104de4d781038d5211dc3c887b880df128403740bb80a2001c043810301762cd2081c051000e02340288007010e379405d84a716522c7407080cb161102ee02880071bca02ec03a8051000e01e404680ef803631a203cc4411cb61d6c36d8c8300f102ee6f280be80d7371c731848900d609c403b8e171c1635c4094801100c602ec077801b132103be59a8b0d1ba20d640c38a1e80d7129c03580d380be028a035c01100d602ee584807980362eaa035c00d094e1862006c4a701c2398c0318b2901760a1c4d88715182a005c6d38f9c800f003c0088007001a01e406980ef048616042288059094e0284247806a81d709f4101406b805208cc2c084510486156401c8fa900d61fc433580eb1f1206e42f18ef30e0a0a6c3b28183037d01ae2c08451048600e411980290fe204340dc8ef300d60a6a077c0d3002201e40078007001a03bc71e8b7e81df03bc12180390eb61b6c6ad8283020617cc09b843b1eca138a09bc1030be603bc3ad87471dfe16141218bc0820703bc02f813681df2ce41ff8b7e81a7003c003800d01a62c1c06dc01b16fd034e2c08b07002e03ba03cc00f000e00345c8403388ba0b2c271402b8bc62a2a006ceef002200ac019848f00f2003421e86f5182a0744006843d00ae090c2478b450dbe1d2c5e08585087213e405cc5251af10036121848f1bf23bac6fe875b03061b6c3a38d5b1dfe0a0c2c280890172003406980250d19034e5a28bd6801b381c0068dbd08de11dc65685e081732d1460340799f46017c0a18188806700e4777803280df148c2e0813880672bf464b843d0942034c59982430bde1aa45d989af1df218e405c402b9dde01bc008803900f215645d580251c7a2e543ae8d8f00362c24121803300c600ac0ee403382de0bec0068f2b1e72071c5cd402b848638f43b287070eb61d1c3ae8d8f004a2e5421e8a83150229f42ac848f02922d7c1f98183038603ac06a84591b7637b4015802d006610d406d8b9b1be2145c78e85670a7219f426540db82b236f4081898f07b60cc2037ceef002201e403b8073094a156424784a701c231a402b8b2908821f0c3ae875b0ebe363c3a386cf086e005c2c28be101b6018c27087ef0992119c2348f1d0bb630540378e0681b71f0c00b8441091e1d6c3a38437086a1d94383875d15ba2b842ac826107e639fc0c181cf0e66363c6f88f1d0ec2159c2de84bb0c5e16ea03ccbb71dde01e464b400d82b209d40064007800e)))) (q (q (ReplayFast.packedGroup 6 0xee04f8009018e001a006c45914b9002600480591f5a003a004c059000e0124010800f04760944006803b0012010201dc0070092008401d805700b2003c11d85c3008610ec038cf6f1b75010e0038049006a0aa4021803b147e1b4c029825d000e01240108059001e08ec0068dbb000a39f474440598092003c11d8f8d000e00840544049800e01c45f88049004231a2024c0590252003c1218071015602fc024803a8157003c0388bf100b20944003800d013e2b8c5f081230266052c05d806280b301c401d800f006a001c0f0848f17e2027c02c8c6880e3003c05685811f5200ec00380ab00e2011c008807b022e0312055c0ab000d03165ca814d176d02fe21d8daa80e300ec01a8007001e078424780598bca16e4131828700a61b5c400877d0d8a0b0424685cf0ba2095c71d82290e11012600382631259002602481ab028a018c137800903b639f2023c147027e2fb2020c047192d00ee007803b000e0d9c0208fad17dd010600e80068077010401d800f0476160422880588093024c0084041800e00ec128802115c600ca01dc007001e0104038804900e200ec63c40bd8b02090c62080ea8077001c6c4807100762ee2024c0bd029a051c09d815117de00440248c26817b2fc4655403b8082003c003803b003a2fba038c041023e003a020c00f000e003412180ad013e31a464c8041175601c421d80bd00c602fc0848ded02ce2f840a58d88817f2eac6348011028a362205ecbab18d2094405e4071808201c45d540bd817a2b8c2b880b517c206440998d88817b2eac2b78c6904a200440048d888083003c119825104860102004cae3024604b40048c148177064405ac24308b204246618e41005a102c17a8948815b001c007809f18d2325c0568bab1b12011e0a88147029a04ec031801117c2011c60a40ad81ea02a600e8be0813f0084003404980c6011e07f8e90800f003c0038605001a011c0568b7e808f001c006845916fe29747a0404180521164024810d0a32128c6b781a51c263bca015c05f014100260548f1306be3cf2003c0090356001a004c047001202d400680da8013027c05a800f0b021134326842d09be13b4234846708c60024007856f08820024006825114e61884357802b008101de22c8076816b02d404f800d16e600340088b0716fe042422c843d168a1b7c3a581b8816b003c2c0844d001200344fe8b06813f003459c80090022003c00684a7016a027c5bf40b584a215bc2c0844d0c9a10b45398d8108ce02763578d82801300345c98009008f003404e8b7f0022024c023409d9f1e003a004c011013a02d421d8441087a0034007848f04a229cc5b98b3916fe2c1c641858104862e7408486df08c6119c661874b005a0be474e8d57001102d604e800d16e624a459c409d801a2dcc04e85e5091e11043de875d0ec61d6c3be8747086a13e425181970b720a1c6ca85d10a261a642ab40718e6e37dc0c184f914c63782021c02101d9008e3198de0801f010c0068b690032010c0078023001a024c58340438042005400f8c59163200744db8bd28047010c0388022815b00340234043804e010a04fc0e1167101c60108043808601c40068b7280e302b4021c071003e3164038804318c6027c5f88f86813f1794247809f002202d4630409f803a05b45e9407180e2008c007800d0032027603d8b0680e3008c0078043001a027403881f117250276006809d00322c0a04ec00d013a24a42208b06813b00345c94043813a010c04f40b584c611c2056c01f18a9010e021809d015a007c1288ba101ce00745e940ad8086027400684a7002a02941288b0914be1d1204ec043001e00340388b69001a057a038c07b1671010e021809d00e22fc404fc01f18b1027604e8071003e318204ec09d00e231a402f800d094e027c055c01d17ad027e0b680a0813b01c400f804300e2316404e8a7700210276128810908a21fec03bc10916f501c6021800f04a200345bf8a7300d7128422e86a9021229e42f78413081217742ec8d650bbd011623385211a9a2e72021c4a7001a017c04f402396d20036011800d008a010c1388d7101123e8c0354045801a008c02182711ae23e6c0354043801a02340b4400d801a10f4022804318d10116006843d004602ec0288045008601c40438011001e398c055809d02c201da04ec073013902ae011800d00a201c4043800f1cc600440218045087a02ec02f809d02c218045a286dd0dc61bcc40080ab0bca02f408a8c808157021c0088e630156090403140ab99021c5460b409d8542180464c8057015a17944b7407780e602ac5d64071801a11047d9804380860032022c04500e6008c0068045010e0044028800f17e2398c21e8bab168a018c2b786dd0de601c408a8c1480e32b8c4d54045801a010c67f80230912012c2f7809c808710ec7748022801b0034253804303660712006c02300d605840068e8d04ba021c008807300e2010c0b48e6300c62ee41f982870bca0462006c1b300e2008c253804500ee004400680a2815b398403140778366010c03a8076808b01440228075001d01c6011806b0a3e012c24480ad094a04e42df85c102c2129c07081b3183e2b8c03840ad8366010c03bc1c301762e52022c143008702b403b80bb008a2f5c5428042808b008c0568e6300c601ac0b08077010e) (q (ReplayFast.packedGroup 6 0x11546a585f108aa017c23480010f763cbc14e4175804a046a0b9c12b1cb102fe23480be819f13ec067813882c7012c2448194822712842f786a90f7205d40be40a982c6044a000c6b108d2119c235849d000202a411a4113890212740894163893a147c0b18d6f02e505d61178d40826b36245f24041890e053c2da8121150a0102030cd4b08d217d435487bb00c204d20b9c481093a013c037851f009e12cc524401f803e04c2087cd970616190c21840679992019a07fcdf1021d03ae07f8c688187030c07540e58a42039207cc04301f104be09980cd802e046a024c12f0199000e001804881bb000c06e416f80062b9a0b4c0030c05059e0018f1882cb000c529415f800632a20aec003153d055e0018af482ab000c57841518006321a0a6c003171d052e0018af6828f000c582414580062d820a1c00316ad04fe0018af8827b000c556413b80061582099c003166104c60018c5e825b000c64e41238006312208dc00317d504660018446821b000c639410980062e2a07ac003194d03c60018aee81df000c64a40ed80062b6a06cc00317d102d60018b46815b000c5e440878006304203ec003184501e60018a9c80ef000c610406b80062e0a031c003193501660018ae8808b000c597404180063172014c00316cd004e0018b7c8023000c5b7400d800629b2003cbb5000702d42538041008a0aa4021800300a22eba001c0b5094e010427980071762000c09180ad001a02d41218041000e03bc084400d816a090c253804109e60114154800704a200342f185e508b22bb465284a108ba2ecc72886a90c7200a2006c011001a124c05a80071b7603b427a8705183a004c3ad4011821a0102006c04b008a001c1288489001a178c2f28aed07263292006cd8d008a018c1f980b5094e010427982a9000e0944576828517ca05040068c1d00f205846b8801104ba0a8404386b912dd003603183950089000e05a84a7008213cc0038bb100d6048c00380ad17ca000c05a810508b201140038aed04a236340768559001230740c38a410a2e04c402c8a1103821bc4652400982de382405385251556067417b8bdc800702d40228007020a116457682510012034428884f10006178c2f28569194a3114250845d00ee2622001c0b5000e00340768459092613d43828c1d0eb6056400180f0801b003405a406b804a0102022c04500420102022c0f5016a02240564041801201aa008c489002100e61058314805301dc05f401382b2000e36d8002802305845cc40098232001c0048011094e02d4021803915da2ec40148f350026036400380b51e4e2ec4008c05f094e02d408c80430142129c00480b50232010c00380390155002605a8bf1000e32840038ca5000e046c05a812d00fa04cc24884a7008606fc00884b10eba1b4c00f89e30082300c022800918a104ce2f28c70825b046c79380b4823703b408d81238022129c05a811f8126010a08dc007194a001c08c855918e22ec43958a10823302d40448007170e007c7c78c5a822f333425f406d894201b2001c0031b5e1dba05ac007016a2caa08ac20f005d044e28f815d02e903361ac8187019a043e36e8dc8816b006c05a410d800e04260128be4820701bc6b780d7890a36d2062c19302ad02de2268d4d085102d605a8007165502d60358015000e11345c38171002e2f92055caed17cd021e37f89f0801300a40d08f810012043c507404984da2e32021c0870092010c05640498086035a022c007003a2f52021c0b708a202ac021819f0092090c2c08bff173a01142318e9d0169012606c80b708a202ac021819f02121fec02482431986160405a80050802066452b8d36815701ec07e8087015602f60568b8c815702dc021819f017a02ac22781090ff6391c0038bf104c603641218cc30b02031401682f90b26184c35f854b03ae04a402986d10db6329466c8bb081b3001c52c40bd816e014405e8049816e05b402440b7816e008406c80870159036604380211719035e0438b8c816f015c02140ad800e2e1a055c5ef008501ae0038c908087021c02180f5008602ac5508007170e001c03d8bb100d603fc652406b95da01aa055c043000e2e1c00380211921010e0438c7500f6010c5c68ca901fe2ed2021c07b094206ec0218aa10d52329c3d780b70155010e394804280ef11dc06b40439a72010c058852b02fe01ec25086a9020602ac05f80a91a6d010e5f5852b0376010c5638076808712f40dd84a1021201ec3548043081e059469b80d9015a06645f180aa8087054c08481ab006a010c643827d0226043413686aa8227074c5c2410d92b224643448560815b0bfc05640ff82261b7466c40698dca01a207ecc7501eb001c63840ef820a1832076c007194103ae2ed80a91a09039e1ab83ae81cb13f43e740458a46011204ec5230139034607e8d6481970d0c76440c7802230fa062c4090826042472040bf931202aa05dc6ef12ee25ec1ba8978815b13c406840ab845e0a742ee40438086321a054c3ed07d21772021cf5700862e2a04fc09f13e626cc51283771455027e1f78a2113e501664ff87008093007c00e8bd0808704f45ab403b863e0632009c029048608cc779400f988a3bca004c04f014e004a003c007002a00ec0078fad000e00740048b0a80831bcc369813b0a2e37c4029824f0235) (ReplayFast.packedGroup 6 0x1e541ab80c500f900ee3b9802d8016007c26d8b908037007c5b48131001631840458d8d1632005c5e9400f8a4619bc09c400b80161dcc00d400b8036163c005801f16fd002e016803b0016041420f801b012a1154002805f0bf6327c3fd8d3b09e2126c068898508ce01042b48237007a066c00786ad1c66154c36081a30639010612180708077007c7a0402d8076002e00f8b0701b6006c02f800b005900ee04b801b8096002c091812d008200ec03e80430266006c0778171019900ee002803b02bd010e096800502be012c2928dd10dba336c0218131011203f477780ef004a046c7b981a701ce0542021c1e11ac602240b44041808211640994041889a006c077403b8a2e061c021400b8076010400f800b008e050c0a980250169011e020803b000a007c0a68499051a16e46f88d66807700ec046804101f900ee154803b0082002c00d81328083023c020801b0015010600f8095160d002e020858f0082011c005804b803e02f2023c11f0265010600f8b7f011e03ba00fc015003e00740998b0b14963eaa016c5ff0059007e002804702be0104023801e80830104049804b008e03d4023801d00a6046c082804f008208ec023828d0b72045c12e826902a2008417d8e911cfa01540434053809e012c24c8047003a02b45fd8105051a3a440a8816704d2361c032404f808e047c02785171512031c6ca8e14809f011c07a804b808e2fc404c4047812e0102021c28d00d20d32020c021003a010c0208a4b17ae01040218a4b17e2025400e8f8b008e04d2020c0eb008101164db811a8083014402f8041000a3264002801d14962fba021c05f00a2010602180a0805b11fc2248aea805711fc2248a9a803300140af828d0031008e002815f051600666ad812c801b00842c78b288013057c58b812c800b00142d68009000a00340b6811a801b003400e80bc801b0014004811f0266002e00c8eef02610026011800b00a20024015400b800a16b4002800d00be00240518005001605bc055806a801700b400580bd092e011402086f500f1011637a815c80832f9c002402d817a001424381571542014a005c00b004716b4002400b800a002c006c13d15462f9c0a2400b80be00240518009094200142278bf100c604240aa80f1021a012c2438d0f02e2010426f84ed01b201dc5f18137004500260048005001a048a004c02d00120014006804500fa002c0964045800a003407a8bf1008900b60048005001a00b4022c015026500b6002800d043a055c0744009800a0024006c47f089217e45754009800a1284022852b001202f4025848700de00340a880dd1b66121c025817b0aaa385c169810f019e02ec6718f94801b0014044805f005a04ba004c009001a194c05c400d800a08745f34009801a013c002821d0012053c03785bf1b0236a405b4009800a0874234800d001202e2029c44f009e053c215806f1b950116002821d00a6018402280f51b1a02f2022c06d008a005c06c406d89420014242851909ce36dc6b7806d0096058c218806f0b7e18e4212862080db14643cb848509ce36dc0bb868f01ad01865f880890211014e002821d00a604240aa8be680a7149402784a1000a1214081402d8292028a002c5ef00090006000802c80770254021402d893a1aa46ac87ba801313fc0ba4005800a01440168009005a29bc000846908ce06ec229800500a2018402f845d0f721eec036809f033a0b2c33c8cd3014e030c4a08e6d082e03242788317069e04a42b4803b04ba014a054c00301f9026601080ee805b03bc0108004801329bc2348467012a1eec22e86790f710016002800900be02640894009800a0024077804301fa04740968b450dbe1d2c2f78ba88013001404680bc800b002405f800501dd002600280090122060a004c00512e203b4019400580be04ac0028009006a05e4004803512f9002602f8009011605e2004c0611b1a1284004802d00fa03d4096813302ae2a84091849708b203fc2da845d01a217bc4c48106805b363402f80d3020a11641218ded0c1a0c045d9845d0d2e0c7429187b88013018429280a702b204943668d8d0266055c08284591b3e002449f8bb2800b04ac02f8005006a05e405e40058256001401680bc813f35e46ae87b8805b018402f817914de000423380a9005a027a054c32303521ee204fc10514de00042f881bb08a6041c27f8d0a805b018402f817914de00042348dbb005a0a743dd403b820a08fc67980f71c81001602f80610152149409584a101f205e42f88a6f08a606ec0be8469000200140618281020e0b8c17286170c3e299401d8697013d041e0828c451c82041c2b440c38a4a029c02784a10456056c7b582f705ca06b4061400594de0004234806100be05e4250852502fa17c47b98dbb000a00b412184a1053a09f46578f670e36030a07cc06101520044245814700d6053c07c85b5024200a2095c5f305520ba409540a99b5a02a40a3406182fe2f8400b80608307299c534803282ff006c030417d833a3b92089ca6f08ce11a4089417994de120c04d412b837600ca030c061165201840958021160d04ae099848314dd008e0958187004505d635485f7094208bc7af406182ea05e40be405380a61b4436d806082fb03bc05fc5f1093a017c4c2845d0d5202fa0bcc175012e03ba0bac175012e))) (q (q (ReplayFast.packedGroup 5 0x103c0e981511b3202a413b89f71262256405980d501e5000e01881970f12128c009800f0a0601d42808081010600b400081ab0006286401e8a2f081e05440548277141500f649c80d5079a009c37c86fb0dd61d3c39f80f3007238a4058836d12ae289c1b783e31459000e0cb87890946004c007850300ea13fc2808081010600b400081ab02761e043a7803916d6000a01cc31b064a00bc4c380e105fa09ec502893313ca00dc08c4003835604ec3bf86f7006202040008003004e0f1c1e6829f1425000e009800f0a0606ac09d87870e8201d40408083005a0c4c06a8937058a0fec1b68003008100c60cb87890026003c281807509fe1404040802d00f606ac14183d50f2600c45b58039061e035401e865b127224dc09d87870e820b141fd836d055a01061408932807b0f543d987b50f061d0409d89351c520fec1b682ad00770a04498403987aa00ec37c86fd0df61eb438587870e7e04ec01c803d1daa081c49c8a2f14660ac406540398f5a2bec1fe824b0666196c5138a2f05be00e41fd8a3b056a167451e40398c9600e201ec9ed024e24aa01dc3d5004d003e01d80e5032e1e24251804d089a144401e80b70a46003c6c1403d8216113407281970f12128c23382351d3a1a94700802f1a9a083c10d85ae802700f403a808300f604cc040850f089a038400a8012807b065c2a886ad0946153c2908e3f0f12013407d8e010202042c01880af030200ba016c083005a3bbc03d8133002a02f201dc083005b020407080ee8003020404180e101de065c04e80010f1236d423387b680032a840cf8985090629c4000801514b500060cf849b0642025c22a807f097200b4000835c805b00f45a74001896a11a4000402988fe008a00ec133000e007403980bc803b0074099800709e60114077401184ce09ac0084005800a062a013c005031d008e0028baa803f00145d2401b800a2e5200cc0051671002e1368028800f001c002c01b001600b4002801918ee008c65540198032126c00c801b003e29ac5e3802700ad00b600c8091003f00b400cc01f003202f2011c0df19b10066002801b001603d40af80190dba336c53f80e301fa03040a8401b803600ec0208123003e02f400580f51cc60544002815f09320a340118e0b1ae2046c03e8359030e019c0b940238076001400d815f051a0104091801f017a002c07a8e6302a2126402f825d04e20a8407e83f30092008c03e86dd0dc605846d38cdb1002046c05183af057e05041ab822112ca3c84701845907be25046f640418076006c00f80bd001603d47318151000a057c244816b011a017407e8cd904ba1b742dc8cdb19de) (ReplayFast.packedGroup 4 0xdc4e18afb0b462774017832d13aa00c41a589cd048a2724140836d074a0042018c1150661009e009800f0a06065c00181ab094601ec0008789005a020c27f80810a020014005865b0f661e0c09d892113b21ed43a087b10ea2038408c803713862bec013802f88260b1c0174027832e06ac19689d50d821b0c352887906da0ea4008c3f707922742005c4a3032e01ec0008789005a020c00984ff0102003c28185010006001403a81ab13be249409d87810f0e1c8c3a7874100722dac19689d70016092c1a589cf00221b0436186a50c7614f434b836d07520fdc1e489d28023168c4f0824504f6272a005c9db138a00dc0708118800b01d40d58333000a04ec3c087ad0e9e002c492803906860cfc5b5824b13cd002e1a28dd31c7219541a383411246189448d891d123e0c14493400592420d1c4ef4003832e1e242518013001e140c03a84ff0a020204041802d000206ac0018333061a0c3c01386f90dfa1eb43a78787027600142078b6b02a2366401c82770152374c4fb4005800a28bc1a38934800b0cfc1a089388007004c007850300ea0204041802d0356000c32d87a90f661ed437b86c70f061d0409d8031000a24d41e68e2907f60db401d80110015001606a8027000a0f1c1ec83d1079a04445188d25145100c603a81ab0826)) (q (ReplayFast.packedGroup 3 0x1c0028a4b0046003c0014005800e003422b8005004a006a002c0070bf60012006c00d003e001c0078019004200ac011400d801e0aa4000809a80170074005800d160d003e3b9800680171dcc099400580522baa001c021003100060018001000a023c00c4005800200140108022800b163c001c007000300040018361055200b403a827a80030004001836104c60e62000c003062e0c84016807b06c20aa4125831f00020a7c041814b02ca00fc02d40038026020c01681970f12000403d84a3035613fc040800f0a06140403a8003000a002c32d87b10f561ecc3da87510e421e0c3a0813b13b2248401380e10232) (ReplayFast.packedGroup 2 0x3002a0014000877301b500162c780008007001400e4001803a005c08d80031bca02f4000801d006a0144004400381de000c00380e080130294003c0010016001c2f982a900160d8400480328017021400140098006016458b81bd027d001e0048002800b000c03f800a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24624 : (runProg 6 (evenMask 217) (s24624,get4 s24624 0) p24624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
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
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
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
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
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
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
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
  intro h2 h8 h21 h38 h47 h52 h54 h72 h85 h99 h108 h111 h116 h118 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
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
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s24624 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z934 u66 66),Z5452,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1635,Z7333,Z1635,Z1635⟩,(R u57 Z2915 57)⟩,⟨⟨(R u72 Z387 72),Z4376,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R Z1147 u118 118),(R (R Z6159 u54 54) u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1933 101),Z7695,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R u108 Z604 108),(R Z4684 u124 124),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1353,(R (R Z6704 u54 54) u118 118),Z1353,Z1353⟩,(R u108 Z2251 108),Z3470⟩,⟨⟨Z723,Z5129,Z723,Z723⟩,⟨Z1510,Z6999,Z1510,Z1510⟩,(R u116 Z2583 116),Z3760⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z4180 u124 124),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z989,Z5596,Z989,Z989⟩,⟨Z1726,Z7371,Z1726,Z1726⟩,(R u121 Z2945 121)⟩,⟨⟨(R u72 Z403 72),Z4456,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R Z1197 u85 85),Z6270,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u111 (R u101 Z1998 101) 111),(R (R (R Z7784 u54 54) u99 99) u118 118),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z666,(R Z4930 u112 112),Z666,Z666⟩,⟨(R u91 Z1384 91),Z6829,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u111 (R u101 Z2313 101) 111),Z3564⟩,⟨⟨(R u111 Z765 111),Z5163,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1530,(R (R Z7092 u54 54) u118 118),Z1530,Z1530⟩,(R u116 Z2685 116),Z3833⟩⟩,⟨⟨⟨Z175,Z4248,Z175,Z175⟩,⟨(R u116 Z1030 116),Z5962,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1825,(R Z7455 u99 99),Z1825,Z1825⟩,(R u121 Z2981 121)⟩,⟨⟨Z497,Z4532,Z497,Z497⟩,⟨(R Z1224 u8 8),(R (R Z6390 u54 54) u118 118),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u121 Z2096 121),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨Z683,Z5074,Z683,Z683⟩,⟨(R u27 Z1401 27),Z6906,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2377 u112 112),Z3619⟩,⟨⟨(R Z801 u8 8),Z5192,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1549,Z7182,Z1549,Z1549⟩,(R u101 Z2740 101),Z3879⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z4316,(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨(R u21 Z1097 21),Z6034,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7554 u54 54) u118 118),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u91 Z550 91),Z4604,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6559 u54 54) u118 118),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2147 108),Z3386⟩,⟨⟨Z706,Z5101,Z706,Z706⟩,⟨(R Z1494 u85 85),Z6938,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3692⟩,⟨⟨Z883,(R Z5300 u124 124),Z883,Z883⟩,⟨(R u91 Z1586 91),(R (R Z7254 u54 54) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2858,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4152,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z945 27),Z5479,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1642 128),Z7343,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u72 Z391 72),(R Z4396 u112 112),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1154,Z6178,Z1154,Z1154⟩,⟨(R u101 Z1940 101),(R (R Z7720 u54 54) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R u108 Z609 108),(R Z4700 u124 124),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1357,(R (R Z6745 u54 54) u118 118),Z1357,Z1357⟩,(R (R (R u108 Z2270 108) u112 112) u124 124),Z3508⟩,⟨⟨Z727,(R Z5135 u124 124),Z727,Z727⟩,⟨Z1515,(R Z7007 u99 99),Z1515,Z1515⟩,Z2613,Z3775⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4196,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1012 u52 52),(R Z5656 u112 112),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1759,(R (R Z7408 u54 54) u118 118),Z1759,Z1759⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z441 65),Z4476,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1201,Z6312,Z1201,Z1201⟩,⟨Z2016,(R (R Z7815 u54 54) u118 118),Z2016,Z2016⟩,(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨Z671,Z4937,Z671,Z671⟩,⟨(R u91 Z1389 91),(R (R Z6845 u54 54) u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u101 Z2322 101),Z3572⟩,⟨⟨Z771,(R Z5174 u112 112),Z771,Z771⟩,⟨Z1536,(R (R Z7125 u54 54) u118 118),Z1536,Z1536⟩,(R (R u116 Z2694 116) u124 124),Z3858⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4264,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u116 Z1035 116),Z5986,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z1855 108),(R (R Z7465 u54 54) u118 118),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z506 u66 66),Z4548,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u72 Z1233 72),(R (R Z6484 u54 54) u118 118),(R u72 Z1233 72),(R u72 Z1233 72)⟩,Z2117,Z3339⟩,⟨⟨Z687,Z5082,Z687,Z687⟩,⟨(R u91 Z1421 91),Z6911,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2381 u112 112),Z3644⟩,⟨⟨(R u72 Z808 72),(R Z5215 u112 112),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1554 27),Z7194,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2815,Z3883⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4328,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u21 Z1103 21),Z6064,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1892 101),(R (R Z7649 u54 54) u118 118),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z560,Z4620,Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6572 u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2155 108),Z3433⟩,⟨⟨Z711,Z5106,Z711,Z711⟩,⟨(R Z1498 u85 85),(R (R Z6956 u54 54) u118 118),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u121 Z2516 121),Z3708⟩,⟨⟨Z898,(R Z5383 u112 112),Z898,Z898⟩,⟨(R u91 Z1596 91),Z7266,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R (R Z2881 u52 52) u54 54) u64 64),(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4162 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z970 91),Z5521,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1650 128),Z7354,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u72 Z395 72),Z4416,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1180,Z6202,Z1180,Z1180⟩,⟨(R u37 Z1961 37),(R (R (R Z7738 u54 54) u99 99) u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u128 Z3196 128)⟩,⟨⟨Z618,Z4716,Z618,Z618⟩,⟨(R u27 Z1371 27),Z6785,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R (R (R u108 Z2275 108) u112 112) u124 124),Z3517⟩,⟨⟨Z753,(R Z5141 u112 112),Z753,Z753⟩,⟨Z1520,(R (R Z7024 u54 54) u118 118),Z1520,Z1520⟩,(R u116 Z2627 116),Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4212,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,(R Z5737 u112 112),Z1018,Z1018⟩,⟨(R Z1763 u66 66),(R Z7435 u99 99),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u57 Z2953 57)⟩,⟨⟨Z459,Z4500,Z459,Z459⟩,⟨Z1206,(R (R Z6338 u54 54) u118 118),Z1206,Z1206⟩,(R (R Z2035 u8 8) u38 38),(R u111 Z3257 111)⟩,⟨⟨Z675,(R Z4959 u112 112),Z675,Z675⟩,⟨(R u91 Z1393 91),(R (R Z6860 u54 54) u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2342,Z3598⟩,⟨⟨Z784,(R Z5180 u124 124),Z784,Z784⟩,⟨Z1540,(R (R (R Z7142 u54 54) u99 99) u118 118),Z1540,Z1540⟩,(R (R u116 Z2698 116) u124 124),Z3862⟩⟩,⟨⟨⟨Z247,Z4280,Z247,Z247⟩,⟨(R u21 Z1057 21),(R Z5996 u99 99),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u116 Z1860 116),(R Z7503 u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z511 u66 66),Z4568,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u72 Z1239 72),(R (R Z6522 u54 54) u118 118),(R u72 Z1239 72),(R u72 Z1239 72)⟩,Z2137,Z3372⟩,⟨⟨Z691,Z5088,Z691,Z691⟩,⟨(R u91 Z1426 91),Z6921,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R u111 Z2431 111) u112 112),Z3656⟩,⟨⟨Z815,(R Z5251 u112 112),Z815,Z815⟩,⟨(R u27 Z1565 27),Z7207,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2830,Z4052⟩⟩,⟨⟨⟨Z352,Z4348,Z352,Z352⟩,⟨Z1133,(R (R Z6090 u54 54) u118 118),Z1133,Z1133⟩,⟨(R u101 Z1897 101),(R (R (R Z7657 u54 54) u99 99) u118 118),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z587 u44 44),(R Z4652 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1330,Z6608,Z1330,Z1330⟩,(R u108 Z2159 108),Z3441⟩,⟨⟨Z715,(R Z5112 u124 124),Z715,Z715⟩,⟨Z1502,Z6976,Z1502,Z1502⟩,Z2541,Z3724⟩,⟨⟨Z918,Z5420,Z918,Z918⟩,⟨Z1608,Z7296,Z1608,Z1608⟩,(R u116 Z2891 116),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4172,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u91 Z979 91),(R (R Z5569 u112 112) u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7362 u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u72 Z399 72),Z4436,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1193,(R (R Z6224 u54 54) u118 118),Z1193,Z1193⟩,⟨(R u37 Z1974 37),(R (R Z7766 u54 54) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3211⟩,⟨⟨(R Z642 u5 5),Z4906,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1379 91),(R (R Z6803 u54 54) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u111 (R u101 Z2304 101) 111),Z3540⟩,⟨⟨(R u111 Z760 111),(R Z5158 u112 112),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1526,(R Z7059 u99 99),Z1526,Z1526⟩,(R u116 Z2677 116),Z3824⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),Z4232,(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨Z1026,(R Z5841 u112 112),Z1026,Z1026⟩,⟨(R (R Z1791 u3 3) u33 33),Z7447,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R u121 Z2977 121)⟩,⟨⟨Z478,Z4512,Z478,Z478⟩,⟨Z1214,(R Z6366 u99 99),Z1214,Z1214⟩,(R Z2058 u112 112),(R u128 Z3305 128)⟩,⟨⟨Z679,(R (R Z5039 u112 112) u124 124),Z679,Z679⟩,⟨(R u27 Z1397 27),(R (R Z6898 u54 54) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2353 u38 38),Z3614⟩,⟨⟨Z793,(R Z5187 u124 124),Z793,Z793⟩,⟨Z1544,(R (R Z7170 u54 54) u118 118),Z1544,Z1544⟩,(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4300,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z6017 u54 54) u118 118),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z7528 u54 54) u118 118),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u27 Z531 27),Z4584,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u72 Z1246 72),Z6538,(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R Z2141 u44 44),Z3380⟩,⟨⟨Z702,(R Z5095 u112 112),Z702,Z702⟩,⟨(R u21 Z1455 21),Z6926,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2450,Z3670⟩,⟨⟨(R u65 Z859 65),(R Z5270 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),(R Z7239 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2853,Z4072⟩⟩,⟨⟨⟨(R u72 Z383 72),Z4362,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1143 u85 85) u118 118),Z6114,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u101 Z1902 101),(R (R Z7685 u54 54) u118 118),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3155⟩,⟨⟨(R u108 Z595 108),(R Z4668 u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1347,Z6624,Z1347,Z1347⟩,Z2170,Z3463⟩,⟨⟨Z719,Z5116,Z719,Z719⟩,⟨Z1506,Z6986,Z1506,Z1506⟩,(R u116 Z2570 116),Z3747⟩,⟨⟨Z927,Z5441,Z927,Z927⟩,⟨(R Z1630 u64 64),Z7301,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2895,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z935 u66 66),Z5462,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u128 Z1636 128),(R Z7334 u99 99),(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u72 Z388 72),Z4380,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1148,(R (R Z6160 u54 54) u118 118),Z1148,Z1148⟩,⟨(R u101 Z1935 101),(R Z7699 u99 99),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z605,Z4688,Z605,Z605⟩,⟨Z1354,Z6713,Z1354,Z1354⟩,(R u108 Z2253 108),Z3472⟩,⟨⟨Z724,(R Z5131 u112 112),Z724,Z724⟩,⟨Z1511,(R Z7001 u99 99),Z1511,Z1511⟩,(R Z2592 u118 118),Z3762⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4182,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z995,Z5602,Z995,Z995⟩,⟨(R u2 Z1732 2),(R (R Z7374 u54 54) u118 118),(R u2 Z1732 2),(R u2 Z1732 2)⟩,Z2946⟩,⟨⟨(R u72 Z404 72),(R Z4460 u124 124),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R Z1198 u85 85),(R (R Z6282 u54 54) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u111 (R u101 Z1999 101) 111),(R Z7785 u99 99),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u128 Z3239 128)⟩,⟨⟨Z668,Z4931,Z668,Z668⟩,⟨(R u91 Z1385 91),Z6833,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u111 (R u101 Z2316 101) 111),Z3566⟩,⟨⟨(R u111 Z766 111),Z5164,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1532,Z7108,Z1532,Z1532⟩,(R u116 Z2686 116),Z3835⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4252,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u116 Z1031 116),Z5966,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1831,(R (R (R Z7458 u54 54) u99 99) u118 118),Z1831,Z1831⟩,(R u121 Z2982 121)⟩,⟨⟨Z498,Z4536,Z498,Z498⟩,⟨(R Z1225 u8 8),(R (R Z6392 u54 54) u118 118),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u121 Z2100 121),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z684,Z5076,Z684,Z684⟩,⟨(R u27 Z1402 27),Z6907,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2378 u112 112),Z3620⟩,⟨⟨(R Z803 u8 8),(R Z5201 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1551,(R (R Z7185 u54 54) u118 118),Z1551,Z1551⟩,Z2806,Z3880⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z4320,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u21 Z1098 21),Z6046,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1889 101),(R (R Z7564 u54 54) u118 118),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z554 91),Z4608,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6560 u54 54) u118 118),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2150,Z3388⟩,⟨⟨Z707,Z5103,Z707,Z707⟩,⟨(R Z1495 u85 85),Z6940,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R (R Z2461 u44 44) u64 64),Z3694⟩,⟨⟨Z894,Z5313,Z894,Z894⟩,⟨(R u91 Z1590 91),(R Z7257 u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2859,(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4154,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z954 27),(R (R Z5491 u112 112) u124 124),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1644,(R Z7344 u99 99),Z1644,Z1644⟩,(R u57 Z2926 57)⟩,⟨⟨(R u72 Z392 72),Z4400,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1158,Z6190,Z1158,Z1158⟩,⟨(R Z1957 u118 118),(R (R Z7730 u54 54) u118 118),(R Z1957 u118 118),(R Z1957 u118 118)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u108 Z610 108),Z4704,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1358,(R (R Z6761 u54 54) u118 118),Z1358,Z1358⟩,(R (R (R u108 Z2272 108) u112 112) u124 124),Z3510⟩,⟨⟨(R Z746 u47 47),Z5136,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1516,Z7010,Z1516,Z1516⟩,(R Z2616 u52 52),Z3776⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4200,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1013 u52 52),Z5661,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1760 u66 66),(R Z7425 u99 99),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z443 65),Z4480,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1202,Z6318,Z1202,Z1202⟩,⟨Z2028,(R (R Z7840 u54 54) u118 118),Z2028,Z2028⟩,(R u128 Z3246 128)⟩,⟨⟨Z672,(R Z4945 u112 112),Z672,Z672⟩,⟨(R u91 Z1390 91),(R (R (R Z6853 u54 54) u99 99) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2329,Z3575⟩,⟨⟨Z777,(R (R Z5175 u112 112) u124 124),Z777,Z777⟩,⟨Z1537,(R (R Z7134 u54 54) u118 118),Z1537,Z1537⟩,(R (R u116 Z2695 116) u124 124),Z3859⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4268,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1036,Z5990,Z1036,Z1036⟩,⟨(R u116 Z1856 116),(R (R Z7476 u54 54) u118 118),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z507 u66 66),Z4552,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u72 Z1235 72),Z6485,(R u72 Z1235 72),(R u72 Z1235 72)⟩,Z2122,Z3341⟩,⟨⟨Z688,(R Z5085 u124 124),Z688,Z688⟩,⟨(R u91 Z1422 91),(R (R Z6914 u54 54) u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u111 Z2427 111),Z3645⟩,⟨⟨Z809,(R Z5219 u124 124),Z809,Z809⟩,⟨(R u27 Z1558 27),Z7196,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2824,Z3884⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4332,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1106,(R Z6066 u99 99),Z1106,Z1106⟩,⟨(R u101 Z1893 101),Z7650,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z565,(R Z4624 u112 112),Z565,Z565⟩,⟨Z1307,(R (R (R Z6590 u54 54) u99 99) u118 118),Z1307,Z1307⟩,(R u108 Z2156 108),Z3434⟩,⟨⟨Z712,(R Z5108 u112 112),Z712,Z712⟩,⟨(R Z1499 u85 85),Z6971,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u121 Z2523 121),Z3718⟩,⟨⟨Z901,Z5388,Z901,Z901⟩,⟨(R u91 Z1597 91),(R (R Z7269 u54 54) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2884 u52 52) u64 64),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4164 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z971 91),(R Z5539 u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1651 128),Z7356,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u72 Z396 72),Z4424,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1181,Z6204,Z1181,Z1181⟩,⟨(R u37 Z1962 37),Z7742,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 Z3197 128)⟩,⟨⟨Z621,(R Z4724 u124 124),Z621,Z621⟩,⟨(R u27 Z1372 27),(R (R Z6790 u54 54) u118 118),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2276,Z3519⟩,⟨⟨(R u111 Z754 111),Z5146,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1522,(R (R Z7034 u54 54) u118 118),Z1522,Z1522⟩,(R Z2646 u99 99),Z3791⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4216,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u116 Z1019 116),(R (R Z5771 u112 112) u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1773,Z7438,Z1773,Z1773⟩,(R u57 Z2954 57)⟩,⟨⟨Z471,(R Z4504 u124 124),Z471,Z471⟩,⟨Z1208,(R (R Z6340 u54 54) u118 118),Z1208,Z1208⟩,(R (R Z2037 u8 8) u38 38),(R u128 Z3292 128)⟩,⟨⟨Z676,(R Z4963 u124 124),Z676,Z676⟩,⟨Z1394,(R (R Z6871 u54 54) u118 118),Z1394,Z1394⟩,Z2345,Z3599⟩,⟨⟨Z787,Z5181,Z787,Z787⟩,⟨Z1541,(R Z7143 u99 99),Z1541,Z1541⟩,(R (R u116 Z2699 116) u124 124),Z3863⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4288 u112 112),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5998,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7504,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨(R u72 Z1241 72),(R (R Z6524 u54 54) u118 118),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R Z2138 u44 44),Z3373⟩,⟨⟨Z698,Z5090,Z698,Z698⟩,⟨(R u91 Z1428 91),Z6922,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R u111 Z2432 111) u112 112),Z3661⟩,⟨⟨(R u72 Z817 72),(R Z5255 u124 124),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u27 Z1566 27),(R (R Z7212 u54 54) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2839,Z4056⟩⟩,⟨⟨⟨(R u72 Z380 72),Z4352,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1135,(R (R Z6092 u54 54) u118 118),Z1135,Z1135⟩,⟨(R u101 Z1898 101),Z7661,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z588 u44 44),(R Z4656 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1331,(R (R Z6618 u54 54) u118 118),Z1331,Z1331⟩,Z2161,Z3443⟩,⟨⟨Z716,Z5113,Z716,Z716⟩,⟨Z1503,(R (R Z6979 u54 54) u118 118),Z1503,Z1503⟩,(R (R Z2562 u52 52) u54 54),Z3742⟩,⟨⟨Z920,Z5431,Z920,Z920⟩,⟨Z1620,Z7297,Z1620,Z1620⟩,(R u116 Z2892 116),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4174,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u91 Z980 91),(R Z5570 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7364 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u72 Z400 72),(R Z4444 u112 112),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1194,Z6238,Z1194,Z1194⟩,⟨(R u111 (R u101 Z1986 101) 111),(R Z7770 u99 99),(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4921,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u91 Z1380 91),(R Z6820 u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2307 101),Z3545⟩,⟨⟨Z761,Z5159,Z761,Z761⟩,⟨Z1527,(R (R Z7065 u54 54) u118 118),Z1527,Z1527⟩,(R u116 Z2679 116),Z3828⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4236,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1027,(R (R Z5844 u112 112) u124 124),Z1027,Z1027⟩,⟨Z1818,(R (R Z7450 u54 54) u118 118),Z1818,Z1818⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z482 u9 9),Z4516,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1216,Z6370,Z1216,Z1216⟩,(R u57 Z2067 57),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨Z680,Z5059,Z680,Z680⟩,⟨(R u27 Z1398 27),Z6901,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2355 u38 38),Z3615⟩,⟨⟨Z796,Z5189,Z796,Z796⟩,⟨Z1545,Z7173,Z1545,Z1545⟩,(R u37 (R u21 Z2719 21) 37),Z3874⟩⟩,⟨⟨⟨Z293,(R Z4304 u124 124),Z293,Z293⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z6018 u54 54) u118 118),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u37 Z1879 37),(R (R (R Z7536 u54 54) u99 99) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z541 91),Z4588,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u72 Z1247 72),Z6540,(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R Z2143 u44 44),Z3382⟩,⟨⟨Z703,Z5096,Z703,Z703⟩,⟨Z1470,(R (R Z6929 u54 54) u118 118),Z1470,Z1470⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3689⟩,⟨⟨(R u65 Z866 65),(R Z5274 u124 124),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z7242,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2855,Z4076⟩⟩,⟨⟨⟨(R u72 Z384 72),Z4364,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R Z1144 u85 85) u118 118),Z6138,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u101 Z1903 101),(R Z7688 u99 99),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3158⟩,⟨⟨(R u108 Z598 108),(R Z4672 u112 112),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1350,(R (R Z6662 u54 54) u118 118),Z1350,Z1350⟩,(R (R Z2193 u44 44) u47 47),Z3465⟩,⟨⟨Z720,Z5125,Z720,Z720⟩,⟨Z1507,(R (R Z6989 u54 54) u118 118),Z1507,Z1507⟩,(R u116 Z2571 116),Z3749⟩,⟨⟨(R Z930 u66 66),Z5443,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1631 u64 64),(R (R Z7304 u54 54) u118 118),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u128 (R u116 Z2902 116) 128),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R Z5470 u124 124),Z936,Z936⟩,⟨Z1640,Z7337,Z1640,Z1640⟩,(R u57 Z2917 57)⟩,⟨⟨(R u72 Z389 72),Z4384,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u21 Z1151 21),Z6170,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1936 101),(R (R (R Z7702 u54 54) u99 99) u118 118),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u108 Z606 108),Z4692,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1355,Z6723,Z1355,Z1355⟩,(R u108 Z2258 108),Z3473⟩,⟨⟨Z725,Z5132,Z725,Z725⟩,⟨Z1512,(R Z7003 u99 99),Z1512,Z1512⟩,Z2594,Z3763⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4184,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1001,Z5606,Z1001,Z1001⟩,⟨(R (R Z1733 u33 33) u38 38),(R (R Z7385 u54 54) u118 118),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u72 Z405 72),Z4464,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1199,(R (R Z6284 u54 54) u118 118),Z1199,Z1199⟩,⟨(R u101 Z2000 101),(R (R (R Z7794 u54 54) u99 99) u118 118),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨Z669,(R Z4934 u124 124),Z669,Z669⟩,⟨(R u91 Z1387 91),(R (R Z6836 u54 54) u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u111 (R u101 Z2317 101) 111),Z3568⟩,⟨⟨(R u111 Z768 111),(R Z5169 u124 124),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1534,(R (R Z7115 u54 54) u118 118),Z1534,Z1534⟩,(R u116 Z2689 116),Z3840⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4256,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u116 Z1033 116),Z5970,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7459 u99 99),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R Z2998 u124 124)⟩,⟨⟨Z501,Z4540,Z501,Z501⟩,⟨(R Z1227 u8 8),Z6454,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u121 Z2106 121),Z3326⟩,⟨⟨Z685,Z5079,Z685,Z685⟩,⟨(R u27 Z1403 27),(R Z6908 u99 99),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2379 u112 112),Z3633⟩,⟨⟨(R u72 Z805 72),(R Z5205 u124 124),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1552,Z7192,Z1552,Z1552⟩,Z2811,Z3881⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z4322,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u21 Z1100 21),Z6058,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1890 101),Z7637,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z557 91),(R Z4612 u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6564,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2152,Z3390⟩,⟨⟨Z709,Z5104,Z709,Z709⟩,⟨Z1496,(R (R Z6943 u54 54) u118 118),Z1496,Z1496⟩,(R u57 Z2490 57),Z3696⟩,⟨⟨(R u2 Z895 2),(R Z5324 u124 124),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u91 Z1591 91),(R (R (R Z7262 u54 54) u99 99) u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2869,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),(R Z5492 u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1647 128),Z7347,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u72 Z393 72),Z4408,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u21 Z1164 21),Z6196,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1958,(R Z7733 u99 99),Z1958,Z1958⟩,(R u128 Z3188 128)⟩,⟨⟨(R u108 Z611 108),(R Z4710 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1363 27),(R (R Z6776 u54 54) u118 118),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R (R u108 Z2273 108) u124 124),Z3512⟩,⟨⟨(R Z748 u47 47),Z5137,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1518,(R (R Z7013 u54 54) u118 118),Z1518,Z1518⟩,(R Z2618 u52 52),Z3780⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4204,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1014 u52 52),(R (R Z5690 u112 112) u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1761 u66 66),(R (R Z7431 u54 54) u118 118),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z450 65),(R Z4488 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1203,Z6320,Z1203,Z1203⟩,(R (R Z2033 u8 8) u38 38),(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨Z673,Z4952,Z673,Z673⟩,⟨(R u91 Z1391 91),(R Z6854 u99 99),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2332,Z3579⟩,⟨⟨Z780,(R Z5176 u112 112),Z780,Z780⟩,⟨Z1538,Z7135,Z1538,Z1538⟩,(R u116 Z2696 116),Z3860⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4272,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1044 21),Z5992,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z7486 u54 54) u118 118),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z509 u66 66),Z4556,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u72 Z1237 72),Z6488,(R u72 Z1237 72),(R u72 Z1237 72)⟩,Z2134,Z3351⟩,⟨⟨Z689,Z5086,Z689,Z689⟩,⟨(R u91 Z1423 91),Z6917,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R u111 Z2429 111) u112 112),Z3651⟩,⟨⟨(R u72 Z811 72),(R Z5240 u112 112),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1559 27),(R (R Z7199 u54 54) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2825,Z3885⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4336,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1109,Z6072,Z1109,Z1109⟩,⟨(R u101 Z1894 101),(R Z7652 u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z576,(R Z4640 u124 124),Z576,Z576⟩,⟨Z1324,(R (R (R Z6592 u54 54) u99 99) u118 118),Z1324,Z1324⟩,(R u108 Z2157 108),Z3437⟩,⟨⟨Z713,Z5109,Z713,Z713⟩,⟨Z1500,Z6972,Z1500,Z1500⟩,(R u121 Z2529 121),Z3719⟩,⟨⟨Z911,(R (R Z5400 u112 112) u124 124),Z911,Z911⟩,⟨(R u91 Z1598 91),(R (R Z7280 u54 54) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R (R Z2885 u52 52) u54 54) u64 64),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4168,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u91 Z973 91),(R Z5552 u112 112),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1652 128),(R (R Z7359 u54 54) u118 118),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u72 Z397 72),Z4428,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1183,Z6210,Z1183,Z1183⟩,⟨(R u37 Z1970 37),(R (R Z7745 u54 54) u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z3200 128)⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z4728 u124 124),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u27 Z1377 27),Z6791,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u37 Z2284 37),Z3524⟩,⟨⟨(R u111 Z757 111),(R Z5154 u124 124),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1524,(R (R Z7050 u54 54) u118 118),Z1524,Z1524⟩,(R u116 Z2674 116),Z3792⟩⟩,⟨⟨⟨Z141,Z4220,Z141,Z141⟩,⟨(R u116 Z1022 116),(R Z5796 u112 112),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7441 u54 54) u118 118),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u57 Z2955 57)⟩,⟨⟨Z472,Z4506,Z472,Z472⟩,⟨Z1210,Z6362,Z1210,Z1210⟩,(R u72 Z2053 72),(R u128 Z3294 128)⟩,⟨⟨Z677,(R Z5005 u112 112),Z677,Z677⟩,⟨(R u27 Z1395 27),(R (R Z6881 u54 54) u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2348,Z3603⟩,⟨⟨Z789,Z5182,Z789,Z789⟩,⟨Z1542,(R (R Z7149 u54 54) u118 118),Z1542,Z1542⟩,Z2700,Z3864⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4292,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z6000,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u108 Z1862 108),(R (R Z7509 u54 54) u118 118),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u27 Z518 27),Z4576,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u72 Z1243 72),(R Z6534 u99 99),(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R Z2139 u44 44),Z3376⟩,⟨⟨Z699,Z5092,Z699,Z699⟩,⟨(R Z1446 u124 124),(R Z6923 u99 99),(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R (R u111 Z2433 111) u112 112),Z3663⟩,⟨⟨(R u72 Z820 72),(R Z5261 u112 112),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u27 Z1570 27),(R Z7229 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2841,Z4064⟩⟩,⟨⟨⟨(R u72 Z381 72),Z4356,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1138,Z6094,Z1138,Z1138⟩,⟨(R u101 Z1899 101),(R (R Z7664 u54 54) u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z590 u44 44),(R Z4660 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1344,(R (R Z6620 u54 54) u118 118),Z1344,Z1344⟩,Z2162,Z3446⟩,⟨⟨Z717,Z5114,Z717,Z717⟩,⟨Z1504,Z6982,Z1504,Z1504⟩,(R (R Z2563 u52 52) u54 54),Z3743⟩,⟨⟨Z922,Z5432,Z922,Z922⟩,⟨(R Z1628 u64 64),(R Z7298 u99 99),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u128 Z2893 128),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4176,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u91 Z982 91),Z5587,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z7367 u54 54) u99 99) u118 118),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u72 Z401 72),Z4448,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R Z1195 u85 85),Z6262,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1987 101),(R (R (R Z7773 u54 54) u99 99) u118 118),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R Z3233 u64 64)⟩,⟨⟨Z647,Z4924,Z647,Z647⟩,⟨(R u91 Z1381 91),(R (R Z6826 u54 54) u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2310 101),Z3546⟩,⟨⟨(R u111 Z763 111),Z5161,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1528,(R Z7073 u99 99),Z1528,Z1528⟩,(R u116 Z2680 116),Z3829⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4240,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u116 Z1028 116),(R (R Z5847 u112 112) u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1819,Z7451,Z1819,Z1819⟩,(R u121 Z2979 121)⟩,⟨⟨Z488,Z4520,Z488,Z488⟩,⟨Z1219,Z6372,Z1219,Z1219⟩,(R u57 Z2076 57),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z681,(R Z5070 u124 124),Z681,Z681⟩,⟨(R u27 Z1399 27),Z6902,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2374,Z3616⟩,⟨⟨(R Z798 u8 8),(R Z5190 u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1546,Z7177,Z1546,Z1546⟩,(R u37 (R u21 Z2720 21) 37),Z3875⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4308,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1095,(R (R Z6019 u54 54) u118 118),Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z7540,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3105⟩,⟨⟨(R u91 Z544 91),(R Z4596 u112 112),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1249,(R (R Z6557 u54 54) u118 118),Z1249,Z1249⟩,(R u108 Z2144 108),Z3384⟩,⟨⟨Z704,(R Z5099 u124 124),Z704,Z704⟩,⟨Z1476,Z6935,Z1476,Z1476⟩,(R (R Z2457 u44 44) u47 47),Z3690⟩,⟨⟨(R u65 Z872 65),(R Z5292 u112 112),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1584 91),(R (R Z7245 u54 54) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2856,Z4080⟩⟩,⟨⟨⟨(R u72 Z385 72),Z4368,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R Z6157 u54 54) u118 118),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1904 101),Z7691,(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z3168⟩,⟨⟨(R u108 Z600 108),Z4676,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1351,(R (R Z6664 u54 54) u118 118),Z1351,Z1351⟩,(R u111 (R u108 Z2197 108) 111),Z3467⟩,⟨⟨Z721,Z5127,Z721,Z721⟩,⟨Z1508,Z6993,Z1508,Z1508⟩,(R u116 Z2581 116),Z3756⟩,⟨⟨(R Z932 u66 66),(R Z5447 u112 112),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1632 u64 64),(R (R Z7317 u54 54) u118 118),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u128 (R u116 Z2903 116) 128),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4150,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),(R Z5474 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1641 128),(R (R Z7340 u54 54) u118 118),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u72 Z390 72),Z4388,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u21 Z1152 21),Z6174,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1938 101),(R (R Z7709 u54 54) u118 118),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R u108 Z607 108),Z4696,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1356,(R (R Z6728 u54 54) u118 118),Z1356,Z1356⟩,(R u108 Z2264 108),Z3475⟩,⟨⟨Z726,Z5134,Z726,Z726⟩,⟨Z1513,(R (R (R Z7006 u54 54) u99 99) u118 118),Z1513,Z1513⟩,Z2606,Z3764⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4188,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1011 u52 52),(R (R Z5635 u112 112) u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1755,(R (R Z7395 u54 54) u118 118),Z1755,Z1755⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z437 65),Z4472,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1200 u85 85),Z6294,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2011,(R (R Z7805 u54 54) u118 118),Z2011,Z2011⟩,(R u128 Z3241 128)⟩,⟨⟨Z670,Z4935,Z670,Z670⟩,⟨(R u91 Z1388 91),Z6842,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2320 101),Z3570⟩,⟨⟨(R u111 Z770 111),(R Z5172 u112 112),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1535,Z7118,Z1535,Z1535⟩,(R u116 Z2692 116),Z3854⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4260,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u116 Z1034 116),Z5974,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7462,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z504,(R Z4544 u124 124),Z504,Z504⟩,⟨Z1232,(R (R Z6482 u54 54) u118 118),Z1232,Z1232⟩,Z2112,Z3337⟩,⟨⟨Z686,(R Z5081 u112 112),Z686,Z686⟩,⟨(R u27 Z1404 27),Z6909,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2380,Z3642⟩,⟨⟨Z806,Z5208,Z806,Z806⟩,⟨Z1553,(R Z7193 u99 99),Z1553,Z1553⟩,Z2813,Z3882⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4324,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1101 21),Z6062,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1891 101),(R (R Z7640 u54 54) u118 118),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z558 91),Z4616,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6570 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2154 108),Z3413⟩,⟨⟨Z710,Z5105,Z710,Z710⟩,⟨(R Z1497 u85 85),Z6951,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u57 Z2499 57),Z3707⟩,⟨⟨Z896,(R Z5370 u124 124),Z896,Z896⟩,⟨(R u91 Z1592 91),(R Z7263 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R (R Z2880 u52 52) u54 54) u64 64),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4160,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),Z5510,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1648 128),(R (R Z7350 u54 54) u118 118),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u72 Z394 72),(R Z4412 u124 124),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1173,(R Z6200 u99 99),Z1173,Z1173⟩,⟨(R u37 Z1959 37),(R Z7735 u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3194⟩,⟨⟨Z612,(R Z4712 u124 124),Z612,Z612⟩,⟨(R u27 Z1365 27),(R Z6784 u99 99),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R (R (R u108 Z2274 108) u112 112) u124 124),Z3515⟩,⟨⟨(R Z749 u47 47),Z5138,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1519,Z7014,Z1519,Z1519⟩,(R u116 Z2621 116),Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4208,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1016,(R (R Z5735 u112 112) u124 124),Z1016,Z1016⟩,⟨(R Z1762 u66 66),Z7434,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u57 Z2952 57)⟩,⟨⟨Z455,Z4492,Z455,Z455⟩,⟨Z1205,Z6326,Z1205,Z1205⟩,(R (R Z2034 u8 8) u38 38),(R u111 Z3251 111)⟩,⟨⟨Z674,Z4954,Z674,Z674⟩,⟨(R u91 Z1392 91),Z6857,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2341,Z3589⟩,⟨⟨Z781,(R Z5177 u112 112),Z781,Z781⟩,⟨Z1539,(R Z7137 u99 99),Z1539,Z1539⟩,(R (R u116 Z2697 116) u124 124),Z3861⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4276,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1051 21),(R Z5994 u99 99),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u108 Z1859 108),Z7502,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z510 u66 66),(R Z4564 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1238,Z6496,Z1238,Z1238⟩,Z2135,Z3353⟩,⟨⟨Z690,Z5087,Z690,Z690⟩,⟨(R u91 Z1425 91),Z6920,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R u111 Z2430 111) u112 112),Z3654⟩,⟨⟨(R u72 Z814 72),(R Z5244 u124 124),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u27 Z1560 27),Z7200,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2829,Z4050⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z4344 u112 112),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1132,Z6078,Z1132,Z1132⟩,⟨(R u101 Z1895 101),(R Z7654 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z582,Z4644,Z582,Z582⟩,⟨Z1329,Z6606,Z1329,Z1329⟩,(R u108 Z2158 108),Z3439⟩,⟨⟨Z714,Z5111,Z714,Z714⟩,⟨Z1501,Z6974,Z1501,Z1501⟩,Z2537,Z3722⟩,⟨⟨Z914,(R Z5401 u112 112),Z914,Z914⟩,⟨Z1606,(R (R Z7290 u54 54) u118 118),Z1606,Z1606⟩,(R u128 (R u116 Z2890 116) 128),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4170,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u91 Z977 91),Z5557,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,Z7360,Z1653,Z1653⟩,(R u121 Z2934 121)⟩,⟨⟨(R u72 Z398 72),Z4432,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1184,(R (R Z6222 u54 54) u118 118),Z1184,Z1184⟩,⟨(R u37 Z1971 37),(R (R Z7756 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3209 u118 118)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4732,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u91 Z1378 91),Z6800,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u37 Z2285 37),Z3525⟩,⟨⟨(R u111 Z759 111),Z5156,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1525,Z7058,Z1525,Z1525⟩,(R u116 Z2676 116),Z3823⟩⟩,⟨⟨⟨Z161,(R Z4228 u112 112),Z161,Z161⟩,⟨(R u116 Z1025 116),Z5805,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z7444 u99 99),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,(R u57 Z2956 57)⟩,⟨⟨Z475,Z4508,Z475,Z475⟩,⟨Z1212,Z6364,Z1212,Z1212⟩,(R u72 Z2056 72),(R u128 Z3299 128)⟩,⟨⟨Z678,(R Z5009 u124 124),Z678,Z678⟩,⟨(R u27 Z1396 27),(R Z6892 u99 99),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2351 u38 38),Z3613⟩,⟨⟨Z790,(R Z5184 u124 124),Z790,Z790⟩,⟨Z1543,(R (R Z7160 u54 54) u118 118),Z1543,Z1543⟩,(R u37 Z2714 37),Z3866⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4296,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6006,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u116 Z1863 116),(R (R Z7519 u54 54) u118 118),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u27 Z522 27),(R Z4580 u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u72 Z1244 72),(R Z6536 u99 99),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R Z2140 u44 44),Z3378⟩,⟨⟨Z701,Z5093,Z701,Z701⟩,⟨Z1447,Z6924,Z1447,Z1447⟩,(R u111 Z2434 111),Z3668⟩,⟨⟨(R Z826 u112 112),(R Z5265 u124 124),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u27 Z1571 27),(R (R Z7235 u54 54) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2850,Z4068⟩⟩,⟨⟨⟨(R u72 Z382 72),(R Z4360 u124 124),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1142 u85 85),Z6102,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1901 101),(R (R Z7675 u54 54) u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z591 u44 44),(R (R Z4664 u112 112) u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1345,Z6622,Z1345,Z1345⟩,Z2168,Z3460⟩,⟨⟨Z718,Z5115,Z718,Z718⟩,⟨Z1505,(R Z6983 u99 99),Z1505,Z1505⟩,(R (R Z2567 u52 52) u54 54),Z3746⟩,⟨⟨Z924,(R Z5436 u112 112),Z924,Z924⟩,⟨(R Z1629 u64 64),Z7299,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u128 Z2894 128),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z4178 u124 124),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z985,(R Z5591 u112 112),Z985,Z985⟩,⟨Z1712,(R Z7368 u99 99),Z1712,Z1712⟩,(R u121 Z2941 121)⟩,⟨⟨(R u72 Z402 72),Z4452,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1196 u85 85),Z6264,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1988 101),(R Z7774 u99 99),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z665,Z4926,Z665,Z665⟩,⟨(R u91 Z1383 91),Z6827,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2311 101),Z3550⟩,⟨⟨Z764,(R Z5162 u124 124),Z764,Z764⟩,⟨Z1529,(R (R Z7079 u54 54) u118 118),Z1529,Z1529⟩,(R u116 Z2683 116),Z3830⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4244 u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1029,Z5954,Z1029,Z1029⟩,⟨Z1822,(R Z7453 u99 99),Z1822,Z1822⟩,(R u121 Z2980 121)⟩,⟨⟨Z489,(R Z4528 u112 112),Z489,Z489⟩,⟨(R Z1222 u8 8),Z6378,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u121 Z2093 121),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z682,Z5073,Z682,Z682⟩,⟨(R u27 Z1400 27),Z6903,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2376 u112 112),Z3618⟩,⟨⟨(R Z799 u8 8),(R Z5191 u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1548,Z7178,Z1548,Z1548⟩,(R u101 Z2738 101),Z3876⟩⟩,⟨⟨⟨Z300,Z4312,Z300,Z300⟩,⟨(R u21 Z1096 21),(R (R Z6020 u54 54) u118 118),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1885 37),(R (R Z7543 u54 54) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z548 91),Z4600,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6558 u54 54) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2145 108),Z3385⟩,⟨⟨Z705,Z5100,Z705,Z705⟩,⟨Z1483,(R Z6937 u99 99),Z1483,Z1483⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3691⟩,⟨⟨(R Z878 u85 85),(R (R Z5295 u112 112) u124 124),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1585 91),Z7251,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2857,Z4084⟩⟩,⟨⟨⟨(R u72 Z386 72),Z4372,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1146 u85 85) u118 118),(R (R Z6158 u54 54) u118 118),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u101 Z1932 101),(R (R Z7694 u54 54) u118 118),(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z3177⟩,⟨⟨Z602,Z4680,Z602,Z602⟩,⟨Z1352,(R (R Z6702 u54 54) u118 118),Z1352,Z1352⟩,(R u111 (R u108 Z2203 108) 111),Z3469⟩,⟨⟨Z722,Z5128,Z722,Z722⟩,⟨Z1509,(R (R Z6998 u54 54) u118 118),Z1509,Z1509⟩,(R u116 Z2582 116),Z3758⟩,⟨⟨(R Z933 u66 66),Z5450,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1634,Z7332,Z1634,Z1634⟩,(R u116 Z2904 116),Z4140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24624 ok24624)
