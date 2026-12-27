import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s39836 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3293461) (lf 1062958370958999622) (lf 90119)) (node (lf 59927477755949) (lf 1035935129564659776) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486466157489704943750) (lf 1080962877890134056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 129754385449040) (lf 1925227) (lf 1925227))) (node (node (lf 147336437276682) (lf 3244369) (lf 147336437276682) (lf 147336437276682)) (node (lf 132503030800529) (lf 864776900026302492) (lf 132503030800529) (lf 132503030800529)) (node (lf 1744981) (lf 7084387492795500675124) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 8191246156226359771144) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 85232590957988797898440714) (lf 107214061830190) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9150449853405299277976) (lf 1144030863249358932) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9224371956933029675162) (lf 9150621013826612281444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833403) (lf 8707854071681992327180) (lf 8523833403) (lf 8523833403))) (node (node (lf 6510092313) (lf 900827139132686376) (lf 6510092313) (lf 6510092313)) (node (lf 4362592287) (lf 9371702679952213475356) (lf 4362592287) (lf 4362592287)) (node (lf 8657838175) (lf 990890336124108848) (lf 8657838175) (lf 8657838175)) (node (lf 9445881518900173848766) (lf 990888681219424304) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597603) (lf 3195173) (lf 1153042459476590672) (lf 1597603)) (node (lf 1062952877965025420) (lf 1026937276360065108) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876623) (lf 8486403086197690269736) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 1071978764487606323) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13892968607) (lf 3342685) (lf 13892968607) (lf 13892968607)) (node (lf 1466515) (lf 900812294115098664) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 1080969476167958586) (lf 14430134471) (lf 14430134471)) (node (lf 2056403) (lf 8781713103371979554824) (lf 2056403) (lf 2056403))) (node (node (lf 4093878299) (lf 878287699444989976) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026781) (lf 1135033559599251558) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766813) (lf 1112497968739041288) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492541) (lf 9445525683944693301274) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1315106069726691362) (lf 963877534184423468) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 17114325167) (lf 9297969746852769595420) (lf 17114325167) (lf 17114325167)) (node (lf 15772475619) (lf 103362079621180) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002305) (lf 999902477678051388) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1368199) (lf 3522871) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 131956429316192) (lf 16040583343) (lf 16040583343)) (node (lf 1053962173398220994) (lf 1117024660258488360) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127393965) (lf 7305604282303086018568) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161240211) (lf 3309935) (lf 14161240211) (lf 14161240211)) (node (lf 1515687) (lf 1116987275252531244) (lf 1515687) (lf 1515687)) (node (lf 16711950549) (lf 1080989267780206656) (lf 16711950549) (lf 16711950549)) (node (lf 16980582645) (lf 8117360102938608271372) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241624093) (lf 878296495806578716) (lf 6241624093) (lf 6241624093)) (node (lf 95507501207548606221221916) (lf 9297915701458217795608) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332690001999) (lf 135799081828364) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304224719069) (lf 8191246166121964421146) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1384489) (lf 131954482987054) (lf 1384489) (lf 1384489)) (node (lf 141300197728441) (lf 9150539909450900865052) (lf 141300197728441) (lf 141300197728441)) (node (lf 134156258156770) (lf 16576544836) (lf 134156258156770) (lf 134156258156770)) (node (lf 141303419248833) (lf 8707854098070271393852) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 110510650499205) (lf 3522881) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318524526737) (lf 1135043458626453624) (lf 97318524526737) (lf 97318524526737)) (node (lf 1827023) (lf 9150449846254446313516) (lf 1827023) (lf 1827023)) (node (lf 132507192058031) (lf 7305757404690416893960) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546515) (lf 3391869) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 1008911879311720512) (lf 4362543145) (lf 4362543145)) (node (lf 8255152219) (lf 9371981927318366765128) (lf 8255152219) (lf 8255152219)) (node (lf 2089207) (lf 999876089398984716) (lf 2089207) (lf 2089207))) (node (node (lf 10551960982613777399830) (lf 878300893987373086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472885) (lf 6198817663272125448220) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 98416626106394) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023726687) (lf 8117414165925346115632) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 101166882300040) (lf 878307492936286266) (lf 101166882300040) (lf 101166882300040)) (node (lf 55531042054213) (lf 1080958479172468766) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720617126) (lf 990900775847247923) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178761) (lf 122052099571780) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 8707854103567829532742) (lf 286739)) (node (lf 7315234829) (lf 1144021520621748288) (lf 7315234829) (lf 7315234829)) (node (lf 40136939708425) (lf 9297996775047603634216) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960547) (lf 130853897093200) (lf 7449960547) (lf 7449960547))) (node (node (lf 95118293082253) (lf 3375445) (lf 95118293082253) (lf 95118293082253)) (node (lf 8855234388183685070992) (lf 1026906486611935260) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7852499029) (lf 8412580087702768582708) (lf 7852499029) (lf 7852499029)) (node (lf 140753663541424) (lf 990866690986868744) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 120407194837147) (lf 109964250185800) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 1026943870007279712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 1144050660901109880) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 8781650055176219508748) (lf 16980599003) (lf 16980599003))) (node (node (lf 1297089473536049176) (lf 1026927928699289640) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8523341883) (lf 7822194192156302082076) (lf 8523341883) (lf 8523341883)) (node (lf 8657838161) (lf 1062947930162167856) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841377) (lf 1153018270220681264) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1105927) (lf 3408175) (lf 1071986461069115472) (lf 1105927)) (node (lf 11142328850567662002214) (lf 1135023667417153620) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 876555) (lf 8265096200508301541416) (lf 876555) (lf 876555)) (node (lf 13429788191944845590572) (lf 6936606350433440595976) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113261375897744) (lf 3342687) (lf 113261375897744) (lf 113261375897744)) (node (lf 103366442524850) (lf 1134999474738790440) (lf 103366442524850) (lf 103366442524850)) (node (lf 9076798001593970114710) (lf 9298167921729048674362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 6936669403027247153164) (lf 1728691) (lf 1728691))) (node (node (lf 6241361947) (lf 878307490654584856) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860085) (lf 1144050654458658936) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 1062947927477813256) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419804) (lf 8117414153830718210074) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1368103) (lf 131952938606636) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 7822284264148849655836) (lf 4362592305) (lf 4362592305)) (node (lf 827491) (lf 999902477677985843) (lf 827491) (lf 827491)) (node (lf 141304358904033) (lf 891816085681651772) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1122313) (lf 3473723) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 1035953271707844708) (lf 1450033) (lf 1450033)) (node (lf 129757137707148) (lf 6862999537914772619308) (lf 129757137707148) (lf 129757137707148)) (node (lf 9298240007368015970476) (lf 8707556831907562078216) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704687641) (lf 3424627) (lf 5704687641) (lf 5704687641)) (node (lf 1466535) (lf 1116988374764159022) (lf 1466535) (lf 1466535)) (node (lf 16711852185) (lf 9372081002112122585152) (lf 16711852185) (lf 16711852185)) (node (lf 16980549861) (lf 9445525676248111906828) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730843) (lf 954870333855924252) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187765) (lf 7084360455804573614104) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701855) (lf 98415686582284) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224522429) (lf 990876586591518746) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3288670217) (lf 878304193998700596) (lf 3288670217) (lf 3288670217)) (node (lf 9445602264933595545776) (lf 8486529180390187106332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134156258156770) (lf 135804584968260) (lf 134156258156770) (lf 134156258156770)) (node (lf 9482770506746634698944) (lf 8781650081564498575420) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 110511187435657) (lf 3227973) (lf 110511187435657) (lf 110511187435657)) (node (lf 132503030849705) (lf 810731505474502680) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513262256791076936) (lf 8486403088396713525292) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 131407411994799) (lf 8707709954294892953608) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 1116998270368809024) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 9372081006510169096264) (lf 6376087579) (lf 6376087579)) (node (lf 8658034745) (lf 891789697402585100) (lf 8658034745) (lf 8658034745))) (node (node (lf 14966579351) (lf 963877533244899358) (lf 14966579351) (lf 14966579351)) (node (lf 103915996946589) (lf 9371657643955939688476) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699514015) (lf 846773490995847216) (lf 140202699514015) (lf 140202699514015)) (node (lf 115457138711704186634747966) (lf 96762392510512) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15772115117) (lf 1008913531397734458) (lf 15772115117) (lf 15772115117)) (node (lf 1630279) (lf 9371846796239801221150) (lf 1630279) (lf 1630279)) (node (lf 6913040425) (lf 1112518863621029958) (lf 6913040425) (lf 6913040425)) (node (lf 3293449) (lf 999920069864292420) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 8781650087062056714310) (lf 1204357)) (node (lf 15906250925) (lf 1026930679290298440) (lf 15906250925) (lf 15906250925)) (node (lf 5436416069) (lf 8486367057400671240232) (lf 5436416069) (lf 5436416069)) (node (lf 16846266603) (lf 140746079264848) (lf 16846266603) (lf 16846266603))) (node (node (lf 918820095555379332) (lf 3408215) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1466419) (lf 1144000076923781148) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 8486403092794760036404) (lf 16443482325) (lf 16443482325)) (node (lf 2023669) (lf 1152996279988125704) (lf 2023669) (lf 2023669))) (node (node (lf 837756402579759250) (lf 125357412974692) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845873339) (lf 1135030261064368224) (lf 16845873339) (lf 16845873339)) (node (lf 12839492374438441861148) (lf 1112466082901360648) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816699) (lf 9445804899425009385484) (lf 17114816699) (lf 17114816699))) (node (node (lf 1859747) (lf 1135014319756378152) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 9371720694350722990108) (lf 12953575611) (lf 12953575611)) (node (lf 17248821471) (lf 1153018270220443696) (lf 17248821471) (lf 17248821471)) (node (lf 70927023611969) (lf 8707863098672456384560) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764917767) (lf 3211569) (lf 8781650099156684619868) (lf 4764917767)) (node (lf 12819243183) (lf 1035945575126450262) (lf 12819243183) (lf 12819243183)) (node (lf 1794253) (lf 1080987067146305576) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 8117197971152999383048) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 11879456905) (lf 3309929) (lf 11879456905) (lf 11879456905)) (node (lf 134153036538034) (lf 864785696119324716) (lf 134153036538034) (lf 134153036538034)) (node (lf 14430150809) (lf 8265096213702441074752) (lf 14430150809) (lf 14430150809)) (node (lf 8121131109) (lf 8117261023746805940236) (lf 8121131109) (lf 8121131109))) (node (node (lf 237581) (lf 1008913529116033048) (lf 237581) (lf 237581)) (node (lf 35738221977645) (lf 6641530511643681980440) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053652125) (lf 1153057303420731400) (lf 139103053652125) (lf 139103053652125)) (node (lf 114852675792886373586534460) (lf 84667764604954) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11342766243) (lf 1144021519279570988) (lf 11342766243) (lf 11342766243)) (node (lf 8657575997) (lf 9298023790048298139676) (lf 8657575997) (lf 8657575997)) (node (lf 7315693637) (lf 1112518862949941308) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751841) (lf 8781541995173441486908) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1188989885655097350) (lf 3244349) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11215908654132681343016) (lf 1144039662764933220) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449747535) (lf 1080962878158569516) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 7305703361494888349704) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1243039680132513810) (lf 3375481) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 2023615) (lf 1008905282241953844) (lf 2023615) (lf 2023615)) (node (lf 16711753881) (lf 1080987069293789256) (lf 16711753881) (lf 16711753881)) (node (lf 16443547829) (lf 8117414146134136815628) (lf 16443547829) (lf 16443547829))) (node (node (lf 120958896808090) (lf 1035935127148740636) (lf 120958896808090) (lf 120958896808090)) (node (lf 103916399665325) (lf 7822284261949826400280) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664186958) (lf 1112511163147206668) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104127525053) (lf 1153006175592775706) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3825541129) (lf 963877534721294388) (lf 3825541129) (lf 3825541129)) (node (lf 1153027620096901296) (lf 9150620974244193681436) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927751) (lf 135805524607044) (lf 7449927751) (lf 7449927751)) (node (lf 3195139) (lf 9445804925813288452156) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7379382255801213173892) (lf 3162439) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766697) (lf 1026904287588679704) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 9371954890327439704108) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 74772159954952) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893321) (lf 3473791) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 1035937875122503752) (lf 12416622745) (lf 12416622745)) (node (lf 14832853203) (lf 1080987070233313366) (lf 14832853203) (lf 14832853203)) (node (lf 16712114361) (lf 8781541968785162420236) (lf 16712114361) (lf 16712114361))) (node (node (lf 4362330141) (lf 131954482855966) (lf 4362330141) (lf 4362330141)) (node (lf 7084401006900703232156) (lf 7379454319987958022172) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918371161129118) (lf 135801497747504) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358985919) (lf 1071953475719954480) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 128655344124076) (lf 1116999922454822970) (lf 128655344124076) (lf 128655344124076)) (node (lf 98530627489893313900199942) (lf 7084324435803647606824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121000009) (lf 120952453726259) (lf 8121000009) (lf 8121000009)) (node (lf 3244301) (lf 1062971565098647620) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 9445804931310846591046) (lf 1335431)) (node (lf 103915728511117) (lf 1135017070347386952) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512009) (lf 9371810772940340330536) (lf 13490512009) (lf 13490512009)) (node (lf 1958123) (lf 1112518865097424988) (lf 1958123) (lf 1958123))) (node (node (lf 10671497351) (lf 3195229) (lf 10671497351) (lf 10671497351)) (node (lf 417811) (lf 1144001176435408926) (lf 417811) (lf 417811)) (node (lf 12618104422856248672278) (lf 9298167918430513791028) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007219) (lf 9445723832432693313544) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621714) (lf 16107724944) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224227824150620029082) (lf 1135032460087623780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 98415418048520) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889607277) (lf 792718202181648410) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6778363945) (lf 878304193461829676) (lf 6778363945) (lf 6778363945)) (node (lf 12819325103) (lf 7822230220953321111580) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 135802303053884) (lf 6913040483) (lf 6913040483)) (node (lf 70926620958785) (lf 9445804919216218685488) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 10134560903) (lf 10134560903)) (node (lf 12819243183) (lf 1026943873429831776) (lf 12819243183) (lf 12819243183)) (node (lf 1925327) (lf 1080989266169593896) (lf 1925327) (lf 1925327)) (node (lf 132507057823917) (lf 9445363544462503018504) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 188435) (lf 3260781) (lf 188435) (lf 188435)) (node (lf 516119) (lf 1008900884195442732) (lf 516119) (lf 516119)) (node (lf 16711868617) (lf 8412724209487914467392) (lf 16711868617) (lf 16711868617)) (node (lf 8389566549) (lf 6936768482219049484300) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241361933) (lf 1116999920173121560) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311917) (lf 6346436649659320827928) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811278492) (lf 1112492471449255948) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067180253) (lf 1071941381092048922) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11745419427) (lf 954870335063883822) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241712) (lf 1080973872201269276) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 827461) (lf 135802974158916) (lf 827461) (lf 827461)) (node (lf 141304224555201) (lf 1062952873400860732) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188989886728962057) (lf 3350935) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1369129474381430824) (lf 1144040762276560998) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14966972615) (lf 1080966176693501996) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 8707655911099364409352) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5838725143) (lf 3539321) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 1008908580776837178) (lf 1515577) (lf 1515577)) (node (lf 1117015867253129368) (lf 9150611991234194735176) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1040503) (lf 9445579719443640451084) (lf 1040503) (lf 1040503))) (node (node (lf 4228112411) (lf 1144021518205829148) (lf 4228112411) (lf 4228112411)) (node (lf 139100906021037) (lf 9371954879332323426328) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424395685918) (lf 806241100657721370) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513899808129212) (lf 8781650062872800903194) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101166882300070) (lf 131954483036212) (lf 101166882300070) (lf 101166882300070)) (node (lf 811075) (lf 8264898036627138740254) (lf 811075) (lf 811075)) (node (lf 131407143297191) (lf 108857020432435) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 1062958370958917700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793767399556) (lf 3195211) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132504104607917) (lf 711654512695427100) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 9372080991117006307372) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 1071931485487398920) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 32437673631771) (lf 107212853870620) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 1008922874427998292) (lf 16711688377) (lf 16711688377)) (node (lf 16846151899) (lf 1135039062526099552) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 1062926485121794060) (lf 8523849851) (lf 8523849851))) (node (node (lf 6510092319) (lf 878296496611885096) (lf 6510092319) (lf 6510092319)) (node (lf 9298010295745849426076) (lf 8486258964412544385052) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332690051153) (lf 96762392371248) (lf 53332690051153) (lf 53332690051153)) (node (lf 140204578824415) (lf 8191246178216592326704) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 4094042157) (lf 954870336271843392) (lf 4094042157) (lf 4094042157)) (node (lf 8486466157489772093634) (lf 1080958479843557416) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621361843396968520) (lf 122052099571763) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3178773) (lf 1153051255569743940) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 1071965570347958342) (lf 155655)) (node (lf 59926672416781) (lf 131954483134528) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 9297969753449839362088) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 129750358917200) (lf 7449976939) (lf 7449976939))) (node (node (lf 147337511018506) (lf 3260753) (lf 147337511018506) (lf 147337511018506)) (node (lf 132504104607889) (lf 900805697045331996) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241820755) (lf 8264979113515059462196) (lf 6241820755) (lf 6241820755)) (node (lf 140753663541484) (lf 8707754990291166740488) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 85232590957989897410068490) (lf 107214464483380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 1008923973939626070) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1117024664285020260) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 8781641047976964751372) (lf 8255266875) (lf 8255266875))) (node (node (lf 1297071879068287000) (lf 954870334661230632) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8523358271) (lf 6641602571436743295004) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313297) (lf 999895880608145456) (lf 70925010313297) (lf 70925010313297)) (node (lf 9408965512754617893054) (lf 999895880608383024) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 873787397950718084) (lf 3227941) (lf 1062971565098647632) (lf 873787397950718084)) (node (lf 1433647) (lf 1035944475614822484) (lf 1433647) (lf 1433647)) (node (lf 647179) (lf 1080973873006575656) (lf 647179) (lf 647179)) (node (lf 1639378441399517284) (lf 1112519964743286878) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 95668115996806) (lf 3162463) (lf 95668115996806) (lf 95668115996806)) (node (lf 1482805) (lf 954855489643642920) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 1080973874214535226) (lf 14967038151) (lf 14967038151)) (node (lf 2056371) (lf 9445795890026731372552) (lf 2056371) (lf 2056371))) (node (node (lf 6241361947) (lf 878294296514854936) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311931) (lf 1144040758854008934) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 98415418146824) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 846761396904886298) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1315106070263562274) (lf 1026927928967725100) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 17114325151) (lf 7084387479601361141788) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 135802303152188) (lf 15504007331) (lf 15504007331)) (node (lf 141304358969585) (lf 1062952873400762428) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1630343) (lf 3359035) (lf 1630343) (lf 1630343)) (node (lf 1958063) (lf 1117015865977405536) (lf 1958063) (lf 1958063)) (node (lf 15906611405) (lf 1135039058768003112) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 693629114774667272) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 945853788618670227) (lf 3482023) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515671) (lf 1135001673762045996) (lf 1515671) (lf 1515671)) (node (lf 15101239449) (lf 1117024661869101120) (lf 15101239449) (lf 15101239449)) (node (lf 16712114405) (lf 8191147079233580695564) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569869) (lf 878300893853155356) (lf 51131384569869) (lf 51131384569869)) (node (lf 95509714830349899919622172) (lf 6641602569237720039448) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825498701911) (lf 891811141905858572) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719037) (lf 8707755000186771390490) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3288670247) (lf 1116999921649516590) (lf 3288670247) (lf 3288670247)) (node (lf 141300197728433) (lf 8412724189696705167388) (lf 141300197728433) (lf 141300197728433)) (node (lf 134156258156770) (lf 120952453627955) (lf 134156258156770) (lf 134156258156770)) (node (lf 9482770506747171700960) (lf 8781641074365243818044) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (node (lf 132503030849709) (lf 1144050657881211000) (lf 132503030849709) (lf 132503030849709)) (node (lf 1958095) (lf 9298023798844391161900) (lf 1958095) (lf 1958095)) (node (lf 140203907735759) (lf 846751502105542664) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429642899) (lf 3416479) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 1026926277821235264) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 1117024662405972040) (lf 6241869851) (lf 6241869851)) (node (lf 2023655) (lf 1062926485121695756) (lf 2023655) (lf 2023655))) (node (node (lf 10671579287) (lf 878307491057238046) (lf 10671579287) (lf 10671579287)) (node (lf 106115557073053) (lf 6641539521041959993372) (lf 106115557073053) (lf 106115557073053)) (node (lf 122610245099679) (lf 990876586591281178) (lf 122610245099679) (lf 122610245099679)) (node (lf 69827243663455) (lf 8191201142220318539824) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 12550791341) (lf 900827140340645946) (lf 12550791341) (lf 12550791341)) (node (lf 1459212463588810818) (lf 9371720695450234617886) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 9076870067985174806694) (lf 1112510067527876678) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211529) (lf 129749620490308) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3277083) (lf 8781641079862801956934) (lf 548883)) (node (lf 59927477723149) (lf 954873085252239432) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436416071) (lf 7379562412976084877352) (lf 5436416071) (lf 5436416071)) (node (lf 8255299691) (lf 135805658841168) (lf 8255299691) (lf 8255299691))) (node (node (lf 112711552868493) (lf 3424597) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855301943827497320592) (lf 131951865495580) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7852433477) (lf 1080969475765305396) (lf 7852433477) (lf 7852433477)) (node (lf 140753663525040) (lf 999873890375827464) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 102815008776339) (lf 116561319952468) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751532957909018) (lf 1035951069262037088) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718556701) (lf 1144052859924365436) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 9445732841830971326476) (lf 16980598971) (lf 16980598971))) (node (node (lf 1297089473536032792) (lf 1035935127954047016) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4228243487) (lf 8412490002516081475612) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450695248) (lf 1112518862144634928) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70927023841345) (lf 8191345257408394657840) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543577607) (lf 3440943) (lf 1153051255569743952) (lf 1543577607)) (node (lf 11142328850567662002214) (lf 1144030866671910996) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12175328519692063621130) (lf 9298113868637915480104) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639378441399468076) (lf 630578719186059272) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 113261375897734) (lf 3490145) (lf 113261375897734) (lf 113261375897734)) (node (lf 1098981675520925874) (lf 1144006673993547816) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101255893) (lf 9371954898024021098554) (lf 15101255893) (lf 15101255893)) (node (lf 9224480056518695862450) (lf 693631312992616460) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025421) (lf 900827138058944536) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 1144052853481914492) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717709) (lf 1062924286836965384) (lf 139103053717709) (lf 139103053717709)) (node (lf 114852675792889672658419772) (lf 8707709964190497603610) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3154452519) (lf 131954482970668) (lf 3154452519) (lf 3154452519)) (node (lf 8657575999) (lf 8265006121918684200988) (lf 8657575999) (lf 8657575999)) (node (lf 59930162520133) (lf 999902483382517820) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358904001) (lf 8117459208518689669180) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 22541666164743) (lf 3522875) (lf 22541666164743) (lf 22541666164743)) (node (lf 35737416622125) (lf 131956697751652) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 7084360466799689891884) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 8781343808202534502408) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704687645) (lf 3506547) (lf 5704687645) (lf 5704687645)) (node (lf 1466519) (lf 837768496401563700) (lf 1466519) (lf 1466519)) (node (lf 16711950537) (lf 9371900862525073948744) (lf 16711950537) (lf 16711950537)) (node (lf 16980549845) (lf 846753700323491852) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730829) (lf 963877533110681628) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187757) (lf 7379508360984463310872) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364451415) (lf 76973800554508) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664527069) (lf 999883785980477466) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 401449) (lf 878307492533633076) (lf 401449) (lf 401449)) (node (lf 1153027620231151800) (lf 1080989265364287516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16376496357) (lf 129749620391987) (lf 16376496357) (lf 16376496357)) (node (lf 9482770504547611443392) (lf 9445732868219250393148) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 110512261177481) (lf 3260741) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751783057) (lf 864774701003046936) (lf 106114751783057) (lf 106114751783057)) (node (lf 184723389923400) (lf 9150485875051465343020) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203773485231) (lf 8781496930589865377800) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 1135012668878323776) (lf 8120639513) (lf 8120639513)) (node (lf 6107586587) (lf 8412724220483030745172) (lf 6107586587) (lf 6107586587)) (node (lf 13872528070710259515448) (lf 8117459182130410602508) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14966841503) (lf 1008913529518686238) (lf 14966841503) (lf 14966841503)) (node (lf 139100905971885) (lf 6346436651858344083484) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194702) (lf 846775148047990832) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634616894) (lf 990888681219326000) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15772115119) (lf 1026927929907249210) (lf 15772115119) (lf 15772115119)) (node (lf 43435608825863) (lf 1080987066475216926) (lf 43435608825863) (lf 43435608825863)) (node (lf 8121016393) (lf 1112519963132674118) (lf 8121016393) (lf 8121016393)) (node (lf 3326217) (lf 1062970465587003460) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 9445732873716808532038) (lf 1335429)) (node (lf 12684992653) (lf 1035937878545055816) (lf 12684992653) (lf 12684992653)) (node (lf 44535120437257) (lf 1080969474959999016) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941739) (lf 140754065293392) (lf 1941739) (lf 1941739))) (node (node (lf 918828891648401540) (lf 3424599) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 434227) (lf 963857191340261406) (lf 434227) (lf 434227)) (node (lf 134155184283858) (lf 9298059832039456702516) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056437) (lf 8191345235418162102280) (lf 2056437) (lf 2056437))) (node (node (lf 981871590655615122) (lf 126456924602470) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001394393243) (lf 1144037460319125600) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492372788973043740) (lf 693629112828510216) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846119099) (lf 6936768489915630878746) (lf 16846119099) (lf 16846119099))) (node (node (lf 6778331171) (lf 1144021519011135528) (lf 6778331171) (lf 6778331171)) (node (lf 12953575599) (lf 7895990175650529263644) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 1153019922709741616) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590881) (lf 8781650074967428808752) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 9445732885811436437596) (lf 4765048839)) (node (lf 1450159) (lf 131955758227542) (lf 1450159) (lf 1450159)) (node (lf 1925325) (lf 9298167911833444024360) (lf 1925325) (lf 1925325)) (node (lf 130307900350637) (lf 8190984947447971807240) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 97316510998665) (lf 3178861) (lf 97316510998665) (lf 97316510998665)) (node (lf 516147) (lf 900814493138354220) (lf 516147) (lf 516147)) (node (lf 15101255881) (lf 1080980471687053376) (lf 15101255881) (lf 15101255881)) (node (lf 8121131093) (lf 8191048000041778364428) (lf 8121131093) (lf 8121131093))) (node (node (lf 499741) (lf 1026927927625547800) (lf 499741) (lf 499741)) (node (lf 35738221977629) (lf 7084252369413516525592) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811344076) (lf 806229005090111500) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224768237) (lf 990876586591420442) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11745435815) (lf 878300895061114926) (lf 11745435815) (lf 11745435815)) (node (lf 4362543153) (lf 9371810766343270563868) (lf 4362543153) (lf 4362543153)) (node (lf 893029) (lf 1153024870713393212) (lf 893029) (lf 893029)) (node (lf 141304224751809) (lf 9445624781828193304636) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1188989886728839174) (lf 3277117) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11215908654132681343016) (lf 131956831969382) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6375989319) (lf 9371756731943835041836) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538450182222) (lf 792708306576998408) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1243039680132513816) (lf 3408249) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 1368215) (lf 1135006071808557108) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227720) (lf 9371954905720602493000) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443416757) (lf 8191201122429109239820) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282651873420) (lf 131954482839580) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399665309) (lf 9371846792941266337816) (lf 103916399665309) (lf 103916399665309)) (node (lf 105784551419033653416149022) (lf 1071955127001006092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345131228) (lf 8707854079378573721626) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 97318121824393) (lf 1008913530995081268) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 1117024659453181980) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 130853897093188) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 108857020432452) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7379454313395251101828) (lf 3227975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390276241) (lf 1035911486843437080) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107603027) (lf 1080989266438029356) (lf 6107603027) (lf 6107603027)) (node (lf 8855513644349823500462) (lf 990866690986770440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416393353) (lf 3506559) (lf 12416393353) (lf 12416393353)) (node (lf 16711622837) (lf 131954818285640) (lf 16711622837) (lf 16711622837)) (node (lf 16846135515) (lf 9150621006130030886998) (lf 16846135515) (lf 16846135515)) (node (lf 17249018041) (lf 9445624755439914237964) (lf 17249018041) (lf 17249018041))) (node (node (lf 6509813789) (lf 1116999920575774750) (lf 6509813789) (lf 6509813789)) (node (lf 9298023808194401697964) (lf 7822176177757792567324) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918370892693662) (lf 891809487940640816) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358887647) (lf 1153018270220582960) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 128655344107682) (lf 1135014320964337722) (lf 128655344107682) (lf 128655344107682)) (node (lf 98531217785703672605851654) (lf 7379472340983537303592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8120999977) (lf 120958292295760) (lf 8120999977) (lf 8120999977)) (node (lf 3260685) (lf 1071978764487606340) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597575) (lf 3293473) (lf 999920069864292432) (lf 1597575)) (node (lf 130304812916909) (lf 1144024269602144328) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490503816) (lf 7822320299542938452008) (lf 13490503816) (lf 13490503816)) (node (lf 1925347) (lf 1071977664975962163) (lf 1925347) (lf 1925347))) (node (node (lf 11745353873) (lf 3244381) (lf 11745353873) (lf 11745353873)) (node (lf 1482931) (lf 810740301567524904) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 9371954894725486215220) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 8707863076682223829000) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 136352529252472) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1144039659342381156) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 74774777200648) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019293) (lf 8117360110635189665818) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6778429481) (lf 878307491996762156) (lf 6778429481) (lf 6778429481)) (node (lf 12819325087) (lf 8264952078723155656732) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 891816085010481203) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002361) (lf 891816085010546748) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 11208302727) (lf 11208302727)) (node (lf 16040468655) (lf 1035951072684589152) (lf 16040468655) (lf 16040468655)) (node (lf 1794243) (lf 9150611973642008690728) (lf 1794243) (lf 1794243)) (node (lf 139104396091565) (lf 6493947543058389352456) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 221203) (lf 3309933) (lf 221203) (lf 221203)) (node (lf 93696104730989123072213014) (lf 1026915282704957484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430052505) (lf 1080987068756918336) (lf 14430052505) (lf 14430052505)) (node (lf 8389566517) (lf 792710504794947596) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241624093) (lf 1135014318682636312) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311901) (lf 7379454317788934766616) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298154428528259072156) (lf 76970377764876) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180221) (lf 1153006175592677402) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15503515811) (lf 1008913530592428078) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421873) (lf 9150485866255372320796) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852630117) (lf 5369266227) (lf 7852630117) (lf 7852630117)) (node (lf 141303956250849) (lf 1071960072789819452) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 84122371432583) (lf 3375425) (lf 84122371432583) (lf 84122371432583)) (node (lf 1369129474381414440) (lf 136355549569144) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16040714439) (lf 9371783753541599313964) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 8781442887394336833544) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671562903) (lf 3187075) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 1035930178541109306) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867118911640) (lf 9371972920119112007752) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 974951) (lf 891789696731480076) (lf 974951) (lf 974951))) (node (node (lf 6375596059) (lf 878294296917508126) (lf 6375596059) (lf 6375596059)) (node (lf 139100906021021) (lf 1080989265095852056) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658223678075989245982) (lf 846761396367941658) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 9335178535360133824700) (lf 846773491532791856) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 96768366002312) (lf 1116999922052169780) (lf 96768366002312) (lf 96768366002312)) (node (lf 1630403) (lf 6641602572536254922782) (lf 1630403) (lf 1630403)) (node (lf 1108016365720846534) (lf 108863664291910) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3547567) (lf 1071965570347876420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106507) (lf 3260747) (lf 106507) (lf 106507)) (node (lf 132503030833297) (lf 774704907478728732) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 9150422825756193669166) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363565) (lf 1152996279988027400) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85231410240267290920763402) (lf 107212988088350) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416524441) (lf 1035944472192270420) (lf 12416524441) (lf 12416524441)) (node (lf 14967070875) (lf 1144046261780856928) (lf 14967070875) (lf 14967070875)) (node (lf 8389615707) (lf 1071933684510752780) (lf 8389615707) (lf 8389615707))) (node (node (lf 4362313753) (lf 878297596123529256) (lf 4362313753) (lf 4362313753)) (node (lf 9298023808193998979228) (lf 1080956280014962716) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338141) (lf 98418102501424) (lf 6510338141) (lf 6510338141)) (node (lf 9445881521099734106334) (lf 8707755012281399296048) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288702989) (lf 963877535526600768) (lf 3288702989) (lf 3288702989)) (node (lf 7896134315035445444742) (lf 6862999535715749363752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621351947657871400) (lf 122053777408080) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3195157) (lf 1153052355081388100) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286727) (lf 3162395) (lf 1153030364848586822) (lf 286727)) (node (lf 4094009357) (lf 1116999922857476160) (lf 4094009357) (lf 4094009357)) (node (lf 44535120453701) (lf 7084387486198430908456) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742819) (lf 135805524607056) (lf 7315742819) (lf 7315742819))) (node (node (lf 1206988891270258698) (lf 3293521) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 7084346957107568115856) (lf 954848892573876252) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5704933445) (lf 7822284277342989189172) (lf 5704933445) (lf 5704933445)) (node (lf 132507124990128) (lf 8781541966586139164680) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 87421711769747) (lf 107214867136570) (lf 87421711769747) (lf 87421711769747)) (node (lf 11584834534455804051482) (lf 1117010364996714582) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 68725987057749) (lf 1117024664419237990) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114833147) (lf 9445723834631716569100) (lf 17114833147) (lf 17114833147))) (node (node (lf 1297089471254331416) (lf 963877533915988008) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4228341807) (lf 6862963500321660567580) (lf 4228341807) (lf 4228341807)) (node (lf 6510321745) (lf 999897535378866224) (lf 6510321745) (lf 6510321745)) (node (lf 2105473) (lf 1062946276331094064) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 1071978764487606352) (lf 9463472261)) (node (lf 61027123601455) (lf 131955624009812) (lf 61027123601455) (lf 61027123601455)) (node (lf 876611) (lf 9150485872852442087464) (lf 876611) (lf 876611)) (node (lf 1639370194860933164) (lf 5682227753418909384712) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 113260302041222) (lf 3211615) (lf 113260302041222) (lf 113260302041222)) (node (lf 4094107701) (lf 1008898685172187176) (lf 4094107701) (lf 4094107701)) (node (lf 14967038103) (lf 9371846811632964010042) (lf 14967038103) (lf 14967038103)) (node (lf 1859795) (lf 9445804897225986129928) (lf 1859795) (lf 1859795))) (node (node (lf 1946378253) (lf 878297595049787416) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504365) (lf 138554572406908) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890928797) (lf 135798813491208) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329366109) (lf 7305757414586021543962) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1315106070263595042) (lf 1035935128222482476) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 1581121) (lf 8264979100320919928860) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 990895278289027123) (lf 1876069) (lf 1876069)) (node (lf 141304358969569) (lf 1071960072789721148) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 16040452263) (lf 1135030264486920288) (lf 16040452263) (lf 16040452263)) (node (lf 14832738445) (lf 9298275998224501112872) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368016167084) (lf 8117261021547782684680) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3557007385) (lf 3359091) (lf 3557007385) (lf 3557007385)) (node (lf 2023609) (lf 1144008873016803372) (lf 2023609) (lf 2023609)) (node (lf 16711852233) (lf 1135039060378615872) (lf 16711852233) (lf 16711852233)) (node (lf 16712114389) (lf 8707655913298387664908) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386186381) (lf 878307490923020316) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714816837451367415836) (lf 8412490000317058220056) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690001951) (lf 1112497969007476748) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653533) (lf 8781541976481743814682) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3288670247) (lf 1135014320159031342) (lf 3288670247) (lf 3288670247)) (node (lf 141300197695665) (lf 1080987066340999196) (lf 141300197695665) (lf 141300197695665)) (node (lf 15839568098) (lf 120958292295748) (lf 15839568098) (lf 15839568098)) (node (lf 9482770506747171700928) (lf 9445723861019995635772) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 110512261111941) (lf 3178821) (lf 110512261111941) (lf 110512261111941)) (node (lf 106114751783081) (lf 1144052856904466556) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750412361) (lf 9371810775139363586092) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735727) (lf 8117414143935113560072) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546503) (lf 3441021) (lf 10671546503) (lf 10671546503)) (node (lf 8120705081) (lf 1035933477075992640) (lf 8120705081) (lf 8120705081)) (node (lf 6376087635) (lf 1135039060915486792) (lf 6376087635) (lf 6376087635)) (node (lf 2023639) (lf 1071933684510654476) (lf 2023639) (lf 2023639))) (node (node (lf 12819095707) (lf 900827138461597726) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472877) (lf 7895918118056491204636) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699612319) (lf 1112511164086730778) (lf 140202699612319) (lf 140202699612319)) (node (lf 69826438225983) (lf 8781496952580097933360) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15772016813) (lf 954870335869190202) (lf 15772016813) (lf 15772016813)) (node (lf 1459221259681833026) (lf 6862999530218191224862) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 8121016421) (lf 1112511167039520838) (lf 8121016421) (lf 8121016421)) (node (lf 3227913) (lf 130849266335812) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 9518817198302440800262) (lf 3293467) (lf 9445723866517553774662) (lf 9518817198302440800262)) (node (lf 12685025453) (lf 963880284506996808) (lf 12685025453) (lf 12685025453)) (node (lf 44535120453641) (lf 8265006128515753967656) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 140746078945331) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 3490133) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855301943827497287824) (lf 1116978479159509020) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12544308438262509879364) (lf 9298023803242437673012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007733) (lf 1062924286098538504) (lf 1007733) (lf 1007733))) (node (node (lf 120407194820755) (lf 117660831580246) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819341499) (lf 131956428898400) (lf 12819341499) (lf 12819341499)) (node (lf 12839492374438441861204) (lf 98418102820912) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816747) (lf 8781713105571002810380) (lf 17114816747) (lf 17114816747))) (node (node (lf 1335331) (lf 131954482937896) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 8486276978811053899804) (lf 8523341871) (lf 8523341871)) (node (lf 15101321437) (lf 1071955129416925232) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808609) (lf 8781641067768174051376) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 1153052355081388112) (lf 2617319431)) (node (lf 1360147564766552102) (lf 1008923977362178134) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1695949) (lf 8412724196293774934056) (lf 1695949) (lf 1695949)) (node (lf 132507057873125) (lf 7305541231908302716936) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 9731940489) (lf 3514795) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675520925874) (lf 810742500590780460) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430150857) (lf 1080973874617188416) (lf 14430150857) (lf 14430150857)) (node (lf 2007157) (lf 7305604284502109274124) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069837) (lf 954870333587488792) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 6198808653873847435288) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510330736797) (lf 1071931485487259656) (lf 121510330736797) (lf 121510330736797)) (node (lf 114852675792889672658288700) (lf 9445579727140221845530) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6912548903) (lf 1116999921515298860) (lf 6912548903) (lf 6912548903)) (node (lf 4362575921) (lf 1080969474154692636) (lf 4362575921) (lf 4362575921)) (node (lf 7315693667) (lf 1112511166368432188) (lf 7315693667) (lf 7315693667)) (node (lf 141304358772929) (lf 8191246184813662093372) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 1117018065000661092) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 8264952087519248678956) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007367613317292) (lf 6936768480020026228744) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1243022086335823890) (lf 3539315) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1564839) (lf 864790094165835828) (lf 1564839) (lf 1564839)) (node (lf 15101141145) (lf 9371909869724328706120) (lf 15101141145) (lf 15101141145)) (node (lf 16980549813) (lf 7305757406889440149516) (lf 16980549813) (lf 16980549813))) (node (node (lf 103364630364300) (lf 1008913529384468508) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115557187741) (lf 9297969744653746339864) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364451359) (lf 135799081926668) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664527037) (lf 1062934181703188506) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 335881) (lf 900827139937992756) (lf 335881) (lf 335881)) (node (lf 1153027620231151792) (lf 9150611967044938924060) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892455) (lf 129754385449028) (lf 1892455) (lf 1892455)) (node (lf 9482761497348356702400) (lf 8781713131959281877052) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 110512261243017) (lf 3293509) (lf 110512261243017) (lf 110512261243017)) (node (lf 132504104607919) (lf 954846693550620696) (lf 132504104607919) (lf 132504104607919)) (node (lf 184724396580942) (lf 9371846803936382615596) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 9445579717244617195528) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 204823) (lf 3408255) (lf 204823) (lf 204823)) (node (lf 12953526453) (lf 1144019868133081152) (lf 12953526453) (lf 12953526453)) (node (lf 8255135771) (lf 1080987070099095636) (lf 8255135771) (lf 8255135771)) (node (lf 17249018101) (lf 8191246158425383026700) (lf 17249018101) (lf 17249018101))) (node (node (lf 999903581552459926) (lf 1026927928028200990) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971869) (lf 6641584557038233780252) (lf 139100905971869) (lf 139100905971869)) (node (lf 8265145767599913156766) (lf 1112492473865175088) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985967) (lf 999895880608284720) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 102266259734690) (lf 1035935129162006586) (lf 102266259734690) (lf 102266259734690)) (node (lf 56630687899719) (lf 9371954882630858309662) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016361) (lf 1153030368271532102) (lf 8121016361) (lf 8121016361)) (node (lf 3178765) (lf 1071977664975962180) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 8781713137456840015942) (lf 1597573)) (node (lf 15906349229) (lf 131954818703432) (lf 15906349229) (lf 15906349229)) (node (lf 4899512329) (lf 9150449844055423057960) (lf 4899512329) (lf 4899512329)) (node (lf 16040943843) (lf 999920069864292403) (lf 16040943843) (lf 16040943843))) (node (node (lf 918828892453732493) (lf 3490135) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 483379) (lf 1008893187614048286) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 9371846808334429126708) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 8707854069482969071624) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952629915) (lf 16107307019) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325083) (lf 1035953268285292644) (lf 12819325083) (lf 12819325083)) (node (lf 12839492374438441811996) (lf 806241099449761800) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9372081034554964132026) (lf 792718201376342042) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6778429475) (lf 878297596391964716) (lf 6778429475) (lf 6778429475)) (node (lf 12953575583) (lf 6862999529118679597084) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 1153057306105086000) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889590849) (lf 9445732861622180626480) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9666409167489918369799) (lf 3260721) (lf 9445795936206219739228) (lf 9666409167489918369799)) (node (lf 16040468655) (lf 1117010368419266646) (lf 16040468655) (lf 16040468655)) (node (lf 1695939) (lf 9371954888128416448552) (lf 1695939) (lf 1695939)) (node (lf 139104127639725) (lf 8707493781512778776584) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96766755176584) (lf 3195245) (lf 96766755176584) (lf 96766755176584)) (node (lf 417831) (lf 954857688666898476) (lf 417831) (lf 417831)) (node (lf 16711950551) (lf 9371900858127027437632) (lf 16711950551) (lf 16711950551)) (node (lf 8121131061) (lf 8781343810401557757964) (lf 8121131061) (lf 8121131061))) (node (node (lf 761885) (lf 1035935126880305176) (lf 761885) (lf 761885)) (node (lf 68723839311925) (lf 7379400274593406222360) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265136760400524181660) (lf 806241099718197260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768221) (lf 999883785980379162) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11342766215) (lf 878307492130979886) (lf 11342766215) (lf 11342766215)) (node (lf 8657575993) (lf 7822320292945868685340) (lf 8657575993) (lf 8657575993)) (node (lf 7852564549) (lf 1153057306910392380) (lf 7852564549) (lf 7852564549)) (node (lf 141304224686305) (lf 990895278289190972) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9740205152083657170950) (lf 3309885) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369121227842879528) (lf 1117019164512288870) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 7449731143) (lf 7084387488397454164012) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 8117360100739585015816) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2080579607) (lf 3424633) (lf 2080579607) (lf 2080579607)) (node (lf 2023591) (lf 864793392700719162) (lf 2023591) (lf 2023591)) (node (lf 1117015867253227672) (lf 8486529204579442917448) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9298276040562678857908) (lf 8707709956493916209164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120958896808076) (lf 1116999920441557020) (lf 120958896808076) (lf 120958896808076)) (node (lf 139100906021045) (lf 1080987066072563736) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664186910) (lf 1153057303689166860) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 9445872513900345131196) (lf 8781641055673546145818) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101716705222793) (lf 1026927929504596020) (lf 101716705222793) (lf 101716705222793)) (node (lf 581699) (lf 1144046257217454108) (lf 581699) (lf 581699)) (node (lf 61029808365639) (lf 135805658841156) (lf 61029808365639) (lf 61029808365639)) (node (lf 3252619) (lf 990900775847247940) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7379454317793297612932) (lf 3342663) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030833321) (lf 1116976280136253464) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 9298276000423524368428) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762365821102) (lf 999873890375729160) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 101165338640520) (lf 3539327) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526441) (lf 1117002668415320136) (lf 12953526441) (lf 12953526441)) (node (lf 14832853147) (lf 9298185957018279116896) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284664) (lf 990868890010124300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4362330137) (lf 1135014319085289502) (lf 4362330137) (lf 4362330137)) (node (lf 9298023808194401697948) (lf 8264898035527627112476) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371950412022486253726) (lf 891811144321777712) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358887615) (lf 891809488611885104) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128655344124066) (lf 1144021520219095098) (lf 128655344124066) (lf 128655344124066)) (node (lf 98531217821732469624815622) (lf 8264916056523206393896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778593321) (lf 120954265763920) (lf 6778593321) (lf 6778593321)) (node (lf 3293453) (lf 1153043558988234820) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335443) (lf 3326241) (lf 1062970465587003472) (lf 1335443)) (node (lf 130304007577741) (lf 963886881576763476) (lf 130304007577741) (lf 130304007577741)) (node (lf 647235) (lf 8265042157312772997160) (lf 647235) (lf 647235)) (node (lf 2056427) (lf 1153042459476590643) (lf 2056427) (lf 2056427))) (node (node (lf 13892837521) (lf 3277149) (lf 13892837521) (lf 13892837521)) (node (lf 1532083) (lf 837761899331797032) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248573974) (lf 1080989266974900276) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023603) (lf 8781650052977196253192) (lf 2023603) (lf 2023603))) (node (node (lf 237595) (lf 138551552508028) (lf 237595) (lf 237595)) (node (lf 35738222026805) (lf 131956831551590) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766869) (lf 135798813392904) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727731888189) (lf 8191147086930162090010) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 6778429485) (lf 900827139401121836) (lf 6778429485) (lf 6778429485)) (node (lf 17114325179) (lf 1080962877084827676) (lf 17114325179) (lf 17114325179)) (node (lf 15772459235) (lf 103359462211635) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002353) (lf 103359462277180) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 13355786375) (lf 13355786375)) (node (lf 1433767) (lf 131956428505099) (lf 1433767) (lf 1433767)) (node (lf 1925315) (lf 1080990365681238056) (lf 1925315) (lf 1925315)) (node (lf 132507057627309) (lf 6936669400828223897608) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 679955) (lf 3342701) (lf 679955) (lf 679955)) (node (lf 1515699) (lf 1035922481959714860) (lf 1515699) (lf 1515699)) (node (lf 16711868569) (lf 9298167925027583557696) (lf 16711868569) (lf 16711868569)) (node (lf 7852564565) (lf 7305703363693911605260) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093878285) (lf 1144021517937393688) (lf 4093878285) (lf 4093878285)) (node (lf 33538661785629) (lf 8412471985918548705304) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976408625308) (lf 98415686483980) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067049149) (lf 891797393983979546) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15503581351) (lf 1026927929101942830) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 9371846795140289593372) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 12013142084) (lf 7315693637) (lf 7315693637)) (node (lf 141303956250817) (lf 1153024867290447932) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 84122371432581) (lf 3408193) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318524526761) (lf 138554572824700) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695943) (lf 8265006130714777223212) (lf 1695943) (lf 1695943)) (node (lf 140203907735783) (lf 9445525674049088651272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893319) (lf 3219847) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 1116994971833925690) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 1080990367828721736) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 76971183210508) (lf 974935) (lf 974935))) (node (node (lf 6375596055) (lf 878296495940796446) (lf 6375596055) (lf 6375596055)) (node (lf 106115557138605) (lf 1080990364607496216) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025195679) (lf 98416626008090) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872510601273245884) (lf 7305757426680649449520) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 101166412513416) (lf 1135014320561684532) (lf 101166412513416) (lf 101166412513416)) (node (lf 1728707) (lf 7084324430306089467934) (lf 1728707) (lf 1728707)) (node (lf 1108016365720846502) (lf 108859637760070) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3383707) (lf 1153030364848504900) (lf 3383707) (lf 3383707)))) (node (node (node (lf 221195) (lf 3178833) (lf 221195) (lf 221195)) (node (lf 106114751733905) (lf 810733704497758236) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134419) (lf 9371846805035894243374) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 891787498379329544) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590831888008332066826) (lf 107213659177000) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622825) (lf 1117009265485086804) (lf 16711622825) (lf 16711622825)) (node (lf 14698569883) (lf 9372063005305799114848) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 1152998479011381260) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509797401) (lf 878300894658461736) (lf 6509797401) (lf 6509797401)) (node (lf 4362592315) (lf 9150341751067296202780) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329681) (lf 135801497845808) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099734106302) (lf 8781541988576371720240) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7315267629) (lf 1008913531800387648) (lf 7315267629) (lf 7315267629)) (node (lf 8486430125394151096454) (lf 7084360464600666636328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361843396739112) (lf 135804584968272) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3227925) (lf 990900775847329862) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 548871) (lf 3195163) (lf 8191345269503022563398) (lf 548871)) (node (lf 7315365933) (lf 1135014321366990912) (lf 7315365933) (lf 7315365933)) (node (lf 4899528773) (lf 1080966176425066536) (lf 4899528773) (lf 4899528773)) (node (lf 8255283307) (lf 130849266335795) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206988891270258698) (lf 3342673) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8855301943827497320616) (lf 1008892088102420508) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241820741) (lf 8265006135112823734324) (lf 6241820741) (lf 6241820741)) (node (lf 1153054011731837104) (lf 9445624753240890982408) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 102815008792731) (lf 107215269789760) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751533025091634) (lf 1144031962760986710) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555767837) (lf 1135043461646352504) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 8707863078881247084556) (lf 16980599019) (lf 16980599019))) (node (node (lf 1297089473536049180) (lf 1008913530189774888) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4228341791) (lf 7084324429206577840156) (lf 4228341791) (lf 4228341791)) (node (lf 8657838173) (lf 1112511165563125808) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841401) (lf 1071953475720052784) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9396355205) (lf 3309861) (lf 1153043558988234832) (lf 9396355205)) (node (lf 1360121175547961382) (lf 1117009268907638868) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 876635) (lf 9371846801737359360040) (lf 876635) (lf 876635)) (node (lf 1639378441399517228) (lf 6493884492663606050824) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 113261375783046) (lf 3318163) (lf 113261375783046) (lf 113261375783046)) (node (lf 499765) (lf 131952670801960) (lf 499765) (lf 499765)) (node (lf 14430036119) (lf 1080987068354265146) (lf 14430036119) (lf 14430036119)) (node (lf 1859763) (lf 6493947545257412608012) (lf 1859763) (lf 1859763))) (node (node (lf 4093878299) (lf 878300893584719896) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 1135043455203901560) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218701) (lf 1062924286098300936) (lf 139103322218701) (lf 139103322218701)) (node (lf 68726792364093) (lf 846761397710192666) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1315106070263595048) (lf 131952938418187) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 4362592317) (lf 9297996768450533867548) (lf 4362592317) (lf 4362592317)) (node (lf 6778806341) (lf 1112510066856788028) (lf 6778806341) (lf 6778806341)) (node (lf 141304358969537) (lf 1153024867290349628) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13356032135) (lf 13356032135)) (node (lf 16040583343) (lf 1144037463741677664) (lf 16040583343) (lf 16040583343)) (node (lf 15906480269) (lf 9372080988917983051816) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 8191047997842755108872) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5704491033) (lf 3391859) (lf 5704491033) (lf 5704491033)) (node (lf 1564851) (lf 1035923581471342638) (lf 1564851) (lf 1564851)) (node (lf 14295834777) (lf 1144046259633373248) (lf 14295834777) (lf 14295834777)) (node (lf 16712114357) (lf 8781442889593360089100) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506572230797) (lf 900827138327379996) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899516968988) (lf 6862999526919656341528) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825498701903) (lf 76971183071244) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304224653501) (lf 9445624763136495632410) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825606697) (lf 1144021519413788718) (lf 3825606697) (lf 3825606697)) (node (lf 869299194305118384) (lf 9371954881531346681884) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16376439010) (lf 122057803939908) (lf 16376439010) (lf 16376439010)) (node (lf 9482770506747171569856) (lf 8707863105269526151228) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 92919001391241) (lf 3195205) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524493969) (lf 702645114417414168) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513262256791076936) (lf 8412616112101741101100) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203773485287) (lf 8191201120230085984264) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14429708439) (lf 3539325) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 131954281414720) (lf 3825541145) (lf 3825541145)) (node (lf 8255168603) (lf 1144046260170244168) (lf 8255168603) (lf 8255168603)) (node (lf 2039929) (lf 1152998479011282956) (lf 2039929) (lf 2039929))) (node (node (lf 14966579355) (lf 954870333990141982) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472861) (lf 8264852999531353325596) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699579551) (lf 1071941381091909658) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634747998) (lf 891809487940780080) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12550774947) (lf 963877535123947578) (lf 12550774947) (lf 12550774947)) (node (lf 1459221260487139394) (lf 1080969474288910366) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6913040457) (lf 1062958375723958342) (lf 6913040457) (lf 6913040457)) (node (lf 3260681) (lf 140746078945348) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1106053) (lf 3326235) (lf 8707863110767084290118) (lf 1106053)) (node (lf 11879686285) (lf 1008916280780783688) (lf 11879686285) (lf 11879686285)) (node (lf 4899528713) (lf 8412580081105698816040) (lf 4899528713) (lf 4899528713)) (node (lf 15906726115) (lf 140749501890640) (lf 15906726115) (lf 15906726115))) (node (node (lf 774704907479523460) (lf 3359063) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8855301943827363070096) (lf 1134992877669023772) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832804051) (lf 9371810779537410097204) (lf 14832804051) (lf 14832804051)) (node (lf 111830139851395718072385586) (lf 1071931485487497224) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073901723) (lf 123158389719136) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107355) (lf 1117015862554853472) (lf 12685107355) (lf 12685107355)) (node (lf 12839366271999406669852) (lf 806221308240166920) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816731) (lf 9445795892225754628108) (lf 17114816731) (lf 17114816731))) (node (node (lf 1368227) (lf 1116999921246863400) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 1080958479038251036) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490653) (lf 1112519961656279088) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808577) (lf 9445723854422925869104) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 8707863122861712195676) (lf 4764803079)) (node (lf 11879702695) (lf 1026938375871692886) (lf 11879702695) (lf 11879702695)) (node (lf 1679555) (lf 8486511172588747358248) (lf 1679555) (lf 1679555)) (node (lf 139104396091627) (lf 630578719991365640) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11879456909) (lf 3228009) (lf 11879456909) (lf 11879456909)) (node (lf 134152768102578) (lf 837764098355052588) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711868629) (lf 9371846814931498893376) (lf 16711868629) (lf 16711868629)) (node (lf 8389599349) (lf 693631313797922828) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569883) (lf 963877532842246168) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 6346382606463792283672) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 1112519958971924488) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672121417788) (lf 891797393312874522) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6912598055) (lf 1135014320024813612) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567473) (lf 9150449837458353291292) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778806341) (lf 1062952878165819452) (lf 6778806341) (lf 6778806341)) (node (lf 141304224751857) (lf 8707755018878469062716) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1188972293469052934) (lf 3195197) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 35737416605737) (lf 1135032463510175844) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 8412526040109193527340) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 792708305771692040) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678521868306) (lf 3252619) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1564823) (lf 900818891184865332) (lf 1564823) (lf 1564823)) (node (lf 16711950489) (lf 8486511190180933402696) (lf 16711950489) (lf 16711950489)) (node (lf 16443547861) (lf 846753701128798220) (lf 16443547861) (lf 16443547861))) (node (node (lf 120956816408716) (lf 1026927927893983260) (lf 120956816408716) (lf 120956816408716)) (node (lf 139101174472891) (lf 9297996766251510611992) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364418591) (lf 1112510063635562508) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664395965) (lf 1071941381092147226) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3288670217) (lf 954870335466537012) (lf 3288670217) (lf 3288670217)) (node (lf 1153027620231119024) (lf 9298185919634883772444) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913024071) (lf 129750358917188) (lf 6913024071) (lf 6913024071)) (node (lf 3162371) (lf 9445795918614033694780) (lf 3162371) (lf 3162371)))) (node (node (node (lf 6198790635083801870468) (lf 3342661) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132503030849681) (lf 1008889889079164952) (lf 132503030849681) (lf 132503030849681)) (node (lf 184724396580936) (lf 8412724198492798189612) (lf 184724396580936) (lf 184724396580936)) (node (lf 9372026984762366017742) (lf 891787497708224520) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 204809) (lf 3441023) (lf 204809) (lf 204809)) (node (lf 12416622761) (lf 1026930675867746376) (lf 12416622761) (lf 12416622761)) (node (lf 14967087323) (lf 9298185950421209350228) (lf 14967087323) (lf 14967087323)) (node (lf 141303956283577) (lf 8707754992490189996044) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2080612377) (lf 1035935127282958366) (lf 2080612377) (lf 2080612377)) (node (lf 139100905906333) (lf 7084306414808068325404) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161194654) (lf 98418102403120) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358985951) (lf 1062946276330995760) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 128654538801314) (lf 131954483085370) (lf 128654538801314) (lf 128654538801314)) (node (lf 98531217821735768226848834) (lf 6641602578033813061672) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912811049) (lf 1153057307581481030) (lf 6912811049) (lf 6912811049)) (node (lf 3195149) (lf 1153042459476590660) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3244321) (lf 9445795924111591833670) (lf 1204359)) (node (lf 15906218125) (lf 1117002671837872200) (lf 15906218125) (lf 15906218125)) (node (lf 5436416009) (lf 9298023796645367906344) (lf 5436416009) (lf 5436416009)) (node (lf 16846282987) (lf 1112511168515915868) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828892453707908) (lf 3178845) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 417827) (lf 1026907586123563038) (lf 417827) (lf 417827)) (node (lf 52232641470535) (lf 8265096207105371308084) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 8781641045777941495816) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 16107307075) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856923) (lf 131956697333860) (lf 16845856923) (lf 16845856923)) (node (lf 123709890978005) (lf 846775145363636232) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 7305703371390492999706) (lf 2072701) (lf 2072701))) (node (node (lf 3557138473) (lf 878300894926897196) (lf 3557138473) (lf 3557138473)) (node (lf 17114341567) (lf 7084360458003596869660) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 103366106054716) (lf 1859683) (lf 1859683)) (node (lf 70926889394241) (lf 8781713125362212110384) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1122439) (lf 3309873) (lf 8781713150650979549278) (lf 1122439)) (node (lf 11879702695) (lf 1144031966183538774) (lf 11879702695) (lf 11879702695)) (node (lf 1794255) (lf 8486529186987256873000) (lf 1794255) (lf 1794255)) (node (lf 139104396091621) (lf 8781280757807751200776) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 417815) (lf 963864887921655852) (lf 417815) (lf 417815)) (node (lf 15101255833) (lf 1080981571198697536) (lf 15101255833) (lf 15101255833)) (node (lf 8389566565) (lf 9445426597056309575692) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878285) (lf 131954482806808) (lf 4093878285) (lf 4093878285)) (node (lf 35738221912093) (lf 1080949682676662296) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811344028) (lf 846775145632071692) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768189) (lf 1062934181703090202) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15503532199) (lf 900827139535339566) (lf 15503532199) (lf 15503532199)) (node (lf 8657575985) (lf 8412616103305648078876) (lf 8657575985) (lf 8657575985)) (node (lf 958565) (lf 108863664209988) (lf 958565) (lf 958565)) (node (lf 141304224686273) (lf 999902477678149692) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9740205152083657170950) (lf 3326269) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369129474381430828) (lf 1135033563021803622) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449862223) (lf 8264979109117012951084) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538449985582) (lf 8191147077034557440008) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5838675991) (lf 3449251) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 954865385248292922) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117010369560772760) (lf 1080989268317077576) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 991351) (lf 8781496932788888633356) (lf 991351) (lf 991351))) (node (node (lf 1302559) (lf 1135014318951071772) (lf 1302559) (lf 1302559)) (node (lf 103916399599773) (lf 9150593950447406153752) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664121374) (lf 792718200235491354) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345000124) (lf 8707863086577828479002) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828759099802173576) (lf 1035935128759353396) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 680003) (lf 7379454321087469649950) (lf 680003) (lf 680003)) (node (lf 131407143526599) (lf 140754065293380) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260675) (lf 999907975236206660) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7379454317793767399558) (lf 3162443) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751766673) (lf 1134990678645768216) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 9372062976718496792620) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762097385646) (lf 1062924286098440200) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 107212585435160) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 1144024266179592264) (lf 12953526425) (lf 12953526425)) (node (lf 14967070931) (lf 1117024664016584800) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 999876089399083020) (lf 2056315) (lf 2056315))) (node (node (lf 6509813785) (lf 1144021518340046878) (lf 6509813785) (lf 6509813785)) (node (lf 9298023808194401632412) (lf 8412471988117571960860) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843297) (lf 1112497971423395888) (lf 1843297) (lf 1843297)) (node (lf 141304358756543) (lf 8117459201921619902512) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1417261) (lf 900827140743299136) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 8412490009113151242280) (lf 127008023060679) (lf 127008023060679)) (node (lf 8120770601) (lf 135804450734160) (lf 8120770601) (lf 8120770601)) (node (lf 3326221) (lf 1071986461069115460) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597587) (lf 3178789) (lf 1071977664975962192) (lf 1597587)) (node (lf 130304812884109) (lf 1008922877850550356) (lf 130304812884109) (lf 130304812884109)) (node (lf 745551) (lf 8412616109902717845544) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 1153057309057876060) (lf 1941613) (lf 1941613))) (node (node (lf 13892968593) (lf 3293533) (lf 13892968593) (lf 13892968593)) (node (lf 1466531) (lf 864783497096069160) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 8265006138411358617658) (lf 14967038163) (lf 14967038163)) (node (lf 2056419) (lf 9445732839631948070920) (lf 2056419) (lf 2056419))) (node (node (lf 1946378253) (lf 139651064135806) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026797) (lf 1117019161089736806) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733455517) (lf 891811141637423112) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 8781442897289941483546) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1315079681447624738) (lf 954870334929666092) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 12819226783) (lf 9150395794262824747036) (lf 12819226783) (lf 12819226783)) (node (lf 15369789603) (lf 103366106153020) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002337) (lf 990895278289092668) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1237127) (lf 3506487) (lf 1237127) (lf 1237127)) (node (lf 1564847) (lf 131956428505155) (lf 1564847) (lf 1564847)) (node (lf 1925339) (lf 9150620980841263448104) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 693629113969360904) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (node (lf 1564857) (lf 131952939237420) (lf 1564857) (lf 1564857)) (node (lf 15101239497) (lf 9371954901322555981888) (lf 15101239497) (lf 15101239497)) (node (lf 7852433461) (lf 792710505600253964) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241361933) (lf 878294296783290396) (lf 6241361933) (lf 6241361933)) (node (lf 68723570810925) (lf 1080956279746527256) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 76973800456204) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 8117459189826991996954) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486285992611741450374) (lf 1035935128356700206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 8412670146501176623132) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852564549) (lf 7986610244) (lf 7852564549) (lf 7852564549)) (node (lf 141303956119745) (lf 8191345264005464424508) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 92918464454789) (lf 3440961) (lf 92918464454789) (lf 92918464454789)) (node (lf 106114751783085) (lf 139654084452478) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 1080969475228434476) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058063) (lf 846751501300236296) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14429659287) (lf 3375485) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 1135009370343440442) (lf 8120639541) (lf 8120639541)) (node (lf 6376104027) (lf 9150620998433449492552) (lf 6376104027) (lf 6376104027)) (node (lf 2040055) (lf 990868890010025996) (lf 2040055) (lf 2040055))) (node (node (lf 6375858207) (lf 878297595452440606) (lf 6375858207) (lf 6375858207)) (node (lf 106115557138589) (lf 1117024659184746520) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862871) (lf 84667764465690) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 846773492338098224) (lf 2089087) (lf 2089087))) (node (node (lf 828759099802173576) (lf 1144021519816441908) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1859779) (lf 8264916051025648255006) (lf 1859779) (lf 1859779)) (node (lf 1108012517094375590) (lf 135802974240838) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457287) (lf 120952453726276) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 132504104607913) (lf 837755302262030364) (lf 132504104607913) (lf 132504104607913)) (node (lf 8043744303020015894674) (lf 9371954891426951331886) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363505) (lf 8117459179931387346952) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85232590957989897477251082) (lf 107213927612460) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622809) (lf 1135023663994601556) (lf 16711622809) (lf 16711622809)) (node (lf 16846119067) (lf 1080990369707769956) (lf 16846119067) (lf 16846119067)) (node (lf 8523833451) (lf 8191345237617185357836) (lf 8523833451) (lf 8523833451))) (node (node (lf 6510092317) (lf 878307491728326696) (lf 6510092317) (lf 6510092317)) (node (lf 4362592303) (lf 9297915703657241051164) (lf 4362592303) (lf 4362592303)) (node (lf 6510338129) (lf 990888681219186736) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099733975230) (lf 9445624775231123537968) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33538393350157) (lf 1026927930309902400) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 8264952085320225423400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843262521384) (lf 129749620490291) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3277077) (lf 999907975236288582) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p39836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e40e688b191620f928a9c0810fda1fbc46d88dd100a1f8c07e800300a540ce2c4903287ef16241fb51518476029a8a7c0830fda236c402812521fd0fde2c2914f07ee113c211841f0aee10c42168fef1fea111477384a30ada055c0b390f91e75453e1fb844d0b123f728a6c0830fde23743f187438392014a1fbc74307ee11342288423083e15dc218842d1fb61dcc2b8815702ce3cbc2c28fd5088a43e476d480b917e202a893cedb1fb210cc216831b041602143f688db100a03fc181824303e219d433f82208e871d0c89351478cfe19d2893c3f708a215dc218842d224e11147728773094615aa893c3f70946449c1fb474387ee1144211841f0aee451a39bc7370e861aaa8a5c1cb213545261888714a28f10c421684a30ada15ac0ab877302ce3ce487cc11f21f1451646d880521fd450e45d88a70fea02028a0d133010544e63939138a27f15cc44f513d885e44ee150829f004544e609f820b226f0204899d05d0c4d44c634281cf184544b61208674a133073c84c43f7889a113c228842d1fe63f5c02183f72253090c05543f7889e44b42228ee108a23fcc8948ff1084610841fb867f1eda080c8988131010944c62228ee104061fd445388bb20ad14b60e080748a57070412d43f7885a113c2268fd7008644c4053912d08a23fcc21986730cea175c2ec876d0eea010c6e38dc90aee0fdc217842d07f6128425386ab05ae1d0437684910f9a0bdc26d43f7888a3b846e38dc90aee10c4217841907ee39d405a852d226e05b489987410a561aac060847ea26f036c0b18f35023e03bc59b452d886210bc29685312266036c07084d508fe1bb4355513385ae0ef437987cca263113c22882431fe544ae12180a6a253113c221912b226e44cc2328577086610c42169129226219ec3b98af30ae2026c33a5137888616142c48feea267110c2279133225544d64538836a267110c2268433085a44a4898867b0ee619bc1fb85851fa944c6226845109463f6a897c7730f8544b6227912b8b0a3fa2894c443224f11442bb8431085a15ac3b985851fd9449644388a108d2107c2875123802244862238096a0ff110c83f511f80f604c4040511d8b0a11ba88dc08720ba18922b9c8a7117515be2b984370add198e21c843f0ad9196e331865b0881430e370839d21851dfe370877ea2331c2c3aa511785fa077a156c29b05e20ab288ac86710fd444e041911188d2443e3fb8859110d44363f8910b80a6435e46787e491d3435c474510991ba22d2883c6c50de944161cb87ab079d3c6e09c8f1a86130a5407c8308a2070a5418448eb91d623a237ac6df05fa1bd2880c2cf079d43fe05d80fca1fb43cc041486791ba219a87dd0a707c943e605d808101fa43de82f87eca1eb02041f190f38fee216443750f188da239e45188db10f92186430886311cd210e4758842a1df06dc2ef50ed859e03d2875c0d908e2126a2afc6e10abe1dfc16784a8a1d31b7c37a50c18dbe4302873c4a30ad9439624786aaa1c71b2431b8752a1c31b7c17e90c0a1bf0bd41cb827f0791223e86b888ea1bb1b84382877aa1b70a6c1b082ed0d9a0ab286cc6e32189435e47588d0a1ab18ec3ac50d390be235646b88d4a1a31b243ab42b185360ac2867c7050ea9433614d82ed0559432e13d868aa1931fbc46e88148fb71f6c43050c78dbe1b0c86282c10de9231636f86c705e61bd23eec7dd118a1a3a862c59b0bbd430e388877e90731f7441c82baa1831b0437a50bf8e0a1aaa85ec6d1055d347e2028d1e81d303a416b50bb853a1b8438886aa85570a6c15542af85360aba85ccf6f0e3e3daa85bc385216b1bf4183c295060d42ce475888ea1631c143be50af87c634260678d0790d6306645f87fe8ebb13d408942a985360aa23acc75d0d261d625b7cb6f17fa0c9c6024c1585ca0b7c5fe45cb8d961d6a2e2c6e30376168c2ee43d18b8a1a542e543cd87a20afc1e64c0d983230343c68c149987330c683878b1a1142b636785c0877b0f141de82d6a157128c1fd48b190da17ec3ecc7d9116142a68469085214f22dc434c8cf10d1429616683c8893b1b7424e50a38456428615d909f9056235c41e43fd87b60ff2478c8f1105b230c41641e1836e17820edc1db0582078284ec1bd0b36177284dc1fb2133020c84bc255212b1fbc46e8830a1270294053807300e2039c1cf82fb20994246207906ca11f08d433947d581061fc43ea886907c942362d88624a117021428890898fe6421e45f889ca10b0f4c2de83e4a10716cc0e681a0a1030734029507f8c26110283ec60d088141ee0c886aaa0f3085c323507787a60f940d2907590da209e4538826a0e713dc355507189f6110282dd05b010701ec041506f83921024836c02f00a541ae0e585b9034141a611980a6a0cf0bec0ec506585ee0f3a831c8e3118d21c646d8870a0c303bc0c2504f87461c14827505f91b6201282ec8bb114e1fd282dc1a120b31fc4411c8cf1045415e2d98624a0ab141435c872c915722b4455505386fa0a5418f8306a0a311c424c504f8dc215843cf877ea09b1b8c0db82d6a0970e743888318a093118c05550478dc219b4822c1bd0bc5322616f82e51911410e0db85dca08312a406f84daa07f02240aa503d81120882679c6db0dba33ca63dc37d06fe31ea81dc045080140e616d831d0771) (ReplayFast.packedGroup 6 0x4cc8e18ee9010a0eb43fa88a7106e095c11180a902ae059c87c8f3ca38704cc02684310e2e470c545824908960eb454083cd0f821eac29b8a870ad611942568a82a38711448b4844b075a470c8e39160a387112c2118ef1010a1fd4453883704ae088c8e0d1c70151449e8b49127237f46f48008ee9026e47428ded169089e3bb48078137237d449e8b48423084204cc89391c12001449e1248133238602d401b843122d2013438b844b0846449c77783ad010a456c3fa87ef114e237441b8815226f095c0c3822302ae02aa893c451049204cc05a803722d2013439091bd238a055c0b3913722d2108489351c3a2d2046c8e191d12002113c80751d1884610848e091bf884610842278eed237e3f5a8e7d1cd2006115c7ff51cd88a2113c80851c38236092405a803722d2112c21191c31dde0eb404287f5114e20dc12b91cb8446472605591c782ce05328e1c11b049202d48b491c3237a0134390811b006e45a41248421238a055c0b39137224f471c893908d1e5d471e210908d1fb9449e2108423083e1dcc8469126a38b112c89451c38846108422891c19dd23f4c8dfd1b9010946f62108ef11fb646ee8a291b98fea229c45d908ca36f43fc79f51b5803e11028d9c4fb022946c60c881f4a35f1c2c0fa51ad8ee619d28d5c44123530f7c3554c0989de462a427c8dd109d300e604831d1805468617b83c6a3370bd41e45185803245b289bc4231176466c4538ead0fea0212095c423084240547789139201501360268fa90266013489b91a1230a055c09551a78022045a095c3ad234e10847ff90010c4e22d445c812b11ba22fc79e881510a6060c0c383430af60c0c7fe8445028e13d408b8011012203bc8d451a1809a46847d451a582423cf28d0c133009a3ea489b804d0842469c8c2815702ce0eb48d091a5230e3d0a8d0c04d234e108409591a0a35302b473e5185809a44dc8d383ad2309469e1009000a30b01348c2844b22f639f28c2c421230a468289bd137026604c47665137884610848d38faf1d9a080c89b51a7809a3ba48b4804d0846108404287f5114e22ec8d0c6272001464e45f8852a2d308040ff8eeea2cf21643fb5145884645a2026c04d02ae04bc22791451f5a3ebc0b391671e49450e211811f2285459e21086271166236c402811d21ff108c20f90fea28b04bc227844b084645148b383ad116a22ec46e88a710621fd412b822323263a0401b80a7015a45a47765193a28a113c8b383ad025e46128a2d193228945ae45f8818a28b04bc026815702ce45141d6916b234a04848d051a5889610847a18e410c4e00dc05688b5014e237411191a39062095a8d0c44b084204ac3138e83233f00dc056912aa33b236c417412b8846107c095516b809a055c0978249233a04dc8b5519d884610848ce8ead226e3d0a8cec4230842107c8cd862721f23bba8cdc423083e22cc46d880501fe090c8ccc303232f186411081f09133237444c5193809a059c09781570846108420f91930c4e3d0c1d6812122e620c446e880721fd465630c8674a327055c45a88dd102a0eb409980ef0305464618191898c3207d40108440a28b11442118421083e40547a28627024204ae8a288b2809b1144097812b089e112c210804d1f5a3ecc7d78fb10c4e45c445c8fab117e227420f8585026a14428b0c24301510136228812f0256113c2258421083e45848bd804d1d0645f431391911cfd0136097844f075a01348c29166809b4624210812f075a01348c98626809b40242c2804ca3270eb48c2404d825e013480451918b0a04ec8c7c8b9210e14428c4c3ad08a204bc09591610896108422284ef2312406480b8627116a2374418825704464636055801b23171864220518988960eb421091770ee640548c3c627230b22d446e883122e5460e2c88570a2c3092422583ad22c2237441882570446460605480ab22ff00dc05a517d9d023a14743917189de1dcc8b8517789de45c62c78570825f07e40fe8fae825704bc210812b0c4e22e445f889d116a23743c28249089645dc8bd8e61079a45c28bdc037015a02928b8c8310492112c20f83af04ae088c05480ab015a005c00d858922e239fc8bcc13b0a2145c62c4844f1d021e14225858d22e145de210812b0c4e22d446e887f0b1245d620b846ea2e7073c12d5171888a31740448bab0eba45cc0908f40825f10840958627117222fc42988b511ba20c42278451089645047788ecd1dda0ebc12b82230156005c00c9171023645d4775812f21163ab28bac11b0eba45ae0938eac8257114480a8faf075e112c095916b089e403c3c28249079a16240268ae113fa3174804808b22e713bc8b2412b9f5e112c777916111ba20c412b82230156005c00c80830fea229c42a91710236050c09590090eba3d0a8b8c34322df0c0c8b6c61903e945ae7d783af089e403c2bb804d0b1a40228b4c137010901367d781410099422e27d8112809b3ebc8458eef0896107c288889f113a226445388bf11ba20dc441881504ae096c2378223015202b4741804d0315422e211841f0286422a8b3c421201e3eb41008626a2cb15c465d91638cb61a1a8b0c7ef116a108431380831ddd457e237825b22bb44d44425141884245028adc465084610742bb85390a6e0fdc24090f4a2b31b94370856aa2af0b2435385dca2ab)) (q (ReplayFast.packedGroup 6 0x46445ee5189848646228c8c133075a095c111844b23220d0a5eec3ad0896095c11191831d1e46740ab81671e9e04845ee519da2ee02a43ce87a1197645865f38c5f02e6450e0448bac87eb108410088750c4e22ec45387f5009a0fd4857c453089a451477b43f5809a080421088750c4e22ec45387f5215e22d446e8831089a092422583f522e21cd40b58167075a451412b8d4904460c648cb50fba28a3abc09090fea15f115422691451df50fd6100804d08aa11341fa90fa90eb21d438b804d1f5611342298fe1089a114c22a90250402112c210824323063a2c20490a89f5711141008455089a092422584ef0c2e14e4299811b028e0eb47a780bb090211542268fab1d1e10747f24fab889645ec8c18157044643fc12b919d1009107620e80ef081242ba43ac04d1f561c5c100845508a6113443a90fb8492112c27785390c2e3bec124844b075a45143fa88a7106e095c11191c723013eae1008453089a0fd443acef7236e3f821fac201089a108420e83f51dba101c8c647f7a1f642321fac43108aa11342258fab0ee645c42b5815702ce1254100844d0846108420f841d22c23cc41d68137228a450c3fa87f70fda1894453885911b620dc43a880504b603f42f485f500060fd28b0c20122c13eae10082490896108c20f83ad228a1fd4453883704ae088c8c0815702ce43e47a747d5917e1f9a097c5b10fa904ae44c887e809b04ac7d48faf009a04bc7d5858523aa3e6a8ebc151012147562108411211a11bc8e9c8b511ba21fa8e4c22304ad01360958fa9089e3eb42288fb1025e013438b844b2392163422284ef049214e430b8fb3079a0edc2c48c5d01122b8230bd17102d6185a8e8c22118bd47260958ecd025e3ebc8b08f9aa38b033c8dec7e30ff723743fd51b7826e021284cc2232131469616783c6a31b42342d890faa2d30e8c3bf50158daa1aaa7a1c0d11e7f233c3fe4bdf900a236c432489391ae224a2a0c3df0c361102232c61d0c361aaa042c423010a1fd445388bb08424232095c04d0e2e04ac232900122d2080439090051e7e473c22287170a8246f40ab83ad0896469479e8243230639f45eec0ef21fe2d960c18547900a236c4094541888a46f42258fff075a473c6ef91a51e7a056c12180a9015600fc2a08577231915062228547011214e45b384f10a8212a45b2454797ba2f7c5f085470f562f8a79fd0050b1e11142778539075a051c79e811b0a6612042258f3f02ae43fc40288db105e204c12b8183044603bc8c18e7c9e7f051c79e80bb0236376c8bd91771cfa412c07780cf0ffa233c4198257044602a40558089103700640f64465809a113c232881b200e1c9c807481b809a1194228812f0256112c7a1815702ce3cfc8049015075a161409d8243237e460c40d915b1d053cfe228844b0e4e402c79f83ad0242090c8c18e7f039e096c41888dd100e46da8c1c037015a029a7a1c04d08ca04bc095844b22f63d0c8048e83075a460a8e0c2432329460e0e7841704b6457488e4f438e4e39fc210841721523f523ffc773230511960958445025e113c026871708ca403c39090131e86055c3ff91c0a38700dc01280ad00e51ffe1d6844f024243fc40288db105e204c12d8183038203ac07787ff1d013d0e22787212026111438b8f4323833d048dec14709ea46ee2c985389e87113c7a191cea333062c443881d90b220727a1c121089645ec74080bb01de3d0c46787fd224f0a9c0664f439066202430c91ba88cb1144097812b009a1c5c232815702d6059c89387211e861624090918da37e20548bec8dd100e43fa893c4450492112c89386171e8e0eb409090ff100a236c417881304b6060c0e080eb01de1ffc743461789de163c3b985330ad61b9423a84af09221f1c1e382bd0582185422083df0bbe090c33c46158c2e185435551279e8a0eb409090ff100a236c417881304b6060c0e080eb01de3a143ffc037004a02b40374465809a1c5c0958451025e1194390901509de1ffa232c4ef08ca1ffe222844b04864632232c44b08a2113c8bd917d09de111480c858f075a14e4299811b028e12047a280ef0176033c3fe87ff119e22fc41988170fce095c0c5822308ca02ac014805082570134893812b22d340043938ffc8257013489391c122d209242258423083e114409583ad026e45143fa87ed0fde229c46d88dd106e201440a8257044646f48c0815702ce46fc2c28f3f233203fa8e0ceef0e4e3baa8dfc3ad030d46ee2258423083e02ec87f810102ae0c0c1918257044646e60fa80190155458621091b90105456e453883722e5449e8b491bf224e45a402687170492112c277915b20023ba43909145075a40143fa858f114e14e441b82570446470422580b5006e47228add12722d2092422584510266470c7779015075a45143f788dd102a46ec05a915b22c216240ab8186a37745a4777804d0e2e00dc8dd51c3a24e013439091c522b704cc22884ef22d2013438b844b23860eb48a287f50fde229c46e8837102a095c111915b01514716026872108a2449c8b487170492112c05a80372376470e2778ef31de2163c8b891c70a7146ee1d6813309de112c8a287f50fde229c46e8837102a095c11180ab22b7055c0b38187029a456a893d1690842449c8de90011dd246ec7e95127a24e45a42258423083e) (q (ReplayFast.packedGroup 6 0x431617a83c6a15f186c8d8509f85ae010411e80aaa0970c0c0ab83f4932b13ec0b389949e533ca475481231da13ca608f81391e513eae0e780589c231f8c3f7c8dd0fdd37fe1db871f15d537d61ee8440988f3e7c38f8fa6988b0a7482548bf93fa28243c68a04913b227445f886a97bb1e742568532932b044c463c017014922ee387877e91733114619878d188d07960f28440916b08fc16b48b38eea44b218cc29d07360c6243ac137024204ec758485384864122402c979133609344ca466b8842107c393866a8fcb161c2884475853a0c62211c2430c3207ba20ec805019e236c3fc40bf875a095a042c61903e1015e23a86aa809b013422680bf1f7207f4042804d089a02fc22a8fb908a63edc225842100ae04d47da841d0e2e189c45a88dd1062108c0b3811d1e4d108e22284ef1f7609248b88fbd079a0edc2c6909e883b046c22684531f6e13bc222858d0a71015e042804d089a02fc2298fb7083a055c0b38455089a3eec793844b084600bc20780ef039e015c8be87e28847467c731441d810a013422680bf1f7210742118fb48cd7463c31344238842108c31388b511ba1f8c226844b22f6398c30bc1cf2121108e226871f1f7a11542268fbb08a63edc3b9844b22f6398c6d18249084602a40558019008218640f786790112076c86281c90b662dda211c44d08aa090c7dd441d889a112c22a8fbb08a63edc12484ef22e211147de83cd076e16343354085809a113405f8ecf0262013422680bf1d9e3ee41018084845b231c3474085810a3e7205fc04d08aa114c226844b0842107c05f822d203640948118727027608041d68627116a22e446e88bf102a214c44e83470686144c20e815710e908b60268423045a07e41d6844d08aa40a4225824323063a340e7825b1066233c3f29090884708b405f804d0c2e11340b38423105f048409d8f488847185c0b38157040211342258421083e22cc2118627116a22e446e88bf102a20c4429889d105e144c1d6834710eb03240c1482f875a090c8c191731d11108e1d682010896108c20f87210e4e40847a4877310ea03fc40288db105e112c45d48759bee0c0c121861910e922ee12b825b0446073c8c18e889167080422a844d0842407c39386271166236c40291328c2f04cc30b48758cf207d40c8818f0bbd213600b81188c2f112c1d6820108aa1134210884d0c2e112c8bd844d0e4e3a2401783ad0402073c207825b221620ca426c44b22f60eb41008421203e3a3c39391868c2f189c45c88bf10a60d0c20ec30307eb090c30c91b8845b02fc0268453089a108c210822d20363bdc89c9022845b013422683ad08aa0924225822d009a113405f8455084208041fa815702ce10743938627116622ec46d88a7100a1fd487d441d9bea37c477a88751e910fd6026844d08aa02fc1fa82490896090c8c043f58846108480f91391df502fe0268453089a112c21080bf0aee0fd420e8617204e408c39083af0402189c45a88dd102a20c47d581570266061a30bc58d017d10762c980be87eb15dc226824908960eb420e8ef903fe04dc1fa9144883b113422a8577083a163c1d6824908961084100861702ae059c5ee87210c4e22d445d88dd114e20543fa9145237e20de0908eae8c2f0f348c08133048640b43438721175a14a4662441d88a61134124844b1dee408c1018137075a42bc1fac7f50fde229c46e8837102a095c0c3822302ae460205fc04d07ea02fc229844d0896108420e902720461c841d782010c4e22cc45a88b911b6237445f88051062214c7d581570266114c22a844d204a112c1a1861709ea43fc7a54617860611148c4441d817e09241e68617075a07e42268455205213bc222844b0846107c335815702ce3d34090841d0e2e37fc1a180ff20be21326ffc30323111076090844d08aa40a4222844b0a6612047f180bb083a467c746466b8ae23844332866b1406110230bc4ef017e09241e684210402185c31388b51172237445f883110a604cc6ff513388aa113487f8f4e9bff0eb422282491bfe46443434dff9bfe2b9a84fc249239238462b880a90156006c8b2916322c137fe8a18c5e8c2f111422a844d08961c5c39085390a6640b408d814709023d447f380bb083a467c74840bf817e114c22684211dee409c81182030e4244cc85740bf88aa1134124844b09de0eb405f822d9bfe380c77c81ff228a1fd4453883704ae088c8c0815702ce21d47a640bf875a115422684210402185c0ab816717ba1c8431388b3116a22e445d88db11ba22fc45388051062214c3fa914504b6095c6a58eaf024206ac22a8423083e0d0c1a3829505ba0e1407e80bf04592f7677e8e111c1a21d47a8461784020eb41248455089a112c21091810ae2088c30b87210c4e22d446e91a28c2f0f34816866523a10fd6026845508a61134124844b07ea37fc70090231c0640a4277917102ae05ac0b38f4d10ea3be422286170e6a0c648c4487582420eb4211841f03fe45143fa87ed0fde229c46d88dd106e201440a825704b603f407f818303560e1405f82e7045b0aec84f822c87eb013443a83f50842080431388b511ba20c440a8453089a2f7409983ad08963eac0ab82570306088c8c180ef1d153eae1d6917b22e63a2a5eec4450842080431388b9117e214c45a88dd1062115422684ef1f56) (ReplayFast.packedGroup 6 0x3bc04087f121ae4b0e0e68058a583056c95fc4e901f94af609892bb8c06238a95cc5930a65491e0989246a52f04c494b524187a6490295bc24723014ad601f804105ad44e60b29138a56741fc7dc52b188ba0f6c83f488d911a21da923d247255f00bc84052ad8a8e0612955c61520e149761ed925ca553011c16b52a78176033a952c1cd009d4a8e4379167223d4a8624f847ea53f101c94c529d8c1a41c294dc7f110d248ba533c0ef14cd4a662d8927fa4fe020294bc0810fe24a5686b9080a523111c948529383de004c04b5291842e025a947d0f323b94a3660c87f2a5170bd40ec5239827e02043f88869247144ae231912aa513063c011528788aa17441f7528583f64a0e2dc9281810649fe87983e4a4fb184493dc60f0d5549962219264a4f307ec87e9234a4ef049404052758da20ac2939c19716e549c60c885c6a4df44cc3558611088149b61e98415248149ae2f88b7ca4d316941f25267907a2292932c6470c961d14344520988aa4822931d0d90ce5498627f8317022d495e20a9256a4bf0844323525d8c1a47228a6c1fb2299496e8868082a4b3184c10881eea4af07349059255a39e014a929c1fb0105494627e86aaa49f110c321924d8e9637d639c91331bea1aaa921d2430c2d481622a85d12409492e0ab9249824a47b2923ce11010149160fd906f248738440415241827e121c820523f8fde459291ec217012548ee24380cea47316e48ee52378fe221a491ac407245d425e84b8086a46708f40ec52318e8a190a917c5b907c948b624383e2a4571c5c3215229873a1c443c1517188aa45c2913c59b0bb9489621684390c8d488e8998440a443183433e8646a43f202c215521d8b4a191a90dc1cf082a014c8e783e2a433138c080521789be143a90ac86f2427459c04052098b72101c904521190e22192907c081241b1fc4434920b8b7210541f2520987ca1744432887107e5481e1cc8474a0f741ec0f9520580a60fcc43887e0a3eb47d48ff52038ee615aa900c24303e947fe05d91fd825203f28fdc7130631039607080e5004547e63678492a3ef1c7c31551f597be47728f9c5b30bf541c622f9070a3e316940d051efa39e0f928f6c0bb01f947ae2168090a3d3225c28751e788ba010c11180aaa3cb138c07f48f5909623d28f1c62723c3109c28851df802607ba8eec48707cd002e82f84e3001603f28e6c13f010d470682f84e30202002e005883aa323138c8bec0bb020145c62e883f2a2cb04fc040516389d2453a8aac2030105446e22d83faa21710e40f750f988ba010c89550f589de15b424a83f108123e72430c8610e5943ae22e80430155074e0e981d505ad42ae22e80430149424e22c909287eb118c1fa509389de439a458c3d31161414601b9092a08301ec87a503980fa43e24cac41522a9238e03d911a91c31b9482048dd889a45f246dc44d22c9235e2269162825f0f4c09748cf87a64642459c4631165233636e90ea9197116485543e387a60f8a1f3c3d307cd0f961e983e486170a541854305852a0c1224cc6dd0931232636e90508dd71b5c375449b8dba126a3b5c6d90ed51d9e36c87668ed31b643b4410380fa040a07dc07d01f5040603e810081ff01f407f43ef87aa0fba1f9c3d507e503f603e80fc87e30f541f848c386fa40e2040c07b0101021e03d8086915f222c88548ad88c64702453c4611329222e22691cc90c7117c8b8484b90c6212a41fc8d7107d1f7e46b87de90b3235c445485790b2215a407c859101d200e42c8802907b237441e47d191ba1f42410c8dd104122564568894911b22b44464035918600d2116c8e30459228e47188e0908b238c4224855914e21523e9c8cf0fa521ee46788ae90e7233c439483b91b620ea3e7c8db0f9d21e646d88a28d1f2334347487791961a3a41fc8c90d1d10ae43d842a907b21e4215483b90ee10aa15dc83f05751f7e41e82ba8faf20ec15d40358fbe00d2006c7d700191f463e8800c8fa71f4c00647cf8f9e00328edc3d3082a4632877c6e321dd42c637090b0a1bf1eac86f4c1585d2305284ec6e32139078637181e0a2af1054842440187b610021fcc3db07f140ee1ed903a8ef71b843bd47838dc21e0a3bec6e10ef911fe1ee847e8f031b843c040c38542030a2efc6e30bbd411637190448bc71b8c2f145db8dc6176a821c6e32085177637185dc8bc31b8c2f043ff87b60ffa1fdc3db07f512a637284a8a287118c8a1469d8d3a455a8ecc7af21c133ce36b8cf2a3ab120429a51d180861174834514f80f6453a0f3c01d03ce045a8e7c8670fc5472622d8440a26713cc89951b9882a3e728dbc45921cd1ff646787fd019d46c611b82d69183229c46046578ec2195a8d1c463211d45462319150a33b16cc3155191841204ba01dc70b03e500e601c803aa31f0824041517d80f645f201dc03b05ad429e8538624a30f00940485173880a45cc23547eb90b21faa8bed16322e721fc3f78080a2cb102c2355163881a11aa03cc1cd212101de03b800f00f1458630c823503dd45163938510a0c70aec3479063107544a63ae80172251450e0208245014d44e60b182d6a26713c4355512d89ea051c3ae81150022005c04b81e30155442e8e7845308aa409287dc0f300dd20de09b883690830a9c06848198576218c420480791ba201a3eac7d51031)))) (q (q (ReplayFast.packedGroup 6 0x940f5811b015a02427d4c5b920d63e7683a83e48fef07ac5c587f71ebf11149874f278c1a19d23fbcf9d082a3ea422e83db03d604d47da811d1e4e3e748c684f51716110430083d303d6046c008811703d241fc04a8fb9015e16f47af81fd0fed46367d483db03d6047479381351f6a13d45c5845d088218047ce83d30236025c0fb8217231a3ee27d4c1eb02362e2c7ce8fa92566025410792f6a56707ac08e8f27026a3ed408d931500221d745c584f5002a3ea47ce80af013a3d7c83792b2a62b3e747d481eb02362e2c0488097015e4bde7af906f25ed4c4e36882aaa6231864900530f826a3ed2986c3e510da21bc41387eb261706840028052a613055c0c1506f881241ba983c0ad24794c163858474a607111c91e5301a0ea0682974c0af25d14bfe1c290a2a5d3083c97452fda3624bee0b480a4a5d308cc04980a7086600640f7506fa0de16f48f752e390ce0f92962c4f925c546e640c88d898231744608512f8b7a0f9a6cfc4a707f5097633f912e83d72e2c6cf8f9d03d6009412e8403015a3eec2038fa8a1f745ec1cf9182a0a311840b5917a84bb2e2c0f580251b3e09747d480ad209710647ddc45d007a0ff482883fa9f6f00f41ed84191195368e01292c484bb2e2c0f580251f3a097405692f51f6e10ac7da8445028e0242215c487245a227490b425d9e4e07ac5c58da3088a10ac8c182431f3a3c9c0f58b8b1b46111421580ad004a024c7dd825d000a4822215cb8b03d602b4012809300fa3e741e9844b08c2118c7db8fbb115613a4405842b1716180c97b4da3971607ac0568f27017600947ce8fb502a248b4271809110ca10b482f917b02ae03f212ecf9d1e4e07ac5c5917b04ba05a48258fb684bb2e2c8c180ad004a367c6d1825d1ebe07dc87ad23520ea41aa12ec03704ba43ec8d8504ba5d23e720f5d1b903d5368627784a30b1611043e8c5a10801162e25185dd080107ae5c592fb0fa2005400780111f6a11147ce858b1f5211746d08f27028e13d408b844120fe07ac30c8fb9014e3eec2de80af07ca3d7c43681fd0ae63b3a6d0c58b1f5211745c592fb0fa2003c73180ef1b423edc455880921ae4bf402c4da18176162c7d4845d25f61f440078fb51cc603bc97f90f50fc64b0a2c5d2fb0fa200445c58fb5088a398c0778f9d005e42043f187e710ce45ac2c58f27028e13d43ae8157030a15dc6d0458b8fc6201c5c592fb0fa200547da8445209622ac7db84ef2316162a97dcf9d1cc603bc20a8487245a4be6435886f18321fac6cecd9d019d4b6e017840925f11f467318f9d082a1f428eac5390a6a1b2c38386aa9b3b000c02847d197163ed422292db1e4e051c04887d109ea025c22e83db088202bc7af8e6301de475402c8d9d016e07a408b51d59716024405781c91ebd36765c584450fc61f9c3fd916b019e36748ea52db8fa2010c22e8fb51cc63e7497d92db25ff0f6c5c5844509de1104333c4ef0946163420086670ad54bee7318f9d25f64b6e7db88ab1012435c20a92daa5fb07247af8233015e029a97dc0bb0fa2010c22e83db1f6a398c87a87e325f64b6e731912981de4b0a87ac4ef171611140778f9d0ff6219c0678481094616342b585330ada0e8c85891570e8a3ee23e8cfa917163ed487a8fb708c2162c3e8814702ce44a23e8cfa91f3a398c204802f21021f8c43387fb01de0f4c793807d01761f44066819507c943d67ce8e63081200bc84087e722d61f8c43388071716111407788ab1e4e051c27a8091015e3d7c6ce8da18a6a12041f14d9d8aee164c96d818a915702ec960458b9cc600bc7ce840921021f844388fbb08aa0fc424a83f30baa1f9c8b587e3100e1fec7da8b8b08c213bc2c58f27028e059c87a81150aea163c43bc711073a1df22c5cfb509de118429f8b8b088a398c0778f9d1b3a368405d80cf0902122c242858d0a6615b42b5815702d61c143be818501fa1e14276858b115621da97dc40311954be684091cf24594bde10b8fb8a5eb11840b3917aa5e702cc978c21d01251f563ea8184a5cb00bc20790810fc221c48b852e38c3a1102962c0b3041e024a825c0bb0fc6201c96084611f6d3b3e2de92e697174b8c1ed8ecf258a00dc0988b8b1f6a02043f984191196421c7db9217090e3e725c5cecf02624b8c22e83db1f3a4b947af81fb01021fd42b9904b09ea41fc7dc82210b7a4b9c7dd861904860f448c081f1020e2e2a825cecf1f3a04c4971845d1e4e053482552ef8b1a14ca976c4430c8d4bae0fd80810fea209c83552e9a46a4824432800320be4b02973c6030c494b969629069806e41a2971cf9d1d9e4a8c7d452e181e603c416b52cb8fde447a825d2cb1f6e367c6d1904b1f7246ae27784430b1a14d429c8491091e1ce493e91aaa0973b3c05d85bd0412021c3fa87ed0fe215cc82f886925820f9c7db848109de163429b87170c52109c301914f0202412c7dd51e989c64b042bd905f23d14b7e0ad9038a5474a8c91a52dd89de41fa96dc3b71f7946c605291b1014d4b6640188a0a5af041c0fa52d5930217cc50b52d382ee033a122c245048e0b5a45ac23d11694b460b4816b05ad46c61cf91b0a42f15ec90b5069816241a2967c45d20fd4b360758184a58b4b148dcd1b91cc54b2e76792c982b613a481c52c59d9e04c496252c790961a3a962ce631d9e) (q (ReplayFast.packedGroup 6 0x29c49a68fd894e3103446b930f20d90ed61348281076a00f49a5465f8afe3edc7f843b587a23f8c13f827504d20a041248dcf1b963f64205844d157a193c33f8ff90b1211bc442887d0fb221c41da85cd0cbe0fcc2e9c029014d0ed61da8af115662bbc0ce85e5159e231457a43b5838201b453885fd0bfe174c1da88c509962b440ce8ab8876b2c3c5648ae914ea12cc1bf83b5160a035c8514a718dd229cc2f28b0915c629c43ca878f02ea2c6458d904f152d29ce1f783f3158e2b9453980d700660dfc8514abd9fc63f642058ff70d0607842e88ac715ca2bc455e837f00da29cc0c082e31616132c3da87a9097e2c7c5908b2315f60ce466a5205805e103c9025431888a051c8c3542f827646fa3ffc45f0ffd50b68448086a8574dbc8b2542988ba221443e88c110f2155c2a88157092a02ac20082230b9a1962a13c579284b113c23643f788d60fdc237542388a2113c7f9532588624c923fbc87f10fa2204433887121ae1fdc1f2542188a211b28dac30f03e10c4e27f831323694e2e3068443268222ec22052e988224e2c9e051df815e08cc8ef8093001e004c88580a6a3bf08cc216843323be4ba2a0fc447043e0252a0ec3ad04b547f627191fca83704ec2bd84df2289506620983e2a82f00dc0569415a30643ee87d9378a8270c3c0f95411888610fc317853aa81f00bc1f9540d88420824312540b90de1fac02c54098272484e28892131141501e87b8080a80b1d1c3225403a702021aa00c4ef265f110c99752b388864aca464c0d911911d9e37c8766a5530b7c3754045808a4aa2991c14726454ffe03382fb27fa0b4c0ef53fd80ce0bec07a53fb82ce04629fcc3cd172d4fde04093f5889a4f0a9f9c5890b02408a9f8ce77082e3f8a9f7c4ef08b215aa8cdc27d23350146017840900a14fb60168838a7b711a40fb8fb4a22309ac0f74b49872a05b416183ca96674f6c59980c7169132168888080969303146424b3396922cca8e4c3db23912d46077818a96932d240658b508b33166483153eb808611741fd53e985ee0f2a8dad1b5022d4f9e2098468a7cb100c23550ed85ee43b41e553e384ee0f329f0c5b924fd4f7e3f7887f27bb104423553db96662e5c0648ba8a7b302ec89353d7827a4f561028086a7a71d443a785c0a7a31acc37553cd8a461b2c3a953af8ac22e1e1d18780867b11140a5809686570cdc19e832b19012e165c28c5517060c745c34c55970a0c841938c4a989302ec9d78100970b2e14624833318a947be8f793cca79f445423453cd882601429e5c21303d54f2620884171a314f1e0e58c38a78b202c44153c38fde21fc23553c18b6210441f253bf8cf64d129ded075034d4eee03581daa7730a9c0e581a6a76f088c0e58254a76b104493f53b38dca1b7c26a53b1804e008a4cac3d313294ebe40587f3010d4eb636982aea757038401153a9a2661d042488536a74f0e7c1cd916ca74b1be49a4872d2747228c47653a1892244ca9cfc54311914e762d98c1ea73721fc46d5397a72e4e6473884071cf94e6620a840f1fa54e5e208840b082e39ba9c5d11508d54d969b2846a9a07340c9c553959086237a9c9c44d08d54e4637186e10cdd210609380bb10814e3e21f8431012e4e3600981f299af10442d88cd69a074e3462085f51a054e362fb85f118714e2e6118cd70be6338a9c2c3db27094e2630184511075451e3b991468ab3055c24a8558a70f080c31353858086232a9c1c13f22ca4e06844850ea6ff4db4202937d90fe219c916453d8aee14de29b84310a794dee21f810f03e90c5618a83170ef9419e03880730366419a9bcc07100e606cc97052f3804a4bca9bbc14b043202528ffc4e323fd4dd610b93738c2607ca42bc85711414dc61f1889d0a1d4dbe887846ca6db101498b536b886610c41879369822e4d9e00e81f287e300bc1f85365a22a0f8a9b1c12d01014d86007801709ea051c220811703d2025a9afc07100e6036c0e951eb804a47ac8c1535d861e045a979c44725e5193623191828c8b1914219864ca6b719849acc1bd0bb906e6011913b03720b5a384c7070e1211029abc38d0ed14d562028468a31b16cc8c6479f8e0a1e7c3a953538e02440a9a8c6b90a161cb29a7c35f07954d36021934b88ba029a9a4c6f90ed14c7e3ce83a10cca42c266fc65d0f0133661b682ac99ab1acc3c7931f0dd530960838318984333546128c210bca307a66accd90be617b466a4cd999be17a466c53478842220423553458c1a19229a1c7050efd4d06277845f08814cfe22f918aa67b21fc3f7918ea21b416c0418005221948fe91f887ea677114423553398b66416a99bc57908cd4cd60179171266721c443e88d6a6630e8c3c1532f8b264aca996c6010e2e1922995c4392653198c2b583a30ef94c9e277856ca64b10fc323532389ea14d2990c03f07794c7e86983b8a63b163c901531b891e124493e5319a2ca443c98b520388be480a93dc64d0c8e1c1c93d47d38fa61fc298bc58508d14c5603c88db261f1fac44352f78ee615ba3fbc7f707e54ace3a2853290e721cc44052638c1a19f411d84632286498c3235295a21e02022b6c4610ad94636312905d01053ee646d8fb5a21e020a7afc4e310792e2e01788db252a22023fbc5e9212107ae5c581eb1ebe1fda731c17104ad1fde5c587f71cc6) (ReplayFast.packedGroup 6 0x52040ca4ed9a0c2443c8e64e6d8ba222c20cac19510fe11bca3e93931f6506560ca92cb1db136ce2e88cfe832b3ef46d981951cda3cb422692ec9e5b3cb443f88671b66065473684191f4e48d47d94f2da7ca36ca6dac037004a02448f5842d21f536ce7de94831f8a3cb40ca8e6d004a36d46d9941708c23f2c9e2d473278a2cd2a41c1eb290310447d3547f804207baa3ec1951cda15fc7db8fcaa66f116422052ed88323eca7e2c1951cda02b497a8fcb25da460c7e29187088a111c0f585950afe2bc4121868716193f160ca8e6d25da45ec01280ad006e36cc6da918326f2100c97a8fcb0236051c7e2842b1f4d4bb60ca8e6d004a02b497a842d08c6024404981eb028e51f42ca8af1161a085c34351a988d2449643f88672109146628c8440a1cf113c99b4fcf8c264bb20cacfa7032a3b640f584131f9e3f46098927e9f9f065476c8fa703d6104c94b802f1f6600a47d381eb08263f443f887ef10d221fca0c846f090215fc2c28fcb1f8a198c22185b11f9d3f460ca911f1db1302626f851096971f7446f872c8f9f0f748d44707840604ba0cacfbd1f4e104c8928fc5088a1c1c2bb857f1f9613bc0ca8f2d028e14d4240941910de1fac840802f1f6611840b390e6832b03bc7d380bb023a06542408d09283106567d38413224a3f1422287070afe3f2c08e80bb00fa03bc1e98b4b21021f843f391ef0f9e30640ca4b4b805200bc3318fb28e0f3e9c60493e710fe219ca0c84811102435c40391251f8a111420980ef210201640148001005e3ecc22e86631f961c1c27a8f2d166b0474455470787b6219c7d3848107ca11141e98db51b661104300883d09d23cb40a3853b0a6a1c1c7e883fb07fa128425b85a10d562cd436680cb16953f467d384cd0996455c2f98fcf28222d7a331c3db08ba13bc2c684a30882198c2b585330cce05ac8584c09a24a3f14222844b089e11342288fcb1f6630247e8512590063e9a6cec0af22a1200e2c28413090e03bc09a91250fd6200c6ce52a7823a4a9aa3ec1470b0a3f12a3dc1c914e151e644c91090a1e109c3124e118c2e38448aa547787aa137c229883aa8eb15843bf54738afe11baa38c61303dd51be0778b2ca8db21bc3f58faa832b06540665323888a4c8a8fdc10f23f54c0698083e4a8d707dc0f75469806e02c48a848f583f6021a33bc3890e020c1c47a87688ce319dc21c8670a8cf1e04861839706ed3ca637e872c90eb21d479454658a8a2322a31c6d305595186310872aa8bf0bac9e842ab8d9a0aaaa2ec1251e914aa635a92a8a8b70e843c054598f16515e37c876aa8ab1bac39694539146234a82cd059034951463a48538a89f1c043b5544d85de42f2a25c3950795511e17986c705550d161a29193a3261fcaa22c6d32199510e3a88648a737243c0115379873e4de284ad09504ad477e12d9095a12a021a8d8c6c30de92c1617d82d68cbf0d8c1e6464d829614e21dad1df160a39dca218b051cee197c7ec8fe3288a46c47f883b502ce3cdc08f80870fde4e6a1dacfe3288a511c3268b051cee46c47f8803723be0ed47b7886320923fe41118589076e11b4a24d15d04ad46c68d89447960a39dc226865f1fb14ede43f87ef24a519367f58fe3288a477c5828e77076a3dbc830887f110a1fbc89a91cd1dc64edc3265445a3be2c1473b83b51ede07eca21cee32883090c326543b84260cf205fc1f9017d2c16582943b1dc550fe3a786aaa7db00ac9f64b6b83b62daaa1ec043004550d60fc941c98130f6c60450ff8426025a878c41708d541862c2846c9ba310f433c4bdd826a4182582d435076a3dbc0e48fe3160a3f64017844d081a014c3f187e121ae201c438888107e211bc24a85770afe43fc7f84b05a86a0ed434585931fc6010c1ed8bdd11963fc4227857f08ba0fec250849507fa50d46e890f10aa6055c58250f19fc6113c8784dd1888a37346e884dd09d2110479b85a1028e4752582c3b5160950d65ee83b51ede07247f58fe30b0a29c47ec83db08ba010c1fe83fb092a50d443e887911963fc426f844f0aa6055c582cb05015550d61ed8fe3284e232c7f8517788ba010c85583fb02ae12542a94bdd876a3dbc0e494351fc650ec5ee8ee2a1ff43fc9934bdd8aee100c2c4857f0b0a3fe47f88feb08c213bc22280ef00b21f8c86b8807110243fc9938bdd22ed43fe0ab81671e6e047487f846aa8770ed47b78fe30392012403f909b14e2088c7ec9439816a4d32a1bc2f1055150d620183b51ede07247f1943388de50a644090d727e303bc02c534b81de3eaa8efc3b50d093356564846e8cbf33547f180ad0832197a572c6190cf1197e32f8ee3223e1fbc43f846d089e2b928dec44f236315fc6e5cac908d93356021845d076a4d3420c83fd160b198434243b5960a3f8c66a8b0508060ed46e68dd108ba010c1fd84a71b9602c403b80f32361428e02188852852230421386529b9f128c9f74dcba7e22c1266ac40b1fb12c7e11d80af269904ae0958510960b2c145788ee2963702bc04a4b19887a008a582cfe3223e2b3c3f7845110fe3fdc237867f0b123fe257dc23b26992bc610791de95cb4e147f84acf88d62b26965887e958f00642e283fc957b00f41fe459b8b36176a02ac055237a033254bc1ed14eb007408b4a73a18619e21dac269050207047f183b51cee))) (q (ReplayFast.packedGroup 6 0x36a622a83f09b3700bc3fb4d918d02118411d860d2359360ea5594729aff390c59a8e8a9af3113c6b9c4e9107535a627184df1e95356e230803701624bf207fc4e902b603fa6abc613046607c262cc5110a2a107c1f084688fa7184c11991b489ff0a6c14e837887d70a8414e8116868b15fc81942b7880a11aa01ad4b300690a662029392806b00d414c8345056e00d410883ea868b08446bc42b7a96635fc1088034856b055c3af8556856711840b380a504c202aa14cc21500690a5e27f9250806b00d414b82b30532169414b949f0b4a35a409b93b485670acc01a85a5052e0ad43a884430b4a0a5c15b85a5293d0ade1e9807b056e355c08f8e0d0fa649fc0ad8029080610146b98d82856f3f2c240834485670acc01a42b5a93e35e2159c5a5052e527c6bf416183e6481c0f7403582c237c414b8035053335e462c81ea806b0a5c1f5803518b20a6414a83d300f6356c08f8e0d01021f4c0ad87ed0fde00a46d4905f10fe040420f846b22e6100c4658d9a806b0a5c1f580f709ea316415b82b505660f4c03d911f02623d0c3f887f30fde1f4c2408f3f22d621fc9f28035265e06521f5c299052a0f4c03d8d69026e02043e987ed0fde00a482f887f1f9e360c1f58d570202107c2359173080635ce4658d7287d702043f7887f1f9e360c03d83d30fa600a422184f5068a120499786631b2235cc2c493f707d64d527e7c57f284920463f788109c3b10442374e1ba22a11ba70ac613292135fea418d7e9be3058422194a09bc3184c325434582623d0a0b0c34502c237c26d2c4311ac710fc3254161a9060582628c4031195204643f942682c30a6414a83d300f605846b194851c1a02043e9815b0fda1fbc0148e1520be21fc080841f08d645cc20188cb1bc1058614b8d7f01ee0adc15a82b307a601ec09880810fa61fc43f987ef1e7e45ac43f93e5006a387433d94951c3500d62c483b708de11b40c38405089e058401a8810868b0a5c322871718a23f3ca418295052636941a28d7e98b307fc97691930105314614b94830c8a1d446bf81fb052a0a4c628835518b137c6a418df0a757110c3a8853aa68715dc7ced36f0101388625086aa9c1b0a6414a811f294d37e623080aa9bb310b421c864a99ab162466a4d678d261a7c2e34d5f891e14ea696c6e501ce0b5a689c74726852e76176944a852f0a5c33e8613046607bc00c8dd9173a359c09880810fe21fbc434887f1a2652547064d13a41634b25cec299052a047c04087ed0fde417c43f80fb2582055c05584611c4252546fc4297852e184c11981ef032200640f88293173a0a1c68985c70d261b243688649085a110c6af4d138526191c322842d08861c2c86d8d5e973b0a5c309823303de063c0c8801903e23764149807f03ba0bbc7ce85c70d92192422181551a262e727cec2930c8e191421684430e16357e0558d13184a2e7214bc2330c2646d40f7819103e20a4c14b8287069e0d341a486450c9216942e384430d8652145b68b9f0bee49fa14bcdd90382357c2d282969abf0a4c3238645088652149d54d13826e04e46d24297852e0a4c68981a31abe209c08f87f50101344e14b829303463e7441384130fea49dc68954858272047c6b14f9d852e0a4c7ce52718c2649c40f953ab86b60d545ce4f9d9f3a068a092c12501f5195e22b8656a6c300dc0e980652755381e36485c69bb3381c834844b08ba38342dc8dd89c1b52140f54dd9a97a3762703d4990d0219f4a568751088602c4834844b086e10e422e84610c9616946ec8e07297a38346fc84070ec249fc08d85390a764d8425f8af69c0f381ca5ec8db080a52aaa4cd499295b520ca5e5477a8ee21f26b3c233236a359c2dc94aca97b51a470d94a91be152ee2d287170c89519e8b2910f20c1470603e91c0801701f40055361a1ba519a62ac44526c10cae1958c54a6db11349b651ef882647ba624c12518914cd620b9334a31b08248c651e9824647a22c5c4590b15199e22c8666a733105c9cc534f85da4d3a8c4c46323113ece10a8fb29f4f111c7d354b9872a4fa2a2cc38328b1513e1c4944ea6ef11149bb535387124d4a950c4f7254146460949190a14f429c1f2544586be51129d6c2f1275933663668cd8a96f10e432454b5880e0f92a59c5b9293d37666ec8411296352ac23554438886510aa57c40722e152b6a4e8d5ea95744541f254858b720814a428082a9531044971933aa94f020487b80faa94b11641ed92dc868b4f5c09e81ff06893d0e14c82931e860202a51c7511f95528630987510c95527e92981fb290b1fd44139484a93b10441f2949ba22a4ceaa4cc4430ea2525e3098648a92b104499d549389be154aa48c30f26ce0442a47c8790aad4bb60ff92eca91b1b442e048cb87b6232a971c87f0b724b8aa45c2352369522614c829524311f4e14c82970fa60202a41c299052645942439482a51f4a3c8b254878b0611b2a42c29705260692a41c13f1e873d0c3f85481a76e11aaa3ec3d32081003660c800ca82f161428753e585320a4c9e7c0ef01994bbe14b8293033d4bb614a8293026e0eb41a052cba6fa4c5a8f5c44d081a503a8e6c1fd1d9d43ee27792ee9f9713d40a4853a9f8b11449e79234885704d42154fbd841a0c3411881ec9f67184c18681f09f4f087c0494f2d8af6137c9c141959f7a) (q (ReplayFast.packedGroup 6 0x136082804d116e35347028d7d210a20cc43648b7809a4d8437086e5020a53140568025116e362c6bb844d0206363c30190850b7a21a4853888103ee51cc23380931b0e15dc21684310ad522de9a38025015a4d846f4844d020622dc109833d2596386245bc2d1058a36c41e383ad0d0a2b9a0f0c7dd11a1040e23186e10dc6090c572404d820a0f4c02681031d7e3e1405694411f0e180c842886510d6421c0f08f8308ae22dc78c9431294e3e020f0c603004a02b423092f522f63c640ab908510ca417c2de81e123fe3e020f0c445012607dc853410383c2530c0814cff8ebe19e2081c1e1009a00dc08290850b7a21b42b991cd1df6118c0818ee908320ff42e694c0820701340f08105210a21b42b991cd1df600dc121904902ae42144368573239a3bec89a81fd039643d4081825b031a3abc1d6916d061e07aa081d08510ca417c0fe90a921ea109c08141e1809a3be470080ad004a412ca20902920020f4434281cb0b72174467f81e11871535e2719388809b5314a61804ca9ab21b42b9862aa987510405683d12985534e1ca8363078d530e34285b1162d52fe2de94c297bf2f7c59a519f899a131c2995051962e5104342500f85de0da4154404da98a52fc082922f10d22204026947311b6403a026d22f10d2220401284612306088c82881c1233e013499d8f96a33f11848cf404d90d22204436913508d6095488e844d009a07dc19e9008a0a311848c19051004a02b401b823d00de4b84a698d88a2bb11ac8ae8254a9a701bc970913b039623f2a62d4c5297e445477754d1806e214a07dc0bb01f5445646d91152469533e166816c81db03b406654cda8e63b0aa65c0db05ad5316a5f94c52993531c75e410b814e10d421c8461004607d405180e181c2042aa42c15b2909531e22692e8a97f00dc1ed94bf015a009489d904aa97f0414a5f85b91b063edc78354bf820a5314a5f9084a98b04149a3d0850b7a07f44349347214d530e30190a6a983072c45854bf90d22204a398fb71d8552de2b387c6a3cf095c0ab91e6a90b04848df416b82d60ffe12390ea820b04141ff93611a4234942048dde9a43104c2028d20a6c311749b043ff820a1b8c3728403006e0ffc91dc411080e377a419c573239a5104705410590661044082949e9b6b07f48c081eb075a506c744844509ea46241818133054e0d02463c12301de02ec91d455b88c2059c4638118820b36d44198411020a21b44138573238652141e881db0ab61054a4cd1cd1d1d156e22e83db0b62156c0fe81cb20d618041218bf7031a4d3487581f50426022c8fd918aa90b105474651c3882a394a6dac83308225212419c4111066526401b8403004a02b403891c305f652cc6da92d785a607626dac03708060094056807123860beca0a8db50872118445a80a303b20b340c792d702d9526641991ed882252628b7c11d23d9040e004818d22de040a419c03708060f6c22e8833282a009489d483388223afc77c8037080611741fd810510da209c2b98fb7094e07f48e6855b20d63bec300818d048607bc875916d1066088259ec4e32941041608282cb057a0b2434c86a7082238046a48d7b296e348c2e481d701ea07242de80ef167952de01b802522760f6ca59c4071bb552b62ba84b70ae14a4e222814b04264a4aa55c0c90309529ea0d918103d55286091850e8133005c22281470eba02640484c0f981e164c39a874121ca4c8aa41d05f16694e861db8581030d4dae2c6844509de052c29a52b781e64b8489c92b6883b03bc59a811d0176107290fc15b09d2154a8d3c07d09d2487c59a518184260c3c0a2936b271e469c04b512fa21220c2833c8450fad327609a8c9c9ae71d846634c9d890e485a627c14709ea0452607c445028e2d162c993a0916f01f46b9455b8b7a07f431241b7829214da082c403036e10d422e846108225264a4f80ad004a470c6da803700e20bec83381d901460b4c166818f02da041401141b7a94210440db948507a2076c20a94831ca616c40fe912f039630e42408bf70d0a1a2c109824303d64d341d68089181e2ddc3db87c1027614dc74441b7a9421044021840307f612541fe94151df23afc2d88fb7094e3bdc0fe912f03960f445a282210ab61a1461c81b703b203cc1778b5b019232722adc31b039607f432782432302055c2ad906b031a45b4419d3a7103f0c3c0b6455b8b62207c4118879116e20cc846862b04b6108421386b9076e0ea42a9855b0a0a4e925a2cbf7036e076407982ef168a0324627410b8736042c0b654a188061044a4c9415293f101c20a8e7ca933101c7745415806e02b40129414a9230edc12d5485882a38ba9d0c539274214daa41c4111d19512e09b8186a84b0ec40c352fb886e10b429d84bf0a7100fe01f92fa909b059c4269048a8230f6c20d8908a76b10c421f8648a6c31b8c372804308014bf622186452822192a976c08721e60f8a03bc06500ed49be9168bdf23fd3a7e2bc85831d3d497e10d87510c893ed67da846aa4a3184c92f52078ac2159c26a504d8dc61002032c0b1269a08e4855845d28d200dc0ea920700ca0ff41fd869d01ce4132903c1d501624d3411c8237215611741ed9469006e44ec7dd8d2d08021b8c2e29360a327086ca215033888649ba7a1c139242d38362218643087e14ca6f8c42d296d) (ReplayFast.packedGroup 6 0x90ca6e818d002614b40d04ecf9d9e3e1a821cd87025e3e14026820920854a062d894b4a08701346c3812f1f0a4a047ba412f825e410c6c3804d00fe02d4993820322aa1fd42b98ecf009a361c821812f00fe02d499391550fe221a48ab9498a9bf02d487c5499808644ac74753279d1a07ec84cd099269904be02693270406410c6c3949f025d48160e79204a11b44e48755043809a423420c8fb729be1a1422e803707fa2b1c1ed83d10b72072c84d8b171872088c02f9043215e43ac0708022a80f047ca039498a9bf361c8468fb708ba106401b83fb094e0134a6f820322aa1fd489a882729c1537630c94dca9c3090c30c81cb20d6096c875818d075a4e9c0fa881f03d5537e026908d1f6e361c03f902303f616e40e5925320b61fb4004818d20be526412186191e9a53768b694df03dd4a062d8840725014a7e1db818aa11b4c9c94f804d1b0e537402691550fe221a46c385b107ca01348aa87ed20be1fd44138573040601fc84684070c02090c8358009031a52648b681ef1e7a537e1878220a53f013499380371b0e4a7ca6f52f78b224bdaa6fc85329b94a7e94f9326a9bb45543fa8573040616c409792e729b7101c801529f809a361c098815722aa1fd42b98203253e42347ff842702ce453c79e44e78c16139c41d4bcb8be62f2aa6cc4f50231526608f92c0a64f361c8008407264d361e2088d86a5f31b242e4529988a24be27cbc4ed09d62d2a7c8c0f31a593dee42383069b0f01347c8932700fe02d47bd8d87293242ac7cb8451089e3e4c0b38f1f023e4a627cbc04d1f224c9c03f80b525d23dee6c393df1f2d361e87c88cf1cb2361c7bd54d7a76e4ceaa60c2ed05ad4fd62dc93009f2301349fa93271f6e233c7c894a182624a54a3953f5809a4c9c46793f4a933531c6bb8f7ca7eb01ec7bd9173889a04c48b953df95924cea9ecc58908dd4df69ef8082a64f4a140265323a7ea020a8fac4e323e94be63018654a55748b444e9128a313055c855512d892a055ca49512989c6121ca505125a3a6119a854c4511d3941de1009076a14f17442fd4de98b0611ba5efc44f15cb4b8c2354a718f4242c2326d1d30c5513661c983c8820b1b7c26c40b98af2113c9be404d820a013405c864d15ca29c47c290850b7a21b42b98bdf1f0237a410390778e4e18aa6f4c1eb1a0e460478c4bdf9f0a42144358c190b7a37a47c18bdf1e3246040f58db5840e03bc15381331b6a41da5efcbdf210937a622284611bd23c640b3912c9bd33e14842886b183237a4702c12101de4f626f4d08510d630640f580ef023a02ec067848126d536862a3948494e32b945388da12046072407780590fc61fec4038821166a3d348c081eb03f20a9c099819f1b6b00240664b6582b62d9459a4a7195ca36845384da98c06115441d4d7f8c06115441e4a7195ca29c480e8d2b81de48b4243813525f1341e9168d07118d29c62c680ef1a5640a40e480590fc61f843fd887114e23d340b39327092a128c6d4900094e303bc222811d017635fc067802f090229c48004d2b8b1a11147028e011a5642043f187fb039235fc7a68167028e4c8c3ae8491091e007c9554d7f81de047405d8055019e0a9c240936b03d534ae014802f1a564002572cae510da15cc7468e5329322b94435908710ca417c43688551d1a394c6f48e8b1b6a35fa6f4c4631d1a394c2de81fd03b60f440e590a9298230e430082430b9a46243454ae5a10a3a3241ad16b1069193605c8105009a193443787eb1d7e4d2c71748b7872e1e0242bc857068d193602680b91c5e455c77c40b9809a041445b80b915ca37a48948e5b0c9a395c89294728c9b070c72a84510c0613bc22290850b7a21b443490a70ae62204103862308ce393438b85770c994df69be84669bd32b946f49129a10a21bc3f59128a99321fc88e54c5a8e63e2aa61c58928db44942374de995ca02e46f485bd28da360c72b546da10a21a444080431a56447472a4de981722b94a638e5095cb02e46f48f9715ca39629f7c15b09d2155a6f4c0b908c639646c38f7b008616e46c18de91f21479e2ec8400a3131dcc33c5063889e4ba270cc04308ba37a625184010b9a265215ac463048622b415a80aa9b4303bca36915694e313bc22e804307b6128c2c686631b424fbc993853305a60b043cd80f5240d02e605c80ef1f5629c43f14d2b888a1f5a693c2012839213e24a921e8faf0f6c70c41c7a3ce50ba0e1d49b245903b603e94d681734d1c8c48ea1267621fc4338de9267621fc43383e309020f942df85af110a44d442788070ff634ac693848520c639a40fc83ad02660a9ca1a80bf06820d1c0e381c3044a1bf411687d7017203b2831d18126d6418c724518988c64624a398e9b039644542dc88b11d061734a53c043294d462643f88671bd2111443f884f100e090c30c92931cd207e41d68133054e0d0418183f52312055c26e84f522de3922a53c4a30801478e3018626a39b080439390f58276478a831cb351d35386633393409bd348b474a48b79bd222dc70c8d771d8d38666f4804d116e02d4121934d299137a60829347116d362e3b290629b0f113401787f69af301f46bc4d7788a24ba245bc04d016a041471a88b71e1a2b9699d887f14e3219c90548b79c6a3b140e48a7121f23bba419c88121ae4d2a3fbc7f711ad))))) (q (q (q (ReplayFast.packedGroup 6 0xdc05880a302ca029c21c821126da46d4144828500261a046d848bd971a01dc01b80b10466029c23088bd1ab746f47eb4b8d8162474403b8edd00ca3f8c7e9823300ee02c401b80a708c23f84051813102ae01dc2e8946922c63cc41088d5726da041c2e28b8c917b102c4654873a72621cc8b841d58816429a032c077117a07dc3018f9108a2082410391c31d96075403290690466356c76d84391dc20f548da91a71d55470e0fb861f00ee02c4a348209040e3b2c11993e92a9a0a2245ec0771f224fd445e91278b664b9a45ec8bd0ae6459c4428fcf223e3b8282cc9970336268a7e2c5b325753e4676e8f0d8b6639b609892ba9aa704cc8934d45a23e1fbc43f846d1f9e16247fa41a5854e0692633c13d054e4164043487ba3a64b9a1e1c5fb10f6220203bcaf100ed03ee2088407200100fe230803e80ef03eca3483c31aa602c477d8c6708063f1422e90ab269a470c03b823704723e42633d46901f60f0c6338f0d210a21a4440947327ea3c221e1cc6701f60f0c0e0806523da351477c8ee90b7a39b26a2c0fb078601948f681d50382526c9128d44a93703ec1e1806523da319ca5c8c6ba93642121e1c0b1078603ec8e891ec87874fd463380fb07a60f0c77b8ef908ae180c8d38eaf046641a421c94bf03ee081c8da81ea8787319c07d8037016251a4aa594b9210a52fc4349069046607dc1038881085a10dc144828518d6119ca7287b7002616141e1807300de467c76854b997be3c1a9fac46120d14db611992589c0f0f7c217843d0c92381c3234c6798ce41a26a2cd451a86356a980c7610b024b8e40388a50aad319e98081c101f64bcc22e91ed28d2319c77d8ee9244b16e47364c6798ce03ec979845d23da1184225868125c5319e63381f7244a37c436485c70b3e31aa980c23301f64bcc22e846118ce07dc01b80b128d2028c14481570d0247b422593011df63ba477b8efd245e17443b0858110da219446088790ca6109c2ab530188964b8e97194e498cf319c83452fb90d20f9a633cc6725e603ec22e91ec9f8b3bec2028ef098cf41a463392f301f651a422e846125f64c049b68eff1dda16147e2536d88564fd477553019dee10ac77a52fb9e0610ac7844c67846651a492c85c518ce00dc05880a30422355c009818d20d2118430993010fa6041c97d936d0e8a0a14a5c806ea6030e6c0b680db00de070498085a52a3e376439c8474aa9711442278f08a9cb119ca3985891e154fd62bf8fc49d5304cc75453bda45e16e49de4f5382723d4a9f4c23329c94db60e093f4a6bf1d44221935ea5fb1fbc433808107ca0f8c08d92fca6bf3f2c25f8ecea08713bc221858f20854a0e0738400a21710dc05081189b634fa40374acfa47e4db2145c21b0d020a2a07dc0b1006e552c467823320d210e423080a3221607dc6358013031e36c40e091d128d22b3c0ab81f703e20c0c10285b9245e07ac43291b520be04c494180fb1e954a0e07f8f3d1cda3d3a092c0bb024936c60fb81f1073653dc144828500de0bdc06d816d05ae46d4a5c8681040a36c2885d54b250531ae834823322152b3e2258ace98cf02c401b80a708720844a7b935f18d21a4434d86df0b8e31ac2f28c669d9f1d4476750438e8a410aaa7c131150555361e18682aa9708cc2038411080602c4a34934d2966536c6ef85b902624aec800935f806e02c405182111aae51c41cd935ea577082495d535f80264d7aaa4c009034950fe39e943e868b16141a255478b0e406aaa2c20d03dd550e27a814caa8304e408f8e4499c7338c66e85ed184554fe08f81371e5554f6a4a8ea0aa771734a89447f891e11faa9cc20503d554de1f283e325fb169424092fca6ab11349aa404b833e000c02580ccaa6b4a843554a97861e2a5aa99c03b02c154c610d951a9d3f3a7c749857d1d3154be2c48194aa5b0844324552b843619143a6927aa80b086ca025529887e14eaa93c27504d207baa92c18f03e9548e39185149ea7047c7a955218b4a4942118c2311f65386e70d83e4aa3f1d44221864aaa3b0c0c1bb551b8ea24bf2930d2610efe4652a8cc3970ce9545e0a4811706b23f2aa8ac46102ce0292a89c619211d544609b81391cc929d618791b503da10fc53a54c185365302a87c591240554363b99195846a4652a85d16100324122a84c23321d5541e475876aaa0b0f0c143526990ce49a2145c3c30515540e39083b1068d540627d8591236d53fe06d80f4a9fb233ca7dc411293d52ce20894b2a9f310542038e86a9ef0a7414f81f4a9eb4a644608885267553ce2be8466a9e321ac60c80d2a9df105446754ed8032004c03850418902046c82054eb8c06188aa74c13d03d5143626f850ca9cf490481054e5841a0a12a6ac5bd29aa4212a71c5bd0e4218aaa70c6df0dc21f2aa6ec60323b5526620888cea64f12049b2516987b6472433a934109e645a295bc53321cb124487251c380860fea88bc11f02b64e823f2c71f0fc9410e29985390902046c9764ecf89ea052429c4de3890e3a5a6c3d3611bc5302608f9294919711447da484d8af630220dbc749036d14b60d99116825f13ec426404d9b0e04bc7c2804d041204bc6c3804d0262021c3f6905f2086010c3f888691f0a421420188cb1f062cd478c85bd0fea209c2b991c31d9e117402183fd1afa35ec03f85d9256e) (q (ReplayFast.packedGroup 6 0x11145a691871ab2345407a811d14cd18d66c085850b7a1a643548d6f0926121c57c45bd8b7a360431a80ad1a2a2d1e4018d6e93e7087c89046358b7a36042c28699053e1aa414d82a11a6a02d401b8d6f159e35d41ed802300be124c243928f192e066c61445bd8c6a16f46c2857f13e6052c5a68d59023a2d1a5a6c4f507d52d1e6c282c7059635640b6815b16cd13fe0a58751043e13fa4f9c5bd1b0a18d469a8c8308863b3c9648d588b7b18d427785bd1a6a02d46418fb708861d446b78d750a6614e41e98405208116f627786a70d32052c222853907d61d243a88d591ade364c6c485c9023a16242de8bc28c6b0af4165829b1ad618d42c485850afe364c6c08d8518ae05fc0bc818113e60c74191831f168e02d407a8b3101122d0a5a3c4ef05363edc6b78d75080a2d1c2228ba51b121d145a6919f19252d1e69a9043190527ce6b5829d053627cc5f28b47172a471c15e82cb015a03d24f9c33519060af414f82cb053a0a843a289f3169e03d402e805b0045315e6b582c7057a0f1c14e829b18ae0a9c6404c578c6a15fc6c285851b0216246c98d6b18ae3174641c04d1add317627782c7057a0f1c14e829b0542110c3a28539191a0cb4625808927f6053262bc2a71ad52e967db8d6f298e35d231acd6b058e0af41e3829d053618d45d28c87193e0c9c1928bab207a31725d2c29d05363264641833306622e9481e8c5699330a6c18e8321063e313481e8b9a8c6b35ac16382bd078e1a8c34c829d053632646c983b1190e327c4fe8327064a0ca45d58c5d197a02243ab85310a5e18fc31a8d350a4232c465c84411ade0f84225911299330a7414d8c99190e327c193832506522eac62e93f51979326614e829b1932320c199833506622e9465493f518ad326614d831d06460c8418f8c4d173632649fac0890e8a055291ecd6f009a111c012923ca7db47ec87553e98002001c9c453df8826233a3eac7d500b14cd613090eaa603059ca8452fb82ae4bc6855826f21d54b7629c84ab0a7539b62d085dc9aef1b443554b57a04215ec81341898326019473681891aee38ac737911f00861fbc43f8fcf2676314473a4189a5ba39b40c981891db6153620b93de83134b74736845104924bc43018451082e4cec43f888121ae42040038001107a1374443881d110a2304021845d0312128c20085cd2532194c111875f21d615ac0ab85770b1a2f7476f41898c06114420b933b10fe220486b9081000e000441e80ef00b20744443881d110a230469d8d3f1dc215fc0c485cd0bda0ff420084b9097612cc5ab41898afe03bc22886032532194c1c6854d0ec24fb40c2818910b604cc1dc52f1a23e1fbc971c87f21e14b766bb8e6c9f2304d476f4e6d80ca3e442d892dd1cda38ba96ec0ef039a1054a059156a57708cc10680b0a543128406040ed81da21f291bc11f1e654846220874b24f90f161e287cc83272bc40c9447fa9e20f8a060c0c108fd48260b380aa893f10e42c6849f2651474e97d87f08adb13ec0b3856ca3871a048e151d18d023832405c75125f9064e40581929c1b164c3a284431c1a4c6c321480ba952202a8e7c4431d9d470e3a28644903711840b3881aa34f056c59a84e925c52236446848ca2e30c0c2dd506988c24b726abd5430a6d31a687d92a1287d2c5699d887f2212449a40dc233041a0c3c40d80aa9017202c99a8192901701947388e2b223e1fbc43f840b26751f4e204924683272bc43e94055888e4bc2006c07d01de0a9c05d8055032600323e9d069162a31a46ab80651d1a38bc744813922e2086c11985bb26da1f4c18180191c86469c40587f322c9469e07f91e51d16055c6fc517180ca38bc7448139234d31a68348d5720d22c540328e8d1c5e45c463481eaa2e304dc8b84c919a563bd2006c00d1aa531a610d83e90c9e01949b68613031e0644a8f85e30b4a106ca4f85c70ba21b444588c69032e32428d3c1eb22e348dc9ea506980ca4b947384dc784361f4a6a2c4e302461f9258acd45162936d601794af2422455a6d8c71f29d5355e01792089a8b2bc41f480651a8a10240179085239e42026a2ce2f293e233a5c6cb2f286e2e0a591c30f02a92c565788f90952f42144358c190b7a36d2058c4f502922a5a03bc6cd0561019603280b128d201dc6ea40b180ca01dc05893f51b9102c6032807726c236e4370869b0d221b8c05885c70ba22c545918b1d0b661d841da86811bad01965c6806500ee02c4a3491d11fb522a68b388a8901f203c59a4b8da8d201dc0328b8d15e23b925c6d46900ee01947f2807728d2447c3f7887f171a4fd47f94b8d881651ca032c065053601dc01b80b1171a34f4012913b227a10d404991830432098c6cb82a713b12e3603b8dbd237a4fd46e345bb8422355a145c87f1f9d0a166048fce82c716ec2d68b4a80cb2bc41428065051608cc03b81631dc5203e90f880f11510a2e03b8edc851316242364285850a01941028289171a02c401b8233014e11849a6845100ee3f647cd828b1a892e3603b80b123a23f4a144c289117b2b2446d428988aa0a1410281f700ca01dc01b80b103d608cc05380a3087211840ab8fe31fc246d41458f311fce2cd42749300850b02c48e88b8d00ca01dc45e8ee30466058e03b80b1006e029c2308ee101463f3c43f8807166a3aac0b2816303a6) (ReplayFast.packedGroup 6 0xf6ca1e4adb8c1a110c9a0486190c2494a56ac13d27c12b36032804c8097001402542cb8c2653da148c29f053a07dc11981ec82230a441248111009a373432082cb05220924088804d1e1a374a533c22322950b2e1488249022201341658d3c8c830a7c14e931082232c94088452188c641248bf80a882230b2c148829f053a184c0fa82230222452c69b4111826604442268291075a0a7c309829d03ea088c5b382cb0a4234f4a2482b68a432d9c84a82908223044414883ad053e184c14e81f504462d9c1658d43026e4252088c291075a2c3c14f8613053a07d412482c7057a0f1c1658521013619040888a67029a2b6c0aa4a67853a0a6c2d58b9682230a74150811b026e04840888d328c830b2c1488249058e0af41e38613161e0eb4290829f053a07d404d83db08ba0a8431d864108822dbc0888bad026e0484754452188ba0f6c14e829b16562b3456a90ab0c820c9c2208a670a420426084815296df14840aa4b6783ee2c3a5a3c5852596121c20f9370964b0854587c29f053a4dca54dc44f27b90b2e59282cb05222c3c0128249058e0af401b80ad227a44ec049821315352c3e1488b0984920132571c44d26fd2a6e1e38d970b930eb448342cb8596084c5a342cb968e0a4416585c904920b1c15e83c70592075c0fb821715c6073c14e829b15362a7418e8b0e95c7365c6d78413268d172612482c7057a0f1c16481d70d4e1a6414d8d1703f20eb45588b0916562b8c31f85c885972d1c10b829104922d1c044804d05952d3e10b804c968f2c945a74b2d875a266a165c2cb057a03d4164824903ae34640e48b4701de371459685d5023a35725a7c2bd05920a4412481d7059601346e68d1903fa072407a80ef16712d361d68944968f04d4a374b2b853a0a6c575cacd15aa0ca45754b25853e0a749ba4b0f853a0a6c5f88b6f01122a7a584ca9f03362b32574c58528412b8620b8fb495b70a7415094d895b3105c8404ad1888a368a534c87d284121863f8886910bf104491746358232044427a8154852318d4148806510c229a4568885f1716343c46786bf1a51217e42f8d4295a329a468c8d3d248e36da534ca691a3210346db4a698826347a430c06507b60a7c15080432761217e03288610d7e217a430d3df1a3e233a42fcde71a521014923485d8886497235fc29f26d918d657882908b7b08ec231860d0cfa19ca182d19927cd0a462de8d85052234d488f87ef10fe0c14a39429185223454056923c852316f46c282910aee18d42098d6e8c6b35bc227842b27ce360443f87ef100e447c59a8d351ab217560a38b4c8b7b175468a85bd168e36022eacb4f089a102c6b785bd259636022adc4fb0ab516f62c682908b572ec41948ba289db05245a64305882235ba148c2c7057a0a6c2de86351a6a0c141e383cf0b5616142bf8d811b0a13bc098911f0fe23cfc1488a7d0292356405d80d109024cbc64142918c6a34d416382bd060a0f1c2de85ab079e16146c087490afe3614277911f0fda417c09887850636343435382c905220a7435f8a7f15be052435d8d59024a45f40ab84eb09da218c8db8b4b1b1a35d42f185d515b51afe2de8635060a16ac2c28d81058e0af41e783c70e921e1418d86bf11a2237c954885b164e1ef459246bf8c6a34d416382bd060a0f1c2de85ab079e16146c087490afe1e1418d88eb289e1afc472885b16564414592485b8d763ca235fc1310f0a235495486bf06c62a443d38a8c8d7f1afc56287a715811afe14f829d041207cc3098d888b570b1c15e83cf0f0a0f1c18d83a51a6a0a7414d8ad915a216ac58886fd0d76216c08d83630d7e187c39588e511be235442188eb10ba447c0a787f301ee45ac8818387030d217642d829b15a20a7456c87850292356405d9407289e2c4c3d392a9161d216e5438139023e36045a68d588d7f0a7c14e8b0d03e6186434245ab8e920d9c6c08139150d0c1631a8d350b7a0a7414d8a691ad62b842d58d810b0a04e456c8ad1150e0df442e8b1106de217c43088c310b6210c35f830490c31a8c34c829f053a1e143a9863103e5217e2d58d810b0a16f431a8d3502722a1c5348d6b15c22174588836f15720a6c568819d1611217614d8ad1053a2b641be8d351b0204e45438699057a217c42e88c290bf1bf442d884322061afe07b814e8b5716f431a8d3514d22b846b5829d0536140c2d58ad915a21afc37e86bb10be2184461485f8d320af442ec7850f2a43a458746bf96221d243a8868b161916ae2818d6b1a1a0a4414e829b0b1215fc0bc818102fe364c6c2874909de0dd41b9814903ee3564043914f01761fd43f687f1084e13ac276857320be3cfc09280cf019a230c24086bf10be21749978859107e228c6c4848d0b5641543144ae19ad60a7414d8ad5159a2b842c485850afe364c6c0874915d61bf435d872d11ca237c46a88eb2552513c5748aed0f462b9a534c6351a6a16f414e829b026e299c5348ad5159a2b844838325065216242c2857f010e2bac6c98d811b0a1fd43a285310a4215cc6c491e3267e3632534c635063616f414e8a690b0a15fc6c08d8509de156c0a64b4f9f6e35d2534c29d05362b6418e8ad08c6b16f416382bd0c6a0f1c6b582cb05360a9c5688acd030229a491e80f494cf0a7414d8a7f14fa0c7454046358b7a0af416586350296))) (q (ReplayFast.packedGroup 6 0x233c7665153881610447cd5147846a02120efc06d05f609a40ef51338362008a851c70d0ef5425622184ef0e8a500429c8481023651f2247c44708b20f6c2c684ef212a1104997860f091e124481950a1890e4e0a83ec2a72a920342836d0a1044d3e56231907c9f1f1d1429b4f898c2607c27bfc71302c11a960e581cd1ca91a7e352869f0a0118a644c91090c513dce06d8f218ac205b20ebc2cd057e075a764c21303dd39762c291749b2b02b41504d93a59e0132534d38914d11c064218700902320448b2487b89f646da331c87b284100360068f7288ff103c923400da0da39747648f8f07a6364c6ca80ef0cc611147c4804d082611fc790811d1ec63e54277858d08c242440a58195212a3dfc017800d23dd42561ed925d094611043089328a12311848d5506d9d923e3c3318445004a4c1c026504ba5364f52764cf891d923e547e4c41108553b26764904b1f9248b443590871f12161489492f51e41412e72e8fcd882a34aa331c6631f1e3b267648fcd2481198e7648131209639743e98fcd1efe51f4240906d1f2a198c221804ca0973b248258f951f9a04c4836c0810fde21fca398f88a0973b240988fcd1f6e3dfc9fb8f889f933edc7e45041890e3cb27e6c4111f113f262038f7e9f33124487d4d6f83ea11e600e8118848f091c824447788f211dc08b447f839a10546b7847f233e48bc43788690fd622048488f7f07b63e24a4a94731f324a747ca4d6f888e013223fc41508fe025410981f7032a0a9c9de447f8236051c0a28f8f032a121c15380ef08fd1cc637e872b272a440a397c1b31add1a36397868d0e61342e14d82ef05ad330e6ba8cc31a16331a7e3c0ad230d3f060e4906c9ec7056c7b14d758ebe35d242dc32910b50a86150904a9f7f090ca854e15842a385262ac01b18a93eee1508fba97470be45d1470187121c02640c4471901030627880c089fb13f49504faf8d02501204cc00f0131363630c8d8c9c0304447004fad80fa454a331c0430cc53e8e22b90a29e5710fc8ea46678cce07aa76ac70d0881199e3338fa29cd31db43374d0d896e15d23ffc4fb02ce1ffa333cacd1cd2343476a86670fa63eba333cacd1cd201346868ed529523f3411d90eb02ae199c20f844f0b3e059c795953f01021fb482f80fd0006495a333cacd1cd2104c0268d0d1daa52a47e6823b00864c647e08fad01021fbc43f93e728e616242cf81950cce3b4a7d6cd0d02623b527d0cfb70b3d3d8e59a857f023a03bc9564da987aa36a2769c45f228d36be12181670b45167e7d081eb082236bc769859f00ca4a147b14e67880a4c8a6e9d3b711b536be2cf8025015a36bc9818fc69b5f167c30f8acd1f4136b62088ae497cb104439cc5b91c35167e8208be50b3e3b4c0578f6322fe3f1c73381eb1f4236b47df873901de36bc86b8881267611bc7e48bf12a5d36b673381eb10063e826d5c2170c951ce62cf8ed322fe374a2cfce6703d6105c8dd91990e72167c44090d722fe3f1c2218e672376020c0fb8dad1b56494c8e38f6320da184c9b68fad0c9600840c8845d0e96488a39cc59f10fe219c2d283e51f41167e8bf8fc7088646ec04181f7212a47847e4860d0b3e192433e91d28b3f118c8bf8fc70c1a110c04181f71b5a36ac36487390f9e110427a859f2265478699d81eaa12b45fc7e3844303d646ec84a808303ee45fc7e3922123a707ec7b151cd8fde53228e3c1cd1ccd46ee3f890d71cce07349f88e66a2ff2f9430f917f1da63e848cfc0af009941068208e66a33345947df517f9cce07ac7d5c41716cd2f967338fab22fe3f248cc8443088e3efc7698fa117ca3d8c92290f91f592f960f5915100862f947d6519983d63f1c8cf8d0d1f4145fe8bf8fc703d646648cfced327be3e828ccc1eb088a3e847df8413038607aa8bfc1eb0886111c7df8ed31f4245f62099240a27b1fbc43f9494a27745440219262a12b4cec7e44dcd88c63732821d15122864c82820c41703d53eae7338fa103d61fdc7d6845d295237347e44ecfaa66192a754c1fd034139b625593ea9bf30edc0ca4de78c064e1a6e9c2171f8d373689586190486006400d8441015247ec8b64daf882a3eaa6d1c6612139366e22684091b353636106948a88ab174430184550ca936261b1834d03e5361633283a10ef9360600c801300e535d66618d751a171e3c6854d758f0e3312685c7951a1535be1cf8d2c89b3099417a84d89ab3474c0434d43a42a0f9a69bc269246519a633481bd1cd934d605694309a671d148dd4d29a626190a441c57909be143c8438883284d347e25085009a2f12a426a4d15817647a2686caf1009932f69da85389973117c33c86730ee61a2a658c155236532a627d83db266d327e10f833c8b3f167c0b04c999ace190a64bc0372a29202e405887e9927117ca864c8d86064642641c58520c221fc44c91092399320610f8747277d31765bf80891551168e01b8df8837706ec2d185de8c5347843144ba38f7a43a25c2c1fb040a3d6a195cb8506562e8c5ca831f172d2e8e19883251745037606d80dd01491fde017844d08261fda62bc0a7073e0292380c701060d2fc62218745277d2f96206844d263111f62c3929e81c711f407180c2974b164ca284b8b822236f25b7d33323d52d9e104918d08423ed2595c04308ba0ff2150c29f0542) (q (ReplayFast.packedGroup 6 0x3dba34dca991785074e34d81d30a1214145b9469b985630cc2838b7e885b1e4c3c48c76877707ec0fe8f0083a72a545ba40c395862abc56086af1e5100e6a1b835d0186130c1b0835f1b360d249b380390d22045617882ae807350dc1ae80c309860d841af8d9b06920bc42c98039022a0f3a02ec025067900e6a1b82f101860d841af84c31a0213346cd835d06920a6c1dd94c10072074c216805d163110b66c081f2822b0e4c0f840c3a86e0d7c1b093ad0a6d016ea1b835d06be0d846d2805b2a36110c261853880b750dc1af835d1a020454061805a822b009489040c385e250dc1b0834906be0d740618da5022a0e54555405b95520a6c178943706c20d241af835d0186353c6d28dd906362a4c216805b14f22edc5478a7f151229ec5488a870dfa0e1c35b878928c24e8c3b5405ba86e0d841ae80c31a9e2aa414d82f11bb236946808a9300ce016c0348ad707263414a6083fd0d361b7c614442d85360bc4a1b836106ba37646d280c31a9e34045548a930c8a369c216806700d230846828ad6885b50dc1b0835d0186353c554829b05e237646d2842d15270e54696856b02d910b6a1b836106ba030c6a78aa9085a2a4c54e94c095271b945498d511c2e04b46b24ad780b602aa554d43706c20d7432287c10186353c6d28dd91552030c1788aaba9821a441574aa9872a34342ca4a9d87263eca542cb8116e91cc61369258818750dc1b0835d018619141a4826d1f11030e9d6943706c20d7432282f1059a030c1e7835f01ea017403482d5053600e43de8bcf1b4a0d24269873101c6045404d8f8891af113c6d647319ac64a22061c2f1018603d20dcc1cd1c4d06c646b8a8481874eb4a1b835d06be0b3417882d5053600e41b086451b4e2f3c0d88d631bb2187c1a4831b079e44143c280a71a0a3d740dc82af0d2e1ab406180f70e62235c54e868d16422c9c2f68aa8953b239446f88d510862a749a98b29155633ac5804a9d95ba2a746758ad68e632a3c53f8a9107121cc27aec063184106e616682d50371358e217843d0c9506e60dc80a6885b37642168d630ae106c6a1b835d036606c41a481ec9e27104c7da4bcf8f820f3a5e1cbcf177e14145e14309870e0c225e6c8d50dd52f262a4838f28ad2df64a7802296f3251c0114b7796ee2df45e64b7797922ddc2f28b78979317b42f98bc89ba310d46e84cf5806e028a5c0cb810a922d82677c8eb289d33ae17493d095f32be467585f524d533ae5e685f716ed2ace5598ac10be22aea614c5df18412eee27a8532976f2a1c53c854915212c1e2bf8fde91d323a4a274af997762eda54cca990a0e14246774a9999d6142c67a48d782362be446b4a959852142c619442d885a10c42b84a93952a2c1c54c854315252c1e2a28549160d3ae61ca816c963308bc0c78b1903e93936023845b23cd369e3de88c49b3710cca944837906e07aa6c9c54f11912a565898b030a9e2a526b6c6df0dc21f0a671cce3188e199a671c7230e423faa620cc4119c617ac2fb8c3c9ad718dc2e04d4f8dc20e5ca604d3987b6177a682c3930dc606f4a604c4199c634142f78c409a030bc407a4c3f80d203d25a7cb4f14b530ee467866697772dc42f98bba98432f446104c378b623b7a5e8cbd10bce17d42f88c3e97a32f442f585ef18752f4661b85f71a012df65e885e916f9321621e802103e92d3e2f9898c8217142c2848a1e8083063c020810a95f3142c2848af895ff2bfc6a7813b1a712bfe09c81371b4d2a1646b8a870a0a2a1246bca8f15fe141c58848ab89760ff425441b5836a44ca414c8451051123e6c98f5b091e3d7446b8f131ec222ac75c8445169d22ae2478f5d1eb607ac20288ab1e263d846c98909009a04c48a148ab9eb6123c7ae8f131ec207ac4558443298e199a455c40303d63d6c2478f5d11ae22ac75c8d93169f00945a780929157123c7ae844d1eb63c4c7b08d931ada35ac03f92e90cce22ac01b859f212254540a6448f9eb6123c72684191909123e7898f6103d6104c6cd8eb9091e0132642cd93190a3ae40128fba990b3c4c7b081eb1f6e167c2bf8f65026210446424f1383d63c4c7268f5b082248bc43488811f424c5a789c8031eb5364e8cc8f131b263d8491f8d931ec207ac8d594270b3d46ae8cc81eb1f6e236c7ae519983d63d6c72684131c9a364c6958f609b27364c7ad4f13815a3ae26c9cd931d7202b446b8f5d1c9a07ac6c98eb9233e123e22e83db082611146b68d6b091e167ca39887f10ce506424093c51e2613d40a384fd242214ea6c9c1eb1b2646647ae4d939eb607ac2088d929ecb1144226844f1eca3d742cf83db15b601328ccc44d1eb6101403f80b5235604c48cc8c84a35701fc7ad804d088602d42cf88aba8e621fc3f788071156447c75c48ab804a02b469a80911e26046c45551998aee46647b085891eb6065484a804ca333161409f8c851f4311342278fa11eb90ade43f82b69b27364c0f5514381021fbc43f933b28e6450a6cdc1eb1b363d848bfd1cd22c9366e0f58d9b1eba364e1ed917f24ee3c4c27a8d92a2ff1fc43f7886910fe4f04a3994950cce450e2cf8adb1ec9366e02488d783d6393446b8e4d1b3607aa582c025015a024a06ec463006e450c038807318ae03745824671a18619c28a9c1eb22a645fc5b38ecaa2ff07ac8a994c71f36) (ReplayFast.packedGroup 6 0x3d8636e82bb112a1272713d2b50155385e4a680c7143d1de649089430cb703244a4463d8196031c493412f9c4e084c0974569927e250c0cd894e825f0a0c3d5812f1c4e3b043328520825f15a4332839705061eac1e782f50586389c1b28363069618f43bf85650ac204bc3bc8e170cb51c3e098870e8cb7197432d85391ec225442f6893e9ec3023c10f919f19cb04d408e8f328ef30e5c3d5828319ca389c1a5836320ca0f3c16185690c7a1dfc2b282f90ef2196c7aec9db1e5324e406289548ef31eac1418e168e1f0474755463d8cca1c3c3bc863c8ad30e5c14187ab079e0be48328e2706ca0d8c45b877d275e15a42b285670d262a2426a463d82da045c00e916c8ad31c3438782830f5622dc2b4863c9d8308543434a9d8db606bc54e4eb191aa4aa231ec4410c7a1a1a713c7ab27c5385e31e868a99cb0bb41ae83c8837b19bc0de8674994732b46728323194537860dd85df07be008a6edc5872a45376606d8eb898ef0eb409b91de98c3318463b41058dca04126d3c2352a892c3e0d98b0e9b03100c5b34d7b8b4a3eba6b2ccf719f21e5465d4abd8832175c55e4d518cba1f1a6a7d36f22a934f62be8d2da76e11b21f3c48107cd343e0e592249a1b184c10a94429a0b1b9437183f898eb21fc0fb92fc98c719f49a2432b86364464195485b8f26141442d4c6198ea318c3c38c6098eb1e3c3c58c7498ef31e4632879518ed10b63a8842c9a031d1c10a93be99fb1694a584cef887a10bc10f8ceb9856192265ecc2b043e358a402c1c1049e20144d689ab1b4617b44d24c5786a607ca61bc1e30e2930ce399873f0f9d30ae39d874d0f9d30a6209930c982f063c11e947083af075c8624c11842e184c231824328e207c400c8021015647ec5e14c0d882e4b0a455c0df115530161ab8de09807121c1e9850f112e226c41d88690c0248748ee483d913220f4996851097fb118c30a908e90e7102c4394bfb83fa123a5e8d5330c912f0e309844708812f060fc8666977f15e4a154bb78b8a4274a384bb5803a0644a9a4b9d8b1e42521fecc5702d9011e02385d907f92e0610b947096ff10443834b75816a42625a5c447042e2c12594c60d0cfa464a593d16d2a8a31123b4d37901491bfe22f867b2359149e47586ff0fba18243b445198a4e1462590c6af28a9223e3598d93111e1baa58cc2f921d12b5e56b80b4961f0e7ca654b018a4a165257ec35f17392be61b4903e91e7153c1c78d9328ae225447942f38d8e0bcc1574af584e2197a56fc35b26092b7685190dd0c912b4e20b933a958b087c0a5875119792b0e0a5941e9583171c32143e78b4a0f9a559c409281d1afe0888d488b872acc03285c28d4f173494c45c39566044416482bd03ba0a4435386991a46073435f8e010b860b2e2d98c38853f1d848d34291853e07dc58782910c821a12148c291053f0b2c560829f26da3802560c61f0596019456086410d062b0c57893c90c062b1446791db1a1d2b164658d3c95870b2c0328dbd15820b2c3408d2329ba3802560c6410222382245ccc0d11721e2c3ca879719f92ae62bd949285970b2c16482bd03b11a762e88a1285972acc0e58ab302220b2a1d7c307272a1cb2165c6410d0a190470483af0d3a2c941658b0f03d6088c31d86391572094c560840317a22cac3de8c111bb52b064188867245e36f255cc29d0536300c14e829b06460cd45fd43af8c821a1c0888e0f1af60b1c15e829d05362c9458783c903d618ec1d78bfd180a0ca460b4ab7923e2ad63c7891a956704446bd4aaf8bd62932555cad3063a2b7a554c5670746039c3bf86a109512a761c580d510712a66339877c952704c47714a8f87be171a1f3d0fd07cd2a261ee842f0a72124a42cc7150f9d10b66cd944287770e4c13583ce870b0e4c13683ce86c30e1418342f1a46e3b7a01cc03905e242f20d8c3970f4e0f3a061c1311f21023e0988135023a3ac2031ceab02523b7a01cd3ad0071016e2d98fea8073018ca1b835f06ba2a4c17880f5011e00e421681b100b601940614063807250dc1af835d15260bc407a842d0362018c55d808f186d06c6549943706be0d741b08859152650dc1af806306c206c409a8a8e8363188409a8a8881870eec7604063952610b4031803900b650dc1ae835f05e203d406181b1011f00940474a958f821a2a0d8cf011dc6121c09a8bbf03622ed2549c2f127fa018ca1b835d06920abc3638a931a0a3082549c1ed010a17146104a8d890e2e22541d4531e5129fe56680b4885b018c061842d026250dc1af93fd15f110b6a1b835f085a030c031813f15062a242f88a8c90b32b0c53d850b15691a6e1ca839319e910b6a1b835f085a04c4544442da86e0d841ae806301862acc01c805b085a2bd457e8b2707c218847f5442d80c617c4a1b835f2a9d06c62f88bc081870bc436382ae80c7134403180651a01018e1788c3f286e0c6c1b0834906ba133425d835f036221646a780c30d3600e402d8063011e0eea061cab715862abc55c842d01862b1446f854319dd2166a1b836106be13340d8869b097600e402d835d06920c6c17882cd00c60f3c047878507762aec55b8ac3155e2ad406186dd08e21adc14a86fd11ca2d2c42c85a709191a6ea1b83610072016c1af804d0d35018e178806301e91a6e2668f6f1ed616cc34d4a79809a)))) (q (q (ReplayFast.packedGroup 6 0x83c21d842f003e0a6466984812a2e334c1898ffb1cce101424390209ccf3fec18981f71cce539a34ec42f07be0f74a1f8fca85331a7418981f71ff6020c3f7887f05323d42669cffb03ee020c3f8886907c6083c1ed913329f11a7634e8ffb041e44cc7fd81f701061fc4434848107c60f6ca7c469d823e07dc7fd80830fe645ac107803b19a63d1c8dd91cb016a1a7481351cb887610bc00d8435014a23e4485815706de0da429989030aee52aa8ddc31303ee3fec04187ef10fe083c21d842f23760dbc299857726aa409e0fb80830fda417c107842f07be007c7098e0f166a31a481351bb887610bc29d875115993d1e18981f71ff6020c3f7887f05324082669c03b0a06053c243894886273fec1ed8313201a121c1ed8313201a04e40fb80830fe6421c1078f432026334c7a384e3280616148025129a252423e953817723fd334e0b38cd28627423c10783df07ba0f6c6f68def287e07dc04187ed20be10f421d842f086a46ec29c858d20262cd47a3831321c946ee8478481041e0f6c0fb8ffb01061fc479f81491e8e4a9c0778e872267019410a804ca11f083c1ef83dd07b637b46f7943f03ee020c3f6905f085e007c7e58f47166a31a48094cd38876334a7fdcc5900763b9c0fb80871c3f0f6c7ee87ef10fe236c7f34df58bda246a698c015003610d404d876899df10ec21a94ac997b387c4b5818112c5316601d81311dcd2b3e87786728b9343bc4bf420f841e17240ca81f7026e1a7400683cd075a25145678195075a04dc04387ef10fe1fd489a803b003610d41ed8e671f9e095c8e59012959f00ec10785c9032a04dc34e83cd001a0eb448380b503ee021c3f7887f0fe645ac3fa9135002a006c21a83db1fba4e4ca0e8257080607041118075015603ac984469d83ee021c3f68871087a10d41ed8065159e1a747ee8e7b032647ac7fd85cd211d1a7604387f110d20f6ca7c83e5119e1a72567c01b086a098c13d80a68d3b169404387ef10fe1fcc843843d085e0f6c34e8585159e316491590168d3b044465e87d31a621a7265ec43d07be10d41ed8def202e493c806469d887a0f7c21a8ea3249e3a622e4c20f07b600ec77991151dcd083e0fb803b1dfa3f9c0ca8137010e1fc4434922f1fce0f6c899403ba3b600ec8cf842f002a024c107842f002a02440498cef001a197c48383ad279500ee00a803b00aa3e9c8f385c9001900ee1ed8cef200a476c1ef91bb016653e401d867d0836176c34e902c807733bc8dd821d197a383c709843d085e0f7c01084350c8e19243648df500761d5a8ddc217001a32f40ca83cd075a46ea65ec42f002a025c6778e0f1c26476c64f8145197a40847a885a523ba21ac60c88c7160a3a428f3c42f002a024c04880550cbd47861ad81f2a3bf1b4c15851db99de3f9a2e4c5c90329475604481f29baf17a45094cef99de375c00651b7a36e266c19289caa36f0c7c18e89969c3f05dc0ba89fc99c310f46704dd7885e005400d8435015e029c049825f03c608644838905032a0c8c18e891d00ee240a677c2491c3e33bc8db83db1fba113400a8c9f1f4e3fbc6eb90611102435c05692af1cf5474e0ab88529baf0f6c7ee840d1cf6100c6eb8111086a5052677c2490d1633ba70fccef0492387c34551c7885e005404983630121387e1248e1f236f0f340ca83ad120e471c8db8944a38f02248ddc1f91335387e088801507b6327c7d389f30236387c65e85a5297a40345a380ad29f1387e70f8dee99df044400a83db238e46ec64f8cef1bde375c70fcae31c3d471e124804d123246ec7fc91c7011207f44d551c7885e005487f51bb849206541e683ad140546de0998194a35b00240cf51ab800a03240cf5199805e495a8a1c27522c133ae21e842f043633aa899c40720093c460e080eb00dd3c3e1ed93972821374e1ed8f0f1fce374c7ee4f0f87b6218493c90049b6b3bcc71c8f111b6a3c3a880c40928f92e9e16191008b5716ac18e8335174d43f60fc800c9da313d442e4ce98c260c3c10a847903e5338601081f299b721a4440935499a7007c089835702313336187821526d1332e24a93ea907b20f443f4caf889e53ca422c133108932962d2928e91bb3b9c73d88dd1fb9325636f84d298fb117420d4c6d88c6090c7134241848218640fa81ef061a0882613c63b0f5e1d62587c2fb161d2fa638286c10f361d5215cc54311d642cca2b82b9273d2ef617a827f22092e8e3c386f926a12d4e1c9826b23412bde385875a95eb1b0c2e04895938a1e544e14845826204d476840d581aa0e0441c46958d5e1e4c375456f872643f21c5c7b316310aee1528ba319cd0a963638c95054a2d4c36280c919950a962678cd315ee2fa41528179195d0a963628ccb0d8e325457b8be90d8233a437684cf19a612f46668ce101962ef4a328891108a22542a2856f0dba0a4c3618cdb0d2a31f41c582a5033a0aec63681ab15ea309a152c2a5194a167a57bc0db0d8e32543618cdb0336309c9fe8af6994b0d346525119a4ce155a670c0d501b22d4c25e8ccc8d2b0e4c17c8b190d2a1b0c6708c2721fb09941e74ce199b617a4673935b19c1172e29785ca95bf041c1cd8ade994b42dc652427185ea09c41e350c5a82a053a84ac2ed06ba0f1a848d1b10c893eee3618ba29f434f0c0434f91808a10027b2c6c51631) (q (ReplayFast.packedGroup 6 0x176a7ddc3df07b6292487789889bab0f7c1ed90ef0cba263c4c8878713250a9654c822f007610f421783df07b623146ea85db21de177c32e90c705820b3486090e90c961b141528fbb07920d8c870901712fa260c065893ea02f17d480b8a1913ba46ee51484d122e7032449d50e194422754065894ea02f17d487084d1202e1e243bc91619456032c4ef50e18336273280bc4cb09a2274c49880c9143d3eee503897f13fe28242fa878913ee132c4fe42a5918a00ec7dd82a5149e066c4ee42a580761e5c3c58a4714a2132c2fa82a49f7726443c589929bdf0f6c7ad8f9b03d6072c2059017130137564628a990e62275c6ea863b21c226940cb898a9bab231439889d70076295c6f78a590f1237526f7c73114ae2a6421e842f1bde28047dd864b025e244a6f7c8c513ae00ec3cb8dd59476133c26089350192288a54cc731045e0f7c1ed8a5321de177c16082cd1baa2d3c8b983cf14051cc63988def2376472c3988def2376383c2e6822f1496296c50182f522c200ec21e843514ba1e1c6b381d914be0b340d98a989c1f383c52d51bb9baa0be45014def8e6200ec8e686df1b6a37548dd86f11bde476c525898d0c7e17bc52e8a150f2e132c52051db8bd226328e6c73122e6472e2f28a5aa2e745cc52d51bb85fa37528b9c3a500761b9c34e8a4b22c318fc70350fd8dc21c143e750df940a17944ff502789b2437c6e848dd887a10bc61582150c951cc6117902703b61cc446e8aaf00d62444733c5e512352abe7338aaf1421399e2f38e6691bb08bc813873105fa07641668d370dea1b1434991d9118a173401d842f0d1237443bf90fb21fa44cc8b090d1099e237451c51618bce2734064892b099e237450751339416179c51050fd8dea1b1446281db00d601b447b89030192242a868c9d520df41bc51050278e62409c2f485ed0bde293450888c5098a275451084d120df032449950279312179c2f28981131e1314462901992fa405e4c184d10192248a806c5ed0bde285a7dec5051299387e1ed806b0835358e5c28ecb03f23aea398c7310c7210f40108ae3848607ba44aca1714321e1c50d4731845e1a22134c895136908be0108e1f1f7a358c70f82690c6e18e41ed83df15c6176c117803b1e8e1cc46348ded201a17b480b4c6998d2264280bca61067228126facdf511f91cc60108730a01b0f6c7cd85d11f49358e70f82690c6e0f6c1ef8ae30bb600846b192589ff7106c266806e9e8f0f7c18a4d6380760f7c1368c59062b1b0c2e342699c3e0f6c1ef8ae30bb608bc01d843d00423d1c5248ffb1ac654cc0f781f3062a09a41368a59131628043c8878f0bea28ec52a84cb14253fee13c82750c7628044c58c5914ae17d43cb8a13099628ea7dec26924b13d1e21e842f1e8e08443254f479c3e00ec21e80210c7607bc137826904da4c7c7a3898913fe29442f685ef0f22293450884cb14713d1e00a801b07b6179c2f285e91302263c785c41b1d6f13440374e678bca285a70fc2111c0d384e52d8a531c1f17b44c64ae395c610d421e867d272210bc1ef83db1b6a375416086f10bbe1f3c3378705158137be21783df07ba171c93d4dd5887a10bc86090e90d86190a6dac2bd0d3243a2571c4350cfa54ec1178b8b086a10f433e939100760f7c1ed8a5321de177c5a782c1059a06f45258ae307961a72571c43d085e0f7c21a924d0e0a4342117c43d086a08bc5718dd50cfa4e42571c3db032636e2117c43d00422b8c11782692a89316662c8a56845f10f457183db0042005400d822f08064e5c039826f2a8908be10d843d085e2b8c1488c2b0c960f7c2e386c307b619f42ed8db5045e106a6f6c9ad134a17b44bc422f852210f40108015003607bc7de822f04de374e970806e9b6b26046aaca1719a717b45094c6992fe1e544c74c5994aa1e545004b2d93ee285c3ca8a1895c72e2c67548ff94be296c3c78a0291bb161c2c48fde8e0f10ec21784c9099e14ca34eca5d14b61e5450142b7948229743c98a5a8533274c3c889de841f10f4010821103e500ee107829900760f6c62c88dd1fcd083e14c803b041e38e415b87f71df9083e1ed829929f21a74107870707b60a64a7c8a14841f1c1c1ed829929f2083c15b83df11fe19f42ed8a130ba240b43fb8ea491ff40ac3fb8ea2841f0a641ed820f11fe53e446748ff841e0adc14c847f1cf51c1e1ed82990835083e383820f0042458401d8ee70532187c1ed8db48e0f0adc14c803b001a1c1c773906f1c711c1e00687071c3e4552383c29907b653e4383800c856f0a6401d83db1de63f74a7c82b7119e405a15bc3db05323f74a7c803b1de60adc34ed28500190ade1ed82991fba53e401d8ef31bde37b421e842f07be10d415b924d201a45948e6900485330f6c01d82991de601946e9800c856f0f6c7ee820f087a10bc3258c630b4a4064a4e900485330a640ca806521fa2b8a14cc03b165a3b9c15b82991e090ade47f803b165a3b9c202844d056e00ec7738d55022210bc1ef801f100e219c1f1848118d21a747858b351d6d2cb647f840b11fe2cb462c93f6965b23fc03d917291ff083c01d8efd1fce384c7078065001a07ec47f808314fe1fc44348ae31856358c2d294b495c700341078195079a2cb2189c1fd13450a665718efc841f00ec1078efd07b63bcc88a8ffa841f) (ReplayFast.packedGroup 6 0x4a7c4bf90ef23b2437c500529f854a27fc62b8a07045e251c1da865b255a0dbc94f9058a55b0a9462b8a070cb61d4c29489fd255a0a94117803b0d9a511c3aa8a050e0a1e345044c57845e251c1da82a5007618844cd8c57140a1e1c3c98a0913fa196c11792598d0e499a62bc2a5045e251c1da86211336196c92c8c5712fd49661da9259288e4ab60cd89caa53f0db41b48a070c42266a3a9c65b0ea610f415292ad253e281a956c2a5045e00ec1e889ff00b61c7c1da8a02a4b318840cd899b06d2272a62bc2750d1526ae1b48c56928f0a9450147538cb600ec117875319c6251c1b483571356251c01d822f0f2a1c5c152869d24b242e413d891aa4b30edc01d49ab807608bc92c879707be0f6c57a89ab1482292c4ec84b51466066c4c684cb142a43bc950c3ed14a549661ed8fd90e3e3f524d5c22f15ea00ec3cb83b50e3e26ac02d8a39131208bc00a801b2196133c0e6806f1ce526ae21e827505fa076469b9524928f08bc21e802125424ab417e89471a6e07ba4a3caf51356292c92c8621128e2762956c22f15ea4ab44c689ab0332292a956c22f15ea0ed495692590c4241644c452ad845e0ed457a85b313454a8601d87950e2e0a9421e80210d3a4a248f74753887a1d4c32d929f845e1d6494dc36f004247823a9c7530cb600ec530878f14ca0a9434e843d00424804944c1ef087a00846c2871103e5499e00d8435014a029c33293ae8d0f10f40108686a40300ec152869d045e10f4010891d0d0f022413d82210d0e0d5c90050e38d3a0da41db83b1091e09ec48e47538cb61d4c871926706d2511a933c9dd25121bd41178af5149e1b1493383df07b613448778a190bce295a944c9dd045e2bd4527819b132149ee3628492a4cf24ec0648a2895eb0f7c57a50e38cb608bc1ef925915ea438a92cc43d0042315ca2350e38ea6293c4d7819d13b91d4e32d822f087a00843ac86c10ea61c2c1b781f2928f0ed40ce89aa8f3f0f7c2e0465b854a08bc01d894524b21e7c4aa865b0f2e1e444ab89590d821c143a9465b8cb6250c3cf82f312a9196e4a6879f12aa49641ee89471242438c4ab86c10926196a871c2a30f3e255492c82a5128a08bc01d83df07ba1c5c3c58ce312b20dd485d86c50cb5251e3cf84cf12a91e7e92c82a5128a08bc01d8021002a006c00f87950f321e3c4ab894d12b2254c3cf870521c61b2c3668b7d1292250c0648921099a17c44a35259854a251401d801b086a496493389550f321e3c4a6895912a64c7c82780aaa4cf0a944a29259045e00ec1ef83dd0dbe499c4a6879112a62564935c291287e2fa2933c2a5128a496436f83df07ba148c267894912422e2ca1f94470192250a92cc03b087610bc29c89570a761e542608954a48f296c52f878714b948fe3c68a5aa47b10ec3628a88872710f421a83932a3147362178015012209dc04b51c7885e00548e3809304f20f328cdc43d28fd42964ab89550f26253226cc56121850a9615284d904f210f4010826d03dd36261ef83db23991366117868b05490eee6fa8912854b24641ef83db0776362413b90a50bbe08bc91e8a53087a008491f84d9054a466a91fd1db1c1e292c3618b18a47b09dc345511185061a2a6c4c43d004244441e683bb887a00846c483baa183264450c85f5149d0efe4d58a4b0c4229721ddc22f087610bc00a923d012e48fc1dd8283077e09f41e88b4f16324304362853b01852d3e5a78a4a877748f421e8021248e496493183bb03dd498e1ef83db05820bd42ef8e12a4b308bc3455247918a0be4860837907220f3a922c03b087a00840f781f3077619941a782f9246548fe91f828312a548fe117868b12a548f6117923d2196254a91ec01f08760d2c08b82130e1d018e0988062a46f10f4010821503e548ce9199237148e1e1c52252378f1a1e4c532523394c2298c3c48a42a4571b2c24952259366249406489b8a08b0f7c1ed86612089488e07c8f22a0b341640cb819913a9488690e8a650f22291290ec7970f16291a54cca9914c21e645224315887a10bc1ef83150c8548563c8898d263e264a908c4bf144947be531878b14c147ae01d8a990f2a1e2c9d78a629eb70ec41db8f5a87930f2480bc34f06ca07ca6eac98d05ea280a6e8c79313f92a663ca879714851cc649c879512510a961c881f4845f08bc1ef83db0e622a641528dd50c7618dc8e590171ba217cc2f891e7942643bc4c051cb87be0f6c52a8a4d135a43bc0cc898e9ba32a646ea863b05221cc411783df07b6405c2f98dd10dc230ac8e591cd8cba176a8e5c42f002a262c4d281db1ac601ac0494dd1852200ec863878f0b92472c4c591cd1ba21a228e6c2f51a6d472e1ef83db0dc6177c61590a585824292863c3df07b6296487789928b930f7c1ed85c91401405e31b829100760f7c1ed8a490dc6176c2ef865d18560b041668a5107921e3c4ff4dd5854a2a64398822f00760f7c1ed8dd5202e176c2ef865d218e472c2f98a4f0f0e29428e5c2cd058200ec5308a630f160f3c50250e18bea17dc52650c7887a00841ed83df045e1cc454c82a51baa405c2ed86610c7207ba80bc03b14aa316452b85f70f0e1e4c5098a5914760e5c26684bf126a288c1e780c905da275a6eac2a515321cc4117803b1baa295462c8a5713161e1c17a910514b137561ef83db1baa))) (q (ReplayFast.packedGroup 6 0x1c2c34391d903ea1a8c62b829924291a8e4e580c512511a1e8b98a028cb70a448b990e28c43258403186df07be0f7438c89610a46018c26786c106b209d408d82a5045e00ec21d842f002a007c3aa870b022e18840488b33015e3d6a310c1311d96049c755437592c20d640318275023610ec217853513a6132406289308433018c46282a50c4208644e58a0700c609d408d822f00760f7c1ee865b19c60dd485d86c51355188603186c10a1736d487e421980c609d408d822f087610bc31084c90a761a1c10c83b51fd6142c512468784ea0d640318621099227740658a288c43188413a811b00c60d6432d822f04320ed44ec80c5126d196e21d842f0a72130429d4219807609d419d835902360a941178c4706f6030c10c83b72171188613a8359127603144ee4359918a018a07cca5d0f2e2902031c275054a00ec1ac80630d3a1c1c00f811b0876441a031c68704ea0d643a789f100c6007c08d843b022e00ec32d904f12e603e46ae90fd0d461b34310474f8d0e018c3a7894705361b3487e474f8076007c13a811b08760d6408b82a50d3a1c1c387468780c6007c13a811b08760d6408b82a5045e00ec1ef8a050d0e1a7450383b51b121c7c3c98c5913fa49644b183a30ac21dfc34985c121bd1a1e1528a0500c6438c87e86c913fe17cc2f285c880c7007c13a811b08760d6408b82a50d0e280c3838063054a1a1c3a789cb140a00ec5048787219e281a3a7c03b054a1a1c5018707140a28243c39201140d1c1e13a811b045e10bc00a809721960242343c03b04ea0d64117801b07b647bc343878f13ea297c1908291076a1c1c3a7868b22a63674341474f87be0f74a1f93d30dc629442f28a588e0f251c01d801f04ea046c21d8359022e488c0314687807647bc152839d04ea0d6438386a30d0e18861ee922b0c411a8e35182748e0f09d411787590d471c1c291862086b309d4152822f00760d641ce874f23de1c2c35193cd128e18823a7c03b054a0d641ce8275045e28145048787140e1c2c35193cd1356272a1cecbe9117d0d66152803b07be0f7485d839d06b22a645028dd1140d0d6613a811b045e10ec21780150d9614d43ac8359012e030a1cec3dd07be42ec13a811b085e00540898c45073a1d3c1ac809700c50e7613a811b0226311421e80210e220e743be8da7054a08bc01d868b0d3949664f0811b087610bc07c8f330a7605bc2618928822710ec00f811709b2044a8f7d1ef0f2a1e3c5325223823610bc00a809701220dac13d8f5aa403007c13a811b087608bc3519107822e1c3a87fc6e10e0a0a443e750cf80760a9413a90e3219e28243c689fd0a4626aa871c2911405433e38286e10f9e1b2c4d5c0cb13f1251e01d83df07ba1e643c789470d96124c2918be914821b84382829121c9251e4a38961845e1d6413a811b085e00544b0822f0eb209d408d843b003e4d724b0d0ff00c5251e13a811b087610bc29a8947023610ec00f9161209e044c62289611356272406589e493570c84911496192c2032c4b34947887610bc08d853507be0f7400f874f22c21b8482790bb287e044c1488d5d12e203e44f74707807609d41528a050cb6148c51387070ea7031c49c47078d9a0452351c6cd0e160d543aa4687887a00841b581f28cb72fa452186e10e0a441c14887cf0d961b34310ca270196276a292c3df291909d613a82f304ea251c3a9865b054a08bc01d843d004214943ca878f0c421a74871928914c9188601d852906da1a1a292c275128e1d4c32d822f0076188429285290d0f1b348678be88c4310f401089aa8a4b00ec11782a50d3a251c32d843d0042246c3438f5b04de07ba13ac9470cb60a94117803b253e1a8c383869d15320ed413a8a6123de188492c89ac84eb1a8c94f85a50e0e196c3a9803b128e2a6429286d5054a1a741ef83dd0f2a1e3c4ee8a65217609d4900837284eb066c0ce899104ea26ba383c6a3128e1d4c32d803b0a521c1c956ca41220f1e6452d47078076251c351865b0ea614a45f486e1253e0f7c1ee8291287e441c3cc89db0336067438389ad04eb09d47ad51079486441c90ec5f3130d441e1ef83db21de179451d4be997d2291c3c78a4297d31e643c88a628e0f261c3cc898e8d47251c3a9865b045e00ec38385290d821a8c8838be90dea261c3c88992a2e7297c3c88a40a20f1b7c3a983df07ba1c666da943e8d471c1c360865b0ea614a494f85a5128e08bc01d82990d461d541b7905885331b7c1ef83dd287e2fa40cd82988e0f4a7c2d2871913ba487486087530cb6441c2928a290e0e45ca883c43b085e441c299521d8ea610ec21784c5099614ca38cd29f128e1d4c01d843b085e1c6495692af243a14cc2f485f51b12131450952af845e0ed494f86210cb6132c957899d0d0e2422957c5f5253d4ab60cd89d88e33251c01d87970ea6196c38c89d91482149451291438192133c49b4719a53e1adc4a3803b0f2e1d4c281865b045e0ed438c914312fa261c1498525096a260c4c286dd08e2123444485ad0fb9450e11780210d16450c341529f928e1d4c32d822f00764a7c9568af5149e27543cb8a390a4a133c83752ad87a2293c3ca8a4ca53f0f7c2948c5725f249ae51c87991499315e1ef83dd0dbe2bd451c8791149649ac5284947845e0f4415283df07b627fc4a38c57140e) (q (ReplayFast.packedGroup 6 0x131415d836105760e0451242bb86b2036426c83850bc60aec26884c5127a032451545e385f244145de828312120a0c00a801b07b63c2a2ccc06f08350e161ac82f9070a036446289de89b30d6417c840309b20e147a382910dbe0d6406c8063087a10ec31089df0d8a0d2442c438586b20e1421e8021072e4414aa283ca89b3100c1ac8f4701b2018c26c848107c218845de8d890cb513661ac80d916320a8c2018f4705f2018c3628621220a2ef413c905913050d6606c80f914120d645018f471b1227fc50085e701f20d6426c89290b32272c4fb84c509610d6607c8a0500760364504859913961a743c989fd0bc60d6459645e3899a12fc25889288b33231407c803b0d3a036450485990da2362486f8c588b331b8414d87cf0d3a362462c8d6721bd0d666c4835889b33d1c4ff8063099227e41f084d113ed12c606489f886130c244938943018e273a184c22f1292032449042dd87ba49ea14cc63907a10456622843d00421c441a58d8503dd036607c803b0ebe045492382990f0e28142cc803b0f0e136406c839113b60f341e7834d05ee3ca206cc03b0f0e276c37c86d9087a00844f8838909b20f34670836312aa03644c782f5070a07d206cc32905260b7431e89c30356178c1e7839512e60c2442387df02de032c06c8939144e12c451a463d870a178e17b80c51271166608a80f900760a643c38a050ebe491c21e802105da0e141a481f489b30a0c48d434985da0e441a483ca86eb10f421d82d10722216214cc0f9140e00ec08a875f248e0dd414c84d886eb0dd452b811514c217b44c844d981f2281c01d81150ebe491c17a827f03b10dd608a80f9140e00ec3af924707be0f6c2ef8299923a0b341608283079d04563af8299022a0b8614d8374822b00ec08a82e1098228948a189d88703032449b42e194ba1e24520411585c2045426884c51276231451480c913b904567a382e1022a2862170cf4705220a643af803b0f120b8451c8375099e3d1c4ea84c120dd0b8601d878905c2134426584c51262231450f80c913a50b8601d878905320b841c084d91eca287a26cc4c107be0f6c2fa898321de179c5114381941e130450542e180761e2403183e105c2283a1bac6df087a10ec36387cf0e2a0d24a2342e180c60f8426788c5125603244e642998ebe03e4031803b053213044fc8f47099627fc1f089f681f3018c01d83a501f21d7c3c5829923de132c2608f47143206a651483e1149d03e607c81a914c200ec1d282e1165a0dd42fb8c6886eb298401d8b2d07be0f6c87783598bd63162170c0f90352298401d83a50d3a29946c48c590bda31a470f891c83533d1c07c88c513ba045450c84c523750456527806308060f8451486c50dea430207cc03b0f2e04540d4835905c2488407c8d850d261bd42f142e186b204540d4806309823d1c1ba84cb208a188425a83a10cca36149d787810d261bdc388853f099e1bd426c822b070216644c18a23125a287417089e48b330f844c48a49126628bc4f582e185c206b406b83ed052a3d8226cc981141628444958a0d13c6284c17081ad0d72035c36e8471052a0df42cc43759e8e018c10c837486c323144ec4359822a06a4031836109b213041ac863d09963d1c310463d80c64ebc2658f470c7a28544c08a110cba375a31ec2190cba18f41f0865b931217bc524463da266288a1acc0632362132c31083590d261bd2310ca1b14a20f8451544d980761e5c03184d9007603e491085e38bc63d1c51c45e3930e36242f48a3a89b346c446286f51472274c3628a1f07c2283c26880c912610dd62658a1486c3006c21a80aa84d318e457a426387b64e5a125c9bd07c226e2115c96d07c2259a06ac2e307be0f6c06a8a9d0356244c87788fc84530f7c1ed91e6835300ec3ca83a5003610d44aa869d23de08ac0d489f10e22361405541af887a0084a3541a9845600ec1d287950dfa0c8c1ba8731007608a418183a50d3a06a40d789ad04c60edc760848e835f10f401081f703e506a6114897307020e9434e83df086a0f6c134891b09b226b41258361109220b411381a9035e178c62c422992e60e048f783a50d3a10d4327865d0cca316413481af123613644d6824b06c220a411444d984f6022456b437580761e54115817512e508ae01d91ef15320e9434e879507b60e8c8f584d90ac22aa466f864f0cca27c451a8c5919e609a463d82950dfa0c8c0d7862100760e9434e8a9923de15841d18cdf18b206bc1ba80db01ee440c933884927fa20b4634824d0455188649c82e301ae1f7c42390b686eb0e8c7b94359874651d213ac3e11471086652583e11449045610c88c500761e541d28063153209d41528a27018e1cc408a86d1149a0f842668b2c854b0f74369849284eb046c01d8a99087610bc29d84c302f624e210cc11b00761e5c13a8219045e133c4e980cb143d09d63ca83a51532276c06280cb0e62130c513422f8c7a273c062892c8433130491e406380760a9413a806304320d64117829906ea13048b04375807608bc1ba827506b21e2c4ee8621018a24ea310c0630076086411782a5099e0a621bac27500c60d6415289cb018a032c49484c913f10a669108a09140e1e244fe422f86b2086403186df04ea046c152822f007610f421d842f00421b044b086210a6a0dd4264865b0f9e) (ReplayFast.packedGroup 6 0x1bc03984bb01e203cc26884cd123a0d643c2891911ba1eac01c81df098e22fc21d84350ad60ba437588d111a6210c45188f310b6274415c89de91e710ec21a856b145a291c479896b072a37641e380f706364d4c5d189e9020e253242dc0cb10b627d44f3894b07220d348d049f5a166519415c897713ea25640838dd8898f01b400a801b1e1e01bc03984c712152a7652685ed1491261e4c385e9147129c629f8543124e26124e2c9c5208a295a532c2131cbd26267ba85d11f0d17964c785e51311298e29f8543124e243251bc43d085e34a251ac363146922fe45f891a946b10f4217864907a120b64168990945f293c4ea833513fd19be2a488fa837b10f400a801b086a007c1ed81bd1bc219ba45fc06d117d27be1ef83dd053635da258c9290962272a4cdc99b066a265a4ecc76d202926f636f86e10f891a8e49b86a313b126ae52d8a530bca292a4b8c3df1a71259e0268fe292c31b44547406d923201b448e492787ba0f6c07384a892130f7c35686af0d6e170452643ed85d61baa171c2eb05c628120efc6bb0d5e276a036c3ed00da259c4b081df12ce241c1c183ed00da23dc08a878511ba10f421787bb097e246c485945f018e234447c80c911d6240c9a4900f289a193c325868487db077c1ef83db21de0a441f647698ed2029a1f6c75f087a005400d843507b6244c4848f0f00e2249c1f68b0f0cf22404328865b11573f6c2058fe487db244c3af83dd003610d41ed88fb19de22ac48683ed0a9e3f5c2088ffe924f1b7c4934967822a0f7c1ed90ef0f7a25c44b3497f955e3eec50985f114a925c608a87c10f7a0bd40ef86f90f0a0f7c1ed90ef0522237401080150036007c036891312364e6c47b82eb0d2a2344475879312da23ec48083950e5e24342a1944f02fa24141e3834d11f125b6328935680db0f6c03649618042005400d801f12c101b6036841a92cf244c48489278bd6246a0efc1df123e10d400d80a5014e0a443708d311e1d077e49384350036029c08a8021002a007c0ef891f0f522586483939b030223da4a3ca0506fa27c2493c1150f56247a1bec6fd06fa0c8c183492181f20f741ed80e709521644a5b40f981f2045450340d9822a0364532477d8d261df246ec8dd123210f4010952691bb237448d88bf9e1e005400d88be91bb247408a89190dce0f7c1ed867f0bb60eea45fceb700e515162a28a36912b0cd419189c890b30c8c4f6484986fa0c8c1dc482d92fa0cd44bf48299d961c9c76f47df8d6e518224fc4f1093d1e5e21f932a86eb0e5c1ba47898c26333215cc78905710bde59288dc847b0bdc5e74041847a01023c9c78917911e2e22d8abc83630be40d841df8366077a3acc58d21250e2e360838a808f116c0234755872e29c208ac71702291d3e00993028e63116c8b446a189e2357a24fc6a1093d1c661028c668e0f10cc79546c7826a2d1a144c45105111a7620881c289cf115c273465b8822536a2eac11d16c916662ea8c0e8adf0f546bf44d983f24ee215dc11501f2281c06c8a650492170c15d8a5c870b0f7c1ed90ee86b3045448e42bb872e1b84010801b07b60a0c136827f0cba06fc15d93970836286215dc0150036374a08ac35900760aec08a82b7070a0a0c26c4385870a00ec15d8115056e48cc1ac843d00420f342b7924510ee07ca2b7c03b0576045426cc021002a006c00f891b0f264e6a1c2c35900760aec08a9233056e10ec217801f04f2197c09783cd214a14e48e3834b0693045c0474115870a13342b7835901b2136449e865b079a04541a4834d13be03144ac411581b20d6408a84d9127a15bc32d8ce10cbe05bc4ac44d9822a0e142b783590b32136432f812f11ee05bc47c44d986b215bc26c919a8b332ef400a801b07b6166208ac3850ade0d6400a801b07b6045434e8bbd0b32044c1e684d9069a321234ec115070a15bc1ac80d900c625dc32d83cd009a059c9af8594822b15bc1ac80d900c6005408a8977072a196c5d383cd02da013434e89f312b21634047469d81b20d641e782f513260b0415d8a63087a10bc1ed865f0c9643642f68a588cb70a0c48f41158ade0d6408a84d91909166614185988adf0e141ac80d90036297c1cb84b30ade1b5c519865b04921a744ec8349269e27bc4a98295099a24dc17580d702de25c49d7864f22a208ec13e89c1131a06ac97f469d870a1a7426689368d3b1a741c246a38192289234ec0c92421196e1ac80d90576297c1cb9263079d15be1ac80d90576297c1cb856f079e0b0417a83df07b6383c2ef8a548adf0aec48d856f06b2178e21e80210bc515be15d83590ade09ac48d456f85760d6406c8a5f072e0f3c1ed83df208e295417a8e0e870b0aec1c2856f14b5178e13b81ee8adf0e1450a856f0bee26322b7c35901b2297c1cb80f9142a196c2f183cb087a00842b795448cb70d6406c8a5f072e03e41e785e38bee37521c2c2bb06b2036401d83df07b60e145de90ef14c622542f58a58870b0aec1c28d890bc6263c4c0863d8bd6262a2f1cd891aaa36242fb85ef14a9136621e80211b0a1c440f9812f24cd0e1615d80d90076298c44a85f713250e0682c898912fa06744bc4361922224241f0890a85770d647b282bb06c228541ac82f901b2297c0d886df072e0f2c12485c319d62bd410c806284eb09d450f436189a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5400d801f117e518c5bc8333139904161ef8021002a0f7400d801f09b61b2c08286ab0e16278c1908294863f1e4401d87af14320c7c18d8335288e273218fc79100761ebc50c831f11da228c37c905514160604264892a863f51643c9853f0a8625944938a0c807309bc01c80df063e0e5c3d09065142a0a4487e86cb0d82136a18fc03904de283c50d8a150f6e00ec3c6838b142d037e036826b01bd00e650c811500721eac50a40df8bc601b201cca19022a09bc01c89810452037c50942298452286408a831f1436283c506854314321be408a8785142e1f0c17490450d2a26dc468838d2a0d08a650c8a1b0df204543c28a0f0452284c18f8a170f860ba48228695136e23441c688eb0ed61e4c29f892712c90c7e3de83ba8453286408a80dfa01a1ef450a40399432286c37c81150f0a09bc50781c105ea285414887bd0452285c357831f00722344475896d0f2626dc397896480734aa41f689cd1256037c01c431f942e04543c28a0d063e23bc46a92a9155e51344e6431f8df204543c2806d12da0c7c4db809b12c909be1378a148713170c12483ce863f0e3c2a79456852b1d545bc426f8b9626041378a1705d20a543c287c10f6a1ea44fb8a1914360e0c35786eb11b21f6c96a8a11098e0ee214ac5cb04de045450c8093142e26042f98a1084df2604036829107be00541ee801b0dbe1eec26784b5022a24ac03a8a0d14320b9c06b86dd0d8243f43558a1b0dee1c2c4f18295071218844fb831f04de09ec4db899d0356419c829431f822a286436f829107be0f7436086ab0e16278c345863b18562674127831f091d1886036842f002a0a0c1e680b506ce0d9404b45cb8b96285c3dd91d9022a28622e5c1c104521b9c2af81151432024c557455f838208a403687850f821ed43d489f71432286c17286af0df21bac46888eb28b225b44db809b12ca153c50684b702ea24aa263c093143204543e089f7049a26dc8228cd287730ee419c8335133a273431c852484ff187c85640938d922b3a039c361144d01b60498073098e09fc4858919052201b436590fd13d2024c55b803a898f13042634361942e0f84526427f8902024c031827f00e6157c267875b06c1157e13f80730b9612d42af875b090227a404980630076244431083e10f1e285a2afc09300e601b41ee83db0e0a157a3adc9e9012600ec55a891900da1b2446e45cb84fe12040498073098e135a13fc0730996133403685cb04fe1b24488427f93d22464049803b00da0f7c13f878f1ad6293213fc919052201b487e827f14a1172e1ef801500360f6c20d806f21de399c4894523940a437c4ff85f30b9109fe48c8acf00d9024e039806d0f6a2462048c29b0d9a1aaa039c073120e008400a801b003e4e6c048806d123a1e6442d4091812201b4291852f12160f7c1ee803b0e821cd4049890305b609fc18e8905053a2b7c85d86ab11f6247c37286df121a223c48d427f80da024439a87410e9209fa291c09100da10ec21788f90a6a1b2c487803b0e921cd40498903066609fe4f3852281ab0cc44cc409380da024439a87410e920f7c1ee829b0d560b14155409180da005421789d1012602441b78073087600841ee801b086a007c1ed89072736246431d8c2714e2246c3c2879d0dae1d6c481827f05264aa43858adf03c623442e588fb0ae22404859890b28ca035448688f7097623823adc9d1123201b421780150122024c538879d123e01cc483836f184e246c3c2863b0042007c00d939b0d9a33643aa875b11ee242c37b8abd28bd23a645f92a90dd61acc4e7427f8042005400d801f2736246c48f890504fe240c47492a892bb26b44d8899f12ba2684172888e959f0f7c6b54abd87062344475827f0ed52aa69568a0294e30dbc86a490f923a243a4e8c9d100da0554531c43d253527d61b791e093d301cc48349e7852224624e8c021003e005400d939b00e6241c0bf88f8923b01cc483806d0f22246446ed0ff123d148e010801f002a006c9cd806d08760f7c1ee843521fa1aac48f915904fe167a1c9c9fb0a86282216ac2d5132509961ee849280e701b4132890b0d96237447c8393085e0054048843d0042405c1ef83dd079a148c1e486ab057a01ca1e4c2c505a20f1a1c9c06d07260f22291c43b003e1c2c39a811710e90f26124806d0b86247436590fd123e0f24291890e929b48fc520494b8d8243f2291c06d07ba2474291922a923b099448548fd8d9643f2479c4091d1523760368265121622fe365875587ba14bc249466f87be0f747098b4f0dc60eec36490be87770f7c1ed81bd0bb50996132806d07761d54337891890b71b0448d466f80da1c1437081c107be0f74148865d0d56244c3608df48777247c48c806d07be0eec328c6c91ad50eee24083bb0792243c03182650382005400d83db1ff60d82263c0631e8e132c1b043c9807601b43c6838b12350eee03683938f6e246213fca630cdd099647e8265123201b413f87b70d11099647e806d087a0f7c01083db04ca43bc3db9017204d099647e81bd0726099417a806d087a00843d083c884cb10f41ef843507b609fc1328ace86b3297c3288a5285ab29c42a4895a81e70b541648c3280e70b1c1e3406d80da23f448c806d1e1e005400d806f00e61334268835901e61f1c6c483ba81e701b400a801b1e1e) (q (ReplayFast.packedGroup 6 0x254a107c6df0d820f7c1ee86ab0e1630ac10783cc819701cc36f806d0772032c06c80f9072e0be40d88389050633ac1e540cb863e01cc37686df085e0f7c1ed803929662d141328f4706d2032c2dc8a2087730c7c03986df007210bc1ef83db077203eca5986ed168a17041328369019616c451040cb87c2032c4ea43b980e600e403683df07ba045406c80f9072e0be40d883cb04ee2bd41bc81a90d8a42ea18fc2f300e70f7c18f83b90bd6098c3288072896f20bc0f542638d020f42039c6b30bd60ee43c2831f00e600e4036843d085e0f7c010801500360f6c380872d04c618e49df80752476176c2e386cf09a61f1c25b84c70c4217c44ae8197201a275a269c015003601d4148806d087600841ee843507b61f0426988e10ae20e54970809b037d0a8e1a582a28e5b0f4418f470192c20c7a359c039063e0f6c1dc806d29f6019c26bc3dd0d66135c26d859109520b0c96b46b38d9e2a3a163c2d1058e30ca34ac2c706e9188631089828be328144fc89fb141217c44b14621931e26144c9895b0be3305444745ef930627e412689b88bd700e42a2c1df14b50ee6039831f01b21b245474389857a0b1c1c4437d92b225543c7894486c30b1416883ce86a7253452f433395521f2c01d431f80720ab61ef83db21c22abc4bf8fbb21de17c44c742a5854a291c2a28976854b0a944b5854312d10a962a4854f14590a8e1a6809684eb098c01c417b93fe24cc0bd894e81230f7c1ee809084df023c1b4407380e600e40ef807314b5077e1ef83db0bee17ac0ef898c84570a8c19f899a83bf43bc52941138f5a0454036839704ee197c8328ba712ae044c49d816f1e4225d2097c43b045501ce01c829100e61eac08a812f1b12172c52b85eb14c104be03987ab022a00e40978a610be2293a097c06d00e604bc21e8021263e07ba039c2910072077c3d480f911fa172c199807283bf188413781df066a0c8c13a89db077227c213ac03904de18840ef8335067217bc148869500761e741ef83db04ea22544cb81e31366093441690ef06a509d601c83330dc2359c4f7422b8d9e2a220efc22b0c4217bc12486e104ea077c52189db054a29340368181033624e49ff898e854b0a441ef83dd0d9e359c35541df84de08ac0ef80390522188434a82e50dd609d4137822b03be00e414886210d2a1b841ef83dd11a6228c39786cf0d561bdc3968503092509d6137822b03be00e414886210d2a00ec3ce83df07ba0a941f082ad0daa09d41b08c892176141418f8a830ea90ab62f7862104560a9401c82910d2a092403682ad11ca23541be80c9255224e41e893ff0c7220144c745e3811229fa1bec9d313b60b9418f42ad80720a44310869504de0a946c482ad0d1a187c1e843538bd6275a156c5050bc6290a152c039144e36242f58a22845709bc01c82910c421a541568701054a09d41a98a2705ca1abc37588d110860df43aa871104550d4e01c83610d660b9437588d111a6210c451837d20aa1d5437b822b86a630940bc822a8eab27941f089ea854b1b841ef83dd0da642ec35582a50dee140c3aa82e516411d561528503149a1adc396875511bd1c0615680390522188434a803b0f3a10ec21785390e020d841528a268e0300e4156833286d325241f0894e855b09bc01c82910c421a5401d879d0dc210ec2178d8913de1bdc156853906d20b9435785e3063e234c45190550e5a1424152894886d3290c0bf8954855b1884368826f0bde1c043c882ad289a0da44c7824f13591e46521818112711d5642189468e031b844f786f700720a4434a82e50d5e1bac46988a30e56187c292426f80720a44310869500761e741378a608c43188401c45ef807217bc310ca051b1217ac50045ef807218840c087011272362452a803900da0f6ca7d80670bde263a380c03905221a5401d87550e011e3604483808eb701d40df92e08eab00e41ef83db0e5e42b4340840708223dd2397c039066717dc199470180720a4434a817900761e746c484d3124217ac4b74695953243f447e86c924d60f8450f8799144d18865218d890bc717ac51d45cb8d9243f21dcc6e107be0f7438890bb13de1b4c03943339b1225fa18fc03b0f3a1a54137c5eb1b12295a01cc26f141e00e44fb8a1506660c7c50b879900760ee43ce8a1913ee285c172879900da10f401080150036007c0bf817916f2259434a88d90fb621244f18711184a0d5c263c09b03dd0ee64fb8a0f063e285c3cc803b05ca008400a801b003e1f1c0bf817903022de44b2892b19b22b7c4e688e913c6434c461431f93ee0cdc18f8a1a866f0a4419b4333942a0a4401c826f020a0ccc19bc7a3129603e2199c26f0072285408289f7141e285c3cc82e500761e7450c82950d2a2344421806d02f2259406d93fd1302093c126899d136e078c1be89e2852b283c19989f6820b27dc5078a1b0f2200ec18f8a170f8e041414a4333830224aa14aca0f1436008400a801b003e0a5450588bf02fe2de214ac2e50f22008400a801b003e4f440bf88d116f205e44b28adf0e02278a082ca0f14360c7c50b82e50f220a4421d83dd086a0f6c082829514164f4446890b3066633644e6831d13c62b7c2b8896511c2364c5064333863610ec2178021002a006c00f8b790a6a0ccc19b8321139a26744f186cd0c762bda14ac31b0042) (ReplayFast.packedGroup 6 0x1b41ed8097035b01a420d409787b6106c06f843b035a4ecc03680d90f860a0c148843d012e06fc3e7871501be01b421e842f0696083c53f8a8f0c9506fe06f843b085e14cc04b806d219a086204bc06d01be036421781ad0f860a0c21e8015037e1b44176826506be0d7404b864b14fd099603680d90f860a0c21d83dd086a0f6c1e382cf072a15c468b41bf80da037c21d842f0a6606fc10cc0ad043108be16191a4843321140aa8778837f037c21d842f0a6606b41ed80d90f861b5426a869100da0a0c20282910782086453f86390cf6166c0df809b246e33a41a6808f127e250c0cb8940837f008400d8435015606fc96889268433037c36a820f246e0f420d6c0df01b21bb406f80d907161ef4036806b05c206b417c86df087a10ec34a83c7062a1e7c53f820f0e2a1f3c70083bf06c608bc2b4420f885e005415141ad81be01b421e842f04ee192457a8380822f0f7c1ed89ab21de2d3a06fc06d043206b406f811700760e7434391d91e8e23141328380822f037c10781ad0432032c201806d057a0ccca70836906e2045c3a287331866024408881eb1be6035404492411a91045e0d6821901be0af41998371041e10f401081f300da10f4010811704dd0dc614e870b06c90da6531820e857b083c21e802113ea032c15e838a86a709ec2f142d5858e0b5418bca9d0be617a452a42c79472487452142bd81962b342028291186618ec31b82c505560e0206fc20f00da0d9c15e80df0f6e0c5a15ec20f06ce01b413e82f5009a0f3416383c681bf083c1b380df04920f341e48353058e0af46194353841e0d9c06f8249079a1ecc1b440df841e0d9c2e180df079a0f243d98c3306d1083e10780cb159a0e2a107c0cb085e0f7c00a83db041e0a44202863b0c6e025c1a983710e8a1d1c33d8c330bb62bfc5bb437186a6032c10784050c7618dc0d6821900760e7486d838086a7032c10784050c7618dc3d788c50701083e0d6821906a60dc401d83cb041e1a1a1b8c6df08761d143a387b31866170c1f58111096e2d340f54353835a0864199835300761d143a382c7057a30cc1e491cd15fe254a15ec2bd0b8609241e343319df6064c77441ad835a0e24065821907720dc486d86cd05360f7c1ee82f305620abc47f82c506610dc626684bf21b61ed4265803b06fa0dc4261878f0ea5130e063893c880b387c03643b9835a0e2406584cd097e436c4948945018e27e21c4c1ad0d9a0db415842e38be62942115c52906de40fa0d6c0cb07b6106c065806d00d60e2429484cd0432132c25f84b3045606b43dc8367079a02cc0aa41ad835a272c4ef82e313b506b614983b911a206b4064893d127224a4171c78f00761ed433741ad945624b44fc8983143a0dc436c838305c6035c01d88390f6a06b41dd8a2287731014064893d12720ee44944405944e0dc495443b98f1e4aa21c4c0cb099a0e2425f877887170f6c20d4389819612fc11743719456289c3c789f886d30cac5a743658dbe1b043e740d5a36e278406a89c886631cdc01d432b87be4be218bc283079909d64e5897d049a26ca137c06d06de40f210cc06d087a008410c879d263e07bc132c63b21950866065806d1c3e086411585cb169d08ae00a801b003e0f6c16482911bc2384a10cc6c10f36142a0d4c43b086a1dbc2b540cb80e601b406581150352036407c81b1050629720d4c0730d8206a4065801500361bd403a82748353032c0398039099206a411582650c7e18ec10c426580da036407c8277036108ae0d48073087a10bc11586c10d86192a125c24b080a104c740424b91e63ffa0d4c0cb00e6092c0d480f90d8208aa0d4c0730992045436f803907be0f741c486ab15ea1b040d4424b8d2608ae03982ff019643a208bc26103e9032e0398f47019503ee07d8a070456272a07dc0fb13ba0cc44d740fb8672266a065c3db007201cca5986df01f630cc1ef83dd0dda1aac065806d087a10ec217864b0c8602243d1871506ae0c5c0a640fb80e61b7c1ed803929660f7c1ee86ed0d5653ec065806d0042005400d80fb0b82045c12587a30eda1dc41df85db011229fc13982610eb5092e1ef80730dda170437980cb00da10f421a824b04de29fc342808904ca0e1418fcd370cf10996132807284df01cc036827b0502099617983808497045c1ef807300720f6c37685c101f653ec065806d002a006c0de83bb077e196c044835914fe09dc13982610f9201d4261824a822f0f6c01c83df00e61bb436f94b307ba1aac06587370e161cd40aa806d087a00848ea40cb80e61b7c01c83df07ba0f6c06586c1022e1ebca5986ab18661cd413285c10431045e01d81170522170c1c483b71405045e1dc807301961b0418f86df00da10ec1ef83dd003e1aac87e870b022e0cac39e8af504de0d941b8827b00990d9601d807304de1a1c26084c684df01cc3608039085e00541b2809704ca09ba195c07301960e2c06580730d8243f401d831f06560da2263c21900710cae06583b9003e10ec03986df0d820f7c1ee86ab0e16045c18f803900da1bd457a84c721960caa263c3db03d61014792811d0ad10ee603980cb0d820c7c1e583b90dea18dc31d8380879700ec21d80150b860e2408883eb1ac20edc4a28121023e07ac4f98d48877300ec03980cb0d820c7c87e820f06d31a1c26784c1045e))) (q (ReplayFast.packedGroup 6 0x10f421d80150036007c1ed86df0dda1bcc26784b50f4a1ec43e79397077606f438a807501f204bc0d9809b073203a2039c0730072018c0bd81a9012e17ac37687cf01be1dc41ba87c881bf0f7c1ed807302f606a401c80630bd61bb43e780cb0bb6285407c843d00420f7406f81bf025d037e039817b035200e403185eb0de60f6c50a939700da005400d80df25c2054c03a40df835201cc0bd803900c617ac37687cf07be0f6c04b80cb0bb628549cb8015003606cc03a83150b82037a0d4ca1500720f6c6db840b1b7905ee3728c94812f285404b87cf06ca1b2415640978072018c1ef8c33142a01b400a801b07b61a4c382809714b61bcc9cb85c1037a0eec06f807501f204bc0d9815384ce0762097c359138103e601c83db1155037e1ed939700da019c08b409783be2852039ca1501be0f6c01c80731b6e025c1ef84c1055a1b3c85680f90f9d037e1ed803900e6077c6db809700c63f4c52d86c5095e1f3c0d48fd70afe2902039c06d07be0f6c03984c9272e019c06f80cb0bb6310206fc097007201cc5c584c901be1f3a039c3db272e102c03940f98072018c21e842f07be1ccc56040cb8072032c031407381f2005400d8075012e00e46de811500c601b421e83df07ba01cc7a386cf025e1f34249837505ea09f41e38363288642b2039c0391b7a045421e842f0c8601cc7f141158072018c1ee86cb09261cd43e740738c3e00e46de8063085e0f7c1df81151fbe2d1415e87cd095e0e140394115877e00e4031806d0a0604d416e87cd01b2254a07cc03900c60f7426085930926037e36782ac81971db40de409780720f6c6dc8a1508163702039d2a1146500e6036803900e601ac06540738716032a01dc2670a5900e604b8073022a00e401d84cb169d00ee06f803b01f201cc4de809707be0f6c3e687c90dda045c2ef85db05921db43e741179496476c52941158806032a039c07304ca00ec08a811702a605f40c0894482a7037c01d80f900e61eec08b8e170229045e06f843d087600ec039833705221b7c07c80cb07b61bb43e787150f76106c2178533022a025c0368cbd020e0194056804d02a60d5c325411581be00ec07c80730f760cdc04b87850196134425c84c5127624c449e8933125e24b435c850505721be446f85b10e5101ce04b806d07b601cc202841b00d2045c01d80970a4601cc20281150076037c07c87c71b12025c0c0898714750456039806d07b6106c0348405012e045408bc939126617cc491411580e6037c2028097022a26441518a60822b01cc25f8405012e04545108a270be6260a08ac03b00da01cc1ed841b01be03e42c98097087a10bc08a81170192276c57c820e822f031c4aa411580e60f6c036841b00d212fc08a88d3018e228c01d8405012e121c08b82b702f5045e036807307b6106c06f803b01f2164c04b8785087a10bc08b820f8c962b3208bc353207e187c18d868c822b037c01d80f90f0a517c08a8a28812f037c01d80f907be3d1c2e380730d9e1b4404b87cd099a1a8a04bcf4700e6100c1ef85c70da21b3c1e885a501be00ec07c806d087610bc1ed8263080a19ec31c92b90836166c07d8069012e22bc08b837306f648a43e384b309620864a58820e843301b4010810701362e040a7420f81be00ec07c878507b618844ae824f1312065c4eb4117a96207aa04bcf4700e601b406f803b01f20f7c2e386cf07b6106c034859109aa129434886990da2101418087c70eee025c21a909e822b037c01d80f90f0a1abc1f686eb05ca24a201dc3df0076045436785c6822b045c0368219022a1ef4039840508061eac107803b090210ec21a84ad0ad60b1c08d944528fa0b3c16a878d1ded0b56167803b0902086408a81170f7a01cc201806d058e046ca3e9445041e10ec3d58435095a15ac202838129520d4c044867b1e110b3e08b8219022a1ef403984050f56083c16742c78432045408b87bd00e6083c20287ab058e0b3e16a8219022a045c1ed806d05060f7c2ed867b00990b1e107843b01be10bc29c82c707b6086408a81170f7a01cc107843b0f5610d401d84ad0ad6401c88a901a858f083c10c8115022e1ef403984050042005400d801f058e14244aa8b7d056f17cc49f411781960adc08b803b041e032c03682cf01be086408a82b70f860e5c1ed833304ee0d8c13883c7058243647094333887a10bc1ef864921590b3e01d820f01be04bc06582b7022d0af6036827705770d8c81e42b7898a00ea10cc03b01be08645308265898a032a10cc0df00761b9c03984051322086413282a38be6293a132c3dd23f1086601d80df0dce01cc202899107be12442f985c7149d083e01d84c1097e01ca0dfd0bb03e903661b1903e812f135490389268077036404b80df00761eb408a81bf14b9042e0858a2912ae141c522403b812e036401d87a70f5606c61e881168217042c7de894880770e5c06f803b037e0adc0d88b1905761df20dfd11100d9036606f80d9022701b421e842f050609dc32440d9812e037c21e842f036201cc20280d9042e044c32440d9812e06c406f80d902271eac6c48115132229842f68a5681b3025c0d8839701be10f421d842f0c861924089853308760f7c00f83db1c26177c16083c7146a0d2c1a48952812f037c03680d9012e1efc3e080731c3e0eec70940978196) (q (ReplayFast.packedGroup 6 0x1cc0cb810b07be42b4292809300da101401c83db0836018c2ed867f033201a43278d89208a1e1406f82750bde4aa446880c911d624ec0828924821706bc0d8807300da00e41ed81970836018c1ef85db0cfe01a43718291021605f41378115061105f60d881970dc6042c822843d004246bc048410b80ea06c4039840500720f6c0cb841b00c60f7c2ed867f033205f40ef810b1389077e06f81b100e6101401c83db032e106c03183df0bb619fc0cc864f1b1241143c2890903be23bc46a86eb05ca148a0efc03900c61e1408289c7136a0e0c9a441058072018c3c281050df24d5a06fc1b100e6101401c83db032e106c03183df0bb619fc0cc904501bd05f60d7807300da0f6c0d88197083601a400a801f0036378416682c10072018c1ef85db0cfe1f040be8939148605dc4b994d3212a3d720bec073080a05f452785f3132105f6039806d07b6106c034803900c610143c286af02fa1bac1f682e9124505f60d8803900c61f040d78197208a005400f801b00e60f6c6f0807500da106c1ef85db0cfe01a416082d30c9e36240be82e3218d05f646888eb0072018c3c283dd07b61be49a4876726ae0e3c29f89bb124a257c254854302fa534c5c941af8362065c822807300ea10140d783d1239625e42f989a2833301cc201803900da0f6c7b38f69089a11ac43f87ef015a447c75d4197807206c4039806d00ea100c1ed8197134a09ec0cc8f671ed22dbc72780ad26463aea0ccc07514aa066452b86af0362065c039840513160ba436b80390806018c3c2843b085e0f6c0ef83a50f821eac51d8a59041e254429c85091faa3f7c6e1844d08d6221443e913510e2095c1f986eb03560e3401891b8841f01b40cb89a504f60aea0efc075033201b40d88197134a09ec03984051316280412689bf03be199434241df80ea280401c80630f8e01cc266893500da026c0ba896e833306c403a8073080a262c0498316832f01cc202898b07a2066452440f180ca3d9a03ac19701e201d42e6807303be101431c8dec83bf01cc0368e071c1e09cc9dd41a9887a10bc36586cf0c85065e1e880f082f701b421d842f0a660362085c991049a281a082c993049a282203ac07501e103ee1038bfa81e317340398317080a179203ac3df00ea03c42e386d1032e276a078c5ed00e9025e01c80630e8e365c6cc8c3280eb01cc03683df07b6101420d80691246171c36786d1130603244be407380e600e4031809701e201d43de87bb020901d603983df07b601d487781c112fe024c03a8073012e285c01c80630abe025c50b8075038201cc1ef83db21de25fc14c8961139a0b7c4ce8a19067e1abc0788a1b0df201b4140803900c61e1437588d311464ffc395827f09b503c604b807300ea01b4140803900c61eac3d493ff0529025e03983df07b601d487781c1012e00e4031806d07ba4e5c205806701e21eac3d187a90f3a25fc26d82990d9e258485d80fb06e63e6a078c07300da01d414083db07be43bc21e843501e20bf4085831f0d09042e085803900c601cc07887af087a10ec14883db012e102c6dc86ed0f9e1c543de8075085e192c0bd8351288d05ee01c83db1b720f7c87781c102f60bdc7cd417b945e179c52b89d7066a1722085cf4701e301d403981c107be0f6c877897f007201b49cb80670502135c031407580ea042c078817b0bee403452a417b8c7a263a085c03907b6018c03980f1055a166c33d83d081e301cc01c80630f0a0f6c4c08a17201a17cc5098a11208a36242cd89b71436193c33d838d0656149450c89cd26923ac4477407580e600e403187bd066e1eec082803900c601cc3dd87bd066e1ebc36f8097052210f421d842f002a006c21a83db272e102c03a86ed099212f43e792b90ad61c547ea8fd702160a9408390c4812f01cc148803900c601b421e843b085e005400d83db1b8206a410780f11b12025c3d787bd0f7604149cb80750dda13243e792b90e2a3f7c0858357207d025e03980f11b124114107817b03be187c342864f035200e47b480630f0a10ec21783df04320ab41958525215a4ae47ef8135012e263c4be8993132225ec95486f911a223ac9ab409780da17dc4aa89c301b2025a10cc07301e23624822820f03be187c01c817b1ed2260450b89b70be6093450889f706562a5411440f183be187c10780f107a23082078c20f02f601cc0ef861f0d0a00e46e083db0522018c21e8015003610d43de83370f76041433c939700ea1bcc0788244841f05ec03981df0c3e1a140d480391b820a44031843d08760f7c21a83db038243bc14c897f0f5e1ef419b86790dda30dc3e741df835200e41ed8fd300e6018c03683df076a19ec31c8fe50bb617445098a49272e0ab42fa87bd0f76262c5008a3b00ce06fe0c08934835300e40bd8f6907b63f4c039806307be06a41da867b1fca176c2e88a13134a06fc4c585f7049e29543de8a00837f0f6c01c8fd300c601cc0d483b50cf63f942e883df0bb601b4509939700ce24d46e08291186610bc21e864b0b8e1b3c3688a23036703244eb41a9807205ec7b4861f07a216cc189417b87b600e47e9807300c60f7c33f868104c63f942ed83b50ba216cc52441538dda1f3a097c14b174903e609b80e98416021a06fc98f1386025e1268a0480e728542a281a900e6285401c806300da) (ReplayFast.packedGroup 6 0xedc8308887103a474c0c342c988be4e448398266858f04ec42b884c81bb009405680dc858304ec0918e3c857b01f47af42bb88be09d215cc4df05690ade1088bf0855f0c440f942ad8aba15943e54015802a1462072c01501c90aae00a8bc2836b00540da42a5802a3e52151c01525390a7600a9068853700548194299802a4e2a14ac01523150a0600a870884ff00549a04275802a4b12137c01520e109a600a907e84cf00542204023802a008a132c30d047e07c2036c015042a340430684631f2a090c7d9808528e20c440c881bb0d5619e427b806c84c70054306803708c63e54121885323f645b40dd86730cf219ec1d1856500d9095e00a8ada849b19fca8942298382069a10cc67f192503b6076933a841f236c2d9864c83cb2d149d4873521ca14d20efc40b091e1c9c226846b10fe442407d919c83af4b6406841bf890e143a0decf7f03e506ce10081158b66072c08a41b1839647ca0d7c015088a2c1423084ef03ca460a0d6c2131b9906a63098bd0833316f40dd936c832f224c24c417d89de4c720bdd30f21cd054e0a19144822f1c9c313866b2249044e05a925b2136044c7da41158c56069c19a825a8227088c22585d282171fbc43f8ad2820b17149b640f38c2607d206fc6d305de0aba06cc3a10cda42c206ac36b0555015e36780568197138c81c40c790fe397204bc4111bd1024e0268f6c81234a541444075802a21dc56d90c280e709f40eb406d802a22ec76a877e80d310347e0403b8b660f0c46d4039823e3c6a00dc1cd042a083400d803900763e147298f8700d2463c1068f75042a3e143f8886925023da2034c20d042a3e1401e911b0806233c7b440639aa21f3201dc215041a01347b7820d042a00e40fb804d1f723d9c6c093ea8073084c10a820d0043013475d401f807a116c20c83fa8037084c10a820d03ee006c7628ebf162a104475d401b842a08340fb801b1e1a232c7c2401b8bea085410681f7257a3e14a548f6e802b00e4031807300ea006c3d784c51e8e005400f8a4f0d7a28a200fc0150d721adc510401b802a1ab403a86df00e600e40318b8b0f9e006c525879f0e66131452e86b91449006e00a807500e61af42628a24802b01d401c8063003600543d987af1405005600d807500e600e4031806d087a10ec21783db003e008401d87bf0f4e06f4262853305c20c2406c864915ea00541df8fd925ca3fda01dc01b140e008403a86df00e600e4031843b085e0f7c1ee83db098a132c37684b90a6627e44fe87c913f611c428290bb0dba12347ea8dc51b86278444487cf0dfa1f7406585cf0bb62802010c07500e600e4031843b085e10d426587bd0f4627f450384c5097214cc4fc83930ad614147f4401f80ea1344039401b803601d41b8807300da10f4010803b00d6007a01dc0750072018c3cd87af07760e9408b80750d820dc436f803900c61e7c39980970c7e024406a401b80360bcc03a401f807607d200dc07500e601b400d8405098a01a4049827b003e4062034c0750072018c21e843b0f460a4436f86ed22921f3a00fc07300ea01b4262838b00d210141ef8093003e4d6c912824d0331024e03a8f470701007e0398075098a01b401c838b00d2101413490d10bd2295c4eb83351bdd006e03a8073098a13443514015802a006c00f807300ea1a4c3cf803900da0f6c26284d1022e01ac73c8e6f126e28942e881b2803f00e4031843d086a39a200dc0750dbe01cc01c806300da1bb43cf87cf1a3201ac08b401580ea1b7c01c806307be005400d801f07b60eec6f085db05921db40a9407580e6031c07980df0072018c08287c507b601d4217843d0126190c25f86e30b361db426689ef0d45041603a80930072018c1ef83db0cf6176a063c07501e6037c01c80630f9a36243e3407581be01d4039806d07b628040638a3b083601a40df40c780ea295406f8a0105ca03cc52b86af0126187c039803900c61e1403684cd126a04143d484bf0b2629643758a230df2234c06388a312a2032439589d706722be44d2410580ea295406f8a0105ca03cc52b86af0126187c01c80630f0a10f42178643137a1f1437588d3114604144f786f70e222164395410580ea01cc266893513ae032425f8a2281e7037c0498075012e03cc500810505360a744eb831d13d9041603a80f3020a28ec049803900c61cfc21d8435186643f4372915914b228c42a18dc8820b01d4079803900c61ed452940f3812600e403180f312e1037e049803900c60f6c06f87b701e604141c290d9169d041601c806301be1edc03a8a5281bf024c039803900c601b408981050f56037c9dd8e1281bf0414217843d012600e403187ab01be19243d686e100e601b41ef80150036007c1ed85db1bc21db416982c905821f3c0d4817b187e0c22082c07300da0f6c0d680930072018c1ef83db020a176c33d83ba820b0414049861f00ea00e4031878500da295452b8a59126a275c35786f907da0314469895111461cac394831b067e140c81f89a4820b0f6c04981130c3e01d401c80630f0a0f7c17680df0cf61f042ed8a5514ae296449a8a3b0d5e1be41f688d111a623ac45187930e5625bc18d8395078d037e176843d085e19241ae8a36812701cc01c806300da0f7c1ed81b1083601a40d7810b0126149485680df0f8205ec18440df8362)))) (q (q (ReplayFast.packedGroup 6 0x155c24a875f0cf217340dd803b003607ba0d7c40b035d045645e805d022a083e88a8ee2822b0454a6388bd00ba019471541e191b621f443888851182102c22685d10c0621cc94386530a964fa208ac8bd00ba04540f08eba822b22f402e91151dc6072c20588db0b6607f4107887f110a442441091350fb2045431281a704b617fc30386b505b61e54a2a42c98886183433e823504224944a388c6317e21b240dd819105910e5e6b182e31ed50e3e2c98f8e859308d48a382c90ce10e1e6c6866686a706ec33942e39ede0d6478a42b9a1b219e2093c0bb024e0342151cdc71f3d0a4e153813d01a5078602e94c71d8906b63af8f2681db11cc44640b38af20ae204cc60d0dfd01a60c680f280bb03b40348445052602cc0f0805d01320b8c10e8b1a81331fdc14981ac80bb01a4076840b01320172149c069028e102c02e41e1889a4ba40d6c40b00ba03b40348445016602640c993151cf103b6205806900ba34d407681ad00d207841cb87f725ca3dc20f0c1ad262a0e3a0d6c06900ba34d40d641df8266199a0d6c0ed00d201740a384f5088a06b40ed81df1a661a220efc3e90836072c61141ad81da0fa41c381db083644c2080c1cb04b503b6034805d09ea11141b94069881601a203cc4df0af204aca13406995e20404034807916960df203cc0ad0c3e16cc1e8905080d3017408081db0d4a01a41be844707d2106c88a8c231ce601e497290d7035a2204151867b068a11ba034c0ed03fa01a2080caf100ba11340ef9317015a04040f08b4b14f1078643f8867246a221489a81cb286a2d2c1da8667026a0514545410180ba06bc08041df80ba11341f4841b03b64c5c43f88851102219c89a90d7246a01e41df8e4f028a04d40e58b70835f16cc2c288db110a1f6489a887f104244240fe81cb23ee04d410790570076096c0d385ff28f21c9438d86050db60ecc149848303c21baa0d6cfed0fee3a5a080d18103bd01a68c0839c80bb01a4080805d06a62bc4222931511b616cc71d887f160a06b488481f725ce3c7a02ed31500b9065e057937680bb2bc41a9810100d2065c02e861f071d065e0808353278a01f4034844d11b621fc442887d2212230443883a9075e06bc30188730ade11542e89287006600c42758653071a089c0cb882a835f06bc7c943af9cb6180c07d90568753111430c827f2882395a1a4c3490fc50d4e578810114f22d2c08083531ede1fdc72c4353820201a41cb87f725ca0d4c12b8f70872f393ca5485b91cb6360c12b8e56860f052c7e342e9839e349a080c44d060e11ac442913510fe2084884861f00d24ba4174844d08d622143ec913510fe208440391090a0602ec08e81fd0b66072c82b820f286a069c2ff825b084e181c35d879507520ebc08043878492076c02681cb072d0c1ea3d8307089a0e1c5a58dad1e6d0e6687290fa860f01a4124844d278a0e64183804d035e3fc21cccb4b053a36b473a43879b5a38fa183c249089a0fa40ed81cb1b5a0f6a0d4c613288606a215ec6470c961d1c34440eda62a3952034c06907be3ccc98a8e7301da236c43f8885100e230459a8fe908c2460c111845528823fb2076c06907be4c5473980251fd60dd415e406995e20f7c0348f1500d20f7c183839907aa3dbc07694411ee10c1e03483df07ba0e6215ec0ad07e63f1a034c3df11b621fc4429109104244d403482bd05d33cdc0fe85b3022a072c82b81a11e46095430082e8857b236c43f880723fe46441c383d5089a0af43818129291221f44388885226a22640e58585167a2cd4a1a848309120c1c423884b112623241f786db0b9e1a3a174c223031a3b22034c3df1696076ca3d8e3f11b621fc40391ff23220e1c1ea844d057a1c0c09483e90836220486b887d10e222640e5806915422dc40448bf303f2397c18388471126161459e8b3505d223249438e7887e73e9c0a843eb86b630121efc44d15c90f7601280ad088e3e9c8eb43db876a106c61143cb842e184c3a78ece879307f45e043c780d630c21dfc3bf00f2393a1dfc0790777072ca1a8e5e877344d4a1a439d91b64c5443f88851cca4424410913502290e6698a8e4e872f106c73b839387a24e721c7c04d1c9d0e2ea3b90e6871313e4133438588c248221c0c2230a410df60268fea85ef0bdc71f4375888e3faa1b9c46305290dc62ab860119fd0dae12b8acc86d3095c71a435989ea0d621b2c4f504d10d7e2d2835d8c260854a8f435982921e220d6c445015a06b458243578c1a48c2059c0b3230d026604c8d9c86a73c547b18f6c86a311141a5c61904fd0d263fd8d5280bb084c02e412f888a04ba19fc7451ada383219cc7fb1c090b3e167800d0762123a19bc4ef08c2099a199d31b0a6509c634d827086571d2c7cc431f84ce127c93e431d8ea2087c0a59536862f081c393813b0c510c462268899062238cca0d8d8d1c510c460b38d8d1f7e38a40fb8310862b0bb41544313861e46d40f9809b08f10c46393858520c221fc44c910921e90c3601280ad006e460c8bd822302ae09547888184861300dc3b442e583f20b920d2c00903490c06393917885ef460472f42e98c32090c8c082131c7e32340f842e5826641f2171c1931d410b2622f828105910b86223821d015e44ea16fc5a505a90b7609d8dda85ab111c3099078859f0eb46fc42cd8b0a) (q (ReplayFast.packedGroup 6 0x360c43683b90b3d0a06223821f050227ca1adc4110d8d0a0630691c908b60fb4992864b05020d6c280847b080219847c444c5889e15fca39921f0806125488d44c38822047c9f044b791ae3bfa258c85f21e64f5a0ebc13b054e327424381d6895f16242bf901289530eb4a254455890e115494744a5839616e40fd905b093f063410a94128933477444e81be892f137c85044938cfa08448a390c323290efe153813d077d123620885b9250a49fc09f8f7688ff08140fd848e83c321fc44c81e0855f08541574473848622b48958c4523090ae622182b8877f46b40684061877e018222ad4bb0a290fce689864484ff1604a12401b8c1a44ac10a801a80c309fc03042b989ea0a9213fc3f3000209fc1fa8ebe84ff0fcc15c827f07eb18341219293182109fe22180010c1a38bc13f8ef7081e185c22987e110e2503c14cc5cd00eb118c30682430cf219cc33d807505320e8c1fa42b987d2098e23184430c1a098c12182151a020d747d98c1705320ae2226d07509b111068358009258110f626c81ea885f087ca2141a98886085c9488013035110169d08efc87cf110c32183e70a650fce030840507e6000422182a509ea1374306827f1fc23cc40fd842e881b110c3a8831107ce190a202d27907e700049518f68835b21e40d643ef9b5e3f821a9c3b70b0e061a0d6c46302ae026c0d6855680c300041a98061077e3e021d4d3d71b1a07aa1a9c0610c3e0ea41a9800101c2019423f8e7086a700047b480e1880e4902030c0610c3e0ea4000840724a61fb443c87f5226a072c1f4840506a64e5c01b84631fbe183412a83ef044619d405580990ebe055c7f0845309be15ec2ab4061880a187c1d4800107d20d4c921840d00c24a147ef40618002187c1d48463080a18341f48037115a090ca68912b0ce60fcc0dd87730eda2b8c0fa8215184a03840f58023028601845dc435388c618340fb824306a651c221dd13522d610d61db9136880b101430f83a90cf60fba217c15b229d0fbe20380011fce07ec0e583ef24a510369428e70880b19ec30f83a900020fce0fd928524a6072c7f383ef87b61fd21f6cd670d3e140434b85c687bf16e40e6930c87b744d4a4843a987520f6c0008af11df10f6e1d4800112cd0ea61d483bf87d206621d4c3bf07510f560e681cb1ca50efe60883e900db087c03643a987520efa1e3c21505b50efe0008ef51d7e18341f48edd23da48b443688271f5216e426c818d03d60ebe10a8ae28373073c0dc43a9875200041f48065075e0f441df80af08364e5c7f185b915dd0efe71a91991dc50ebe032800107d24e5c1708edd192238ba1d4c001075e0ea21d9d25507c90ebe02481db005e07dc00083e908364e5c1d783b3039e2a84036919f1fc50ece1d98f8080db111c152860d08c6090c3208c1102062b8c03691b5003206ec34b86930a02214c2b28678875307dc1f483a9077e0f1c7468acd1fc50f1e0fb8447160a076c738841b272e34946918e8903f2072c2dc848703d6307c60d86cf00d90efe0fb8ef91dba38bc77a860d0b7200dc0fc885303d6090c0ab91b523ea3aba1d9cd2b1ed10ebe75f8edd1dea121c90d43a99f0a394c75f839d888e2c121c6d4731d350e2e95d8f38871318448724381844629d2145c28b1ce90dc61018fa086af07fc09b8fa0862f50bc1d6815707020942188c44329450b6e05a8dcc844b16449d984d50de64b42107c4430cf60d5a0f0c5790a1907563088388822b15fc43c84e902b60dc46bc406b844a1d9432c4001a62a000202ec243013100ee3098032800322f402e8001222a38aa00dc01915c50006032800103aa00ec00d88bd081601742268585262e04544428ee11d7644d40e5806b1dce19ec2c88cd1078e2c320eac01b007622f4205805d089a15e426f90e7022a221443e913510f2019401b8ebb03960ad433d8ee700d7019475d80370c1a090c166943502463b2c7558033842a46d2000c00100ca00ec00d88bd081601741f491151dca3b8475d85d12676072c4428585226a50d47658215182e178401985910d12337461e806b163900ce6678b0b00d630ba018c1f9033d0006205803b21ce21f443888850fb2230443f88210af2045400d8111117a017422683d51a76350469f8ee500ca174443992871d76001400080330062125c0e5838b09ce07542fe86090b6e20fc3ee868f11ca23440f08ee70ec21ba432c82251031078630980650f0a4aa41f686eb033e0b640fb81f91ac6099460b87df0e8e4b840ec8b40822b336c91a403b917a00ec02e8e310036110c08a82a509ea389430f83691c66102c9e2411580ba00ec45e81151c6d06be05a8aa6822b00ec02e88bd295238aa01dc065003600ec45e805d11b621fc4038867246a183476f844304fe0a9477084f5166a3aaa01dc01b117a017446d887f110a219c89a87d9246a3b9475d81cb286a07542d28edf06ba3b2a00dc01b00ba22f4107401b822a00ec2d988db10fe06bc0f08899117a01741138065046a186423183111c4a048c00d84e30fca38cc7698e38803716cc46d887f00ba22f42bc83171c52056c00d422780ca38da0f0c8db110a230443f9109089a1744301887303c253ac6d884550ca600cc38d838d0ed623c4113403b822a06bc45e805d298e3aea00dc5850c32236c43e8879081611341f484df1572) (ReplayFast.packedGroup 6 0x55c81c4075835e018403a805d0572095c7568f631dd906be20b829b035e017408880630066358c00dc0b5003506be019805d00ea0a6414d811100c606e40ed8ebb035e3b9c65783db110906be33d81ae8537235c14cc07500ba095c7708299132901d620b807500ba018416d844f05fa0a6c0d68f6685b701d402e82db0886018415282b904ae13747a08f7924a6452c8a687ed044600a482f924b20910b6e03a82c980ba0a6e08882c880eb01740d18075082e113c30f8503053606b47da8285072d0a6e227860d053607dc23f8cfd2a3d0a6e2278f1280eb017412b81a3039a01d416d841705350b6e0fd8f6c853701740d181cd221a16941ae805d0066110c16d407580ea17341c041a384ae132a031c45b0c1a19f49c88443008616f411d82a522a2175c87584f10536493492787310d86192413b859300c5023e0e785fa80bb00cc0d1805d011e1044739408f8066023c0d1805d1ce6217c437916724a639542dc927f27ae39946c6954080bb023c02e82fd089e06b40d18f6b011e017417e84170346113c5839113050a08147998d8d1f3d0bf620b8bde80bb023c0d1805d05fa01741d7c03329bd0bf60628fe9082e08ec6c890eb02ce3fbc178929527b1068e0478811011e017401981a305fa537a1b5d14b062f088ca1c42fd85fa08ec875845b0cfa3c9c6c8856722ca4fac3f887ef080621a443f922f1bd239ea17ed1650fe221a442f8e74834716140d142ef825a138c7d641a3811e017401994df047643ac0ab81cd082e04e417740c5839a105c90585b924ae21b4437927f000a209c3f581a3018a3032047c08f006638c402e94df0b7a17344ca8ede82f712542a8408f80ba00cc0bd94df039a105c9b0804308b60444306867d047616f48a8808f21d619d42e685d9132a3b842b0877325a2059c2c28ee71d5637a42718123186221fc13e82fd113232ec67b87950a210bbe07787d482f70174019817b1c66537c22d860d0cfa08ec87586750ace16149f584030e7238aa0bdc033089e36b47154099882238aa02ec09900ba01840198e7f02f63ddc92987f121ae39fc131c0ef181906b620b948082f716f42e689951fa9017604c80610332123404c8033033201742c2817b24a6443c8ba417b80c23d9a02ec0611ca2494c3fa913503f6072c02e94911d0d02660308eeb006638b404c8ebd0392105c0ed8edb08362f9461185830cf63bca04cc0610b7a17344ca8eda811f137c2bc844f047619f401c84170052439c8a89049035a21f202ed2530fde21fca138e8114ce026201ccad9082e05ea019cb4b011e00cc131805d04ae00e415c803703f6494c3fa8827250a41ac201818d223653449d382cd894e05b2019c08f00ba00e442e84dd04ae0ae401980651e324b7c7c14263811e017412b82b9006601947988fe11ed2047c0ad81fb0396021c3fa87ed226a209c82f9491257e3f9c00491f1041d023e02e80390066023a122c18d075d023e15c8eaf04ae3bdc0ad885d00ca3afc6a484f109ba4d8401b8463023a45bc82f881308321e2c88d80470536129c122840480bb098c019803900ba0b3404780810fda417c91c8f49166a131a166c263059a0174019860d24a61fd441384a50b7210f2166c05d04c600cc03292391f01098e02e803900663bd42dc813523ba121c4359087242e3edc77b405d80ba0b340fd8263007200cc04780870fda417c1778fb700663f82177cb351e610b3601980651ed1098e02e803900663f7c1f7860d00ca3da40e581fb0272021c3fa913529223f9c33d88b30fe6421c8b588271b7a4d8401b857b1e86213418b84810e2e07ac20c878b093e446c02385a50942129c16b86f30782340c3e282ef13b101760198edc8073098c019806100ca3dd477481fb1ffa45943fa913500723f4c16680610396524402e9004859b01847fe80651eea07ec09c91651e7a1fb482f87f5104e11047ff403980c23ba401c8daf1ffd00e60308ffd22ca1fcc84381390af6137c0df8fd280672d2c032803306d60b344308038848b1244306867b1166164c0b68244807316e4208927f1b0600e408f82571e390b361b582cd0066131492987ef10fe07ec01b84192236129c7db914b0396088c63b8fcf21d6167c7d9816c898b0b341b58065098746f47db8f6c848b00dc0328521048e091497086f109b50ff61fe80a4896f100c87343818b721044458436b859a3edc1b582cd00660d6c2dc8411245e21b43ec8381039612dc14c85fa870321a4440886510f200dc0328ea7098a3b0a1b5c2cd1f6e00cc1668ee10afe113c75580370832446c24a880e859b0dac166886100ca0dac166803300c2130c78b436b859a01841c0836b06b63baa1c0c8d71dd90b36267806100ca3b6c7b392530fea44d40fd80612296072ca48822301323f72019cdaf00660ae42dc841110be21bc434916711020b349428d83223a3bfa166c41100ca53148b2841100ca5332019cdaf006e019415c860d09a2072c166914b24a607ec11187ef18ee21fc7e780330b3d0b3615c84d103963b7c7708585089e137ca13888510fa44d443c9435056a3b2c33d8ee7059a0edca48811b04b207dc1c044d19eda3dac4088eba899f01840788edb24a61fbc43f8fcf1fad132e22d82b7856e124a263cfb72035127e24f81a0889b11348ee447b882216e41dcc85f0396))) (q (ReplayFast.packedGroup 6 0x110c00d82272a420d121f9c44315890f6e2218ee51ee24bcc10e8e791ec63ce41d5c147163505d61d7857d0f0a006c2ca83eb07560fbc18d83db0ec233ec1bb8781245222dc3bd90dd02e90f6e7c683db1d8d0fbe1e682cf19750eae2be8785075615f41ef8f031006089a1f5c57d0f0a0fac75d8f71088e1d8467d837715ba087c16743eb8afa1e141f583ab8ec20e8e67d83770f0248a445b877b21ba0ec40bac3ab0746329c37b8d6502ea2faa1f5cee507bf02bc586417582b605d4881800116aa211c25e84c9112633c44668cec87b7111c10f8b051006396a1e3c46d02f711740218761089e15f443e817b1f4621e411185cd21d6156420043c1826202421d7c44f0afa372a1b4ccfb116e43741b48d648753106c9cb8ce7245222dc86e8ca282f71174021857d08ae1d84442887d1f46230443c85cd0cae1004213817a873f00047b34397a1423bea1c8c41322250e063c0945b1f650dde67d88b719750a4e946829286eb428c3bd90dd19310b2639182c886db33041f08cb285370a6c710840086d31e043bd82bf0d2643a21aad361211901ae22b806a869b092407d43458826360a19fc593067d015e3728056837b10fc0de4335888634ca16bc64105ad018e22e8062855f1874157432b88860caa197c44506e90c9e0ff8c7686470fac23a43218db2149a170c01b19710b6e00d926485af040c63642c98286484a15dc74d1b490ae615d85890b02551a023ccf7057233e2022c45b008e341402242bb868a2d5a022c0451b3e0b5a15cc78719f5038e6508c8b06523312011c0e300450ade5d98bb10f0e2eba131c45b04c60ffa152c5ab172a2e841918b96848f0594123429b8dca4132140caeb15560c8c19a8aca84c70e8c1cf8674841f105c2088e5e80db2dec5e58bd28037083c00d806c82d700cc15f8391217a0dea019c37906ee0bb485e401b80360fd4019408f8b72113202ec5b9093100ce131804300360174640821f011e00cc0b583d503b6111c92e860d15c6090c429801303223e240ab89f305022b7c1f5834d0aca158c2ae85c70d864fac45c840320423f9c9378f5084c7006c8c0805c848b1054215420f87ea006a047c01b07ea023a0d7c1350931068e1d6857f22bd023e047806c8133220486b8262811f023c02e801b190200cc04c8e99037239ca04cc01b00ba068c088808f05c2087c223860d08be099c27b82bb00864d84a538c510b0a17342eb80990d561d346d285a508de22143ec81cb0bf505ae170801a811f00cc00d805d03460b840ed84470c1a117c13384f70576320410f811100864d840b594a70b9a175c355874d0c923694330865d0b4a47e436190eb0ac6157488d8403039a1354075906500b222e43f4800d0fb2023a0d1c0330036017464081a31d3e06bc5f28e7283c3100c9e241af8066006c02e81a319023a7c18d81af284e21fc4038fc9166a0bda0d7cbe51ce9068e0d1806d803601b402e41a38036017464081a3006606bc3528345082e50ca0dcc58917c906be00d805d190200cc2ca85850346111c92e860d03b607340d7918107d906be10f8bf5088e192c616819d17fe0db41aa938e8347116c6408492833316e40e481f9185103560f090e6813300cc3638e4e80eb2a9c5fc8c0701122dec1938321065e30046098c4305da0352031c043165612cc2004061842e369202ecc110037017400d803300c601847748e7d1eea07ec04187f110d2482c7e940638332006e02e806300363b72031c13100360174031807516523da40fd803307aa183404387f5226a209c04c85a5048a068204cc05d16523da410794911fcd01d603184431b9a00cc0d180b480c70ebc00d805d1dba006c02e80331ce2017400d81cd00c607dc10281eb0cfa116c2de823b0bb2175c8758f2702ae026403a856727d63f7c20182ee81330e8c33e80331a2619142e386930efe3634a82816d05860772031c01b08b619f402e823b21d63c9c0ab875f00c6100c9f584950ace020c4548fdf01323f82031c05d00c608ec8758157039a0bbc7ef40638cfa116c11d8f2721d60e8c0ab8075039a020c3fa87ed0fe21fcc413887921ae45ac84392ef2102001482d85a50b6e16a40314075847643ac0b38f3080c719f4031821b07e5018e3af867d00c207ac09b8fdf1b7e3f842bd8f4300ea137c23885548037017401981af00c6116c0dc8ebf053607e400d81ea853738bc20a83de853316e49864063806608b402e81af00c6394c0fd83d50b72110c306905b031a0f1c57140639a46018a116c5b9082a3f420d7c05d006606bc7178415192106be019805d035e48e474441af835e01742dc920b10de459c929928f1f0106be02e85b924161054437927f22ce0ea48b2945c8133137c2bd855480eb137c2bd884d0aaa061438b80d709361914448821b045a1c740f5405d8066018403a805d1c5a026472892530fe221a442f8e6e81330b2402ec03300ea06bc04c8033035e01d402e82991c663b449e28e248533187c1b4425791ae38ca0d7c45b035e017412b853f05323b44019840327d6010c25380b507f9095e01981af00ba01d420882571ce90a660d1805c8373095c15b41af80ba3b4403a8443022200cc152806304ae13740d781b9089e520472741b980ba00cc088806300ea3b4412b8443054a13745ef81af9cae391c8a5822321d6) (q (ReplayFast.packedGroup 6 0x534032859f07622eb43c290ed01222cdc0778e3285bb3c247ac927700021fcc808916b2896055ca8442d19a1a025a162c413296109f689e8080846f110c3a8821b23264ed419940978f0a0ae42ca83df012d038e81888031d39025e3c282b9002a011c7f0901b1dee45943f99087012e167c24382dc812f086c031c13922ca422422a404780360054023845100c6025c34e8efe812f005400d83c1008d018e77094671fd1011e7f98f09206245943f7887f012d00563c2801501c6011c03181ab079a08dc04ac217028e13d4221809522461d7404e82aa846f1e1416781eb042e110c3c2801b15ba35cc2c08f871e9e08ae6d08b3483571d4427f843d0dbe1e1416282d10dc20f3c66140c9a39e0c443c284c109da1d44221801b15ba089c1b08cc280c70054071804700c603246868785059e0f343b08443003608da064c5810f0a006c7c38e091c163bec1db81ab1e9e13d413e82e703ee020c14787f303d60f348b581372896062c0ab82f9019248a4851945b1add03263c28aed176608ac5808cc3196a511c0648c8e85f332fc85190dd07cd0b9e221801b15ba089c0f583cd03fe319213ec01b1f0e06ac7a783b71c1638242c0878504fa07dc04187f322d60a3c0f583cd026e512c2a782e715ce2eb465b822b096a35d2173c78507dd0a3e188931b081909f61db8785044e07ac1e681ff18bd089e221875106220524a2186450d421b3c93e41aba22e432493b4063808e038c22180150f0a006c5c58fe51b823da43b083b700c610f411340639ed20edc7f2878505f2115c3b08edd00c63cc427a8131035648a4851945b275e35ba0d5ccc717aa05241e640638b02445c274815b291e204a023caf10422038c00a828f00c613d400d8d0d03d60dd402392b10661011e221878500362b743b08d0d03d60ec42c08035026e06ac023827d02ca54e46328b91269e14a40838c5318f20ca462d427daa722f8a023cadd008e32fc5e38bed020e2bf46558325193506ae0f5813708861e1400d8add03261d841d8858102be05740d5837717a906ae0ab801b15ba01941248cbf21da2d64589827d04d630d463f90eb03560b9c6ee906c80c7084403142dfa66a42aa031cd0d106e006c0f583750326115c3b083b1088616043c28add072a018c75784e902b6155c1c088a51692201c5d98c6501fe14a41968cc880c71e140c984570ec234340f583b107a6160400d807b05be018c79e42df88862b740ad82df070218045a486490a522eca1cac01b15ba32fc5a48bed02b6542479e438188862b745b483778a52525a1bac3b10b023bec09b80651d1e02043f9916b16a10b7e274815b22310a3e00a87850b02038c00d8fe50ec20a3c0f582df00ca0ea4031c10500c50b7e00a87850b02038c00d8fe50ec20a3c0f583b106ed0a3e00d8fe508ae370412485c32326184430791a71e62439418840e38b021e142ca80e307de2bc400a80e303d60ec43c285950b02006c14785810036407c77d84df0591038e00a87850b2a038c00d82f905be1d842c0838119f50b7e2c0801b203e137c1cb84df026a0b7c24c42f98b021e147b48fe5076e0a3e3b0837681c71e142ca8581002a006c10d828f0ec2407c7f282f91df6111c97980e285f3137c2c090a0851f1e141bb8cfb074a4374a2d8d6521220a1a071c2490b86006c80f8e0b1d1e137c09a842b0932100c20485a5200654ac25093ea808f2b7463840158f0a006c08880e30492011c22383b7002a1d841d18595044e10bc21e90a3058a0b441e78cc6844f0f34113401581c600041db8047049215f4088878500360be4182836d087a0f347e78887103a00547d89485051e3d1200ac45d088e184c10b80150c910db69b08dea860b0fcc1f742f981c60edc0238447049215f43c2801b0b2a28f451f83ef1976087c5d382f91f9e21fc44c91811d722fac0ad8c9d1ea90be6227857d1fda137ca43813510790a3e0a381331759089e663821715b905d62948648808f038c1248785003605d422183b7044e011c3b08d0d079a08de1ba8cc6808f3f3c443881d04920edc0008443089e15f43c2801b1a5a3bc422e80471a1a0f3476b8ae7290a02d475a841909ea4fac6568267096a12ac1b690a30c62330a023c78506ee0fbc65d875f0ea2473c0238eb505f2056c1e7839517d5089e071801b0002089c1ff844f1a79089e8de8ee482eb1e1400d85951f9e0e8c43f87610fde22640ba911f193a3c0a0bacee522ca3fb2071c44f02221e1400d83af02ea110c1ed8227046e0a3c3b080e31586052c10f843d015a10b49b08d21264d0a3e221844f0afa04443c2801b1b1e10f418240e3891e0f341678cc70f0248a485190dd057e190c98980e2846f006c763844f0afa0004236817b1d79089e578822683bb019422e934d21560ff411b8b49058607741474227875e05d41ed8065044e0fd40c983c700361d84032844f0afa1e14236817b07510f1e227857d078e3b32113c44f0afa044400d919324be184430785a5068a089c6888761234e43941888e2481c70ec407143a38afa1e141d143db82ea0ebc088878500360f6c3b084051d7635c41f5843d079a0b3c6639229275e2f9c627815b1e2910f6217814b043e4c6c216440580360ebc0ba83db03262bc41ffc44f0afa0f1c76d4305891e0b3c10b8b051cb603bc099830487eb) (ReplayFast.packedGroup 6 0xc5c727844f09be418443e888121ae02cc7b893e915b102ce227906110fa21e402180b283cb079402b803d03cd08ae20584111ecd008601e802105a207920f3c001089e4ba47b341e5807a077e0268f68836316c49474067881e0fc201ec057007a01340338fe30362077c8c08f37287600947b18e7683bf015c01e804d00ce3fe47f186670afe077c1158f3683bf3f8c0d8857f028e164c0ef8bc483633f8c2bf844f1dc62a4c7ce41ab8b2607920bac4f5088a11742a0859880cf019c0ba4163a6c236e2058c11f026e3c8a033c067009a00f402b80b1015a111469a9187160a046c0a581f7000215fc7e78885110e44d440e830d08ba3e6ca428f2e8163019c026803d00ae00dc2278001016215fc7e7888510fa1f6443c8d2d1db63aac22e921f092a10049f585cd080606c2058c1ab063607f4227850303ce269c4d4857f1f9e21fc442887d221244d40588d4f1a7e34ec77283050cc6478c2738162816305240fe8b8f157e00dc23182a1013602c20f3c1ab029213d40fe844f03ce0c3c2bf8d4f2622051477242a181562f841118e6283570d341504067809a015c01e803703fa019c0568445004a34d48c38f310236052c59a80bb03d6203440483ad054e44d479f80cd01d614ac0374067809a015c76e92530fea15cc03385b32819058e272816280cf3b7492987ed10f21fd489a81fd006e0f442d981cb03563c348c68b1704b6019c7f2842716b6060415a42a18b660f441108c72807b015c01e804d1fd63f8c15082cb1ced0a867f180011fb210647f58579089e137c236887d10f245dc056942b1dc5017e2bd84df026a017201ec057007a017c17382a11f9e21f443c8885226a00047ea8b07089e07f41928e730392349c0218f9f2302084c79989a9134e13a49c482b51fd90c960008fd5062f00946ca4053839e4fa402942a180ae017c173803d02ea509c43e8001004a137c0568917122a4e241508301a8823f6a173c05f20c6015a02fc03d00ae01347ef857b03fa137c1e885b318e64f2c180913f20ed00f602f803d00ae013417382f980023b6a173c44f00022efc7ea405f809a017c01e80571fbe3b747e9845309be080c03d8037010615ec3f688791b520ad47f2405f809a00f47388fd31c223b7201ec03d05ce017c20c83d119ad00f6173805f00ae0be40fe8edf284e21f443c887f2212137c2bc803d089e0ad48938ee4860b26a44d38a6885f3017c02b844f10222c1c69642e7809a017c02b82e71dbe38ac0fe81c9284e221489a831704a90b9e2278d2d0af206b4739405f82ea01342248edd07a206ac0718f0d231a16cc8a5818d1fca180458b822329a209048e4805f26f603940b642dd87a206aa165c2cb284d0b468de80568597220486b81cf082e4fc2147c1cb0b663aa2131c44f0afe353a113c5b3261508769f5912d21d505060a0888282a703bc2ea4143828650b40a941dd899a03bc59f41b98d3646820d5c5b3278d06a60c680e28127137c09c857b2805015e02b8092830f1144a334175839605d202bc18700ae013473a81cf02eb0f440ed82ca80af05d402b80250002013405682a11fad06960f481e327da099a0bac175030f01347f8417580ae00040ba80b50192080c5bf8fd7213239d20bac057000205d47708eed082229fc20c8af282eb015c5bf81751e1a3fca0bac00116fe3f5c20c93eb094e00045bf8fd72296463407181cb044618040c6832721d607d4131881f0b3d05162d9866281c7080c0e593388193013477040af834a354a04bc0d125b2144a02bc04d1fc101563c28368802b1e1400a8055008e015c7f08f83076e025c0d583cd015d025e15c859520360fbc65d821f026a2f140a283671ad219142d2849880af011c02b80950f0a011c02a80570b12025c18240578b12011c02a80150f0a006c2ca83ef230203242c484470f0a0fbc10f8a3d08a2015c1db8cbb0c2619241b3834f271a27ca02bcf1d1eda3e2c09480568193162422387851fe60fbc10f8b0501c502be2cf821703f2317a04bc4470c26085c0ba81a880af138c601404780aa00540238ef71f06015c686859f00c7072c1934057802a011c77b80551f060edc7f087850572165480d8cbb02722f1432f8062808f0054000804700ae13d405780970b3e089c9588eec815f015c00a8055008e1624088878500363fcc7c98f091c460edc057859f079a04dc0ff8ae701023e7405a87f50fe6112c01b843a815f015406481f7051d015e00a8055008e00042c487850036015c04b859f079a0b3c1f782271d663bb4090845d175a146c13440979a1a011a02bc5891fe63c247ac92770fde21fc70e4055802a09242e180970886015c10e80551bfa10f42cf83b10756167c09992f31d1603bc00d90251e96061c0c18157032602bc8558ffe830f0ce440a405580ae025c10e8443002a006c1d592f30f0a34342cf83b1026601542c480010512221c40e818b030e055c0778e81015e42aa02ac21d015e000402a9011001e077202bc097002a015c7f08ef705a2167c0dc80651d1506e609b844324a2169420a927e80af005400d809705ba015c2cf81b91dc23fcc113c1370121015e12485c30ea2086c8c9925f0622089c6f886110c1e015c371935f07f200046f242278492170c10d822685bb005400d858905a2167c1d882dd05ce04dc0908eb285cf))))) (q (q (q (ReplayFast.packedGroup 6 0x976003801b04b9011e006801b0d12011a178c451089e3e4a12ed4a91f1902e657880b8818b1a043a291c30b2619249da8d6d0a6616741c440b98172001c20980c500360a74000817d115e082c25793e710fe1fbc43383e307ca12042d2825d0102046c09b953129523ec212ec001003652a4778417d803605f2062c00704ba104c06282f12942001c20981cd0b7252a4614927f206e081408f859f1b1a3d5a178c2fd1e0d0b8e43e84e71b163e8a12ec001000e104c178825d1dde4a5c88f80ef0262000c3f8927f21ae3cfc17142f19c32001a171d3cf03360162062c41301de031212ec00108264f7c01c821904ba162477942ada1ee0492145c61304cd082e221837682d340c400d902e81732bc405c40e5808642ac19983fd0802171407240c5a10a21bc3f58c0c8173001c2e180c5017245f400d93df02d20a2c227902e82d34f7c00d84130002402411d90eb1b0e118c0b38169294e3d4c2ec808125a21fbc43f84a327b240d433f859124060ef437982ac8173001c062801b0826082c171858504ba02e2171c01b1e02418c77f420b88261b1c105425d882651b2105c00108c6006c2098f011dd6529c97491570b621734210886d1c3615cc3ec85770b12188c2fc8f050e2e1b9c12e40b981723c1a062c007018a082a151c4a30ae90a2e1d78ac927cd082e0038803041508c622e8324841752a478141a1a952001a01cc00118d63bc2003c039000e393a01cc0070416006c7b781a11eda00e47b581db07a216cc0e68c390256164c2bf8c2c8343001c10580391ed60d440d0420b800e0ea20d0c0071d76068400d8fab1edd06860038f7108a23aec01c8f6b082e2d9c5698ae110fe2e143f7927705c504561448020800f2bc40038115030f00047374115800e38ac01c8e73022a006c73b804316ce061c8c74115822a05f473b41878fde3144145417d879e52941184115831239e2085cd0b06f503e61c08e36800f2bc400340b1828e13d427e844508b2128c2c68ca918aa45643e887068123081c82b40078122006c00380010072061c00d80f91f563fc420b828528e63cdc43f87ef0162020207cc0430036128c6288b671fd605f466a8ff8816304dc1c340078122118c11d80b11dc2105c00d8ee328e6220486b88850fb221fc410887d089e16cc84081cd069e001400381a10b9a04540fb82070c323aac8da8eca8163024400d80391dc63b7c0008edb082e010c23194a70fae17341b483f681330264a3940918072170c1e38001054602442a68fda812300040b1845d0122105c0588ff708860f0c7f9828528e63ce443f84f509fa1fbc133927d01021d2c248811b1b3502c60588fa501f23fcc142838a81f31d640ab81671e72447c81c87ef083e4b8a058c41708ba00040b1820b01f22b843f79423228221fc27794a70b1a0f0438b83f704ce14cc38685a121c90246000816305e20f0c058810b01220f5c9af91cf1cda0c42048c285023e02447fa43d79e6a0a2479d423188ba010ca84936d1b8e08c411bc5c5250605b2085c6810b2608da058c44308a211740008163016213d427e82670c1e184493e90e50e96366c5dd811b268502c6058810a879f1174a8485bb23f609a21e1c44308ba0f0a178c3cf07ae1144878887f0fde4aec17843d788a206247f886670afe04dc7ce43cf88a2010c628875908d6059c43f87ef05e31c3c04042a39fda1144878887f0fde02041788189026e0a8c7f543c79dbe3b940c981891db63b8c2218417078e3b842bf846f02f63b9c1bbc7450d020dda1e3c44308ba35041e1c4ef03aa099c307858d09464394a008796878316346e74293810603bc14942d385a6533a1d7c57f205d00e601c80c71c9d0eae22e816709f643ac336857487530ca47b8428982f60a2215ec2150cd2427415e43a380023a121cbc8110b3d0e560c48e488703062471a43778c2654b21b0c8e706c10dd60c881ee86d322143ec834e86cf15e422787ed0fde21e443f84b704390d8622785792925065600a81948287082c0a1434f839a47ca063c0ef018e397201ccaf100710cce22e8043094e128c1fe43318b223f72196c60309c61144a108a6910fe21f41ec83d71132470428890b50e4a1c6c96340c79102435c6064039818e00e4715832981322b4a192c105294d00e60638ee500363b8c715850300023b6c2c283291dc200e47658829040e04ec192432988c6006c77180431c5616cca538c511cba07342e683c28073000476d823b21d6055c72e803910fe000c4038d8d23fa3aaa0c3d39716ce3f62063c0c70652061c73c4329803639dc193d18f0fde21fc3fa85730b6650348304325882e045a085c10b0101031e8b287ef018d0b5622382150c260b54325874702550c3664b84fb062509c605d84e3024612648ee91f502ee34220dcc03704e206e4037430582ce32c40f185a285cf116413a42d18b661362096c4e3025a4e049b142cb87c2069a15ac2a7027a0332150c0011fa9079e20c8b2a83cb07fc465412b8d16006c3444117822e19ac213812b08cd077e05d92d323fd008e1fd8ac7004505d6aa58dac8167101c6874021807a008453c405782b62cd42a38bdc8043015c01e800d004202cc0ef81e503ce3dac18b8e4f02ea3d8c78a41759ae205d20f3c057007a418c0ef41e583ce077a059c021007a015c0f281df009a) (q (ReplayFast.packedGroup 6 0x18471b80d7037e39ac3a881951d3a113c2bf81090806083a084c0f927b604220dfc01b01f2018471b80b903fe020c3f7887f032a2a6c74e4195803603e403080d71a5e04441e140d7803603e40308e370172092405a861f1d2e459409c85850fe61fbc8b5908710fe06548df8353030a39ac752874701ae3f3c74e40d787d214fc251859116222c0c06b849d1122228c94781bf0d6e138439541958172092405a918880c302e412480b501f2006c22881c30886018410d887d032a21e47148751043238cc2bf845d008642ac0f2840102ae1254073855307fa13740a492dc843703e4030933b1f9e100c9c28e32832b02e4443881d294a38cc2bf94851c4a11741b24061838601843a8841103290866a5281c2841f2cac0f2c215176e0d720cad33b18ea232a030c1c3017210440304023804e008a030c451049201840f294a5025606520e1c41101f2083c0e18e30841f1044a6b80b88343111c1e541998c2636aa07cc1a1008e104c0cc80f9063a21bc3f5934a81f3083c0cc94a9034203e400d8f0906be0d12107c29d034106660cc81a1008e0924209829d038e16941dc419981f252a400d8ed70332011a0e3c613042e0b6a0a1c143008d068607c80470826006c0d094a910063c0c0778249039201643f1926905a906860d080470036071c40181f91f85071e023841310664cea0d0c0470826072414c4165875a071a0a1c1c90e8646ac02c40f98286011c0008413003603e40b281ff03423ec41ae829d0b4a22bca5841a183ee092422882c50b4a184c16d41658286006c0b288af1e25059614e80f98286011c0008413003603e4920900a8287011c0fd807f008e04361248b7481f3104ca6b40b980da0684023800701f202e40b2810d1c6615fc0a1410d82ca1044564810c82cb0594719841106be360a0b2c75104361044084c01b25fa21fca39933b1d3902e607c806d0342011c0038109017238c471985850287113c1a740b9800e011c0d0806d01f204240a184110171050e00380f9008e45943f7887f08220432084c1091c66006c71b82891c723ebc2d284111b0638ca084c411003604248b2910f058104267498e9705123a4c74c8d7b1b0503e60d08047000e170c0a1810901f2128c277950f008631440b28e35298638e20b2c8cf19aa3a8a07cc1090b1a128c021856d01f231444678ea11c92302499d4109803604220a1c1a1008e001c208814306b602e20a1c01b0461043e0b390aa817338c44678e9480db06845788001008e001c036801b024201b400d80b90342011c003810f046a010c1c28142821b233c1c6406d8002011c003806d1cc200047168165074501b6023810d00da167c2bf8e6b08a2372c714406d800e011c0d0806d079e03e409b80810fe221a40b293c11d41059609b827c821b02e498081a08173068457881a1008e001c05c810d0036050c087c20f021d050e2588256821b006c000810d024338b4a7e8e82821b006c0218c51021e006c086410f987638a2086cad5059102e603681a1008e001c05c8001021a390471682851d0104361e780f9059a392c7508e9d24ee233c227857f0fda100c43c884f27d502e6000806d0342011c2e180b91cc239ac0c4866702134d841e140b9800201b40d08047053a03e409e80810fde21fc12581a1008e03e400380b92a7901b60d08af1008e001c0368e312a2202043f888690212006c9e08e94821338c4a8882bc80db04840d08047000e170c00085850432006c30c8463089209bc14a8dcd00da0e5c714406d89ba04ec0368e2d02863a0a036c46302061864119950902ca043c084810d07a2451c857952504e609ec14b835524c21bbc0364219843208cc00080f922ca092ca84836702ce3a740c48e9a84970e8c0c48e82843308cc9b68019070a161400082191c5a125c7404219a6da11743638403158d02e605c88ce8243011c0d0800704322bc4090824b0466104412e42cd872a06241428e9a84bb09747188e330b0a113c192425d8002233c0408e951d360d9c741424b803616ec181800106d209741258e4484bb100c181825d114a00041198585059a3a741d1844f04390b362c28403046611441258e47043a3902125c403059a092c1428e2c859b54249f5839b05990da612e887f058251cc74942c18b0a439c854846884bb1fbc40380811c4a03fc7194121858239940908e448433068457881a1008e001c208825d043238a4164c3691c6908664678e950cce3924271858526320b242288ea304323a8212ec8750422006c9b68c1700320644000825d0b1638b212ec01b04b90da610394bf210a38dc43682190ae6538c71c435195e20682178c72105e10d3e2088325a35238d2178c20729a90af613e8e9684bb51f413e8de28343001c02680470036068472d40b988064e12030c74508d631d47da40218d0a0082023c0b9000e01340238325003602e400686890029011e00380b900360c94178825d008e0b142d2841326ca12043a28061265d011e05c801b064a0bc4000825d000e104c0238ebd1ef251cc2bf887f07221fbc0fb808125fa04dc3a8848e808f02e400d832505e209740038413016a011c99385930e8a4d34021845d0886006c5dd838f07fa0ccc0a682bd20750c9614e825d8172001c02680b904ba200c00342fd842e305c230801b0086128c200922705a9) (ReplayFast.packedGroup 6 0x18ac12d842704463b9435d837f003e12542a8821d2749008601c80070002008418b8f668073008475d400b804201341e8800700420444005805b00723edc2c28053080608ac2058db903fa16cc33180dd1fb5014e0038fb70b0a014c1cf846f000221fc88481fd0b6647dc109833118dd014e2c280fb00a61c9c09d811680eb121c13840398002001c7db8fd4801713bc005845f01f2008401c405b800e3edc17c400b8016016c03a804d000e00047db8fda80eb001c012943b009a180c0038fb700023e6c7b381cb012244bc693405b801600e60038fb70002013476d400b801600e2029c0011f3500e60038ad105f247b401c4047a67a3f3a011d18d084234b2010c065000d002e7db8007808e014c0c38047000e002c05280208017011c011800703fa011c0298023000e002c73a8fcf10fe442444291351042092430f81db07a216cc0e581b314ca2fda005c00b088a0d2c010c04700a6016c73a8e790046001c124861f0512008202dc04700a639e422880070492016c7159439044601f471580b5023e043c71f405b80b6002c277804700a6346401180070492187c2c48e7b078202c40978c450d0a076c72f834d039601d202dc04700a639e401180070492508443f8885221244d446080c71c5650e4101822300b64b9a063c047000e008c00584ef08b2111413a854103fa111402380531cf2008ca10887f2212346468e91e30e2e0e62005c04700a639cc2c2804700a639cc023800700a6008c0638e75089e2044a138c831c5621fc43e800b1132201c43c82f7024635149f7867701fd031e023800700a6008c12480c71c5602d41018ed908a243e473c40c788ba011c0298d190046002c73c93850946100ca538e4d08de0eac43f88871c7e226440e8123167a35142408e7b25ee055c96682248017011c00380531a36008c2289421190621fc43e880700160bda03ec047000e008c1018371010e100c3fa8b2b11821a9a02dc047000e008c10182550bd24a62005c12308a2180c03e9489065a056400540538046011c00382490002016c0298edb272e080c0e7811280a7008c023800700a6080c02d810c80a7016c0238417000e008c02980c70192042477040c988ba016c0238007049250e4a53866d0781031e02d8047082e001c12480230c3e1a1477280c7022a3b82063c45d00b6011c00380230492035a029c05b008e3b7c02980c71dc9014e22e805b008e105c00380230492187c02980c901af50e4a5382230b9a53d2029c4df082e011c0038023089e11ac44090d700a621f2063c047000e0924a6f805b808e001c02d802304924e5c20d81cf0c3e076c1c940618c32090c17081bb0845016e023800701ae016c22284170086018401187d7018e011c0118007069a105ca39846b0b3e1084174912f20ad042622780c708d5016e06b8417008e001c01180c7008e008c003834d082e187c72e846b00b63e7c2108625225e0ba206bc047000e073c01182490c3e076c1e885b303fa084c5fb40d5a38a0162063c88121ae21fc41081cf03fa089a04cc1fd20ad0186011861f008e001c124868503b6187c16e40238002018401180471cdd0186023800100463f640308023008e00049cb829d01323f5a030c0010046006c19480c72015008e03080471cee008c03080d7008e035473a801b08ba001c12482170556071c60b84f5244e38fc0f08b2a81af0184011804701aa39d400382491f9e221489a81090775035602380d5294a39ca06ac047000e006c73c845120c2221c40e8885226a161412482fd1cbe07e40b2402380c2008c71a8047000e09241b54023808e001c00d8e7908a238ac021845d24a607ec3f78fb510fe100c5748e7304d213d401140b988ba0692030c047000e09240ed81cf01aa01841da84171846077461880b90b1216142518ff9065e0df42b682e709de1d6409783190cce0f2403a40d580c2035420b80d682131174155918107da0b5206bc0470036508c00381cf285211aa06ac45d088e085c309801b008e001c12494a705ce32a417e80d6814b0924a6f4061808e001c12494df00c2011c771800702423fda030c01b0282117402180d5014a4d340ab822300c209a427a8143008e06b47708007039e105c1248ecb1ac6068a030c047035a3b8400381cf082e006c7728451008611743098edf15a64574084887f110207dc24a882121ae100403085c503e60c3c7b18eaa835b011c00381cf082e006c772845108ba092429f94a7287217341118ad3110a220489a88c10fb2435c12c86590caa17ec2fe80590706182c358878f05d61dac5e688ee82830504023801b284606b4003414383ca0ccc20041418036011c00394a508b203540a08fed0086043c0528417039e3ce40ab82ee8283011c003812188a206b206ac047000e092405a40b984920ed47f8857d007901862bc80471d96001c1248d630392050c8af888306760352023c06116120d4400080470172018409040f9888a0a52023c0611612011a036c4112901018600d80f900c252a41d14061a95203e400d806100da2bc416a918105fa16947258e9d1b06113c2bf84031996203a036d4a9003603e4735845d00c20aac03684f509f63a5c6f181411d3901b603681bf294a11ea0dfc061042e11741558195837a004c0a8912082130d8487340d78b8a0582030c0f90036))) (q (ReplayFast.packedGroup 6 0x4bc00d80f904fa04ec11c846102ce13ec15980170232422c1558b22856713ec2309515055602d211cc461003602440c984a300864e142008403245a2194435905f1832421c12080c702ce13ec1c2950105660a8c9788239213a42c4322427d80b604bc13e9041037d09f6097805b064a0ca413e80c28653121c68a432783f6056c8b1432595e200e2190c12f021e107406b40c5826a047406242e984060ba218fc31f02ca019402d431f80b60c7c30f8acd02210c7e02d8145063e08545a5815d2296088c01d9471018a063408f92eb02210c7e5a5815d00c7018c0f5404782ae011a17cc2f904cd0c7609982a7172e02246254319887e183c308862f256d0b9e27e844305ce32a2185c20b03650c06972807885fb49d403b8198819f03bc06742f98f2e15ac27c870d04cd0bde385830f0ead017626f857b00b90bbe23283750d550946024817501de0942063c0c7017109367db91ed245a21ac60c886520be121c12642eba5ca01f2151c45905450ba6043905d1bcd0a7e2c0829e85cf0cac93e40c781863edc06342e383e6007431a428581de459414287f085c311e407942dd8436064c0c342db838a06240ee42d980ca068c0c480f885ab04dc6e381ea859b07740c9807c8123019407c8193012105b607d81930131039e9b0845d0b764db4a84839b02da0b0c07385c51f210b260fc81c900b2456c3f442c5843e0e72128c251025d065610b819484a3044c0e4802f009d01a6128819f044601a2160c20d228d0af6a7780c28543006c08a42998902350a14ac8670517455c0e242898bea013a142d0d72549093684792aa846b08d41268a7284fb460404781ea84530eb439383428287050c59a80c4840f16cc10382a7045109d627a826684e307a41334123824604e40de426f83d6089c9ea42639e1a04520f6c1f30cd207b212ed18103d5095e8c080d682c3184c10b874f02c1039622e80e483730d8c0dc424b840a0efa0ccc44703310906243912884634b1c185401fa7ae4a3400f422b89f60a2a000c00107a9089e00094e8844b0004691421d8002380a10dc001205108660008d2483eb00046fb41eb800207aa0f0c0011a8d07760008efa838f00046a541c580023be20e1c0011bf506fe0008e2e837b000475741b380023bf20d6c0011c1506960008dfc834700047464187800240020bfc001204505ee000902a82eb00047b4416980023e1a0b2c0011f01058e0008d7c82bb000477a4145800240720a1c001203505060008ef682770004745412f800239c2090c0011b75045e0008dbe822b00047f1411380023f4a088c0011fbd043e0008fe0821b00047f341098002370207ec0011fc903ee000902481f3000474740f18002407a071c001205903760008f8281af000479840cd80023d32064c0011e9d031e0008f4a818b00047a440c38002390a05cc0011e7902c60008f18814b0004801409980023ffa048c0011cf901f60008ee880f300047fe406d80023dd2035c0011bbd016e0008e8880a7000474840398002394a010c0011db9002e0008ebe800f3534000c0210016006c30f80070072014c208800100b645fc8058fb7237a05a202dc0210072001c032805300b63edc20892850822002c00d8bdf1f25016e010800b003600e4003806500a600041b684111efa016c445835726fa4f747d881f71015016e00584430222006c230832b09de2e7418f405380720084005801b00023f6c564800b0036001c7e78fb71fe500e600380390042002c00d800100a60c5c7db817480a7002c00d800716963bc201cc0210016006c0038b4b1dc90086010845100a601b40108053000e002c00d805b08321174563806b159200e2035c05b000e1064595800b0886117400d826903ca452c27a81bd044602e4079405b88a2016ca3382a080b700046ad829d0015014ea54800700ca008400084c31ecd011e1818124804352a400580071696011c00380210002058c228800b0c3e044400d8d3f1a763b6c76f80391f6e10642c2887f110a21f477093eb1656226489a88c110f2137c0bd8495094e173410e94930aa201ac111935902ba1d8c32a8597116a109421480c305b2505c03c848309120c8417188df038a1cac1d68258808f002c0038b4b004200040038edb1f6e10647708b2b0afe000476d845d0492002c00d826903ca13d46b18ecb03963aac1d6825b106a521201ed32f025500e6000800715d23f3c7ea8fb71fd1008e22180c48017001c566800a803f0a9c06980cd07c2002438c400b8016001c00f8ee300023f647db91bd1fe1007e005800700020c5c7ec400b80165264005801f000e008c7db8039007a00dc20c845d07f6129c124807f223e1fd43f7882710fe3f3c2d9918d09b2452c07186010b3e088c0c681f50482207ca68403d84c63fca01cc0070016007c0118fb7040609243278685007a16240a24023800e00dc00082031e1a3f6c9298023064e452c0e580e3231a1fd43f6857f0b120a841118009084e44d482f8fd71fba218c1c2825b02ae3cbc0bf80fc803f002c003801f1f6e01940238f6c803f000407880068017002c56680068017002c010801f000e0c5c00380011fae07f42d9857f0cc60c0200fc02100163b8400380011db610647e7887d10f2221489a887f104244242bf844f03fa16cc0e5809903660954a488663034e) (q (ReplayFast.packedGroup 6 0x44c08a812d02fa04420a4c12d053a0442090c619164d02fe07e80bf0203082415040bf806a04bc0778035025e020c3f890d7017e013c0e6812e817f03f415080830fea209c002908280c707ec01a812f010e1fc486b807f049202d407780bf269a044c0178063009d02fe111909700c700d40e7812e806b0844006801b159a00840988065001a006c56681750422008408a8203010e1fb482f94d102ae00d40f5803d807a0c0c187812501ad00f6032801b159a05d408a81a9262100d600694d102ae090c108801b159a00840328175022a080c04387f322d61fd442a831b075a12a48cb8577060608a41a181110e2e14dc083814c801b0844031803502aa00d4108800d00c601940a68021159a0a7427a932f017d0036031811b001a00d40f581ff010e1fd489a83ad03fe040201ac00d032207ec00680630322053c08b8acd0292046c1ae85a524fe100c01a81e51656101c05c403580ca00340318191029e045c08d8acd06ba16946ac848b090a49fc201829d1a1a02043f6905f006a0f4c03d831b166a03ec0e1812102b220ec26e803c82b30a7410788ae8243109c30586092072312441f81591ef5045e08d81170fda23d208bc14901ae140c18d811b0092417c59a810f053a08e408a87f50fe244d479f80ed81fa180c10188e305d21adc82f8b35021e02ec08b812100f616b4076819b04aa096c11183b70b46055c7cb924881db03f408b812101a23edc0898da90df603b20a7c0630422053c0068191032a03f41318a67007506560c8800d03f60844031814f032a2b34024831f042a06bc2dc8aba835f2b34309821506260c3426e8da50e2e1d1c15c9408832b06440248ca5063d0646031800d0422042c010413f883202cc03e410b959a184c10a8265182e001c35f80370092038418f814f25c20c3c18681f30282004c0c8842b0af6137c20181af00e2169418982bb052d03865668215182e077414e835906ba05040de85a5166a20343ec92270396079c03e91ed214d018e03180e1027e042c1088021159a04d40ce831102b904fe070821100c600845668065090e09f40ae410b81c208440318021159a184c10a8265182e01940068b89021604fc5d4928b03962dca09fc065049e07645b9410b971208440108acd000e0194161813f17520654127874702162dca09fc2c329820bd49398b9881c308440318021001a01240f58133075a038418f848717520a9c18a8b9881c30194108806300422b3414e838f017f094c0d94097844602fa031c09700c6003204bc00d012e038407e80d7026207ec13182150076385404d8a7a81c300340248acd050a0c7c09f8240818f03840634285959a019413ecd0d071e04aa04bc00d0422012407b819d012e2b34120831f08861d4429d853709ba1d4403281fb042a3434624812b0f825472120c1fb042a2a320b4c4ef2755025e10880f7033a01ec0068037009203f4964810f08c208e43fa87ed0fe644d48b58169022a080c1748717048214dc2bb858f012d090607e8049063e3edc2718da9022505a6024800d2592043c11c87ed20be02ec0848b8b042203dc0ce8613053a085460b8265063e4b8490c816906060de40f9873b0e9a2ed211cd16522aa0c7c14e811482d308440ce800d01fa00dc0fd88f505e61fd43f687f3226a21c48b58fb7022605a426d84d508061254943416988c215dc2c88097886a0432006c065012e05d45668049001a0a7418f806502ea121c1088acd053a055400581eb026e11fc9eb8b890fda1fc43f9830520be3cfc8438241016100360328211001605d402480dd0472019406e8175159a05a405884f5265e0034129c12b002905a6032816908ae025c0ba8acd042203dc14f814d071e003204bc21100ca002c0ba8acd042a305c04b80dd04a60c441ae80b10b4a2cd4404886907ca489c2018407165601b2129c0490473410418f409780ca08440058175159a184c10a8049053a0c3418f8097016108de9c280fa84230844119cb4b15990846a20804103bf2d2c08a404180ca0c5c01280ad0082187c08980fd07a21a142d985e11b6506c60dc8280833b04c408e81bc832b002c1db81b2831f16e414c41038206190489c82d6825b0194281801715e208440778135032a04b46e381eb02aa063c03e82a7040a2e320c7c50315e2019400d812d1b8e05540f5936d002e084422e8019026a03bc2e28ac70802100c25d8d2b165e0814010412d95e206549b68191031e00642dd801b025a067422e95090b160e6c11b419d80fa032c05c4195803601942818017005e064c14281dc825b4db400c801b0466055ca8480ab08c205b40ad81298192064c05c40f995e201942818017038a447c3f88f3f01f20334463811481f32bc40e2911f0fe645ac0328503002e03bc11980f90436064c0c380432a120e140ab817f0af6061207cc1c5223e1fc479f90d70fea209c0778d8d03d60a9c102804b015e0a2494b405b831203ea00bc05b025e005c02681a315e206c40df40978252121c03ad165025a1fb43f8905f1e7e077a00bc27d0276118402d812f003603e411c801701860acc22381d500ea169405d84e3007204d42438219044a0aac10b819909ee065438b874d0e8e144c04b82ef00a6227c0ce819b04460edc89a8252856702ec09a8487037e459409680cb0fe205dc3fe401780b6) (ReplayFast.packedGroup 6 0x1fec41081931aa6002c00481c90061007e204801f00f9009600c803f0466009400c403f807e48e400c40258a06009201fc03f003200f402b85030282137c2bd8457193a10ac44b840310f2010400b80b5081245dc03e40418032003401e8057007e050464e88a1103a140c09a84df0af612642d2800b0082193c01a805d03d60eb4a1781eb193a227c42a8503026a137c2bd84990b4a071c0f080f702ae057c03181f7054e075c2df85af058e0d0405e86fd0461018e0aa86130c8e192c17186cb05ee1ed43db8baa80bb00d43098215061e042c3258477245500fe00c800d007a00fc02040578a06019400b804f9f9a0062020c135009a062407c403d801a006401e80410036140c566801729f634aa020c0a525b6140c00b8acd00822d2c0ee40418a06005c5668487026a02043f990871e8603ec01fc461045500f600c84870a0600f401f8017062e3edc0ee8f2d01f500fe243813501de34ac02b84df0af6485c24c889b21ae3cfc06780d30006066c027403d8a06006400d8acd0049003600c800d007a140c24380bb23d2010400b803f118e341c22e80430ff2417c8ff81570156015c00d823b0099015e20182368083121c01e8503018a2b3400d83dd00ea077201fc503002e53ec683403d8a06032400d8acd002e00f496d80b8807b006c02680cd159a2c7c15e81bc801b140c062801900ba003400c803d037a3f34063403d80322bc4281804d07ba00967e68016801b140c0628019004a005c56683dd065200341268140801b193c2818017001a120403a4025803210546834019804a0064578820d004200f41608d8d1f7e0404041830301ae055c156403d80322bc40128b8b01fa064c0c48113022a05246e380e68033009401f848102ea006401e80212302035c020812f03920c8408e80ef01764a9c06a8c1908061f9c9c2825080830b14020403d807a088c8a58174807b05d40fd8131010e1fc486b807f007a00dc031403d807a184c08a861b086610e40ba8025026201fc00c803f0902029c05580b502ae07ec04387f322d60c6c0848b8b00ae035c1c2810f01264e84088810d022e06aa02bc1fb010e1fc479f87f5226a1fb406580ec807b05d40fd80250262021c3f890d7003203f401e805703e208541314063825e02d49a6825080af05d40fd80250262021c3f6905f06060c3c06b80ff021e11840558157024900f6021803704a204ba00cc175004a0a840fe803d025e006401080b5010643e43f890d704a1006602b861904860a840ba821323024a4c211808501ae04440c680190606214c0ab91e5101a209c14740578c32090c098802123024a4c672403d82ea510401082a103fa020c3f6905f29a2055c01e4025804a05d4032812f03d600fc2408057004208141494057804a0652020c041022900960f581f9007e1204099805701d6009401080870fea1fc44138f3f0396092a012c481000a04bc01b82a702660eb412480ad004a01c403784bf01be018c400812701a2035c05b8d3525ea06d4088810f251615ec6434063904e0b440ef405783d6001409782a70266034c4008c191e7e44d43f9881703f20eb404381830042055c056809719e90016153813303f20724077806101a6067c60c80050fce013a01fc035025e03bc01f81eb011a05d402b81c9054e01840cf800500120d24027406181de20944138c190fd2354c001804e80af07e40ba403f80c600840ca803f021e018c0108257006a04bc077806300422cd40ad811d02a6015c82f83b70222204c086814b0e9214f40c240578af6015a01fc061011a05d401f81910542018c010808d011602fc23084fb04ba05d410082ab022902fe0468175007e01840a780bf0322045423080630042111c0ea803502122e2c1558613182e13dc13280f503320c8c3a6907a81eb03f423080f5025d02360318af10041022e01a812f01de0184031802101162bc40ba81c902b10186030808b80c6008401f819480c3018c0108195006a04bc07780630042018405f814f0112052c1b7815114ee29b408883b70a0a04342c88a6e80c31184031808b004100fe23080630042018401f808b82ce13ec04688a72366022c138408d89f61184046808904ce07a42ad403f80c200d41248063004204bc06b80bf029e04741b180890296087c1b78111022a00fc6ff81c9021a2a8c62e85910a0a2a92030c06300c200820d4c06300410186030819595e205d2030c035025e03ac23081cf00c2128c9c294a70806133402c856d0fc61f9c0a7880722d602fc251856d01ae02ec08d814b022247f423e919102ae043418192f70b8a07b2030c12f0492044c902806101f903d69729227294e044a01fd3ff05f600fc07a4191806a04bc0778249039207f40acc1db1671054609780ef06c6022401f8a6b039203d417d8a9e829f02fc06b8035025e07ac0a8811504020eb40e4814e82a30a740a840bf81ae02fc0f583ad006a04bc0e481f9029f096c19c8830817f035c08e80bf029e018c010810d02b204541248035025e07240fe821316d505660888249006a04bc3a385910392076c0e9414f823a02fc0888063004200d409783b7029e04544f9821f00260724a3880ef044611f441a8258829f047405f8111006a04bc6a288a1103a03bc23e40bf80c64dac0104063826202fc0318174817f01fc05f81930312)))) (q (q (ReplayFast.packedGroup 6 0x111c8c08032801f00040f5821f067a004c1574001805e07ac10f833d1586004c0008439013e07ba000c02f03d6087c19e8013001e111c183819702962b0c0f5835d03d6343400c87510c5a05ac0f7809b1b46076c000812b006e53ec20d8b7117ae05c40b9816f1816307411e8b3a806f100459584ad071d00d69988783074202a2017c613005e07aa019c019004a01e40a180ef1012435c028402f858a005c0179181088e00cc22e93eb270a347c1334033888e006c019803d01e100ce0068300805f4604162841b088e31f4133801b005e529c2e682c5002e265400c402f8086140434f86970d520a6c9ac85dd05a602aa00fc02f0765007637983c4802300240f58011003a0b1400f401d802200240f58033003a13ec0b38ce9003d00760198011006a120400481eb00820c3c01b831f027200fc3098b25007608540f9801d0026442c00c808128fa350c3f984030b4a421c0d78039061100fe020803f001207ac0088033006e0c7c09c8035090245943f990871e8603ec7e2817e8083006401f81dd0d7e0044032800b000e00cc00481eb159a0d6418f813f00760c3c3098215182e08fc0f992e129da00942188312806700fc0088065001207ac020831f0032067401980e1001500ce0198010808300fc008806500820774005804702823edc03e80b30031011e02081bd002200d42408d148083048c0088019031e00d201fc03f002100e60fa8f43034900de00c8359159900ce01a8481001207ac00c8acd06be350a018cd43003100460188011001207ac00b819705b208ec0d181bf0412020c3f6905f0066030c10686191f7e011c0f8403383d64aec00b403180a6004600b800903d61d44221801100663f2c061803702962b0c29b853b1b3605a42bb813b023a076c000815b2526026c0184037802e110c00481eb0ea200cc7e580c3002200e40df829d064e04ea019c00903d6005c1ae84810066169400481eb0032010401b81be808310e400b8ac3013e4a4a019c5a50902004400b800903d61d4400c8037037e052c10f8033008204741ac80c28083005c64f80131586052c00d82ab053a2e040ed80010a2e04ec914809b150900de0988d428023004400b403196c2146c5ec4011803605f4048400986360024020801100320bf40264011806e010401c83ad03f20024153813300220c6c01880c300ae085c14e8c4b027608bc0ad8eb917b5015e22281db00022db45f78089180237343424031828e13d40188053809a0062020caf1001300dc153813304320894008831b037e08140208057029a002413787f510aa0174a23807705520ac493a82ed057e014c2c991d10f9a19fc16c405380a6540c0d1801b06561e04661827b18c1017601b81bf0636004402b814d001209bc3f9916b0fea21540208205054e04cc10c822500c601b402e80532a06068c00d809105ce43ac09d815704fd017601b82a7037e081402080110636015c0a6800900c601b413787f510aa04cc1a387170b2601bc02e827b00d101be0088037054e06fc18d826f0fea2154099820506820c0c02082250046451c16c406d84d60984625406380220c6c02b814d0012010401b82250762014c031823b04c2008c16c4063802200dc1d880530b260e9418d8057029a002402081bf040a0a9c11280630046313416c818102f219fc5a18bdb050e036c9fe4063802200dc1d880530b260e9418d8057029a002427a804104f6018c034c7cd0f921bcc10c822504160b6423187750206186471381072a49018e3a2853106e60b6202bc041006e06fc10282a70266004418d8057170601745cb83b100a6164c5cd818102f209bc53e8b3116c61fd43f8827329fe0bfc4138f3f16da2e7c2f980ae80bb004418d825f04ee09e49a6800908e6024202bc1330636511c03b82a905620bb48ef82bf0d2614dc2c6859300a61dfc1d882b6808300dc153813300220c6c01c80b5075a00240a68a7d062a2a0201bc019159a2d2c099801100322b3418d8037029a002430982a7006e0c6c0a68019159a110c13a809d013e00645668443063600dc0a6827508ba00d428f806500821204170830300ae0d0442888551e7e208c3fa8081001616e41724057803200d42408065075a002c036840725d900de00c8acd063600d48ef803700ca0a741538031086e147427a85171736015c5cb82a502f247ec5b14057845e3ae41fe80ab16c62d4c0bb8b308023004418f403f8036007e56680188023005c01f801f002100fe00c8acd088e009200fc017006a12040328041026600642dc8d58802300640ae8065011e002a004c13300120064566801b0021002600f803f0036110c0488009003100fe0df820503460b6407487f5104e215411d8219044a0a9ca818053208619fc103828c803f06fc102831b00720eb4153801f04422ab418a8ab0803f081404387f510aa00e41d682a706820c0c4139135000201a2008c019003e0a9c18d803509220ac4032804109ea00c401f801080830c6c23f81f90015004601a831b09ea00c4297803701462ab40f18119050200440dc403f806a14bc27a82690142041c7c480f3002606c2018c335059e4fe2004c45d269a002413a401f85b20132004c6691656100c20c904b037d000e077801f152e00249eb92970fe2000c79f82b4801303bc153807d038a014400d87e303ba) (q (ReplayFast.packedGroup 5 0x6cc1d881670282160400a8b87003a1d8465f83650b29004e0088af10006008420a8007036600340f582f10389000e00681eb000e0044001801b003204dc04087f322d6004c0ab816729de05ec13f817e8027000c0328011047641248758029272e4a5a001c01115e200340f58019044e000c00c800d044e004457881eb004a005c07783b11f9a0204a7780130fe645ac0c1818b02ae1d649f94025806e0062011d2f100460052006cd8d15e200346e382da80470b7c97890eb08ba001c27d94a700464274322400d9b1a4aec006402388c2529c15180d921d5003603f800d1b8e004a006c81b00fe001c2ca82b91b8e1a0c00b800d00aa137c3b0821b0e3e502200bc007002e038a00ec26d05064d32009c0130289005e0c4817a801b016c0bf400795e2006400b800d0e821cd401182490b86004400e800705b61ffc33f814105162194438802500fa13f435586150bae468a012c2490b8600442298067156612542e680c117f9007600b800d0e9207ac09b920f0021003601180110032003433f802505b603bc098911f0fe645aca77801d05ba4bec0c1401d8262004488f87f11e7e4f9486b87ed01de01ec1e98023002e164ca778415043a086c0bf927f252e51f402c84e70b6a169c016802b090212140e8868f036e20641d381ea801b005c00c8593004609242e1806500220074017804300720b6c145823b048e03bc437841521d60d5402287eb29fe176472684b900b207040064039803208b4008402f8032008c008802f0fa653bc0c3402f802201f407780230022014414a87e28047005c2c984f50492170c00891cf00021a042218023067e0cd40f586330236006413a845d00050096340867f02ce00bc97882dc802f009401c81670b221ffc43d8017025a0b7201cc01100322bc401c815d048a050201cc019004a004401b926d028900de00882d5241d00cea778018805f187c03281670b221ffc0178018804b187c5788065003200940b385910ffe00be43d94fd05b50096008801929de057402f8140802f03c40c9807880270624078400d96be2cfc2f68b5c801300249c284030032140c7db8d2b002d00260088019273234aa000c01300020c6c5a5821715e20bf4006802f004a0eb400481c903f20c6c153831d00e62fba017c0090162059414e8e0501ba520c3fc40258342359c0b04013888e009404a800100122bc40b283ad0032111c0178013054e018400281f90595004e0128012805f2bc404a800102ca03bc164401383920592007c06b02c648140d640018002003c0f584470e76184410f864b005e1a4c009845d04ce1c4c938402f88c20752009c2c5002e) (ReplayFast.packedGroup 4 0x12401340138092004a005c4330631000e9b08002800f002c00a8001000e04c40408011241a002a007d2b30e8a355a001c003001d0056001804c8027000c05a400d800604aa005c00302e9002600183cc800f002c001c00900060034064801b019a019400382bd0031002600680090036005c00980fa8013002400a401789d2056c81c8006802b001c00680110066086a006c00700fe062400880030032005432782490b86004c006800301cd0036327800700fe062400682dd023e004c0b692770fda417c8b880fe802711840088007000600640099385294e100c467801500120412009c019001200340088013000d00560668013823e483a004c011000e000c00d8009019a047c907801880130044019800795e2001c16d8011001201f420781cd000e07142d9801f00410026008800908c62bec13d8619228e00844ca85cd294e08d2004caf10011003600181288013002416684630476000ca89919503760482004c011001238640104009800e0b6c11d90eb02ae000c0de8011028213a4010828b10ca417c8b740078002001c096815c800f0004185801b0492000416680030b86039c3c2801b00020b3422e84a30012057422184ef0b1a0be2001c00715e2000c0d9801300360b34011800315e2004c00d82cd08ba077400681eb000e))) (q (ReplayFast.packedGroup 3 0x24008800b09ea0a7400d811b0a3e06a404087ed20be004c00b80e50fa6026459a80b8803f001c0ff801e8017004400282910016110c0118481000e0004004802103ee07fc0f587512a3e14e42d2811b0061008600080090046120401083350236006420a92ec80470014997800c80430034002400f8132043c0989100801300440098005001a002422e8443000a006c9b082910b26002c19b8275002e0392004c01b05d60772002cd0d0012001c00881eb0002164c00784810009002600381eb075a0004008801300122b9a00fc13d010e1fc479f90d70fea209c15381c90096069c12583e10e85007600a8018802f) (q (ReplayFast.packedGroup 2 0x6400a80050006164c00640038022001c00d8002800f000400480070022002c27a800f03d604c40ff80870fe23cfc00f81a901ae1204420400f80421d4429b84810022000400584f3002e002427a84dd086e0a7400d8131002600640408035150e0394a3e87ed1522003c204905f0a92492405c40218002) (ReplayFast.packedGroup 0 0xc00e8001002200e4027815c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39836 : (runProg 6 (evenMask 217) (s39836,get4 s39836 0) p39836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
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
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h18 h38 h52 h56 h71 h74 h80 h82 h85 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s39836 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R Z7773 u104 104),(R u1 Z8 1)⟩,⟨Z1110,Z4536,Z1110,Z1110⟩,⟨Z1817,(R Z5348 u56 56),Z1817,Z1817⟩,⟨Z2700,(R Z6618 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3691,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1246,(R Z4757 u8 8),Z1246,Z1246⟩,⟨Z2117,Z5587,Z2117,Z2117⟩,⟨Z2900,Z6851,Z2900,Z2900⟩⟩,⟨⟨Z643,(R Z3996 u8 8),Z643,Z643⟩,⟨Z1446,(R Z4875 u8 8),Z1446,Z1446⟩,⟨Z2325,Z5854,Z2325,Z2325⟩,⟨(R u57 Z3118 57),Z7024,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z796 16),Z4276,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1559 27),Z5087,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u16 Z2445 16),Z6470,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3262,(R Z7661 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,(R Z7807 u104 104),(R u65 Z33 65)⟩,⟨(R Z1147 u82 82),Z4600,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1880 37),Z5377,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,Z6681,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z346 71),Z3749,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4789 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2198 108),(R Z5659 u56 56),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2940 121),Z6881,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4052,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1503,(R Z4896 u8 8),Z1503,Z1503⟩,⟨Z2365,Z5996,Z2365,Z2365⟩,⟨Z3173,Z7342,Z3173,Z3173⟩⟩,⟨⟨(R u18 (R Z906 u2 2) 18),Z4340,(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨(R u91 Z1597 91),Z5125,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2525 121),(R Z6503 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3294,(R Z7692 u98 98),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3579,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1189 85),(R Z4660 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5412 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2799,Z6770,Z2799,Z2799⟩⟩,⟨⟨(R u65 Z450 65),Z3824,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),(R Z4810 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2261 108),(R Z5739 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2973 121),Z6976,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4132,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1521,Z4950,Z1521,Z1521⟩,⟨Z2387,(R Z6064 u98 98),Z2387,Z2387⟩,⟨Z3196,Z7365,Z3196,Z3196⟩⟩,⟨⟨Z989,(R Z4408 u56 56),Z989,Z989⟩,⟨Z1645,Z5162,Z1645,Z1645⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z6540 u98 98) u104 104),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3310,Z7720,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z180,Z3619,Z180,Z180⟩,⟨Z1230,Z4724,Z1230,Z1230⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5461,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2839,Z6830,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z550 91),Z3874,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),(R Z4852 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2284 37),Z5782,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6996 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z750 u7 7),Z4204,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1539,Z5057,Z1539,Z1539⟩,⟨Z2418,(R Z6262 u104 104),Z2418,Z2418⟩,⟨Z3219,Z7637,Z3219,Z3219⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4472,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1726,(R Z5218 u56 56),Z1726,Z1726⟩,⟨(R Z2645 u116 116),Z6577,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3351,(R (R Z7743 u98 98) u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,Z7784,(R u1 Z15 1)⟩,⟨(R u18 Z1114 18),Z4552,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z1822,Z5361,Z1822,Z1822⟩,⟨(R u37 Z2712 37),(R Z6622 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z287,Z3707,Z287,Z287⟩,⟨Z1250,(R Z4762 u8 8),Z1250,Z1250⟩,⟨(R u10 Z2136 10),Z5602,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6857 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z648,(R Z4012 u8 8),Z648,Z648⟩,⟨Z1470,(R Z4883 u8 8),Z1470,Z1470⟩,⟨Z2345,(R Z5870 u56 56),Z2345,Z2345⟩,⟨(R u121 Z3137 121),Z7029,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4292,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1566 27),Z5093,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u16 Z2455 16),Z6482,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3267,(R Z7666 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z88,Z3538,(R Z7815 u104 104),Z88⟩,⟨(R Z1170 u21 21),Z4616,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1887 37),Z5383,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R Z2778 u38 38),Z6720,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3757,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R (R Z1354 u74 74) u82 82),(R Z4797 u8 8),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2222,Z5691,Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z6921,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4080,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1507,(R Z4902 u8 8),Z1507,Z1507⟩,⟨Z2371,Z6018,Z2371,Z2371⟩,⟨Z3179,Z7347,Z3179,Z3179⟩⟩,⟨⟨Z936,(R Z4355 u56 56),Z936,Z936⟩,⟨(R u16 Z1614 16),Z5139,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u52 (R u18 Z2545 18) 52),Z6513,(R u52 (R u18 Z2545 18) 52),(R u52 (R u18 Z2545 18) 52)⟩,⟨Z3298,(R Z7697 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z141,Z3594,Z141,Z141⟩,⟨Z1201,Z4676,Z1201,Z1201⟩,⟨(R (R Z1957 u98 98) u104 104),Z5431,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2803,Z6776,Z2803,Z2803⟩⟩,⟨⟨(R u10 Z475 10),Z3837,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1384 91),(R Z4823 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2265 108),Z5752,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2977 121),Z6981,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z707,Z4156,Z707,Z707⟩,⟨Z1527,Z4980,Z1527,Z1527⟩,⟨Z2392,(R Z6070 u104 104),Z2392,Z2392⟩,⟨Z3200,(R Z7371 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u18 Z1001 18),Z4424,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1654,Z5178,Z1654,Z1654⟩,⟨(R (R Z2592 u82 82) u98 98),(R Z6552 u98 98),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3314,Z7725,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z185,Z3635,Z185,Z185⟩,⟨Z1234,(R Z4738 u8 8),Z1234,Z1234⟩,⟨(R (R Z2033 u8 8) u38 38),Z5468,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2845,Z6836,Z2845,Z2845⟩⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,⟨(R u27 Z1403 27),(R Z4856 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),Z5788,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u52 Z3070 52),(R Z7001 u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u71 Z768 71),Z4224,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1543,Z5072,Z1543,Z1543⟩,⟨Z2428,Z6449,Z2428,Z2428⟩,⟨Z3233,(R (R Z7644 u98 98) u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u85 Z1077 85),Z4488,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1765,Z5276,Z1765,Z1765⟩,⟨(R u52 Z2651 52),Z6592,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3357,(R Z7754 u98 98),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z7789,(R u65 Z21 65)⟩,⟨(R u85 Z1125 85),Z4568,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u52 Z1830 52),Z5368,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 Z2734 101),(R Z6627 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3718,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1254,(R Z4767 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2155 108),Z5612,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2930 121),(R Z6862 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4028 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1482 85),(R Z4887 u8 8),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2353 u38 38),Z5956,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3144 121),Z7036,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4308,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1580 91),Z5101,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2467 108),Z6489,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3274,Z7679,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3546,Z7835,(R u1 Z103 1)⟩,⟨(R u85 Z1176 85),Z4632,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1891 101),(R Z5399 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,Z6725,Z2784,Z2784⟩⟩,⟨⟨(R u71 Z385 71),Z3799,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z4802 u8 8),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u108 Z2253 108),Z5718,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2948 57),Z6926,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4096,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1511,Z4908,Z1511,Z1511⟩,⟨Z2375,Z6028,Z2375,Z2375⟩,⟨Z3184,(R (R Z7354 u98 98) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u91 Z964 91),Z4368,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u16 Z1622 16),Z5146,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2553 52),Z6524,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3302,Z7703,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3601,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R Z1222 u8 8),Z4692,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1961 37),(R Z5439 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,Z6820,Z2824,Z2824⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3858,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u91 Z1389 91),(R Z4831 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2269 108),(R Z5770 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2981 121),Z6986,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4172,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1531,Z5003,Z1531,Z1531⟩,⟨Z2403,Z6084,Z2403,Z2403⟩,⟨Z3204,(R Z7376 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u52 Z1009 52),Z4440,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1658 u80 80),Z5184,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2600 52),(R Z6560 u98 98),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3319,Z7732,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z189,Z3642,Z189,Z189⟩,⟨Z1238,(R Z4745 u8 8),Z1238,Z1238⟩,⟨(R u57 Z2067 57),Z5493,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2854,(R (R Z6840 u98 98) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u108 Z600 108),Z3884,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1423 91),(R Z4863 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2307 101),(R Z5819 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u108 Z3094 108),Z7007,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4240 u56 56),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1547,Z5078,Z1547,Z1547⟩,⟨Z2432,(R Z6456 u98 98),Z2432,Z2432⟩,⟨Z3241,(R Z7650 u98 98),Z3241,Z3241⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4504,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1787,Z5316,Z1787,Z1787⟩,⟨(R u52 Z2661 52),(R Z6605 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3375,(R Z7760 u98 98),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,Z7796,(R u65 Z26 65)⟩,⟨Z1135,Z4584,Z1135,Z1135⟩,⟨(R u108 Z1853 108),Z5372,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6664,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u71 Z331 71),Z3743,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4783 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2193 u44 44),Z5636,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2934 121),Z6873,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4036 u8 8) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1496,(R Z4892 u8 8),Z1496,Z1496⟩,⟨Z2358,(R Z5990 u98 98),Z2358,Z2358⟩,⟨Z3160,(R Z7335 u104 104),Z3160,Z3160⟩⟩,⟨⟨(R u18 Z896 18),Z4324,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u91 Z1590 91),Z5118,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),(R Z6496 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3283,Z7687,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u71 Z1182 71),Z4652,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z1896 101),(R Z5404 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2792,Z6730,Z2792,Z2792⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3814,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u27 Z1372 27),(R Z4806 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2257 108),Z5732,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2952 57),Z6971,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z686 16),Z4112,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1515,Z4937,Z1515,Z1515⟩,⟨Z2379,Z6060,Z2379,Z2379⟩,⟨Z3192,(R Z7360 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z973 91),Z4388,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1628,(R Z5153 u56 56),Z1628,Z1628⟩,⟨(R u52 (R u18 Z2557 18) 52),(R Z6536 u98 98),(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩,⟨Z3306,(R Z7709 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3613,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4708,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1995 101),(R Z5450 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2831 u56 56),Z6826,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3864,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,(R Z4842 u8 8),Z1394,Z1394⟩,⟨(R u108 Z2274 108),Z5776,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6991,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z727 16),Z4188,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1535,Z5041,Z1535,Z1535⟩,⟨Z2407,Z6246,Z2407,Z2407⟩,⟨Z3208,Z7390,Z3208,Z3208⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z4456 u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5201,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2639,(R Z6569 u104 104),Z2639,Z2639⟩,⟨Z3326,(R Z7738 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z193,Z3663,Z193,Z193⟩,⟨Z1242,(R Z4751 u8 8),Z1242,Z1242⟩,⟨(R u121 Z2100 121),Z5508,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2858,(R Z6846 u98 98),Z2858,Z2858⟩⟩,⟨⟨Z621,(R Z3980 u8 8),Z621,Z621⟩,⟨(R u91 Z1427 91),(R Z4869 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2316 101),(R Z5848 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),(R Z7013 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z787 16),Z4256,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1551,Z5083,Z1551,Z1551⟩,⟨Z2437,(R Z6461 u104 104),Z2437,Z2437⟩,⟨Z3251,Z7655,Z3251,Z3251⟩⟩,⟨⟨(R u18 Z1106 18),Z4520,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1812,(R Z5323 u56 56),Z1812,Z1812⟩,⟨(R (R u52 Z2668 52) u56 56),(R Z6609 u104 104),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,⟨Z3412,(R Z7767 u98 98),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R Z7774 u104 104),(R u1 Z9 1)⟩,⟨Z1111,(R Z4540 u56 56),Z1111,Z1111⟩,⟨Z1818,Z5350,Z1818,Z1818⟩,⟨(R u37 Z2703 37),(R Z6619 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3692,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1247,(R Z4758 u8 8),Z1247,Z1247⟩,⟨(R u10 Z2124 10),Z5591,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6853,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z644,(R Z4000 u8 8),Z644,Z644⟩,⟨Z1447,(R Z4876 u8 8),Z1447,Z1447⟩,⟨Z2329,(R Z5857 u56 56),Z2329,Z2329⟩,⟨(R u57 Z3123 57),Z7025,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4280,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1560 27),Z5089,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2449,Z6473,Z2449,Z2449⟩,⟨Z3263,(R Z7662 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3491,(R Z7809 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z1148,Z4604,Z1148,Z1148⟩,⟨(R u37 Z1881 37),(R Z5378 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6684,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3750,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1307,(R Z4790 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2201 108),(R Z5668 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2941 121),Z6882,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4060,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1504,(R Z4897 u8 8),Z1504,Z1504⟩,⟨Z2367,(R Z5998 u104 104),Z2367,Z2367⟩,⟨Z3174,(R Z7343 u98 98),Z3174,Z3174⟩⟩,⟨⟨(R u18 (R Z907 u2 2) 18),Z4348,(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨(R u91 Z1598 91),Z5127,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2529 121),(R Z6504 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3295,(R Z7694 u98 98),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3589,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z4664,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u101 Z1939 101),(R Z5413 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2800,(R Z6771 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R Z455 u74 74),Z3830,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1381 91),(R Z4811 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2262 108),(R Z5747 u56 56),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2974 121),Z6977,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z691,Z4140,Z691,Z691⟩,⟨Z1524,Z4953,Z1524,Z1524⟩,⟨Z2388,Z6066,Z2388,Z2388⟩,⟨Z3197,Z7367,Z3197,Z3197⟩⟩,⟨⟨(R u18 Z990 18),Z4412,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1647,Z5172,Z1647,Z1647⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z6545 u98 98),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3311,Z7721,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z182,Z3620,Z182,Z182⟩,⟨Z1231,Z4728,Z1231,Z1231⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5462,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2840,(R Z6831 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z554 91),Z3875,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),(R Z4853 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),(R Z5783 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6998 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4212,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1540,Z5060,Z1540,Z1540⟩,⟨Z2421,Z6269,Z2421,Z2421⟩,⟨Z3225,Z7638,Z3225,Z3225⟩⟩,⟨⟨(R u85 Z1070 85),Z4476,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1734 u2 2) u38 38),Z5221,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2646,Z6580,Z2646,Z2646⟩,⟨Z3352,(R (R Z7745 u98 98) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,Z7785,(R u1 Z16 1)⟩,⟨Z1115,Z4556,Z1115,Z1115⟩,⟨(R u52 Z1824 52),Z5363,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u37 Z2714 37),(R Z6624 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z289,Z3710,Z289,Z289⟩,⟨Z1251,(R (R Z4764 u8 8) u56 56),Z1251,Z1251⟩,⟨(R u10 Z2137 10),(R Z5604 u56 56),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z6858 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z656,(R Z4016 u8 8),Z656,Z656⟩,⟨(R Z1473 u21 21),(R Z4884 u8 8),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2348,(R Z5871 u56 56),Z2348,Z2348⟩,⟨(R u121 Z3138 121),Z7030,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4296,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1570 27),Z5096,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2456 u44 44),Z6484,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3268,Z7673,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3539,(R Z7816 u104 104),(R u1 Z90 1)⟩,⟨(R Z1173 u7 7),Z4620,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5388,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6721 u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3762,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R Z1355 u82 82),(R Z4798 u8 8),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2250 108),Z5692,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2945 121),(R Z6922 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z679,Z4084,Z679,Z679⟩,⟨Z1508,(R Z4903 u8 8),Z1508,Z1508⟩,⟨Z2372,Z6019,Z2372,Z2372⟩,⟨Z3180,Z7350,Z3180,Z3180⟩⟩,⟨⟨(R u27 Z941 27),(R Z4356 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u16 Z1616 16),Z5141,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2547,Z6514,Z2547,Z2547⟩,⟨Z3299,Z7699,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z149,Z3596,Z149,Z149⟩,⟨Z1203,(R Z4680 u56 56),Z1203,Z1203⟩,⟨Z1958,Z5432,Z1958,Z1958⟩,⟨Z2804,Z6777,Z2804,Z2804⟩⟩,⟨⟨(R u10 Z478 10),Z3840,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1385 91),(R Z4826 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2266 108),Z5760,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2978 121),(R Z6982 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z717,Z4160,Z717,Z717⟩,⟨Z1528,Z4981,Z1528,Z1528⟩,⟨Z2394,(R Z6071 u104 104),Z2394,Z2394⟩,⟨Z3201,(R Z7372 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z4428,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R Z1655 u80 80),(R Z5179 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),(R Z6557 u98 98),(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3315,Z7726,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z186,Z3637,Z186,Z186⟩,⟨Z1235,(R Z4740 u8 8),Z1235,Z1235⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5470,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2847,Z6837,Z2847,Z2847⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨(R u27 Z1404 27),(R Z4857 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2294 37),Z5796,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3075 u44 44),Z7003,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u71 Z770 71),Z4228,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1544,Z5073,Z1544,Z1544⟩,⟨Z2429,Z6450,Z2429,Z2429⟩,⟨Z3234,(R Z7646 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u85 Z1083 85),Z4492,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1772,(R Z5294 u56 56),Z1772,Z1772⟩,⟨(R u52 Z2655 52),Z6596,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3359,(R Z7756 u98 98),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,Z7790,(R u65 Z22 65)⟩,⟨(R u85 Z1129 85),Z4572,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1831,(R Z5369 u56 56),Z1831,Z1831⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6628 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3719,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4776 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2168 u74 74) u98 98),Z5615,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2931 121),Z6869,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4032 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1483,(R Z4888 u8 8),Z1483,Z1483⟩,⟨(R Z2354 u38 38),Z5965,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3150 121),Z7332,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u18 Z887 18),Z4312,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u91 Z1584 91),Z5107,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2473 108),Z6490,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3276,Z7680,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,Z7836,(R u1 Z104 1)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z4636 u56 56),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u101 Z1892 101),Z5401,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2786,Z6726,Z2786,Z2786⟩⟩,⟨⟨Z391,Z3810,Z391,Z391⟩,⟨(R u27 Z1367 27),(R Z4803 u8 8),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2254 108),(R Z5721 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2949 57),Z6927,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4100,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1512,Z4910,Z1512,Z1512⟩,⟨Z2376,Z6038,Z2376,Z2376⟩,⟨Z3186,(R Z7356 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u91 Z967 91),Z4372,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u16 Z1623 16),Z5147,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 (R u18 Z2554 18) 52),Z6530,(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,⟨Z3303,Z7704,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3602,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R Z1223 u56 56),(R Z4696 u56 56),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z1969 37),Z5442,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2827 u56 56),(R Z6821 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z3859,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u91 Z1390 91),(R Z4836 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2270 108),Z5773,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2982 121),Z6987,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4176 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1532,Z5020,Z1532,Z1532⟩,⟨Z2404,Z6094,Z2404,Z2404⟩,⟨Z3205,Z7385,Z3205,Z3205⟩⟩,⟨⟨Z1021,Z4444,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5187 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2604 52),(R Z6562 u98 98),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3321,(R (R Z7733 u98 98) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z190,Z3645,Z190,Z190⟩,⟨Z1239,(R Z4746 u8 8),Z1239,Z1239⟩,⟨(R u57 Z2070 57),(R Z5495 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2855,(R Z6842 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u108 Z611 108),Z3885,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1424 91),(R (R Z4864 u8 8) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2310 101),Z5829,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u108 Z3097 108),Z7008,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z781 16),Z4244,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1548,Z5079,Z1548,Z1548⟩,⟨Z2433,Z6457,Z2433,Z2433⟩,⟨Z3245,(R Z7651 u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z4508,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1788,Z5317,Z1788,Z1788⟩,⟨(R u52 Z2662 52),(R Z6606 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3376,(R Z7761 u98 98),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3473,(R Z7803 u104 104),(R u65 Z27 65)⟩,⟨Z1136,Z4588,Z1136,Z1136⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5373,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6665,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u71 Z334 71),Z3745,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4786 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),Z5637,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2936 121),Z6875,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z671,(R Z4040 u8 8),Z671,Z671⟩,⟨Z1500,(R Z4893 u8 8),Z1500,Z1500⟩,⟨Z2359,(R Z5991 u98 98),Z2359,Z2359⟩,⟨Z3166,Z7337,Z3166,Z3166⟩⟩,⟨⟨(R u18 Z898 18),Z4328,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u91 Z1591 91),Z5120,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2516 121),Z6497,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3291,(R Z7688 u98 98),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u71 Z1184 71),Z4656,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1898 101),Z5405,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2794,Z6767,Z2794,Z2794⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3816,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1377 27),(R Z4807 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2258 108),(R Z5734 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2953 57),(R Z6972 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4116,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1516,Z4942,Z1516,Z1516⟩,⟨Z2380,(R Z6061 u98 98),Z2380,Z2380⟩,⟨Z3193,(R Z7361 u98 98),Z3193,Z3193⟩⟩,⟨⟨(R u91 Z977 91),Z4396,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1634,Z5154,Z1634,Z1634⟩,⟨(R u18 Z2559 18),(R (R Z6537 u98 98) u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3307,(R Z7710 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z172,Z3614,Z172,Z172⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4712 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1996 101),Z5453,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2834,Z6827,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z544 91),Z3866,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),(R Z4844 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2275 108),Z5778,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6992 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4192,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1536,(R Z5043 u56 56),Z1536,Z1536⟩,⟨Z2408,Z6249,Z2408,Z2408⟩,⟨Z3209,(R Z7633 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4460,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5209,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2641 u116 116),(R Z6570 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3339,(R Z7739 u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3666,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1243,(R Z4753 u8 8),Z1243,Z1243⟩,⟨(R u121 Z2102 121),Z5529,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2887,(R Z6847 u98 98),Z2887,Z2887⟩⟩,⟨⟨Z639,(R Z3984 u8 8),Z639,Z639⟩,⟨(R u91 Z1428 91),(R Z4871 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2317 101),(R Z5849 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3111 57),(R Z7014 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z789 16),Z4260,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1552,(R Z5084 u56 56),Z1552,Z1552⟩,⟨(R u16 Z2439 16),(R Z6462 u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3258,Z7657,Z3258,Z3258⟩⟩,⟨⟨(R u18 Z1107 18),Z4524,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1813,Z5340,Z1813,Z1813⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6611 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3413,(R Z7768 u98 98),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R Z7775 u104 104),(R u1 Z10 1)⟩,⟨(R u18 Z1112 18),Z4544,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1819,Z5352,Z1819,Z1819⟩,⟨(R u37 Z2706 37),(R Z6620 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3694,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1248,(R Z4759 u8 8),Z1248,Z1248⟩,⟨(R u10 Z2126 10),Z5599,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6854,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z645,(R Z4004 u8 8),Z645,Z645⟩,⟨(R Z1468 u21 21),(R Z4880 u8 8),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2341,(R Z5863 u56 56),Z2341,Z2341⟩,⟨(R u121 Z3132 121),Z7026,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4284,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1564 27),Z5090,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u16 Z2450 16),Z6474,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3264,(R Z7664 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R Z7810 u104 104),(R u65 Z62 65)⟩,⟨Z1157,(R Z4608 u56 56),Z1157,Z1157⟩,⟨(R u37 Z1883 37),Z5379,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6715,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3752,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u10 Z1319 10),(R Z4792 u8 8),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2203 108),Z5671,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2942 121),Z6883,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4068,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1505,(R (R Z4899 u8 8) u56 56),Z1505,Z1505⟩,⟨Z2368,(R Z6000 u104 104),Z2368,Z2368⟩,⟨Z3175,Z7344,Z3175,Z3175⟩⟩,⟨⟨(R u18 (R Z908 u2 2) 18),Z4352,(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨Z1606,Z5131,Z1606,Z1606⟩,⟨Z2541,Z6509,Z2541,Z2541⟩,⟨Z3296,(R Z7695 u98 98),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u71 Z1193 71),Z4668,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z1940 101),Z5415,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2801,Z6773,Z2801,Z2801⟩⟩,⟨⟨(R u10 Z471 10),Z3833,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1382 91),(R Z4812 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2263 108),(R Z5748 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2975 121),Z6979,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,⟨Z1525,Z4960,Z1525,Z1525⟩,⟨Z2389,Z6068,Z2389,Z2389⟩,⟨Z3198,Z7368,Z3198,Z3198⟩⟩,⟨⟨(R u52 Z996 52),Z4416,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1650,(R Z5174 u56 56),Z1650,Z1650⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),(R Z6546 u98 98),(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,⟨Z3312,Z7722,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z183,Z3632,Z183,Z183⟩,⟨Z1232,Z4732,Z1232,Z1232⟩,⟨Z2016,Z5463,Z2016,Z2016⟩,⟨Z2841,Z6833,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z555 91),Z3876,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),(R Z4854 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2287 37),(R Z5784 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6999 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4216,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1541,Z5065,Z1541,Z1541⟩,⟨Z2424,Z6276,Z2424,Z2424⟩,⟨Z3231,Z7641,Z3231,Z3231⟩⟩,⟨⟨(R u85 Z1072 85),Z4480,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1735 u2 2) u38 38),Z5235,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u52 Z2649 52),Z6584,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3353,(R (R Z7746 u98 98) u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3447,Z7786,(R (R u1 Z18 1) u2 2)⟩,⟨(R u85 Z1123 85),Z4560,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1825,Z5366,Z1825,Z1825⟩,⟨(R u101 Z2729 101),(R Z6625 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z293,Z3713,Z293,Z293⟩,⟨Z1252,(R Z4765 u8 8),Z1252,Z1252⟩,⟨(R Z2138 u44 44),Z5606,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2915 57),(R Z6860 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z657,(R Z4020 u8 8),Z657,Z657⟩,⟨(R u85 Z1475 85),(R (R Z4885 u8 8) u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2350 u38 38),Z5907,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3142 121),Z7034,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z830,(R Z4300 u56 56),Z830,Z830⟩,⟨(R u27 Z1571 27),Z5097,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2462 108),Z6486,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3270,Z7676,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R Z7817 u104 104),(R u1 Z91 1)⟩,⟨(R (R Z1174 u7 7) u21 21),Z4624,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u101 Z1889 101),Z5397,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2780,Z6722,Z2780,Z2780⟩⟩,⟨⟨(R u71 Z380 71),Z3763,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R Z1356 u74 74),(R Z4800 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2251 108),(R Z5713 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2946,Z6923,Z2946,Z2946⟩⟩,⟨⟨Z680,Z4088,Z680,Z680⟩,⟨Z1509,Z4905,Z1509,Z1509⟩,⟨Z2373,Z6021,Z2373,Z2373⟩,⟨Z3181,Z7352,Z3181,Z3181⟩⟩,⟨⟨(R u27 Z945 27),Z4360,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u16 Z1620 16),(R Z5144 u56 56),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u18 Z2548 18),Z6516,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3300,Z7700,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z161,Z3598,Z161,Z161⟩,⟨Z1206,Z4684,Z1206,Z1206⟩,⟨(R u37 Z1959 37),Z5436,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2805,Z6818,Z2805,Z2805⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3841,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u91 Z1387 91),(R Z4827 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2267 108),Z5767,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2979 121),Z6983,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4164,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1529,Z4989,Z1529,Z1529⟩,⟨Z2398,(R Z6072 u104 104),Z2398,Z2398⟩,⟨Z3202,(R Z7374 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z4432,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R Z1656 u80 80),Z5180,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2594,(R Z6558 u98 98),Z2594,Z2594⟩,⟨Z3316,Z7730,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z187,Z3639,Z187,Z187⟩,⟨Z1236,(R Z4742 u8 8),Z1236,Z1236⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5472,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2850,Z6838,Z2850,Z2850⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z3882,(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨(R u91 Z1421 91),(R Z4858 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2296 37),(R Z5798 u56 56),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u108 Z3090 108),Z7004,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z773 u80 80),Z4232,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1545,Z5075,Z1545,Z1545⟩,⟨Z2430,Z6452,Z2430,Z2430⟩,⟨Z3239,(R Z7647 u98 98),Z3239,Z3239⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z4496,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1773,Z5297,Z1773,Z1773⟩,⟨(R u52 Z2656 52),Z6598,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3372,(R Z7757 u98 98),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,Z7794,(R u65 Z23 65)⟩,⟨(R u85 Z1130 85),(R Z4576 u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u52 Z1834 52),Z5370,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u101 Z2738 101),Z6653,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z297 u69 69),Z3722,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4777 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z5616,Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z6871,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4033 u8 8) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1487 85),(R Z4889 u8 8),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2355 u38 38),Z5982,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3155,(R Z7333 u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u18 Z892 18),Z4316,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R u91 Z1585 91),Z5115,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6492,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3277,Z7681,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3548,Z7841,(R Z113 u7 7)⟩,⟨(R u85 Z1178 85),Z4640,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1894 101),Z5402,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2788,Z6728,Z2788,Z2788⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3811,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u27 Z1368 27),(R Z4804 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2255 108),Z5724,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2950 57),Z6930,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4104,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1513,Z4911,Z1513,Z1513⟩,⟨Z2377,Z6054,Z2377,Z2377⟩,⟨Z3187,(R Z7357 u98 98),Z3187,Z3187⟩⟩,⟨⟨(R u91 Z970 91),Z4380,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u16 Z1625 16),Z5148,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u52 Z2555 52),Z6532,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3304,(R Z7706 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3603,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4700,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1970 37),Z5443,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2829 u56 56),Z6823,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3860,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1391 91),(R Z4838 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2272 108),Z5774,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2998,Z6989,Z2998,Z2998⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4180,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1533,(R Z5038 u56 56),Z1533,Z1533⟩,⟨Z2405,Z6100,Z2405,Z2405⟩,⟨Z3206,Z7386,Z3206,Z3206⟩⟩,⟨⟨Z1032,Z4448,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5189 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2606,(R Z6564 u98 98),Z2606,Z2606⟩,⟨Z3322,(R Z7735 u98 98),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z191,Z3651,Z191,Z191⟩,⟨Z1240,(R Z4748 u8 8),Z1240,Z1240⟩,⟨(R u121 Z2093 121),Z5506,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2856,(R Z6843 u98 98),Z2856,Z2856⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z3886,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1425 91),(R Z4865 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2311 101),Z5841,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3100 u116 116),(R Z7010 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z783 16),Z4248,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1549,Z5081,Z1549,Z1549⟩,⟨Z2434,Z6458,Z2434,Z2434⟩,⟨Z3246,(R Z7652 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z4512,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1789,Z5320,Z1789,Z1789⟩,⟨(R u52 Z2663 52),(R Z6607 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3378,(R Z7762 u98 98),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3475,(R Z7805 u104 104),(R u65 Z31 65)⟩,⟨Z1137,Z4592,Z1137,Z1137⟩,⟨(R u37 Z1878 37),Z5375,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6669,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u71 Z335 71),Z3746,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4787 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2195 u44 44),(R Z5639 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2938 121),Z6876,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4044 u8 8),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1501,(R (R Z4894 u8 8) u56 56),Z1501,Z1501⟩,⟨Z2361,(R Z5992 u98 98),Z2361,Z2361⟩,⟨Z3168,Z7338,Z3168,Z3168⟩⟩,⟨⟨(R u18 Z901 18),Z4332,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u91 Z1592 91),(R Z5123 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2519 121),(R Z6501 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3292,(R (R Z7689 u98 98) u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R u71 Z1186 71) 85),(R Z4657 u56 56),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u101 Z1899 101),(R Z5408 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2795,Z6768,Z2795,Z2795⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3817,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1378 91),(R Z4808 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2259 108),Z5736,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2954 57),Z6973,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4120,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1517,Z4946,Z1517,Z1517⟩,⟨Z2381,(R Z6062 u98 98),Z2381,Z2381⟩,⟨Z3194,(R Z7362 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u91 Z980 91),Z4400,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1641,Z5156,Z1641,Z1641⟩,⟨(R u18 Z2560 18),(R (R Z6538 u98 98) u104 104),(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3308,(R Z7711 u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z178,Z3615,Z178,Z178⟩,⟨Z1228,(R Z4716 u56 56),Z1228,Z1228⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5457,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2837,Z6828,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z546 91),Z3868,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1396 27),(R Z4846 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,(R Z5779 u56 56),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6993 u98 98) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z731 16),Z4196,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1537,(R Z5047 u56 56),Z1537,Z1537⟩,⟨Z2412,(R Z6254 u98 98),Z2412,Z2412⟩,⟨Z3210,Z7634,Z3210,Z3210⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4464,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5211,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2642 u116 116),(R Z6571 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3341,(R Z7740 u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3689,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1244,(R Z4755 u8 8),Z1244,Z1244⟩,⟨(R u121 Z2106 121),Z5550,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2889,(R Z6848 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z640,(R Z3988 u8 8),Z640,Z640⟩,⟨(R u91 Z1429 91),(R Z4873 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2320 101),Z5851,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3112 57),(R Z7015 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z790 16),Z4264,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1554 27),Z5085,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2443,(R Z6464 u104 104),Z2443,Z2443⟩,⟨Z3259,Z7658,Z3259,Z3259⟩⟩,⟨⟨(R u18 Z1108 18),Z4528,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1814,Z5341,Z1814,Z1814⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6612 u104 104),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3415,(R Z7770 u104 104),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3443,Z7782,(R u1 Z11 1)⟩,⟨(R u18 Z1113 18),Z4548,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u52 Z1821 52),(R Z5359 u56 56),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 Z2708 37),(R Z6621 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3696,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1249,(R Z4761 u8 8),Z1249,Z1249⟩,⟨(R u10 Z2135 10),Z5601,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R Z2909 u104 104),Z6855,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z647,(R Z4008 u8 8),Z647,Z647⟩,⟨(R Z1469 u21 21),(R Z4882 u8 8),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2342,(R Z5869 u56 56),Z2342,Z2342⟩,⟨(R u121 Z3136 121),Z7028,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4288,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1565 27),Z5091,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u16 Z2451 16),Z6476,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3265,(R Z7665 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3495,(R Z7811 u104 104),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R (R Z1169 u7 7) u21 21),Z4612,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u37 Z1885 37),Z5381,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6719,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3756,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u18 (R u10 Z1324 10) 18),(R (R Z4795 u8 8) u56 56),(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨(R u108 Z2205 108),(R Z5689 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2943 121),Z6920,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4072,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1506,(R Z4901 u8 8),Z1506,Z1506⟩,⟨Z2369,Z6017,Z2369,Z2369⟩,⟨Z3178,(R Z7345 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u18 (R Z909 u2 2) 18),(R Z4353 u56 56),(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R u16 Z1609 16),Z5136,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u52 Z2544 52),Z6512,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3297,(R Z7696 u98 98),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u71 Z1194 71),Z4672,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z1941 101),Z5417,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2802,Z6774,Z2802,Z2802⟩⟩,⟨⟨(R u10 Z472 10),Z3835,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1383 91),(R Z4821 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2264 108),(R Z5749 u56 56),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2976 121),Z6980,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z706,Z4152,Z706,Z706⟩,⟨Z1526,Z4979,Z1526,Z1526⟩,⟨Z2390,(R Z6069 u104 104),Z2390,Z2390⟩,⟨Z3199,Z7369,Z3199,Z3199⟩⟩,⟨⟨(R u18 Z1000 18),Z4420,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R Z1653 u80 80),Z5177,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),(R Z6550 u98 98),(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,⟨Z3313,Z7724,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z184,Z3633,Z184,Z184⟩,⟨Z1233,(R Z4733 u8 8),Z1233,Z1233⟩,⟨(R (R Z2032 u38 38) u56 56),Z5467,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2843,Z6834,Z2843,Z2843⟩⟩,⟨⟨(R u91 Z557 91),Z3879,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2290 37),(R Z5785 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3052,(R Z7000 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u71 Z765 71),Z4220,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1542,Z5066,Z1542,Z1542⟩,⟨Z2427,Z6285,Z2427,Z2427⟩,⟨Z3232,(R Z7643 u98 98),Z3232,Z3232⟩⟩,⟨⟨(R u85 Z1073 85),Z4484,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z5264 u56 56),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u52 Z2650 52),Z6590,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3355,(R (R Z7747 u98 98) u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3449,Z7788,(R u65 Z19 65)⟩,⟨(R u85 Z1124 85),Z4564,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u52 Z1828 52),Z5367,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 Z2732 101),(R Z6626 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3716,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1253,(R Z4766 u8 8),Z1253,Z1253⟩,⟨(R u108 Z2144 108),Z5607,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2929 57),(R Z6861 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z660,(R Z4024 u8 8),Z660,Z660⟩,⟨(R u85 Z1481 85),(R Z4886 u8 8),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2351 u38 38),Z5954,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3143 121),Z7035,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4304,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1572 27),(R Z5098 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2464,Z6488,Z2464,Z2464⟩,⟨Z3271,Z7677,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,Z7834,(R u1 Z92 1)⟩,⟨(R u85 Z1175 85),Z4628,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1890 101),Z5398,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2781,(R Z6723 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u71 Z382 71),Z3795,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z4801 u8 8),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2252 108),Z5716,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2947 57),(R Z6924 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z681,Z4092,Z681,Z681⟩,⟨Z1510,Z4906,Z1510,Z1510⟩,⟨Z2374,Z6024,Z2374,Z2374⟩,⟨Z3182,(R Z7353 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u27 Z954 27),Z4364,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1621,Z5145,Z1621,Z1621⟩,⟨(R u18 Z2551 18),Z6522,(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3301,Z7702,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3599,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1212,Z4688,Z1212,Z1212⟩,⟨(R u37 Z1960 37),Z5437,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,(R Z6819 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3854,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u91 Z1388 91),(R Z4828 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2268 108),Z5769,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2980 121),(R Z6984 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4168,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1530,Z5000,Z1530,Z1530⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨Z3203,(R Z7375 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u52 Z1008 52),Z4436,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1657 u80 80),Z5181,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2597 52),(R Z6559 u98 98),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3317,Z7731,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z188,Z3641,Z188,Z188⟩,⟨Z1237,(R Z4744 u8 8),Z1237,Z1237⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5488,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2853,(R Z6839 u98 98),Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z3883,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u91 Z1422 91),(R Z4862 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2304 101),Z5805,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3091,Z7006,Z3091,Z3091⟩⟩,⟨⟨(R u16 Z778 16),Z4236,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1546,Z5077,Z1546,Z1546⟩,⟨Z2431,(R Z6454 u98 98),Z2431,Z2431⟩,⟨Z3240,(R Z7649 u98 98),Z3240,Z3240⟩⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z4500 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1786,Z5314,Z1786,Z1786⟩,⟨(R u52 Z2657 52),Z6600,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3373,(R Z7758 u98 98),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3471,Z7795,(R u65 Z25 65)⟩,⟨(R u85 Z1131 85),Z4580,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u52 Z1837 52),Z5371,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u101 Z2740 101),Z6656,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z298 u69 69),Z3742,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4778 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2181,Z5618,Z2181,Z2181⟩,⟨(R u121 Z2933 121),Z6872,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4035 u8 8) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1493 85),(R (R Z4890 u8 8) u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2356,Z5986,Z2356,Z2356⟩,⟨Z3158,Z7334,Z3158,Z3158⟩⟩,⟨⟨(R u18 Z894 18),Z4320,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u91 Z1586 91),Z5116,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2488,(R Z6494 u98 98),Z2488,Z2488⟩,⟨Z3280,Z7685,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3550,Z7846,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1180 71),Z4648,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z1895 101),Z5403,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2790,Z6729,Z2790,Z2790⟩⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨(R u27 Z1369 27),(R Z4805 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2256 108),(R Z5728 u56 56),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2951 57),Z6931,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4108 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1514,(R Z4917 u56 56),Z1514,Z1514⟩,⟨Z2378,Z6058,Z2378,Z2378⟩,⟨Z3188,(R Z7359 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u91 Z971 91),Z4384,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u16 Z1626 16),Z5151,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 (R u18 Z2556 18) 52),(R Z6534 u98 98),(R u52 (R u18 Z2556 18) 52),(R u52 (R u18 Z2556 18) 52)⟩,⟨Z3305,(R Z7707 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3604,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4704,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1972 37),Z5447,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2830 u56 56),Z6824,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3861,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),(R Z4840 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2273 108),(R Z5775 u56 56),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6990,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z724,Z4184,Z724,Z724⟩,⟨Z1534,Z5039,Z1534,Z1534⟩,⟨Z2406,Z6245,Z2406,Z2406⟩,⟨Z3207,Z7389,Z3207,Z3207⟩⟩,⟨⟨(R Z1036 u82 82),Z4452,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5198,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2632,(R Z6568 u98 98),Z2632,Z2632⟩,⟨Z3323,(R Z7736 u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z192,Z3661,Z192,Z192⟩,⟨Z1241,(R Z4749 u8 8),Z1241,Z1241⟩,⟨(R u121 Z2096 121),Z5507,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2857,(R Z6845 u98 98),Z2857,Z2857⟩⟩,⟨⟨Z618,(R Z3976 u8 8),Z618,Z618⟩,⟨(R u91 Z1426 91),(R Z4867 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2313 101),(R Z5847 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,(R Z7011 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z784 16),Z4252,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1550,Z5082,Z1550,Z1550⟩,⟨Z2435,Z6460,Z2435,Z2435⟩,⟨Z3247,Z7654,Z3247,Z3247⟩⟩,⟨⟨Z1095,Z4516,Z1095,Z1095⟩,⟨Z1799,Z5321,Z1799,Z1799⟩,⟨(R u52 Z2667 52),(R Z6608 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3380,(R Z7766 u98 98),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3488,(R Z7806 u104 104),(R u65 Z32 65)⟩,⟨Z1141,Z4596,Z1141,Z1141⟩,⟨(R u37 Z1879 37),Z5376,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,Z6672,Z2753,Z2753⟩⟩,⟨⟨(R u71 Z336 71),Z3747,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4788 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2197 108),Z5656,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2939 121),Z6877,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4048 u8 8),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1502,(R Z4895 u8 8),Z1502,Z1502⟩,⟨Z2362,Z5994,Z2362,Z2362⟩,⟨Z3172,Z7341,Z3172,Z3172⟩⟩,⟨⟨(R u18 (R Z904 u2 2) 18),Z4336,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨(R u91 Z1596 91),Z5124,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2523 121),(R Z6502 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3293,(R Z7691 u98 98),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3578,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z4659 u56 56),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u101 Z1901 101),Z5409,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,(R Z6769 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z417 1),Z3823,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1379 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2260 108),Z5737,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2956 57),(R Z6974 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u10 Z689 10),Z4128,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1518,(R Z4948 u56 56),Z1518,Z1518⟩,⟨Z2382,(R Z6063 u98 98),Z2382,Z2382⟩,⟨Z3195,Z7364,Z3195,Z3195⟩⟩,⟨⟨Z985,Z4404,Z985,Z985⟩,⟨Z1643,Z5159,Z1643,Z1643⟩,⟨(R u18 Z2561 18),(R (R Z6539 u98 98) u104 104),(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3309,Z7718,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z179,Z3616,Z179,Z179⟩,⟨Z1229,(R Z4720 u56 56),Z1229,Z1229⟩,⟨(R u101 Z1998 101),(R Z5460 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2838,(R Z6829 u98 98),Z2838,Z2838⟩⟩,⟨⟨(R u91 Z548 91),Z3873,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),(R Z4847 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2278 37),Z5780,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6995 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4200,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1538,(R Z5051 u56 56),Z1538,Z1538⟩,⟨Z2414,(R Z6261 u104 104),Z2414,Z2414⟩,⟨Z3211,(R Z7635 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z1040 u116 116),Z4468,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5215,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2644 u116 116),(R Z6572 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3345,(R (R Z7742 u98 98) u104 104),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z247,Z3690,Z247,Z247⟩,⟨Z1245,(R Z4756 u8 8),Z1245,Z1245⟩,⟨Z2112,Z5571,Z2112,Z2112⟩,⟨Z2894,Z6850,Z2894,Z2894⟩⟩,⟨⟨Z642,(R Z3992 u8 8),Z642,Z642⟩,⟨(R u91 Z1430 91),(R Z4874 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2322 101),(R Z5853 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3116 57),Z7022,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 Z793 16),Z4272,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1558 27),Z5086,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u16 Z2444 16),Z6469,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3260,Z7659,Z3260,Z3260⟩⟩,⟨⟨Z1109,Z4532,Z1109,Z1109⟩,⟨Z1815,Z5345,Z1815,Z1815⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6617 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3417,(R Z7771 u104 104),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39836 ok39836)
