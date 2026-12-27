import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s21004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971125838446656) (lf 57349) (lf 57349)) (node (lf 10920724719606218145800) (lf 107762474844186) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14027399367) (lf 16980517057)) (node (node (lf 9740205152083657170950) (lf 1080973869248675912) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62126769446959) (lf 7852433429) (lf 3375413)) (node (node (lf 7822230220957683957892) (lf 12617932860) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120639541) (lf 16040911075) (lf 3375481)) (node (node (lf 2080563215) (lf 7674512144379207122956) (lf 2080563215) (lf 2080563215)) (lf 12953575583) (lf 16175194289) (lf 1144021518340046878))) (node (node (node (lf 1335431) (lf 1135023667417153620) (lf 1335431) (lf 1335431)) (node (lf 1342130966160048162) (lf 107763951239216) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 1925325) (lf 3211529)) (node (node (lf 7527046286980775231620) (lf 792710503654096908) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 16174817457) (lf 14430052505) (lf 3195205)) (node (node (lf 1261021641035644936) (lf 13288529990) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105016045559963) (lf 16174882985) (lf 878287699444989976)) (node (node (lf 11208532131) (lf 8781587004781436207116) (lf 11208532131) (lf 11208532131)) (lf 1581247) (lf 8389566565) (lf 878304193461829676))) (node (node (node (lf 4630814725) (lf 126456924405862) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 130855172161606) (lf 103915460010125) (lf 103915460010125)) (lf 5436465167) (lf 3358995)) (node (node (lf 1450125) (lf 891794094777851924) (lf 1450125) (lf 1450125)) (lf 103916265447589) (lf 191323345518620) (lf 3260753)) (node (node (lf 17044376608787) (lf 8781289765007005958152) (lf 17044376608787) (lf 17044376608787)) (lf 68723570860061) (lf 62129856929895) (lf 1144021517937393688)) (node (node (lf 125906229436579) (lf 7231970431693979353102) (lf 125906229436579) (lf 125906229436579)) (lf 11953868501719538221060) (lf 2089207) (lf 95663954616366))) (node (node (node (lf 4764852231) (lf 774704905868115996) (lf 4764852231) (lf 4764852231)) (lf 61026049777679) (lf 1513271053890756686) (lf 3195173)) (node (node (lf 46732801122323) (lf 11006271524) (lf 46732801122323) (lf 46732801122323)) (lf 974871) (lf 55531981545509) (lf 3408231)) (node (node (lf 1946378253) (lf 103363220307976) (lf 1946378253) (lf 1946378253)) (lf 139100905971885) (lf 9372026984762366017742) (lf 107212853674012)) (node (node (lf 6912532487) (lf 90169885884436) (lf 6912532487) (lf 6912532487)) (lf 98531217821735768159698950) (lf 17114816731) (lf 878307492936286266)))) (node (node (node (node (lf 286727) (lf 963880284506996808) (lf 286727) (lf 286727)) (node (lf 12416524453) (lf 130852219371546) (lf 12416524453) (lf 12416524453)) (lf 14027399365) (lf 139654890127552)) (node (node (lf 13490135177) (lf 1135039055815114848) (lf 13490135177) (lf 13490135177)) (lf 62126769446953) (lf 16443416773) (lf 3408183)) (node (node (lf 2080579607) (lf 1112497972765573188) (lf 2080579607) (lf 2080579607)) (lf 3825541145) (lf 15503777959) (lf 3473785)) (node (node (lf 12819095707) (lf 7674539165976971395084) (lf 12819095707) (lf 12819095707)) (lf 17114325179) (lf 111830139851395718072385586) (lf 878304193193394216))) (node (node (node (lf 1597603) (lf 1144031966183538774) (lf 1597603) (lf 1597603)) (node (lf 3288703013) (lf 114361021104176) (lf 3288703013) (lf 3288703013)) (lf 1925327) (lf 3178765)) (node (node (lf 1216014783430770703) (lf 882782500765073420) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 483379) (lf 14363033752) (lf 3162439)) (node (node (lf 1261038683667202056) (lf 13959618640) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 9224227824150620029082) (lf 126459139653800) (lf 878300893584719896)) (node (node (lf 55528894275619) (lf 6493920524759159963662) (lf 55528894275619) (lf 55528894275619)) (lf 1581245) (lf 7852433461) (lf 107213927219244))) (node (node (node (lf 13221568645) (lf 1135039060579942512) (lf 13221568645) (lf 13221568645)) (lf 103365704188044) (lf 909391) (lf 3227925)) (node (node (lf 1712305) (lf 9933086740) (lf 1712305) (lf 1712305)) (lf 134702859460757) (lf 8523620383) (lf 3178845)) (node (node (lf 1270046982634954770) (lf 6936642379230459625480) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 68723839311917) (lf 62129856897071) (lf 878297595318222876)) (node (node (lf 125906229502117) (lf 108861181181966) (lf 125906229502117) (lf 125906229502117)) (lf 8412670172896167502018) (lf 1693419988264583224) (lf 107214061633582))) (node (node (node (lf 13355786375) (lf 1080949679992864796) (lf 13355786375) (lf 13355786375)) (lf 855780697969049742) (lf 5839167571) (lf 3375401)) (node (node (lf 46732801187861) (lf 882802288551682096) (lf 46732801187861) (lf 46732801187861)) (lf 1515687) (lf 15369789637) (lf 3211631)) (node (node (lf 4093878293) (lf 8781541966586139164680) (lf 4093878293) (lf 4093878293)) (lf 9298010295745849426076) (lf 9372026984762097385646) (lf 878297595452440606)) (node (node (lf 11745419399) (lf 103364025614356) (lf 11745419399) (lf 11745419399)) (lf 8486466154191170060422) (lf 16980598973) (lf 107214866743354)))) (node (node (node (node (lf 9518817198302440767492) (lf 1035937878545055816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6789194545579406164104) (lf 7674728330355460833316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13490495625) (lf 3195139)) (node (node (lf 1171595) (lf 891787497708085256) (lf 1171595) (lf 1171595)) (lf 11216124835161333661736) (lf 1098995421161226388) (lf 3350935)) (node (node (lf 14429659287) (lf 13154803780) (lf 14429659287) (lf 14429659287)) (lf 12416622761) (lf 16175128805) (lf 3219847)) (node (node (lf 1286297) (lf 7231916387398939181068) (lf 1286297) (lf 1286297)) (lf 1581121) (lf 2056419) (lf 1026927928699289640))) (node (node (node (lf 1409359877) (lf 13087211616) (lf 1409359877) (lf 1409359877)) (node (lf 3020201997) (lf 108864268189756) (lf 3020201997) (lf 3020201997)) (lf 8634058124478226382986) (lf 3293453)) (node (node (lf 11879440525) (lf 12013633548) (lf 11879440525) (lf 11879440525)) (lf 1532083) (lf 14698569883) (lf 3375433)) (node (node (lf 10268876937) (lf 15972884590) (lf 10268876937) (lf 10268876937)) (lf 35738222026805) (lf 7449960547) (lf 954870333587488792)) (node (node (lf 55528894341157) (lf 84671925010446) (lf 55528894341157) (lf 55528894341157)) (lf 565315) (lf 16443547861) (lf 107213927415852))) (node (node (node (lf 11074183301) (lf 6346382606463792283672) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 16040730831) (lf 3424537)) (node (node (lf 5570207763) (lf 891797393312735258) (lf 5570207763) (lf 5570207763)) (lf 9002857885867424759956) (lf 1576329145255313438) (lf 3162463)) (node (node (lf 8043618172539944263818) (lf 84671522357256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 106115557187741) (lf 69826438291503) (lf 900805696709787676)) (node (node (lf 8412490009117514285188) (lf 6493947549655459119124) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670172895966150788) (lf 8389615723) (lf 900827139937992756))) (node (node (node (lf 13355901063) (lf 8855211866882985787432) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 14698586323) (lf 3522857)) (node (node (lf 99516339658901) (lf 11811577904) (lf 99516339658901) (lf 99516339658901)) (lf 1466519) (lf 16443547813) (lf 3441009)) (node (node (lf 12684861595) (lf 6493893502061884063756) (lf 12684861595) (lf 12684861595)) (lf 8523358271) (lf 202317723713616) (lf 900827138461597726)) (node (node (lf 22542605918217) (lf 130851816718356) (lf 22542605918217) (lf 22542605918217)) (lf 40136939708425) (lf 14093884496544902529086) (lf 107214866939962)))) (node (node (node (node (lf 1335429) (lf 1144024269602144328) (lf 1335429) (lf 1335429)) (node (lf 7181017123) (lf 108862657576996) (lf 7181017123) (lf 7181017123)) (lf 181426532761666) (lf 3514795)) (node (node (lf 147337511018500) (lf 9127223304) (lf 147337511018500) (lf 147337511018500)) (lf 11879686313) (lf 14430036119) (lf 3473729)) (node (node (lf 7895918115861830975622) (lf 936857579513495603) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 864792845361676440) (lf 15503794345) (lf 3359103)) (node (node (lf 1335331) (lf 103363488743436) (lf 1335331) (lf 1335331)) (lf 1441187619047669808) (lf 8389599349) (lf 1135014319756378152))) (node (node (node (lf 2483134469) (lf 1080989267981631588) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350157) (lf 114362363281476) (lf 33538393350157) (lf 33538393350157)) (lf 114362968211596) (lf 3244303)) (node (node (lf 14026924169) (lf 12013649934) (lf 14026924169) (lf 14026924169)) (lf 33538661720085) (lf 8389402653) (lf 3342667)) (node (node (lf 10268876937) (lf 5460875831733246869512) (lf 10268876937) (lf 10268876937)) (lf 33539064504365) (lf 1007723) (lf 1035935126880305176)) (node (node (lf 88255274414891845003001860) (lf 90169483231246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1728707) (lf 991351) (lf 878304193596047406))) (node (node (node (lf 1006706695) (lf 1080947480969609240) (lf 1006706695) (lf 1006706695)) (lf 61026184060943) (lf 1712209) (lf 3162395)) (node (node (lf 1220629) (lf 882795691481915428) (lf 1220629) (lf 1220629)) (lf 466983) (lf 7181492323) (lf 3391845)) (node (node (lf 15944730714125) (lf 7231916385199915925512) (lf 15944730714125) (lf 15944730714125)) (lf 106115557138589) (lf 132507192090855) (lf 85768349966364)) (node (node (lf 1368103) (lf 8781343814799604269076) (lf 1368103) (lf 1368103)) (lf 56629748359175) (lf 16980599019) (lf 1035935128759353396))) (node (node (node (lf 40134926082057) (lf 900815589428756526) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622125) (lf 5704933445) (lf 3326251)) (node (node (lf 6641530511650192507012) (lf 882808885621522483) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 2023575) (lf 1892455) (lf 3391859)) (node (node (lf 12684861589) (lf 8781289767206029213708) (lf 12684861589) (lf 12684861589)) (lf 4228243487) (lf 1974511) (lf 1026927928028200990)) (node (node (lf 31338833158153) (lf 7231916395095520575514) (lf 31338833158153) (lf 31338833158153)) (lf 13490512069) (lf 1148555360443678910) (lf 954870336271843392))))) (node (node (node (node (node (lf 155653) (lf 107215269593152) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 108861986488346) (lf 11879653543) (lf 11879653543)) (lf 1646791) (lf 17047716080)) (node (node (lf 9740205152083657170948) (lf 109959216627784) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 35737416605737) (lf 14295916741) (lf 3391797)) (node (node (lf 7822230220957885309060) (lf 12617441340) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4362543145) (lf 15504007367) (lf 3408249)) (node (node (lf 4228112399) (lf 81373255860236) (lf 4228112399) (lf 4228112399)) (lf 17114341567) (lf 1974481) (lf 878296496611885096))) (node (node (node (lf 1597575) (lf 117660831187030) (lf 1597575) (lf 1597575)) (node (lf 1342130966965370924) (lf 8781532981377116962864) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1679499) (lf 3227913)) (node (node (lf 1171471) (lf 792710508217499660) (lf 1171471) (lf 1171471)) (lf 8855301943827497320616) (lf 14295834777) (lf 3227973)) (node (node (lf 1261038683667218452) (lf 16577511494) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 138001394393243) (lf 131956832239816) (lf 878288798956634136)) (node (node (lf 15235063971) (lf 130851279847436) (lf 15235063971) (lf 15235063971)) (lf 12953559225) (lf 8389566517) (lf 878307491996762156))) (node (node (node (lf 9463472261) (lf 1135033563021803622) (lf 9463472261) (lf 9463472261)) (node (lf 103365905588388) (lf 130855843250256) (lf 103365905588388) (lf 103365905588388)) (lf 647239) (lf 3391763)) (node (node (lf 1712269) (lf 936830091722645524) (lf 1712269) (lf 1712269)) (lf 103916265447573) (lf 191323345420316) (lf 3293521)) (node (node (lf 32437673631771) (lf 5682263782215928414216) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977645) (lf 69826572574827) (lf 878288799225069596)) (node (node (lf 99517413531813) (lf 103363622961166) (lf 99517413531813) (lf 99517413531813)) (lf 11953940559313576148996) (lf 2023655) (lf 107214061436974))) (node (node (node (lf 9597689991) (lf 810733701276532764) (lf 9597689991) (lf 9597689991)) (lf 61027123585039) (lf 16174948557) (lf 3227941)) (node (node (lf 29139004497941) (lf 12013830180) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730989123072213014) (lf 1603345245797105732) (lf 3424615)) (node (node (lf 4093878299) (lf 7674728314962298044424) (lf 4093878299) (lf 4093878299)) (lf 139100905971869) (lf 9372026984762366017710) (lf 1135014318951071772)) (node (node (lf 11745435815) (lf 7305703368091958116372) (lf 11745435815) (lf 11745435815)) (lf 8486466157489772093634) (lf 17114816699) (lf 900827140340645946)))) (node (node (node (node (lf 548871) (lf 109957605818435) (lf 548871) (lf 548871)) (node (lf 11342749833) (lf 7231916400593078714404) (lf 11342749833) (lf 11342749833)) (lf 14027399365) (lf 17047617728)) (node (node (lf 13490266249) (lf 135803645329459) (lf 13490266249) (lf 13490266249)) (lf 11215908654132681343016) (lf 14295802005) (lf 3473719)) (node (node (lf 5838675991) (lf 936856486645727300) (lf 5838675991) (lf 5838675991)) (lf 8120639529) (lf 131407143526599) (lf 3506553)) (node (node (lf 1302685) (lf 84671790792716) (lf 1302685) (lf 1302685)) (lf 12819226783) (lf 2023669) (lf 878307491728326696))) (node (node (node (lf 7158066364012550996100) (lf 125357412614240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094042157) (lf 130853695766576) (lf 4094042157) (lf 4094042157)) (lf 1695883) (lf 3195149)) (node (node (lf 11745353871) (lf 891789696731340812) (lf 11745353871) (lf 11745353871)) (lf 417827) (lf 117661972889752) (lf 3211591)) (node (node (lf 10268893333) (lf 16577593424) (lf 10268893333) (lf 10268893333)) (lf 1126003273486450842) (lf 131956832010408) (lf 878304192119652376)) (node (node (lf 29140078370853) (lf 7231790287708884205582) (lf 29140078370853) (lf 29140078370853)) (lf 1581241) (lf 16980549861) (lf 1026927928967725100))) (node (node (node (lf 10000375941) (lf 138551552344184) (lf 10000375941) (lf 10000375941)) (lf 846773498580074636) (lf 647183) (lf 3277077)) (node (node (lf 936845489046913160) (lf 16577101844) (lf 936845489046913160) (lf 936845489046913160)) (lf 134702322458773) (lf 8523538463) (lf 3195229)) (node (node (lf 102815008792731) (lf 81372987424776) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311901) (lf 69826572574767) (lf 878300893853155356)) (node (node (lf 125906229436549) (lf 114358739402766) (lf 125906229436549) (lf 125906229436549)) (lf 7822338331541218279556) (lf 206716307161144) (lf 1135014320159031342))) (node (node (node (lf 10134610055) (lf 6346436652957855711262) (lf 10134610055) (lf 10134610055)) (lf 1071961176731410598) (lf 5704933395) (lf 3408169)) (node (node (lf 83418980840616371656237074) (lf 882802291974373424) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 1515671) (lf 15369789605) (lf 3285391)) (node (node (lf 4093878285) (lf 114358336749576) (lf 4093878285) (lf 4093878285)) (lf 4362592315) (lf 9372022478413690945710) (lf 878300893987373086)) (node (node (lf 15503581351) (lf 107762072190996) (lf 15503581351) (lf 15503581351)) (lf 8486466157489704943750) (lf 16980549821) (lf 1026927929907249210)))) (node (node (node (node (lf 1106053) (lf 1080973874818842696) (lf 1106053) (lf 1106053)) (node (lf 3154485283) (lf 107763145932836) (lf 3154485283) (lf 3154485283)) (lf 1712329) (lf 3227907)) (node (node (lf 1269899) (lf 891811141637423112) (lf 1269899) (lf 1269899)) (lf 11879702697) (lf 1761367) (lf 3375425)) (node (node (lf 14429642899) (lf 13154312260) (lf 14429642899) (lf 14429642899)) (lf 12416622745) (lf 15504023753) (lf 3391869)) (node (node (lf 1581213) (lf 7305703363693911605260) (lf 1581213) (lf 1581213)) (lf 11806208975238779568176) (lf 2056403) (lf 1035935127954047016))) (node (node (node (lf 2483101701) (lf 138551552344160) (lf 2483101701) (lf 2483101701)) (node (lf 4094009357) (lf 114361826410556) (lf 4094009357) (lf 4094009357)) (lf 14027432133) (lf 3326221)) (node (node (lf 14026924173) (lf 9396215820) (lf 14026924173) (lf 14026924173)) (lf 1466531) (lf 16846119067) (lf 3162443)) (node (node (lf 12416393365) (lf 16577839214) (lf 12416393365) (lf 12416393365)) (lf 35738222026797) (lf 8255299691) (lf 963877532842246168)) (node (node (lf 88253503491431971867082756) (lf 6936714440123032567822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 581699) (lf 16443547829) (lf 1135014320024813612))) (node (node (node (lf 13221666949) (lf 774702705234247704) (lf 13221666949) (lf 13221666949)) (lf 3288719375) (lf 16040714439) (lf 3473689)) (node (node (lf 82814444134824463330082835) (lf 936833390257528858) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9002839869819446395028) (lf 794705) (lf 3211615)) (node (node (lf 8043618171440365453450) (lf 7231862342004387381256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 103916399665309) (lf 61029808201775) (lf 900827138327379996)) (node (node (lf 8412526037914533249156) (lf 6936669407425293664276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1630279) (lf 8389615675) (lf 954870335466537012))) (node (node (node (lf 13356032135) (lf 9371720700947792756776) (lf 13356032135) (lf 13356032135)) (lf 1071961176664227982) (lf 14698602707) (lf 3162411)) (node (node (lf 117108525703317) (lf 12013928496) (lf 117108525703317) (lf 117108525703317)) (lf 1564839) (lf 15369543845) (lf 3457393)) (node (node (lf 86322065875085) (lf 7305550241306580729868) (lf 86322065875085) (lf 86322065875085)) (lf 4228341807) (lf 202317723713584) (lf 954870333990141982)) (node (node (lf 26940786663433) (lf 6936714446720102334490) (lf 26940786663433) (lf 26940786663433)) (lf 44535120453641) (lf 17114816751) (lf 1135014320964337722)))) (node (node (node (node (lf 1597573) (lf 116561319559252) (lf 1597573) (lf 1597573)) (node (lf 7181033507) (lf 114360215797796) (lf 7181033507) (lf 7181033507)) (lf 1695949) (lf 3547567)) (node (node (lf 147337511141389) (lf 12013600776) (lf 147337511141389) (lf 147337511141389)) (lf 12953460909) (lf 1108003719927611542) (lf 3522881)) (node (node (lf 1253401) (lf 936857586157355078) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 16175112393) (lf 3383707)) (node (node (lf 303139) (lf 107761535320076) (lf 303139) (lf 303139)) (lf 1441187618913452080) (lf 8121131109) (lf 1144021519011135528))) (node (node (node (lf 4630618117) (lf 125357412778084) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 130855037943876) (lf 33538124849165) (lf 33538124849165)) (lf 5436465223) (lf 3260687)) (node (node (lf 1450127) (lf 9530433550) (lf 1450127) (lf 1450127)) (lf 93091568025198314593337380) (lf 8389304349) (lf 3178833)) (node (node (lf 1253513) (lf 6051171642093026263048) (lf 1253513) (lf 1253513)) (lf 68723570860085) (lf 16040943843) (lf 1080971123154092056)) (node (node (lf 88255274414894044026257412) (lf 7674638246268285353998) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1859779) (lf 1040503) (lf 878307492130979886))) (node (node (node (lf 1543577607) (lf 6346436651858344083484) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 62128917192777) (lf 3195163)) (node (node (lf 29138736029715) (lf 882795694904606756) (lf 29138736029715) (lf 29138736029715)) (lf 466967) (lf 15504023779) (lf 3457381)) (node (node (lf 33537051025429) (lf 7674638242969750470664) (lf 33537051025429) (lf 33537051025429)) (lf 139101174472885) (lf 132507192058031) (lf 107212853477404)) (node (node (lf 3154452519) (lf 6936714443421567451156) (lf 3154452519) (lf 3154452519)) (lf 98531217821735768226848834) (lf 16980599003) (lf 1080971125033140276))) (node (node (node (lf 9740061028098481635332) (lf 1080959575597514798) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 62125695688749) (lf 5704933397) (lf 3178801)) (node (node (lf 7822122132367603810436) (lf 882808889044140092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9076653869361316282518) (lf 13208400242012121219142) (lf 3424627)) (node (node (lf 12684861581) (lf 5682263784414951669772) (lf 12684861581) (lf 12684861581)) (lf 8523341871) (lf 16175194321) (lf 1080971123556745246)) (node (node (lf 31339370061833) (lf 96767358402586) (lf 31339370061833) (lf 31339370061833)) (lf 13490512069) (lf 17114833137) (lf 107215269396544))))) (node (node (node (node (node (lf 286725) (lf 1135014321366990912) (lf 286725) (lf 286725)) (node (lf 11342766217) (lf 114359544709146) (lf 11342766217) (lf 11342766217)) (lf 13490512009) (lf 139654890127552)) (node (node (lf 13490004103) (lf 1080980466318442580) (lf 13490004103) (lf 13490004103)) (lf 62125695672361) (lf 14295916693) (lf 3424565)) (node (node (lf 1237015) (lf 16577429564) (lf 1237015) (lf 1237015)) (lf 4362543129) (lf 16040911047) (lf 3424633)) (node (node (lf 10671579287) (lf 6493947545257412608012) (lf 10671579287) (lf 10671579287)) (lf 12819325103) (lf 1974449) (lf 878297596123529256))) (node (node (node (lf 1335443) (lf 1026938375871692886) (lf 1335443) (lf 1335443)) (node (lf 1342130966965354530) (lf 7674737344151785357360) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1695939) (lf 3293449)) (node (node (lf 1216014782356905990) (lf 1112485874379390988) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 1466419) (lf 14363033800) (lf 3260741)) (node (node (lf 10330428896601853558792) (lf 13959299123) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 855787295844221082) (lf 131956832239784) (lf 878296495538143256)) (node (node (lf 1351717) (lf 5682263785514463297550) (lf 1351717) (lf 1351717)) (lf 12953559217) (lf 7852564565) (lf 954870334929666092))) (node (node (node (lf 10000343173) (lf 131950724448368) (lf 10000343173) (lf 10000343173)) (lf 96768634421388) (lf 7449731143) (lf 3424531)) (node (node (lf 1450121) (lf 9932529684) (lf 1450121) (lf 1450121)) (lf 101716973625493) (lf 8523620439) (lf 3342673)) (node (node (lf 1270031589472165906) (lf 6051198663690790535176) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 35738221977629) (lf 62129856929839) (lf 878294296783290396)) (node (node (lf 125905692598437) (lf 7305793436785970806798) (lf 125905692598437) (lf 125905692598437)) (lf 11953940565910645915652) (lf 2023639) (lf 1026927929101942830))) (node (node (node (lf 10134560903) (lf 864776896805077020) (lf 10134560903) (lf 10134560903)) (lf 131404458762415) (lf 16174948553) (lf 3260709)) (node (node (lf 46731190542357) (lf 11006828580) (lf 46731190542357) (lf 46731190542357)) (lf 1515699) (lf 1603345245797105700) (lf 3457383)) (node (node (lf 33537050976269) (lf 107761266884616) (lf 33537050976269) (lf 33537050976269)) (lf 139100905906333) (lf 8855513644349823500462) (lf 1144021518205829148)) (node (node (lf 15503532199) (lf 7674638249566820237332) (lf 15503532199) (lf 15503532199)) (lf 7896134315035445444742) (lf 2072701) (lf 954870335869190202)))) (node (node (node (node (lf 286739) (lf 109964249792584) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 96768029491236) (lf 12416589993) (lf 12416589993)) (lf 1646789) (lf 16913400000)) (node (node (lf 7379454317793297612932) (lf 882803942382665736) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11216124826914795126824) (lf 16443416725) (lf 3522871)) (node (node (lf 2080563219) (lf 1112503470323793988) (lf 2080563219) (lf 2080563219)) (lf 8120639513) (lf 131407143297191) (lf 3539321)) (node (node (lf 1302681) (lf 6493992581253686394892) (lf 1302681) (lf 1302681)) (lf 17114325167) (lf 2056437) (lf 954870334661230632))) (node (node (node (lf 1089541) (lf 126456924258400) (lf 1089541) (lf 1089541)) (node (lf 3288702989) (lf 107764756545596) (lf 3288702989) (lf 3288702989)) (lf 1794243) (lf 3244301)) (node (node (lf 7600842271574514024582) (lf 891789700019830796) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 417811) (lf 14362935448) (lf 3227975)) (node (node (lf 1253527) (lf 15972810803) (lf 1253527) (lf 1253527)) (lf 1126004372998078618) (lf 131956697792680) (lf 878307490654584856)) (node (node (lf 55528357437477) (lf 81373390077966) (lf 55528357437477) (lf 55528357437477)) (lf 1581233) (lf 16980549845) (lf 1035935128222482476))) (node (node (node (lf 11074117765) (lf 139651063988344) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 7449731087) (lf 3375385)) (node (node (lf 1204243) (lf 738675004706947098) (lf 1204243) (lf 1204243)) (lf 6936804533563976614036) (lf 1576329145255379022) (lf 3277149)) (node (node (lf 6862900449933387776138) (lf 6493947543058389352456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723570810925) (lf 61030076833839) (lf 878304192388087836)) (node (node (lf 6641602578041397330052) (lf 8781587005880947834894) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412634141899923931268) (lf 2056315) (lf 878304193998700596))) (node (node (node (lf 11208351879) (lf 1080950779504492574) (lf 11208351879) (lf 11208351879)) (lf 1071953480082833550) (lf 12470386349580669698066) (lf 3424553)) (node (node (lf 83418980840616371454885892) (lf 891809487940640816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1564851) (lf 125909316706469) (lf 3309935)) (node (node (lf 10537361557) (lf 8781587002582412951560) (lf 10537361557) (lf 10537361557)) (lf 4362592303) (lf 1974385) (lf 878304192522305566)) (node (node (lf 1384489) (lf 108861583835156) (lf 1384489) (lf 1384489)) (lf 1646665) (lf 139105000128700) (lf 1035935129162006586)))) (node (node (node (node (lf 1138821) (lf 109964249989192) (lf 1138821) (lf 1138821)) (node (lf 3959808045) (lf 8781532974780047196196) (lf 3959808045) (lf 3959808045)) (lf 1646729) (lf 3318163)) (node (node (lf 1155085) (lf 936823494652878856) (lf 1155085) (lf 1155085)) (lf 12953460911) (lf 5839151175) (lf 3408193)) (node (node (lf 14429708439) (lf 16577495108) (lf 14429708439) (lf 14429708439)) (lf 12953526441) (lf 15504023721) (lf 3416479)) (node (node (lf 1581209) (lf 7674638245168773726220) (lf 1581209) (lf 1581209)) (lf 1441187619047702584) (lf 9224480056518695862450) (lf 1080971124227833896))) (node (node (node (lf 4630585349) (lf 139651063988320) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350181) (lf 130854501072956) (lf 33538393350181) (lf 33538393350181)) (lf 14027432077) (lf 3162383)) (node (node (lf 1171593) (lf 16577036300) (lf 1171593) (lf 1171593)) (lf 1466515) (lf 8389402709) (lf 3195211)) (node (node (lf 1253525) (lf 6493884492663606050824) (lf 1253525) (lf 1253525)) (lf 35738222026781) (lf 909419) (lf 107212585041944)) (node (node (lf 88255274414894044227608610) (lf 7231862345302922264590) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1614019) (lf 16443416757) (lf 1144021519279570988))) (node (node (node (lf 13221798021) (lf 8855211858086892765208) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 13893165199) (lf 3490073)) (node (node (lf 10403094675) (lf 12013748250) (lf 10403094675) (lf 10403094675)) (lf 9002857884217955877012) (lf 6913040483) (lf 3318163)) (node (node (lf 8043618172539877081226) (lf 7674584199774221926408) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 103916399599773) (lf 110620845065368920025317422) (lf 954870333855924252)) (node (node (lf 8412526040113556504708) (lf 7674539170375017906196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56630151028807) (lf 8255266875) (lf 107214464090164))) (node (node (node (lf 7305658333200028598407) (lf 810742497369554988) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 14430134419) (lf 3195179)) (node (node (lf 117110136316053) (lf 11812134960) (lf 117110136316053) (lf 117110136316053)) (lf 1564823) (lf 134705543946405) (lf 3482023)) (node (node (lf 103914386186389) (lf 7674485122781442850828) (lf 103914386186389) (lf 103914386186389)) (lf 4228341791) (lf 1657386792661942320) (lf 963877533244899358)) (node (node (lf 31339370061861) (lf 7674584209669826576410) (lf 31339370061861) (lf 31339370061861)) (lf 44535120437257) (lf 17114816703) (lf 1144021520219095098)))) (node (node (node (node (lf 1138823) (lf 1080980471888609364) (lf 1138823) (lf 1138823)) (node (lf 7181131811) (lf 130852890460196) (lf 7181131811) (lf 7181131811)) (lf 1679555) (lf 3383707)) (node (node (lf 1206988891270258692) (lf 9127780360) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 12953460905) (lf 14430150857) (lf 3547567)) (node (node (lf 13745439023113) (lf 13288128563) (lf 13745439023113) (lf 13745439023113)) (lf 4094124059) (lf 16175112361) (lf 3441023)) (node (node (lf 319523) (lf 108861046964236) (lf 319523) (lf 319523)) (lf 12953575613) (lf 8121131093) (lf 878297596391964716))) (node (node (node (lf 2483200005) (lf 1135032463510175844) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 114362497499206) (lf 103915728511141) (lf 103915728511141)) (lf 663631) (lf 3293455)) (node (node (lf 1712271) (lf 738671706172063764) (lf 1712271) (lf 1712271)) (lf 93091568025198314593337364) (lf 191323345518676) (lf 3211601)) (node (node (lf 1515673) (lf 7231763262812585050120) (lf 1515673) (lf 1515673)) (lf 33539064438813) (lf 16846282987) (lf 107212585238552)) (node (node (lf 88255274414894044227608580) (lf 96766553096206) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1613893) (lf 974951) (lf 900827139535339566))) (node (node (node (lf 4764803079) (lf 6420241642551826022428) (lf 4764803079) (lf 4764803079)) (lf 4228243471) (lf 1513262256791076936) (lf 3277083)) (node (node (lf 46730922074131) (lf 891802890870874148) (lf 46730922074131) (lf 46730922074131)) (lf 417815) (lf 8634112179769926238370) (lf 3539301)) (node (node (lf 1946378261) (lf 96766150443016) (lf 1946378261) (lf 1946378261)) (lf 139101174472877) (lf 140203907735727) (lf 1026927927893983260)) (node (node (lf 6912548903) (lf 7305649324896429572116) (lf 6912548903) (lf 6912548903)) (lf 98530627489893313900199942) (lf 16980598971) (lf 107214464286772))) (node (node (node (lf 9740205143286557491204) (lf 1080962874132398132) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 35737416622121) (lf 7852433477) (lf 3211569)) (node (node (lf 7822230220957885309074) (lf 936852081955274803) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362543157) (lf 13208400242012121219110) (lf 3473779)) (node (node (lf 1302559) (lf 6493920523659648335884) (lf 1302559) (lf 1302559)) (lf 12953575611) (lf 16175194289) (lf 107212987891742)) (node (node (lf 10920724719606218145828) (lf 103364428267546) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 110514274869385) (lf 17114833089) (lf 1026927930309902400))))) (node (node (node (node (node (lf 155655) (lf 1144021520621748288) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 8781587012478017601562) (lf 11879653541) (lf 11879653541)) (lf 13490512009) (lf 17047716032)) (node (node (lf 11342651529) (lf 131949449314400) (lf 11342651529) (lf 11342651529)) (lf 62126769446957) (lf 117112149942421) (lf 3359031)) (node (node (lf 1677910035) (lf 891820490371940420) (lf 1677910035) (lf 1677910035)) (lf 8120705081) (lf 16040911015) (lf 3449251)) (node (node (lf 10671579279) (lf 6936669403027247153164) (lf 10671579279) (lf 10671579279)) (lf 12819325087) (lf 1007715) (lf 878300894658461736))) (node (node (node (lf 1597587) (lf 1135024766928781398) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 108863462883376) (lf 1417261) (lf 1417261)) (lf 1794255) (lf 3326217)) (node (node (lf 1216014783430647814) (lf 882782497342382092) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 434227) (lf 117661972889752) (lf 3342661)) (node (node (lf 1261038683667218440) (lf 13960110160) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 1126004373065261234) (lf 1080990369708572840) (lf 878297595049787416)) (node (node (lf 55528088969251) (lf 6051198666989325418510) (lf 55528088969251) (lf 55528088969251)) (lf 12953559217) (lf 7852564533) (lf 963877534184423468))) (node (node (node (lf 11074084997) (lf 131954482544752) (lf 11074084997) (lf 11074084997)) (lf 103365905588364) (lf 5302181903) (lf 3195157)) (node (node (lf 1712265) (lf 12013699092) (lf 1712265) (lf 1712265)) (lf 103915996881045) (lf 6510272543) (lf 3342675)) (node (node (lf 1270046982769180699) (lf 6493920521460625080328) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 68723839311925) (lf 69826572574823) (lf 878296495806578716)) (node (node (lf 125906229469349) (lf 107761669537806) (lf 125906229469349) (lf 125906229469349)) (lf 125908377182341) (lf 206716307161204) (lf 1080971124630487086))) (node (node (node (lf 11208302727) (lf 8855301932278463594524) (lf 11208302727) (lf 11208302727)) (lf 131403519221903) (lf 1080978823360118984) (lf 3309861)) (node (node (lf 46732801155093) (lf 16577232932) (lf 46732801155093) (lf 46732801155093)) (lf 1564857) (lf 1603345245796859940) (lf 3539303)) (node (node (lf 1946329101) (lf 108860778528776) (lf 1946329101) (lf 1946329101)) (lf 9298023808194401697948) (lf 9372026984762365821102) (lf 878296495940796446)) (node (node (lf 11745419427) (lf 96766955749396) (lf 11745419427) (lf 11745419427)) (lf 8486430125394151096454) (lf 1711436586065756220) (lf 963877535123947578)))) (node (node (node (node (lf 548899) (lf 1026930679290298440) (lf 548899) (lf 548899)) (node (lf 12416524425) (lf 103365099356196) (lf 12416524425) (lf 12416524425)) (lf 13490495625) (lf 3162371)) (node (node (lf 1155211) (lf 1112496869227397128) (lf 1155211) (lf 1155211)) (lf 11216124835161333678120) (lf 134704470204565) (lf 3359035)) (node (node (lf 5838725143) (lf 13153894451) (lf 5838725143) (lf 5838725143)) (lf 12953526453) (lf 9076870067985174806694) (lf 3187075)) (node (node (lf 1581215) (lf 90169349013516) (lf 1581215) (lf 1581215)) (lf 17114325151) (lf 2007219) (lf 107213658783784))) (node (node (node (lf 872488965) (lf 131954482479200) (lf 872488965) (lf 872488965)) (node (lf 4094009381) (lf 8781532987974186729532) (lf 4094009381) (lf 4094009381)) (lf 1925315) (lf 3260685)) (node (node (lf 1171597) (lf 9395658764) (lf 1171597) (lf 1171597)) (lf 1482931) (lf 14228717720) (lf 3342663)) (node (node (lf 10268893321) (lf 15973376110) (lf 10268893321) (lf 10268893321)) (lf 1548349) (lf 1925227) (lf 900827138058944536)) (node (node (lf 55528894308389) (lf 7231817309306648477710) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 16980549813) (lf 1080971124496269356))) (node (node (node (lf 13221601413) (lf 1144052856904466556) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 14027448519) (lf 3408153)) (node (node (lf 1812111379) (lf 792718200235491354) (lf 1812111379) (lf 1812111379)) (lf 9002857885867424759972) (lf 1576312651909808158) (lf 3342685)) (node (node (lf 8043492070650799079562) (lf 7231817306008113594376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 68723570810909) (lf 69826438324271) (lf 878307490923020316)) (node (node (lf 8412526040113757855906) (lf 130851414065166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8412670170696942895236) (lf 8523849851) (lf 878307492533633076))) (node (node (node (lf 13355835527) (lf 774711501327269928) (lf 13355835527) (lf 13355835527)) (lf 1071961176731410574) (lf 14430150867) (lf 3457321)) (node (node (lf 83418980840616371656237060) (lf 936845484885434416) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1466535) (lf 16443547845) (lf 3342703)) (node (node (lf 10537361549) (lf 130851011411976) (lf 10537361549) (lf 10537361549)) (lf 4362592287) (lf 62129856716849) (lf 878307491057238046)) (node (node (lf 26940786663461) (lf 114359142055956) (lf 26940786663461) (lf 26940786663461)) (lf 44535120453701) (lf 2089087) (lf 1080971125435793466)))) (node (node (node (node (lf 1204357) (lf 1135017070347386952) (lf 1204357) (lf 1204357)) (node (lf 7181033517) (lf 7674737337554715590692) (lf 7181033517) (lf 7181033517)) (lf 876623) (lf 3326211)) (node (node (lf 147336437276676) (lf 936847137911209992) (lf 147336437276676) (lf 147336437276676)) (lf 16174686383) (lf 14430134471) (lf 3440961)) (node (node (lf 14429642887) (lf 1112519962998456388) (lf 14429642887) (lf 14429642887)) (lf 12416524441) (lf 16175128745) (lf 3539325)) (node (node (lf 105563720745112) (lf 96766418878476) (lf 105563720745112) (lf 105563720745112)) (lf 1441187619047702576) (lf 2007157) (lf 107213658980392))) (node (node (node (lf 1409392645) (lf 1035953271707844708) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 108864805060676) (lf 26941055082509) (lf 26941055082509)) (lf 13758931085) (lf 3211535)) (node (node (lf 11879440521) (lf 936847138313863182) (lf 11879440521) (lf 11879440521)) (lf 1482805) (lf 6510256157) (lf 3244363)) (node (node (lf 101715094446217) (lf 76974940848136) (lf 101715094446217) (lf 101715094446217)) (lf 68723839311931) (lf 876643) (lf 1026927927625547800)) (node (node (lf 88255274378863047984037892) (lf 7674584203072756809742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630403) (lf 1135041811574325428) (lf 878300895061114926))) (node (node (node (lf 1105927) (lf 810731503863889944) (lf 1105927) (lf 1105927)) (lf 26941189316623) (lf 16040714383) (lf 3522841)) (node (node (lf 10403111059) (lf 792723702357032996) (lf 10403111059) (lf 10403111059)) (lf 516153) (lf 7181475939) (lf 3375461)) (node (node (lf 1286173) (lf 90169080578056) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 110621361578709332299202606) (lf 963877533110681628)) (node (node (lf 8412526040113757855876) (lf 84672327663636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 56630687899719) (lf 17114833147) (lf 1026927929504596020))) (node (node (node (lf 1122313) (lf 8855337969871575646252) (lf 1122313) (lf 1122313)) (lf 26941189365801) (lf 1744981) (lf 3309867)) (node (node (lf 117110136348821) (lf 16577331248) (lf 117110136348821) (lf 117110136348821)) (lf 1368215) (lf 1099004218327990436) (lf 3539313)) (node (node (lf 10537312397) (lf 78074720927756) (lf 10537312397) (lf 10537312397)) (lf 8523341883) (lf 202317723467824) (lf 107212987695134)) (node (node (lf 26940786647049) (lf 90170288537626) (lf 26940786647049) (lf 26940786647049)) (lf 1477224663142154248) (lf 17114718399) (lf 900827140743299136)))) (node (node (node (node (lf 1204359) (lf 116561319755860) (lf 1204359) (lf 1204359)) (node (lf 1342104577880981538) (lf 103365904662576) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1794253) (lf 3178761)) (node (node (lf 11611119757) (lf 16577003528) (lf 11611119757) (lf 11611119757)) (lf 16174686377) (lf 14430150809) (lf 3178821)) (node (node (lf 31337759285257) (lf 13289021510) (lf 31337759285257) (lf 31337759285257)) (lf 94905178124558541550665754) (lf 15369576617) (lf 3473791)) (node (node (lf 811043) (lf 114358605185036) (lf 811043) (lf 811043)) (lf 12953575601) (lf 8121131061) (lf 878300894926897196))) (node (node (node (lf 4630683653) (lf 1080990367493259366) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 8781587036667273412678) (lf 97318390243469) (lf 97318390243469)) (lf 7449747535) (lf 3326223)) (node (node (lf 1155209) (lf 792714901700608020) (lf 1155209) (lf 1155209)) (lf 93091568007182266614972436) (lf 191321466372124) (lf 3244369)) (node (node (lf 12416393353) (lf 78074452492296) (lf 12416393353) (lf 12416393353)) (lf 68723570860077) (lf 1957999) (lf 1135014318682636312)) (node (node (lf 99517145063587) (lf 8781442890692871716878) (lf 99517145063587) (lf 99517145063587)) (lf 55531042054213) (lf 974935) (lf 954870335063883822))) (node (node (node (lf 1543626759) (lf 8412490002516081475612) (lf 1543626759) (lf 1543626759)) (lf 7449468943) (lf 1513271052884099144) (lf 3178789)) (node (node (lf 46731190509587) (lf 936838887815667748) (lf 46731190509587) (lf 46731190509587)) (lf 516135) (lf 1876069) (lf 3359079)) (node (node (lf 33537051025421) (lf 8781442887394336833544) (lf 33537051025421) (lf 33537051025421)) (lf 103915996946589) (lf 140203773452463) (lf 1080971123422527516)) (node (node (lf 6912598055) (lf 7674584206371291693076) (lf 6912598055) (lf 6912598055)) (lf 98531217785703672605851654) (lf 17114816747) (lf 1135014320561684532))) (node (node (node (lf 9740205152082650513412) (lf 900825485033406528) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 62125695688745) (lf 5704818709) (lf 3309873)) (node (node (lf 7822230218758660702340) (lf 12616958003) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3825639449) (lf 13208400238163494748198) (lf 3252619)) (node (node (lf 2080595983) (lf 6936642381429482881036) (lf 2080595983) (lf 2080595983)) (lf 12953575599) (lf 16175194321) (lf 1135014319085289502)) (node (node (lf 10920724715757726105608) (lf 7674728324857902694426) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 14027399367) (lf 17114734785) (lf 1035935129564659776))))))
set_option maxRecDepth 524288 in
private def p21004 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114c57446718d3a19c232bc69d0cad162638385888c871c1c32146178d22185a33cc6910cf118fe348863e8d131c4434440118e220042330c7110cc11b4637a86da8d8f1c5437c46118e2a184235bc7150e251ad638a86d881a71c6c06946138dfe184a356c6ff0d59191638786448c1f1c3c30746b38e1e1b422c4c6fb0b111a2e37e858888db1b1c23644198d6e1062344c6b508311916359841885c71a2c17146418d120b8a069c64101a5190e32280d28c23190c06940118c22004230bc6170021184e30980108c1f183c0084a63888e298a5a5c04907992b7e0478ade95bb0ed456e4151812605420a6c0930299054e049815282ab024c0aa43eb876e0faa1f1c3b707c502b604880ac90af0c1c42b432d85620cb22fcc5c10bf1053e049814e8143023c05043cb876a0f2a168c2af05a1292e2e18a4a8a1f170c287420d8b4e08321f4c3b707d10f961db83e489bb0eec26e43c9876a0f221e8c3b507a10f3e1da83ce879b0ed41e6449b8b8a126a528c3b514a12b0e0ac80cf158602725a4c2fb02660b1407c4b478d421882376c17f01491b5636a86ec968b13a42778594968701841d986210c6e1aac03e807f014a029c1ee810b06f2076c59f4b4180ca019c17d4b3f960201f4534c30914d12a2654481fc894f11dc2534b3d805e2cf2313c6910c4d2cf659e81d6894f124c08d84a6967b1af4315809683af0fcc22f41cf80ba2c0200cc1d70032073a59dc5ab0bd92ce60068148947f110c51f4b37841e0bea145c24d05151a36171869d0d19196e388865a966b01340e94b33804a03fa38ec71d0e0a171a53ec4af0a5a29f42914b318a5a14ac26d850e965f0ed421983ca965b1884315c7110c552cae1da80550799294e1588a528dd7063c30546cd8d9a1bac3524659805e1962194c2b1070e0ca2594c7830f4609f43ce4b2785620ca2371c7070dc52c9623785948df31be42c44b2380420742323c4bf0d961af2041c7110c8d0206041800101012c862c184330812119a55ac58315692c7e07686498dfe192258ec0cf02910c9e1588326963715e43014b1988622c5e29e853b0b292c56577860c9627004c010824703a128fe21e8449147d2c4608d80fa8e871d0c0c7874e961f17741934b0d87761652585c239133918ce3488632961315e42f985668ce719cc387867a8d971c443654b07876a10dc02784f307992c160178098960719fc3614659812e18a4315870f0e2219643108145000e01fa580c02f00fd1976375865c95ff01240464afd8bd217ac2ca4afb80d20ff41f34af98842106c2bc85050ac12bde24580fa95eb04d4579c48b01aa014c07d4af18af21832577c3a107560bea576c2b5056600aa575c13d095d2ba628283fb07cd2b9e306855d0c0d19fe36a867e957f00ec55f4ae595c6081417d4ae3841e04dc0464ae183ba291256fc43701412b7602a83ce95b70abc078831305a12b660cd866295af01f431ac6350e1e187a35cc6b908312b5635086bc95a700ec568c099159f1174556c6330d221b1238cc62d00fe188e37f8622863f2ab438c41438552050c18f4acd8d262b2e38d8718959305fc0a24ac7957a0262350c7110d412b162bd846695870514560ca5b0c512afe04b83c1157b18cc34886a695771ab437f86389573297c05246858e0e1a1255bc0e705791a3e38d868e8b9716e42e549d389aa138a343c9d3057910ae34382bc884710ac2118ab58826119a54dc2a70b3e2a6a559c13b032d2a6e2dc830115352ac609a80f884e70e342ae81e304e52abe1c6856494d307f41718a690cd10af615382bc8cab0abc1ad830f0b5e0b4230cc5b90caa186438585c8955b1c6c3804aab95420802337c6f50cdd2aa634b87058e0e1c12553c127154b2a5438542d5855e0b52551c55d04d92a8633786f50e112a7e157830f05a12a7618585b9054e167c0d58a9b8b920aec4e9c6830e051a6e0b089d28c37186c34d46518e0e1942372c6f50dc91a1e091864f0d071c54341461d8c3a1a1c1714a8b8d2e19b6383866c8dbf1c6c36f46f382460b8c534864c803b1bd43794015803a00545454a99882a2a5e09d808c91270fbc4494a958c321952549c2b10b82178c2ca426f8b7a135413742cf855e0b3a169c2af05a52a4609c808c951f2834546c231132d2a2e20a808c95131b7c38d866884df0f5c27f426d84da0bcc137464b8dd6192a166c2af05990cae15885dd06550c961588324950f16b42f64a8586da2a0e1cc82e314d21a4a532c00b000205ac20c809d14ca1aca351c6ff0d4529460278a5087cf0edc1f34a81807208dc04c8a7f851a18ac388867c94fb0c5c52a4a7b8e1e19ca53cc4c114ef18bc33bc6eb0d99185630a867694eb04c407c46678daa199a33ac7110ce929ce12c80a694e3297432f4a5794ae19d2331c0390cc60262537c04103ee0fc4536c05d00fd29ae29a825504411aa638786a894d31c6c3434a678ce62996387862894c701840534a61814e105e20b822094bf18a452ec70f0c69296e387865894b3196c52bc7110c6d198e0db862d0dfe198a52ac5c303ca0bea529c3890bc60ca2528c4370799293e1b78398949b17042af8a4b83d6143a088c49b022212ba524c4d509c9291e14c809f0495083617e82a703620d0c15d4203841a080c17d4a4589aa13f22e3c5b90b8d215e17e830510ad) (ReplayFast.packedGroup 6 0x1c41f34c6180a203e262fca5d14c531765648bda98b722e4531891e96832d040464c598c520262562c45115892ae602c8ab8828b05840a24c5782ce30b453bca77097d315621e868898a701841ef4c5185862c12627c06107b9313658e80ed0676130a556caad08c10b0e017805916a20294580807d06f2042413b81db0e0d04de09b82c301f130b601b8c2c989701741ee4c4995aa0f02623c161188b00ec04b45db8606176a545c59b0b8d079e0158aed03ce0bea2edc20115160e62093c109024d17662ec85db0861310e1bd85ba844709541114c4187de117230cc59d0c32048a61fc36f07292b6e1b18ada8653052c1944c3d86de30ee18385c915520e5261cc44108be30ce61180a69857306c0eb42dd946630cc16e8960847f08fc0504b77871e17e25b2c06101491a2e0c38b5e85bb10f416e8a3085c3134c25f42dd87da30ec01a83b107860f045ce847918560b842d2805d00fa01fc184868b0d520b72345c30907be0f740858c3c85c3188c61c42dd8d76075c3448bc50a6e14e42b986f1003a194409182e105ba1a2a370cb771739123e37084fc833f066c0cec19f033a123a36dcb650db5123e0fe848f09c930f6091864d0dbe2f1436d4c3b8d4630e635f8c28974b2e94272466b89be13e40f68524891f1ad43354487891e121a61bcc1f08b930d609e812d05f52dfe5bf861e986710345164c3182c2025a617c6130c5930b60b3809698571af4614c4d308b9309e26383dc984b2dfc35d4c238c7e1b12610c6450d75307e31386c4983b0044308c6110c812b661188ad8836f066c0db4c1b8d5a1afa60ccaad013102a614680a90cf7297433d4b19876e2c62605c5b31815305e2218644964f17745934c15891603fa609c4df14a12f162228bc49823012c21b8bec981f018422380a4981b12641f24b11806a0f0403e84771621302e0e482ce97db10345f64bfb89162fea58cc4531631302612c80a8980f094c10f4be382a62f8c0a74b3780d22cda539c44d14e5301618085c89807097c5314c0185ee09aa5ffc40315852b2631b865b15912e7601f8b9c97fb1adc2f34bfb87f20f2a59bc407158504fe1028b36825f04fc09782fa97f311243224bf786260b425fac3bf0ff92fce310862b16b92fc61e583cd09d22e320ddc2b7037507060e0802a97df13cc56e406d8a6a0882035c06b00da0bea544c1dd15121b6a5f6c48b07952fae01081d297d3295c0544b3f82722cfa548c04515212f9e03982fa94bf029452f809697cb13e42944be3870e1a725f0c05900f92f5e5eb80969587114c5614a6184a6066c5304abd957a0f125efc23701312f3601d8bcc97530ec45d44bdd82fe1bf25eacbd514c52f6e225817f015106fe04980d501f206fc0154bd981f216d407d4bd7957a0f0a5eac6370c5602625e9c0f901f62f462da82ce82b3033c0ac8ac8979f0f7c12684f90ac92f3638d8098979708c45b0c53503362d825e4c22d16092ebe1168baf16092f1e26f83c2978b14d43444af780a62bda5e1cb670c6a01ea376c44b0dd913760d1850309b92f0601281d0975708dc0fb8bab039d2aee103852c82070f7c55d8a6281fb040c00b80fc977f18ac5dec22d01312eee0c380ac977312c42ca4bb780ba00bc314862d0d52188c35183df039e0f0c1e08bb589aa077427e85a50dc21ad42724baf975e18a25d9c18716c52ec602881d1004a03ea5d7c5350c892eb611b8a6f17572cb45824ba982ce11fc55f4ba78d42188c5c2cb8516092e9632b86dc974708c45828ba18c522974372471b8e3618a2522c6310c52185452e8a44973f299c5354b9d88fe0f025cdc7150c6e18ac04d4b998c5202725cbc60d0c16175c2fc4b95831602b25c9c3890bc617e25c8c44b16a12d4e27286d10d15105e20b8b508dcb11345a942e38dca0b8a5b3c44d16cd2e3e1d8805d07e2185c35383c0971b120c2448594971718cc04b4b8987ba2e1e1e086a90d3d2e1601d83f1039e06b41e14b83826a12ba5c0c0cf02ba05125bfca5d014918ee32e863b01492df61f883de96f716c42484b798a0a0f8a5bbc6450d3d2dd612680a687a300f40de80ed09be11dc1e84b7380d200aa5b8c49f07c92d1e5a383c296df066c5b5cb6b04412db623b83ca96d719e435c4b6987621ae25b3c05914e52d5e0d18b5696cb1b1c3704b6382da2d7a5b0c25f0441121e243859489db059c01b809c88f705b459f446d89da13d42ca43c588fe0f12068c47b092a03442364b4980a22d225afc0d5029d2d76017809696b7114c282856496b301640524b5789d6140426e4b5580b21bb25a9c05904be029a5a8c059014d2d3e00786b8969b115403780ac967f035407d4b3d813200040534b0f84160232584c5e307120c9a574c25914c52b960bf8ac9000e0292571c02501f12b8620183e6958714141f34a8d80de1a42522c0a70012088238dca5d0e2b094c531471394ba1c4602c870f84a6029a383c02f167d1bfe0228ae48223171408846fd806e2b0a37dc43b1679075e21d81d68df314f458446f5808a2b8a36dc5bd15c11b661148a8c8be316f452244ff8b7a13fa27dc5bd09f513f62de84fc87830ec41e043c587620f121e1c3b1078517262dc85c88b7716ec2f843e187660f821edc3b307b50f7e1d983de85770a9c15d42bf854e0afa1eec3b307b91a761588b0e8d23)) (q (ReplayFast.packedGroup 6 0x1b02693c69f0d4e1a8c52e86270d7e029c03f827f08bd15a60fb822900b200cc2b44d25973a048a627c3f1189d298622580a48ad301fc2b1c61f14ba188433a8a60885315a421485629a4703540a64d1b8b42346a690c5b501ea2fda68fc30b0b9134761a681b10575346e2e9833f0bcd346618585ca9a2f1a5c38285ca9a2b0c1c2e54d138216048a688c9d102c225f2687c079040134362cc85c89a17167c15d4d07861e33ee2d782ce870b0e141964ab995722d7259cc693159616ea10fca7b14b62ce410f4be9889a2fa45b04c3b8b3230ea67ccafd0c0d05160a28ac101352fce017805917e601fa67bc3110b66071c1694cf388022b0a20bc62914ba18c430a8416979f111c5e74ba197422d72677c5b501ee2a7a675c23115a13246311807a9737002c0534b4f845a2e6a0ccc5830af228e40cc8965147602d44e38b4f0d7a1aec52e8585144229cc005853518a92efe516823913352d3e2b68cc2922711bc24d468b847205ac04d46819922138a32cc41512c9169e0cd8a6a8ab300e45ef4463977e1af221cc7130d7509460fb8237052106662c18cfb133616145108199145a08e4582862b0d7a15b46774199833227ac67d899b185a18ac35e856d19f1093e0fb828c833306641138cfb133616145108b050c561af431886150c6615b46618a390af628ec535853508922d3a0ccc24f033209442b68585144233ec4cd8a3719ba28e4683822d19e60a32128ccfb133606642138d070b0a28842b6822d051a09341298251138d06662c28a2103ee284c1638051033109460378cfb13361614510802f015a05f42318161012e18c4314861514b60514006822d14d628ec21c825088c7061c500425199f6266c0b082508873161451081ed03ee284c66582c719d5094667d899b0cb20fb4665424f99f6266c6838585144215b4116824f14260b1c0288251140205840cc828d049a094c12a89c71476024422b85a7146e0edc03780ad02fa196421c83ed086215641f3443988c610e22d3ccfb133615b437d8cf6833333ec4cd802f0b0a28845de862b0d7a18c430a822d0ada07b40e680190332008428d8a6b0b4e28ea128c051058e33ec4cd802f0b0a28845de862b0d7a18b431186310c2a08b42b6817501aa054c07c81010636088c51d825103da073400c80210a36169e2bd8ac31472075c51b4251823633ec4cd8585144208b4683802f0ada0a34040807b04a60fb402b805d138e28dc22b8b70849f33ec4cd802f0b0a28845de862d0c4618a452d86310cce08b406c832f1a0e15b4489890f03ee2a040cd81b70522094c128824f0366271c17e85a7057a1a0430e805b00f6042408381790d1605145004d0980de00aa683c67d0c5616145108cfb1792266a682ca5d0e1d30ce2698c329a07297435d8cc298ef1c3c52e8c769a031c445104cff819e2b2267dc585144202bc4e38cfb16ce28ec2bf8cfe96ab112c5aa4cff815e271c2c28a2119f6016451c8cfd88821c3a67dc56d14ba1aec67cc58319dd19ee387867b051933d60268cf499ef15fc51c4cf584820282111c535044533ce12a857b147533c618b821099df330c51c4cdf80ba0fcc66f44cf82fa124c2674ced85ee084266fccdf03ad330635e8cc0998b01bc6624ca796a2076c02c80a5005e01f40848379194d33ae28d801899d30164017845f0d7a1aec35f862b14ba188c5ae80a500fa055c673c17d0236065a672c6af0c7e300a591c01316451bbe2228a768cf3155433c86ee99c701a41f34a6784622f2c53384ec99c3110402c845f19bf307c03f4cdd87e6075c60f81ce99b700e466cc231013129fe12c8a7f0135335e116899a99ab18dc669c62b1859334618e81630291333e06b8185029d333616381cc999701bc5614cc98d7a330a619c0590882094c6198460998f2ab46164cc588aa1b0c35d86d50d661344266817d092602b41f5824d09f2155a661c4d3087a1182660c43d08bd32fe12f8c7a997b01241e742bf86020afa65dc1dd1973135427f4b2b88662caa65bc53316a52f3e0308a5d0d522f3c0534369856e0c6c2f28368996b00d41fa83c0996700ec1e04b8b80b20b0c0d68b0094ef01741ef46cf89822e2c36742db94ee026a094c3fb1655048609482db024132c60178ca297cf01c45f34caf886e0f2a656cae50c5132ae249811b095132a61fa8059088218a43168a5d0c46029c052807f190204241bc81db194f0c243794ca582be2b92651c059088230de61b807c994304e42574c9f8222129264ec05d07e201f2599c0511666075264dc1fd1542172264cc56d08c1325e0d58a128d831b0422e4acf959e025a64ac06f08aa0f925bcc45316f1324e14e852c99231ad43814c8f87ea1172646c43f0ade117a645c447189d3226220845c847708ec04e4b7f80b22dfc03f4c8780de2b82642cc8518e331cc6384c8598e6265a641c035168e320263ac0f518e932061fa803500f931fe01d809898fb11040534c7b88822b5e02c8ad7014d31e62bc852c98ef1aec22f4ae594b629742258ae497af00ec5eb4113822600aa63ac5b505a531ce6398a1f04762832639c239046e283a638c999046a263a2edc36d04fa076c2ed4a8584fa076c5424c058b3e3012637c5d30bcd31b620a84ac958f00ec56383c098d710ec22f4c698b8617042b04c678066319602c807e98c7) (ReplayFast.packedGroup 6 0x7ee09a808182f20b1c07e405b9a7a016c037899d087630a435f81fb0c4629ba02dc43d115e22cc01a83b1174a263c0fb84d318521af436186bb0d7e1a8433f86b30c4632d45ce83c314de01fc04085a508f213844ce805b080611546958c5507ca268c29984930ade1b1c266864f0a9e048c182828e974b0ec40d28c290d7607ec4ce8d2b167e268a0fdc0350d7a1a841e18cb50b4a1afc31186bb0d52017462583df190201fc08584d503f62e946924cab8c461aa46554ae188aa2b8269fc493095114c62988cb69a7b02d449b4d3b9a9a2e7269ac205082a29ec2564d238762191268ec24d0851341e26f84f903da341a685cd2b144d2ed602e843b006a1af435d86bf0d421aa43118cb5078629dc5da807e9a0f15e42924cab989632ac6404cef97fe28c2657c101004a0752643c0dd0c1d30861d88c20990711546434a498b4a1b5e52485f10dbe1b5a2b5c5ef0ad531d61af81d2961f011c20a8b0e98030bd46004c59868e2a6a06bc0d700550b360e1831106be0b32581c45f16060a32629caa10b95072e27c81ca989f10545484c3d82ea054a097c415025d309e3618c078daa072e29a81ca87032fec5a68381071e181a5fdc38d06fe181a1f5c45507d52fc651e83f112d52fb606a817518c1155662a86bc839709542aa41c1839607025e0c01717812fa60b084c087d7170c2e2806f07d52f7e0c3815097b300ec5dccc1908bd2e3e2e183ea80db066c0364b65888a312a599c2c7166600645abc11b03da020259fc53517f12cf61f7845e8def1bdc2b94b1f87de31aa58ec0d502ea0144163810095b712cc5dc4ad5826a3182560caad012d2a1600d8029039929ee2e2811505f524762e185249233183c30f42a580760fbc1528c6a91fb35341e148ef86062a12476c40d17e1237601a8b8e8ac708a42b148d388822cf2468c25f17d105160b08144919f0fd46414619861a1862466c599187903461d980d09187111c62745a18b423472460c59b0b91190e156864281a70ab406943c5807e0f1245fc3011a1522f62238c52857f167c15f489980a62fb244ac05317f522460ae8b1c8dff0d64677435b86b6341a32fc04f195d0c4e1898c748cbb16bc56d453b8a762d5a154c2a90556089629a82248a8b0a9422f43e98c1e187c03f42a595aa0f0a0dcc65d0c5e31120c2cb65184e322209bc1b9018e06e40c28137163e230a09bc137125a113429a84d3163e0ec462a86bd08c215bc06288be837f15140534185830a06e409b892d00760ec415682ab037e246403086130c7229cc06288ee837f2b0446982a5023106160dc8895158204dc496844d00760ec415682ab030a105406288ed09a615bc23086bd0c5600445ef805711ba082c548418580d2101454881ed054a031408c88cf041609642b78a8111990466034840515220edc09c804501aa05b45ec81bf01f21bd41678d3107d212640c2811887d301a437a86ff14aa17141f443178c2618e20dcc137125a00ec1d882ad0556226402c86130c721b9209bc03b07620ab4155813700c2111c30786130c5218e404c8a6305560ec41568617042e1ae209bc91d026e104c5618891163e114401d83b1055a0a94155801f0026015c3078c2f0cbe055c0dc8be70af61414557842108cd06e615582a70af61414291852b09be07b418b8209062206e407c88bc912317145bc488b82da0624691837d032d04de09b889511222c7c4458b3711812256220803b07620ab4155806107de183c617869f0d760f0425b845c9117224409b88d10262222c02b8061018a23f453d8c07112923f6022808d007618a444a8bdf1586082c46e4895958623b2445c44100760ec415682ab1115224609b88d100760ec415682ab1122183c44a8c5891bf0fd4614489180ae018402c8ac31121225622083b1055a0aac3098639014e085c20c413795822c7c468803b07620ab415588c311a6035459f815702d623f4698844b026e225402c888b8c1e184c3148639083234ec04c4137911600ec1528045026204dc07c8b41058e07b446f80c511de2f7c11b86310cce34d259fc8d1076230bc02b806115862462560c161188e2b0469f48d19a7a351c0b0816702ae0fb401d83b1055a0aac6a48d4f196611dc25b8c890d7a00440308d4311a2011459f4d4f87da35363518d4b8d7e30a26a4cd3d1a8e05ac0b0816702ae0fb446188d311fa04c402280d51a8203e423b82c7158e08c446f4d4782c2059c0ab83ed00760ec415682ab1a8e183c314861f0d3e1aec04c8cb3078612dc64488c311a6225406a8b1100fe01440d688de9a8f018402c8403112134f61f683b11a7a30bc62280590c5622546a2c6bd185134f669e83ed07622afc6228b1f08ee18a452d8d3f11a235046a1c40511813506022813108f5234620288d09a7f0ab415481489a7b0ec40308c2f855a0aac01d8c2f18892abe55785609a77085c0534b1f80760ab41538c2d08fe2c7a666c05119992af601d8abd1859301e1168c06963f059c58f862c9a730ec455f4adf809e2b7a69bc3fd169534d615582a7007206ca603c2a90556301a640c05d190134ce21d83f314ed34c60b8832103120532697c259150104be097808c9a5b2cb40404c29887a30a2695c06f17fd2c361dc8b0c9a5303545884b2b881a2c1a205c40b09e62caa60bc3b3182d1b0625f843d0cee))) (q (q (ReplayFast.packedGroup 6 0x6765d4894a81bf055c220803b0762016433783c30782037c220803b118a232410b84b71716307c644411f812e18b431186290b4a01645f98be10dde06b408f819c81bf039406f8be115ae188410980108cdf016434f86a714ba189c4724653820e2ea44d6464182c22b92308c44f1a1514ce20984ae84c70c2402c8b51014a076c131446b8de215ca0d0c6570245041e0d08107158e11dc6504373813218ac35e86290d5229746aa8c88828329743548d54826f14d46034107826e068456980c9020e00ec0a0410784ea00ec5968ac707622c143148059034a18b43118c650d460f0c18485a5033a183c08380d906e6194c091437380762c14316862318ca1a8c1e18b2d06122b1c2d2819d0cde07f40ed8416826f032409b426382120de4379413795a6068401d81370283351c4b5413781b200ec1d88b2d160a0164314862d158e297452d86230d4631941e181ed0612137c09b8c2f02822b540ed8263143624a40d384790c1e041c091864d0c3a034c1b98379028d098e316862318ca07b431486a9077a32a42de88bd1242100c1d68c1882832b1c01d8b050c5a1a8c1e185a5165a188c63283090c52297402c83b10ada15f45f88a43143624a422681f1034e13845a880a50c1e098c084846b0c8214cc363413780762c1431686a30786137c596862318ca0c240f68ac70c52297408d805901b20ec40ab814115aa076c09b83a50e0e286c4948925034e058423c825d0c1e041c308470788821c1c0524137807605ac09b8903195228ca56acb5114c611042268a3d043e290a0a0c03b165a2c14316862318ca0c2435183c30c5229745638059076215b42be8bf11486286c4948925089a07c40d38b51014a183c131810908d605043084ad383422386064803b013218ac35e88e091ff12dc56941a1846606821f2c16d01f1068606481a0873f101c1f242178c6e297435086bb078212dc64441a1818a085c56a8a33138611041138051040e35440d2803b120a240c4b088ff18f218ac35080970786055c26f8bb103a22f0408d812b034232fc63d8b49146a09341cf857d05452b5610b8231141d085e10b822712330b1c1038051039a00940bc8ad491cb2f842208ce70149085e6ab83b1042d238661489ca842f08c447288e112ae286c2208c791852315435d821714ba2d4210cc05900fe189c48c82190d71355e11889b8923301645bf807f0282246268ec4f91a39355664584c7181d2ec61e183c109be11dc5d84d5380d2313a650c4151941301e01d8c069aa30abc15981cc9a9f170c2954d2d840614b2685c40108cd341e2c2852c996f0e9c1514bc78d422f1a635c16d18d532ae1ff83e699370c2c64d4c87847a0a8a640c6bb0d7e297431182c298f3188431b82c298d703545a44b2d960a2cb45f04c6388ee11ea624c5c10c152fc62208bb884c3113402c86290c5a297431180a5014e098403e42658b0a114c2828bf118c609941014c19976a1832603c44d04be2916522809897e316145b24bed8bae0e342fc4bd9889619125dbcc4908bd2ed65ab85ab0a592d96282852a84cb09942fb842896af14b429584db09ed1c1e0be819684c304241bc82610e0d087e282852482bf0c740af821f17312cce1638bec854b07dc696855880b70a9402d8a2895c304e45874469875205c40cb405b80b608b402d803b013218a415284691a56290c1d8853517f2290a457c8af05191bbe643807c88d302d4152805b17e225ac51e8ae1148608b44948925007611145d68b05158e18a431686a90d461bbc5b283c309aa11a42d28cb71a452b8651e8bad007614fc5de8443176d193e1dd81a3005514ce29986448a9f07b463c42a5854a0fd42a7864e919f0ae443a454f854a0fbc1fa88cf0ade02d42a7896e951316ac27b431f8b960c7c2dd48cf80b60a9454483ed07de02d41fa803b0a9e25bc22a806f07ce10f427c8319919e2ef2160c2c106312a2615283f507de02d44b348cf980e18c2152c05b016a353c15246f7895e2d5c2964541983231aa152c43d12ba0a942b688f311ee1504513806f08aa34ac5704541854a15b401d83b10dee28ac4678b3315120f0c34f86a91a6615043224b338762188430f86a91a6615043444a8989be089c01d81cf03da06b42928a0d09f234cc355862b0d42025c5998cb2919f00ec04c8ac70c5218b423b8caa8def0a9402e803b012a14fc5ec8a890786233c34f86a70d52189c69981cf0612077437b86d903f91bde33886f6951314fc5448bb50c5a2edc31181ad039d2a2634f86a70d52189c69981cf19020c240d68a88976b32cc29f8ba708ba00ec25b8096974f1af435f8ba717692f6601d80990c5218b435486230d4634cc0e78d0707850a9601d8095054a28ac21f845f17b21af435f82270c561a84311809719660f0c26f8a8f166711dc5d4816b13ce2ccc50f42a58a7e342c21d82a518d633745ec81ad17692dde11b8a1895c32b84201850907ca1264577860d0c16175c2fc8b77071a2d326a7c05b045a352601d8d478132350e3158d4488c7118c22f4be5841631e2111c31d04452e960bb80f880b702bc02d899e8597123416580fe96df11dc65a48af83da2f92366cb9d0d9a22ba459c69f173922be23f815d097d016e057805a8c9f02d44ae454f9a56259a147c2550a6a2dba02dc05b07ea34f202dc05b132d) (ReplayFast.packedGroup 6 0x30262498c6c978b114455a48c380a6230a200c40115892e062268c0894f30fbc65944ed82ce29e4276423b82d608ea1c5cc7503a109c61c5827094f70e2c53d48c38812230a597c17f1702296460748c389162cba253c6390d5a188c31b86a107e2230c65984a717c12d4e2598bc489af135c5a946ef80621bba610c05b0195306601d83b10c8a301e3148c3084c318a452e8b6704c12fc60178beb8c5630c25eec16116b9261e2b7843f08c10276017809c851f08a414746db8b7a135436d497f92fe05744c34bd7808e2fac0464b7385060e4a11fc04d047d298602c8a6096db00e45f84b65985634ca1f2c06f08aa0f9a15ac045055e0ad409883e48ac707dc2b14b35855e0ad45584aed991a15bc35e8bb90cea29ae0028a6a94eb11045a8492f8072351a47ec3f511f9238e52e88d58d7630a2464c66b1851158e02c856318c9231e2018b64918b0fd46468c2316cd04de11681368567024415982b5076e3422458c13b09591c1e24d84ac85c311dc031c13b00871054257402d805a116415782b51222018c44d807511720b844588043180e247c1f7870711e6094c62d86370d422e74463817714e91c1e03180c511350b86031889b018a00b4488803b012a1164031889b00ea22e422082ef05da0b9417888f304a60b8404c862914ba31e409b88c485c330f44794075816e016a031c063116200b4488807507ea086605d80de80eb1164479805b0e0e22e431484410e25018e03180c111e5018e0168911006a0fd422c82b3055e09d402d88b90882016412980a70c6e18e435086230786319426f81ed03ee2cd4471402d85de0bc403180a3088208644798253005a231c170889b00b2029c31b862b0e0e306421b889500e91c1e47988b1187a2c12170c02d125e231a016c063043223cc12980a3005a0b8444d80bf116230b43148a5d18b62dcc0498c3d17ba2352170c063043223cc1298441014600b417782f100ee016401880a70c6e18ac3658661185a22c460c843700ea0fe41e583cd08ee137c170815702d202844808227048230bc47142198432235403180c111620584062889b195a2d7210cc21900c6110401683b505de0bb417282b305e20ac415782b5012600ac02b8707029a05f40c680c1014a03e4458863719a62322383c02d01262dcc44d83b505660ad4015805700c6110417782ed05ca0bc4158815702de05b445888c916ba18a452e80a502fa05541fc841f16da0f1a339c62919b10866031891f00c20ecc22080a3005a0ed417782f1018a030444d807511620fcc017867315da089c049870711aa35440f6821917e524be016813117ad018e49788b9005a0ed415982b5012200ac037805700c6226c48f88f307e63084471803303ee01fc310862b0ab202bc4584c21805a0ed415982b5012200ac037891f00c6226c02b8c21044e19cc59588b08ce700bc3394c2185660abc610492f817622e2339c43b07e602641eec6290c5a1aa431183dd00fa1034152c493023612b2016c2a511720124339889b00b201544718441005a004c118819b013218a4315841714ba1aa435e825f014a24bc348891f07e6322664584c708b919ce02788b0854b012444d8053054a231a146c673051931ee178849a8dfb11dc1e3c4d318ad0a9615280bb11e50a9602788b100aa238c00982370ab207dc318862b0cfe1af437e83c70ade046c49782a517fe0fcc48f43c780aa238c02788b10ab218ac35e86310cfe0b9402482ef04ea08440fb82370dfa15b4206852d078e12ba37ec1d7051a247c1268b4d02fa061c37e88d480c702440314c799172316c5a88b371135234e35e86bb0c5629744694c3d845a22c2335c0350cd530be0fb81b6984313cc0ea4c07811e301a60cc08f076a013c5764c158916197a603c04316e52f2e1188b04920f18c430a8bca91cb18a431686a90c461034449c3df11ca2c02446c893111a0fcc483489387ea224a5ebc2af056a3052567c037159d2dce15982b5076e2dca33cc6231a95018e0318678978b03541918c3c978316cc2ca4bb187e62e9e22283b30a6a1a246a24b8b89e62e16029848b081a0f3a571c02f058e014402e81cf00fa07b408d8ae319992d2662a8cc096631c0c2e34b2d8a6a308256bc1d70d7a2b561d98bc495a710346834abf840e1614490c4f3081a14b2335c05d07de1af435d86bf0d421aa431183c31a6619ac03f4527881a149a481c0d51879239627c81ed0a55238618581fc8cf30ed40248aec847700e411d406d8a6a19e403648cb8f3e06bc3d548c99196231c17d421382ce084a462c92f12660bea34dc16b0d351c1e11888e28de705540a78171064d19be55680988ca7353c59841e7858e01440f3421782d605844fe41e9803e03e20f3c3c30782137c23b8cae833b10ec620411f83ce07a417d41078876323c21d803b0d7a1aec35f862b0d42188c5c28ba707860f0469185a508f214c206fc0c50192041c06f811f00760ec413a8099158e18a431686230d460f0c2d2819d12d627bc596805918ca0c24329419d84ea067401d8099158e18b435183c30b4a188c31483b1165a01646328309042e194e0cf86ee842f23144648ca8823f238406fc1070ca6067406f8ba913dd037e02c803b076209d422080df17ae2afc04b8bf3185e047c31581ad119231e206fc0df074a2ea4109c16b13d1)) (q (ReplayFast.packedGroup 6 0xe41188a44997f198c06488f298eb31d426986ce997b00bc4fe4caf881a12ba656c5830cc532a612c844d0cf5329e1fa8ce09937345c1ca4a5794ae31f245bc253116d14f6348801307f62de4210853d07960f342378b4499230de4084861c99130fd45474c7987720ed42484c73876a13da555c90106162aaa62ec59d0b8d311e1da83bb09ed02e605c8074986f05744c24c1f945208a450d4aa1845a279a547c441183d295602d8a2086eb0dd42964751845a2a3a1baca550a45050e1ba814283ff1d443a9802a83b72a8418581db03fd2ff604d822b132d25fe043852892f705a44be415f8466057a34dc97b02ce1a6a4bdc97b12fd2dc60ed8b7097e717043014bc79a32211655088e08383211442381c092f72f1c0b4816312f52f1e0b2869a970f12ec25c881a96e3167464d437d86fa0c9a5a1c5490dad09c60f180ab04e12be601a844b17e62ea404b862d0c4618a452e8ca68abb15741354acf892612b246fcb5d0c561af446f410380c2111c0814a8388821a7c3518a5d0d521afc6448c0e84c729743118263160126660e1899894f711fc62b4a7185560ab430b471f8b3e30140decbfd0e0506d6019807a800b06f400281b48b1b16342c884f68aeb152c2dd8575003a1c7a52cc2f305ce08421eec03307b9287e3158a1f14b129b66078c230339296635e819c946b056452c8b549463059c567421d843a2242516c05d186d287e0a08628941f108463c44b1896612c45a249fd9862058465649e9835e31624e1c5910b26126c17b850e93330c4467d496183c629ea493c5bd060607745414397855e0c4417d42d787360b5c1cb46878b3e1a1c60243e9876601741f983e8920b00cc0fb8a6c859708cc5b842b580a20b2a08cc2b50231169e11485a6816702cc654490186163432331c02d124d129e2238b42879f1124662409b813628cc05e809b1466104c4e1844b094e28c404d8a33079e270c33180c9143d198e04d8a330b06108404d8a33086a2664331896113fa27a409a809b146610cc51684351332198c4b083b1120a240425684af0932283c5d78a34941f2ffc57c80730be62a1c58a49fd80b2026c5198c2d0c5229740538a73049a28d42c18b5a8cc7026c0638a32894f026c51983cf086a26642198a2d083e270c3318ba913d229c401d84a7181e2d540be8b6313f9198e04d8a3307e229c21e7c9c3079e198c4cc8a1f013628cc5c38a2d118627a45078c2c970f00ec5de809b1466283e5078a71818e2582507c62914ba026c5198b67158a28d2331c09b019228ca2b1c47d0dad0f7638a8a710ac50f3e04d80c31465087e067815d18b900260fb802f0ab2198c31680091921084e02484f304160f3c00c8d2115fd026e10989990182287c04d8961141e270c5e3821f145a084c4cc83dd07f2197c24184890182287c21b804f120a2404661856d0ade28d428288ed08a62c5c53cc5f30ac1283e10980af1331084e04d896107ba0f4c10989fd042e2f74314862b15ca1af44e18cc300de33bc05d8a0f1469084e53c8a1f01362584269821f145a084c5ae862f0c5619dc35e84c1198617942b68b4f875a183253cc09b12c2134c1ee821f145a241448083f904262d74317862b0cee1af42608cc30bca15b42b78a35158601cc0388b148137134c21e83dd07a6240403480bf1332031450f809b13fa04644f48b4f198d026e10f8a2d017e266406280b5138629e4572862901352d3e677856f1469283e2b78a1e87bb0f744cc80bf1462258402e83f3043e28b41ee8999086e103444c8b0713d2283c0188b4f143e07dc33c807e969f0f74060899887bb2e1c51883dd12c202d44e180c5169e287a04dc09b185a31cc5c589e887bb10ec10f8a2d07e600bc02e83dd16b92e1e10f8a2d14f3085c109c21311a7014c09a848b08f5087e469896107ea116410f8a790432266253fc05904be31f253cc45911a62584060821e91a729fc35e86a111a629e45ce89e894ff30a4469c8d3170e287a469c45900ea270c1f78a31166e28d412c856f04ea01a409d8b0f017e266463988d3198529e653f8b87143e02fc53c4a7f94fe02fc4cc4a7f88b201d404a80df143e29e613a899908b201d44e1890114f20fbc518806902322cdc6a98ae1042e28d40f68c730ade29fa53cc99914f227f46a18c4694f326644808d41023211dc5188d4d14f131062208059184a323a5c3c3f5018a2582537c49308ee2e1c64541038ace158412684f90205087e50f8a3300b6270c10f8a6f1461087e50f8a3300b6270c1fa8035178e323451a844108be15b402c8cfd0c6e18e43508623078601fc26f81ed043d2f1e02c84411a0a1aea537c05907ea00d46578d33178e1af435d86bf0d42297431183c3078231f45748a6f0b4a095c36b4bc7806a0fd46578d3309f211046258c4103ae131c2b68b5916fe18dc0f68bc70a4932be02c86af0d5a189c31f86bf00fe31f413f81d696e308b450f43fd87fa01a410584f315fe34dc65e841b16e1072e0e583e4982700cc0fb807e8ac7158c0fb822907da304c0db4ca98162016a633c1f718cd307e22f8c1f17c13286206852a98f314f44764c758bca316e1d685850c19306629a8c18987b100c1324527960213e40f68526986f10ec1f98c36985f2abc1344531876600d41f883c1078629bc23c847d0a621ae2615c3f1179d) (q (ReplayFast.packedGroup 6 0xa7c2c1805b04e61f240ef8cb907de28a21b8c5fb0d2e1c142e5884b0cda1444420851d0f2e0774687873d032207fe25c87608287050c34781ff0fee205418385fb102e0dc41c385cb0e1a186c3978771187e0cbc1a38d210fa11cbe0a1868f03fe06341b844a59a2612921c3c3b9076e327a1b8c4af0fee17ec40b83bb07720dc41a383370fa21f8c2da8a9286e320543fb85fb102e23346838771052e1ef20ffc7f710320dc440a8607060e326c40c8cad07720edc3978d9703fe19743e883310fc60e1c3b88111099620220ffc32f0052006c011802703fe0d1419a87d10fc616bc6ac4d97865e00a400d8023004e365c69081ff068a1f42397c3bb0052006c1dc8023004e12bc2d68d470b2a17743f18331066a1f446cd81fe8d1f050c305868f02861832347c68f02861fdc62483bb077235fc57e85af0fa2367c6d6468f82861fdc409881507760ed41db82af0562163c65f87d10fc60a0419887bd149a2a6c0d284f70a45050e0a185fd103220340c784c90ee1050e40b8da9102a16641d481950e5e1c8c380868f085a00a400d8023004e063c0c9877103fe053c0a18a530fc536b658487e29b5706542564da9901a369e40c8da7103220342648d130ee1369e26288089b4b207c40a83bf107507160e284f69b470abc2d785949b430d0c3d04d9f8662026a3fac7f506661ed26cec37106d61fd26cdc0f718f1366638685ca95630ed400d83b9004e2ac42484d9781e636562d68c789b2716b46bf42338466026a6c8c4c9098a1dfc68988269b1f072462145cf8b9e1c7a2aec55d0f31313669a8c4c9b1b20f43eb83470ff92f061dd83b9055e2f026b6cb091a69359e3d183470f3d34d655b8d6c988716cc62348b7916e32fa4ddc25504be26ea4b0c45b0ae107961dd83b703c918660c08b9d0c311cce6b3879e8e3b1ce43a087350e3a1cf2391c30d0b910c1618683051005168e2d185990fb91c762cc871d0b9e13243918c430e4e25842628732988715446214d17860e0e6434b87050b9216642cd883c9a270ee41db8d4499571db419d876a9053131c4144c9d8e1a186c1964ab7868e0cdc3e6432d86060dac19b832c8aeb0dac19b83928abb1e1c1a3878a86f70dec2ba438d871a1572551c0351939088e11582228b5316a468b4297852e2a8a465c2ff156d13ae1868d1289bb13ac26e412989e604a2149c44f1955050e1a0814284e30a4c138450d88a61432298c6a70a61041e1f78106894f00bc2534261805e0982460c20f1a69084e2088212842b1fc43d882150f911d9e3b38769042a1db20edc8c100f2076a3c8c8cb0f221e1c0d887829b17362c40d40e5876a0ee407b80e48ef3064c3ad47738ef20efc3b94d8b877e20aa40ec839077e2072398c3b5077203962da849081c703943e980e30e6106b61dd83b5035606b43ef883d0b6613da66bccd7144135c6014801b0b5635c26c4c01b004606540464d85883a006c6c24d87933608c4509442b821210aa6c2c1930141360e2d684908ab70eec1db855b1495232e46581ab035a1f5a54cc01b00462a62460c30d11813606016890a9aff17042eb8b0c85770bf415d4d7d900617fc4264d7b896a1d6a6bcc84b0692200a6bbc795035e1f6a6bac02f07e62c1431584a6979b08b45e64155885a05526b9c56f17710a2e145856483cb07942874d718b5e074a6b7c2870506204c28f87949adb1f3c19d87e097eb2fd43fc4d6b9ad60ccc19b87b29ad71e8c19f8804867335ac3d183390f9d35ae19983310f3d35a66b3879f0fbe0cfc3e64d679ace1e841a687f29acf0ce419d87b2967b0a143d146698ade2cf20d9cc910cd207f2006c00d0365287e1f78a1f18893596392874701c61e7a6b1c3f30ad10fa60fb83e8989b20143ef83310fe5056e0ad803f189935863a787e1068220121cfc069073d0556013814f06aa055247ec03511f930de0b38c369abf0c044604d5d9552355a6adc24115bd35662ee85ec81af024c03280d688570bfc07185a3069e10aa5a1c1df16850cb614483928297052c19649998b6a12ba1c3c14b070e0d5a1b0c3611331355e1b68392954f077410040ad861a2a9a035c06b0159039607480e50e5135562de81df19212a9e55385c89a9b01045db4d4b876226e44e489cf137a095429a819b08862daa3a8c5d30e3d1b663a886d9131d351e2e284ac995f04d42458cae8cdf11043374aad955a15626a2c11509352c9e59385589a4f17142e183e280db10fc2b784f900d9002611b80089a4715bc2314d1781d20af2686c41d084a2ad2343c3010d0d342e21783bb07721094278851314f21652684c5af05a101b6114806c989b033c23f8b9d0d3e1a9452d864b0cee313234ec69d1612181a683c36d18750f2621983c8984b00046124d0595062e7267fc3ad0c1533f623b86c189a61b02677c4d3198d339e034840701192eae1f98baa99c30164220803507ea349a5b9c30316e5050e2e98142954702ac5514cd989e6103456e4cd399fe2d525a3c035168e3192286c0730a1a0f9a036c25500d91b5e64686d71a650a3614685a6999b10fc1d8828e998b10cc5e24b278c6218542d341bb837603fa552c4d3033929ae1168a6b1779048e0718123154a301216cc307187d0aee2d183470575045e16c82df0729044e08b811286af0d5c5934979888210fc4bc4cc184be) (ReplayFast.packedGroup 6 0x178c3f983bb076e143c1748c0b1ad6026a06dc5c11782178c3f985b30166212442583bb076e0c3c06d832f059e302c0d281c70f661e64295833d050a29343b187cb0dfe2dc441040db816621240a1841d084a20cc233845b075228ca059c5ff02860a5c14880b3068e0cdc1a580db069209bc19785fb01ca2adc3cf80f50bc60e240aa87010f6e1b7c13e855d0a2e1f640ef80f10be214746c640f18a7e17e2072c3b9076e03c407285b501ee348418940f18b820ed45e085e30b1a07243d040e582860ee41db8d8b060a178c194877301ca0efc2638111104903963d281550f7e09f43c681c3148d036e2e083bb07721d2c3a685e315262f042da834481670a5c14880e50b4602cc0ff830701b61d6c3ea80f1037903ce2d88c7881e32e1c1838cad0b820eec1dc85cd0ba616543f485b11056172462c81b10e1a1ea430d839502aa0db43e140db852e039405980db09721d2a06dc291052e039405981ff060e172c38186830b460af406c84b9096a1d5463c85b10eba08343a3871f0ba61d340aa8d070e9102ce14b80e50b460a441dd83b901e202cc3ee82a705fa036c3f885e3152616c441d80f3072a1a5c3498685057608340d787b10f2e0d540aa851706521f2442081910efa355439e40f38712178c148836f02961df206dc36b0ba6179c17e87170c360e52059c29701ca168c14883070b9203c414b80e5195a0a442e083bb076a0ee4381870d0d06186c05985b1152616542c681a5057612443e680f306d60a7c39440b38e1a186c38186b70e121b44148830701e20a5c07285a3028617ec13780b30fae179c2c385d309ca1f3406d87910f3e09e43db8ae704e230fc3b540db82aa341c3db40b38e061adc341830705760af406d8abd078a1a7c1d783b70bce17442e986450fd60c9c3d5879104f2145c3e2883704e60f54059899c81b71c0c3418307057a0aec02086b70e021b7c1d789e9041a06a42f385d10ba6078419387890a2e1fb408b83d707aa0f643f386b9093e185c06d872a822f1c3430d87010dbe045c65c41e189c206a402082750ada0edc3c885170f5a0d4c65c84fb03c2160c654805b13910d4e1d783d707aa0f643d384190c26127c06d8724864f0d5404d40f59a2a1f72078c291052e039413780f1096a11fc41886870fa903c62d18cad0bf609d42e0801b0046207c18385c90e061adc078851d0b061e3414187a5013e30840c8808c81e3168c1dd83b90b6e16542e685e681cb0a5c0a1829101e203d40728d8b096a207c18385990b921c0c38686b70c3631bc18285e306a60ca461f8772860b1f941df87ea853f0c141ca40f5852e07fc14880f1052e0c1c2cc85c90e1a186c07a899907760ee4549832681eb0c1c0a180f5187e0a7a1a2c755077e1d72078c297052217045e085e301e20c9c0ff40f581ea1cc2193c32705ae1fa2193c4b90e9a0b5e1b58c3a83ff07fc41840f1852217045e085f30b660a5c13782d7064e03c45fb8cf706be1e5c14187b0864f20c413a83b9076e12d440f80f719ee12b43cb849b04fa30043e442d78b822f042e682cd860e16640dec1bd0b910a5e14885fb04de212c18385cb0e061c34341861b059a0c9c14b82d70fe50a5e18385fb0b820eec1dc85e315262f042cb85b10fbe20842d488cb052e1d8a193c5fb065e0c9c3f983890d390c9e1988d6b1b1e1f7a166c1430bf6212c18385cb0e1a186c38186830e020eec1dc83b7107a0efc41082cd0fbe16d454987f305ae0cbc19a8d210ec603dc189c2d105d61c1a16bc36b07290b3618385fb041a1ecc166839506da0dac3e581550fe50b361538307065e0d1419887630fe6178c0aa83290f961dfc13e87990a2e210c6aa829783221cfa148ccad02860a444028d9306e22fd2148c7fb0286200c13782d70ffa2a2c38087030d061adc14b86df0ffa0efc3fc85990ada0eec1d783b90bc62a4c1c485b50f9e0c042d087a302aa1eec16688bf035e1e2c14885e70a2e19f42e887ff0d12077c2a985f085af1fec2f283bb07720b5a166c32f064d09be65683bb077209bc3fd8803059a0dc440282d785ae2a4c2d884b50ff10b5e4028297852e12d43fc84b90e6203dc3a742cd84de1fec0a18803195a0eec1dc87fd077e1fe46c988050af22a2c381870b0d6e2a5416b85b515261f8468d87a306260cbc6b08d21031603dc166872d0ede1e2c03c8305024d0b5e65683bf0ff2364c16b4313813612e41af874e85af20145c982978f9e1f8469a875082ab178c5848385052e055214fc4a50ee509be6568143053e20c4183826f0626206c2ce85c90e1a186c16b43718b5635fa16bc2d707320cbc1b58b090fd10c4e418830707760ee46c985b110662a4c2cc87e90b922aa42ba426f90620c1c656882b077e166c40d8d931a2e172416f836f06da1c043bb87c30dbe344c2ad882304de20b214fc5fb053e0c0c183830505fa1e5c425873d0fba0dc43f8833705ae1a5435b84b5103e0c4c0e181c70f62346c41d43718b820eec1dc85e315262f042da8da4853f17ec14f82d7149e0e64197836d06d60dc43e587690f720d2c2f183290e910dc62fd829f07320dac5278ae717261db4689818d09590a7e0a186970dc61c1433685cb06e2050c41d83bb076e0a7c4208517149a1e5c2c285830f92176c1fa8a28853f1a3c1f88cbb053d1a3e553829f8f2e))))) (q (q (q (ReplayFast.packedGroup 6 0xedc0f080db039216cc6218d4f0a5606942ca85cd0286181415185dd149614fc0d4830b1b32186c33888e103820b7c40387b50fea2dca0e0c30b11c20b7c18f41a9909a200c3d887f11b3a0ccc2dd8acd16e5050e05680db039216cc13a8cbf07760ee400e81e11a9e16542e68c43034a14ac0a1842f0036008c2128027076e0a542b3850f03b206540468bc7038221343e4873d0a960dec03c83ef12d1036e00e80ad03c209d465f81c5028610bc1dd83b9084a06a43cb879b0f2a16cc6a7852b0b2a079430282950ace1e142a580da83cb17343ca82750bba1e240f282950f1e1e1422d837a83cb0ddc3c1827507760edc151878b14960c1c199853f16720e4a0f0c3bb076a0a7430285ab040e13da0d4c3b50052006c3c181cd0f2e1e1c5da8799069a06a20e4c1c5003a0ed4014801b03da07345da8602838b00740e2860a838f09fc14487ba838b02b40e285ab1b1e06540c98ab1095d071600e860281b7107421283b7156a036a0d8c27f0f3906a63cc879b0b9e1e1a093c01d024b0ea4305410587760ee417882f915f902e612c803b17a902b60568583084a02b420e8466815b050c1db81af038a198c03b81b1070e02b42d6801d07760ed400d83b90046009c2ca85cd0bba06a43058afd0af2161405c849101b21bd4548813915c22f4c28b84ad059e291c13681c71b3a215c10a8d1307720edc09281050935049654587010e162b2c54a8127024a16ec39385510e71071e40187e10f9e0ce434341a9870e02b42d683b9076a06a424841b1870e02b42d683b5077206c424841c58b8625fc6a341b1828606c406c883b00ee06a43fe83070b961c2c54a812102721cda0d4c0ad0036009c300852d010e082c1ad819301f102b6056801d0352181a0dec1bd106a20a43c041bd837a1ddc2628774837b1324265882283530ea404d41278e82071c3c040f58f2e1a1c3c340db94860fbc52040ad803a180c30380ad1066364442740ad876e0ee40c78195095a126c17b839101b602b46be883109921df206dc42d004e064c0c7814f07560e84150832f003a0eec1db85791842143c6c285290422070c1928cab01b60d041a787cc81b71d94264875a815b0eac65680771b12145c2cc83b7077200740ca84ad09360414056871c816714b40f28522803b007405980f50c1a0654257401d81b602cc20e80f50b82050c1dd83b9084a0edc233860d03520e0c0de805b038a0c540ca852306ea29340f2853f0be616542cb85b5035e12b403b8115024e20c441787d50f861ddc39a85b90b8e0a9c18087010e12324400e85710ae60fbc12b89c8824f072442387dd0efa1cf44b082ff024e194437841c98b8e1c24385801d152a258439d877b038f0c3409341c581b602cc29641bd816603d430680db192506c61db81af835e0fc41f7896a835f259c1fa8a3c822304fc29640f581ea036c05985c1028610741dd83b9084a119c08881a91b262bf440e8d8b08b628cc1988b09060906a621280b3083a119c06d8143076a0ee41db82f10a5a126c0d488b1111906a60a183b712360fc444b80870959044607a85c10bae052c06d80b302860eec1db87d70fb60efc3e98d93197e0a042918a4d0f6d03d62e085d70296044407a85fd0f9d052e1dd83b91b4504462fe880281eb036c0a180f51b2617f45fa40f5828602cc06d83bb076e0bbc2fe8c050ff62004384845b003a148c287853f0ae1036e05980db029603d42fe880081eb036c1b882b10166052c3f785c10bae2f043ed8111066203d20a5c11101b60dc465f85c10bae2f042d583bb076a052c144828703521e7c0e28786835303d41978b3a81eb16ac1dd83b501e9052e0a581430166036c1b885ab083a0ee421283b708ce1fec22d891b07e2225c0d48c79193d06a62d5815587760ed40118ae109ed052e2fe80da8223036c1b88cbf0166211c2d583bb076a17f44018289050e1e5c0e287b081eb2a6c0d284f681e7021c67840f1856e0d346b340db81b602cc30682b70036009c072c195032603e407984ae81b7036c07280f10faa12e40c9874a81e302cc07285c1178217cc1db80f1138636aa072c0db016617040a180e502221f3c5e085e30be61f840a580f11ad603d20a5c3b702a9044607280db02961f7406d80e50222052e05985c1076e2f042f9814b02ab045c605414b8b822f042f180b3028603c407a8349066e1e8208bc2e90622194a088c0db01ca35b458482d70f99039606d81110f9e02cc3ed81430fba168c18385c90e1a186c384801d0e021b7c19783bb0772039428a87d9022e161c2e987cd152616c43e984bb0e960d543cf8287072615dc16f83ef09fd045e19782cc81cb1f743ed83bb076e1e1c2958289149a03943db4111865e02cc0a180f101eb17045e085f307760edc52681e501ea200442387c70f2a09f407240f58b822f042f981e5076e0eec52685e301ea1eec3e487b90f0a327448040f58b822f042f981e501ea0a0413f878a81eb0edc1dd85c1178217cc28781d903ca178c07a88030f162404555870907ea00742bb40f581ca1fc43cb8303065a1a5c34c866d003a08041fa857681cb16641838d5d0b91036e05985c107760edc424884b0fbe2f0406d88050be60c1c072832f01e229340f287cb0f320a046ab8aa91a31039607280f18b660eec63981c70a5503962e08bc10be6) (ReplayFast.packedGroup 6 0x2cc6c98da68167008c40684d30046021c1da83b90922203440b84b90ea603dc0c9816d02f21fdc3048a53156e28ca043c41d084a119a011c3b7003a0ed451b841d084a008c2338087020a2a6405941058a5a16c41db81ad161a041432982f3032a2e5a043c41d084a008c2338087038d04162f981950c15008e20e842508ce00741da8a39004600741da81c4816700741da83b7111a242a011c01b004602346368b0f041e0724059815518f102ce0d683b9076e02cc0e6849b0036009c17881051b2636545e981d38326182a0e6c3b9076e073463d8b0c8393072400e8477076a12344f583c7017e266a091c8470fb6048c3af4155891a05520e6c5f31635072620e842508ce06f20e3c01d076a06f40e2c3f312c906f600e83b5147106b66a383b50772162c24881ad076e0074484841d084a04e4233888f07e624320d6c813003a10bc1da84250b86170463488111032151c48b41a9803a0ed46c0419189a629b200ec01d0389062e21d819d18360f7a06dc43b0cd6117200ec0db035a15e400e84650316181c5c98415039a06440d4809f02f606f20c8c0db032203c20e0c035191106f60e0809a831706b406d801d0c0e119420a81cd0b0a128c23b805b0af214841f6856d083a006c1db826d0316065c050817d044e28fc0e38cf503922edc0de8035127d072602d826d1466290c4dd81c90e91071e1db8a3f00b6071c6a681d311a2290a0e9c05b1a95071e1db8a3f038e26dc49d8035176d071e50d81bd88be30945db418b838e00a400d818b013e05bc0bd817703a2294c39881bd0ece1e444d9817f13e507260d680db0f960d2c3dd41c7838a146c00e41c581b606b430641c1835a036c6b587e10fe60d243d041bd835a036c62641ab83561f620d6c1ad038200742ff849d031e06f20e0c19301b606b400e84a3093a070430183a90136071c3ab87610e421664391870b152a0724529874d067607143a541c9885a009c5848152838f026c21683bb0772009c1a781c702a62a4c2da84b90fa9071e04d834114a61f9c3f4818f098e1db20e0c0db109600740d680db09461cfc18685cb01b606b400e84a30e7e1274413870b152a07043ef81c58e62036427541c181b600740d6849d104e128c39f810b0246064c3b14123861a048a0d6c0db032603c2073c75501c61c84073874a829f1ecc0d6879881e303c44108763096e20ca078cb871af61d5206dc0db08260072072cb2903921e54143878a81b703c40a7860b01b600741dd802900360ee465685210a3603941b2836307162bf43c888e681cb007428d8521029e036c1dc83b701ca073404f8177032205bc6ca84a909360cac1758d09038a11fc0e0414f8326036a093c1a503b20d6c3c840db803a049c0e984a10036127420e80a101e2009c00d80fb085a344c0a781970722036c1ae865501c6071a0e9c01d024e02fc05780f107da074c0de843d02fa0634375856d08be12a435e86bb08ee1a8452e8bb7196a0004052893e83a7049c0608a2901e20edc00e8127017e02bc1f681bd02fa272c51e8925125225ac2238a61006a18dc31c863f16fe1a8431186ad0a6207dc0f983c10786158c45e4127824e007420a81cd8b0a3082093c0f119fe049a0e4c28304ee1eea0e3c9d702c6026a0e0c0290036074c0e4879113b5049e0e3801c81e303c42e085d70296007420e80290036049c045851f03aa07040e6827503c907360e0801b01e217042eb814b00520074093851f03aa022c20e81cd03cb026c6108a59014205bc6c283570391073604583b7053a2c2416e81c986721f846d087cc824f070409341c7882a30820e0c5c107760ee43318afc824f03c42e085d702962a140ec87910bf60eec1db8525149a2c2404d85fd05460ce410a8a0d03821f82078c5fb0b82175c0788127013e03946108275053232fc5868d710491049e07885fd0b82175c0a5801d024e16b4013842d035212840c6814f14a607140e38831096e1d820e3cc5d0e1a186c0e381c90e961f3c3b5833505b107266cf87fb096e1d3a0e3c76d0fd2131c3f341c58fa61f946cf87f883530ee41db84a91a8a065a093c5d70bd903c62fe85c10bae052c00e83bb07722bf42f58365197e09d402d827505de0bb4172832f083a0eec1da8415019633d427b821104d203c401681c7116e1e12078c8470fb62a6c6bb883881cb105400e40db8e861de42648764815b02b440280f10f9d02b605687df06861eca056c3491acd007609380ad01b6161400e80e51b1e16ac2c1841d00363084050865d1b3612ba072c0db015a161400e85ab0b0614746238029003607340938c21013e0392093c0db015a147454c40e581b602b42c2801d0b560ee41db8ab1193d007620e8425156a0074056812701c9050e40288030f161f3c3d181ab01e22a6a072c01b004e03943034127815a310c6c7801d0046181c0ca8b0f0285036e00e80db0c05045e1448b3c81b7071421781c9015a16ac0f28a850a56036c093801d004610941db81ff0ace045c1688c4f035107fe20e8425156a016c0f5826906fe182a0f2c1c9076a2ed20f0c31d0f4107661dd83b5151107260e480ad003a0eec1da8a890c05072606d81c5003a082c0d4c1a90c1507060e08a9b066236820e0c7db050e1e7a0d4c41d084a119c0a1cd851841036e13a8cbf038a02b400e83bb0772)) (q (ReplayFast.packedGroup 6 0x15145248bb681d702940eb40e983e61b5a073c3f30cf2008a072c03508760fcc58f8cdf0a8a2edc5b286bb0d7e169423f84d50d52188c2728c4b15461b7408583090341038e12f8a5716c1038625780290959029602c84410d761afc52e8623014e02946328be104ba096c0848a68816709540fb8229051902b62af8bec81430aac156860e813b0de40848926811705fc225816114bd021e2da8a9e80fb024c2598b18805316c4592402781de000c075402387e6241200ec4770791006e0598027004601f400d851f0a3202843d6401b80fa009c011801b0a2603d43c980230a2620fc3d6828507da00741da83b7122a28dc51080291a1628ec05d89c719ca22f2014c01d076a310c0d58a12803701f400e83b50052006c29281d1010e284c3c8808b0c060c3c1da801d1426053c1dd83b7149a02745108cb701362f4411780e6813b08a43d781b10f05022e03e80870a4a00741dd83b5076e181452680e505462882043c07d003600a40e88525123a008c1f6801d085e0eec1da83b9084a0edc0438911146e284c57e81270f22026c67d82e90a1e159c08189c7045e099c3d78783022e2882043c01b0052074400e83bb076a0edc2eb85fd149a052c07282a30f22282a03ecd0d044e009c01183ed003a0ed41db8087037a02b451b89651a66017435586af0c56189c31f8b051336027c07089eb006201fc03e811d018202bc0918a21138e09fc5314087803a0ed451c83b5076e007451b82af044e009c011841512ca34cc35586af0c56189c582899b0116284c04385af06b635fc305408b8d5e18fc1da83b7003a28dc20e809f047e288438a8089815e271a043c3b5076e007451b8023082a259402e83ed18262d3c510402780460fb400e842f076a10941db84f9004e066451b8d0d1472021c6c7852501160a6418881c312ca2884509821100ba304c0f186230aca1afc6468a3a810f021c04487b30f62166400e83b5004e28e404e87ab09aa03a4271409d803a0ed40cc87af122a0abc0118c430a3e069468587831476077468f856f1089022601382af0b5e35fc04384f9003a10bc1da84250332158451d80891b1e0d8429240898f5e151c3da4027810e00741dd83b507720224071809d122224540138afd013e05cc04d8a010656078204ec08901e2027c013c023003a0ed44cd865909f20ed400e8199010e02240ab80f70a4a243c1db8a37122a244407185bd00460fb420e83bb00361094013805d005e0274316862300fa046c07f85b109ee06946858a3b088a09844e380bb144235cc55a8a3881ef0ed41db801d146e008c1f681ed0116259402e802f0e320272078c0e301b2021c00e87b10f3e1ecc2cf8c050d0e1c24381832f1ace1ccc3688683057e069407889d30f5503c61da858d06f9038e04484f9003a0ed40cc891113d6038c29280f106e2074a078c1930c19039e3d284b50f51038e1da801d076e28dc0448157010e008c1f681ed0a3e022c4b2803100ba01fc310862b013a266c04f87b10f561e7c26a859b0d02357a044c08901c3008c00d80270202128c07c4089803a0ed44f5802307da007421683bb076a0ee401383b71222245451b80e3023602244b2803100ba01f4310865b01ee03c457e809b02d21d2c3aa80e117c6334450040e3876a0edc00e8a370332021c27c802307da10bc20e83b9084a35940718d9509222ad420a860d0b6228e44b2839105361494018805d144207b403f8cdf0c4a15bc33f828b1475038e07180e681ef128c01140e98d6a2cc2056c4150045021e27c80870143089c00e841d076a006c0cc8525015a284c117809b1b0e05ec05040ad840e0ed400e8a21044e107400d8cd7045602840bd809a810f03a40f68227003a10741da801b01ee03d40568a85010e04140a1860d06b20e9c0d44143803a0eec1da83b9122a2bf2043c087044e03a40f680f501ee13e400e842f07760ed41dc8425108e0a140a183710ac221342a3891715fa28ba0a1c01d076a026c51083a70c19021e056822701d207b407a80f7004600741da832f020a211c14280871af224545108d0b052a28ec2a487c8810f089c07b832f020a211c07481ed01ea13e400e842f076a10941b88561010e2132082c0e9015a06940ee830b18a6089c07b802307da00741da81fd1ade0a145df8d85100102b611380f701d20eec1da81d90b1a13dc6218597020a0cbc056837d1ad104160aa81430209055600e83b5192e1f720a1c28503da089c00e83b50616347c386861b013628841d3839b028504164238a9d0fb503d61dd83b50036163c6a884f681d3089c01183bb003603dc074858f18e6147c6a840e98046147c0aa83bb076a1e643cb8105013606b427b8c430b621e1c07a878d0e3e03a42e987450f120d4430641ad8f2a05543cc8105013600741da8915044e008c20e801b150a342c5e08a3b0b9a152416687850f160a541ac81a98142335a082c01d076a1e540aa8799122a008c1dd83b9069a0cfc3c387890b66310c5498d0b0209055611384f90046007421783b50036109428d81d90a3e35443ca83710ac20416043879a81ef146c011c023016700741da81988047008c1c340878a8e28ea011c01d076a008c04385970b5a16c42da848d102e205440787d106021724384870313d61b4435b84e709c60ae42c385e6810f008c04381a9101a) (q (ReplayFast.packedGroup 6 0x39424988b08283041401e814103560fb4269813b00c210ec50985590c52297435486b3014e09340a94141882204ec2698061087615e465784ad095e124c23b83c713c21564314862b0281054e2bc84ad09260392082c1050293008c4cb4105807a06ac1f684d3004604144cd414194ba2dd408ec6ab0da60392082c3d3131e04ec65784ad095e260c237849b09122cbc175811505a6262c2348c850496233c04d40e587c2133427c8174807b00f44ae80e5007a255c38d855881cb00f40118936807b00f429f83f301b630a401783f300c210ec1d986bd0d761afc08e862b14ba028431188d718a1036e01783f300c210ec07280da81f71af435f862b0c462c141428b0081cb30a426986bb15a2297413d80a681b700bc1f9843b19ba075c5dc86bb04ee317a01ec3f30a7e008c01e8d63007f008c4c7403d82e62632011c0bf018200f40e28023007a116405789c7008624fc07d8140804700f40e28023007a069406d80e5035600fa072c9eb1296279c0d480e4807f30a435e86a1173a256447588e9020900f60118b0707da00fa011c0c1007a008c05f81c481d3137c2a740cf922612b201ec0bf00460fcc074802307da29441f980db014600b44a5895d029200f40678950829325740b78adf014610dc027889f048600f447684b1019a0c8c0a9403f9656008e01f80c1017e02bc33c8022824f049c614403f818200fa044c0c512a500fe0a4803f02de01840ad808915be089c0de8a0d01c628aa0dec061037a05cc50e408981b602240a4806101b606f44f88d05147505260ad853f029230a20adc0bf040102264f38d051441010e52a89bc807b0ecc4ab893f007a066c38a8061062d00fe060815b008600fc0448b2b144102260448b2b1401022605f8b2b011105ee0bd8d5a81130224067843b0766018438789650c6e00c432d8689043a00420eac03d02d208d415c800d046a0ae41e8415b808600fc0ad8a2113f605742068cfd0cbd071e5678c8a82b706ac0ad80af1361056e0d58043017e056c05789b882b7033c01e819b07d203a6057893e8087010c06d80af1359010e47180db03b900fe0608043034a036c01f8d3b08b2016c4f380e9135900fe02180db08b2016c01f81fd150626c201fc1c7007e2e7423f80cf02ba056c34f86a50136296c325867702f6090444880ed06d2130a0e3c0db017e252a021c0431a76036c4eb80db032202ec4d640438086071c22c81d5173a1a9c313805b13ee26c463389fa83ab036c4eb41c788760ecc0e38b9d08fe033c370869f11ba296c10e41c781b6116402d81d4836301840e340439a76010c06d89d701b606c405b81d5832226b20d8c0db1295010e02180db03aa06c469d89d0836306c406d8191016a26a20eac94d0362251a021c04308b2016a021c1d501b6010c69d89a48087036c0ff813b09a630a436686bd134e1a8402083c108ee010a0ffc9390363134c0d841d583222a0c06d81d502761c5431c86ad1812322a0fecb9d13ad07565ce894281d300d46708715196a0f0c31c8a5d0b4a188c35686bb01d231920e9c1d5033903fe11a809a81b702fc06080db07de0fcc0fe40db83a603fc06d81ff040306ac4ae41ff8a7e039661480350d7a1aec08e86a114ba1aa40728cb50786298c45e847d1685074e0e980fe83fb30444b241d3982206ac51041498d76047452e8715141903fe07f80af182207f207fc0db0a7e116407f805b028330a44de893f01de15b433540ff815e30444e34023937a24fc01189b881b702fc07f80db12dd03fe06080bf1822036c22c896512ba016c0d4893e81ef03dc01a805d07e610ec22f8c3901fe1aec0a08a6c81b70fcc5d380da81f70fcc2b78c8d0d761afc52e862315d2008c07289c681b7304451d80db015e273a06dc1770096036c0608a2a81b710ec01a8135126224b41f983b301de33842b68cb508ee11ec07d84a901b628240668493028212dc625861f0d56008c32d8689029217540e940ef806a2d9466f81f701dd07f61f783f3127907ce123821283bb1c544f341c587de0712013c11b004d03be01a83f30876337c0ee80ee83cb016c51d41758bde10a209cc13901aa05d457b41e39132107c48141e18b7a16fc1ed41d98a721a220eac0230282187a0e9c3c30782169423c84d6837717cc30440d780922e14245813909be06ea00dc01b01ad047e00d811e8227006c08941d1803617620e6c01b086100ae00d802a830b018421d86370d561af40c241c98c5619d453541bd8ade06f20e3cac90dd906a622081a883870ecc2aa8c28837b096461c41b384b2088c30a863d17b506c61f786cc835b11fc25f41ab91c61c520c8c17f0321051e31d814683532ba461186688343134c260414394ba1aa40a18c0e82e730a408ec03300ba0ecc35d80a10d76047435485bd1a6505562698ad0829f00cc35e86bb0d7e1a8431183c3078201fc0d386ee829708bc0714143898e312a093c43b07661aec52e86a914c634cc2a68644824730a408ec03300ba10ec1f983b30d7a1aec35f8a5d0d52188c5318c0f1a66312c03f81df06f2043c0fc868d0dce13f426c8c54822f00c4008410b89a628c2082c0310149040602e8a5d0d5231f468e8d3281ff2d940ef83f319be2a3c18481b281f315b41f988c881ef15b446440f598062b5431b40f180660fcc118854081df) (ReplayFast.packedGroup 6 0xb404c803f007a008c21d816100d60fcc0178cd702a901ae028893d111e253c04881871766035459984271a6204ac099811f00d5042e01f816713d504160788105020300fc01d83ef02ae026401e843b02c2040411381e70d4e189c5718951020f04d4599410587de00fc22c8ba900b626b2081c05d007e0fbc0c585bd020d040647f8ac681e303c401f80f501ef0fcc6a18b5c81eb02644b240f1807e00f41f78d3908ee07ec01f83ef01322ea44a588df007d02260b58161011103be163817918c103ae5c5803c81cf120c1e540e582ce26b2067c22d15d90336279820b162607ca05bc20b124102765a984871639026601e83d300c902264fc8b33013501561038920807f008c02a803f07e6022201fc099004602740308185038630a429786bb14ba298c376821b1316027452e8c0f02fa018401f805500460ecc2c08101179e17cc2fb84270de62d8c06681171305026604c8054813b03bc02a408189a612f202ac0550046020404e83f3007a069405b88a1114603dc4c840b7810202dc04e40558102027401f803d00aa14ec279840d19b22e141e68483091202dc1f9803d034a008c47988a51142228c4be8595006203ac210841b0ada17cc08140b787e606aa032c047041604ec20a808d00ca105409d80cf00c5027604e80810046265c0118937133604ec20a83ef0e2a18e435681c6813b00f4279840d007e008c5f289368103008c4bb808107e600fc01e802308b2027409c899a813b00b429d805509e6103466c83cd116a2e1423b8b8d083e260c360815702ba05a44c5809b06462f7a040c02301ce24da03fc48b0101010623e84790db500fe01189a3007e010401180f512ed010601180b7176224da01fc03f0046265c4bb856f028100fe01189971a7a15bc56b403d807a010401f403d81ca03c401e803300ba0fcc21d83b315060f0c04e8a5d0d5202840a18a63181e29dc0ce8183030216f40ef86bd0d7e1a24311854d00fe17c40fc82e2813b0fcc46a403d81e2039401e8041020a042c20683f3185200cc02e83f304ea10ec1d986bb0d7e297435480a10286188c5318c0f14ee328c03f83ad013a21fa085c3f3004622a44538122820b0fcc09340f1807a0104077c023017625da072c041007a02660118089818a24da020c03d00820fbc10c40418082022401e8099018a255a04cc02f07e610ec269810b185228b435e811b0c562d745ee89e102ae2bcc4fb4089808200f404c80890082236c46c803d087603144a983f3190230a2044c04111b6236401e82751aea022204cc0bb1369010607280410462039401e80c500720264314827500c20ecc071819b12de183c2be862914ba303c086896f113a298c126862b01dd01061f98231008103be35e80610766028421d808b09a6305c661811d0a6e14e424a846b0b12190c24083c681cb039407780f10ada2f2c02e83f308762392077c0ef007903e61d68b9681df02ec062893e81cb00f411880e5018a02ec49e40e587e624ba020c03906e500f6011803d01de03944c6814912e2008c020810502b603e449a4105804610ec1f78d4d020a11dc23f893512fa35040c88984829300f407780e50046263405a8935020a15b401183ef016a232449a4105804610ec1f78b1f1a9a1aec23b847f0d5225f40ba8c4a81cb03940778a0c81cb00f411880e481df03bc082803e81df00f408280ef0ada05240b94175826a34fa0b9c3ef0046116449b81390cd6074a0a4c1490079056e1f7813b00c629bc636414987de010455286bd0d420b841e040ef829200f4082802301de24dc01e843b07de01041708bb68293333401e413980b625da082c03d045a03961f78d48807b039401e814881bb3154664403d81ca00f451580e501ba0414206895d027232bc4f3413980ba0fcc21d8167185a1bec314862d0ada1aa4311889281bb0394506810501ca02d44de890701b90416072803d144604145d88958820b0394505803d1446008c4c8843b0766336c269813b0c5218ac3598bf90d7a11842a18c09099903960728105164e0394082803d027215643148a5d016a1c544e74139975625ba082c0e5007a041450a813912a615bc05a89b50283340c574413988760fcc0178d22820b039401e8a1d027202d4082895708760fcc691413993722ba431b862b185a32bc4f040e5807e00f421d83b3051e008c4d1403d807a039409c8141016a271a0a9c4150276054a0a0c14112b2282c01783f30876134c6754153895a12bc2498477099a12f42f785e5163505065098bab12c904e6072803d0272050405a89bc8283283401c895d02820fcc029848b026a30a423d86bd17d627ea0a0c43b12ba279c1f9810a827300f40728139027602d42068caf095e1bf44d6413981ca10342698139175608dc657894b078e13b423b85e5095e0654578413989a610342bc8caf0272255c1f9805d01f703ec61441398876220466383f312890416017895681cb00f401189970046039c072803e81cf02d44bb40e58046039c49b40dd807204e461889fa81af18a4616403d8282041401e84d301ae282c01c8673082a018421d80e481af018401183b3141a00e404589fb027218c431486670276283401c84d3048a1b640cd860f019a035c4f383c701ba214a09ccc2d0476279c09c809a81cb2974053824d0af2018421d86a90d66)))) (q (q (ReplayFast.packedGroup 6 0x32c11c83fb199625bc0b581d305b62874004c477001102b633180ad019502de0df89a2815b0fec1f583e5192a140c24b81c4813b00140418663087a118435e86c30d7618ac33f86b3013a032c04d83fb087a1a2c0138937049a074c642824f131d0276002808301960fec64a8493087a118435d86b3099a17bc092408389a60012013cc95099e2d32006c60d015a182a002c00d017e00344b5809d044e02dc0a18a3d088625ac51e805d143607dc02784370cc624ac65788ed081a27bc2c9859114a2197c0e284df08ee28cc0b482b901060014355866503ba192c01384ac828725ac50d804f086e023c1fd8a510cbe13a42d883fb03ee198c4958caf037e120c0ba89ef148607144e58b671466020c31b40b79656003204ecadf015e055c0bb816f139627bc6698a04801b02744cf8a1b016e050c2088049147a267c01c82370cc624ac05a813b18da32bc03189cb08de27bc23b855900c2022c24d813d0c6218b450282f5022a2d04333864908d207b40064143947a110c50d82370cc625ac02e81f7160a18a431686a90c46073c0da83ed02360024256848303b902de4cf8a1b016e15643188615166e169c52140eb827603ac63640b7933e286c11b896b160a02dc0a189ca816f267c50d823712d62c1431686490c62199c0fb80390cc624ac1fc8c9507ca125c0048caf0a06071423b89ef001b0034519409d813a28f44cf81df016e25aa0efc1df195e27ba04ec99f0cc624ac09483fd03a6107c210896b13961374017844b00b2022c50281e713de02745b18a3302fa05ac52f41e78cc630b43148a5d037e2d9c52141df805e13cc61686290c5a103435486231242148c0f684f903bd074e094842109ba106c27983fb15ba0f940e6848909061424490820902a905d61f582b302e906260b582da82a3062419081508377120c5c683a915fa06ea0bac455192a0f9424f84db02ea0382014c04f056600a20aacd270b2a074c0aa41e18bca2fa20efc44300ba0f84152807a827b0bac09e8706801312bc08d812d0012137c2968a5914f9077624981d789360f8417582f709f2084429541d5971a12ba0afc483022612b2075c0630092059410280690b8a12640758aef0c1a07444768a870836057a0e9caef03a317d43054173804a05ca0c2c4030a0a231c29181ed09be06120e2c3a903890736201812d093212b20e3c12907f61434463821105ca06fa0e2cafd0c19070e023820b02c900a6047843708aa0fec32f8a5100de0f9c2818c950052127c277817583a2180c2ef81750399057e2018d27073e338c24b85090a062bf4306839d0746057a0dfc40d0d222de428284530026171424b8523141e29e45a241bd84da21ea0d8c50d007d06ae09880ee8353072437441a7889a29740df8bd8833b21b44448859085621a2082c4af020a22c20a7c403029e05520c8c49707c505460b8815081b7059c06d418b887e35ca0b9c01702e500a62e28028830b0fd45a3418197e62c52085ca250216264a0bac5c10bc216542398471095505ce23a81138226126a0b2c069080a2a5a0afc069029e10140aa415b9312260410f897482ab2f9c60682fa81fb123407e414f8b8a2e3a07dca3302d603ea0a4c0590896319431a80a6822f047408b407380e600fa0a3c16f15bd050e11b819b04a6105a0a0c4df15b104e60378bba82670eb40cb412f80ae2ffa038cbff00e2080c463412b82c62b92093c7130c51048e33c8c66823f07b403d411d82fe134c620411787ea0ec4019805909a630a462086bd0d7e053c0c081830d42188c65a83c318ca11e40fc81f1034e3072003c00714bd00ae022802a801b0ae40b2800c821b134c3238cc282170f1c4f140ed8076057a006c00d01d904162378490820700e401b89de820306c45728003173103ee0b1898881ef1bb44fa40f58e362ef2075c13f025d0286017808a813305fc0a3408984a608a433d402b812603540154083810619840ea403f985e159201ec02f08c5008e04c83f3004602840448c28804700f40758022807b02641f9843b007e0174011803d09e603d40b38c2d0df618a4316856d020103d607a80fb01ed040635486230a4e29da07dc09907e600fc02e80fb13cd03de07b80f5813200fc07a80bb01c903de01f8099005e0fcc21d86fb1772059c5504099813200f4011803f09e62e144a580f18dfa336203fc13500fd036e0b58948814300fc017805d07e600f40d2843b076618a4316862b14ba1aa405086230d7a298c0f08b0108be09fc2534089807e2c14017805d07e600f40d2843b07661aec35f8a5d0d52028431181e1058501ae103857d074a321a011c0f107e600fc01e80f502ae03dc011823d020219e45714023804603c407a8089007e00f408080db00d5040601180f101ea022408540f7807e008c07880f502ce05ac04483f30876018447d88f909a630a465886bb04c61afa044c03f005e01841d98a1f01120284269810281130fbc01f869f0d7632cc25b819c804700fc0788089007a03d40b5816102ce008c4e089af020e26aa011c0bb004503d607b803e81e303d4044c03f00760ecc044805d09a606740818a710d89022601f83ef17520264044816b1296040404d4023807e008c048803f01ee03d40448023007e02460b5809a811300fc622862b0d7a2a92035c1350111008e07881050216) (ReplayFast.packedGroup 6 0x15b402f801b003e26b40b3847f0219007e00f80470416059402f84410046006c041856d19de27b200fc05f010615b400d8045003e0ea42038b370276018c636810508ee11bc6c185b50c0e2e4c0a18366803f00ec638801e808b15b401d802316ee007e269866e8037006c00f8067003605e4098804500be020c2b6857912f20ea40cb817d00ea05940f686d9009625da03ac0231339019e00d805f01060ea4011817902620114656801f00c62acc23b806713920594460838f0c0e179436c8c7f0c5e19dc0404067875205e4559817d026231b408a8063090a007c022856d0882126c0b281ed0db2012e12980a8803704c4022805f010615b400d8b370096046404d809d12ee262c0d989a28037017c011801b1406026c01189c9133a094c076401b810632b40338ae10042006a033c09300cd01a6585809a80cf01140b68415013d00ae1658bfc803704c4022801b00560214033888b1a8e31aa02fc0bf1472267c03a808301e6018c23b813b0ada01dc04483d300d22c3c49289291396286c5218559046e34bc3148ac703ea07bc52e83f714e62e04358805f03061872044c0f300ea01944e58a3d1436022452140f38af2020a06cc0d9136d03ae0818559012e059c4ef4007846e2db41f6800681b303dc0308a16811b059c0dc8158803f04ec587801f0355001e12c856f0ab22a0431481ed14ba023402b8a72800705840a28003000d02e63148a5d13962ba451e40ad859203f2020c259089a14d411681c9148a18dc020408f939a19045034089846e02e2041c005001a28a465f80bf12ba01340118a27009e10dc269808f07f22254528865f13ce16c423b848302ea26f4044809b02d212fc04186c902de04ac4fd408991ee0222041c05909a6043425f87590d92069c0df8a2a809b257451484d3087a23c447a80431442045c08e83f5191e00d450689fb0d7a328c02686a102362e7465a8c6313cd003600280831452134c4cb843d197e008c51383f9015a2574065806f08aa00345dd802713f62fc4369400d87f2325424c83e511ee07ac577800c815b008c0758a26810728a465f8a211842008c0418a26811313a40e24087806a329a025c20b19cd004e6678aee800b0014009804b138e28e40118a3709a610f46418d2b09f207942b78c27130d012e51c84d3010e25940568a3b0146008c51b86630196044c0258088815b2d9c6118986811325940118a370806284c044856f1476114c282850d118e148c0c8821116f62baa025c023146e134c20181cd014604d45c18177091a012c0568113147615bc12c81bc815b25940118a37080624545098b5714b202242b78a3b0a1a2ffc1cb81e8811307dc02c843d0111021e51c8023146e198c0414041800229ca009c04109a610f402d8005015a008c6108013010e24fc06c89c8810f013407984d30cc6044c2018087006a0fd46708c4119460f0430c8882810f021c2b7896e81e7008c0d789671852047402c8ce10d7e280c5ce862302de34a44f6401380b6134c21e80ff002624fc06cc8fd07ea323c26f86bd0d7e1a843118b6f0281004e02d80ff00260fd4462818502462872009c1cd0806227c043856f12de114c46385051586143452c80f30a46064400f8013072e12bc5d28b7a810f134c21e8461110e1af436580d9129611fc0d68081110a055c04340d981b204d442c8121061a195c6cc40ff804606bc4e48a190246259a056c0bf015a02de0e18064815b0104331800501fe020e202813b095a07340318d47092e0444202813b1a8e018c0e68b371aa6081409f8aef010607440568179150d010602d89cb08960ec43318153016e02fc4b5805904a6029c31b8689008214d40898a42808325ac02c844b014e18e435686370d4200d449283b1035e28f40a48ad503b20f041e1804116f902de50d805b1396112c1d880bf02aa100c60f825303360a3c5b58a430a5e114c05b415592d606bc2b4415380b6272c225899f007604dc5e68bbd04a6290c51e862914ba2d4459b896a8223360c0418b7b0221050620186f6801312bc00484ac82271414229853b0806073446381910a1a148c10484f102a9027e09a8b83095a12140b9813d17a5020e30683830c0500262378112800b001405f8008800b00240028083013e03fe21e8023133a28642698559155a18a4317856f0cee290435984d3087a054a04fc41117de11dc10584f3004626742698c5713da04c457f8bd716460b1c1138189013500260418005001210dc44c80ff0cc610f4011892312ce27b450c84d3028230a44c383ed1482294432f84ef09d206ec04f41418d7629740578711139103fe58383ed087a02bc0118967139210e4614400981060014011899d12ce03fc50c81f7001227b40a08b848013008c4b384d3133a00bc21e8b7715a228641f6866300120f1a07fc02309e603c45c289ec8107020c05f80050cc6020c21b81c701fd050e0ab810c81ff0fec32f8483182a294427484ef160e050c2b78a1d13e224cc26981c5013f026c16a80ff057205a443a809f10c5050e23b84d3021a330c0ab86bd0d960204043c5e50c1a0ea40ca818f010e067443e412580b207dc07f8ca8816f14140d840838106198c07540ad8c162e5c1c78196813b10f42698cc3155a1af40e48a1c8107198c002809d0ade02dc056809b000a02742b780830cc6)) (q (ReplayFast.packedGroup 6 0x100c0188b78809b004422c801b04ea016c01c80f312810046008804d00b211041fa804718ed0136008803908b209d402d89cf08b203ca023c27508b215b400240398072006a021c3ed039500e621f84d3165a261a00fc1f71605006e00d80110029006e01c80c1003600e40088001197e010c0228937017624fc21e84d314f6252c09a8b33003d010e01c80110002010c49b80bb007624fc4a8812f0115010e0088001087a24dc4a88c1912dd006e00d80c10071006e01c80110002026c49b803b003500e6008895c8063015c01c40118062004400083bd08b20132018c01100020ef422c800d0ada011c1d489970062010a023c45907ea0ef404d8997008623d4478816b15f10046060800107ea086400880471a5601d2023c0110002008c01a83f5197e01144b988ad115630a408b80a4802302ec00083f501be0042018c44107ea33a2008c9a300020fd406f800112ee01641fa83b1002230a40d386ba8023016421f803507ea0ec422f8545176e021c0e086bd0d7611f423f847906121a8452e819f16b200440848d250c9a0474069401f80a625ba00bc04f086e114c1fc806514a2349c00b400b806600c44f0400180022574000804700160004510400b8002007c005405590aa21dc03c8870803f0fec64a849707ca142428180af003e32bc035805500ce018a02ac3eb197e061c02a809b08d22bf45fd8c3480c7007c0314055803e0154031c063198501ae22a8139169a06342578477021a019e61b8d1080c71af43158b5d132d01560b5897a801700040058055086e15e40e3400b800226f4000800b00c6134c4fd845916aa297404186bb1931018e0008055086e051c0948227145601640718a0c80ab116406540398926297435980a7099a09342b5401f88b215b4006400b8882007a000c00b0002005601189668003005400580bb0001005e23684f500f9000665f8001009625ba000c0c1197e24dc0008017157e00e449f40178a7e005a01cc95112ae190401c8c0680a7255c29a8cc0806f330c35d800394ba097c5cd8b3e8003000449b80db129600dc63a400191a610fc49f89370136254410b8ca502fe18a43648003012e0684000833f0131002e00a806301760304005805300a901961fc80e680ab25dc02a809a80bf055c0b4816313062bd44c5405580b2052c55f898e80a7002c029853504660fec21f8b050c5a188c017809b14ca019a00bc585002d002e0058052809305840b389d6802f0e9462d80f91892005a005c00b00aa01244bb4055805e10fc2698cc315821af435d862b14ba2c14372823101ca01fc4dc400b8a6a0fec02f845b0ada14d41d2853f001625dc53f825f18b6182c31b8bed0f823152005c45b0ada0e94032800f00160154582806b0c5218bc52e86770dca26c40f08c5a80ab08c402a853f1372097c62d860b17da1f02035c171005e116c2b68535087e2c1431886290c5a185452e86b30c460aa411282210dca0c6c2a588bb03c6134426680e502fa043c03840658a6a315459f86370c521b945ae8caf01c9014e0298065081a0eb426983f3076614fc29a8ad516921aac2b68d3318b6182c2a48bed10f1019603280b1133901960178caf00460192029c053004603044ce4053804600bc029806580d627b2029c02f00a604d424589c908f601640458a0280c70054060806300c9005e2f4801680e3065c08d807b11de219c22d886480d7059c63a406798b616141d6860b0bae2a1c2f684af09de046c08f8ad2802f0544698841f002d01964d1806509e633645c28477078e27c2032ca1d0462134c62d8caf0bca13b44f84063997e16041d68c49081a182c2fb85f300c613a4070812d186a080c2838ca080c716041d6860b0be617dc2068c491a5a148c096850103a9005e00b88ec80bf134c614880b0aa9012e22983f91a4e15f4282853d155e01c200ac0c1002901266818a7e808b114c2018d2704c900860ae8cd2802b00544cd401b82d631d200ac965002a02ec00d89c71746284a00dc023146e32fc51d89151879005600a899b12ca02ec010809b02d6006c5ae4021804628dc10380211475005600a823d1231005600a899a804315f44634015802a02ec4b289eb185a006e3148a5d0dca271a00ac0bb13d628ec616862914ba081c011857d00d609344b28a75118e2712003c04500361044024813b000e082c5878bef002a00840af40078036011405f80830ada001c21e8caf00c611dc011810b00962672003c01b016a04ec0228007017e03cc657806318da120c24d811508d2017c4ca8975134209640ad405f803601140798063090604ec636849b000e0ea408a8ab302ae11a465780b50206025c31886290c2a297404780d90b4e28a2025c4d300462ab466389dc800f02d4003804580360124041804502c9001e00380471451011628b851d15f6106c69b400780360124041840f000e059428b851d15f6106c5a54007817e001c03a899e800f006c041856d008a03cc09d8065004601245208a19000e2722022c01b012a033400d80f3195e03ac05c8a42803702fc00d8997008a006c02184150276020c2b6804b095e11dc1e389e68097008c5138cc302321aec32089fa808f008c5134045803628a200fc43f137d006e05f801f00b6006c00fc1990105006e00d805f01e602dc4bc83b1131e0a3c4d1401b8106) (q (ReplayFast.packedGroup 6 0x144400e4021801625ba009c01307622cfc06b4019818a0092009c021002603140638018802700841de8013005603244af4021877a004c13a8021018e25ba010c0070055005e0038048801f08b40178449175e2ef40078b9e8017004c66280170046004c005840d00920164010803d182a028402940218042012201fc1271859005e0798013081a004c13a8cbf0096005c009803f018a0124469803d185a18a452e8b910c5e19dc354844b02ce2ae4319804d00c601ac29f804300c2305c0688c5b0bca1b3c26185390a6e096c26384810d8e123c1f0403f802615f42798aba802f004c049804500b6198c02980430896013c21b80bf0182114c1fc850d00ca005c02480390cbe011c02c848903ee2c5c58c8adb0a1600fa022c01300a602fc060804900720f745958046807718fc5b44013802600ec05180c900e100ee0098403002603cc2298d2704ea32fc61e40138af2004a012c0c7000d004e033841308a20114009807b004a04d40638ac5083e108425784ad090a126c03982170076288451b8a01045a040201dc09b012a00ec622862900fa289c501806900dd00960338413002604d40bc80ad018e01ec01284af095a2d5c242807680fb29746158c0f02fe2542012c413084604d402880ef004a002203dc0c900cf020c02280a3018a00c40d780de808b019c02280c701861144051857b08262b144cd8937084201ec038899c80f700d41f88c2b0c3e1a7c63280e9078501de24d813d19d901ce0b68cce80cf0324022c04501e500fe01c80a304a6019c33d856d007d011606080528027004c02289eb00e600c44cd844b185a18a452e80c91a0101ce02280c3006101160228013006a028c03980c913ce01c406189ed01ea260a039c013008a01f4039857b08a2104c562841f084230b431786770c5229745d483f102ce11fc51a8b91098609342f2856516b6141c48f8a030c1a06040c98cce80e701142bd84510026028c064807100e62672022c01300ee028c03d805301e6198c06f8045035d01ee06080f280e70fc403988b2802701ec4b2807b0026259c03f895d01022f3449b408180f6030c024407f80f60324024407d886a2f1203dc0c7018a03ca009cb3712ca2cdc03e801300fa2cdc03d89368027252c44d845307fe349c286807f02ce11fc616862f0cee130c2bf8ac50bca107c3068193002501fe046895080fb2cdc024407b87fe10d45624079889e2c8203acadb05620532039c447076619142978bce8033001c00c40718af6100421084510a0a01cc679406f994a2e62002c56d0009000e226800280db33543724033806601640fb8bc28003000407d406b8002040a033c001183d018e000892880bf0004521405b800224aa02ac0011465014e000899e809b00044924049800225aa023c0011435010e0008a3c807b00044f74039800228a201bc00112c500c60008a38805b00044f2402b800225b2014c00113fd009e00089d480470004502401f8002281a00dc00113e90066000895a802b0004508401180022552006c0011395001613a80048003000422c800b818a001a000c00b002a00440008023001628dc00680191656008c50c803303ee006c1f68a510cbe137c23b843d09a6011c230810d0d7a055c3308adf044e06da00dc023143207dc02784371482248c01681231392115c1148047087a2c0c12686f911d9006600880010046002c51b8019133a006c1f68bef091603c44f6401b9a862f2200cc0110002008c005899d16ee2c1431586bd0031003600880010046002c51b800d1656004400080230016006a006c023133a00bc2b7843f003e13cc11681c904aa0034067401f8046006e2b780b31431003618c83ed0cfa22ba005c00b001a24fc0088001008e330c0168965113e110400d896f09a61aec29e80308037002c006893f08820044000856f006d0036005801112ca003421b81290016255c008800b12ca00041fd8a8d07ca01b44b7400d80de002c008800112ca24dc006869112dd00360d480388017007c006843702520044000801f0016003400d80471865006e1fd8a5109be26e401981f7045206dc33386c30033011c661400d88b2004400082750196002e00f800b07f629441f285110051002e00f806f0d22007c1fd83e50022000413a8459001a00440008275003e002c1fd8c9517de127c22a806f091213cc5c28497093206941f285030a120fac051802d15de0064135814f172a04e41608247003600ac34d885f10ba216c42881db10c100661f582e707022bf412382d10031002e00f83fb07ca0044000827508b2002c006c5170019002e0088001008e10f400f83fb07ca13e413a86d9048a00f4005804303ee1424037845510de01345ca813910b61a6c0248026809b011c0fb887104ea02ac1c6886b099221ca021c98f0632287201ecb85026a14542888054803f004400f8000807310fc2b78043019d009e0088001134615bc64a83e50a060fac01684d319860f3c2f783a9092e33e200fc27508b20664002401b80220004023843d003600f44bb80110002011c01e84d308be1aec35983fb013609d422c83e5004e00141268511003e2b7423b805f0d81007e01e8275190a007c4c7401b977e28ec4cd802f03150046269804d0036011c0088cc30d760ec406e852f0046259c01c896f088200c6229850517fe) (ReplayFast.packedGroup 5 0x4001800500a5000e00180090036001a004c019001d000e00180f2800f000c01c4001817a0002002c0af0001000e05d80018006104c00288c3003a003c00680010022017409a84af088612b423b8493001500160038003002a2f1400240078006001c063800e800f004c00380010012005c0084001803e000c1ff800508a2349c0008264803f00140388002803b031c0014005800a000a009c0c30005003e02480bd0025002e01a83f11711001606480c3000e001400580c7001e004a00dc00f00bd005e1f88ba8802b10cc0064001800222e2009c001127d004600089c8801b00044e3400b800226f2004c0011359001e0008976800b00044e74003801a000600080c30005000600180c7000224dc00589a3000a266c003899716ce18fc2268008800f03240014005800224dc00180790002002c4d180030192265c5b386390d5a01642268409133a102c4c780330236160c01284ad0a66124c23781d68007000402980c10006008c003803900920014092804700462d9c31f844d165600c4004c53516d1000e01c800700461134024853516ce001431f80b316d2011c0bd80308003006400080111186000c00b8009002a004c510401581920002008c0030002004406489e68007010400440018002000c00b8009002a2e8c00d4015997a005a000c003002e00bc008800113fa009a000c003002e002404a801509162e840fd8000802b00bc4fe80130051000e00b802f0012005402a816b0006025a00ac01d0012005c00a8011001e00b200ec01d02fa007a00ac10711a62e8c0098014803f00440b88133026a00f200ec011007a002400b8a610c6e18ac582810711a602540098d86802f012400b8009026e03244ae401780222594461894a8027113429a803b0dc90026005801113e2002c02f800b002e2824010800b002628ec004801d143a15640648a2a803b05b409a86310c5219fc52e8a6102fa2d8c0648197083e0e445158a1d175a0944520856d0c210026010800b002628ec028816d020e2cd400480911889002606a816d026a318416282b51116014404980590c5218b452e86230d462984588817d07da2d7c6a380750c9e068c5f38008802f32f401040138042002c017805901160044009801f11862762009c01111a627c2001c0030c5100460098023002e0044225803e802f0324009800b1455004e0368011803a00ac00b80c50026299c0084013803a004c00b80c5157e00da015c01d0047002c02f401d803a031c010401d889a004c063896508661024064895d02ce096461686310c5218bc36a8a5d0cee2ba45398b8112ce015c30882930ada13e42ab84c9097e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21004 : (runProg 6 (evenMask 217) (s21004,get4 s21004 0) p21004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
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
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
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
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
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
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h47 h52 h54 h72 h80 h85 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s21004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1014 u52 52),(R (R Z7359 u54 54) u118 118),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u116 Z1850 116),(R u128 Z3305 128)⟩,⟨⟨(R Z166 u8 8),(R Z5770 u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1210,(R u46 Z2136 46),Z3563⟩,⟨⟨Z510,(R (R Z6522 u54 54) u118 118),Z510,Z510⟩,(R u27 Z1398 27),(R u116 Z2621 116),Z3858⟩,⟨⟨(R u47 Z742 47),Z6909,(R u47 Z742 47),(R u47 Z742 47)⟩,(R u91 Z1585 91),(R u128 Z2894 128),Z4252⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7649 u54 54) u118 118),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 Z1892 101),Z3352⟩,⟨⟨Z298,Z6053,Z298,Z298⟩,(R u72 Z1247 72),(R u108 Z2258 108),Z3633⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z6591 u54 54) u118 118),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1476,(R u116 Z2692 116),Z4052⟩,⟨⟨(R u65 Z859 65),Z7014,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u128 (R u80 Z1642 80) 128),(R u57 Z2951 57),Z4324⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4700 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1138,(R (R Z7794 u54 54) u118 118),Z1138,Z1138⟩,(R u37 Z1962 37),Z3401⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z6197,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,Z1344,(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3692⟩,⟨⟨Z619,Z6746,Z619,Z619⟩,Z1510,Z2807,Z4120⟩,⟨⟨Z918,Z7118,Z918,Z918⟩,(R Z1734 u38 38),(R u121 (R u91 Z3038 91) 121),(R Z4395 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5099 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1167,(R (R Z2035 u8 8) u38 38),Z3489⟩,⟨⟨Z469,(R (R Z6389 u54 54) u118 118),Z469,Z469⟩,(R u27 Z1376 27),Z2551,Z3786⟩,⟨⟨(R u46 Z680 46),(R (R Z6836 u54 54) u118 118),(R u46 Z680 46),(R u46 Z680 46)⟩,Z1544,Z2853,(R Z4180 u124 124)⟩,⟨⟨(R u27 Z956 27),(R (R Z7212 u54 54) u118 118),(R u27 Z956 27),(R u27 Z956 27)⟩,Z1791,(R u121 Z3143 121),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4560,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1030 116),(R (R Z7395 u54 54) u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u108 Z1855 108),(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨(R u72 Z185 72),(R Z5848 u112 112),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1219,(R u108 Z2157 108),Z3574⟩,⟨⟨(R u27 Z518 27),Z6536,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1402 27),(R u116 Z2630 116),Z3862⟩,⟨⟨(R u80 Z753 80),Z6924,(R u80 Z753 80),(R u80 Z753 80)⟩,(R u91 Z1592 91),(R u57 Z2929 57),Z4268⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4648,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1096 21),(R (R Z7664 u54 54) u118 118),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u101 Z1896 101),Z3372⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z6063,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u57 (R u27 Z1267 27) 57),(R (R (R u108 Z2272 108) u112 112) u124 124),Z3642⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z6619 u54 54) u118 118),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1496,(R (R u116 Z2697 116) u124 124),Z4072⟩,⟨⟨Z892,Z7041,Z892,Z892⟩,(R u128 (R u80 Z1648 80) 128),(R u57 Z2956 57),(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4716,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1146 u85 85) u118 118),(R u47 (R u37 Z1972 37) 47),Z3415⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R (R Z6223 u54 54) u118 118),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,Z1352,(R u47 Z2392 47),Z3742⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z6753,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,Z1515,Z2813,Z4136⟩,⟨⟨Z927,(R (R Z7142 u54 54) u118 118),Z927,Z927⟩,Z1759,(R (R Z3076 u44 44) u52 52),(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5174 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1195 u85 85),(R u57 Z2067 57),Z3508⟩,⟨⟨Z478,Z6453,Z478,Z478⟩,(R u91 Z1380 91),(R u116 Z2570 116),Z3820⟩,⟨⟨(R u46 Z690 46),Z6854,(R u46 Z690 46),(R u46 Z690 46)⟩,Z1551,Z2857,Z4200⟩,⟨⟨(R u91 Z979 91),(R (R Z7245 u54 54) u118 118),(R u91 Z979 91),(R u91 Z979 91)⟩,Z1815,(R u128 Z3188 128),(R Z4488 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4572,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1036,Z7523,Z1036,Z1036⟩,(R u116 Z1860 116),Z3319⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z5993,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R Z1227 u8 8),(R Z2168 u110 110),Z3613⟩,⟨⟨(R u91 Z548 91),(R (R Z6558 u54 54) u118 118),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1422 91),(R u116 Z2674 116),Z3868⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z6972,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,Z1606,(R u121 Z2939 121),Z4292⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4664 u112 112) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1101 21),(R (R Z7702 u54 54) u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u101 Z1904 101),Z3378⟩,⟨⟨(R u72 Z382 72),(R (R Z6090 u54 54) u118 118),(R u72 Z382 72),(R u72 Z382 72)⟩,(R u121 (R u91 Z1293 91) 121),(R u101 Z2320 101),Z3652⟩,⟨⟨(R u80 Z602 80),(R (R Z6703 u54 54) u118 118),(R u80 Z602 80),(R u80 Z602 80)⟩,Z1501,(R u37 Z2712 37),Z4088⟩,⟨⟨Z901,(R (R Z7065 u54 54) u118 118),Z901,Z901⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2980 121),(R Z4360 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4906,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1150 21),(R u101 Z1987 101),Z3434⟩,⟨⟨(R u1 Z415 1),Z6257,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1356,(R u47 (R Z2406 u45 45) 47),Z3750⟩,⟨⟨Z668,(R (R Z6776 u54 54) u118 118),Z668,Z668⟩,Z1529,Z2824,Z4150⟩,⟨⟨Z932,Z7176,Z932,Z932⟩,Z1763,(R u57 Z3110 57),Z4432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5323,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1199,(R u121 Z2096 121),Z3515⟩,⟨⟨Z497,(R (R Z6481 u54 54) u118 118),Z497,Z497⟩,(R u91 Z1385 91),(R u116 Z2582 116),Z3828⟩,⟨⟨(R u80 Z700 80),Z6889,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u27 Z1560 27),(R (R (R Z2880 u52 52) u54 54) u64 64),Z4216⟩,⟨⟨Z992,(R (R Z7290 u54 54) u118 118),Z992,Z992⟩,Z1822,(R Z3233 u64 64),(R Z4504 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4588,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1049 21),(R (R Z7536 u54 54) u118 118),(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3337⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z6017 u54 54) u118 118),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,(R u72 Z1239 72),(R u108 Z2205 108),Z3617⟩,⟨⟨Z560,Z6569,Z560,Z560⟩,(R Z1446 u124 124),(R u116 Z2683 116),Z3880⟩,⟨⟨Z830,(R (R Z6989 u54 54) u118 118),Z830,Z830⟩,(R (R Z1631 u16 16) u64 64),(R u57 Z2947 57),Z4308⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,(R (R Z7745 u54 54) u118 118),Z1109,Z1109⟩,(R (R Z1957 u110 110) u118 118),Z3385⟩,⟨⟨(R u72 Z386 72),(R (R Z6158 u54 54) u118 118),(R u72 Z386 72),(R u72 Z386 72)⟩,Z1324,(R u46 Z2345 46),Z3670⟩,⟨⟨(R u108 Z606 108),Z6731,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1505,(R u37 (R u21 Z2720 21) 37),Z4104⟩,⟨⟨Z907,(R (R Z7092 u54 54) u118 118),Z907,Z907⟩,(R u101 (R u65 Z1703 65) 101),(R u57 (R u27 Z3003 27) 57),Z4376⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5038 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1158,Z2011,Z3441⟩,⟨⟨Z459,Z6361,Z459,Z459⟩,(R u27 Z1364 27),(R u57 Z2499 57),Z3776⟩,⟨⟨Z676,Z6819,Z676,Z676⟩,Z1538,Z2833,(R Z4163 u112 112)⟩,⟨⟨Z936,Z7186,Z936,Z936⟩,Z1775,(R u121 Z3136 121),Z4452⟩⟩,⟨⟨⟨Z161,(R Z5544 u112 112),Z161,Z161⟩,Z1203,(R u46 Z2122 46),Z3525⟩,⟨⟨Z506,Z6493,Z506,Z506⟩,(R u91 Z1392 91),Z2594,Z3835⟩,⟨⟨(R u80 Z709 80),Z6899,(R u80 Z709 80),(R u80 Z709 80)⟩,(R u27 Z1570 27),(R u128 (R u116 Z2890 116) 128),Z4232⟩,⟨⟨Z1003,Z7333,Z1003,Z1003⟩,(R u108 Z1846 108),(R Z3263 u111 111),Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4544 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1022 116),(R (R Z7367 u54 54) u118 118),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u116 (R u108 Z1852 108) 116),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R Z167 u8 8),(R (R Z5771 u112 112) u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,Z1212,(R u108 Z2145 108),Z3564⟩,⟨⟨Z511,(R (R Z6523 u54 54) u118 118),Z511,Z511⟩,(R u27 Z1399 27),(R u116 Z2623 116),Z3859⟩,⟨⟨(R u47 Z744 47),(R (R Z6914 u54 54) u118 118),(R u47 Z744 47),(R u47 Z744 47)⟩,(R u91 Z1586 91),(R u128 (R u116 Z2902 116) 128),Z4256⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4624 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z7650,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u101 Z1893 101),Z3353⟩,⟨⟨Z300,Z6055,Z300,Z300⟩,Z1249,(R u108 Z2264 108),Z3635⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z6592 u54 54) u118 118),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1483,(R (R u116 Z2694 116) u124 124),Z4056⟩,⟨⟨(R u65 Z866 65),(R (R Z7034 u54 54) u118 118),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u128 Z1645 128),(R u57 Z2953 57),Z4328⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4704,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1143 u85 85) u118 118),(R (R Z7815 u54 54) u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u47 (R u37 Z1969 37) 47),Z3403⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z6201,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,Z1345,(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3694⟩,⟨⟨Z621,Z6748,Z621,Z621⟩,Z1511,Z2808,Z4124⟩,⟨⟨Z920,(R (R Z7125 u54 54) u118 118),Z920,Z920⟩,(R Z1735 u38 38),(R u121 (R u91 Z3040 91) 121),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5120 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1168,(R u72 Z2053 72),Z3491⟩,⟨⟨Z471,(R (R Z6390 u54 54) u118 118),Z471,Z471⟩,(R u27 Z1377 27),(R (R Z2562 u52 52) u54 54),Z3787⟩,⟨⟨(R u46 Z681 46),Z6840,(R u46 Z681 46),(R u46 Z681 46)⟩,Z1545,Z2854,Z4184⟩,⟨⟨(R u91 Z967 91),Z7229,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1812,(R u121 Z3144 121),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4563 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1031 116),Z7502,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u116 Z1856 116),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨(R u72 Z186 72),Z5922,(R u72 Z186 72),(R u72 Z186 72)⟩,(R Z1222 u8 8),(R u108 Z2158 108),Z3577⟩,⟨⟨(R u27 Z522 27),Z6538,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1403 27),Z2632,Z3863⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z6929 u54 54) u118 118),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u91 Z1596 91),(R u121 Z2930 121),Z4272⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4652 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1097 21),(R (R Z7685 u54 54) u118 118),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u101 Z1897 101),Z3373⟩,⟨⟨(R u72 Z334 72),Z6065,(R u72 Z334 72),(R u72 Z334 72)⟩,(R u57 (R u27 Z1269 27) 57),(R (R u108 Z2273 108) u124 124),Z3644⟩,⟨⟨(R u80 Z592 80),(R (R Z6620 u54 54) u118 118),(R u80 Z592 80),(R u80 Z592 80)⟩,(R Z1498 u85 85),(R (R u116 Z2698 116) u124 124),Z4076⟩,⟨⟨Z894,Z7043,Z894,Z894⟩,(R u128 (R u80 Z1651 80) 128),(R u121 Z2977 121),Z4348⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4724 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1147 u118 118),(R u47 (R u37 Z1973 37) 47),Z3417⟩,⟨⟨(R u72 Z402 72),(R (R Z6224 u54 54) u118 118),(R u72 Z402 72),(R u72 Z402 72)⟩,Z1353,(R u47 Z2401 47),Z3743⟩,⟨⟨Z647,(R (R Z6761 u54 54) u118 118),Z647,Z647⟩,Z1516,Z2815,Z4140⟩,⟨⟨Z929,(R (R Z7149 u54 54) u118 118),Z929,Z929⟩,Z1760,(R (R (R Z3077 u44 44) u52 52) u64 64),Z4416⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5193,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1196 u85 85),(R u57 Z2074 57),Z3509⟩,⟨⟨Z482,Z6455,Z482,Z482⟩,(R u91 Z1381 91),(R u116 Z2571 116),Z3823⟩,⟨⟨(R u46 Z691 46),(R (R Z6860 u54 54) u118 118),(R u46 Z691 46),(R u46 Z691 46)⟩,(R u27 Z1554 27),Z2858,Z4204⟩,⟨⟨(R u91 Z980 91),(R (R Z7254 u54 54) u118 118),(R u91 Z980 91),(R u91 Z980 91)⟩,Z1817,(R u128 Z3197 128),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4576,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1043 21),(R (R Z7528 u54 54) u118 118),(R u21 Z1043 21),(R u21 Z1043 21)⟩,(R u116 (R u108 Z1861 108) 116),Z3321⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z5994,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u72 Z1233 72),Z2170,Z3614⟩,⟨⟨(R u91 Z554 91),(R (R Z6559 u54 54) u118 118),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1423 91),(R u116 Z2676 116),Z3874⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6973,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R Z1628 u64 64),(R u121 Z2940 121),Z4296⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4668 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1103 21),(R (R Z7709 u54 54) u118 118),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u101 Z1932 101),Z3380⟩,⟨⟨(R u72 Z383 72),(R (R Z6091 u54 54) u118 118),(R u72 Z383 72),(R u72 Z383 72)⟩,(R u121 (R u91 Z1295 91) 121),(R u101 Z2322 101),Z3661⟩,⟨⟨(R u80 Z603 80),(R (R Z6704 u54 54) u118 118),(R u80 Z603 80),(R u80 Z603 80)⟩,Z1502,(R u37 Z2714 37),Z4092⟩,⟨⟨Z904,Z7084,Z904,Z904⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2981 121),Z4364⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4959 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1151 21),(R u101 Z1996 101),Z3436⟩,⟨⟨Z429,Z6261,Z429,Z429⟩,Z1357,(R u47 (R u46 Z2437 46) 47),Z3752⟩,⟨⟨Z669,Z6796,Z669,Z669⟩,Z1532,Z2825,Z4152⟩,⟨⟨Z933,Z7177,Z933,Z933⟩,Z1765,(R u57 Z3112 57),Z4436⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5326,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1200 u85 85),(R u121 Z2102 121),Z3517⟩,⟨⟨Z498,(R (R Z6482 u54 54) u118 118),Z498,Z498⟩,(R u91 Z1387 91),(R u116 Z2583 116),Z3829⟩,⟨⟨Z702,Z6892,Z702,Z702⟩,(R u27 Z1564 27),(R (R (R Z2881 u52 52) u54 54) u64 64),Z4220⟩,⟨⟨Z995,Z7309,Z995,Z995⟩,Z1825,(R u128 Z3239 128),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4596 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1055 21),(R (R Z7543 u54 54) u118 118),(R u21 Z1055 21),(R u21 Z1055 21)⟩,(R u101 Z1889 101),Z3339⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z6018 u54 54) u118 118),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R u72 Z1241 72),(R Z2222 u111 111),Z3619⟩,⟨⟨Z565,Z6570,Z565,Z565⟩,Z1447,(R u116 Z2685 116),Z3881⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6998 u54 54) u118 118),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1632 u16 16) u64 64),(R u57 Z2948 57),Z4312⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4684 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R (R Z7766 u54 54) u118 118),Z1112,Z1112⟩,(R u37 Z1959 37),Z3386⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R Z6159 u54 54) u118 118),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,Z1329,(R u46 Z2348 46),Z3689⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z6734,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,Z1507,(R u101 Z2738 101),Z4108⟩,⟨⟨Z908,Z7110,Z908,Z908⟩,(R u101 (R u65 Z1704 65) 101),(R u57 (R u27 Z3012 27) 57),Z4380⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5073,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1160 21),Z2028,Z3443⟩,⟨⟨Z462,Z6363,Z462,Z462⟩,(R u27 Z1365 27),(R u121 Z2516 121),Z3780⟩,⟨⟨Z677,Z6821,Z677,Z677⟩,Z1539,Z2839,(R Z4164 u112 112)⟩,⟨⟨(R u27 Z941 27),Z7204,(R u27 Z941 27),(R u27 Z941 27)⟩,Z1786,(R u121 Z3137 121),Z4456⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5568 u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1205,(R u46 Z2124 46),Z3545⟩,⟨⟨Z507,Z6495,Z507,Z507⟩,(R u91 Z1393 91),(R Z2615 u52 52),Z3837⟩,⟨⟨(R u80 Z711 80),Z6901,(R u80 Z711 80),(R u80 Z711 80)⟩,(R u27 Z1571 27),(R u116 Z2891 116),Z4240⟩,⟨⟨Z1006,(R (R Z7340 u54 54) u118 118),Z1006,Z1006⟩,(R u116 Z1847 116),(R u128 Z3292 128),(R Z4528 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4548,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1025 116),(R (R Z7374 u54 54) u118 118),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u108 Z1853 108),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u72 Z174 72),(R Z5798 u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,Z1214,(R u108 Z2147 108),Z3566⟩,⟨⟨Z512,(R (R Z6524 u54 54) u118 118),Z512,Z512⟩,(R u27 Z1400 27),(R u116 Z2626 116),Z3860⟩,⟨⟨(R u80 Z751 80),Z6920,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u91 Z1590 91),(R u128 (R u116 Z2903 116) 128),Z4260⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4628,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z7652,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u101 Z1894 101),Z3357⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z6056,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1254,(R (R (R u108 Z2270 108) u112 112) u124 124),Z3637⟩,⟨⟨(R Z589 u44 44),(R (R Z6617 u54 54) u118 118),(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z1494 u85 85),(R (R u116 Z2695 116) u124 124),Z4064⟩,⟨⟨Z883,Z7037,Z883,Z883⟩,(R u80 Z1646 80),(R u57 Z2954 57),Z4336⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4710 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1144 u85 85) u118 118),(R u37 Z1970 37),Z3405⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z6221 u54 54) u118 118),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,Z1347,(R u47 Z2388 47),Z3696⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z6750,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,Z1512,Z2810,Z4128⟩,⟨⟨Z922,Z7128,Z922,Z922⟩,(R Z1737 u38 38),(R u121 (R u91 Z3041 91) 121),Z4400⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5141 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1183,(R u72 Z2056 72),Z3493⟩,⟨⟨Z472,(R (R Z6391 u54 54) u118 118),Z472,Z472⟩,(R u91 Z1378 91),(R (R Z2563 u52 52) u54 54),Z3789⟩,⟨⟨Z688,(R (R Z6845 u54 54) u118 118),Z688,Z688⟩,Z1546,Z2855,Z4188⟩,⟨⟨(R u91 Z971 91),Z7230,(R u91 Z971 91),(R u91 Z971 91)⟩,Z1813,Z3158,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4564 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1033 116),(R (R Z7509 u54 54) u118 118),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u116 (R u108 Z1858 108) 116),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z191,Z5990,Z191,Z191⟩,(R Z1224 u8 8),(R u108 Z2159 108),Z3579⟩,⟨⟨(R u27 Z524 27),Z6540,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u27 Z1404 27),Z2639,Z3864⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z6947,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R u91 Z1597 91),(R u121 Z2931 121),Z4280⟩⟩,⟨⟨⟨Z35,(R Z4656 u112 112),Z35,Z35⟩,⟨(R u21 Z1098 21),(R (R Z7694 u54 54) u118 118),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u101 Z1898 101),Z3375⟩,⟨⟨Z352,Z6067,Z352,Z352⟩,(R u57 (R u27 Z1270 27) 57),(R (R (R u108 Z2274 108) u112 112) u124 124),Z3645⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z6701 u54 54) u118 118),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,(R Z1499 u85 85),(R (R u116 Z2699 116) u124 124),Z4080⟩,⟨⟨Z896,(R (R Z7050 u54 54) u118 118),Z896,Z896⟩,(R u128 (R u80 Z1652 80) 128),(R u121 Z2978 121),Z4352⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4728 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1148,(R u37 Z1974 37),Z3432⟩,⟨⟨Z406,Z6237,Z406,Z406⟩,Z1354,(R u47 (R Z2403 u45 45) 47),Z3746⟩,⟨⟨Z665,Z6767,Z665,Z665⟩,Z1518,Z2819,Z4144⟩,⟨⟨Z930,Z7150,Z930,Z930⟩,Z1761,Z3105,Z4424⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5294 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1197 u85 85),(R Z2086 u45 45),Z3510⟩,⟨⟨Z484,Z6457,Z484,Z484⟩,(R u91 Z1383 91),Z2577,Z3824⟩,⟨⟨(R u80 Z698 80),Z6861,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u27 Z1558 27),Z2859,Z4208⟩,⟨⟨Z989,(R (R Z7262 u54 54) u118 118),Z989,Z989⟩,Z1818,(R (R Z3209 u110 110) u118 118),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4580 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1044 21),Z7529,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u116 (R u108 Z1864 108) 116),Z3326⟩,⟨⟨Z247,Z5997,Z247,Z247⟩,(R u72 Z1235 72),(R u47 Z2181 47),Z3615⟩,⟨⟨(R u91 Z557 91),(R (R Z6560 u54 54) u118 118),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1425 91),(R u116 Z2677 116),Z3875⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z6974,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,(R (R Z1629 u16 16) u64 64),(R u121 Z2945 121),Z4300⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4672 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1106,(R (R Z7730 u54 54) u118 118),Z1106,Z1106⟩,(R u101 Z1935 101),Z3382⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z6092 u54 54) u118 118),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R u121 (R u91 Z1296 91) 121),(R u46 Z2341 46),Z3663⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z6719,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,Z1503,(R u37 (R u21 Z2716 21) 37),(R Z4096 u112 112)⟩,⟨⟨Z905,Z7085,Z905,Z905⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2982 121),Z4368⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4962,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1152 21),(R u101 Z1997 101),Z3437⟩,⟨⟨(R u65 Z437 65),(R (R Z6282 u54 54) u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1358,(R u57 Z2490 57),Z3756⟩,⟨⟨Z670,Z6798,Z670,Z670⟩,Z1534,Z2829,Z4156⟩,⟨⟨Z934,Z7180,Z934,Z934⟩,Z1771,(R u57 Z3123 57),(R Z4444 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z5436 u112 112),Z139,Z139⟩,Z1201,(R u121 Z2106 121),Z3519⟩,⟨⟨Z501,(R (R Z6483 u54 54) u118 118),Z501,Z501⟩,(R u91 Z1388 91),Z2587,Z3830⟩,⟨⟨Z703,Z6893,Z703,Z703⟩,(R u27 Z1565 27),(R (R Z2884 u52 52) u64 64),Z4224⟩,⟨⟨Z1000,Z7312,Z1000,Z1000⟩,Z1831,(R u128 Z3241 128),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4608,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1060 21),(R (R Z7564 u54 54) u118 118),(R u21 Z1060 21),(R u21 Z1060 21)⟩,(R u101 Z1890 101),Z3341⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z6019 u54 54) u118 118),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R u72 Z1244 72),(R u108 Z2251 108),Z3620⟩,⟨⟨Z567,(R (R Z6589 u54 54) u118 118),Z567,Z567⟩,(R u21 Z1455 21),(R u116 Z2686 116),Z3883⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z7006 u54 54) u118 118),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u128 Z1636 128),(R u57 Z2949 57),Z4316⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4688,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1132,(R (R Z7773 u54 54) u118 118),Z1132,Z1132⟩,(R u47 (R u37 Z1960 37) 47),Z3388⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z6177,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,Z1330,(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3690⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z6738,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,Z1508,(R u101 Z2740 101),(R Z4112 u124 124)⟩,⟨⟨Z909,(R (R Z7115 u54 54) u118 118),Z909,Z909⟩,Z1712,(R u57 (R u27 Z3014 27) 57),Z4384⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5088,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1162 21),(R (R Z2033 u8 8) u38 38),Z3446⟩,⟨⟨Z463,Z6365,Z463,Z463⟩,(R u27 Z1369 27),Z2537,Z3783⟩,⟨⟨(R u46 Z678 46),(R (R Z6826 u54 54) u118 118),(R u46 Z678 46),(R u46 Z678 46)⟩,Z1541,Z2841,Z4168⟩,⟨⟨(R u27 Z945 27),Z7206,(R u27 Z945 27),(R u27 Z945 27)⟩,Z1787,(R u121 Z3138 121),(R Z4460 u124 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5634 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1206,(R u46 Z2134 46),Z3546⟩,⟨⟨Z508,Z6501,Z508,Z508⟩,(R u27 Z1395 27),(R Z2616 u52 52),Z3839⟩,⟨⟨Z724,Z6905,Z724,Z724⟩,(R u91 Z1580 91),(R u116 Z2892 116),(R Z4244 u124 124)⟩,⟨⟨(R Z1011 u52 52),(R (R Z7350 u54 54) u118 118),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z1848,(R u128 Z3294 128),Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4552,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1028 116),Z7375,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u116 Z1854 116),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨(R u72 Z184 72),(R (R Z5847 u112 112) u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1216,Z2152,Z3572⟩,⟨⟨(R u27 Z515 27),Z6534,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u27 Z1401 27),(R u116 Z2627 116),Z3861⟩,⟨⟨(R u80 Z752 80),Z6921,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u91 Z1591 91),(R u57 Z2923 57),Z4264⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R (R Z7657 u54 54) u118 118),Z1095,Z1095⟩,(R u101 Z1895 101),Z3359⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z6061,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u57 (R u27 Z1258 27) 57),(R (R u108 Z2271 108) u112 112),Z3641⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z6618 u54 54) u118 118),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R Z1495 u85 85),(R u116 Z2696 116),Z4068⟩,⟨⟨Z887,Z7039,Z887,Z887⟩,(R u128 Z1647 128),(R u57 Z2955 57),Z4340⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4712 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1145 u85 85) u118 118),(R u37 Z1971 37),Z3413⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z6222 u54 54) u118 118),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,Z1350,(R u47 Z2389 47),Z3706⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z6752,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,Z1513,Z2811,Z4132⟩,⟨⟨Z924,(R (R Z7134 u54 54) u118 118),Z924,Z924⟩,Z1758,(R (R (R Z3073 u44 44) u52 52) u64 64),Z4408⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5144,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1184,(R Z2058 u112 112),Z3495⟩,⟨⟨Z475,(R (R Z6392 u54 54) u118 118),Z475,Z475⟩,(R u91 Z1379 91),(R (R Z2567 u52 52) u54 54),Z3792⟩,⟨⟨(R u46 Z689 46),(R (R Z6853 u54 54) u118 118),(R u46 Z689 46),(R u46 Z689 46)⟩,Z1549,Z2856,Z4196⟩,⟨⟨(R u91 Z973 91),(R (R Z7235 u54 54) u118 118),(R u91 Z973 91),(R u91 Z973 91)⟩,Z1814,(R (R Z3180 u54 54) u64 64),Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4568,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 Z1035 116),(R (R Z7519 u54 54) u118 118),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u108 Z1859 108),Z3317⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z5992,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R Z1226 u8 8),Z2163,Z3589⟩,⟨⟨(R u27 Z531 27),(R (R Z6557 u54 54) u118 118),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1421 91),Z2646,Z3866⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z6956 u54 54) u118 118),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u91 Z1598 91),(R u121 Z2934 121),(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4660 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1100 21),Z7695,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u101 Z1899 101),Z3376⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z6089 u54 54) u118 118),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,(R u121 (R u91 Z1284 91) 121),(R (R (R u108 Z2275 108) u112 112) u124 124),Z3651⟩,⟨⟨(R u108 Z600 108),(R (R Z6702 u54 54) u118 118),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1500,Z2700,Z4084⟩,⟨⟨Z898,Z7058,Z898,Z898⟩,Z1659,(R u121 Z2979 121),Z4356⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4732,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1149 21),(R u101 Z1985 101),Z3433⟩,⟨⟨(R u1 Z411 1),Z6245,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1355,(R u47 (R Z2404 u45 45) 47),Z3749⟩,⟨⟨Z666,Z6769,Z666,Z666⟩,Z1519,Z2821,Z4148⟩,⟨⟨Z931,(R (R Z7170 u54 54) u118 118),Z931,Z931⟩,Z1762,(R u57 Z3106 57),Z4428⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5320 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1198 u85 85),(R u121 Z2093 121),Z3512⟩,⟨⟨Z485,Z6461,Z485,Z485⟩,(R u91 Z1384 91),(R u116 Z2581 116),Z3825⟩,⟨⟨(R u80 Z699 80),(R (R Z6881 u54 54) u118 118),(R u80 Z699 80),(R u80 Z699 80)⟩,(R u27 Z1559 27),Z2869,Z4212⟩,⟨⟨Z990,(R (R Z7269 u54 54) u118 118),Z990,Z990⟩,Z1819,Z3211,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4584,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1046 21),Z7531,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1880 37),Z3327⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5998,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u72 Z1237 72),(R u108 Z2198 108),Z3616⟩,⟨⟨(R u91 Z558 91),Z6564,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1428 91),(R u116 Z2680 116),Z3879⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R (R Z6979 u54 54) u118 118),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,(R (R Z1630 u16 16) u64 64),Z2946,(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4676,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,(R (R Z7738 u54 54) u118 118),Z1107,Z1107⟩,(R u101 Z1938 101),Z3384⟩,⟨⟨(R u72 Z385 72),Z6138,(R u72 Z385 72),(R u72 Z385 72)⟩,Z1307,(R u46 Z2342 46),Z3665⟩,⟨⟨Z605,(R (R Z6728 u54 54) u118 118),Z605,Z605⟩,Z1504,(R u37 (R u21 Z2719 21) 37),Z4100⟩,⟨⟨Z906,Z7087,Z906,Z906⟩,(R u101 (R u65 Z1698 65) 101),(R Z2998 u124 124),Z4372⟩⟩,⟨⟨⟨Z88,(R Z4988 u124 124),Z88,Z88⟩,Z1154,(R u101 Z2000 101),Z3439⟩,⟨⟨(R u65 Z443 65),Z6355,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1363 27),(R u57 Z2493 57),Z3775⟩,⟨⟨Z671,(R (R Z6803 u54 54) u118 118),Z671,Z671⟩,Z1536,Z2831,Z4160⟩,⟨⟨Z935,(R (R Z7185 u54 54) u118 118),Z935,Z935⟩,Z1773,(R u121 Z3132 121),Z4448⟩⟩,⟨⟨⟨Z141,Z5469,Z141,Z141⟩,Z1202,Z2117,Z3524⟩,⟨⟨Z504,(R (R Z6484 u54 54) u118 118),Z504,Z504⟩,(R u91 Z1390 91),(R Z2592 u118 118),Z3832⟩,⟨⟨(R u80 Z708 80),(R (R Z6898 u54 54) u118 118),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u27 Z1566 27),(R (R (R Z2885 u52 52) u54 54) u64 64),(R Z4228 u112 112)⟩,⟨⟨Z1001,(R (R Z7317 u54 54) u118 118),Z1001,Z1001⟩,(R (R Z1843 u44 44) u52 52),(R u128 Z3246 128),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4612 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z7640 u54 54) u118 118),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u101 Z1891 101),Z3351⟩,⟨⟨(R u72 Z287 72),(R (R Z6020 u54 54) u118 118),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u72 Z1246 72),(R u108 Z2253 108),Z3632⟩,⟨⟨Z579,(R (R Z6590 u54 54) u118 118),Z579,Z579⟩,Z1470,(R u116 Z2689 116),Z3884⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z7013 u54 54) u118 118),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u80 Z1640 80),(R u57 Z2950 57),Z4320⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4696,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z7774,Z1133,Z1133⟩,(R u37 Z1961 37),Z3390⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6185,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,Z1331,(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3691⟩,⟨⟨(R u108 Z611 108),(R (R Z6745 u54 54) u118 118),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1509,Z2806,Z4116⟩,⟨⟨Z911,Z7116,Z911,Z911⟩,Z1726,(R u57 (R u27 Z3015 27) 57),Z4388⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5096,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1164 21),(R (R Z2034 u8 8) u38 38),Z3488⟩,⟨⟨Z466,Z6369,Z466,Z466⟩,(R u27 Z1371 27),Z2541,Z3784⟩,⟨⟨Z679,Z6827,Z679,Z679⟩,Z1543,Z2850,Z4176⟩,⟨⟨(R u27 Z954 27),Z7207,(R u27 Z954 27),(R u27 Z954 27)⟩,Z1788,(R u121 Z3142 121),Z4464⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5710 u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1208,(R u46 Z2135 46),Z3550⟩,⟨⟨Z509,(R (R Z6521 u54 54) u118 118),Z509,Z509⟩,(R u27 Z1397 27),(R Z2618 u52 52),Z3854⟩,⟨⟨(R u47 Z739 47),Z6906,(R u47 Z739 47),(R u47 Z739 47)⟩,(R u91 Z1584 91),(R u128 Z2893 128),Z4248⟩,⟨⟨(R Z1013 u52 52),Z7354,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u108 Z1849 108),(R u128 Z3299 128),Z4536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21004 ok21004)
