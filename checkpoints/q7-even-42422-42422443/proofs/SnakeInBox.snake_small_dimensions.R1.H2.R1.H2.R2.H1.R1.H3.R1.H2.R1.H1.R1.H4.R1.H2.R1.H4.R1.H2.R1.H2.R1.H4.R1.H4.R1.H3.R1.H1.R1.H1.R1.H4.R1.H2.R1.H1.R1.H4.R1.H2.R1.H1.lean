import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s19142 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 900825488254632000) (lf 155655) (lf 155655)) (node (lf 4362477609) (lf 8781532981377116962864) (lf 4362477609) (lf 4362477609)) (lf 14967038151) (lf 9372081034554964132026)) (node (node (lf 1243039680132513810) (lf 8265042163909842763828) (lf 1243039680132513810) (lf 1243039680132513810)) (lf 11585104751532957909018) (lf 1826911) (lf 141304224751841)) (node (node (lf 122606352326799) (lf 120958292295760) (lf 122606352326799) (lf 122606352326799)) (lf 96718788228421268288176160) (lf 7449927751) (lf 3359063)) (node (node (lf 11745435815) (lf 108864805060676) (lf 11745435815) (lf 11745435815)) (lf 5436416069) (lf 909393) (lf 1116999922857476160))) (node (node (node (lf 13154680965) (lf 1117018061578109028) (lf 13154680965) (lf 13154680965)) (node (lf 417827) (lf 9445624786226239815748) (lf 417827) (lf 417827)) (lf 16711950549) (lf 141304224719037)) (node (node (lf 101165808427158) (lf 8486457146985404858440) (lf 101165808427158) (lf 101165808427158)) (lf 35738221977645) (lf 9371954918371161129118) (lf 3260681)) (node (node (lf 88521357631641) (lf 140747018862606) (lf 88521357631641) (lf 88521357631641)) (lf 141300197630113) (lf 991333) (lf 3449251)) (node (node (lf 101166882300068) (lf 15972810832) (lf 101166882300068) (lf 101166882300068)) (lf 1794243) (lf 2007267) (lf 1135030264486920288))) (node (node (node (lf 122891) (lf 9150620974244193681436) (lf 122891) (lf 122891)) (node (lf 1564857) (lf 999920069864292432) (lf 1564857) (lf 1564857)) (lf 6241869851) (lf 141304358985967)) (node (node (lf 1286173) (lf 12013830180) (lf 1286173) (lf 1286173)) (lf 106115557138605) (lf 17248821471) (lf 3277089)) (node (node (lf 7084274890716363292816) (lf 108862389141536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1459212463588810818) (lf 1925347) (lf 878307490654584856)) (node (node (lf 12684992677) (lf 9445615749340171108366) (lf 12684992677) (lf 12684992677)) (lf 7449731087) (lf 16712114389) (lf 810733704497758236))) (node (node (node (lf 10738606222) (lf 9150620980841263448104) (lf 10738606222) (lf 10738606222)) (lf 4362543145) (lf 12839492374438441861148) (lf 70927023808577)) (node (node (lf 120958896808090) (lf 17181892736) (lf 120958896808090) (lf 120958896808090)) (lf 12953575599) (lf 6778560549) (lf 3195205)) (node (node (lf 10773348927599370633253) (lf 103365904662576) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 127008023060679) (lf 1957999) (lf 1116999921246863400)) (node (node (lf 105015240155279) (lf 8117450185926272122912) (lf 105015240155279) (lf 105015240155279)) (lf 8043744303020015894674) (lf 13872528070710259515448) (lf 1008898685172187176)))) (node (node (node (node (lf 1106053) (lf 1135012668878323776) (lf 1106053) (lf 1106053)) (node (lf 97318524493969) (lf 8781541988576371720240) (lf 97318524493969) (lf 97318524493969)) (lf 118211661586583) (lf 70926889361469)) (node (node (lf 10268893319) (lf 9298023806540972556346) (lf 10268893319) (lf 10268893319)) (lf 138001394393243) (lf 69825364418591) (lf 1157564759124410592)) (node (node (lf 105014032031887) (lf 135805658841168) (lf 105014032031887) (lf 105014032031887)) (lf 141300197744829) (lf 131407143297191) (lf 3195229)) (node (node (lf 1384489) (lf 129755526299716) (lf 1384489) (lf 1384489)) (lf 13490503876) (lf 893009) (lf 1008916280780783688))) (node (node (node (lf 4764852231) (lf 8265042148516679974936) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 1153029265336959044) (lf 1466531) (lf 1466531)) (lf 16711950537) (lf 139104664527069)) (node (node (lf 85232590957989897477251082) (lf 8486511190180933402696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 68723839311917) (lf 53332690051153) (lf 3244303)) (node (node (lf 123705863954577) (lf 103364428267546) (lf 123705863954577) (lf 123705863954577)) (lf 9445602264933595480224) (lf 991273) (lf 3416479)) (node (node (lf 128654538801314) (lf 130856648556636) (lf 128654538801314) (lf 128654538801314)) (lf 14832738501) (lf 2023603) (lf 1135032463510175844))) (node (node (node (lf 9961593105863866925062) (lf 8264916056523206393896) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564851) (lf 1062971565098647632) (lf 1564851) (lf 1564851)) (lf 16846135515) (lf 140204578824415)) (node (node (lf 6241361947) (lf 16577511494) (lf 6241361947) (lf 6241361947)) (lf 139101174472861) (lf 15101304993) (lf 3440941)) (node (node (lf 8265006124671624741008) (lf 129753110380576) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 125908377247941) (lf 13429788191944845590572) (lf 1135014318682636312)) (node (node (lf 130304007577765) (lf 1062927584633421838) (lf 130304007577765) (lf 130304007577765)) (lf 16040845519) (lf 16980549813) (lf 1026906486611935260))) (node (node (node (lf 221203) (lf 9297969755648862617644) (lf 221203) (lf 221203)) (lf 12416622761) (lf 139103053766869) (lf 70926889590849)) (node (node (lf 52229017165851) (lf 98416626106394) (lf 52229017165851) (lf 52229017165851)) (lf 12819325087) (lf 125909316706469) (lf 3342661)) (node (node (lf 95119098552453) (lf 120958090969136) (lf 95119098552453) (lf 95119098552453)) (lf 7896134315035445444742) (lf 140203773452495) (lf 878307492533633076)) (node (node (lf 16040583343) (lf 9445723845626832846880) (lf 16040583343) (lf 16040583343)) (lf 14295916741) (lf 1153058410315284664) (lf 1144006673993547816)))) (node (node (node (node (lf 1204359) (lf 1117002668415320136) (lf 1204359) (lf 1204359)) (node (lf 7084346957107568115856) (lf 1071953475720052784) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 16711868629) (lf 141304224768237)) (node (node (lf 10671546503) (lf 8412724209487914467392) (lf 10671546503) (lf 10671546503)) (lf 1548349) (lf 123710025195735) (lf 1157564758855778496)) (node (node (lf 8191210140627843072142) (lf 103363622961166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557171377) (lf 1108016365720617126) (lf 3162463)) (node (node (lf 3825541157) (lf 120959567364166) (lf 3825541157) (lf 3825541157)) (lf 12175328519692063621130) (lf 1056817) (lf 1135017070347386952))) (node (node (node (lf 13355901063) (lf 7084306414808068325404) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447589) (lf 990900775847329862) (lf 103916265447589) (lf 103916265447589)) (lf 1008923978503880856) (lf 9445872513900345131228)) (node (node (lf 120407194837147) (lf 9150620998433449492552) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 53332689952801) (lf 3277077)) (node (node (lf 123705863938201) (lf 120956614574106) (lf 123705863938201) (lf 123705863938201)) (lf 581699) (lf 8255283307) (lf 107215269789760)) (node (node (lf 1417261) (lf 140752387571806) (lf 1417261) (lf 1417261)) (lf 5436465223) (lf 1859795) (lf 1144040762276560998))) (node (node (node (lf 96216999387271) (lf 8265042157312772997160) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564823) (lf 9445732885811436437596) (lf 1564823) (lf 1564823)) (lf 14967070875) (lf 9445881521099734106302)) (node (node (lf 51131384602653) (lf 2023504) (lf 51131384602653) (lf 51131384602653)) (lf 9298023808194401697948) (lf 15504023779) (lf 3359035)) (node (node (lf 1351843) (lf 107763145932836) (lf 1351843) (lf 1351843)) (lf 8412634141899923931268) (lf 139104127590573) (lf 900827138327379996)) (node (node (lf 1433647) (lf 1062934181703188506) (lf 1433647) (lf 1433647)) (lf 1513262256791076936) (lf 991351) (lf 963857191340261406))) (node (node (node (lf 945853788618670227) (lf 7822320301741961707564) (lf 945853788618670227) (lf 945853788618670227)) (lf 12953526425) (lf 139103322218653) (lf 8658034753)) (node (node (lf 52228882915343) (lf 107764152664132) (lf 52228882915343) (lf 52228882915343)) (lf 17114325151) (lf 134705543946405) (lf 3342663)) (node (node (lf 125906229436549) (lf 140749300564016) (lf 125906229436549) (lf 125906229436549)) (lf 1646665) (lf 1144045712696983726) (lf 1135014320561684532)) (node (node (lf 8781505959783715618958) (lf 792723699739787300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 134705007206597) (lf 17114833147) (lf 900814493138354220)))) (node (node (node (node (lf 1597587) (lf 1144031962760986710) (lf 1597587) (lf 1597587)) (node (lf 864788446912512144) (lf 8707863098672456384560) (lf 864788446912512144) (lf 864788446912512144)) (lf 16711868617) (lf 139105067180221)) (node (node (lf 1253401) (lf 9298276011418640646208) (lf 1253401) (lf 1253401)) (lf 33539064504365) (lf 140202699612319) (lf 3227907)) (node (node (lf 53330676293663) (lf 120955809267726) (lf 53330676293663) (lf 53330676293663)) (lf 141300197728417) (lf 6913040425) (lf 3285391)) (node (node (lf 101716705222821) (lf 140750776959046) (lf 101716705222821) (lf 101716705222821)) (lf 1925325) (lf 958547) (lf 1144030866671910996))) (node (node (node (lf 145140366901254) (lf 9150341751067296202780) (lf 145140366901254) (lf 145140366901254)) (node (lf 1098981675319574692) (lf 8707854103567829532742) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1117015867118911640) (lf 9445872510601273245884)) (node (node (lf 981871590655615122) (lf 12013649934) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187765) (lf 70925010313249) (lf 3244315)) (node (node (lf 106113677861009) (lf 90170691190816) (lf 106113677861009) (lf 106113677861009)) (lf 1859779) (lf 1941739) (lf 136352529252472)) (node (node (lf 11068532865974057410596) (lf 720654011073822734) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 6375989319) (lf 8389599349) (lf 864774701003046936))) (node (node (node (lf 927837190414786694) (lf 9150548923247225389096) (lf 927837190414786694) (lf 927837190414786694)) (lf 2023575) (lf 1810525) (lf 2105473)) (node (node (lf 121508719730843) (lf 15839158380) (lf 121508719730843) (lf 121508719730843)) (lf 4362592287) (lf 8634112179769926238370) (lf 3375425)) (node (node (lf 1351717) (lf 122056797306916) (lf 1351717) (lf 1351717)) (lf 98530627489893313900199942) (lf 1067481769849749676) (lf 1144021518340046878)) (node (node (lf 11879702671) (lf 792721500716531744) (lf 11879702671) (lf 11879702671)) (lf 14698586323) (lf 2040055) (lf 783718703803252776))) (node (node (node (lf 5704687641) (lf 9297996781644673400884) (lf 5704687641) (lf 5704687641)) (lf 16711622809) (lf 9298167940976811344028) (lf 141304359002305)) (node (node (lf 122606352326811) (lf 135802974240838) (lf 122606352326811) (lf 122606352326811)) (lf 35738221944865) (lf 1099004218327990436) (lf 3211601)) (node (node (lf 8412526037914533249156) (lf 122058407919676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5436416071) (lf 9372022478413690945710) (lf 900827140743299136)) (node (node (lf 4362477615) (lf 7305793455477668479024) (lf 4362477615) (lf 4362477615)) (lf 12618104422856248672278) (lf 17114816747) (lf 1135001673762045996))))) (node (node (node (node (node (lf 286727) (lf 954868683783176256) (lf 286727) (lf 286727)) (node (lf 106114751783085) (lf 891809488611885104) (lf 106114751783085) (lf 106114751783085)) (lf 14967038103) (lf 2072701)) (node (node (lf 1237015) (lf 9298167918430513791028) (lf 1237015) (lf 1237015)) (lf 12819341499) (lf 69825498701911) (lf 141304224751809)) (node (node (lf 122608365609119) (lf 135804450734160) (lf 122608365609119) (lf 122608365609119)) (lf 96718788228420168508112928) (lf 131407143526599) (lf 3424599)) (node (node (lf 15503532199) (lf 13153992772) (lf 15503532199) (lf 15503532199)) (lf 598085) (lf 909361) (lf 1135014321366990912))) (node (node (node (lf 1105927) (lf 1135043455203901560) (lf 1105927) (lf 1105927)) (node (lf 417811) (lf 990899676335702084) (lf 417811) (lf 417811)) (lf 16711852233) (lf 141304224653533)) (node (node (lf 1269787) (lf 9150539933640156676168) (lf 1269787) (lf 1269787)) (lf 35738221977629) (lf 9371954918370892693662) (lf 3326217)) (node (node (lf 88521357631633) (lf 87971265249306) (lf 88521357631633) (lf 88521357631633)) (lf 7121298999747529801888) (lf 827465) (lf 3187075)) (node (node (lf 12550791341) (lf 17180917840) (lf 12550791341) (lf 12550791341)) (lf 1925315) (lf 2007219) (lf 1144037463741677664))) (node (node (node (lf 221195) (lf 6641584558137745408030) (lf 221195) (lf 221195)) (node (lf 1515687) (lf 1062970465587003472) (lf 1515687) (lf 1515687)) (lf 6376087579) (lf 141304358985951)) (node (node (lf 2214830107) (lf 16577232932) (lf 2214830107) (lf 2214830107)) (lf 106115557138589) (lf 15101321377) (lf 3326241)) (node (node (lf 8264866511433774596240) (lf 10738073632) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1459221259681833026) (lf 2056427) (lf 900827138058944536)) (node (node (lf 15906218149) (lf 891790796914212878) (lf 15906218149) (lf 15906218149)) (lf 14966972615) (lf 16712114357) (lf 864776900026302492))) (node (node (node (lf 11812348046) (lf 9372062974519473537064) (lf 11812348046) (lf 11812348046)) (lf 8120705081) (lf 12839492372788973043740) (lf 8658083937)) (node (node (lf 120958896832669) (lf 806241099852414990) (lf 120958896832669) (lf 120958896832669)) (lf 12953575583) (lf 59930162274341) (lf 3227973)) (node (node (lf 125905424130211) (lf 107763951239216) (lf 125905424130211) (lf 125905424130211)) (lf 127007083520135) (lf 8523735143) (lf 1135014319756378152)) (node (node (lf 131404458762415) (lf 8781532972581023940640) (lf 131404458762415) (lf 131404458762415)) (lf 1744981) (lf 17249018101) (lf 1026913083681701928)))) (node (node (node (node (lf 1204357) (lf 1144019868133081152) (lf 1204357) (lf 1204357)) (node (lf 106114751783057) (lf 990888681219424304) (lf 106114751783057) (lf 106114751783057)) (lf 9076798001593970114710) (lf 68726792364093)) (node (node (lf 14429659287) (lf 9298167921729048674362) (lf 14429659287) (lf 14429659287)) (lf 12819325083) (lf 105784551419033653416149022) (lf 1157564759124410560)) (node (node (lf 122606218076303) (lf 87970459942926) (lf 122606218076303) (lf 122606218076303)) (lf 106115691323553) (lf 1108016365720846534) (lf 3277149)) (node (node (lf 2751782949) (lf 130855037943876) (lf 2751782949) (lf 2751782949)) (lf 745551) (lf 892977) (lf 1026930679290298440))) (node (node (node (lf 10134610055) (lf 9150620972045170425880) (lf 10134610055) (lf 10134610055)) (node (lf 1466515) (lf 8191345268403510935620) (lf 1466515) (lf 1466515)) (lf 16711950489) (lf 139104664527037)) (node (node (lf 85232590957988797898440714) (lf 9150593976835685220424) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 68723839311901) (lf 70925010329693) (lf 3260687)) (node (node (lf 123708011454623) (lf 107762474844186) (lf 123708011454623) (lf 123708011454623)) (lf 9445602264933327044768) (lf 598057) (lf 3359103)) (node (node (lf 128655344124076) (lf 140752253354076) (lf 128655344124076) (lf 128655344124076)) (lf 15906480325) (lf 2056419) (lf 1144039662764933220))) (node (node (node (lf 9961593105864873598986) (lf 7895990182247599030312) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466535) (lf 1071978764487606352) (lf 1466535) (lf 1466535)) (lf 14832853147) (lf 140204578824383)) (node (node (lf 51131384569883) (lf 655411) (lf 51131384569883) (lf 51131384569883)) (lf 139100905971869) (lf 141302345474209) (lf 3424565)) (node (node (lf 8265006124671490523280) (lf 130852622024736) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 125908377182341) (lf 139104127639781) (lf 1144021517937393688)) (node (node (lf 130304812916909) (lf 7231916395095520575514) (lf 130304812916909) (lf 130304812916909)) (lf 14966972559) (lf 16443547861) (lf 1116978479159509020))) (node (node (node (lf 10403111059) (lf 7084387488397454164012) (lf 10403111059) (lf 10403111059)) (lf 12416622745) (lf 139103053766813) (lf 8658067553)) (node (node (lf 18144022421519) (lf 1112519960582537248) (lf 18144022421519) (lf 18144022421519)) (lf 17114325179) (lf 134706081079493) (lf 3162439)) (node (node (lf 125905692598437) (lf 122057602613296) (lf 125905692598437) (lf 125905692598437)) (lf 8486430125394151096454) (lf 140203773452463) (lf 900827139937992756)) (node (node (lf 16040452239) (lf 9445732852826087604256) (lf 16040452239) (lf 16040452239)) (lf 14832804037) (lf 2056315) (lf 783720902826508332)))) (node (node (node (node (lf 1335431) (lf 1135017066924834888) (lf 1335431) (lf 1335431)) (node (lf 864788446912544936) (lf 8191345257408394657840) (lf 864788446912544936) (lf 864788446912544936)) (lf 14430150809) (lf 141304224768221)) (node (node (lf 14429708439) (lf 9150593972437638709312) (lf 14429708439) (lf 14429708439)) (lf 35738222026805) (lf 140202833862871) (lf 1157563659344150720)) (node (node (lf 8191210140077751713934) (lf 107761669537806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115557171361) (lf 9076870067985174806694) (lf 3211615)) (node (node (lf 335909) (lf 122059079008326) (lf 335909) (lf 335909)) (lf 1695949) (lf 663601) (lf 1144024269602144328))) (node (node (node (lf 13356032135) (lf 7379454319987958022172) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 999907975236288582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1117015867253227672) (lf 9445872513900345000124)) (node (node (lf 102814874558611) (lf 9298276029010826690656) (lf 102814874558611) (lf 102814874558611)) (lf 68723570745373) (lf 70925010329633) (lf 3326229)) (node (node (lf 106113677893777) (lf 129752707727386) (lf 106113677893777) (lf 106113677893777)) (lf 1614019) (lf 16040960235) (lf 109964250185800)) (node (node (lf 33538393350181) (lf 130857722298476) (lf 33538393350181) (lf 33538393350181)) (lf 6376005711) (lf 1859763) (lf 1135043458626453624))) (node (node (node (lf 96217938927759) (lf 8412616109902717845544) (lf 96217938927759) (lf 96217938927759)) (node (lf 2023615) (lf 8781713149551467921500) (lf 2023615) (lf 2023615)) (lf 14698569883) (lf 9445881521099733975230)) (node (node (lf 6241624093) (lf 16577691740) (lf 6241624093) (lf 6241624093)) (lf 9298023808194401632412) (lf 15772459235) (lf 3440955)) (node (node (lf 15235063971) (lf 108862657576996) (lf 15235063971) (lf 15235063971)) (lf 8412670172895966150788) (lf 139104127393965) (lf 954870333855924252)) (node (node (lf 61026184060943) (lf 7231862355198526914592) (lf 61026184060943) (lf 61026184060943)) (lf 1728595) (lf 1040503) (lf 1008893187614048286))) (node (node (node (lf 1946361875) (lf 8265042159511796252716) (lf 1946361875) (lf 1946361875)) (lf 16711688377) (lf 139103053717661) (lf 8657838145)) (node (node (lf 52228882882575) (lf 1112511166905303108) (lf 52228882882575) (lf 52228882882575)) (lf 1581121) (lf 1099008066820260036) (lf 3162443)) (node (node (lf 6641602578041397330052) (lf 108864268189756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 44535120453701) (lf 1076488969238724782) (lf 1144021519816441908)) (node (node (lf 1450033) (lf 9445615761434799013924) (lf 1450033) (lf 1450033)) (lf 1098999269653364932) (lf 16980599019) (lf 1008900884195442732)))) (node (node (node (node (lf 1597603) (lf 1117015862554853472) (lf 1597603) (lf 1597603)) (node (lf 864788446778294416) (lf 7305793462074738245692) (lf 864788446778294416) (lf 864788446778294416)) (lf 14430052505) (lf 139105067049149)) (node (node (lf 270361) (lf 9372062987713613070400) (lf 270361) (lf 270361)) (lf 68723570860085) (lf 9371954918371161194702) (lf 3178761)) (node (node (lf 53330676293657) (lf 122055320911886) (lf 53330676293657) (lf 53330676293657)) (lf 106115288670369) (lf 991335) (lf 3252619)) (node (node (lf 96768366002340) (lf 14764703824) (lf 96768366002340) (lf 96768366002340)) (lf 1695939) (lf 1007699) (lf 1144031966183538774))) (node (node (node (lf 145140367032326) (lf 8486403079600620503068) (lf 145140367032326) (lf 145140367032326)) (node (lf 516153) (lf 8781641079862801956934) (lf 516153) (lf 516153)) (lf 1794139) (lf 2089087)) (node (node (lf 981886983952629915) (lf 16577052686) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187741) (lf 70925010214945) (lf 3277083)) (node (node (lf 123705863905425) (lf 96767761055776) (lf 123705863905425) (lf 123705863905425)) (lf 1613893) (lf 16040943843) (lf 138551552508028)) (node (node (lf 11879686309) (lf 7231916388498450808846) (lf 11879686309) (lf 11879686309)) (lf 7449731143) (lf 8121131061) (lf 756690508969213980))) (node (node (node (lf 927837191354318991) (lf 9150593959243499175976) (lf 927837191354318991) (lf 927837191354318991)) (lf 9076653869361316282518) (lf 68725987057749) (lf 70927023841401)) (node (node (lf 121508719763613) (lf 16577822828) (lf 121508719763613) (lf 121508719763613)) (lf 8523358271) (lf 1876069) (lf 3408193)) (node (node (lf 10773132750418941878306) (lf 129753378816036) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 98531217785703672605851654) (lf 1135037413930401964) (lf 900827139132686376)) (node (node (lf 16040468655) (lf 8117360113933724549152) (lf 16040468655) (lf 16040468655)) (lf 14698602707) (lf 2089207) (lf 810740301567524904))) (node (node (node (lf 5704687645) (lf 8265006135112823734324) (lf 5704687645) (lf 5704687645)) (lf 9150449853405299277976) (lf 9298167940976811278492) (lf 141304358969569)) (node (node (lf 88521357582479) (lf 1112510067527876678) (lf 88521357582479) (lf 88521357582479)) (lf 70922862469153) (lf 9003074083391570215076) (lf 3244369)) (node (node (lf 8412526040113556504708) (lf 129754989428796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436416071) (lf 909421) (lf 954870336271843392)) (node (node (lf 35737416605737) (lf 882802289357127728) (lf 35737416605737) (lf 35737416605737)) (lf 12618104419007622332438) (lf 17114816731) (lf 864790094165835828))))) (node (node (node (node (node (lf 286739) (lf 1008911879311720512) (lf 286739) (lf 286739)) (node (lf 97318524526737) (lf 8191246178216592326704) (lf 97318524526737) (lf 97318524526737)) (lf 14430036119) (lf 70926889492573)) (node (node (lf 10268893331) (lf 9298276004821570879540) (lf 10268893331) (lf 10268893331)) (lf 12685107355) (lf 53332690001951) (lf 141304224555201)) (node (node (lf 87421577519247) (lf 129754385449040) (lf 87421577519247) (lf 87421577519247)) (lf 106115691421873) (lf 131407143526567) (lf 3539287)) (node (node (lf 15503515811) (lf 120959433146436) (lf 15503515811) (lf 15503515811)) (lf 663625) (lf 8657952849) (lf 954873085252239432))) (node (node (node (lf 122887) (lf 1144050654458658936) (lf 122887) (lf 122887)) (node (lf 1482931) (lf 999906875724660804) (lf 1482931) (lf 1482931)) (lf 14295834777) (lf 141304224653501)) (node (node (lf 32437673631771) (lf 9371900862525073948744) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311925) (lf 9371950412022486253726) (lf 3162383)) (node (node (lf 106113677910173) (lf 90170288537626) (lf 106113677910173) (lf 106113677910173)) (lf 9445602264933595545776) (lf 827433) (lf 3219847)) (node (node (lf 12550774947) (lf 122060555403356) (lf 12550774947) (lf 12550774947)) (lf 1925339) (lf 2056439) (lf 1035953271707844708))) (node (node (node (lf 1171471) (lf 6641602578033813061672) (lf 1171471) (lf 1171471)) (node (lf 1515671) (lf 1071977664975962192) (lf 1515671) (lf 1515671)) (lf 14967087323) (lf 141304358887647)) (node (node (lf 51129505521691) (lf 12013928496) (lf 51129505521691) (lf 51129505521691)) (lf 139101174472885) (lf 141302345490593) (lf 3195173)) (node (node (lf 8265006124671624773784) (lf 120957017227296) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1459221260487139394) (lf 1941613) (lf 954870333587488792)) (node (node (lf 15906349229) (lf 8117459183229922230286) (lf 15906349229) (lf 15906349229)) (lf 16040714439) (lf 16980549861) (lf 954848892573876252))) (node (node (node (lf 96767761850510) (lf 6862999537914772619308) (lf 96767761850510) (lf 96767761850510)) (lf 8120639513) (lf 12839492374438441811996) (lf 8658083905)) (node (node (lf 1302559) (lf 98415820800014) (lf 1302559) (lf 1302559)) (lf 17114341567) (lf 130307497681093) (lf 3260741)) (node (node (lf 125906229436579) (lf 108863462883376) (lf 125906229436579) (lf 125906229436579)) (lf 127008023109831) (lf 7449927727) (lf 900827139401121836)) (node (node (lf 131403519221903) (lf 1062937480238071840) (lf 131403519221903) (lf 131403519221903)) (lf 6241820741) (lf 16712114361) (lf 1035920282936459304)))) (node (node (node (node (lf 1335429) (lf 1026930675867746376) (lf 1335429) (lf 1335429)) (node (lf 106114751766673) (lf 999895880608383024) (lf 106114751766673) (lf 106114751766673)) (lf 15101255893) (lf 114852675792889672121417788)) (node (node (lf 10671546515) (lf 7822320312737077985344) (lf 10671546515) (lf 10671546515)) (lf 16845856923) (lf 105785658228184424664186910) (lf 9482770506747171569856)) (node (node (lf 7010483411371519295630) (lf 90169483231246) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 141300197744817) (lf 1108016365720846502) (lf 3293533)) (node (node (lf 3288670245) (lf 140750642741316) (lf 3288670245) (lf 3288670245)) (lf 647179) (lf 7315529777) (lf 1035937878545055816))) (node (node (node (lf 11208351879) (lf 6346436651858344083484) (lf 11208351879) (lf 11208351879)) (node (lf 4094074917) (lf 9445795923012080205892) (lf 4094074917) (lf 4094074917)) (lf 16711753881) (lf 139104664395965)) (node (node (lf 85232590957989897410068490) (lf 9371954905720602493000) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 33538661785629) (lf 53332690051105) (lf 3326223)) (node (node (lf 88521223381137) (lf 108861986488346) (lf 88521223381137) (lf 88521223381137)) (lf 9445602263833815416992) (lf 1925227) (lf 3383707)) (node (node (lf 128655344107682) (lf 129757271130206) (lf 128655344107682) (lf 128655344107682)) (lf 15906611405) (lf 2056403) (lf 1117019164512288870))) (node (node (node (lf 81605370723245044522893318) (lf 8264925063722461151272) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1466519) (lf 1153043558988234832) (lf 1466519) (lf 1466519)) (lf 14967070931) (lf 140203773386943)) (node (node (lf 4093911069) (lf 1466448) (lf 4093911069) (lf 4093911069)) (lf 7084401006900703232156) (lf 17248821409) (lf 3424567)) (node (node (lf 1335331) (lf 140748226822176) (lf 1335331) (lf 1335331)) (lf 8412670172896167502018) (lf 130307900350637) (lf 878300893853155356)) (node (node (lf 130304812884133) (lf 8707655920994969059354) (lf 130304812884133) (lf 130304812884133)) (lf 16040714383) (lf 16443547829) (lf 1134992877669023772))) (node (node (node (lf 14161207443) (lf 9297996777246626889772) (lf 14161207443) (lf 14161207443)) (lf 16711622837) (lf 139103322218709) (lf 8658067521)) (node (node (lf 34636831121423) (lf 98418102501424) (lf 34636831121423) (lf 34636831121423)) (lf 12819226783) (lf 134706081079461) (lf 3211591)) (node (node (lf 125906229469349) (lf 129754184122416) (lf 125906229469349) (lf 125906229469349)) (lf 8486466154191170060422) (lf 140203773255855) (lf 954870335466537012)) (node (node (lf 131403384938639) (lf 8781713116566119088160) (lf 131403384938639) (lf 131403384938639)) (lf 16443482325) (lf 8389615675) (lf 810742500590780460)))) (node (node (node (node (lf 1597575) (lf 1008923973939626070) (lf 1597575) (lf 1597575)) (node (lf 797232803100295312) (lf 8707854091473201627184) (lf 797232803100295312) (lf 797232803100295312)) (lf 15101255881) (lf 141304224768189)) (node (node (lf 14429642887) (lf 9298167925027583557696) (lf 14429642887) (lf 14429642887)) (lf 35738222026797) (lf 123710025097375) (lf 3162371)) (node (node (lf 1318945) (lf 108861181181966) (lf 1318945) (lf 1318945)) (lf 141300197728441) (lf 843877) (lf 3318163)) (node (node (lf 401449) (lf 129755660517446) (lf 401449) (lf 401449)) (lf 1679555) (lf 8657707057) (lf 1008922877850550356))) (node (node (node (lf 891803995751956615) (lf 8412471988117571960860) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1098981675520925874) (lf 1062958370958999622) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1117010369560772760) (lf 9445872513899808129212)) (node (node (lf 120409073901723) (lf 9372063005305799114848) (lf 120409073901723) (lf 120409073901723)) (lf 95509714816837451367415836) (lf 70925010313297) (lf 3162395)) (node (node (lf 123705863938193) (lf 130852219371546) (lf 123705863938193) (lf 123705863938193)) (lf 1630403) (lf 15906726115) (lf 116561319952468)) (node (node (lf 59926672416805) (lf 140753327095916) (lf 59926672416805) (lf 59926672416805)) (lf 7449747535) (lf 1728691) (lf 1144050657881211000))) (node (node (node (lf 783713206245908614) (lf 8486403086197690269736) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1368215) (lf 9445804952201567518828) (lf 1368215) (lf 1368215)) (lf 16846119067) (lf 9445881518900173848766)) (node (node (lf 103914654638235) (lf 14899634270) (lf 103914654638235) (lf 103914654638235)) (lf 9298023808193998979228) (lf 15772475619) (lf 3309885)) (node (node (lf 1368227) (lf 11006509092) (lf 1368227) (lf 1368227)) (lf 1630279) (lf 1135037413930598604) (lf 1008913529384468508)) (node (node (lf 11879702695) (lf 738678305187987488) (lf 11879702695) (lf 11879702695)) (lf 5839167571) (lf 974951) (lf 1144001176435408926))) (node (node (node (lf 3557007385) (lf 7084387492795500675124) (lf 3557007385) (lf 3557007385)) (lf 12416524441) (lf 9298167940976811344076) (lf 141304359002361)) (node (node (lf 88521357615255) (lf 1112519962998456388) (lf 88521357615255) (lf 88521357615255)) (lf 70922862583869) (lf 1099008066820260004) (lf 3195211)) (node (node (lf 8412526040113757855906) (lf 12617121852) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 4899528773) (lf 1144045712696787118) (lf 900827140340645946)) (node (node (lf 3288719405) (lf 1062939679261327396) (lf 3288719405) (lf 3288719405)) (lf 1761367) (lf 16980599003) (lf 1026915282704957484)))) (node (node (node (node (lf 873787397950718084) (lf 1135030261064368224) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 434227) (lf 8117459208518689669180) (lf 434227) (lf 434227)) (lf 16711868569) (lf 141304224719085)) (node (node (lf 10805780631) (lf 9372081002112122585152) (lf 10805780631) (lf 10805780631)) (lf 68723570860077) (lf 8265145767599913156766) (lf 3211529)) (node (node (lf 10625756950164884652056) (lf 129751902421006) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 141300197695665) (lf 843849) (lf 3375481)) (node (node (lf 101166412513444) (lf 14898937936) (lf 101166412513444) (lf 101166412513444)) (lf 1794255) (lf 2023669) (lf 1026943873429831776))) (node (node (node (lf 1188989886728962054) (lf 9150485866255372320796) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 93696104730989123072213014) (lf 8781713137456840015942) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6376104027) (lf 70927023726687)) (node (node (lf 981886983818403986) (lf 12013748250) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472891) (lf 15101321437) (lf 3178785)) (node (node (lf 123708011454617) (lf 103364830920736) (lf 123708011454617) (lf 123708011454617)) (lf 55531042054213) (lf 16846282987) (lf 878287699444989976)) (node (node (lf 12685025453) (lf 8707655914397899292686) (lf 12685025453) (lf 12685025453)) (lf 5302181903) (lf 16980582645) (lf 774704907478728732))) (node (node (node (lf 927837191354310790) (lf 9371954888128416448552) (lf 927837191354310790) (lf 927837191354310790)) (lf 4362543157) (lf 12839492374438441861204) (lf 8658083965)) (node (node (lf 103364831715482) (lf 16577839214) (lf 103364831715482) (lf 103364831715482)) (lf 4228341791) (lf 7315693637) (lf 3547567)) (node (node (lf 10773348923201055662114) (lf 130852890460196) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 118211393167559) (lf 9298226494919463764140) (lf 1026927928699289640)) (node (node (lf 97318524477583) (lf 8191147090228696973344) (lf 97318524477583) (lf 97318524477583)) (lf 14430134419) (lf 2023655) (lf 864783497096069160))) (node (node (node (lf 1243022086335823890) (lf 9298023803242437673012) (lf 1243022086335823890) (lf 1243022086335823890)) (lf 1531963) (lf 9298154428528259072156) (lf 141304358969537)) (node (node (lf 122606352326807) (lf 1112511167039520838) (lf 122606352326807) (lf 122606352326807)) (lf 96718788228421268288241712) (lf 1099008066820014244) (lf 3260753)) (node (node (lf 8412526040113757855876) (lf 130854501072956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 598087) (lf 7449976913) (lf 1008913531800387648)) (node (node (lf 3288703017) (lf 8191237171017337569328) (lf 3288703017) (lf 3288703017)) (lf 14967038163) (lf 17114816699) (lf 900818891184865332))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1116998270368809024) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 106114751783081) (lf 8707755012281399296048) (lf 106114751783081) (lf 106114751783081)) (lf 122609976631495) (lf 70926889492541)) (node (node (lf 10671562903) (lf 8265006138411358617658) (lf 10671562903) (lf 10671562903)) (lf 16845873339) (lf 69825498701855) (lf 141303956119745)) (node (node (lf 122606218076311) (lf 130853897093200) (lf 122606218076311) (lf 122606218076311)) (lf 106115691421857) (lf 127008828350631) (lf 3178845)) (node (node (lf 15503581351) (lf 122058944790596) (lf 15503581351) (lf 15503581351)) (lf 13490512069) (lf 1056877) (lf 1008916274136809483))) (node (node (node (lf 581639) (lf 7379508360984463310872) (lf 581639) (lf 581639)) (node (lf 1532083) (lf 1062957271447371844) (lf 1532083) (lf 1532083)) (lf 16711852185) (lf 141304224522429)) (node (node (lf 85232590831888008332066826) (lf 8412724213885960978504) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 35738221912093) (lf 1843297) (lf 3211535)) (node (node (lf 106113677910161) (lf 96767358402586) (lf 106113677910161) (lf 106113677910161)) (lf 9445602264933595545760) (lf 991305) (lf 3391869)) (node (node (lf 102266259734690) (lf 129757136912476) (lf 102266259734690) (lf 102266259734690)) (lf 1053962173398220994) (lf 2023651) (lf 1117018065000661092))) (node (node (node (lf 9961593097067773902854) (lf 7895981175048344272936) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2023609) (lf 1153042459476590672) (lf 2023609) (lf 2023609)) (lf 14832853203) (lf 141304358887615)) (node (node (lf 4093878299) (lf 16577331248) (lf 4093878299) (lf 4093878299)) (lf 106115557073053) (lf 17248821469) (lf 3309861)) (node (node (lf 8265006124671624773776) (lf 122056528871456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125907571875973) (lf 8389500973) (lf 1008913529116033048)) (node (node (lf 103915728511141) (lf 990869989521752078) (lf 103915728511141) (lf 103915728511141)) (lf 13893165199) (lf 16980549845) (lf 1008892088102420508))) (node (node (node (lf 11812470929) (lf 7084360466799689891884) (lf 11812470929) (lf 11812470929)) (lf 12953526453) (lf 139103322218715) (lf 8658067577)) (node (node (lf 18144022454287) (lf 1062947927880466446) (lf 18144022454287) (lf 18144022454287)) (lf 12819325103) (lf 130307497681061) (lf 3293509)) (node (node (lf 99517413531813) (lf 11811815472) (lf 99517413531813) (lf 99517413531813)) (lf 8486466157489772093634) (lf 8523735087) (lf 900827139535339566)) (node (node (lf 16040452263) (lf 1153009474127659040) (lf 16040452263) (lf 16040452263)) (lf 14832804051) (lf 17249018041) (lf 1116985076229275688)))) (node (node (node (node (lf 1597573) (lf 1035937875122503752) (lf 1597573) (lf 1597573)) (node (lf 106114751733905) (lf 1062946276331094064) (lf 106114751733905) (lf 106114751733905)) (lf 14430150857) (lf 114852675792886373586534460)) (node (node (lf 14429642899) (lf 8265042170506912530496) (lf 14429642899) (lf 14429642899)) (lf 9224227824150620029082) (lf 105785658228184424664121374) (lf 1157564759124213952)) (node (node (lf 8191210140627843104918) (lf 96766553096206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197744801) (lf 1108012517094375590) (lf 3342685)) (node (node (lf 3288670245) (lf 13288210502) (lf 3288670245) (lf 3288670245)) (lf 876635) (lf 1056849) (lf 1117002671837872200))) (node (node (node (lf 13355835527) (lf 6420223628153316507676) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 9445804930211334963268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1117015867253227720) (lf 139104127525053)) (node (node (lf 102815008792731) (lf 9150611991234194735176) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810925) (lf 70925010329681) (lf 3195157)) (node (node (lf 106113677893785) (lf 10335420442) (lf 106113677893785) (lf 106113677893785)) (lf 565315) (lf 7449976939) (lf 3441023)) (node (node (lf 128655344124066) (lf 130856782774366) (lf 128655344124066) (lf 128655344124066)) (lf 1695823) (lf 2056371) (lf 1135033563021803622))) (node (node (node (lf 87420906365063) (lf 7822320299542938452008) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564839) (lf 1071986461069115472) (lf 1564839) (lf 1564839)) (lf 16846151899) (lf 9445881521099734106334)) (node (node (lf 6241394717) (lf 974928) (lf 6241394717) (lf 6241394717)) (lf 9298023808194401697964) (lf 1153045214564941984) (lf 3522871)) (node (node (lf 11208532131) (lf 96768029491236) (lf 11208532131) (lf 11208532131)) (lf 7822338331541218279556) (lf 139104127590605) (lf 878307490923020316)) (node (node (lf 1062952877965025444) (lf 999883785980477466) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1071978770998018190) (lf 16443416757) (lf 810734804009386014))) (node (node (node (lf 14161240211) (lf 9298023798844391161900) (lf 14161240211) (lf 14161240211)) (lf 12953526441) (lf 139103322218701) (lf 8658034785)) (node (node (lf 52229017165839) (lf 1112497972765573188) (lf 52229017165839) (lf 52229017165839)) (lf 17114325167) (lf 130307497435301) (lf 3227975)) (node (node (lf 125905424130181) (lf 130853695766576) (lf 125905424130181) (lf 125905424130181)) (lf 8486466157489704943750) (lf 1144045712696983758) (lf 1008913530995081268)) (node (node (lf 131404458745999) (lf 7305703376888051138596) (lf 131404458745999) (lf 131404458745999)) (lf 16443416773) (lf 8523833403) (lf 864785696119324716)))) (node (node (node (node (lf 1335443) (lf 1117010364996714582) (lf 1335443) (lf 1335443)) (node (lf 864788446912544912) (lf 8781641067768174051376) (lf 864788446912544912) (lf 864788446912544912)) (lf 16711950551) (lf 139105067180253)) (node (node (lf 7895918115861830975622) (lf 9371954901322555981888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311931) (lf 140202833862815) (lf 3195139)) (node (node (lf 18144022470681) (lf 9530114062) (lf 18144022470681) (lf 18144022470681)) (lf 106115557105825) (lf 8121016421) (lf 3195245)) (node (node (lf 97318121824421) (lf 130855172161606) (lf 97318121824421) (lf 97318121824421)) (lf 1794253) (lf 1007733) (lf 1135023667417153620))) (node (node (node (lf 145138219417606) (lf 8486258964412544385052) (lf 145138219417606) (lf 145138219417606)) (node (lf 1098979476296319140) (lf 1153030364848586822) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1117015867253129368) (lf 9335178535360133824700)) (node (node (lf 837756402579759250) (lf 9372081032898448162936) (lf 837756402579759250) (lf 837756402579759250)) (lf 95509714830349899516968988) (lf 53332555735073) (lf 3195163)) (node (node (lf 123708011454621) (lf 140747824168986) (lf 123708011454621) (lf 123708011454621)) (lf 1728707) (lf 16846266603) (lf 125357412974692)) (node (node (lf 59927477723173) (lf 140753461313646) (lf 59927477723173) (lf 59927477723173)) (lf 5436465167) (lf 9224480056518695862450) (lf 702645114417414168))) (node (node (node (lf 927828394321764486) (lf 9150485872852442087464) (lf 927828394321764486) (lf 927828394321764486)) (lf 2023591) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (node (lf 121506840682651) (lf 16577708126) (lf 121506840682651) (lf 121506840682651)) (lf 4362592315) (lf 15504007331) (lf 3350935)) (node (node (lf 1859747) (lf 120957285662756) (lf 1859747) (lf 1859747)) (lf 98531217821735768226848834) (lf 1135037413930598572) (lf 900827138461597726)) (node (node (lf 12819243183) (lf 7305703374689027883040) (lf 12819243183) (lf 12819243183)) (lf 14430150867) (lf 974935) (lf 774711504548495400))) (node (node (node (lf 5704491033) (lf 8264979113515059462196) (lf 5704491033) (lf 5704491033)) (lf 16711622825) (lf 8265136760400524181660) (lf 141304359002337)) (node (node (lf 88521357615247) (lf 108863664291910) (lf 88521357615247) (lf 88521357615247)) (lf 70922862567481) (lf 1062975421309026468) (lf 3178833)) (node (node (lf 8412490009117514285188) (lf 120958896275516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4899528773) (lf 1144045712428351662) (lf 1144021520219095098)) (node (node (lf 3288719401) (lf 8707709976285125509168) (lf 3288719401) (lf 3288719401)) (lf 12618104422856248672326) (lf 16980598971) (lf 1116987275252531244)))) (node (node (node (node (lf 13221798021) (lf 1144037460319125600) (lf 13221798021) (lf 13221798021)) (node (lf 483379) (lf 891820483728162884) (lf 483379) (lf 483379)) (lf 15101239497) (lf 141304224719069)) (node (node (lf 12416458905) (lf 8265096218100487585864) (lf 12416458905) (lf 12416458905)) (lf 68723570860061) (lf 9371954918371161194654) (lf 3227913)) (node (node (lf 10625756967207516225564) (lf 130851414065166) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 141300197695649) (lf 843817) (lf 3408249)) (node (node (lf 101166882300070) (lf 15838576720) (lf 101166882300070) (lf 101166882300070)) (lf 1925327) (lf 2056437) (lf 1117015865977405536))) (node (node (node (lf 145140367032344) (lf 9150611967044938924060) (lf 145140367032344) (lf 145140367032344)) (node (lf 1515699) (lf 9445804931310846591046) (lf 1515699) (lf 1515699)) (lf 6241869907) (lf 115457138711704186634747966)) (node (node (lf 981886983952621714) (lf 16577200160) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021045) (lf 141302345490653) (lf 3211553)) (node (node (lf 123708011454609) (lf 107762877497376) (lf 123708011454609) (lf 123708011454609)) (lf 11953940565910847266882) (lf 1958123) (lf 878300893584719896)) (node (node (lf 15906250925) (lf 882783597659455502) (lf 15906250925) (lf 15906250925)) (lf 6375989263) (lf 16712114405) (lf 783712106733486108))) (node (node (node (lf 97317584773263) (lf 9150611973642008690728) (lf 97317584773263) (lf 97317584773263)) (lf 8120639541) (lf 12839366271999406669852) (lf 8658083961)) (node (node (lf 120957017759898) (lf 17181335680) (lf 120957017759898) (lf 120957017759898)) (lf 12953575611) (lf 7315693605) (lf 3178821)) (node (node (lf 10773348927599370608674) (lf 140748495257636) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 127007486189767) (lf 1135037413527748780) (lf 1035935127954047016)) (node (node (lf 131403519221927) (lf 8707655924293503942688) (lf 131403519221927) (lf 131403519221927)) (lf 14698569875) (lf 2023639) (lf 900812294115098664))) (node (node (node (lf 1243039678521868306) (lf 7822320306140008218676) (lf 1243039678521868306) (lf 1243039678521868306)) (lf 94905178124558541550665754) (lf 9298167940976408625308) (lf 141304358772929)) (node (node (lf 105014166282383) (lf 1112519963132674118) (lf 105014166282383) (lf 105014166282383)) (lf 96718788228421268288241696) (lf 1892455) (lf 3342673)) (node (node (lf 6912598055) (lf 140750105870396) (lf 6912598055) (lf 6912598055)) (lf 5436416069) (lf 1056879) (lf 1035935129564659776)) (node (node (lf 4362477613) (lf 8707746005082144538672) (lf 4362477613) (lf 4362477613)) (lf 14430134471) (lf 16846119099) (lf 1135006071808557108))))))
set_option maxRecDepth 524288 in
private def p19142 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96a569c32104310e3e1c7846089e313a427885b686870f941a14a938b7e134427a4a578c8a1a3a394c44100d202aa393c501045d1c9601280468e470f141b4472180be07941e6805a8e3700940244715878e00bc02e471181e2174c00080468c7f0f1c01780568bc3169459645d783762d5a2e9c04315a50d161e18a9286830cbc1a04343865e0d1219fc32f067d0a061978342843f087c14043f78bae0fda1fcc5d707f10f562eb83d48ba317442f043fb8bae0fea1adc5d30c7d02b602180ac8157010c05540a9808602a21abc33106ad08be198835a814f010c053404b8082012a10ec21d045d0136020804c808f0104023435986620d6237ac2d714ad1b5e1e48af6847b1c8411e46b38dae1aca356c6d70d590e463928390800f1c9400346c58e4a1b12379c7290e4d1b5638a86d48d331c6c34c46ef8e361bba34bc7230d2d1a5639186948d9b1c8c38843918dea0e4234bc6f3072108f6366823c800f1a5c00346998d32001a34ac695000d29ae1de804114d52b262ee8ac89543176c5504a8f8bba2a3a0d0c5dd03412a261c18a8886df0cd41b74367866a0d9a52cc33514b1195e2ed86568ca3176c32843e1866e0f821a7c333069d19562ed865480e308ac0384235844a08d2287c5dd0a1d296e2ee8a5a8a271774289450b8bba142a286c5dd0a190db619a836c86d30cd41b444d9867213621a6c33306990d4e199835286a30ccc1a8440b8bbe102a576c3cd161916a62d48aec953f070c54f4b5780be076407b805b073e2a725aac05f16a700bc1e38a7096a306ec54e4b4f8dc21a725a6c4c916012d2e1e283a68dbb112436e4b0187522c02562c3c315892d261c9839d08ed2d1e02f80f70c72051c008806b06160c6c02a8b4583ba096a5a1c3a906660fac1a94b41837607640a881a7153a0e7c2a1828f00b52cfe1e68b3d83ca15ca574c3cd15d12cee2fb81ac96730c2c0f18218966f00e4351c6d70d452cd606b8638962b0ccc1d483eb003e0d3a0bec53f03b606a20bac17d001a05d2586c02d03da0162082c10504b51b7622385b68d9f08f436e86ce96131a3c58486908d831c6458a46b78e4a1ada350c6a10d8115062a08b0c96670cdc1d34a618666007c1a84719844e2982385c70b0e321b92598c5fb0ca50a3e11382e9051d2cbe0f58a5e965b16ac29e850f0af112e625c84609657089c1474b2982a206b2593c53f03552c96069899a963b002458e4b2387ae16da590c19515192c7e0098176963b004c0b94b1183d614fc58846a18e321a82357c7250d5d2c6e17886528d6b1ad439186de8e071c843814b198d6a1c8c35e4b1784f2096a58ac1eb15f92be63228af88d871b5c3614b138a7a14ec2db4b11835e004c02e40dd80ba042c06e4b0f80320e9a05dc45101752c360ab81ae961719142ba4b098b7a18da583c3390b6d2c160a8817284e309c41914b0389561182568cae102910e361c6838b15a12c061f5847695ff1c643604ae58a7e06bc57281aa8e131c943844afd8a7e15d257dc53f074d2be626084a095ef111432284bf09412bd60f5853f15392bce29f81ae95e3177c2ed84a495df0e5c1c985df0bb6126a576c24b0b661432575c05f15d3079402c4ae7850a02ea35dc7190d752b960a881ce8c43100424d46158c2a18842db4ae38bce10da570c30f063e096a56fc22b0452007256ec1eb00b11c3e37f870f07a20e2c22f4a81875a2a02251c0fb01fe096a24fc4a3073a127a56dc39f074a1272555c5db05d62aaa329c5db0ca52b6613b819e84d70894135823495af00e4352c6a50e461a6a56ac6e10df11a7e38d869e8e2f1c9438b427f843e029413f472d8db21cae396872a8bd3176413b85e895a7110c07880a695a301a40534acf8d4e1b8639286e0959b1bbc38d86a895971c4439186f68d971c8436546d18e5a1b42564c1830a1d2b1e2ec85e8955317645544ac588021272561c3e70b6d2b062ec827715512afe1778572957b172411b4abb81a624c2327c5db0be2193a55cc225058a099c2e48234955b17745564ab78b8a18ca11cc22504712ad611282670469248e0648922956717243194ab18bb216fc55682430bd12abe2ec85c304da17a2556c4d10a1d2aae2fe8652955316f42f44aa78b5e096a552c5f10b6d2a8e11385db0bfa16da119c225046508de11282368e031cb43804aa18be2194254fc539153b05440d446b18e321ac231cc44b017118d631c859f0c6916862d584f489fb171c31b44f78bba061426b850c865b13dc2d084fc86530cb4120832895370904127819c9533172c2794a9784ea067a54ac31d061a096a549c40106d11b8e38d86e2952309bc0cf824f06490dae19a836a8a2309bc13a81488343060c288419b8336090c0d04a8f830e13442864a8d86fa29d2545c1db0ae52a2619784dd06852a1e38c870a950b0cbc27183429507064c01d4a818a720e9a53fc533074d29f6197834302be29ee37386c78e2a1b1a53cc44d0b6d074e0e9804894ef11441d34a75804e00ea024c041009129ce0c784e102b929c60ec805894df09c419546eb8e461baa536c09b023929ae014804894d31c8c3524a678e461ad2532c6b70e4a1a9a1eac3d507f1298e2ee818304b5298617585fd051d297e1e6805c82c7058c0b7801c94bb176c2b58a5b830e144a52cc03106dd295e12e829305f9) (ReplayFast.packedGroup 6 0x55c0d6801d13ee007c1a588b1039d27de1ce844508960c3c0898259049a1b7452c8255024e27da647c593121d323601483bd009927de190831f033e27da52cc50314b127de1c4843713ee13444538a1f870a0e0c1be8a1e914f1f7c292880c90a7229c29288508a47148c42948b1874a0e5c2aa48618a52147c458451d8a3a149c295886095bf249c487806915bd322e1d2839d191317742ed856e95d7009401d4143828a0c840a14adf92d632244b0414380c6050a50cc3a1049a00d456f49f7874a0e7433e856e939b162c2c488ec939301a457549bd889611144de89cd0b2627424dec069143227dc0638aeb137a164c4e449f793ee29262c98974943328642c98a489913031c575caeb0ba729942e948af95e6150411486dc90bf15ac34445238a4e14ac291885e90a7214c2928529115d214e42b852110a5321e2c98916990b177c22584450126044c2ff824905da150436e4b418892112c1cb83a1073a07ac5a08b110bfe2b92588c14518c22c42641c0e509393206017834498e731cc1b98c7f8df231f63708ba4882310441b4447f805208ba23cc479072e11fa1c6c0c307191196543846498f709d40ce435980520d6263cc45101f21272040c72901020a6c2314b6b88822daa63bc539035931d61a0870b08bd31ce1b98c3298e3005c0d64c6f804e0d622afc2850179155e2ab83990abd31b60c3850c8be717cc2fa83a698d70024009817a98d307bc07f805a98cf0dcc1e84c6586660ea41d34c638a7e2d42630c2df16550bfe01783c700b10b6616c82fe98bf0b2c1354c5d8a66156a62dc5f10ca53166004836a960710f45814c57888a31561e483a698a71b7430b847497df30cc5f786fa9683076429f83cd07761c841d3801301ee17fc57945d78bae2d02628c2f10cad30b62638c2c989f14b4301855a989b0e7c56d849b05e21942625c05f020205225a3c0d7168d31261d28558988f035c2258476988b0e9423b4c43897e2db2620c3e707da2fa261fcc3107a130f604f809d04b52db61e48b6c96cb2d9434d4be78abe15642f98be698770f2c080805698730c8410d4c378d5a1bfa61ac6f714d21c92619c4b707a130c635186fe985f191424f4c2d8c4611d2615c4ef03920d4c5eb855898531bbc37d4c27845e29d628f8a74984b04043904a7389c229cc53d828098471144088415d8a6615d2001c2810dce1ba436386a302ba000c01d4c11889e3042610c44f089a305260fc029077a011a60ec40506d1074e1e081d298370f945d28b858e162e1260cc4010a1a0dba2fec6e50dd21ac4351807f80fe000401c40a780d2029a175c5fd05d61942350c383004a2fb45a78ba4823b1a8408e4c0381de12b46014c1788aa114c60ac4e509d616da609c02706fa2fb434d86eb0e4d30462a183a6871b00945f6869d0d361adc534838c981f0fac1c3834e981b12f423a4c0b8b8a13d2604c44515012d1602b8b4500b107b60f681ef04b52d161768b44970b12b45c24c0782ca00725fcc193007d1c16120810e814f03a422180a68d9f131c23a443f880a096a015c02b005a096a1fcc3ab17f10416084810487ab1b3c38283f907aa10fc22f4c05963204725e4c3351791300e5fe811d15fe1aaa600c03304b52ff61df8bfc871b039c1c6804697ff01a403f4bfd81de011a5fdc3fd07c129de2998a7697f313bc5d94bf783262a325fac02500712fce1e4853f0ae52fc61178acd008d2fbe34f8bed813600e25f5c1d503512bae1df80f100950a3e2fb828e95bb0f3456e43bb879a2baa1abc3bb0a020d5a5f4c53717cf14d42db4be5875a15625f1c5cd04712f860ab84f897bf05cc0bb84ed04692f76311855a97b708bc0e884ff0ae52f662e4855c97af14dc29a83ee97ab1b742db8537074d2f4e19983ab074d2f461ff83e0979f115414680bc979b06fc2ac45198a320a02530c3ab14c12ec61df8bb09797005c0bb4bc98a662d2a530c4ef14c12dee5348b7b14d52f1e1178acd14d52f16224844b16552f0e29c81bf03512f0604f814a977f064c5bf8bbd969e00ea5dac3ad09da139c5da4bbb81ee01725dcc4530b6d2ede0f58a9e96670eb42aa86298c52185c36e8b330b6d2ed636e847b08ee185c5614b73877614045b94b37966e1bc25d9c533039215625d8c0f1008d2ebe0e185589687007c2778b4297470d441a78ba3074d2eb630e85b697570eb45d4c6230aa92e9e2708280974b0f941a04ba3889e13941f74ba1899a1a4a5cfc01f09de0d4a28cca750a3208ba5cec6930d222e6e2f8865697330164091805c972f0bac2fe8656972b0ddc393c3bb0e4d2e4e268850c97230e4c1cf8558971f015c015825a971b180c2314b8b8a6615625c4c195070600ec5a78340970f076454f43ef87d20fbc2db4b85887a117a5c1c6eb0dbd2e06202809696ff13841c1828096fb13bc2ac4b7b83a22a7a5bcc2e716552dde1d584eb0aba171c1a94b758b8e18ca5b9c03b045e2dc6375869a96df1ad45b54b6d8c8a126a5b5c0690192029a2ffc5ff051d2da612d8b67811a024400e4b6594d2011a5b1c5cb07e52d86231870b06851ad635a834294ef0f2453b4b5f83a201225aec1610102136c1f183528d3310041b340ab835206ac0a6827d0d321ae40554b5b969e0a025acc6a70d6e2d5e03480a6965b0c840a34b0d8a46149401d4af783ae)) (q (ReplayFast.packedGroup 6 0xdf439345e18bc22caa2bbc3c30792142a2b8c577073e15c227ac4f9075613d2616c40309390d261a484f3075a0fca2ddc1db18c508762dd821c8e5b1cac1ad42d98e5a0b62600c26d046908ce13685c3046522461de889097b718942ad4bbf8c5e156a5ccc5bf0bd12dce261814895eb06c457a455f8896157a5a7c61f169d2dc631685b695cf112c06c8ae696cb1014284825a813b0efc04e4a6d819e29b25a7c6130b6d1a661e186988c4f10043134b4b80521c9a5a0c3a300392c7e19a8c80961f170c135403996ca00e257cc02517d92b960048b1e95bf004c27b836a95af1344285403d96e200f254cc1a7002e02f253dc02706fa2dca50cc3c915f127de0e6853910d5273627684e70b6d27261cb8c48937b03bc02748e7879a00bc281836a8a331be437b86fb0dc21bac34f851891c70a140d541e988aa0a240f44359877a0d62457c1c3165122460148a690dd62f6c02443598dd629a40148359008e0fd4641486d870600945df486b82a20a140d64865804e08ba1a0c3410e161172430cc3d0291217e228840710af01bc1f04855866a0e1c1a247cf8c4a155a3e2c3ad18591bf60188c008d1b09d434686c184aa067a346c2750141189e22283c3093516ce01283b70b4f30fc01c4541804e0ddc01c44f18a4222421f8c6fd07a10b4619a8b4a849b00bc1e3836883d32c3c05e41cf870e0d320d2c38107a1050e292803e82270ea41a940fb877a0d6204fc7b70f8201e43e2409d81e21c9204cc86110ae146c42a408983923172027c02516ca00ea01ac03510de21a4149886c806b00d4435829b10cd00d614b82a510c9008601086270c3e027c07d803505a2013c1d2839d011219e4645856f0dba14142688503152e0e242914089809e0084313861f0132027c235846901f600d41688447088a0e740a3806303d632540f4805d0dba140c044809c8133112c22285ff13ee06940f58098813f112c1d2839d03b627240d2409d88160e242174099810e044a010c2d100420c643494021813e026416880fb006a013c224844b072e1a3404e8c5d0386050c64585cb115e0fc44de8021039d0276168844b08921a343e78ae503ce013c349809901f600d404e8425152e2b842d38a990a45027e04f804e81f70fac07d809883d3112c1d2839d115e1c642bc41cf874202160448085003903ee01a861f0c461674223844908960e941cb839d01f60d4c1268c8b09e103ee30f86230892112c1d2839d001a007c07d85dd039e272445741cf83b607a40e78b2b0359093627a815709a203ee2b785730e3203ea04cc2d1009e11e40978692806b02642d18227034a076c11483a5035a0b441cb839d006a0e1c1f58c0f162a167400481cf06d6188c42f40358132168c11381a503d6076c11483a5035a092c12682d1088e111420580351432007c2a081cf192e050c1a3842e8133168c1138229074a06b42d986c10131178e1db80488133050c11385a3034a07ac0ed81d1009e02642f18385070623c22f1c8cd0bc6238c2c688e68bc70edc0128ad7009115062d1823f044e036c64842d18bb2178c027827908960e941ce809d084e0b4436e859d137a15044e4c7190ae926f60f381e904b5167606d862708f10b4611282270b3a036c18c862705a116762f18227009e109c0d281eb03b607442ce84790c4627344de459d889611142ce46c189e6070c27c459d81821b020a1c623116103ee0d681db039d013e4e4858b08960e7402780db01f616740a181d1139207cc4de4143939207cc2ce81430896112402780db08d62b942f1868c9393050c2f189c88e23299c53483bf0e211aee35d86fc939316741ce844b0892013c06d80fb08d611143e7868d15ca074456f468d8e32318434647cf86421a4a2cec1430b4616741ce83970896112402780db01f611ac22384451162305462e84db0b9a16fc27681b1037e1a4c099812514f6243c4b5892713921f3a53dc0db089611145a08a7b12252d062c9897512aa26745a0892e8f9f03c43e74b4181e208b43e749c992c208b44a74143873a112c02780db01f6050c0d281db139129ee4888917121a0dfc116818f050229ec0b049c981b60304222844b03a22b7c643844508962b7c2c9899d139224ba588c22d031e058246ac5df0bb210ca45ecb4f151922e6047801c8d8322f446a89c911710fc611481570db9069664a88ae8287112c224804f01b611ac38c8c610d1d03ee0f58b9900261b04579404f8892112c1ce814303d632540278b411622188c45885ff190a22ba027c1431926111c22583a10632189c0e0814b028a11e402780fb1932173c1f882d100e200840d2801c9933189c23c81c103d6325445781a5192f111c22583a107d601c4010801c992b0e941ce85dd0bb615e2649c1eb088e112c1d2839d035206ac009822902ae016452f81270bfe189c16a84790b9e1b7455185d90d19324618c8627046e0b42642c61f0b9611e252cc2ed05d22bca1a5c3ed0db9050e222844b02860d2c23c86270c3e17fc64289f70226096445781db08661a0c031814a93ef094c17688ae8697050c225844507da0d2c089825305da0ba4457434b82860fb41a583eb02960e8412682590122023436e8157003a008403181bb02f90d2e1f68469028611242258445074a0e8418c830f064231846428113049a0964048808d0dba) (ReplayFast.packedGroup 6 0x32940d24b0b87922c2a67cc62f19f1354606b8d449a9f14cc1d68c5698ef089c1158c769a9b092c11f8d4d1a9e07240cf4d4f84520894277817899370e145414c7781aa02da1c5c4b719360f941c58c7498e708a41138c7691b30ec463948c58b26231446c4cb78452089c65b48c59a9623126a6c229044a13bc0bd4d4b8452089c0df8c7691b3162446c4d49875a2f22397c72f0e060fea6a3c1e5079a14cc2b94bef87620dec0138bee8b67026c1c285b29a8b112c658411d823a00fa102c2050e29135626a850c9a87033c4c24a99837a2a626a0c3ff1a3d34fe54a8b9c8343068456b84f702ed34f618e869297072e0c61f4d1f80de347a660c6b70e5127562bd858113aa304c5c389e498570eac6154c41898e188c1d68cc1188215525b8c3ad16e1275653d85811826275269dc3ab179934e61f584c70c461f146608c9d888e327269bc6230aad30fe0138c3e9a6b14e45e94d33981a2fec30d4cb38bfa266a542c1cb196529f622080c5097129ee0c98a7a8e4f009c5ca8b83151100f61be8027032600f439344e3950a1b9435884e314f92a6622580d9153108460dd8210996b06fc65a4bdd873e0e4c5ee407d819a08b403e415f845a057a698c589136534be2c0857b133d34b60ec8bc2992b0ce41ca83a30ab632542ac4d2b8b0215fc4d14d29896e12a44a34d278b1e26da654c2d51952037a681c09306dd2dc63178d028c37186c5b84a51896e2942692c1bd03512a9e2d28aa69a471a9c35486e10d3e348658682809847308c05e4d1f87ce0f82633c3b118cd124e249836e95330a1454c4b3b96762de268ec1bf0ab52c0e3048b029893130c6244039877e00e268dc1d704bd346631783ad0ab9345e0e88189042533ae27f8cea99e30b942ba41df83be33c2545c53f151533c60f1825a8abf03642af456594d6159423f4cb783b62bca655c4c116d9312e3228afd83b62bf261dc1d90e29021e04380a096a3071c65b431b80be32ac0f084c3020233c461d802d079630f410a831b189514b629681d916a1345602f81d91955084602f85d7062e07641084d1381f22b12688c1c70425343e0de817c99e712d46794197832e07541084039804a00e2686c5db0ae1342e2ec85db0d2102ee07c80d5050a02ea684c3c50d261a3c2f3864716cb1bf41b48b6506d5051e0a3814a9a0f1bf41a24147810e051a682c2a50fd92c6e5dc80be95870cd4168857518ae112458d43ed87da2b0a25cc6050971340e22580d908f534060c08ad899ff13343474cfd832a29ea082c1050e2930be2608c2e94eb29d464c4cfb8dd6326267cc0db08f12dbe2208b6e99ef0f2c080805c99eb1b7c544458b99b6162a45eca89032a22f2679cba50e1633ca245c3f501ca122a679c44107ca032422f4ad1899a2b422f0c7190bc133c62ef85db093d33b663f8c90851f017414781ae94fb06dc04d822d019a33b453e4cef8d462fb2676c00500f917f604d8ba507ca033c2fe4ceb83a215c2232cba507ca033c23286e499d314241b74ce782a613621fec3fd16d933960178ce388020dba670c01702f532ee0218cba99bf12dc5094cdd8c8a13043484cdb8b1233662c9896c99af16244b64cd5802e05ca669c1ef0e2933261e38cc8999f0dfc1ba88f896af0dfc66744b381862d5a17dc2fb0966047a65cc0431971334614282d28b17267c2c58966999f0dd44c7462d869611dc31686dc869711ec1a58478980f05c46034bcb80162f2a666c33507121cca665c397074a156a5a2c02d168933262ee85df005e0dba663c3e518e9024602f81e5195631a429983cd0aea024410b85af0642194a5e6c539179927ae25484b513d533162ee836e9987072c5df4bd5875a2f52660c3ad0aaa0e9423a4ca78726329a28cc0270a3132fe1e581e50a662c2a65ecca518c132ee1d98cb988861a5a65bc1990945273e220843d139d32d629c81d9035532ce29c81d911c532c611582270179294625884bb14a132be2ca897e8b9b17341354bb988aa2ee25bcc1ad16f206a2656c397074a1572655c3cb0202016a5c7c00f003605ca251c23102e908562518b8e812307941e68533167e2ba42ba8215042e016c04882f104de298a654c2cf015e0b525f0c539035a22bc5f04c958b8a13e260cc28115ab2b5464849bd877e26f228ec3c31831026628e80988043132c01045d780be175a12fc1c51929087612f821c88ff0ef423f486b838221aa2cec4cb0b3931a61e68c6897f711345fd472981921ca2457c539115d317e2e48c5e994f0e7c2ad4ca595aa0a02651c3c3066a3022650c44b01ae11ea64bc62f192d122e21e848a95972b2c2474345866a0d1264fc1db11c52afe55f856e977f0eb45df4c9d8892305264dcc7f186532661d8837b10c930362228c0c992f112c06c847c9837033c60d4283837a0a0c0eb81a6992b14e414181aa8d77318435d80a69927119c1d34c91876612a41e84c61876631825dec02517f92c1e19b8b068d670e0c0ca8bbd1511029e06180a680ff12dc1c083e50136033c38786a30d6601fa5ffc0c317fd321e448869a990b00bc42a4c83866210f41dc86969903125c3294b4d8896035c5a64463887a118a1f8c45f07662a1c1f84c638a7206a25cfc3ab173d303e1d48c0e986b0edc61a8c328bff02d42ff4c6189620f42624c4010861011e1df8046987f))) (q (q (ReplayFast.packedGroup 6 0xf941c18c7488b719ac22d4271827209c26e2c93d01a625124f2c5bf09e5277e067896892ef27944ef493d927a033c4bb4a4994922582161c2c31569370e3418c0088b7116c3064dc186ca0e9a160c4cd155d04be097827084cf099c16083229b7f0fac23c4dbd8dfa0dba6ddc5c1180100ae015805c9b7301ec03b873e8b3f167c6004db784ce0b041924db58ade061c2ba4b7d87562df2454c8510a3e22a26d9c1850a1e0ce400e43e78c460eb40e48c410ab6332c2768be907ce1f122f0c53f15e634942f04db18a660eb41e68c89160e1b7453f4daf838227326d6c81d103619a44024549863215226d5c1c518c518b61a5862d07ce186a6d4c4df02c132b62ef85dd06cd327664e8cac9b4f152c2a783a69ad318940e28c5c973730845cd487390e6156a627c6110c3a2c1a5fcc6670f0121ce30c862b160d1ac61c08002810301a422083e5174a1b7c3728a670d622a1c040472f870a2fe2395c3b106f630ca380c24f0482067a2cdc55b0ab2180c26d8d688b330724109459790e62204150888e87f70fec38e85d10b2e1664397835a87f71cac380835b0b360fea1c8c7090722313c2304da58dbe2e921f8c4a9087a0fc26d1c3cd16262cf25eec1bf17ba2a026d0c1eb19ed17b633e865084ff17b413f4d9f8ba602725acc09d01e2110c5ac4a8f86e61b7c37183590df6129c6334729951e354a35ac6b50e5127962c989e48383150c14381c09b3b0f6c4e6405980b2043a6cdcb5b15d53666019850906d5074e0128aeb0d4a074a6cbc3c91515348e1c08d22998714cc6614c87804e321c01d4d9595e6349438c4d938c3216da6c8c7bb04021f0a649c2df0d0a0af4193446f88de324a6c7c67518b530061398ac696d30bb45b448b9889e126a136c5c3180108de2e1826d046d025604a88b8876b0edc1da891e91e323144784cb78aaa072427c490586ee2192476c90511d9241e322862189821882482ccb7118a241c6a5857b12093636211841f0d25362e46288cc93bb02fc06f41a783b2069a44ecd63116e227247bc8c511ed23b646288ec8a2f1f9c3f285170fc5276e0e885e2907b206c40e865b103d20e64ed88390a5620f24edc5290a4e20ca3e8c9dd0fa2276a6c4c33706660e5423d83f29b0f18045834d8585c2082c195434f869e13e26a1c2e50ca533a6172867d06552d166a1893e9247248c49880c3128917ee2fd8a789247033c4914a1587860e224ecc5891429244612b8b44907f064c4a742dd819226aa13fc2dd04fd20d63a8801c903320d429088388fab149441f47d1895a12a44ec448981a62442243c489090e1f5424187d0890f12142438818968307540aa8b41035d2aee01983c519d124a655d89288fa7252c4ea89408913207c40a84890fa5308e2ec85db0d11210619984f2906f147c428410d821a14a428d8836821b20e428f8840816f0b8c05b810c83bb136c29081dc9577031c55d40b7984602da6c1c01b035d07763b085250f4d00b601681dd00a936064088521101935860c080531ac135fe04c8aad0a4513d61ac869a869f13d41a7403981de00e26bec539038622bc0a885590ab613b42738b3b0bee2c1c2db8453074d35ee1db86df0dc635e653486eb0df6307c07d848507a135de55585709aeb076c5934d138a521eea5d1c3c310aa0e1c5d1803309aa1a62622c18103e129fe1e68a7e940316045004717873231120d5c539035516862cf85a08b63220c149889488af16c42d58456871f1c2438b838e95372a6c10c4c3781e2013a359c0250d652ffe60f8c3718cd2e6e29983c917a52af629f8d5890df114456248698986114468945a7804e169a433c359074a2242307c3e317fd0aae134816715790a9e1c185fc83df07bc52f42a385460a9c15982ad10f90a9e151886f0562219a151c2a705560a8c434460d8c1a165c3074875844a09a412d430385de2e6a180c6750c9d08ee181823b06010a76157829d10e921e614a82a9054221e26b9cc61186e2ff267bc02f05fe33dc0334c0581d230125e0c4cd1781353600f8d4c992b04544ea41bb866632520cbc1bb032d27ae25b89ea9abb139c6ae4d1f888e347a6a0c4531a812b3629f8acc920b231448240ab808602aa6b8c5f9074d35be1c28c90943311440858a189adb12144bc4bc7805219141e485750ade074427f8bc6980b029c25880c3013630125e0c31f178135ae1908cfe9ad30a0438584609acf0e1c5304d5d82a6140c6ae4b29879a2ca22d3c3b106f6169a6b2c56f157e2cc264fc27d115d2ca656e853f03d6004c00a83a700b617fc579451986ee1462566c1bd193d07060e08b2893972b3407d49bb939627f407889ba916f19c445b4d638cbe199432e88989ac30bb40f848b78cda22da6afc4dd09c2256a601c0cf180529960788b6b14ca307a569c05f03ca2b4a625c4d106d52e8e199800917452cd607c8b3494af21540048c0e916b0f246254549898a295a26bc62518b906160c284d70a1d0e3e1c78548912f225c6af88930cca22d26afc6630ce6226a44bc6710cde197c44b492992ee03244944d5d8a6a1362208c4230821356e5348b5e9ab30ccc1d48c5680b3016417680569aaf13bc00f81769aab0eb43118c5c811f0f740478070808f009402347dd8fba07e43ec422985ca0b7c30041a78452089c0dd81a69aa700bc1e3836a994b) (ReplayFast.packedGroup 6 0xd14277838313050e461a2808b094e013427786031306266c4ce83e5087a0d021b6cdb5155a15ba1a2c3450116129c026817109de180c1c2836d130e10f464886f90e121174230807b00ee2d143fe813b104d0db61c2834509b60a0437186fb0b0235bc23989ae868b022c253804d09de136c4d2898507660dfc652418787ca10f425483408117022c462834506da0f3c0c3817109de153c2a8838508e6261c4c0843d09520ecc64883310b4e1e1c44086f900ea0e4223bc5dd08ed0db62a5854f05a2322c1b64473870a231426d82810dbe1ba437186eb0d461bec648846b079e235c1b6899288d70e1453a43cf8482152c13c83ce868b022c0c3800909de136c1c2858113160a0436f86e90dc61bac35186fb192226bc1a28a75132d061e045804d030e109e2c089a886af160451d418781162314026824109ce13bc2a584db06ae17741b6850f030e2a7a1abc56f0ae20ebc1e283cd03a20e144c282810dbe1ba453486eb0d4629d438d89c48117013412084ef0a96136c0458357084e15bc2b883af078a0f340e88a1f138e288c1408acf0e35109e1ab808b009a13bc26d84ff0bba2404511827907060a0452086df0dd60db451883b910c90db62a5854f1b3a0b442fa89cc86af022c02684e709de109c5228357009a0024481890106da15fc1ff8a470c222732213c4db144629145188a1f06c90f3e1e4856e86cb2e0c140408b809a09040b7800f001213bc2a5854f0b8a022c1f983d907ae0e9c1b2842713060f3c1e4899c879f136c1a186df0dd60f3c12683cb149630fc51943cf879e0d144ce43cf89b62b5c1e7849f01ca2dbc237892f01f20182213c3650a96153c2e284ef011609040b8816f0aa2136c21e83e30c06109c25589a30c4a25d40698b611305109e4288881115a14a445584271b8620a4447859700ea19944ba859b0c4a28a21b2c54f0b8a13bc026808b07e616d42d683d7048205bc00484e70aa20d9413c8a1f1b3a0934636846b090614ac293884910b62174239884c890714ac293848310c6370c2cc80630fd1120e2418859108e212c239cdc30ace07d42cc8a1088d70e0c512436586da287a045c24102e205bc2a8846b07ca0e0c639884f113e2294045851f0cc622842398ab10c4a1a0c1b2897488e7176423389cd0c22268a235c4ef1305119e004800b07fe0f841ce8368885f0f841ce8d7c86cb21c443f82a1111909e62ee800f09ce152c2a78577074e17cc22689cc8117213c29488a2809b13bc2a7804d08ce05bc13c80990116287c2ee854b06ca362c5da4365801e11cc2358dc1085d022e2a7804d08ce05bc13c80990bba185c00784e70a9615442e28c730dba0e9c1f68bb5087210bc04583650a1e090c050812d08d311a43ef447198e61b721abcc6d153d09e62338357009a185c311816f001e003400584e709de152c2a785510b8a1764554823f048609e436e89cd07da10c41d38bfb07fe143c50f83cf08de05f4031446f901e147c3ef446d87c22732234c5291021119e238800f0a9611bc317800d0016154423384950c722cea233c62f001a152c2a88b3b06ae002c26485510a96119c2388a9d017a0b9c05c846d08d2044404983e088d311c423386170a9615446a280bd0172273454e82e704b204421abc04d001e152c2a7855106ae0e9c2378c7308d2139c2e288a90dba16a62ec842e86af013430b816f09ce15441e683c715ae31cc1ab83ed08ef176404c4357879a0f1c56b84ef009a287c1e5839d0c2e188c0b7800b0132176455489cd04860f8420b885306ae268c2c089b686af0d5c2c7899c86af15fc25789a0809b003c27384ef0a96153c2a885c518e6013432783a70dba33241c4404d801615442a7854b09de003c63985a90c5e0034273804d06ae112c59d435786ae185c1d385fb071201841ae84770fd60fb232bc57f11e911de23b812d08650d5e2648060809b15442a7854b09de31cc30b86230c5e05bc0058657073a2a7c2fd804d08da132420a83e1139a091c1298257064e086c0f8404d8a9e152c2778657073a17ec2738a9f03a20ebc005855118e60dc430b86230fd627341f68bfb07c20fd41ff8357135e265c48f802501f61bc435186ad15f201344a580f1188e24d21abc3570afe26621abc3570de21a8c356857f136224846468af901e2253462389368fd723442c088dc8caf17142a8854f0a9613bc0078c730012139c1d388a90dba33141c4464f878e0e222d4c61709ce17142ec8423139a1b74180c41907c107de3eb81f70fd509062a88c73060205bc00784e709de152c2a785510b8a16a412085fb073a193c5558be08c9f176c3128d7c8bf70b441c442418be2176c00582410c9e314432b8b970c4a188c58d8dc701c224a408645a98bb617ec50a83a686031544639854f0b5217c42ed816f09ce152c2e28301139916a62f884e70a96153c2a885c50b5219343228c7318a916a62a5854f02de139c2e285a90132090633a8aa904822a822d4c5db001e16a42bb85fb074d0c062f88dc90602193c32b8dc7013137260078d9d1b9218943118675013215a41d3845301c224a441c4dc98be2315412782410a1e2aa404c4d9d80120f141b483db1791315662d800f0bb619442fd8c549153177c2fa8d9c8c6f2e6c1d583508b3334442cc863690a7214c55688a89b8f093c323850c98eb)) (q (ReplayFast.packedGroup 6 0x13ee32f865d0f65125631d8065092a13ec2108501057215dc3b8842b00f21d2215cc225057115de32e80648a0319743cb44fb8cba198c3d042b98bb20e8c1d085c3160e180415c826c892b073c2808064839f073c24a833509f62e6455887630a3e1eba27dc495016e01943d484fb08521e4419e84210f2d159e3c987ab067a1e622b2c333066a287a2a5c2f1190114ae19e879c80f71dbc03d87948a4f36e43b680750e89140632e878288cb16f4232847a89f719b433987a0827704ec39841e983d2019227cc33906662792239c01b001e11cc0bd41cf839e01921f9c5c107e5131619c83330b7e13ea24bc33910811256336806489230e842e08d88891319ac3aa42e185c233c20bec01b02f90ebe24b8aaa816f019405b8333091107760ee83ae8913161c2c78a26890f0ae40d64483915e17dc559447d8f5a14843d240b780ca02dc19985910b1e27ea23dc5db0be22c1a23bc2b9115d06ee1998335071103662df84f8816f07cc476839500ca03640df81bb08ee02dc1cd8d7c88ef0ccc32b4473973205ca06cc0d907360e8c644839506720ccc19a8aaf08ca11cc12182770bca143c58384770ade17c465b4477872a0ce41998337171e13e45f3447387460e545548ac70b7e1552232c23f0b462b1a1b9c78f057b14a43ad40d9866a02dc0f988ed07360e8c64480d906e60af41b64373872a2f3206cc06507460e542ad81e9041a036215ec3a3072a0ce41cd86290be22ada05bc06507460ccc1cd8373016e322447a40b786660cd447785db0bb209642ee83a10736006428087ad0f62196c330863d0f5e1dfc4798317057a0b2457889d5016d0dce0f988ed06b908a61d183a104e608a4193436586ca1e7c33387a086cb19ac33787b283e31e24335879083d3073c5fc8782839f19c433687b281b31ce4333873a80cb0ccc4c681cf136a238446f83350706036403283a3072a0cdc1cd85590ab606ec26d89cd0be20db41b289b6839f07a4032801b02fa0ccc4c68545066a073a0f4c0d9066625c445e898c81b30cd44cc406588ca01944d58335133207c44a688d91345019619a899911c2237c0f8894d08ca01941ca8339003207a406c893713460dcc0138bed180a026c34e89b10d5e183c69941e980ca0ce419b88e111be186c1d0839508f611f419a899903e2253423281e9126e107c4d1837301861d420f4c06506720cdc47088df0c360e841ca847d07460e6c0f483ec88cb01940e28333145a1624514432994d21bac2b242f98a36147c3b0406593460be4194806512e206fc2c489b4865307c44a642f983e2268c1d1833307360cd44c6894d13320dcc18e8c95136e009c59e84ff193233bc378406592fe07c40f982f906520194398442f948e306c52643af8eba14a43d341f183e20c764b8822b8b26268a0f8c22b03e20e5402f89a30706248418e828109b613742c0886d136a26dc5d9895e86bf00140ad430f946e164c4b8422b86660c3c1158970861f0ccc51481f100be270418789f3066a0ccc510837b07460e6c2c08193190e28ba187c333145216042dd8a2e83e30ccc0f88a29061e33321aec3a3072a072c439431d866a26641d0839b1af62a3c4d8430f86660cd41c1837b144109061998335143e3332115c593145107c619983831999074e0ca81d2839f26644db8727136902060638080830f24bc064899a82df0ea41f581ce821b112c6a4408b83b61782026c22b00de2732025c04b030e1844312808b009a05bc27385c503e210a434284cd0722038c033806108e604320f8c04b030e022c00784ef0a96153c0f88241074e193c031832100c109060f8808b09de0e24025855118e6061c3088009073a22a41b785dd139a0f6423b8067063a01820f8c08b0aa231cc0c386110c4a0904005854f085d012e2a884ef009a022c1b88c73030e1844312824102de002c301804b043607c425384cd0722038c6c8896312d2119449d41f18d22120c6858423083211b2025c1870c4a022c0268241001e13bc2a5854f0d0a120c1d385fb0096038c092838907860d74243899d0b0226ba025c4e70116152c007854f030e120c1d384ef0bf60d7c32783af0d06136c2a8804d06e231cc308862502de002c0868929072202e461c830f01ca2a740f881d104ae2734248835d07c20f8c02584271335012e244804b0d4e1b84262833f0b02260a248c4910912012c35386a90dc21bbc24a8b4b098b2e944c54495974a2602248c991135233f44b4435f86be142a241c55109de022c63981870c4a00242a7839d11520e241b785dd1af911de2668683027210ca239c59903ca31b218ec683061a082c18e8433010e00aa217cd0b0d2227342118419085d0d0668987ca84f310f42558340830f13bc0c3898d09de163c4c1418784f2022c1b8804d0c06061c2c7899d133610f425583e50681061e4d889a3030e26aa230c593079f163c4b843458b1e263213cc08b001213bc2a88c7304f20e241e18ce2811701340b7800f0012139c2a5854f01160d141e78461047e092c55480990aee2ab41d3849106d11186230861902de022c1a284770016273413c809908422fea230c16f009a022c1a283cf08ee003c00584e709de153c2e286330b5e17cc2fb82790786125458d8a1f1252038441d851f10650f3e31284c50d02038c41c83919b8a033449e43458722) (ReplayFast.packedGroup 6 0x1de21c8077086d046e27b8d2c823305dc0ba81530b9e16da06cc22104461a5205ec29116f102e60c18aac814b003c5ee40778b962c8a03ac2b1055a1fe2032c00f166235c4329402b821e00aa02ec51f08fd006e2ef85a880330ec46338c29045d00560c08572801f06ec2b2800f0ef204fc3c4824107460e6c3398065002a1a3c3c982db003208040fc81ff0eb61d9c3b280770272068c155856f0eea1dac16185ef052609743ab835b02320b6200cc13f0f12003c3bc867300ca005434786910b7a1e4c16d8d0b06720cdc4768c4f0c2a16dc2f585f70eea0d243b580190f16006c11d829300b9006e08d8b0f0e8500662de8496802b003c09f87890ef219cc03283a3072a0ce419b80150f221a4c00c801b0a8a155406c85bf0eb62a8c1308775052e0b5c36d86f308b618343c2845902f9006e007813f0f121de43398065002a1a4c19c833313ca1e2c00d805d8a4a1d6a00dc0770a2a1e3200cc015001e04fc3c487790ce601943498395074607cc100875b01b215542c54015802a003c3bc813f0f1219cc032867503ba11ea00ac13f0f12003c3bc867300ca19d43c788ed040206ba007c13f0f12090400d800f002a006402e8075017a0b9433c80650172089c11f88ed0eea0cac1928595024e04cc63b88e90eae029441a41af864e1d6a05ec05d0f2604fc3c4866300ca1a0c05e837282730ce419a85610ac6296c3c640bd8cc60194341833c80eb01d412040b98cf211ec03285bd0cde1e3a02ec24100ba01d610580bc80bb06bc03a87670f22017433e878f066a0ce452e851b0f1901d6107879100ba06bc33e878f0b720b9432c824100ea09c43a182650e3a1b4405c8323048609bc09c81c6817309041d0801b001e005400c812702661d5c41a80b904fe1c643ba413986720cdc19a82450486102c322851280eb1e4402e81af0cfa1e3c2dc813f072a0b9432c878907460a4418c81390e86099403a871f0ab61d94379854712ee07d450784b70c1904e63c8805d035e19f409c420f8f2201740d7867d027e083c09cc13906e502f605e8240841f1e4402e867d086d01d600d800f002a006413382c70ed601d441a41398482083c09c8066835f0a540d7875a852b1e4402e813f0d1201dc06c82bd0f190a4e14982950ed60aac3b2413f827e0be419ec78f064f0ce419a851b15921e3217cc13f04ee0be43c8868115510be609f80770f1a180c06c82bd8a2a1e2a09fc75b057a1e3c09f879100ba19ec0d7c33d0a3e1e3209fc2bd0f1e09041d1801b0d02019423287930cca1de409f82731b0a324c0d741dd86720cd42d185c5064e077211dc97505f208ea1a4c2930dea25d417cc97b0db215f439641dd86720cdc17c81dd0bba0cf42e28aa4867b0ce419a833d0a1504f609e8a6e85f30be43af85290f59071e0e382f90ebd0cf61d1800f002a0e6c00c83351b6a36cc2b74327959211f428a851b0f4d0c2e12286c084cb09942e842fd85ce22ba06cc3a3072a0ce419980d90b7e05ac2ad84f285af0b5c14b82fc81b30ce419980d8838f14a40e342eb874a31320f4cd4d03d10b8e0e58bda853b0aa414e429f8cca22da13fc29f04fd0b7e1398ce8858708246b042b98b7a370a128c3c51b310176301805c84530f1456142039a1634220f8c3bd178d07a600f8c2a839f033c1c5413b8b960d2205bc1b3162101ee6a88b4680ef0ce419a8ac880bb0194333807b00ca125402e80b705ca01dc09d832b048609bc0e3c339066a0be428787ac8277017439c813b00f602f61d1801b017904ee02e807b0276082c39c413b80ba01ec0328495016e0b9403b832b066a0ce452e87ad04de0be205ec20d035102de33387b480bb02f4210807b04e6176403b8495016e0174114832704920b9458385bf0852159a02ec0bd085202f4210807b092a017415c87990ee610ac03c874a80bb01dc03d80bd04e633a42ec80b703e623b41ae842100ba13e409d405d80ee01ec13980bd002a0e6c6c2806100ba167c2a5413b8e6e1ccc19e8734817b01ec6dd8065027607c403b807b04e612542bb8ce90bb20b9419381f311da0d741d0839508ea073c26281c708e616fc1d08339066e006455182c3017a248c24441cf816e0194335852b0f2904ee216842300ca04ec557866b0edd04ee032866b0f2a01e43a3407b839e019409d81e9039e01ec3b481cf08421dec21580790e8101ee55781e880ef073c03d806500ee04ee335877c80ef073c03d84fb00f6073c1b2842102761d3c3bd80770e8101ee1b2807b026e108409e8aaf04061cfc3a680770ed9080e293875300f21cf203dc365092a0e8419b839b066a01ec128824905ca0b8c16f8501060e1e8c3bb87590942170c20587730f360a6c6b6417d86660cdc1f9407b82fa0d9413983250746006c10181ad05760e8c00d848700ca0d94248807a840705f41b28273064a0b1c6db849100ca01ee335807b0ea905f61758065092a15dc185836504e6003c00a801902fa17b432a820316822a9a101c3a1073603f4616417d874605f41018d8305d7019424a8577062e02dc199801b00320cd438c8aab05d6076c59a8bc306ee0e240f845778cd61e8a1bbc5770c12181c1bb8a388aef0e044ba44fb826a1cc21b2c3650cce01921b2c065039e1e042bb8364892b019424a84fa8aef04fc39c450187460e8412982df1b0d)))) (q (q (q (ReplayFast.packedGroup 6 0x2f41aa80d9030625640f4832d069107a606c80bd030625641bc81e8865b309406e41e9921a07c40d1c58f12bd060e1bc836481bb164c4a740d9817a16044ae40bd86f2162453d80dd03d202f406c89b3135a269c0d1848681b302f40f4818317ee1a6c53480dd14d607441d883790dd6219427f88c506aa0364299857307920ce44d240d994f6349c5fb869d0dc22dfc53d898b075607a44d780bd13521a6c53480dd183e03941bc83b10dd631bc1fa84bf0c462b6c235855a817b07a40c18bf70d3629a406e8a6b03a21a743708b7f06f20ec43758c6f07ea219427f869f0df61624462858f07a2129c06c85710742176c4d68987136214cc1d586410ae60b8c1ce8979065a2e2c27280bd18290cb62c481e906f203745fb869b0d3e1bec1d883d1094e03641d0832d135903661bc8bf70d3e1bec1d883d1094e03741aa80d9027e163c0f481830d3629a460f80e50d3a1b845bf86eb18de0fd42c488c514f626cc46e898b136e26bc1d583a715b60b8c4be846b0ab2139460a8c21017b0fbc1f0801700de02f2235c58914f626cc196c1bf030507a65fb869b01ba0ec41bc869f1af1060e0c1846b01ba16242c9832d12d9060e0cd819306f20374022806317ee1a7c37d869b076232442c781e908f503762398bf70d3a1b845bf869f0df6162446283550306122424888db123a26244d681e5063604fc06e872b134d1246244818308e62fdc1d883790d361bac43284ff1a8e365c48d4489830611cc5fb869d0dc22dfc1bc83b10d361bac43284ff0d3e1bec2c488c51922163c244891d079a2a2a244cd47123222ec4898d391241060e2c4818319b1121e2c789b488fb26c413389aa88f7164c3f08969098e25c20c1cbf70d3a1b845bf845f08f623142c9858f12d2231c0c1447b88e60de41d88bf70d361bac63783f50d3e1bec1aa872b0b1e32442c9813f12e225ac4878101185d11ce53d891f14f62fdc34e86e116fe262c46e858913662314239858f135234e44db447388d62fdc34f86fb118a29ec1bc83550e56324409f831b135d11ae53d83d488cb004c0d4432d8b1e0de42c9832c88bf164c4b1445b8366056a215c5811315102e60a834c86470eac29981c506450fce2c083d58b2625ba0d1c6d7034603941fa89cb183d0ce61d6853303b606fc5e68c6318ba35542e2818502ae076c6ba83391aed0e8e02f83a2874f190c3088d6a87471c841dd8c6915da0f3407b801301150e861e4886683d329a437581e9183d0e6e15287fc872b18ec0ae438f8c221a2a1c5c267130d0dde2998b0a86e71334071432d865a25aa1b2c1dd19210d7e2c08a1686bb2e6c5c5435b84fa06aa1a4cbef027d0cf601383b10d721a7c3778c268677034c0d9822d06be06cc1168b5c84430884648433387121f7a132c02904c90cb60f8897082c31b140b041b5836a06cc4bd42ad8b1227fa107c3c9041d0a4e2288caa84c309846194113879a0ab206ec3cd07d60ea422284bd181a3564580853b1816044c00580091a6603720c8c5331751033606682fa82ff188c6118c4082bf06dc30580d1071d045e1e48293066503b6002815e81d70cec26e832d0712203206cc72b0dee29a453586eb193205fc2ea837b076231bc37d869f0df21c2461a80eb01da00a46b98041096e0cc45758bf501b2064408b83d4835f07940d74039813600e219bc5330032246419b8d730dee269463381f1097626aa00ccd4709fe006425d84b1135632fc4d2433987920aac1994337805235cc44883c913490cd6275825e835307ac0d443338792322453c827e86530dfc5d34327837e3552192c1cb0c323172191cb7704bd003e0078da685f3003c5b342d9801e2da204ac00f01290216007808485af003c53f42c7801e29da161c00f180d0af60078bd48563003c60442ad801e2bea155c00f0be50a560078c568527003c6084287801e2a020b1c00f02c509fe00783a6803b003c00e4119801e15742f9811884bf003c0e28d690a660f3453f81eb04be2c9c631828702ae06142db8579089a0192138c9eb13d102fe02680be84cf003c6a742658ba62ec2130cb7b0ded097627e843884830ca46d2423b87ca117a110c7110ded07c629981f0827f162409f41af8bba343209fc949044206bc4a0813f07620dec46288bf12162fdc0c98a7b0d361a7c027894b0dd61bec2998c6f11220f244a3848518ce24fc2c78d39129904fe0d7813f1282160411d423f9a8e0614696423b92962fdc6a3869b09fe33ea110c949035e250411f823b06f625144858bf703ba163c648869b129a251c3228220847708fc09f823b128108fe0d7894114f6252a11dc3b106f6351c27f8c990dde1bec1e889451a5212d465f894c845f031c5ac422787de215a0f4c48518dd06be49c813f0b7606ba0eec6f70df61bac34f846a835f077409f8939035e07a42c088ea844701a40554221804e29a437585e319d632620d7c13f035e2504013837b0442147c28a803b96b600ea110c02706f6326437686f10dc21a8c690420f8c8a0db20d7c1af13a507762c0858913d9071e6bd828083771b7c37486eb0d4611aa0d7c5810b76278a0d1c445188505f60d8817c830734e44b8417d9aaa25c20bbc4ef0aad04fe2c9893a8057003c1d58b8b18ba07941e68d4714fe2e6c2f98aad182a0954121824f08a600aa09ccc311921) (ReplayFast.packedGroup 6 0x2ec435386b7193e02b214ac53315ba071423241a9805600644b381a9075a00642998917052a26741be8b2107721a6c375886509fe0f3429981eb0ae506a61d682ab058e00640bd819b008a0d544ce806303520df45a689bd12850aae1d68533052a00644ce801912aa24bc5fb86a501390a3e17d89a284f314cc5d7425f875a0b5c224819109ce13b46d8422784ce00aa0d4ca1f066502de36680b681f712ac4d140b7879a03940298395091d00ae00c899b016e06a4476802b077a14cc00c825f07f223444aa837d17ee1a6c53486eb112229ac07d8865073a0f240e883f509fe26742b88a65125e06fc1d58b8b18ba13ac27285f1044e16da0d4c25f00560d5450f801904f225d44c18019035221b44aa41a98a6600640e48ba507ca06a406986e50792329c543899d0c06118a13cc1cb0a6600644c183e503520e4c1e48ca705c6267430182791345097e2a2825e816f00ac0f980b685070eac29984ef175d00ae2a2802a84bf02dc015423f89ae2f7a11cc45704fd08de55588ae844719dc62d41a99122369205bc533016e00644b3819506fa011403183ab133600a41988aeb0d3a1a6c53486eb14d611fc0e884ff153e25540cd87df03521f5c0e28975044608b41a387db046e145a0d4c1b1036606a44ba42238d5e1b1419d41b58b22268a0d4c99b11c624bc0c38441044502de1aa801913062d5c4cd8967035200645d286e70dbe1b1c5348a6b03a22a7c4aa84e114e602dc0a68dab12e906a61aa801913062d5c4cd8967036214cc00c8ba50dbe29a453581d1153e2c9c4aa827d0366138435a897511c624ba015c02b0505063e27081930005054e60b827e805700ac00c899e805700ac1aa823e82331f8c29087e6805700ac29983cd0032259c4cd81a9075604644aa818f036a2fdc34e86af0d8a07140f58b2912ea019c05b833b09b60024006815317760a3a0dac01912ce25540c78533079a2f4c1d5899b119a23440da897501a608b40cd882d108a038411c8c1717b106d600c83ab119a23442998355036a1574315825e836b0eac46688d10669046629983cd03522f4c21d83ab0032266c466896711a213bc5cf83e3023207344ba80d316421a743848b8d02a714cc2aa41198a660f345e98b9f07b2007c27783ab0aba0464155830b0e02054c1f741a98032266c4b3853306aa260c5ab8ba50dce1b1c5db895514e6138405b814d12ea07140d4417b832a064c4f84091832a20fa015c1b100320d540bd81b50506362c4cf8d470122177401541b5836205ec0da82838032245a0dac019133e00641aa8091143e260c659894282f700640bd8283122e00641918a0f064606c400c8a4313ea14fc0f58b21036a2c9c471869d04fa33044e84323864600644b3432380320d5429981b111a223344aa81b312ea06a400683228507009c00c828282f7006457a891682a7054c26c850510ea05ea127c24f155a2afa141c9671306266c1f28b88842b267c3e789a2842316042c78a54838f13a467341998a6e0fb20cbc31702a207641418211032e34940cc839f0429036603682c2817b07345df40198b02036469883590032036446e88c5038e02f21acc0d907e509861d68c9681b302f42dd8cdb04c200a400c845901b202f41bc858f06b207246aa8d7308f90d662c7859304c2006406c80bd06b225c44b58191096203bc2778bff12c50d66133801884c300641d688c5017a09840e48bb30112355427684e70c2e36c419bc58f1241098606c801906f2099c1d68593121e25ac16b86bb0896249a0d0c1cd1a31006613080190341098600c8261084d006619b8365017a16ec06c837900320ec461986f70dd611fc27f8a6914d607440148d730b262fcc4b5433784c207a41308019005203641bc80bd07f20cdc4c24261803203641bc80bd0762098200cc0d900322fbc48c401986b2109c05e8019134e16342dd8968803303640138379017a164c4b4801907f226121b2c589134d0d665f780d88693160448f433d8b2625aa18dc1cd0f9d07c6530841f173d06ee1f78649117103660dd80bd0b7603620ddc5890b2625b41e781bb01b202f40e18d5483230eb40c841dd86b21a6c59041bb83d206ec06c859319ae0dec2c781dd12e232440f8896a837716240dd8cd883d3164c4b441bb991e02f45db80d88343160469840d98b0203646984183898631e206cc355027e060c2c0891f03d20de401480bd07620fcc0e481a11316146406c8c67135e129c0dd828109b62c344e48b9109e9068605e89a907e607241bc88dd118a0d541d5801f14c213bc5cf81a1063603645eb83ef083e103c4d7855d0be2127c19e80e501f22dac49a432d98fa1bb218dc53519cd060e1aa813f030607a605e88c50b0223741ea81c78b1e0f9c4db4183918a03642c089af06360f5206cc37b118a02f41d8858111ba26a4254843d19221be428c870913160eac2778b9f07c62f5c22e85930c0625bc0e4855c817b02f406c858912b5036605e88c311820de41aa80d912ae060c09f81e912ba14cc0e389590b1e257c5d584db197a34e44a841e986aa060c609813e838f02f406c826712ad060e05e80d912ae0de42c0895d0a66060c486858f12be07c45d5895909b607a40e3895083d3230c4608d38830702f42c0895d0a6603644ab83550b26163c4a7895f1a8e2b4c05c8baa81b3)) (q (ReplayFast.packedGroup 6 0x1afc36186e10e1e0cfc515415d82ba0b94109411d8b76000207fca5104e1032e270823a81030e0c04040918706306a032c0d318e900ee04d80251805008e081864d093d00060118955004600ac000898e80072ee45e440018046000c00089830046234446681a512ce06440da40038002008c01d817b033623344cd88d11306000c0328917012224bc06e83291339024629983c517a60eac46888cd02a6071414281ad0aba055c3158bb880cb00ec0cd802302f600044c18003052a019c1d581eb1ad233dc0324003804625d44cd809100c6000c49780cb01fd000e29983c517a60eac46888cd0005024601189750756266c017811d125e032c5978b290046259c033812303d6024459740ff81c21eea001c1530fc614cc08c85550a2a16f400187e480cb0f1438a815d01fe019208ec3c503d602b601782ff1776019a048c127105e07e4418403b8002008c4c183c50a66322401d8091075607cc47681ca807700040118983133626740568917007624bc06ec09d01e21a9c35b8b6a815b0eac1e2853303e623b401781e5015900ee0f988ed070e00ea056ca5f02ba0bc408e409183e623b419a403b87560f142998c8902a62f4c2aa8351069a00242e3836b0007140c5dc4001804600041e2817d12ce000c0d881b312ea14cc5df40038706063a000c023133613845bf819307061b7c3748a670d4602445758917005e07ac56e8a5f19ee019c07280f7000600ec4e7892f036200041ad80ac8123008c1c1899b012221b448b4091805e0eec2fe8942804700ac04880dd004608340d440dd812203740d2802282fb099c1134091812200ac0d082ab01230e1415883b3004604340be81a3058e066c03180910fbe0e1c0f442c785620b1c0114191832213ac27282d78dba35220f4c913186e24aa0d1c023199223141d682d70892111c0f4802302fa23140d1845e82fb0ac4011817d058e164c436890e858f1204163417d804623140d180910b1e13842c9817d0d610ac61c28023075a231415882f91792099c224844711ae25ac4c38c15032216444d842f9878a2314661833507150ac617c8023078a064c2708d9b0562246a17cc023118a068c133833c857b18bc64e42ab80460836462833883d330540b741a584ce0b1a0d1c3c50a6632241d6802f1a8e079416b8ae90a061c5422382bd0c522ccc11485bf0ab6083426386928047008c4ab80230056254c0f4890d03460aac4a78063034a25440cd819501a30e1406841a589520edc1c081a50df61a7c0488aea85570f1446188c50a660aac4a883ab070a324437b8a69013a24940a98bcc855712a41db838118fe06920d1c02b12a6256448688c3118a068c19489508347009469185e303a20ddc0d141e9804600ac4a9838503d212a421e80dd078a079438a815d01ca18ec05b41e9804600ac4a989591b42256465f81a2816f0ecc56583d080ff199c40d4023816e008c03f891903d2269401283b711a60f144628533070a064c64d804f0d3a1a6c07886e114d224c45bf80490b1e26140e889ab17a60eac0a988b108aa114c19341e9804a234c4628c9b0d3a1b845bf8329130901fe011807f016e07a4240802f078a231429981e507761c540ae894505e20aac4c283ab023b0cdc032407f8046269405b8da1134a32fc2c7847c80470be405b83850326008c0cd807f09520bec08e838710a2133423042fb80fe09e405b82f90046117a171c067099e1f8203fc2f900fe02da08ec06701a30e1c3ef407f8046368419e402383260e1401783c50a6607941dd80230e2a15d4068811d0b1e01fc4a38645129904764c386450689034617880e507562f4c24c8b31128e34a4171897901a2026c08e42f985f6323c0c98385076e009457580590b26118434d82f912d50bee17d8323067621b41a1891a86770bec13c832392260c8c4c38025070a2a0c2c7869b131a29a44ed837685f702dc17d833a8687163c45a892086770f142998c89118a163c19d832913610cee1d583c5118a14cc19bc2e306690bee05b83c5118a0cdc1b882fb06690cde05b83c519221bec34f83ab118a14cc0c98aeb066a0b8c19b4335875614cc6448afd037e35d45e681530e310cce0698b028397072c1ae432990aa0e1c0048636864f18742db85030ae50bee1d583c50a6632240e583251716305427284eb07d2119c1a740b780560bec0d0802b1322008c4c98cbf04c1008e21e84a90766079402c8385004632445748a5f016e1bda17dc02b05f50c8e012805885f724544c88025076e326c02c869b04c2264c17cca6916be0dda02ccc9b070a04e202bc05900ad0b1e1e28227864e089a155c957134a1384147c37f197909e61bf8ad5065109862c7899884770d0c385823a84bf2aec12d4227837e35d45558afc8353164c4f741a18b262592077c2f904b50336312854881870734251402b818607cc4768355067200aa061c227003209e44a1899d12ce06a41aa802b075a030c497844b05ae245c0148bfd01de1a9c35586e115fe068426d84ef13062d5c19f83e304c21f1406641a18a6606440d080cd934603344ba40c3803200ac13c8943133a23344b381a901d201a405380c304ca299c48b86bd04be0a3a13cc019133a006446688d1035200ac1d684c9058e245c155892f01ae09e2163cbb7035109e65da8278855700a4221806901e2) (ReplayFast.packedGroup 6 0x107c1f089cd0c020a2415d8923068104ce6c5831504b61bf403381cd0016155c3448411024a101421683e1139a180414482bb1246027a03fc067099e300403f826900de04ba095c0970002003c0e6853305aa049e43580de812f000400781cd001604746c5855709da136c29983ab03420c1c1898319158e08dc1e28c890dfa36d42b7825b012e04ac09e8b80812f06a412d86fd03620d8461e8097024e060a03fc13300fd06c61e2812483530f141b881248343000400781cd0016155c27683971aba0b3c0d081a91b1a1334347869306022a8a0d4c3ab03420dc40078001039a0b3c2ab84ed09b60f142998c89072e2aac6da85750ade0d840a08191158e362c0e682cf05ce30f4005855704f6108c0d441a1801e00040e683c5034233fc54f8b050ad631620d0c251001e00040e682cf0aae13b426d83c50a6632241d58397155615d40d881a1158e07060c880b283632d8c1eb8b1d0e4506860e682d50016362c2ab81a1026209ec20b81a9838211b20d0c1cd059e0b9c6c58557187a10c41ff8dae826f0e0c4fd41338cde198c412412f903614a43f041258dfa307412d411783fa07d43ec40af80ce206c29482e280ff01fc40e409d8fee14a43eb40799a2206a410d4075804a348c04e406f81fe279c2178a28809b01bc026864104cd00d62768d5d0a66045a007c00100f213b427784db023a35741e28533191201d40d8803505c204bc6c580e301c22ad40f48125026e2ee40058b1b001e2a7c1468b0503ce2734004813315c230040578407093902be05780e3026e0f14170812f1a86060c1b883ff086d060e0a0883d02f705ec07d41418342268a099c409012d03e60f48b04815f04cc033403580f200d42e6807501c2038c14e80af01f22dca057c00100f200d414e84ed046a090c12285cd04da0f142998c891b1601d407080e309de136c16880af15a22aac11380b393460e140d04035828201e414e83c5000235742998c891b1613b403a80e11772003c07181b1006a02bc05982ed041a2a7c14681e7139a088c2038182844730f41ff814907c21334210841f1556089c1118269870a268a111c7fd055e204a0a0c0011aba01e427683c50a66322408e8d8b00ea03845dc800f04d60dcc3478641044601340a042239b1a080a0a0c001078a14cc644868f0c822f444e640d384ee0052040c17b052e068203ac3c50a66322400080791b16071400081b100f213b40408ab5023a0a7452480d300ea1ffc15987ec81a71f043de82af0f99002e0058cd4810300046c583c50a66322403c81c500f202042e6800102da13b411a826d023a0a740d882d104460aa41c8814b02822f0406983af044d088e4b0826b1b221a4c26683908103047414e80011b1606c41e28533191201e40e28081149107a6380826f002907162a78d7c81030a8c17687c305421f0203cc1c50a660f1408e80011b161c0400a8269056202041728a91053a0bec07180e103d214440e18a9f18d6088c03c8227844e19c4332882480f304740e28701056214cc1e280011b16005414e82fb0102038413481c3115e0a345ba827505ca2a444b8831f10061ee403c87fa863f07fc3fa85210fed088e1e282230ad6124a17dc1c50a660f1408e8d8b0e02005413482750562020414e82d10bee2dd404f846105f32c944ba42ed8fde34143fc42e595b22aec20c825085531f0c3e682a90f790b46457800084d725d4657896083971fbc33487f8838b0ac404080010386120c0ba4081839604741e2853301022a5c13a870104960052040c00101020bec15840818002072c1e285331912357404080e11b160aac30e8c5f177205d42a982d0810300040e580810c3a09ac17c4081823a0a740e581c5078a14cc64488b10aaa0eac04084cd0d26051c172841d157507161c880e30f921a340e241cb85620f14299829d023a00040e582ed063e0c9c07084cd06450c7e33c831f1b6a067a193c1cb053a13340a542ed83960ac400082ed099a0bec070829d00020c8e0f4814885db072c158829d00020bb40a582fb95720be60e1817485db13340e5c29d023a0f14299839101c6362c3e481cb0e02005413b85210f950206658808085cb1a3c3498647162d0b1e0058ce085630004155c1c30aad0a96337867311310a7e1e281b519a50a76000811d05372edc0314297852e22cc338889485330a5c441866f11090a5e336866b0cce224a14ac385070628a2040c8c511e223a44ba8081120109c61b7841506d507be08481ee83f7133c03382e3100a07ec3f94267871e2eb4345423b847616c4445423b84760a9414d8886847721dc14b887a844f201c32f880a841b06d4644828b163505e6121814f002a05e208cc1190a52149441041e9815e22ba0d9c3c50ad606cc1eb836e83971f240e2c5250f7500561858015033d06d617882ed0ae9005653180148367171c55241b1838600020d6c983067e266c4ce8b85128503ee4cd80fb133906a60f28060834b1bf41b88251087e1c8a0c7c18f1361068e40c85290fa905f61e2856f06c21292069c0d3135500d60be8035053a21f414c8888834326c44c68c19135506466b1889d053e199c44d417b82f612bc0c7c4a9135505ee4d284b5136105760f1815c823f05ec1d983f107a21be437f86e10d860cfc08f89e082f7251c0bd811e82fb0bcc43c803482f7))) (q (q (ReplayFast.packedGroup 6 0x36bc03380df10be108418e8035806a19b43388822806b201c3338808803b004426180028023000400781cd0a6600442ac8011000600566c580350001004608e801d00ce000400781cd00220c6c0298d8b00062bbc1cb8d5d078a14cc2ab862b0c3216dc2038abb093a06d4036801504b6041c038406d80060e5c1e28aef0002003c08e8d8b002207342ab862b1aba18642db840709362aec18d8053018608c454b8c6b086606cc54f4053955e0b940ba401d8002003c008831b023a362c0018aef072e07346ae83c50aae18ac30c807f0b6e101c55d849d0046040407e806304b60c4c18e801d0ce619bc403401d80da206a008c001001e04746c58003072e0f1429984ed002200740f4805316da300403cc06710d601c649180df0681014e2008002803b00442a78001001e362c0018aef072e07341e2853308022aec24e81b5195208c40b2817101dd0046000800f1b16000c5778397078a00743268649139a101c55d849d01fa096c189800f0002000c08e8d8b003a19345778649139a101c55d83c5072e127407e825b0462040403183d3019a153c24081cd052205640158545153e15ac1b7836700220f842118053045636b433582a480a725c403c829903721b243658703043a0fdc40b401d95de0e5c1e2849b080e36ba005c3c504a232b4092400380060074000800f039a002c26b83c50a66362c038855d0c320b146a1805302e901c6000800f0006362c00e81cd078a14cc040804b058a03e2029c26f00e1000e00e8001001e073400584d71aba0f1429981f307f20c945d98089060a0c5c18888ed1912350c26d84ed05920ae40d284cf000615d4105892302821f2c33787c6803b000400781cd001614cc2ac801d0002003c0e6800b09ae07c426d80b3000213b4007811d003a073400584d71b1607c40418d5d078a14cc0408619009632245e485b7087635941ef83db07b22edc26784a700c60214029842906c6089c0b182c30c762aac2b582cd011e030404a40538e462004009867100a6025c4088aaf0599021603184cf06e21c8c0098053012e0b340b68aaf044e15ac0478084812f0afc55581731582089a04ac09513f626ec05b89fc812b331c4b4401d8016000400781cd0a661564000800f039a002c00e84d709de0a5426d814081070004007853310d50076000800f039a002c2998559023a000400781cd0016135c1e2853301022f246b28bb70002012c0e6801d155e2e64582401d80c6089c62d856b0e02023c00e812e8103002c000800f039a3172029c2cb026205cc56084348017000400781cd078a14cc00586190a9e189402982c51a8605d46da857504de081c0cf40538002003c0058625046e014a036c67109e1014e1e2853300163224007854f0c3218ac1cb8001039a35746da806d1b1616dc02983ff00de0c2c380887518d60da420f82c707c101be1cb8bcb15ca0f8420f836880a701b4000800f039a002c315854f0c4a01fc1d5805300ce089c4b8829500de20140ff87f280ff2abc2f4817480a7003c005862b078a14cc6448619000235740368d8b0b6e15d42a78397039a01fc038817517962b9416583ff06d20f84212814b028a014c031407f801e002c000806d0c4a153c0e6854501862b04040822700fd0206000806d053501fe4b88593042901b6299800b078a15d46da8c89001e18942a786190c560eac1cb80011aba00ac2b081f316a2078c0f288ed15521bf40d2825b0b6e020c204806d06d20f8420f8425170201fc030822700de201440d881f102a098c16d83fa80ff03d403f81470412068c44b809680ff00040e685450246089c10a8141031e148440d407983961fda038c7010616067c53181810af1007603884ab096a2832005c001001e002c23b801c80e3284c2578a0a803b000400781cd0aae002c0b8816502da08c411284db078a14cc64483ab072e01e403f801d15562abc03882d301be02040d281b50c9602fa040c4cf0102050407d8296803b190432389cd0dfa007403683dd04bd01c6299800f000207341cb83ab0aae136c005823102da05940b8807900fe08941e28c891aba2aac55782d301aa01c409a809d05de023c04a8970813b0f1437e81a504e205042b5808f012b163c4b3407189b60f146448071053e0bbc031808f12e20a5c042808101f5023e3ee81fd03ed02161c2813680e31bf4329801d0b5a023c09d8071010a10ca03fc225078a32246da857505b201fc04a868f0d1610a420b812506d20b9c00889dd05a502562678aaf112e25c44d180ff03f501fe03f868f05821a2a03fcaaf00fd01e6000800f039a155c005817102ca05b4118822509b60f142998c890756057403c8d11034a077c04a8dbd0ad635ac55781910281025e16e89368017000400781cd0aae136c1e28533075604746c5800b03d21c0400a82d5059e09dc03f8aab1742049a03fc68b0381002e000811d1b16003c0e6855709b60f142998c8907560e5c005809700ce04ac17982e100fe0b7c05783150cfe190437e81a5139a04cc1ff8abb1b7a0f8412d856b07c610945c080e5027a06b408f809d022e1f442588cde827b019c097809d022e277c3e84133878a2d92057c2df099e05ec057407f8a660f1409582e1023a025c0338001001e07340058d8b0aae13b464483ab072e36d403f831504b604cc3438125080a) (ReplayFast.packedGroup 6 0x19446838c3d15c502c61d58387017d01fe2f3819c80b32fa40a9400f8162003c05c807f00b216244a580cb190a26ba065c3871366298404d895d070a04e4397405980fe0162061c589147901fe058800f0b12079400080b90186252403f8c85135901fe1c284b70766318437b86cd070e01fa061c001017b00644ca40b980222d5402cc019132d01560ec8d2d00260152007c0b1017a02e42c4801911da265c4d98d67004a25741d58019132e23740078059135d02fe1e18cad001d008e1e48023070e32b205cc001004a02e42c489ad0b7601644ad40b98002006405c88ed0b12265446d8022817b162405e4023870e09441e284c308021a640118503187a06ec62440b98b1202f405c894b0002252205ec91f0002247205cc4b70b65015e1e3802f080a100402b40b7804a020a058c581016102ce08d8ce48163027c4c540af837e06aa04fc0010b12262204ecc71179d025e00c8096813316044b740978b02282204ac3750481023e07480a7163229b2044c37d18dd021600c891481070e146b94081895a10f406780ca80ff0934245871480f318541014075862a0c2400540718e5205ba037c0ed00f901b61c3824c80a707240bb4051840a18fa025c58f0afe012a026ccc911fd012e00089a0806b13bc69d403185fa3112015c4c107f900766648104802f131c0bf401580622e02008cb550745000e1258002801f0ca45d1400384aa2442000c001050600440018071005623dc00780150cf214cc1e6836d057204741c4808480230004015800311ee003c08e8015057201fc015800311ee003c00a82b9023a0044000401580022edc015800311ee003c038811d002e00d40408001003a14cc00a86110c4a188c0318079173e29840f883ef084a1a4467385690ad625945e9806d01c60e443e181f90f7d00d6380830b0cea09dc56c8a63030215c200bc001176e005c00a811d00e9005e0018001002a04745db801d00a600d4037401580022edc0018015000201c401588f7001e047400b801189de00740318010802f02e433a8d010ae100560008bb70a66000c038820f005623dc007800109de136c30886250c4600544e68083002e012c0e2856d153d012e00084ef00060dc401588f7001e01c430886230a66083c26d8015139a139c312836d0d220e7420a841f07c2013402840178a9e012c2a885330cea108c20c85e706da0e741f08017047d020e015800311ee003c03880010c4a012c2a880830056000c47b800f00e20004312804b0aa209b458240839afe090c041408583d2148a008c389002202e42344083829e2f7a040c24704ae067a03fc01d00f30e240318d8080eb018c08c4053803a0e24037401591de333c00a40119022146c407400f801e0f2400180010a660044322836d055500460008bb70006000402980750002000c00e800f079200ac29980790aae07240b481670e0200440bc8ad880f301d40008003003a00ac5cc85bb002101d6001800114c2007401585bb00e901464948050801f00040e1800e80eb0e2403187df032a2592037c063114d01464c9898f13222454110892c801f047400180710aae31740378ca70a6600045be8389001e19f40f4807e801f0144001811d00e2155c26d8d550a6600045be8389003a003c0b680510006047403885571aaa14cc0008b7d0712007462e806f00fe14cc2ab84db00022df4136800f800600040158bb7001d0146001811d00e2155c299800116fa0e2400e8c5d00de329c028867d03d20c64033846880a314cc0008b7d00060e2400e811d0aae136c015805100ce20043f881ff140627e45028cbd13ad01460158003023a01c42ab853300022df41c4801d00f21a4c028816d05aa04d406a8bb700ea20043f881ff140501fe04c856b153d01e608e8557000614cc653824f01a601460388001000604742ab853316fa0e2400e8c5d00de190403c80010462155c2998ca71912273454f856b08de018c02880d903d901e6000802b000614cc5be8389003a0b5406a8bb700c601d440087df0402280a03ac993122a24b403a898080e30474001802b061e16442308a0280df14cc1c9836c80db05240a580b101c1014e1418388806b108c5cf401d86e2298450f401591de23e447d8c1911f9004603188131022199c187400f80c6204c400839b12ea28744bc8c191435000e000800f0386000c2998be4801f00040e1800109da000c6ae800f04a6092416b400f801e00042768003021a357400884711a92000a008c5a5165622ba007c001000614cc05e40038002003c0e68533002a1564000800f023a362c0e680150022000c6ae83c5003a00d42998c890aae18ac6c94035839a0f142038abb033e01ba00ec0150002003c0e6823118d6047412180c3152e091c6c58011000635741e285570c5618642db840706d2107c42f84c31246037c033809e802b000c00a8011023a000c1e28533072e0074170803509860cac33f8620806b14cc1e28001001e04746c581e9062609cc03c401d878a00042a7839709da0044001801d0802130c4838001001e04746c583c50a663224001806d1b7a2aec12d8067033e0734563803512e2023c68380530ad6041c0be406d836a193425240539576067c038401d878a000c00e8645072e188200ec11d003a003c2a78001039a08c416a83c50a6632246c580110006)) (q (ReplayFast.packedGroup 6 0x295c06680a506fa0e3201dc0bd006e11441e48107097a295c052837d021900de01b803981a202dc01d80bc806f041c00083eb075201140688025016e034c04d8bbd00721a9c35483710d5e1b1434f8b15069a00dc04584db031a020c046806f01bd01d603a8078820b100c0824029877a00a45f841178dc2044e54480d2820f0004083411186fa0772086c4f515f1041e04280d30d66020c2dd886d0115041632283c90aea36d40ef8a950bce3372081c8b5014f161c065408d81a202dc35b80a7011a0332080c251098e2a545a7820281ff112c13f40fd89be2a0c0af869c81f72b3406f408d811a2a6203ccd0b00f103b66a580ec80ef069c03b40f982aa2faa001c243000503be34883030d2503b629c81bf18c62fac57b40eb8706074a037c1b700dd003600682f881d300340c340e1801a293a06fc00d12e9036e00688ca81b300344d040d5801a233a069c00d133d03460068942819b003449740cb801a268a063c00d1211030e0068a34817b00344cd40b7801a2672059c00d137d02b60068a44814b00344c7409f801a28c204bc00d11f1022e0068954810b00344c14083801a259a03dc00d11a101c600689b880c700344724057801a270a026c00d122d003e1d6800e8057113401540218c8a2c2c2b883a506c22db2006c5930019006652c808a80231914026400d8022000400683f28023003466b400f8c4634dc263855b1996308c23a84d303310036010800f001a004400c800101d900460008084801b0034007802100c600442c48381135a0a3c63086fb0d3e026c0a1401180e202f4038813f01060ecc02b80970992004419788dd0a5a2a2403d86df197224d204bc4c9012e01ec39388c8812f14bc393832f125a32ec67a405780be0e0402b408393261c9c00889ae80e316245aa894880c716242c089b3116a121a010c0210b12247400083488043003c010800101c2014e1d68052804300342c08d310b1216ec010800110da257202bc54501d5003e006800f00ae00041c08063019a16244d68c190b76357a031c0010702309403180cc80af01c4006800f00020e0402b80638b12018a038c00f000200341c0807100ae162467689ac80e3003c000800d00ae020c00083810b1224741db802510d2100469189330e4a03946178cf31369015e066800f801e1624006842700ae160403889af04f22e1c4ae40718032265c1e380b280cf179c69f40578702015c031c1cf1291015e00c8b551329003e2c08589001a0e044d4891f136621b44ae800f039e252a007c1c9076a247c0128019132e0e04691858f0e4a178c4db80e503a20c84266800f04261b840c4828115d6136c34f89c90df62b1464889ae804321b44ad400f804a1a743538aeb1a2e178a006c00d001e032c0068a01001f0034031800f00ae03541d4802f0a7e07ac56e8113165e019c010822880af003c006805701b60064504857d013d015e0078063001a025c66483c7075223b40b78071070e02b417f87151aa6015c094812309a20364605834a80c7003c006801900c6007c0528c0f013d02962a2858a80c700340318019001a259441f819b01a1027e5a18a06801f0034007809f0002276204fc00d001e0d7a042cb55014a328c061407780be065c2eb4033987a0972006c00f0066027c03b80cd001a0004041c0190b122652006c3a903ca1c54607800d03ca044c6878af314b22f1203bc0cd00ee021409f8019122a009455e8083132502160668abd010a2d341f58019132624b40348d9f018e25cc2ce826080ef0334000807714ae162448e89ad016e252203bc8ed078a03340008c0f070e05bc2648009003e0944656836b0b42140c5498c0b00ee36fc61e8c7b025a2ce2066c00106c9030e1e3802f187634b45428d1b017f13dc681810e814b0f1c61d8cb50bfe0a1a029c62301a500ce019842a809b12f43134033801e23b4029803301d200640528581009a34e407740a580321604061403380a6003c47680a50b1200cc5aa8c0f070e05bc1f58071003e354c54987151726090c0438439098e0842019ccc9078e0a1c01981bf057901c61c38070814b162464280df07560f1c0178c3b16aa00cc05f80cc80a7003c02980db01d2006422285890b0228f405280ef8b1e28fa076c581132d014e00788ed01b6014c00c857d132d014e04280e9004a00644c9899500a6020c09f40538032264c46483eb099234e467c8999095e00644cb897300a616144cc40e980320d5a06dc00f11da1624076408d95ce157c0eb808c81b30fac607838702de132423380d880a7188c02980e88037036c264801a81db109c1f58c0f070e05bc23380ed0b0226ca076c0d9098e0382074c32109961a3c3498b97046608ea070c5811a4d037e2c08a528037006c3168b491895036627284eb07d60eac00d8c5318290236046811081ab000400c8589140d032e00082ac80af0e1c126806700ad02661d5853717ae102a007c00f013102e6000858a813302640008cd680670f1c0658c3a8047008c019409d81aa0c5c0de828501720b342e486310a860272069c5391a39003e2c0800e819b033468d810e80b30eac2758058819b0954049836f0a1a135411c40cb996a17fc69a40bf996a02d605a8d34817303546684033870e0f0c42a840109861a64656800900662e4c28683510b560e5c562849b0206) (q (ReplayFast.packedGroup 6 0x1ec0198a19016e044c36f86eb002e02946a085b71626140c59f4017806a07cc47683b9011224141fa84ff1a3e368a007c0350026112c00b8085098e00140f988ed0032003c01780d10066044c0f281ef01361ba41c18715003a002c35180870a122aec20c803b007d003e009844b002e021400780d0802f0fac1d486ce801f029404d80050a82045c34e4005806a004c263844b03e623b45b883ad001e1f14311801701be32840e483eb0a9a021407f80d101160f1c0024013806a007c01480130216130450c886f0fa6015c01180368027004c0148085017a034404880b6805300d400f81f311da017c07b8321099a00a40168d0b029230f40f082170392034a00fc01f0a8a16ec019401f806a15140098029003e28640194029806a07cc476805f01ee0c84266802d008a342c430401f810a02f406880b70102022a009c035003e004c50c805100a600a4020837d014900a601a805300a2007c0098a1903ca01b438a83f501ca02f40688029016e022c26f8035087a0f345668afd01be18ec0af87130919014e00f85bb0025014600f80130002034a020c0bd01a20294014808b004e03f407d401f806a07cc476805f01ee0c84266802d1a16052461e81e1008a085c10c805b003e05ac1c98353084a0d42009c033006a004c0f988ed0082017401a83ab078e0e1c03683ff081a01641a64041806a004c1d5805303e623b403083c7070e01b46a9840507fe026402c855917a60d34028845507de0424283804080c300d402ec7d30046015e01a80ad13aa027a029c0350796114469a8032802700d400989d5035e031a01bc0370069011601a81e1061a2a6a020c06704b500ee28f8529105500e65a980348013002402780a501a22c7c1b88c8500710026004804f054e0112004c009008202c401d404f806a013c06c8d1500b9013e0008c250b1500662f38d3c8027332404b4003879a07640018b5314e2016c0098018809b160c06c400596ae138c04d822d014a034c2a080010d3a036435786c513aa01f40418005031a116a024c4ad011d011e29f8d94801300240594045801201c2020c00900c500ee0048056806b0024026402981a212b405b40238046029400080351a5a0f1c0148adf06e200e62fe8084806b04540118d2d02ae05540098cb5000202941e38c3b0a3a0ba405f4023800204544ea80d8802b008c13f4009808215ec069800901b2017400a80bd001203640298d2a8063014c065402584b2091c05088d480470bac24d844f0bf209fa00ac023016e037400a8459004600e200ac0cd008e022c0278031006a008c05b8085002a032c4fb80df095610f40324015810a0024011804900620104266832101de179c012807b1b1605440eb81d501da30f407a806b002a00ec0524031809201040048045010600c40a881c31aae03ac0424049953e013a023c0cd02b2008c0208049009e011c02ec5830105011e29c84cd00f6362c00481bf064203e402e81d701de30f42f3825b01ea01ac00a804680bb14e40df80f9064213340578213051601fc5ce404f9a5e0102024c0cb0afe010600480d88047008c068800901b2010460980a48083002406c8041010a362c0588d2e8083008c35080d0804700240208023065e03641e0804901a614bc02784410d2e1b7c089404f8012036402780228093008c00480d90092013e0668869012a0292024c0490882002406c83c100460cbc0128383037e14e403480c9174a02ac6ad86de8093002406c802301d6020a011c085001200ac00480d901a6362c0118047814a30fc37886ad078200940248a7b03a22a7c045403b972a0dd4196403781c22754061403381a600ae2bd80d880530f1c65a80b51875006e06c89d50149003666483c7196a34b461d82e9021e091404984f71b79002600080d30172040c05b800d019a00240748b58801300ac08380b7001a033407883eb09920ea46c5800100520f141c38251181e05bc58a800901160dac00d81930a062a4c06f8be3181610e41168479024231ec4214029801a00ac08380cd016e13246c580a506fa01a41df80f100f60fac1d4822f04ca00a402780df018213fc0c9862d0e2e071c045400d805600cc00683c909861144434808302220292019c02b001a21a405283bd10d202941e484c30002034c63c83f50b76022c05d80df036e08b404484df03260584376400d8002034c05c800d020e00ac5a680011b1601ec05283c5070e094405384cd0642080c5668afd0c8e19046c78032801b000406980b9001a0dc401b86c5159a16ec06f808b045a06dc0c98da8806f1a74376805d15d500360068acd0075003601b802b016e00342668acd0b76037c045822d008e064c26f8160808f1a9c02386ed0d3a0ef41be8a8d011211fc0c48485106d0036083802b169a0034000809d007716ec06f81b701150036065860501b603540518001008202740ed85bb01be00340458333045a1c3438386c70daa29a464182b7056a011c29882f705ea09f410f80f315e61b4c0a6823d0316056a01bc10700562d3405e402b81720344015803b006e0334073800101a62dac5338707116a29f4065402b808a018403d800101a600ec22c810703e623b401b80cf01362b3407180df0f6e182c3e68635052600ac037841b08262c4c1cc85c5069901be0828292807700ec05e8037020e) (ReplayFast.packedGroup 4 0xc00280010099000e001858a800b020c001c009006a017c002800701a6000c0154009806a002400983cd006a07940028a8b15fa06140234009806a001c0698005019a00e402f80d1006607940048c85163e021408986e5150e002c05e80c5088212e406584c10041002e00380330012034c00880a6801300d4003803900be00cc0f2871501ca034400280cd00f607cc47680b70012110c006801500160e1c04281130dbe299c259400b806a07940078715049a239c005809307fe0c34178807502022c2200ac035001a001401c805f016e034406684c7009202f2006c007002d00261228704800f00d400280cd0012013c05b844300be010c03d800101b200340528331004e30fc03b80551a5a32d4376808b01ca053413e86b7007a001c03980a8801b00d45aa8009806a03440048023017900260188035000207cc009800511da003401a86590002004c1e380d913aa100400480bd075a111425e8014800b0064002804b0195006600280178196161c0694013803600d2007c035079a190429e8574800b00d400984c7000a017c07b80d71659001601a80050026131c22581f311da003c30f8017010a0fac01280d10066026c1e68a1918ca02dc5898d411a3e02941fa802706fa0ee459b8088802f00d4009800f0c3e184c00281f311da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19142 : (runProg 6 (evenMask 217) (s19142,get4 s19142 0) p19142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h10 h38 h52 h56 h68 h70 h74 h85 h104 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s19142 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4849 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u56 Z1219 56),Z7650,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u108 Z2201 108),Z3155⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z5610,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,(R Z1473 u21 21),Z2382,Z3302⟩,⟨⟨Z759,(R Z6606 u104 104),Z759,Z759⟩,Z1630,(R u52 Z2600 52),Z3716⟩,⟨⟨(R u91 Z967 91),(R (R Z6992 u6 6) u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u4 Z1831 4),(R u56 (R u52 Z2865 52) 56),Z4544⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u74 74),(R Z4891 u8 8),(R (R (R Z87 u68 68) u70 70) u74 74),(R (R (R Z87 u68 68) u70 70) u74 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7740,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u108 Z2261 108),Z3197⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5756,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,Z1511,Z2432,Z3355⟩,⟨⟨Z804,(R (R Z6900 u6 6) u70 70),Z804,Z804⟩,Z1652,(R u56 (R u52 Z2658 52) 56),Z3861⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R (R (R Z7014 u6 6) u70 70) u104 104),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,(R u101 Z1898 101),(R u121 Z2932 121),Z4668⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5184,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1379 91),(R Z7803 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u37 Z2285 37),Z3239⟩,⟨⟨Z671,(R (R Z6046 u6 6) u70 70),Z671,Z671⟩,Z1537,(R u108 Z2467 108),Z3472⟩,⟨⟨Z824,(R (R Z6937 u6 6) u70 70),Z824,Z824⟩,(R (R Z1734 u2 2) u38 38),(R u101 (R u85 Z2745 85) 101),Z4080⟩,⟨⟨(R u85 Z1126 85),Z7136,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u37 Z1974 37),(R u121 Z2975 121),(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z5409,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,(R u27 Z1399 27),(R Z2353 u38 38),Z3271⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z6100 u6 6) u70 70),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,(R u91 Z1584 91),(R u52 Z2557 52),Z3633⟩,⟨⟨(R Z909 u2 2),(R (R Z6971 u6 6) u70 70),(R Z909 u2 2),(R Z909 u2 2)⟩,Z1799,Z2806,Z4304⟩,⟨⟨Z1182,Z7447,Z1182,Z1182⟩,Z2112,(R Z3075 u44 44),(R Z4792 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4857 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1233,Z7658,Z1233,Z1233⟩,Z2211,Z3174⟩,⟨⟨(R u91 Z546 91),Z5661,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1483,Z2401,(R Z3311 u120 120)⟩,⟨⟨Z764,(R Z6624 u104 104),Z764,Z764⟩,Z1636,Z2639,Z3743⟩,⟨⟨Z989,(R (R Z6998 u6 6) u70 70),Z989,Z989⟩,(R (R (R Z1867 u68 68) u104 104) u116 116),(R u56 (R u52 Z2871 52) 56),Z4564⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5014,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7747 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2266 108),Z3201⟩,⟨⟨Z642,Z5769,Z642,Z642⟩,Z1515,Z2437,Z3385⟩,⟨⟨Z812,(R (R Z6921 u6 6) u70 70),Z812,Z812⟩,Z1656,(R u56 (R u52 Z2665 52) 56),Z3875⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R Z7025 u6 6) u70 70),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u101 Z1936 101),(R u121 Z2938 121),Z4688⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5320,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1383 91),(R Z7809 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2310 101),Z3251⟩,⟨⟨(R u10 Z678 10),(R (R Z6068 u6 6) u70 70),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1542,(R u108 Z2474 108),Z3530⟩,⟨⟨Z828,(R (R Z6943 u6 6) u70 70),Z828,Z828⟩,Z1755,(R Z2778 u38 38),Z4116⟩,⟨⟨Z1134,(R Z7149 u104 104),Z1134,Z1134⟩,(R u101 Z1998 101),(R u121 Z2979 121),(R Z4762 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z5441,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u91 Z1422 91),Z2361,Z3277⟩,⟨⟨Z728,(R Z6262 u104 104),Z728,Z728⟩,(R u91 Z1591 91),Z2577,Z3641⟩,⟨⟨Z921,(R (R Z6976 u6 6) u70 70),Z921,Z921⟩,Z1813,Z2849,Z4428⟩,⟨⟨(R u85 Z1189 85),Z7478,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u108 Z2145 108),(R Z3100 u116 116),(R Z4798 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4865 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1248,(R Z7665 u104 104),Z1248,Z1248⟩,(R u108 Z2252 108),Z3186⟩,⟨⟨(R u91 Z555 91),Z5732,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1500,Z2409,(R Z3315 u120 120)⟩,⟨⟨Z775,(R (R Z6890 u6 6) u70 70),Z775,Z775⟩,Z1643,(R Z2645 u116 116),Z3750⟩,⟨⟨(R u4 Z1003 4),(R (R Z7003 u6 6) u70 70),(R u4 Z1003 4),(R u4 Z1003 4)⟩,(R (R u37 Z1888 37) u38 38),(R u56 (R u52 Z2877 52) 56),Z4584⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5077,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1344,(R Z7770 u104 104),Z1344,Z1344⟩,(R u108 Z2271 108),Z3205⟩,⟨⟨Z648,Z5780,Z648,Z648⟩,Z1519,Z2444,Z3417⟩,⟨⟨Z816,(R (R Z6926 u6 6) u70 70),Z816,Z816⟩,(R u37 (R u1 Z1672 1) 37),(R u37 Z2708 37),(R Z4008 u8 8)⟩,⟨⟨Z1095,(R (R Z7030 u6 6) u70 70),Z1095,Z1095⟩,(R u37 Z1959 37),(R u121 Z2942 121),Z4708⟩⟩,⟨⟨⟨Z332,Z5375,Z332,Z332⟩,⟨(R u91 Z1388 91),Z7836,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2317 101),Z3259⟩,⟨⟨Z687,(R (R (R Z6072 u6 6) u70 70) u104 104),Z687,Z687⟩,Z1549,(R u121 Z2516 121),Z3589⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z6949 u6 6) u70 70),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1761,Z2797,Z4152⟩,⟨⟨Z1148,(R Z7374 u104 104),Z1148,Z1148⟩,(R (R Z2033 u8 8) u38 38),(R u57 (R u27 Z3003 27) 57),(R Z4776 u8 8)⟩⟩,⟨⟨⟨(R Z455 u74 74),Z5464,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u91 Z1426 91),Z2371,(R u56 Z3282 56)⟩,⟨⟨Z739,(R Z6538 u104 104),Z739,Z739⟩,(R u91 Z1598 91),Z2587,Z3651⟩,⟨⟨Z929,(R (R Z6981 u6 6) u70 70),Z929,Z929⟩,Z1818,(R Z2854 u120 120),Z4464⟩,⟨⟨Z1199,(R Z7504 u104 104),Z1199,Z1199⟩,Z2160,(R u121 Z3132 121),(R Z4803 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4882 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1252 u120 120),Z7679,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u108 Z2257 108),Z3193⟩,⟨⟨Z565,Z5750,Z565,Z565⟩,Z1505,Z2424,Z3321⟩,⟨⟨Z787,(R (R Z6895 u6 6) u70 70),Z787,Z787⟩,Z1648,(R u52 Z2651 52),Z3823⟩,⟨⟨Z1026,(R (R Z7008 u6 6) u70 70),Z1026,Z1026⟩,(R u101 Z1892 101),(R u57 Z2917 57),Z4620⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u2 2) 4) u8 8),Z5085,(R (R u4 (R Z163 u2 2) 4) u8 8),(R (R u4 (R Z163 u2 2) 4) u8 8)⟩,⟨(R Z1358 u74 74),Z7784,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u108 Z2275 108),Z3210⟩,⟨⟨(R Z666 u69 69),(R (R Z6030 u6 6) u70 70),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1527,Z2451,Z3445⟩,⟨⟨Z820,(R (R Z6932 u6 6) u70 70),Z820,Z820⟩,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),(R Z4040 u8 8)⟩,⟨⟨(R Z1117 u21 21),(R Z7074 u104 104),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R u37 Z1969 37),(R u57 Z2947 57),(R Z4740 u8 8)⟩⟩,⟨⟨⟨(R Z349 u69 69),Z5394,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1392 91),Z2329,Z3264⟩,⟨⟨Z707,(R (R Z6090 u6 6) u70 70),Z707,Z707⟩,(R u27 Z1559 27),Z2537,Z3614⟩,⟨⟨Z883,(R (R Z6954 u6 6) u70 70),Z883,Z883⟩,Z1787,(R Z2802 u120 120),Z4252⟩,⟨⟨(R u85 Z1177 85),(R Z7426 u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u121 Z2096 121),(R u121 (R u91 Z3029 91) 121),(R Z4785 u8 8)⟩⟩,⟨⟨⟨(R u10 Z475 10),Z5596,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u91 Z1430 91),Z2378,Z3294⟩,⟨⟨Z754,(R Z6572 u104 104),Z754,Z754⟩,Z1620,(R Z2591 u116 116),Z3690⟩,⟨⟨Z933,(R (R Z6987 u6 6) u70 70),Z933,Z933⟩,(R u52 Z1824 52),Z2858,Z4516⟩,⟨⟨(R u56 Z1210 56),Z7643,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R Z2193 u44 44),(R u121 Z3142 121),(R Z4811 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4850 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1229,(R Z7652 u104 104),Z1229,Z1229⟩,(R u108 Z2203 108),Z3158⟩,⟨⟨Z512,Z5636,Z512,Z512⟩,(R u85 Z1475 85),Z2388,Z3303⟩,⟨⟨Z760,(R Z6608 u104 104),Z760,Z760⟩,Z1632,Z2632,Z3719⟩,⟨⟨(R u91 Z971 91),(R (R (R Z6993 u6 6) u70 70) u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u52 (R u4 Z1834 4) 52),(R u56 (R u52 Z2866 52) 56),Z4548⟩⟩,⟨⟨⟨Z88,(R Z4901 u8 8),Z88,Z88⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7742 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u108 Z2263 108),Z3198⟩,⟨⟨Z618,Z5758,Z618,Z618⟩,Z1512,Z2433,Z3359⟩,⟨⟨Z805,(R (R Z6917 u6 6) u70 70),Z805,Z805⟩,Z1653,(R u56 (R u52 Z2659 52) 56),Z3866⟩,⟨⟨(R u85 Z1070 85),(R (R (R Z7015 u6 6) u70 70) u104 104),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z1899 101),(R u121 Z2934 121),Z4672⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5195,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1380 91),(R Z7805 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u37 Z2291 37),Z3240⟩,⟨⟨(R u10 Z672 10),(R (R Z6048 u6 6) u70 70),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1538,(R u108 Z2468 108),Z3475⟩,⟨⟨Z825,(R (R (R Z6938 u6 6) u70 70) u104 104),Z825,Z825⟩,(R (R Z1735 u2 2) u38 38),(R u101 (R u85 Z2746 85) 101),Z4084⟩,⟨⟨(R u85 Z1128 85),(R Z7137 u104 104),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u101 Z1995 101),(R u121 Z2976 121),(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u104 104),Z5416,(R (R (R Z402 u68 68) u70 70) u104 104),(R (R (R Z402 u68 68) u70 70) u104 104)⟩,(R u27 Z1401 27),(R Z2354 u38 38),(R u56 Z3272 56)⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z6122,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,(R u91 Z1585 91),Z2560,Z3635⟩,⟨⟨Z913,(R (R Z6972 u6 6) u70 70),Z913,Z913⟩,Z1801,(R u56 Z2811 56),Z4308⟩,⟨⟨Z1183,Z7451,Z1183,Z1183⟩,Z2117,(R u108 Z3090 108),(R Z4793 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4858 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,(R Z7661 u104 104),Z1235,Z1235⟩,Z2222,Z3178⟩,⟨⟨(R u91 Z548 91),Z5691,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u85 Z1487 85),Z2404,(R Z3312 u120 120)⟩,⟨⟨Z765,(R (R Z6886 u6 6) u70 70),Z765,Z765⟩,Z1640,(R Z2641 u116 116),Z3746⟩,⟨⟨(R u4 Z992 4),(R (R Z6999 u6 6) u70 70),(R u4 Z992 4),(R u4 Z992 4)⟩,(R u37 Z1879 37),(R u56 (R u52 Z2872 52) 56),Z4568⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5048,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7754,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2268 108),Z3202⟩,⟨⟨Z643,Z5771,Z643,Z643⟩,Z1516,Z2438,Z3386⟩,⟨⟨Z813,(R (R Z6922 u6 6) u70 70),Z813,Z813⟩,Z1657,(R u56 (R u52 Z2666 52) 56),Z3880⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7026 u6 6) u70 70),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u101 Z1937 101),(R u121 Z2939 121),Z4692⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5332,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1384 91),(R Z7810 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2311 101),Z3252⟩,⟨⟨Z681,(R (R (R Z6069 u6 6) u70 70) u104 104),Z681,Z681⟩,Z1545,Z2477,Z3566⟩,⟨⟨Z829,(R (R Z6944 u6 6) u70 70),Z829,Z829⟩,Z1758,Z2784,Z4120⟩,⟨⟨Z1136,Z7333,Z1136,Z1136⟩,(R u101 Z1999 101),(R u121 Z2980 121),(R Z4765 u8 8)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5443,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1423 91),Z2365,(R u56 Z3278 56)⟩,⟨⟨Z729,Z6344,Z729,Z729⟩,(R u91 Z1592 91),Z2584,Z3642⟩,⟨⟨Z922,(R (R Z6977 u6 6) u70 70),Z922,Z922⟩,Z1814,Z2850,Z4432⟩,⟨⟨(R u85 Z1190 85),Z7482,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u108 Z2154 108),Z3105,(R Z4799 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4866 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1249 u120 120),Z7673,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u108 Z2253 108),Z3187⟩,⟨⟨(R u91 Z557 91),Z5735,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1501,Z2414,(R Z3316 u120 120)⟩,⟨⟨Z776,(R (R Z6891 u6 6) u70 70),Z776,Z776⟩,Z1644,Z2646,Z3752⟩,⟨⟨(R u52 (R u4 Z1005 4) 52),(R (R Z7004 u6 6) u70 70),(R u52 (R u4 Z1005 4) 52),(R u52 (R u4 Z1005 4) 52)⟩,(R u101 Z1889 101),(R u56 (R u52 Z2878 52) 56),Z4588⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5078,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,(R Z7771 u104 104),Z1355,Z1355⟩,(R u108 Z2272 108),Z3207⟩,⟨⟨Z650,Z5850,Z650,Z650⟩,Z1520,Z2445,Z3420⟩,⟨⟨Z817,(R (R Z6929 u6 6) u70 70),Z817,Z817⟩,(R u101 (R u65 Z1692 65) 101),(R u101 Z2729 101),(R Z4012 u8 8)⟩,⟨⟨Z1106,(R (R Z7034 u6 6) u70 70),Z1106,Z1106⟩,(R u37 Z1960 37),(R u121 Z2943 121),Z4724⟩⟩,⟨⟨⟨Z334,Z5376,Z334,Z334⟩,⟨(R u91 Z1389 91),Z7840,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u101 Z2320 101),Z3260⟩,⟨⟨(R u10 Z690 10),(R (R Z6080 u6 6) u70 70),(R u10 Z690 10),(R u10 Z690 10)⟩,Z1550,(R u121 Z2519 121),Z3593⟩,⟨⟨(R u65 Z866 65),(R (R Z6950 u6 6) u70 70),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1763,Z2799,Z4156⟩,⟨⟨Z1158,Z7401,Z1158,Z1158⟩,Z2064,(R u57 (R u27 Z3012 27) 57),(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R u10 Z460 10),Z5466,(R u10 Z460 10),(R u10 Z460 10)⟩,(R u91 Z1427 91),Z2374,(R u56 Z3284 56)⟩,⟨⟨Z742,Z6552,Z742,Z742⟩,Z1606,(R Z2588 u116 116),Z3661⟩,⟨⟨Z930,(R (R Z6983 u6 6) u70 70),Z930,Z930⟩,Z1819,(R Z2855 u120 120),Z4468⟩,⟨⟨Z1201,Z7530,Z1201,Z1201⟩,(R Z2168 u74 74),(R u121 Z3136 121),(R Z4806 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4886 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1253 u120 120),Z7688,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u108 Z2258 108),Z3194⟩,⟨⟨(R u10 (R u4 Z576 4) 10),Z5751,(R u10 (R u4 Z576 4) 10),(R u10 (R u4 Z576 4) 10)⟩,Z1507,Z2429,Z3351⟩,⟨⟨Z796,(R (R Z6896 u6 6) u70 70),Z796,Z796⟩,Z1649,(R u56 (R u52 Z2652 52) 56),Z3854⟩,⟨⟨(R (R Z1038 u68 68) u116 116),(R (R (R Z7010 u6 6) u70 70) u104 104),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,(R u101 Z1894 101),(R u57 Z2924 57),Z4648⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u2 2) 4) u8 8),Z5152,(R (R u4 (R Z164 u2 2) 4) u8 8),(R (R u4 (R Z164 u2 2) 4) u8 8)⟩,⟨(R u27 Z1363 27),Z7785,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2276,Z3211⟩,⟨⟨(R Z668 u69 69),(R (R Z6032 u6 6) u70 70),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1529,Z2455,Z3446⟩,⟨⟨Z821,(R (R Z6934 u6 6) u70 70),Z821,Z821⟩,Z1712,(R u101 Z2738 101),(R Z4044 u8 8)⟩,⟨⟨(R u85 Z1122 85),Z7108,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u37 Z1970 37),(R u57 Z2950 57),(R Z4752 u8 8)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5400,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u91 Z1393 91),Z2341,Z3265⟩,⟨⟨Z713,(R (R Z6092 u6 6) u70 70),Z713,Z713⟩,(R u27 Z1560 27),Z2541,Z3615⟩,⟨⟨(R Z904 u2 2),(R (R Z6956 u6 6) u70 70),(R Z904 u2 2),(R Z904 u2 2)⟩,Z1788,(R Z2803 u120 120),Z4276⟩,⟨⟨(R u85 Z1178 85),Z7428,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u121 Z2102 121),(R u121 (R u91 Z3038 91) 121),(R Z4786 u8 8)⟩⟩,⟨⟨⟨(R u10 Z478 10),Z5601,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1446,Z2379,Z3296⟩,⟨⟨Z755,Z6580,Z755,Z755⟩,Z1626,Z2592,Z3691⟩,⟨⟨Z934,(R (R Z6989 u6 6) u70 70),Z934,Z934⟩,(R u4 Z1825 4),(R u56 (R u52 Z2860 52) 56),Z4520⟩,⟨⟨Z1212,(R Z7644 u104 104),Z1212,Z1212⟩,(R Z2194 u44 44),(R u121 Z3143 121),(R Z4827 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4852 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1230,Z7655,Z1230,Z1230⟩,(R u108 Z2205 108),Z3172⟩,⟨⟨(R u91 Z541 91),Z5650,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1481 85),Z2389,Z3306⟩,⟨⟨Z761,(R Z6618 u104 104),Z761,Z761⟩,Z1634,Z2633,Z3724⟩,⟨⟨(R u91 Z977 91),(R (R Z6995 u6 6) u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u52 (R u4 Z1837 4) 52),(R u56 Z2867 56),Z4556⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4902 u8 8),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7743 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2264 108),Z3199⟩,⟨⟨Z621,Z5760,Z621,Z621⟩,Z1513,Z2434,Z3382⟩,⟨⟨Z806,(R (R Z6918 u6 6) u70 70),Z806,Z806⟩,Z1654,(R u56 (R u52 Z2660 52) 56),Z3868⟩,⟨⟨(R u85 Z1073 85),(R (R Z7022 u6 6) u70 70),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1901 101),(R u121 Z2935 121),Z4676⟩⟩,⟨⟨⟨Z300,Z5314,Z300,Z300⟩,⟨(R u91 Z1381 91),(R Z7806 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2304 101),Z3245⟩,⟨⟨Z675,(R (R Z6054 u6 6) u70 70),Z675,Z675⟩,Z1539,Z2471,Z3489⟩,⟨⟨Z826,(R (R Z6940 u6 6) u70 70),Z826,Z826⟩,(R (R Z1737 u2 2) u38 38),Z2753,Z4088⟩,⟨⟨(R u85 Z1130 85),Z7139,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u101 Z1996 101),(R u121 Z2977 121),(R Z4759 u8 8)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u104 104),Z5431,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,(R u27 Z1404 27),(R Z2355 u38 38),(R u56 Z3273 56)⟩,⟨⟨Z724,(R Z6138 u104 104),Z724,Z724⟩,(R u91 Z1586 91),Z2573,Z3637⟩,⟨⟨Z918,(R (R Z6973 u6 6) u70 70),Z918,Z918⟩,Z1808,(R u56 Z2813 56),Z4332⟩,⟨⟨Z1184,(R Z7465 u104 104),Z1184,Z1184⟩,(R u10 Z2135 10),(R u108 Z3094 108),(R Z4794 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4862 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1241,(R Z7662 u104 104),Z1241,Z1241⟩,(R u108 Z2250 108),Z3182⟩,⟨⟨(R u91 Z550 91),Z5708,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u85 Z1493 85),Z2405,Z3313⟩,⟨⟨Z771,(R (R Z6887 u6 6) u70 70),Z771,Z771⟩,Z1641,(R Z2642 u116 116),Z3747⟩,⟨⟨(R u4 Z1001 4),(R (R Z7000 u6 6) u70 70),(R u4 Z1001 4),(R u4 Z1001 4)⟩,(R u37 Z1881 37),(R u56 Z2875 56),Z4572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5073,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u10 Z1324 10),Z7767,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u108 Z2269 108),Z3203⟩,⟨⟨Z644,Z5773,Z644,Z644⟩,Z1517,Z2439,Z3390⟩,⟨⟨Z814,(R (R Z6923 u6 6) u70 70),Z814,Z814⟩,Z1658,Z2700,Z3881⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z7028 u6 6) u70 70),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 Z1939 101),(R u121 Z2940 121),Z4700⟩⟩,⟨⟨⟨Z326,Z5333,Z326,Z326⟩,⟨(R u91 Z1385 91),(R Z7811 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2313 101),Z3257⟩,⟨⟨(R u10 Z683 10),(R (R (R Z6070 u6 6) u70 70) u104 104),(R u10 Z683 10),(R u10 Z683 10)⟩,Z1547,(R u108 Z2480 108),Z3575⟩,⟨⟨Z830,(R (R Z6945 u6 6) u70 70),Z830,Z830⟩,Z1759,Z2786,Z4140⟩,⟨⟨Z1139,Z7340,Z1139,Z1139⟩,(R u101 Z2000 101),(R u121 Z2981 121),(R Z4766 u8 8)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5452,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1424 91),Z2367,(R u56 Z3279 56)⟩,⟨⟨Z732,(R Z6462 u104 104),Z732,Z732⟩,(R u91 Z1596 91),Z2585,Z3644⟩,⟨⟨Z924,(R (R Z6979 u6 6) u70 70),Z924,Z924⟩,Z1815,Z2852,Z4436⟩,⟨⟨Z1193,Z7486,Z1193,Z1193⟩,(R u108 Z2155 108),(R u57 Z3112 57),(R Z4800 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4876 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1250 u120 120),Z7675,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u108 Z2254 108),Z3188⟩,⟨⟨(R u91 Z558 91),Z5736,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1502,Z2417,Z3317⟩,⟨⟨Z777,(R (R Z6892 u6 6) u70 70),Z777,Z777⟩,Z1645,(R u56 (R u52 Z2648 52) 56),Z3756⟩,⟨⟨(R u52 (R u4 Z1008 4) 52),(R (R Z7006 u6 6) u70 70),(R u52 (R u4 Z1008 4) 52),(R u52 (R u4 Z1008 4) 52)⟩,(R u101 Z1890 101),(R u56 Z2879 56),Z4596⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5082,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1356 u74 74),(R Z7773 u104 104),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u108 Z2273 108),Z3208⟩,⟨⟨Z660,Z5851,Z660,Z660⟩,Z1525,Z2449,Z3441⟩,⟨⟨Z818,(R (R Z6930 u6 6) u70 70),Z818,Z818⟩,(R u101 (R u65 Z1698 65) 101),(R u101 Z2732 101),(R Z4016 u8 8)⟩,⟨⟨Z1108,(R (R Z7035 u6 6) u70 70),Z1108,Z1108⟩,(R u37 Z1961 37),(R u121 Z2944 121),Z4728⟩⟩,⟨⟨⟨(R Z347 u69 69),Z5377,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u91 Z1390 91),Z7852,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u101 Z2322 101),Z3262⟩,⟨⟨Z700,(R (R Z6082 u6 6) u70 70),Z700,Z700⟩,Z1552,(R u121 Z2525 121),Z3603⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z6951 u6 6) u70 70) u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1765,(R Z2800 u120 120),Z4164⟩,⟨⟨(R u85 Z1175 85),(R Z7403 u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u57 Z2067 57),(R u57 (R u27 Z3014 27) 57),(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R u10 Z471 10),Z5587,(R u10 Z471 10),(R u10 Z471 10)⟩,(R u91 Z1428 91),Z2376,Z3291⟩,⟨⟨Z751,Z6564,Z751,Z751⟩,Z1610,(R Z2589 u116 116),Z3663⟩,⟨⟨Z931,(R (R (R Z6984 u6 6) u70 70) u104 104),Z931,Z931⟩,(R u52 Z1821 52),(R Z2856 u120 120),Z4476⟩,⟨⟨(R u56 Z1205 56),(R Z7543 u104 104),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2170,(R u121 Z3137 121),(R Z4807 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4887 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7699,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2259 108),Z3195⟩,⟨⟨(R u108 Z598 108),Z5752,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1509,Z2430,Z3352⟩,⟨⟨(R Z799 u8 8),(R (R Z6898 u6 6) u70 70),(R Z799 u8 8),(R Z799 u8 8)⟩,Z1650,(R u56 (R u52 Z2653 52) 56),Z3858⟩,⟨⟨(R (R Z1039 u68 68) u116 116),(R (R (R Z7011 u6 6) u70 70) u104 104),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,(R u101 Z1895 101),(R u121 Z2930 121),Z4652⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z5154,(R u4 (R Z165 u2 2) 4),(R u4 (R Z165 u2 2) 4)⟩,⟨(R u27 Z1377 27),Z7794,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u37 Z2278 37),Z3219⟩,⟨⟨(R Z669 u69 69),(R (R Z6038 u6 6) u70 70),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1530,(R u108 Z2462 108),Z3469⟩,⟨⟨Z822,(R (R Z6935 u6 6) u70 70),Z822,Z822⟩,Z1726,(R u101 Z2740 101),Z4052⟩,⟨⟨(R u85 Z1123 85),Z7115,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u37 Z1971 37),(R u121 Z2973 121),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5402,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u27 Z1395 27),(R Z2350 u38 38),(R u56 Z3266 56)⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R (R Z6096 u6 6) u70 70),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,(R u27 Z1565 27),(R u52 Z2553 52),Z3620⟩,⟨⟨(R Z906 u2 2),(R (R Z6957 u6 6) u70 70),(R Z906 u2 2),(R Z906 u2 2)⟩,Z1796,Z2804,Z4292⟩,⟨⟨Z1180,Z7429,Z1180,Z1180⟩,(R u121 Z2106 121),(R u121 (R u91 Z3040 91) 121),(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R u10 (R Z480 u2 2) 10),Z5606,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,Z1447,Z2380,Z3297⟩,⟨⟨Z757,Z6584,Z757,Z757⟩,Z1628,(R Z2593 u116 116),Z3692⟩,⟨⟨Z935,(R (R Z6990 u6 6) u70 70),Z935,Z935⟩,(R u52 (R u4 Z1828 4) 52),(R u56 Z2862 56),Z4528⟩,⟨⟨(R u56 Z1214 56),Z7647,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u108 Z2197 108),(R u121 Z3144 121),(R Z4828 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4856 u8 8),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1232,Z7657,Z1232,Z1232⟩,Z2207,Z3173⟩,⟨⟨(R u91 Z544 91),Z5656,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u85 Z1482 85),Z2392,Z3309⟩,⟨⟨Z763,(R Z6622 u104 104),Z763,Z763⟩,Z1635,Z2636,Z3742⟩,⟨⟨(R u91 Z980 91),(R (R Z6996 u6 6) u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z1846 108),(R u56 (R u52 Z2870 52) 56),Z4561⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4981,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7745 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2265 108),Z3200⟩,⟨⟨Z640,Z5768,Z640,Z640⟩,Z1514,Z2435,Z3384⟩,⟨⟨Z811,(R (R Z6920 u6 6) u70 70),Z811,Z811⟩,Z1655,(R u56 (R u52 Z2664 52) 56),Z3874⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7024 u6 6) u70 70),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4684⟩⟩,⟨⟨⟨(R Z322 u8 8),Z5319,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1382 91),(R Z7807 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2307 101),Z3246⟩,⟨⟨(R u10 Z677 10),(R (R Z6056 u6 6) u70 70),(R u10 Z677 10),(R u10 Z677 10)⟩,Z1540,(R u108 Z2473 108),Z3495⟩,⟨⟨Z827,(R (R Z6941 u6 6) u70 70),Z827,Z827⟩,Z1754,(R u56 Z2768 56),Z4096⟩,⟨⟨Z1132,(R Z7146 u104 104),Z1132,Z1132⟩,(R u101 Z1997 101),(R u121 Z2978 121),(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u104 104),Z5432,(R (R (R Z405 u68 68) u70 70) u104 104),(R (R (R Z405 u68 68) u70 70) u104 104)⟩,(R u91 Z1421 91),Z2358,(R u56 Z3275 56)⟩,⟨⟨Z726,Z6158,Z726,Z726⟩,(R u91 Z1590 91),Z2574,Z3639⟩,⟨⟨Z920,(R (R (R Z6974 u6 6) u70 70) u104 104),Z920,Z920⟩,Z1812,(R u56 Z2815 56),Z4384⟩,⟨⟨(R u85 Z1187 85),(R Z7467 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u108 Z2144 108),(R u108 Z3097 108),(R Z4796 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4863 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1244,(R Z7664 u104 104),Z1244,Z1244⟩,(R u108 Z2251 108),Z3184⟩,⟨⟨(R u91 Z554 91),Z5710,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1496,Z2406,(R Z3314 u120 120)⟩,⟨⟨Z773,(R (R Z6889 u6 6) u70 70),Z773,Z773⟩,Z1642,(R Z2644 u116 116),Z3749⟩,⟨⟨(R u52 Z1002 52),(R (R (R Z7001 u6 6) u70 70) u104 104),(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u37 Z1885 37),(R u56 (R u52 Z2876 52) 56),Z4580⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5074,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1329,Z7768,Z1329,Z1329⟩,(R u108 Z2270 108),Z3204⟩,⟨⟨Z647,Z5776,Z647,Z647⟩,Z1518,Z2443,Z3413⟩,⟨⟨Z815,(R (R (R Z6924 u6 6) u70 70) u104 104),Z815,Z815⟩,(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),Z3883⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R Z7029 u6 6) u70 70),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z1958,(R u121 Z2941 121),Z4704⟩⟩,⟨⟨⟨Z331,Z5373,Z331,Z331⟩,⟨(R u91 Z1387 91),(R Z7815 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2316 101),Z3258⟩,⟨⟨(R u10 Z684 10),(R (R (R Z6071 u6 6) u70 70) u104 104),(R u10 Z684 10),(R u10 Z684 10)⟩,Z1548,(R Z2485 u104 104),Z3579⟩,⟨⟨(R u65 Z859 65),(R (R Z6947 u6 6) u70 70),(R u65 Z859 65),(R u65 Z859 65)⟩,Z1760,Z2796,Z4148⟩,⟨⟨(R Z1147 u70 70),(R Z7372 u104 104),(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R Z2009 u104 104),(R u121 Z2982 121),(R Z4771 u8 8)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5462,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1425 91),Z2369,(R u56 Z3281 56)⟩,⟨⟨Z733,Z6536,Z733,Z733⟩,(R u91 Z1597 91),Z2586,Z3645⟩,⟨⟨Z925,(R (R Z6980 u6 6) u70 70),Z925,Z925⟩,Z1817,(R Z2853 u120 120),Z4444⟩,⟨⟨Z1194,Z7503,Z1194,Z1194⟩,(R u108 Z2157 108),(R u57 Z3118 57),(R Z4802 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4880 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1251 u120 120),Z7676,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u108 Z2255 108),Z3192⟩,⟨⟨Z560,Z5737,Z560,Z560⟩,Z1504,Z2418,Z3319⟩,⟨⟨Z778,(R (R (R Z6893 u6 6) u70 70) u104 104),Z778,Z778⟩,Z1646,(R u52 Z2649 52),Z3811⟩,⟨⟨Z1016,(R (R Z7007 u6 6) u70 70),Z1016,Z1016⟩,(R u101 Z1891 101),(R u57 Z2915 57),Z4616⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u2 2) 4) u8 8),Z5083,(R (R u4 (R Z162 u2 2) 4) u8 8),(R (R u4 (R Z162 u2 2) 4) u8 8)⟩,⟨(R Z1357 u74 74),(R Z7775 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u108 Z2274 108),Z3209⟩,⟨⟨(R Z665 u69 69),Z5872,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1526,Z2450,Z3443⟩,⟨⟨Z819,(R (R Z6931 u6 6) u70 70),Z819,Z819⟩,(R u101 (R u65 Z1703 65) 101),(R u101 Z2734 101),(R Z4028 u8 8)⟩,⟨⟨Z1113,(R (R Z7036 u6 6) u70 70),Z1113,Z1113⟩,(R u37 Z1962 37),(R u121 Z2945 121),(R Z4733 u8 8)⟩⟩,⟨⟨⟨(R Z348 u69 69),Z5379,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u91 Z1391 91),Z2325,Z3263⟩,⟨⟨Z701,(R (R Z6084 u6 6) u70 70),Z701,Z701⟩,(R u27 Z1554 27),(R u121 Z2529 121),Z3613⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6953 u6 6) u70 70),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1786,(R Z2801 u120 120),Z4216⟩,⟨⟨(R u85 Z1176 85),Z7425,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u121 Z2093 121),(R u57 (R u27 Z3015 27) 57),(R Z4784 u8 8)⟩⟩,⟨⟨⟨(R u10 Z472 10),Z5591,(R u10 Z472 10),(R u10 Z472 10)⟩,(R u91 Z1429 91),Z2377,Z3293⟩,⟨⟨Z752,(R Z6570 u104 104),Z752,Z752⟩,Z1619,(R Z2590 u116 116),Z3689⟩,⟨⟨Z932,(R (R Z6986 u6 6) u70 70),Z932,Z932⟩,(R u4 Z1822 4),(R Z2857 u120 120),Z4512⟩,⟨⟨(R u56 Z1208 56),Z7640,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R Z2191 u44 44),(R u121 Z3138 121),(R Z4810 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z4888 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7733 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2260 108),Z3196⟩,⟨⟨(R u108 Z610 108),Z5754,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1510,Z2431,Z3353⟩,⟨⟨(R Z801 u8 8),(R (R Z6899 u6 6) u70 70),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1651,(R u56 (R u52 Z2654 52) 56),Z3859⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R (R (R Z7013 u6 6) u70 70) u104 104),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,(R u101 Z1896 101),(R u121 Z2931 121),Z4664⟩⟩,⟨⟨⟨(R (R u4 (R Z167 u2 2) 4) u8 8),Z5180,(R (R u4 (R Z167 u2 2) 4) u8 8),(R (R u4 (R Z167 u2 2) 4) u8 8)⟩,⟨(R u91 Z1378 91),Z7796,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u37 Z2281 37),Z3233⟩,⟨⟨(R Z670 u69 69),(R (R Z6044 u6 6) u70 70),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1533,Z2464,Z3470⟩,⟨⟨Z823,(R (R Z6936 u6 6) u70 70),Z823,Z823⟩,(R Z1733 u38 38),(R u101 (R u85 Z2742 85) 101),Z4072⟩,⟨⟨(R u85 Z1125 85),(R Z7129 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u37 Z1973 37),(R u121 Z2974 121),(R Z4754 u8 8)⟩⟩,⟨⟨⟨Z387,Z5405,Z387,Z387⟩,(R u27 Z1398 27),(R Z2351 u38 38),(R u56 Z3269 56)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z6098 u6 6) u70 70),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R u91 Z1580 91),(R u52 Z2554 52),Z3632⟩,⟨⟨(R Z908 u2 2),(R (R Z6958 u6 6) u70 70),(R Z908 u2 2),(R Z908 u2 2)⟩,Z1797,(R Z2805 u120 120),Z4296⟩,⟨⟨Z1181,Z7431,Z1181,Z1181⟩,(R u121 Z2109 121),(R u121 (R u91 Z3041 91) 121),(R Z4789 u8 8)⟩⟩,⟨⟨⟨(R u10 (R Z481 u2 2) 10),Z5608,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,Z1470,Z2381,Z3300⟩,⟨⟨Z758,Z6596,Z758,Z758⟩,Z1629,Z2594,Z3696⟩,⟨⟨(R u27 Z954 27),(R (R Z6991 u6 6) u70 70),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u52 Z1830 52),(R u56 (R u52 Z2864 52) 56),Z4536⟩,⟨⟨(R u56 Z1216 56),Z7649,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u108 Z2198 108),(R u121 Z3150 121),(R Z4836 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19142 ok19142)
