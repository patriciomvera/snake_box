import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s28346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026927928967725100) (lf 57349) (lf 57349)) (node (lf 11879653543) (lf 1112510064977739808) (lf 11879653543) (lf 11879653543)) (node (lf 1646789) (lf 7231916398394055458848) (lf 1646789) (lf 1646789)) (lf 974951)) (node (node (lf 900812294652502150) (lf 16107601972) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466419) (lf 6936615357632695353352) (lf 1466419) (lf 1466419)) (lf 134705007206597) (lf 3211529)) (node (node (lf 120409073901723) (lf 1008898683561574440) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026781) (lf 120955675049996) (lf 35738222026781) (lf 35738222026781)) (lf 9298154428528259072156) (lf 3424585)) (node (node (lf 8191210140077751713934) (lf 1112496869495832588) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575613) (lf 7674728318260832927758) (lf 12953575613) (lf 12953575613)) (lf 15504007367) (lf 3219847))) (node (node (node (lf 1335429) (lf 1135033563021803622) (lf 1335429) (lf 1335429)) (node (lf 128655344124066) (lf 891820486345408580) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925315) (lf 8191345248612301635616) (lf 1925315) (lf 1925315)) (lf 16980599003)) (node (node (lf 918828892453707908) (lf 138552693194836) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 516153) (lf 6936669400828223897608) (lf 516153) (lf 516153)) (lf 15101239449) (lf 3522841)) (node (node (lf 51131384569869) (lf 630578718045208584) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187741) (lf 6936768482219049484300) (lf 106115557187741) (lf 106115557187741)) (lf 8265145767599913156766) (lf 3424599)) (node (node (lf 106113677910173) (lf 1112496869630050318) (lf 106113677910173) (lf 106113677910173)) (node (lf 811075) (lf 103364830920736) (lf 811075) (lf 811075)) (lf 2056427) (lf 10603749406))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (node (lf 103365905588364) (lf 936857582130823238) (lf 103365905588364) (lf 103365905588364)) (node (lf 184724396580936) (lf 8191246189211708604484) (lf 184724396580936) (lf 184724396580936)) (lf 16980549853)) (node (node (lf 2080579607) (lf 7084306414808068325404) (lf 2080579607) (lf 2080579607)) (node (lf 2023575) (lf 8117360100739585015816) (lf 2023575) (lf 2023575)) (lf 6376087579) (lf 3244337)) (node (node (lf 990895282651873420) (lf 720650715156185096) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298010295745849426076) (lf 8117504218126684389388) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15101321425) (lf 3514795)) (node (node (lf 6778429475) (lf 16577495108) (lf 6778429475) (lf 6778429475)) (node (lf 56630687899719) (lf 122058407919676) (lf 56630687899719) (lf 56630687899719)) (lf 16174948529) (lf 14362001419))) (node (node (node (lf 13355786375) (lf 16107503656) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622121) (lf 1112511168515915868) (lf 35737416622121) (lf 35737416622121)) (lf 14430150867) (lf 16980517057)) (node (node (lf 1261038684137005064) (lf 1080958479843557416) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 864792845361676440) (lf 78074720927756) (lf 864792845361676440) (lf 864792845361676440)) (lf 53332555816989) (lf 3350935)) (node (node (lf 122606352326811) (lf 1112467182681440268) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325087) (lf 6493974567954688507918) (lf 12819325087) (lf 12819325087)) (lf 13060754226330580041762) (lf 3285391)) (node (node (lf 11342766243) (lf 1112497969947000858) (lf 11342766243) (lf 11342766243)) (node (lf 1477224663142154308) (lf 7674638252865355120666) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 8389599349) (lf 1026927927893983260)))) (node (node (node (node (lf 548869) (lf 1135014320159031342) (lf 548869) (lf 548869)) (node (lf 11879653513) (lf 936847140595564592) (lf 11879653513) (lf 11879653513)) (node (lf 14027399305) (lf 8191147090228696973344) (lf 14027399305) (lf 14027399305)) (lf 2023639)) (node (node (lf 221195) (lf 123158187999296) (lf 221195) (lf 221195)) (node (lf 417811) (lf 8190993954647226564616) (lf 417811) (lf 417811)) (lf 14967038163) (lf 3195149)) (node (node (lf 981886983818403986) (lf 9372080988917983051816) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570860085) (lf 6936669403027247153164) (lf 68723570860085) (lf 68723570860085)) (lf 53332690034719) (lf 3244363)) (node (node (lf 35736342749209) (lf 936847138179645452) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559225) (lf 8117459183229922230286) (lf 12953559225) (lf 12953559225)) (lf 15504023721) (lf 3441021))) (node (node (node (lf 1597575) (lf 105563317338136) (lf 1597575) (lf 1597575)) (node (lf 401453) (lf 936856482619195460) (lf 401453) (lf 401453)) (node (lf 14832771277) (lf 8191237171017337569328) (lf 14832771277) (lf 14832771277)) (lf 17114816699)) (node (node (lf 1215997190170861578) (lf 16107962464) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1564857) (lf 8117261021547782684680) (lf 1564857) (lf 1564857)) (lf 1008923978503880856) (lf 3326235)) (node (node (lf 121506840682651) (lf 639585917299965960) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021021) (lf 8117360102938608271372) (lf 139100906021021) (lf 139100906021021)) (lf 9371950412022486253726) (lf 3178845)) (node (node (lf 864779649745649816) (lf 1112497969141694478) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1859779) (lf 120957017227296) (lf 1859779) (lf 1859779)) (lf 24428642348) (lf 13087604776))) (node (node (node (lf 1105927) (lf 92369580261406) (lf 1105927) (lf 1105927)) (node (lf 3288719375) (lf 990900777659367494) (lf 3288719375) (lf 3288719375)) (node (lf 184724396580936) (lf 8117504250012521594950) (lf 184724396580936) (lf 184724396580936)) (lf 1139548161054572732)) (node (node (lf 10268893319) (lf 6862963500321660567580) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 8117414143935113560072) (lf 8120639541) (lf 8120639541)) (lf 14967087323) (lf 3391797)) (node (node (lf 34636831121435) (lf 882803942382665736) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362592287) (lf 87970459942926) (lf 4362592287) (lf 4362592287)) (lf 123710025113761) (lf 3408231)) (node (node (lf 6778331141) (lf 16577511494) (lf 6778331141) (lf 6778331141)) (node (lf 12027736550504384708614) (lf 122058944790596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2007251) (lf 15033983072))) (node (node (node (lf 13355901063) (lf 102266124582956) (lf 13355901063) (lf 13355901063)) (node (lf 1369129474381430828) (lf 5903588682303826657288) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 8043744303020015894674) (lf 139654890127552)) (node (node (lf 101715631349897) (lf 810740299956912168) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124558541550665754) (lf 7231763265011608305676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 68725987057693) (lf 3547567)) (node (node (lf 122608365609119) (lf 693631311851765772) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 7674566188674247294990) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 3359091)) (node (node (lf 15503515811) (lf 990890334647713818) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 7305757414586021543962) (lf 13490512069) (lf 13490512069)) (lf 8389566565) (lf 1135014319085289502)))) (node (node (node (node (lf 548871) (lf 1026930679290298440) (lf 548871) (lf 548871)) (node (lf 15772016813) (lf 882808893070671932) (lf 15772016813) (lf 15772016813)) (node (lf 1695949) (lf 7305793446681575456800) (lf 1695949) (lf 1695949)) (lf 2056315)) (node (node (lf 1206988891270258698) (lf 138551351017536) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466515) (lf 103363220307976) (lf 1466515) (lf 1466515)) (lf 14967038103) (lf 3326221)) (node (node (lf 33537319477275) (lf 1080987067414741036) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311917) (lf 8117261023746805940236) (lf 68723839311917) (lf 68723839311917)) (lf 52232909938719) (lf 3211601)) (node (node (lf 53328528777241) (lf 999876089398845452) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288670369) (lf 87971265249306) (lf 106115288670369) (lf 106115288670369)) (lf 16174882985) (lf 3408255))) (node (node (node (lf 873787397950718084) (lf 139648178307096) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4094009357) (lf 990899678147739716) (lf 4094009357) (lf 4094009357)) (node (lf 14832738445) (lf 8117504237917893689392) (lf 14832738445) (lf 14832738445)) (lf 2072701)) (node (node (lf 113261375774854) (lf 138553766936676) (lf 113261375774854) (lf 113261375774854)) (node (lf 1564851) (lf 7231844327605877866504) (lf 1564851) (lf 1564851)) (lf 123159531028632) (lf 3326241)) (node (node (lf 103914654638221) (lf 12013600776) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557073053) (lf 8117414146134136815628) (lf 106115557073053) (lf 106115557073053)) (lf 53332689952801) (lf 3342685)) (node (node (lf 1008911880453079192) (lf 12013748250) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953940559313576148996) (lf 108863462883376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 24562876518) (lf 13087703092))) (node (node (node (lf 4764803079) (lf 125354929586206) (lf 4764803079) (lf 4764803079)) (node (lf 12819243183) (lf 999907976914124870) (lf 12819243183) (lf 12819243183)) (lf 1080987069898670284) (lf 17114816735)) (node (node (lf 14429708439) (lf 1008892086491807772) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 8117450172732132589576) (lf 8120639529) (lf 8120639529)) (lf 14967070931) (lf 3473719)) (node (node (lf 52229017165839) (lf 1112497968739041288) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228243487) (lf 108861181181966) (lf 4228243487) (lf 4228243487)) (lf 15101304993) (lf 3178861)) (node (node (lf 10773348923201055637508) (lf 16577593424) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 8486430125394151096454) (lf 120960238452816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056419) (lf 1966147))) (node (node (node (lf 9740061028098481635332) (lf 123156845821996) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751766697) (lf 7305541231908302716936) (lf 106114751766697) (lf 106114751766697)) (lf 1531287651155091538) (lf 138554573062336)) (node (node (lf 828750302635278472) (lf 8264979106917989695528) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845873339) (lf 8190993956846249820172) (lf 16845873339) (lf 16845873339)) (lf 12839492374438441861148) (lf 3260741)) (node (node (lf 122608365592731) (lf 720652909616037900) (lf 122608365592731) (lf 122608365592731)) (node (lf 35737953509409) (lf 7305703364793423233038) (lf 35737953509409) (lf 35737953509409)) (lf 7852564549) (lf 3375481)) (node (node (lf 2751782921) (lf 882793492458659872) (lf 2751782921) (lf 2751782921)) (node (lf 14027399367) (lf 8117450182627737239578) (lf 14027399367) (lf 14027399367)) (lf 16980549861) (lf 864783491928686632)))) (node (node (node (node (lf 548899) (lf 131956428505155) (lf 548899) (lf 548899)) (node (lf 102266259734690) (lf 990895284127760444) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695939) (lf 7674737335355692335136) (lf 1695939) (lf 1695939)) (lf 8523833435)) (node (node (lf 94568470126724) (lf 138551887888456) (lf 94568470126724) (lf 94568470126724)) (node (lf 1098981675520925874) (lf 120955406614536) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 15101255893) (lf 3260687)) (node (node (lf 51131384569883) (lf 1080987069293789256) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 7231844329804901122060) (lf 68723570745373) (lf 68723570745373)) (lf 12913288357932668993566) (lf 3342673)) (node (node (lf 10625756967207516225564) (lf 806229005224329230) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7121298999747529801888) (lf 108861986488346) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 126459139653800) (lf 13087473688))) (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (node (lf 12685025453) (lf 999906877402497092) (lf 12685025453) (lf 12685025453)) (node (lf 14966972615) (lf 8117450201319434911804) (lf 14966972615) (lf 14966972615)) (lf 14020088513050675216444)) (node (node (lf 5570256915) (lf 1080949682676662296) (lf 5570256915) (lf 5570256915)) (node (lf 1564823) (lf 8191075019440519381000) (lf 1564823) (lf 1564823)) (lf 8255152219) (lf 3326245)) (node (node (lf 846764701413228684) (lf 806229004821676040) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7084401006900703232156) (lf 8191237151226128269324) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1585320401323032608) (lf 3342687)) (node (node (lf 1368227) (lf 12617932860) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 107764756545596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 201219084435502) (lf 13422362635))) (node (node (node (lf 4764917767) (lf 102265856147496) (lf 4764917767) (lf 4764917767)) (node (lf 11745419407) (lf 1112510068198965328) (lf 11745419407) (lf 11745419407)) (lf 6107603027) (lf 17114833137)) (node (node (lf 18143619768329) (lf 1080987066475216926) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 8191246156226359771144) (lf 12416622745) (lf 12416622745)) (lf 16846119067) (lf 3391803)) (node (node (lf 86441664369572614550798358) (lf 990890333439754248) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575599) (lf 6493947546356924235790) (lf 12953575599) (lf 12953575599)) (lf 15101206689) (lf 3309933)) (node (node (lf 3154452519) (lf 14899634270) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453701) (lf 7674566195271317061658) (lf 44535120453701) (lf 44535120453701)) (lf 1859763) (lf 16913031292))) (node (node (node (lf 756688309476966532) (lf 138550008840236) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1080961229026328744) (lf 78074452492296) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 121510330785989) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 8265006128515753967656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16845856923) (lf 103363488743436) (lf 16845856923) (lf 16845856923)) (lf 9298167940976811344076) (lf 3211591)) (node (node (lf 8191075032088930599054) (lf 1112485874379390988) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11806208975238511067168) (lf 7231970431693979353102) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16443547845) (lf 3473785)) (node (node (lf 3825541129) (lf 891800691847618592) (lf 3825541129) (lf 3825541129)) (node (lf 13490512009) (lf 8191246166121964421146) (lf 13490512009) (lf 13490512009)) (lf 16443547829) (lf 878300894926897196))))) (node (node (node (node (node (lf 90117) (lf 131952938418187) (lf 90117) (lf 90117)) (node (lf 11342766217) (lf 999887084515123232) (lf 11342766217) (lf 11342766217)) (node (lf 13490495625) (lf 7305703374689027883040) (lf 13490495625) (lf 13490495625)) (lf 974935)) (node (node (lf 900812294652502148) (lf 105565599039546) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 434227) (lf 7231763262812585050120) (lf 434227) (lf 434227)) (lf 1098999269653364932) (lf 3227913)) (node (node (lf 837756402579759250) (lf 9298167911833444024360) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311931) (lf 122055186694156) (lf 68723839311931) (lf 68723839311931)) (lf 9298167940976408625308) (lf 3490121)) (node (node (lf 1318945) (lf 891789696731340812) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 8117450176030667472910) (lf 106115691323553) (lf 106115691323553)) (lf 15503777959) (lf 3375485))) (node (node (node (lf 1597573) (lf 138551552344184) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1112497972765573188) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 7305793455477668479024) (lf 1925339) (lf 1925339)) (lf 16980598971)) (node (node (lf 1171471) (lf 123159664394326) (lf 1171471) (lf 1171471)) (node (lf 466967) (lf 7231817306008113594376) (lf 466967) (lf 466967)) (lf 14295834777) (lf 3162395)) (node (node (lf 10478164998020239958042) (lf 806221308240166920) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399665325) (lf 7231916387398939181068) (lf 103916399665325) (lf 103916399665325)) (lf 9371954918371161194654) (lf 3490135)) (node (node (lf 106113677910169) (lf 891790796242968590) (lf 106113677910169) (lf 106113677910169)) (node (lf 1614019) (lf 107762877497376) (lf 1614019) (lf 1614019)) (lf 8389435437) (lf 13087522846))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1112503470458011718) (lf 1433647) (lf 1433647)) (node (lf 184724396580936) (lf 8117504248913009967172) (lf 184724396580936) (lf 184724396580936)) (lf 16980549821)) (node (node (lf 5838675991) (lf 756690507358601244) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 8191147077034557440008) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6107586587) (lf 3260721)) (node (node (lf 990895282853224588) (lf 1112477078017802248) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564735) (lf 8191291194421656813580) (lf 1564735) (lf 1564735)) (lf 1843423) (lf 3539297)) (node (node (lf 3557138473) (lf 13288128563) (lf 3557138473) (lf 3557138473)) (node (lf 56629748359175) (lf 108864805060676) (lf 56629748359175) (lf 56629748359175)) (lf 111830139851395718072385586) (lf 14362894422))) (node (node (node (lf 10134610055) (lf 11275272232) (lf 10134610055) (lf 10134610055)) (node (lf 35737416605737) (lf 5239505895649074839560) (lf 35737416605737) (lf 35737416605737)) (lf 14698586323) (lf 16980385985)) (node (node (lf 88520954929289) (lf 6862999535715749363752) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 5682236762817187397644) (lf 1531963) (lf 1531963)) (lf 68725718605909) (lf 3375425)) (node (node (lf 88521357582479) (lf 9395658764) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 6936696425724523053070) (lf 17114325179) (lf 17114325179)) (lf 15504023779) (lf 3309935)) (node (node (lf 11745435815) (lf 936833390257528858) (lf 11745435815) (lf 11745435815)) (node (lf 1477220814650114056) (lf 8117360110635189665818) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8121131109) (lf 1134992876326060043)))) (node (node (node (node (lf 90119) (lf 1026927929504596020) (lf 90119) (lf 90119)) (node (lf 12416524425) (lf 1112503468981616688) (lf 12416524425) (lf 12416524425)) (node (lf 14027399305) (lf 7231970441589584003104) (lf 14027399305) (lf 14027399305)) (lf 206716307161204)) (node (node (lf 1155085) (lf 125357211287616) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 84671522357256) (lf 1482931) (lf 1482931)) (lf 14430134471) (lf 3244301)) (node (node (lf 981886983952621714) (lf 6862999537914772619308) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860061) (lf 7231817308207136849932) (lf 68723570860061) (lf 68723570860061)) (lf 69825498701911) (lf 3293515)) (node (node (lf 53328528793625) (lf 990868890009886732) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557105825) (lf 8191246159524894654478) (lf 106115557105825) (lf 106115557105825)) (lf 16175128745) (lf 3539325))) (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 1112503470323793988) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027432077) (lf 7674737344151785357360) (lf 14027432077) (lf 14027432077)) (lf 16846250171)) (node (node (lf 113811198828687) (lf 15033368672) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515687) (lf 8191047997842755108872) (lf 1515687) (lf 1515687)) (lf 123159665344664) (lf 3490077)) (node (node (lf 103914386186381) (lf 806222407751811080) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138605) (lf 8191147079233580695564) (lf 106115557138605) (lf 106115557138605)) (lf 1843297) (lf 3195229)) (node (node (lf 1008894837821505688) (lf 990890333842407438) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1613893) (lf 122056528871456) (lf 1613893) (lf 1613893)) (lf 200119438573612) (lf 11543273516))) (node (node (node (lf 1006706695) (lf 94568603549726) (lf 1006706695) (lf 1006706695)) (node (lf 3154436111) (lf 1112510067527876678) (lf 3154436111) (lf 3154436111)) (node (lf 8855446076609906966728) (lf 8191291226307494019142) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2089087)) (node (node (lf 14429659287) (lf 9297933718055750565916) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 8191201120230085984264) (lf 4362543145) (lf 4362543145)) (lf 14832853203) (lf 3506485)) (node (node (lf 52229017165851) (lf 891787497708085256) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523358271) (lf 96766553096206) (lf 8523358271) (lf 8523358271)) (lf 15101321377) (lf 3424615)) (node (node (lf 6778429485) (lf 13959299123) (lf 6778429485) (lf 6778429485)) (node (lf 127008023060679) (lf 114362497499206) (lf 127008023060679) (lf 127008023060679)) (lf 2007219) (lf 15302418532))) (node (node (node (lf 13356032135) (lf 105564659515436) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474381414440) (lf 6493884492663606050824) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1744981) (lf 139654889996480)) (node (node (lf 10805780617) (lf 9297969753449839362088) (lf 10805780617) (lf 10805780617)) (node (lf 12819341499) (lf 7305550241306580729868) (lf 12819341499) (lf 12819341499)) (lf 68725718556701) (lf 3178821)) (node (node (lf 87421577519247) (lf 806229005090111500) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 8117288046444081840142) (lf 1581121) (lf 1581121)) (lf 6778806341) (lf 3391859)) (node (node (lf 15503581351) (lf 999897533902471194) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 8117414153830718210074) (lf 13490512069) (lf 13490512069)) (lf 8389566549) (lf 878296496611885096)))) (node (node (node (node (lf 286731) (lf 131954817695755) (lf 286731) (lf 286731)) (node (lf 12550774947) (lf 1112496872717058108) (lf 12550774947) (lf 12550774947)) (node (lf 1679555) (lf 7674728328156437577760) (lf 1679555) (lf 1679555)) (lf 8523849851)) (node (node (lf 9887652997285959254020) (lf 139650862661696) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716799950966136882) (lf 107761266884616) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 14430036119) (lf 3162383)) (node (node (lf 51129505521691) (lf 131952939040812) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311901) (lf 8191048000041778364428) (lf 68723839311901) (lf 68723839311901)) (lf 69825364451359) (lf 3244369)) (node (node (lf 53330676293661) (lf 999897532962947084) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953526449) (lf 96767358402586) (lf 12953526449) (lf 12953526449)) (lf 131956832239816) (lf 3441023))) (node (node (node (lf 1089541) (lf 86871887822876) (lf 1089541) (lf 1089541)) (node (lf 499757) (lf 1112510067393658948) (lf 499757) (lf 499757)) (node (lf 14027448519) (lf 8191291214212866113584) (lf 14027448519) (lf 14027448519)) (lf 8389615709)) (node (node (lf 113261375897743) (lf 16108011622) (lf 113261375897743) (lf 113261375897743)) (node (lf 1466535) (lf 7305631303900850290696) (lf 1466535) (lf 1466535)) (lf 1794139) (lf 3195173)) (node (node (lf 121506840682637) (lf 9127780360) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905971885) (lf 7305793435686459179020) (lf 139100905971885) (lf 139100905971885)) (lf 53332555735073) (lf 3162463)) (node (node (lf 1008911880453062808) (lf 12013797408) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11953940565910645915652) (lf 114361021104176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 24562679854) (lf 13087752250))) (node (node (node (lf 1543626759) (lf 16107421726) (lf 1543626759) (lf 1543626759)) (node (lf 11879702671) (lf 1112511167039520838) (lf 11879702671) (lf 11879702671)) (lf 1080987069898670280) (lf 17114816703)) (node (node (lf 14429642887) (lf 1080989265364287516) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 8191237149027105013768) (lf 8120639513) (lf 8120639513)) (lf 16846151899) (lf 3506487)) (node (node (lf 17044242358287) (lf 936847137911209992) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341871) (lf 114358739402766) (lf 8523341871) (lf 8523341871)) (lf 15101305041) (lf 3195245)) (node (node (lf 10773348927599370584068) (lf 14764703795) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 8486466154191170060422) (lf 122059750096976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056403) (lf 1966275))) (node (node (node (lf 9740205143286557491204) (lf 125355869110316) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132503030833321) (lf 7674476113383164837896) (lf 132503030833321) (lf 132503030833321)) (lf 1531287650685304900) (lf 3162371)) (node (node (lf 1269787) (lf 837761897721184296) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 84671790792716) (lf 138001394393243) (lf 138001394393243)) (lf 12839492372788973043740) (lf 3293509)) (node (node (lf 122606218043535) (lf 806232303625043980) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806208975238779568176) (lf 7674638246268285353998) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 958565) (lf 3408249)) (node (node (lf 26940786663433) (lf 882803943993278496) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 8191237158922709663770) (lf 114912455614601) (lf 114912455614601)) (lf 16980549845) (lf 1026927928699289640)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135030264486920288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128654538801314) (lf 1112510066856788028) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794255) (lf 8117459193125526880288) (lf 1794255) (lf 1794255)) (lf 8523833403)) (node (node (lf 112160656171140) (lf 139651399532616) (lf 112160656171140) (lf 112160656171140)) (node (lf 1098981675520925874) (lf 122054918258696) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14430150809) (lf 3293455)) (node (node (lf 33537319477261) (lf 1080989269122383956) (lf 33537319477261) (lf 33537319477261)) (node (lf 95507501207548606221221916) (lf 7674566187574735667212) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 122610245099679) (lf 3391829)) (node (node (lf 10625756967207516225560) (lf 806232303759261710) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 565315) (lf 114359544709146) (lf 565315) (lf 565315)) (lf 131956832010408) (lf 10469212171))) (node (node (node (lf 106501) (lf 105563585773596) (lf 106501) (lf 106501)) (node (lf 11879686285) (lf 1112511166905303108) (lf 11879686285) (lf 11879686285)) (node (lf 13893165199) (lf 8117459208518689669180) (lf 13893165199) (lf 13893165199)) (lf 16980599005)) (node (node (lf 10403111059) (lf 8412426952121298173980) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 7231916385199915925512) (lf 2023615) (lf 2023615)) (lf 6241869851) (lf 3457321)) (node (node (lf 990879889489084556) (lf 1112473779482869768) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298023808194401697964) (lf 7674737324360576057356) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15101321437) (lf 3375457)) (node (node (lf 1859747) (lf 13153894451) (lf 1859747) (lf 1859747)) (node (lf 8412670170696942895236) (lf 108864268189756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1974481) (lf 13423370312))) (node (node (node (lf 9597689991) (lf 105564391079976) (lf 9597689991) (lf 9597689991)) (node (lf 12819226767) (lf 999913478498795600) (lf 12819226767) (lf 12819226767)) (lf 5704933395) (lf 17114734817)) (node (node (lf 31338296188937) (lf 6641602578033813061672) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526441) (lf 8117504215927661133832) (lf 12953526441) (lf 12953526441)) (lf 1810525) (lf 3440955)) (node (node (lf 88521357615255) (lf 999873890375589896) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575583) (lf 7231817309306648477710) (lf 12953575583) (lf 12953575583)) (lf 1843361) (lf 3342701)) (node (node (lf 6912548903) (lf 882803943590625306) (lf 6912548903) (lf 6912548903)) (node (lf 40136939708425) (lf 8117288053041151606810) (lf 40136939708425) (lf 40136939708425)) (lf 1728691) (lf 17046683659))) (node (node (node (lf 900803497552822404) (lf 105564793733166) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1080969475564880044) (lf 5682236760618164142088) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 14832804037) (lf 3547567)) (node (node (lf 85232590957988797898440714) (lf 864783495485456424) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150620029082) (lf 107761535320076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8265136760400524181660) (lf 3227975)) (node (node (lf 8191210140627843104918) (lf 846775145632071692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11806208974138999439392) (lf 7305757407988951777294) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 134155788370116) (lf 3506553)) (node (node (lf 31339370061833) (lf 891811143248035872) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399365) (lf 8117504225823265783834) (lf 14027399365) (lf 14027399365)) (lf 16443416757) (lf 963877534184423468))))) (node (node (node (node (node (lf 155653) (lf 131952938606636) (lf 155653) (lf 155653)) (node (lf 101716705222793) (lf 1112511164489383968) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490495625) (lf 7674638256163890004000) (lf 13490495625) (lf 13490495625)) (lf 2089207)) (node (node (lf 106507) (lf 16107651130) (lf 106507) (lf 106507)) (node (lf 483379) (lf 7305550239107557474312) (lf 483379) (lf 483379)) (lf 1761367) (lf 3326217)) (node (node (lf 981871590655615122) (lf 1134999473396580392) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064504365) (lf 5903651734897633214476) (lf 33539064504365) (lf 33539064504365)) (lf 1826911) (lf 3162443)) (node (node (lf 18144022470681) (lf 891811141905858572) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575601) (lf 8191237152325639897102) (lf 12953575601) (lf 12953575601)) (lf 1108012517094375590) (lf 3391869))) (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (node (lf 4094042157) (lf 936856480001851443) (lf 4094042157) (lf 4094042157)) (node (lf 1053962173398220994) (lf 7674728336952530599984) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 17114816747)) (node (node (lf 1215988393071165446) (lf 16107880534) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 93696104730989123072213014) (lf 7305604282303086018568) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15101141145) (lf 3195163)) (node (node (lf 88521223397517) (lf 630578722608611336) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399665309) (lf 7305703363693911605260) (lf 103916399665309) (lf 103916399665309)) (lf 9371954918371161129118) (lf 3539287)) (node (node (lf 106113677893785) (lf 891811142040076302) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630403) (lf 108862389141536) (lf 1630403) (lf 1630403)) (lf 24428642404) (lf 11274616843))) (node (node (node (lf 13221601413) (lf 16107405340) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 990900775847247923) (lf 3288719399) (lf 3288719399)) (node (lf 22549241928) (lf 8191291225207982391364) (lf 22549241928) (lf 22549241928)) (lf 16980353213)) (node (node (lf 5838725143) (lf 9297915703657241051164) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 7231970428395444469768) (lf 1515577) (lf 1515577)) (lf 8255135771) (lf 3309873)) (node (node (lf 1302559) (lf 806241099449761800) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 8191345237617185357836) (lf 4362592315) (lf 4362592315)) (lf 15101321377) (lf 3342691)) (node (node (lf 6778363945) (lf 13289021510) (lf 6778363945) (lf 6778363945)) (node (lf 12027664485213765386246) (lf 114362363281476) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2023669) (lf 15033171979))) (node (node (node (lf 11208351879) (lf 138549740404776) (lf 11208351879) (lf 11208351879)) (node (lf 11215908654132681343016) (lf 76974940848136) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14698602707) (lf 16175079617)) (node (node (lf 10805780631) (lf 7084360464600666636328) (lf 10805780631) (lf 10805780631)) (node (lf 11584834534455804051482) (lf 5903597691702104670220) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 68725987057749) (lf 3440961)) (node (node (lf 105014166282383) (lf 12013633548) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819226783) (lf 7231844330904412749838) (lf 12819226783) (lf 12819226783)) (lf 15772475619) (lf 3342703)) (node (node (lf 11342766215) (lf 936847139119169562) (lf 11342766215) (lf 11342766215)) (node (lf 1477224663142154248) (lf 8191147086930162090010) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 8121131093) (lf 1134992876326379548)))) (node (node (node (node (lf 155655) (lf 102262634995770) (lf 155655) (lf 155655)) (node (lf 828759099802173576) (lf 999895880608145456) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646729) (lf 7305757417884556427296) (lf 1646729) (lf 1646729)) (lf 1693419988264583224)) (node (node (lf 1206980094170578948) (lf 126456722931776) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1532083) (lf 87970057289736) (lf 1532083) (lf 1532083)) (lf 14430134423) (lf 3260685)) (node (node (lf 1286173) (lf 9297969755648862617644) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 7305604284502109274124) (lf 35738221977629) (lf 35738221977629)) (lf 53332690001951) (lf 3342667)) (node (node (lf 53330676293663) (lf 990890333708189708) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559217) (lf 8117504219226196017166) (lf 12953559217) (lf 12953559217)) (lf 16175112393) (lf 3359103))) (node (node (node (lf 1597587) (lf 10201530392) (lf 1597587) (lf 1597587)) (node (lf 4094042157) (lf 990899676335603763) (lf 4094042157) (lf 4094042157)) (node (lf 14832738501) (lf 8117459201921619902512) (lf 14832738501) (lf 14832738501)) (lf 16846119099)) (node (node (lf 95668115988614) (lf 138553498501216) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515671) (lf 6493974564656153624584) (lf 1515671) (lf 1515671)) (lf 117661972889752) (lf 3440927)) (node (node (lf 121506572230797) (lf 639585921863368712) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557138589) (lf 7231970430594467725324) (lf 106115557138589) (lf 106115557138589)) (lf 53332690051153) (lf 3277149)) (node (node (lf 8265006124671624773784) (lf 1112510063769780238) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 55531042054213) (lf 103365904662576) (lf 55531042054213) (lf 55531042054213)) (lf 200119438573612) (lf 13087637548))) (node (node (node (lf 1543577607) (lf 98966650126366) (lf 1543577607) (lf 1543577607)) (node (lf 4228243471) (lf 999907975236206643) (lf 4228243471) (lf 4228243471)) (node (lf 1008921229322191048) (lf 8191345269503022563398) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523833439)) (node (node (lf 10671546515) (lf 8265042150715703230492) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 7305793433487435923464) (lf 4362543129) (lf 4362543129)) (lf 16846135515) (lf 3359031)) (node (node (lf 18144022421519) (lf 891811141637423112) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228341791) (lf 103363622961166) (lf 4228341791) (lf 4228341791)) (lf 15101305041) (lf 3457383)) (node (node (lf 10773132750418941853700) (lf 13960110160) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 8486466157489772093634) (lf 120959567364166) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056439) (lf 15436636262))) (node (node (node (lf 1122313) (lf 109962706092076) (lf 1122313) (lf 1122313)) (node (lf 106114751783081) (lf 6936606350433440595976) (lf 106114751783081) (lf 106114751783081)) (lf 51132995625029) (lf 1144052859925168320)) (node (node (lf 12416458905) (lf 9371756729744811786280) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 7674485122781442850828) (lf 105016045559963) (lf 105016045559963)) (lf 12839492374438441861204) (lf 3195205)) (node (node (lf 105014032031887) (lf 693631316415168524) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356162593) (lf 8191075022739054264334) (lf 35738356162593) (lf 35738356162593)) (lf 827491) (lf 3539315)) (node (node (lf 15503515783) (lf 846764694902824992) (lf 15503515783) (lf 15503515783)) (node (lf 110514274869385) (lf 7305793443383040573466) (lf 110514274869385) (lf 110514274869385)) (lf 8389566517) (lf 878300894658461736)))) (node (node (node (node (lf 286739) (lf 1135024766928781398) (lf 286739) (lf 286739)) (node (lf 15772115117) (lf 891816092325429308) (lf 15772115117) (lf 15772115117)) (node (lf 1794253) (lf 8117450185926272122912) (lf 1794253) (lf 1794253)) (lf 8389615707)) (node (node (lf 95118293049477) (lf 123158724870216) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702859493557) (lf 108860778528776) (lf 134702859493557) (lf 134702859493557)) (lf 122609976631495) (lf 3211535)) (node (node (lf 33537051025421) (lf 1080989266974900276) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 6493974566855176880140) (lf 68723570810925) (lf 68723570810925)) (lf 69825364418591) (lf 3260753)) (node (node (lf 53330676293657) (lf 1112511163147206668) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953526433) (lf 103364428267546) (lf 12953526433) (lf 12953526433)) (lf 131956832239784) (lf 3539327))) (node (node (node (lf 872488965) (lf 92369446043676) (lf 872488965) (lf 872488965)) (node (lf 368653) (lf 999906875724562483) (lf 368653) (lf 368653)) (node (lf 14966989007) (lf 8191345257408394657840) (lf 14966989007) (lf 14966989007)) (lf 8389566557)) (node (node (lf 927837191354310790) (lf 1966200) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1466519) (lf 7674566185375712411656) (lf 1466519) (lf 1466519)) (lf 6376104027) (lf 3227941)) (node (node (lf 121508719763613) (lf 16577003528) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905971869) (lf 7674728317161321299980) (lf 139100905971869) (lf 139100905971869)) (lf 1585320401457348640) (lf 3293535)) (node (node (lf 1335331) (lf 12013928496) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 120958090969136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 24562876462) (lf 12885450816))) (node (node (node (lf 2617368583) (lf 94569274638376) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 990906273405468723) (lf 97318524477583) (lf 97318524477583)) (lf 1080987069898653896) (lf 17114587327)) (node (node (lf 7895918115861830975622) (lf 1135039057962696732) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 7674737322161552801800) (lf 12953526453) (lf 12953526453)) (lf 14967070875) (lf 3522871)) (node (node (lf 52228882915343) (lf 1112503466297262088) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 120955809267726) (lf 8523341855) (lf 8523341855)) (lf 15101304993) (lf 3244397)) (node (node (lf 10773348927599370633220) (lf 14765416540) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 8486466157489704943750) (lf 122060555403356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056371) (lf 983107))) (node (node (node (lf 9740205152082650513412) (lf 16107536428) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 864788446912544936) (lf 8117197971152999383048) (lf 864788446912544936) (lf 864788446912544936)) (lf 14832804051) (lf 3195139)) (node (node (lf 50029859676187) (lf 9297996775047603634216) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325083) (lf 87970325725196) (lf 12819325083) (lf 12819325083)) (lf 12839492374438441811996) (lf 3342661)) (node (node (lf 122608365592719) (lf 1112477078286237708) (lf 122608365592719) (lf 122608365592719)) (node (lf 11806208975238779568160) (lf 8117360104038119899150) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 827461) (lf 3424633)) (node (node (lf 3825606697) (lf 882793495881351200) (lf 3825606697) (lf 3825606697)) (node (lf 1646791) (lf 7674737332057157451802) (lf 1646791) (lf 1646791)) (lf 16980549813) (lf 92367030124555)))) (node (node (node (node (lf 1106053) (lf 125357412778084) (lf 1106053) (lf 1106053)) (node (lf 128655344124076) (lf 891820483057057843) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925327) (lf 8117504229121800667168) (lf 1925327) (lf 1925327)) (lf 17114833147)) (node (node (lf 112161729912964) (lf 123159530176596) (lf 112161729912964) (lf 112161729912964)) (node (lf 134152768102578) (lf 5903651732698609958920) (lf 134152768102578) (lf 134152768102578)) (lf 15101255833) (lf 3326223)) (node (node (lf 51129505521677) (lf 1135039062794535012) (lf 51129505521677) (lf 51129505521677)) (node (lf 95509714816837451367415836) (lf 8117288045344570212364) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 140202699579551) (lf 3359063)) (node (node (lf 10625756967207516209176) (lf 846775145766289422) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 581699) (lf 120956614574106) (lf 581699) (lf 581699)) (lf 131956697792680) (lf 10469531676))) (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (node (lf 12684992653) (lf 936857579513495603) (lf 12684992653) (lf 12684992653)) (node (lf 14966972559) (lf 7674737355146901635140) (lf 14966972559) (lf 14966972559)) (lf 16980598973)) (node (node (lf 14161240211) (lf 6641584557038233780252) (lf 14161240211) (lf 14161240211)) (node (lf 1368215) (lf 7305703361494888349704) (lf 1368215) (lf 1368215)) (lf 6376087635) (lf 3178801)) (node (node (lf 990895282853224602) (lf 720650710592782344) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808194401697948) (lf 8117459182130410602508) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 123710025212113) (lf 3440993)) (node (node (lf 3020234787) (lf 13154803780) (lf 3020234787) (lf 3020234787)) (node (lf 8412670172895966150788) (lf 114361826410556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1974449) (lf 14227767307))) (node (node (node (lf 10134560903) (lf 123156577386536) (lf 10134560903) (lf 10134560903)) (node (lf 855780697969049742) (lf 999920069864292403) (lf 855780697969049742) (lf 855780697969049742)) (lf 6107619411) (lf 17114734785)) (node (node (lf 1261025489527685128) (lf 6862963506918730334248) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953526425) (lf 8191291192222633558024) (lf 12953526425) (lf 12953526425)) (lf 53332555817045) (lf 3522875)) (node (node (lf 88521357615247) (lf 999897532694511624) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114341567) (lf 7305604285601620901902) (lf 17114341567) (lf 17114341567)) (lf 15101206689) (lf 3162479)) (node (node (lf 3154436131) (lf 1112496870435356698) (lf 3154436131) (lf 3154436131)) (node (lf 44535120453641) (lf 7231916395095520575514) (lf 44535120453641) (lf 44535120453641)) (lf 9224480056518695862450) (lf 17047249022))) (node (node (node (lf 900812293645844612) (lf 16107552814) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475564880040) (lf 5903597689503081414664) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 16443482325) (lf 3383707)) (node (node (lf 102815008792731) (lf 9298023796645367906344) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 108861046964236) (lf 1548349) (lf 1548349)) (lf 9298167940976811344028) (lf 3375433)) (node (node (lf 8191210140627843104910) (lf 1112492471449255948) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691421873) (lf 8117414147233648443406) (lf 106115691421873) (lf 106115691421873)) (lf 1892455) (lf 3539321)) (node (node (lf 10920724719606218145800) (lf 936847139521822752) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399365) (lf 8191291202118238208026) (lf 14027399365) (lf 14027399365)) (lf 991351) (lf 1008900880973979692))))) (node (node (node (node (node (lf 286725) (lf 1135001672419401772) (lf 286725) (lf 286725)) (node (lf 12416589993) (lf 1112496871911751728) (lf 12416589993) (lf 12416589993)) (node (lf 1712329) (lf 8117360113933724549152) (lf 1712329) (lf 1712329)) (lf 2023655)) (node (node (lf 122891) (lf 12483231802) (lf 122891) (lf 122891)) (node (lf 417827) (lf 8117206978352254140424) (lf 417827) (lf 417827)) (lf 12618104422856248672278) (lf 3178765)) (node (node (lf 981886983952629915) (lf 1144006672785539112) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064504349) (lf 6493947545257412608012) (lf 33539064504349) (lf 33539064504349)) (lf 69825498701915) (lf 3195211)) (node (node (lf 53328528793629) (lf 1112497969007476748) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575585) (lf 7674737325460087685134) (lf 12953575585) (lf 12953575585)) (lf 16175128805) (lf 3416479))) (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (node (lf 3288702989) (lf 936856486645727300) (lf 3288702989) (lf 3288702989)) (node (lf 14027432133) (lf 8117450194722365145136) (lf 14027432133) (lf 14027432133)) (lf 17114816731)) (node (node (lf 1215997189164187654) (lf 126458870415456) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1515699) (lf 7674539163777948139528) (lf 1515699) (lf 1515699)) (lf 123159665344712) (lf 3277083)) (node (node (lf 103914654638235) (lf 1112466082901360648) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100906021037) (lf 7674638245168773726220) (lf 139100906021037) (lf 139100906021037)) (lf 9371954918370892693662) (lf 3539291)) (node (node (lf 123705863938201) (lf 891790799531458574) (lf 123705863938201) (lf 123705863938201)) (node (lf 1728707) (lf 114359947362336) (lf 1728707) (lf 1728707)) (lf 24428445740) (lf 11274838056))) (node (node (node (lf 107761535877253) (lf 138548935098396) (lf 107761535877253) (lf 107761535877253)) (node (lf 4228259887) (lf 990900781685899334) (lf 4228259887) (lf 4228259887)) (node (lf 22549364817) (lf 8191345268403510935620) (lf 22549364817) (lf 22549364817)) (lf 139104664395965)) (node (node (lf 10671562903) (lf 6641602571436743295004) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 7305757404690416893960) (lf 4362543157) (lf 4362543157)) (lf 104576584825608357357961242) (lf 3326257)) (node (node (lf 18144022454287) (lf 846775145363636232) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592303) (lf 84671925010446) (lf 4362592303) (lf 4362592303)) (lf 15101321425) (lf 3359079)) (node (node (lf 6778429481) (lf 13288529990) (lf 6778429481) (lf 6778429481)) (node (lf 12027736542807803314182) (lf 120959433146436) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2056437) (lf 15033172035))) (node (node (node (lf 13355835527) (lf 98967589650476) (lf 13355835527) (lf 13355835527)) (node (lf 1369121227842879528) (lf 5682227753418909384712) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 14430134419) (lf 139654890127584)) (node (node (lf 10268893321) (lf 8264952085320225423400) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751533025091634) (lf 6493893502061884063756) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 53332555767837) (lf 3522881)) (node (node (lf 122606352326799) (lf 16577036300) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325167) (lf 7305631307199385174030) (lf 17114325167) (lf 17114325167)) (lf 8634112179769926238370) (lf 3482023)) (node (node (lf 15503532199) (lf 936833392875012122) (lf 15503532199) (lf 15503532199)) (node (lf 1477224663142137864) (lf 7231970438291049119770) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8121131061) (lf 131951999082526)))) (node (node (node (node (lf 286727) (lf 1135014320964337722) (lf 286727) (lf 286727)) (node (lf 12550791341) (lf 999895882286219312) (lf 12550791341) (lf 12550791341)) (node (lf 181425458921482) (lf 8117414157129253093408) (lf 181425458921482) (lf 181425458921482)) (lf 206716307161144)) (node (node (lf 1206988890263601156) (lf 16107700288) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466531) (lf 96766150443016) (lf 1466531) (lf 1466531)) (lf 14967038151) (lf 3293453)) (node (node (lf 18143888236557) (lf 9297996777246626889772) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311925) (lf 7674539165976971395084) (lf 68723839311925) (lf 68723839311925)) (lf 69825498701855) (lf 3178833)) (node (node (lf 35736342732825) (lf 1112510063635562508) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559201) (lf 8191345238716696985614) (lf 12953559201) (lf 12953559201)) (lf 16175112361) (lf 3383707))) (node (node (node (lf 1597603) (lf 138548666662936) (lf 1597603) (lf 1597603)) (node (lf 3288702989) (lf 990899682174271556) (lf 3288702989) (lf 3288702989)) (node (lf 13758931085) (lf 8191246178216592326704) (lf 13758931085) (lf 13758931085)) (lf 9372081034554964132026)) (node (node (lf 113260302033030) (lf 16107995236) (lf 113260302033030) (lf 113260302033030)) (node (lf 2023609) (lf 6936696422425988169736) (lf 2023609) (lf 2023609)) (lf 123159665246360) (lf 3277089)) (node (node (lf 121508719730843) (lf 9127223304) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472885) (lf 7305757406889440149516) (lf 139101174472885) (lf 139101174472885)) (lf 53332690051105) (lf 3293533)) (node (node (lf 1008911880453079196) (lf 999897533097164814) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11953868501719538221060) (lf 107763951239216) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8523669551) (lf 13087653934))) (node (node (node (lf 2617319431) (lf 102265185058846) (lf 2617319431) (lf 2617319431)) (node (lf 11879702695) (lf 999907980940656710) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360118984) (lf 8191345275000580702288) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 14093884496544902398014)) (node (node (lf 14429642899) (lf 1080987066340999196) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 7674728314962298044424) (lf 8120705081) (lf 8120705081)) (lf 14832853147) (lf 3424567)) (node (node (lf 34636831121423) (lf 891787500996575240) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341883) (lf 107761669537806) (lf 8523341883) (lf 8523341883)) (lf 1843421) (lf 3506535)) (node (node (lf 10773348927599370633250) (lf 13959618640) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 7896134315035445444742) (lf 122059079008326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023651) (lf 1966091))) (node (node (node (lf 40134926082057) (lf 116559775957036) (lf 40134926082057) (lf 40134926082057)) (node (lf 132503030849705) (lf 7231754255613330292744) (lf 132503030849705) (lf 132503030849705)) (lf 64327672045637) (lf 139654084690112)) (node (node (lf 12416393353) (lf 7084387486198430908456) (lf 12416393353) (lf 12416393353)) (node (lf 12685107355) (lf 8117206980551277395980) (lf 12685107355) (lf 12685107355)) (lf 12839366271999406669852) (lf 3227973)) (node (node (lf 122606218076303) (lf 1112473779751305228) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221944865) (lf 7231916388498450808846) (lf 35738221944865) (lf 35738221944865)) (lf 6778806341) (lf 3252619)) (node (node (lf 1384489) (lf 1112492472791433248) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 7674728324857902694426) (lf 14027399367) (lf 14027399367)) (lf 7852564565) (lf 864783491727163403)))) (node (node (node (node (lf 548883) (lf 131956428505099) (lf 548883) (lf 548883)) (node (lf 15772115119) (lf 1112497972228702268) (lf 15772115119) (lf 15772115119)) (node (lf 1925325) (lf 8191237162221244547104) (lf 1925325) (lf 1925325)) (lf 8389615675)) (node (node (lf 112711552966797) (lf 16107765832) (lf 112711552966797) (lf 112711552966797)) (node (lf 103366442524850) (lf 114358336749576) (lf 103366442524850) (lf 103366442524850)) (lf 9076798001593970114710) (lf 3244303)) (node (node (lf 51129237069837) (lf 1080989267377553466) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 6936696424625011425292) (lf 68723570810909) (lf 68723570810909)) (lf 12913153249393756520478) (lf 3293521)) (node (node (lf 10625756950164884652056) (lf 12013649934) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953460897) (lf 107762474844186) (lf 12953460897) (lf 12953460897)) (lf 1080990369708572840) (lf 10201096216))) (node (node (node (lf 73733) (lf 94568469331996) (lf 73733) (lf 73733)) (node (lf 4094009357) (lf 999906881429028932) (lf 4094009357) (lf 4094009357)) (node (lf 14027448463) (lf 7305793462074738245692) (lf 14027448463) (lf 14027448463)) (lf 8389369917)) (node (node (lf 1204243) (lf 16913399932) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 8117288043145546956808) (lf 1564839) (lf 1564839)) (lf 6241869907) (lf 3309861)) (node (node (lf 121508719730829) (lf 693629112828510216) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905906333) (lf 8117450174931155845132) (lf 139100905906333) (lf 139100905906333)) (lf 1585320401457250336) (lf 3318163)) (node (node (lf 811043) (lf 16577331248) (lf 811043) (lf 811043)) (node (lf 7822338331541218279556) (lf 122057602613296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 201219084435502) (lf 13087801408))) (node (node (node (lf 4764852231) (lf 98967321215016) (lf 4764852231) (lf 4764852231)) (node (lf 105015240155279) (lf 990906275217506384) (lf 105015240155279) (lf 105015240155279)) (lf 5839167571) (lf 1148555360443547838)) (node (node (lf 1253401) (lf 9297915704756752678942) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 8117459179931387346952) (lf 12416622761) (lf 12416622761)) (lf 14698569883) (lf 3359035)) (node (node (lf 52228882882575) (lf 990866690986631176) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575611) (lf 122055320911886) (lf 12953575611) (lf 12953575611)) (lf 1843409) (lf 3260781)) (node (node (lf 2751782947) (lf 16577691740) (lf 2751782947) (lf 2751782947)) (node (lf 1646665) (lf 6936696432321592819738) (lf 1646665) (lf 1646665)) (lf 1859795) (lf 1597560))) (node (node (node (lf 110512261243017) (lf 11543707692) (lf 110512261243017) (lf 110512261243017)) (node (lf 8855301943827497320616) (lf 8190984947447971807240) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14295916741) (lf 3227907)) (node (node (lf 50029859659795) (lf 9371783751342576058408) (lf 50029859659795) (lf 50029859659795)) (node (lf 16845889723) (lf 96766418878476) (lf 16845889723) (lf 16845889723)) (lf 139103053717661) (lf 3162439)) (node (node (lf 7010483411371519295630) (lf 806241099718197260) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11806208975238779502624) (lf 8191147080333092323342) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 15369789637) (lf 3449251)) (node (node (lf 3288670217) (lf 1112496870838009888) (lf 3288670217) (lf 3288670217)) (node (lf 13490512009) (lf 8117459189826991996954) (lf 13490512009) (lf 13490512009)) (lf 16443547861) (lf 92367030345768)))) (node (node (node (node (lf 1204357) (lf 1135032463510175844) (lf 1204357) (lf 1204357)) (node (lf 128655344107682) (lf 891820490371940420) (lf 128655344107682) (lf 128655344107682)) (node (lf 1794243) (lf 8191291205416773091360) (lf 1794243) (lf 1794243)) (lf 16980599019)) (node (node (lf 112161730035853) (lf 16107864148) (lf 112161730035853) (lf 112161730035853)) (node (lf 134153036538034) (lf 6493947543058389352456) (lf 134153036538034) (lf 134153036538034)) (lf 14430052505) (lf 3408153)) (node (node (lf 51131384602653) (lf 114361222750288) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187765) (lf 8191075021639542636556) (lf 106115557187765) (lf 106115557187765)) (lf 9371954918371161194702) (lf 3408215)) (node (node (lf 88521357631641) (lf 882803942785318926) (lf 88521357631641) (lf 88521357631641)) (node (lf 680003) (lf 96767761055776) (lf 680003) (lf 680003)) (lf 1925347) (lf 13087506460))) (node (node (node (lf 565253) (lf 116558702215196) (lf 565253) (lf 565253)) (node (lf 103915728511117) (lf 936857586157355078) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 8117459212916736180292) (lf 1712209) (lf 1712209)) (lf 139105067049149)) (node (node (lf 945853788618670227) (lf 6862945485923151052828) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2023591) (lf 7674638242969750470664) (lf 2023591) (lf 2023591)) (lf 8255168603) (lf 3211569)) (node (node (lf 8117414157133615939724) (lf 806232303356608520) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298023808194401632412) (lf 8191246158425383026700) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 123710025212065) (lf 3490145)) (node (node (lf 6778331171) (lf 13154312260) (lf 6778331171) (lf 6778331171)) (node (lf 1630279) (lf 120958896275516) (lf 1630279) (lf 1630279)) (lf 16174948529) (lf 14228676692))) (node (node (node (lf 11208302727) (lf 125355600674856) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 999920075568562268) (lf 1450033) (lf 1450033)) (lf 6107586579) (lf 16980517089)) (node (node (lf 1261038684137005078) (lf 7084324435803647606824) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12416524441) (lf 8191345235418162102280) (lf 12416524441) (lf 12416524441)) (lf 68725987057755) (lf 3309885)) (node (node (lf 105014166282395) (lf 806222408020246540) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325103) (lf 7674539167076483022862) (lf 12819325103) (lf 12819325103)) (lf 6913040483) (lf 3211631)) (node (node (lf 6912598055) (lf 891811142845382682) (lf 6912598055) (lf 6912598055)) (node (lf 44535120437257) (lf 7305703371390492999706) (lf 44535120437257) (lf 44535120437257)) (lf 2007157) (lf 878296495806578716))) (node (node (node (lf 7379454317793297612932) (lf 105565196386356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080969475564863656) (lf 6493893499862860808200) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 16443416773) (lf 3178761)) (node (node (lf 102815008776339) (lf 9371810772940340330536) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026805) (lf 114358605185036) (lf 35738222026805) (lf 35738222026805)) (lf 9298167940976811278492) (lf 3408201)) (node (node (lf 8191210140627843072142) (lf 882803942651101196) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691421857) (lf 7305793436785970806798) (lf 106115691421857) (lf 106115691421857)) (lf 13208400238163494748198) (lf 3187075)) (node (node (lf 97318121824393) (lf 990879885126164512) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455598217) (lf 8191345245313766752282) (lf 114912455598217) (lf 114912455598217)) (lf 1040503) (lf 1008913530458210348))))))
set_option maxRecDepth 524288 in
private def p28346 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21c6374dad80860ee2671c3a319c50f561d283d4879b0e941e646578c0a195a234c3a708d10ede1d183b6817f0a4405f4c578c0e315a2c2c6070b090f4e1d283d2879f0e941e745678752159a1dac3a307690ef61d183bc87770e8c1dd43b987460ee224bc609092d316e1d18c5a9b5711ac27d4da980ce10ec63c42138056084c0844da78b7a19ba6d2c5511a3135c62668d709a3310b468c4da3887233026d0c411083613ea6cfc15d194606bc01280bb07060e440568d9d84aa0b0a3b1c7370ec5366e2bb85790bb936661d1847b0779365e12185b29b2b10c46c74d9387223632041c40d010519e601e82350aea19e26c6c05d1b19364621881331b1f08ec04f4d7f810a35fa6c6c05f0585362e31885690b59362631884b309f1361e64b85a69b0b10c40998d838082026a6bfc0351afd1a1637086849aff35fc6be4c9f885a327a6c0c129194535fe3888689011935f61ee8444810703ac1048081810200740414d7b8852154c2284d798c6e13c26bbc0511a0935d62f886489ae705ac1614d71899617726b7c40d00f535b667a85aa9ad7082c16146d5854a1ba436a46a58f021a926b4c2db073134ae2cf8d2a9acf0b0c0328259016935962ce859b0ac61612665c3a3085a10140218cca9abb0e8c21383b697d713540b78d5c97af2f5c58b8b0902262cc25ebcbd7021e04745f54bd7981e045c5eb4d638d021a263c086889ac3154c2254a1b9432286c1614d5f8a82112a6aec1051ab700940574d598c6e16a22aec55d1a81355e12d82c29aa70d6c6a9817e85f70a341b082fa97b72f6c08d8111023e2c425edcbdb024204645824bdb963a04545ed4d55851a0bea6a9c2ad073135461b782689a9f16842ee4d4d95fe04845e846c78dc21b1a6a5c4610bb9352629d84fe8ed71dac2e14d479a7a17726a2c4ef1a871cac38847538ea61e043884d41880e114a380c7770e0134fe3ba873c8e431ddc3904d3d8752167c2124d398b4234e269dc5dd075206ec0184d398b3e177269bc5bb089534d602d80b099bb132466e4d3380b6010403e46b18dc21ac2698c36f033134be67986708e370e8c021840307711a7e34f871a98e731cc3a94d2d89aa041a695c1bb044134a61d485dc9a4f035c0384d21824a348404d4d2591ea0bfc4754d2399e606c2690c4150209347e00f81089a3b108c1104d1b89aa042a22ac05b08a91a4637086909a3311ec27d4761804e02c2357c7610d5d1cae3c0872a8e971d2c3bb87929a2f344400e80ae9a2b016c0574d1389aa0412688c4310266026a687c035011d343636287169a17182430285289a1310542088d078c12181428f4d05806a01d2681c2ef020d1a9e3b086a69a03123c28f4cff808601fa67ec63d0c86177267dc06107da0f4267ccced011d33de31b8237024216a4633809099eb1d643974cf3870e0e541614cf1882633be148828f006133b663385a8839b07dc0e64ceb8c6216a2362c7370d8933a60b181650585339e29984488eb31cdc3ac4527885e0282291c5270836148a672c41d08461482671c04308060eea14dc28b05b20a6a349c6930efe19fa670c5bb08a1337e58a8117180d337629f84fe8e1b1c342074cdb8dda1c4266cc03d011e110c3c6c6910dc21c62341c76f0d051d9e3b3878c99af1a5466ac7810ea5334e61383df1581334608e8be285d30a14174478f8f1e1e32667c4c102aa03e2666ccc7011d1bb63c086ec999711ec1db4cc98d461a1a663c6910dc21bd236bc78f0dad331608b8a9c8d931b241494cc381d601ea660c48f0a4132fe07581ac997b11d42ee471d8bfa179462f860d0ece1c7265dc5f505390a4e141829299731e1c38d47678f1e1dc235dc7670d752e5637287758eee1dd214fc28b053d1da614582d505351b26364877282fb0da40bb417982f20ae40be46e7972a045c5df467b8cf61b9a3a6c7670e991a7e3c3869e8cfb19f43b485c28d931e1c36446cd8cfa1b3415247478f1e1d1a65bc11d172132d62fc829c996703ac03f4cb187b22532657c117021e2ea2656c28d0c0a18a42ee429985160a6214ec28b053932ae30b82e7850a0b9a654c40d00f9329e3c7871c994b29cc53783d914e1328e2678104852f0a2c14b48c19182239418388ee994317cc3244c71868e0de61bc82a518e21b8a64fc133193b011404d4c9b87260e141614c99891e0f3a64bc7550ddf1dbc3774c5b808a316a1e8c3a507a13256022842f0139324e211851e992300ec113808f04ce323e34487810d7d323605780b100fa01ec068836505be317233cc08f0d1619e437783b099171a34396c7610e5932261cd8575007e0ec2643c6f30d6f1cdc35b4c8585da057c0814c838492029a640c437089d318e01d8c63011d31fe31b85aa811f02140474c7d80a201d2053c087014d31ee11d8c6498f3094c0584c77804e008463ac20900f91c7e24385c30e3e1e1c3b546f78efe1bda639c7810d0131c63c786cc98df015c0534c6d8d0e31ae3bf869281c7038c16146a38efe1a8a634c6a50f021a52633c7590e6e1a3a632c42b0139318e0e8868b0d6b1dbc35a4455886e02c2229c45308221152630c4e50bd618e239fc7410e7d317e22b848698bb181c0f382c298b710bc1dc4c59869206341bc4c5783d6161262ac497019612c2629c20704020b0a628c2c705fe0dca305c5fd0c15) (q (ReplayFast.packedGroup 6 0x105417781090056087a787c05107893c3666d83ae9e1700f40464743803a0094267812d084a042410a80a08d430bbc08445e38bc6182a310c6a10e85187e30f862108493c260b280b29e0f0f642214f05874610b42124f03886204cc27d4f018c360ba26aac3571aa93bfe033843b01613bf603083cf093a01ea77dc34b06e93be62138dac9def0cd414d42fb81fa0bea77ac3491de70b3c3068ef1972a0dd2255c55b09553bbe2228ec7014d3aa6043815509823aa40524eed80763bae11a808e9dd300040464ee78a5a1102772cebd1af93aee08e8ebb19cd3b8e1b486569dc313ec28184b30c623b7e36887510b513b760b381b09b3f04a46cf4edb82523b6626784fa9daf108c27d4ed5806a3b4e08e808c9da3133c0844ecf81da0394161467f9bce19fa766c43d02ce02ba765c161035d3b266f3870e9d8f1a7438c4ec58da21c3a761c70f18d6333a760c14701491ae635c875a9d7f1a1438c4ebd8df61c4a75dc78d01193ae638b84449d6f00d42d38c6798ce023a75ac78d011d3ace25d87049bef059c6fb4e399c72121a758c26701523abe63586bc9d5b009403f4eab89aa05fa754c69d0e193a9e2fc82988da736dc3694ea5801e01d2751c6231aa93a761148e9c9d43100474fc56918b53a7674a8e54990f321c0e84e9784763a5a74dcd9d1d3305cc0574e9784a602740588417004e086a733c4d31ccd3a563ac86d29d27134c2124e91807e15d41d94e8f80ae0292746c493079d3a2e20680809d1334541b28d349d0f10f40ba8d149d0b145c24283ce9d0709240544e8187ee1d7621d806107a21d741e74e7f80c20e941fb86029cb3010472c4e7d886204b404d4e7b859218326b7c0411add15962b283d49cf304b426784250a9e39de27f84fb0be6187c2ee4e7580ce39ce1d283f50c05229e1eb86029147225445183c1114d39c621e816f1a2939be2d08df49cdb33542d34e6b9be638cc734c69d0e61399e2d084249ccb16cc731c7630d3539860a38cce9cbf11ec72ec3e9076d396e11d80a09cb308ec04e4e57808a10bc23d8401076d39562ba85a69ca714ec27c4e5180b631e26b5c2031ad5393e07780e705853936206805b00f601f407780e70406355c161816d0159392e63b821a9b9b12ec721852f0d4637326cec0af1b3a02c26abc2591aad39260b98175058536761b28d9c9be714bc6f94e47828a14a22e1c6dd0b85391607882a902f5390e0a584c101f139062a784f89c7f018c03282c29ae705b46b94e3b891e10e426a8e3a9c7b1b5439284870e6612dc2774e3b8a861482353c4bb028e1a9c07c4e398daa1c9271bc145014938d603582c29c6705440524e31891211a2717c057028e043c716c0a518da0232715c57d0b3138a602580729c4f086c10f81e306be0972712c58307a5388e113808e9c4306ec2b34e1f9c2a31ba70ec24f0435386e0aa80a89c33059c21e8d149c2f15440d54e158d2a1a240474e138bf20a7a708c6910e19382e26c82f9021135de11381f71c1635da707c0ed0365383626b85dc9c17358c6874e0982aa02926f6c0431bd9381e2ad86709c0b156c701c6711c0319bc6ffc61d0cad1d361b186290cad1b3e3a686ce9bfb090c1334dfb815e018c1614df98376087a6fbc43d0a4937d623b847f0bb903ee25d80fa9be712d427740e381d2038a6f8c35f1aa937be1eb83d09bdb0fb4030807a9bd7156c2584de98c5a0bea6f3cc6b01491a9e35386990149379631885aa9bc717dc2414de18ad20fac62d4ddf87720edc6eec4770bee15dc2ee4ddb9aaa34aa6ecc243014d375e20183b69bab101403d4dd380c200c26e8c48f0799373e07580809b9b1ca42774dcb8476026264ec42f1939372611d8c949b8f012c6414dc58ab612ba6e1c485094d370639387489b7f15142904dbd8836094c0594dbb8876019c12180b49b73008410d4db78ec616ca6d9c6a3097636cc07c4db58d4612ec07d8db3802e1b426d8c405010136be2be864b0b61364e1c18d9299c300d40464ccf80960292660c22f1a1d326602580a6991b107410d4c5f8876019c05a4c5581d612ba628c08f0002029a5f5c24918dd1e1e0aa87370f0b00340524781849216d23bfc3f507a11dde0ff820505851dbe21d8067015d1db6025868718d6029a3b5c4390ed507762168dac83af07740eb82668ed71324660475d80b632323a2c60918a919e61cd86788e83155c67047378112333a301c439193115fe300857e875f0e6c1d743b387360eca1d8c39b07610b9614282e4890f180c24347338c06317a307c5fd0c1d18362fe860c8c9f17fc32743c9873a0f2207dc08901f50f1e1ce83c681f3022407c40a9810e02a2052c08701490f161ce83c48dd30d14628408d810a0232048c0850121024e04280928dc310f45f546dd8dd21b72350c6e90d4119d63bb86748d731b8435c46a98dc21aa234ec6e10d391c163c0870480371e0400d46b38f021aca391c7410e451c0e3a087028d571d0435547278f0e1daa385c7870f091b663c386d88dbf1cdc36f46778ede19da37dc76f0df51b463bf86d08ce71dfc33947098efe1d72383c77f0e65170e3b685c28ac31d142b044c78e4e131a207c709081d1c16383840e8da71c2c20746d18e0a103a152c6d305491b3e36882a48ceb1b3c152401b8cea006a33bc677003519ce339801a98df) (ReplayFast.packedGroup 6 0x1147b443bd885e0ef22cfc59f1c413cf616c8f3c9def17d477b5057888a415666d83b0a0a710342ce5051899e04a427f45018c621402827c35904b9413625a8516863708ac18d4603874a180a7c2c289050a03ea6d5cf851b563c2a72ec46b1cb9149e0228526a0970fb46d64ef987fe3be2824c42f0e350736143828303990c6e142828302360dbc18d4f7f87ba3dfa7ecc4291fb1411e1148e549ca713247295045899e04bc280504399b61102642c1271909410611c82eb04a2086281fc2eb043940f62c7844ea07710d46b050398492324281bce4f00fd40d611790339f9a1e347f34cc380b6330a818c1651ad531d6021840518e940be21983cea05b1dd436d502b88721092814c3d91911409e0208dcaa04b041420d80aea047314c13f5021809638ca80fc4b509e11e0e33e87830c7134a61d38d28a03b1d4c6be501b806e07dc7d250198ad2169a6e8c439091e37446d78522a02f019c6644e6f8746109469e8e6ea02b0e748005013899e04a46d25011896a13ca807c04307da0eda72fc42d1cbd3b0e7618ce69bd310c476c4101820237a2643cc87076140362988442a01716fc6b0500987b63c5a803c04508f63da239cc1510a5e12d439c5005886a1142801c55908a5400625a86d09f8f10d47e34d7988163f125edc52d0da21ca46bc4521892214825ebc6170c7114365ed8bd681c31434070429b8bf60a6a169c2d312153fc61a78ff0830303440c04fff8dae32aa7fecb93022e2bda14cc5f505310ba630b82e89ff7184c3274ff99bce33827fbc6390e161dca70dcec71c35331e01e8eeb198e3a42779c5e11de53fd632284fe9fe7186c3274ff18c36143c3274fef80a6015433a47698bf61da27f6c68300e1103e377840e9fd71f240184d2182ba0494690809b004a10440574c8f84d6323c0484fe98caa05a429247398e72145a757c0a91d5e09a27f3c11d01213f9629585249fc7099c16582689fc308f44654d51844a35427efc07b0b2201e27eec03b1c451a8626786a09f9719ac3208fca9fb7191c2ee4fd5899210d47ea4d03899e04bc6814fd98a9a3c6a027c1f7044e09aa026c04d009d3f5e03380309fab14f42924f6f844a3dba7e9cdc704923f4675782669f9f08f404f4fcd8a66111a7e5c63b0bb93e9602883dd1f493f262ac844c9f8f15242264fc588563d5a7d2cfa51af9345e21e8d169f8719840d94d1782ce345a7e0c2d9052d3efe21c8dd09f633ec40534fbd891e3d8a7ddc06100f93ee617a82189f6f105c10f4d439a8613c27dacec508813a5e11d8e969e4b0e947924fb380a60534052467f8cfe01ca7d8c69b0ec616d263dc04118f53ebe21983f31f5b01841e847398e721a740524fab84323ea601581089f4f012c2228fa59d7e01d2632c04118c93e8e085802b04313e86098823f01313e7e218812d1b05056e05d815b020935fe16b8296914f08f40988098889314cc08e8ed51afe1a245e187111f3a11244538bc89f3b14b42234f9b80860eea7ccc63719d93e5e12980b3083a08727cac1db0abf157c2bf4f93829e333a7c8c2ef04391e4e3c9864e9d2f094c74b809d003a008464680b09d2f094c20884171b723a5a7b7c36f04d53d5e2a08f569dfb102402084331dfa3dba7c7c4bb022603e26ebc041085e375a7c6c11f0a5e35e625a8d789f17010411e8c649f13046c04947538ea6169a7c3c03907be0eba78ec05b1d1334d47448f1c9f0b00f41d74f83880211ec7a84e85896a1c1c635852f1c6605440248e849f031bdc63580571e2e02942428f269ac310a46b04f7f80a20f1a7bec6310b493dee11a85a69b5704346d54f7988521d027bbc0af0362018c0328cf29eeb3b3c0d84f738aae114a7b8c55709613dbe21583f308993db60b3876e99930e941f48602991733240464733823a0a8e645809081c3031439940dd81c20a8c06e4f6b8856360a712c06b1c4938d60348e349ed310bc1db4ed9825a3b627b3c433086a125a7b2c16f02153d8e26484390a3d0ef602283bc9ec31d14253404f809e1b32238c5bf0895115e22b84709c8f192c7234f5f821e3c2a7aec06708760f3a7adc3e907693d661ef84429eaf10d42264f5582aa333a7a9c23101253d4621683b4921f10dc057490d886204cc04f490b8bca1832465c431026e0282464c881111e0bfc44248c785162324465890d0616231a465c8c906120c1c46548c9851a0a2c487890b062e23227a2c28d05163d127a7c0c703013d361ef803900e53d2e01e808e9e9319141204f478c8a13f27a2c135071e191419e47878d4631ac3c34f438d121c442224f418096015c5384f3f819e00c279ec5fb05393cee6b8864108fa13f279cc6410bee13f279bc47d1ae11cee3c7873a98e309840ec8c709e6b336c2224e7b8bce39ea799c6d70f053cc620684ae9e5f015c0258abc9e5b012c03a4c69884610540508021043d247608a8090922f09a43628eb8922b247448b830912291cde63487369b1b363403f4f2b803e007406a43cb892e0f2c2584de78096379c3434f29845e16a2793c1450a413c9603386029e47010403d4c8b991613ba281c4b50e0913f627e84150a053c8611780909e3f00f47694f1d80f601f40f18e4e9e3710dc2264f19826e08fc04f4ced99da024a78bc05707891d7602183ed0eb93c563c684469e270f646734f11882e))) (q (q (ReplayFast.packedGroup 6 0x433e21e90cea1a3103469950cf881a424a866c4451a1b343413350c7881a166285fc56b1b8134c60098d3120da42b638886ed1911421e12c825b1b7540de4b28d569cf3031c1614dbb881a40da698cd3115f903fe0588419083a10f40188221015a033407f435982960d62698c05b074a34c40208cef1d0134c60098c891cfe431a54ec03f0aea08a46c3451d8a3a19aa521c1451b750d660888d30836b0d9c1ac866a8027004c0da89c9153a25541ed8a42953b0f7c1ec8950939310ec84341b580262744304860707ae016c1e983d91391004e00986f30eb22a7485681b5153a39e485f50c9845a35626adc43d02de356c085509d875a13ca73cd09d153a004c37586f30eb210ec1eb806707a216041e783a50736411c60285751ce6122c6198b051cf22f820daca9d00261bcc3ac81b5215b411c50441b587ae42746998a9d0406016c020807b05be07bc0da9092a13b2bfc54eca9d213a42b285ec4bb2179427654e83df00261bbc38986f30eb2019c8238aad1ce641ac5614a9d953a432484e90c921970f6457e50c988760f5c02d8a9d2126004c73990c78dde1c4c8628b1520d62caa862c6f3216b1d6482340138026273454ec3df07b22a744a2893f129a019c739909912b92a762ec85cb0756016c54e8985008233bc2bd90918aea1f2a54ec05b074a33bc020897712e639fc2ba82292122264a009c013153a42d485f50c387b62f2a860cf8d1a3e2ef2788cf110b5942fe5e583db152d42f608984eea1772afc1ed8c2aa137426c2a7863b0c8232f46f450b5953a0f5c02d90b5008234cc849807b03de080c10581b58822107404e822300b6039c72781b5176542e604490b789823a761cd8e9ca16b2a7457f4f47825e153c7a34a9d80260f7c1ec8a9d152942ce04484bb1d8a3f32858c53b0862132409b84faa15f3f346d9870ea15b0f64855c3df1529428e38b8fcc9fcb1c443af84471fca16d2850c0bb02153f963258fe4953b004c54e909d80820f5c8498411013a088c20e8d330416080c0f7805b00f60f640738e4f1762016c0dacd57015a0d8411081b51db300fc2ba90470d720742590d06b160a1c3a54ec3d915fa004e0338a9d16423b647398013176539e668f8bbd046639e46188f8d0c6e35b2009c01317a52f66044909c8d6b052c2608516802710ec1eb806707a216041e783a50736122c85190a900722f6485081f70aea08a482387510eaa2c1435a8bfb03a2004c8004bd98736429c5ec50a1845210c40fb8e91208e11ac3ad86c704d60dbc8508bbca1530e6c55390a7a08e2c143a850a3873639e454b80391a3e2ef411690a3183a07dc2ba90470ea21d5480090a58d6a004c0e850a3845a0dbc0fb90471e23427c1354d1f847a0bbc0958f1118d2347c05050a1826e153c323509f99aa1afa84ec4c10da539e62188e78a13710c40968fcb8a9e3cda76cc43b07ae019c1e8857d164e3bfc121908c96432a741eb843b21262bfa582c08920e52a7621d83d700ce0f442be83cf090a0f7c5828b21153a2ab47398ac31d2211ac7e5853118be0514835870f0e0e145c26084b5153e2b042a78de8953b0f7c1eb8a9c9c8b0bbc19f4a9d80ce39cc033843b079e0f442be83bf0926122c54e8ab91d22411c23587510eb21c2438b85b31f9a111c12190770a56317c1e58de91c892a761cd90991d22411c23587510eb21c2438b85b1088e3e742958507156e1b4421880891db22a7284cd06b212b425c388505b86c205ea590c06714d23bfc739824320b629da582c43b07ae019c1e8857d079e12148498b05162a39fc5958e910aea2c847e5c24320b52c862358b150a6210ec059814520d61c443878cd50e0e169c2d28517046618c427184c116422ca4583854f21292c160338e730876424c03383d10b0616042be83cf160a2c7c74890470926122c23587510eb21c2438b85b30b623f3422382430c962d1429580b30796393c1ad8fca960b10ec849806707a2160c2be83cf07363a44823846b0ea21d6438487170b6616c412180b301a241ac223852b0a0e122c1e586d101de02246b98b04a11b4234823509799aa411a84ac12f09f903fe1b080ff02f5424e02d80411d1142463a9906aa11f1c2435e508d8b66422e3848750a0b716cc82d906a8c8f3cdc27d86471ae13cde27f8f3709f932de08d8ba6995f32bc65b8b9c9d33018c74c508982362e826cec0651b39421e303860900ce0f52842c15d020d2e865d481211741420e08a8a8aa103095c0b280aca0ff12ec25a8aaaa0fb00f483dceb5088941e630383d4a0ef2b7c7928ad6a0eb04746f9507389821b42838c4bb096a2ff274dc43d00b63a6a837c291051a0422836c3d908893836094815d1ab6328a26cc4d91c1937c610f8df1043541ae2988446a0d3410c1d750678056040a832c7111f39418e78a808ca0c310f40b380b2a0bf10f405a4dfb99d237ea82ec60901a20b0a82dc7090e1d416621b8e5099b70ec466d8ee68f1b1e347e64c87807e321a7ccc2371f3131c61658c709bbf10046ef46a782261a9a6dac0891b6936ce0448db28e8710c43a14ef58bc23bd26e6c1131b9933de0428cf6839b00dc0e64fe98a963fa27c4c0351f11247611b891c8ac30e842b04ff3869e3fca78cc4311e313da6215809e9e030d3c7804e3189a238c26c3cd8707611da619687689c43) (ReplayFast.packedGroup 6 0xbbc6964c67807a319a886d10d0365443e71a8602a21b031c0d7510b8b7a0e5c11a803d011e1a3c3ac91098ab633ac33851078916129a882c08f0d121c4434787590b7a0e5c22385a90a5618c43384dc18c323702786cf0d08893eee1fc8fba9f3304847cc510388c2120a880d0ff0be2167287fc59d0b36158c2bd50fd8aea16aa87dc5bd0ab943e620c841308a132f623e8cbca1ef019c1e750f58b763dca879c5ff0c0216c2878c4cf025e13fa877c5bb0b3943961c0901f8caa19ba69bc4290aa634da6a7c2211a56353a05cc0b90f053446297901e8027004c6888bb2a1c32f4c5828b9a9c03156c33741ad871e049c0d64d2f99e6380469750858252133c8424c8b8b4e1d6c3488e229587043c6458ac2a1bb1a3c3ac8e54a177175c795c49709593b662a184911e61390e267810a9587043c72146f189223caa009c013007a0e6c37883d707be0f646888ed9157a019c21d83d10c0615f45618235216b0214047868f0d0e1a243b186d10e2216c42838446a15336dc38b4ed980261bc41eb8d1121520e6c85a90bb0d121c4434787630d0e10ec02d83d10afa021476c50bb807a3baa85ace7f176d3dee2ba8f7aa1531bc41ec8d111761429e2f8857aa11b118424b473b8c9e1cec29a502580ce10ec1e88eff1b2f15f46cb4ed9888e1b4428385b09a23004c625c03d1c4642d43474c3384863bfa34fccf30ab61a7a5f0c57d0b652f6609a84fc8d3f19c4337861d0cae3b8c1b38c5e88af168410d40df8186037c34f8456959715a42ce46f18cf2004a207c03d002b3d0c711401380262b2c690840f07ae1bc41cd90dd002a42ec5048a0b17c2019c21d8f6d07a21dbc77f8c3303d605945828ecf0dd63a44453c46b1bd50056009840f07ae2b2c86e8d210de2005455383db17ea019c84640158026103c1eb8acb21ba1bc41cd8d11204a0f6c00a801d1d9a312c21d83d11dfe15f41218bd917a500561eb90dd1a2240941ed839b114e2ef411690a700ce10ec7b683d10ede3bfc2be814504862f6462784bb023243240fb87511db21a8c00a80f8a14f02248768c48a04b0224690839b15b612ec87288a7003a3b348124d1181120f5c86e8d211a2224342188d17004640941ed8c4b08763bfc108842509663a72625c39b214e312a812d0a915b934868128d20881f1bc40098acb081e43848128a9d17c14386207801315961bc46908b9a881f004c378840f003a3b3487050ed89763a72207c08900262b2c3788d1121da12ec20750e5a1ca2ef2207c39b081d43b654e8c30a1c32a741cd90f11865437e25d80891d39435621e8167016941de0938423020d2b2e57f86f180260e6c37890d507ae0f7c1ec8acb21be007402090251d9a2af454f8ac30efe3bfc04484c120ed437e6908cc31a222a7c55e8ac10112019c21d8f6d1dfe0f4483f9077848615f43694acb87b20f7c1eb8acb003a01048128ecd20ee423621d8eff07a2090c2be908ca0ef2b6485c8aa495970f641ef83d7073634846618d1120ee2a54033843b0ede3bfc1e783d1028a090c242857d114e2b2c86f907f0a5a145c39acdb70e69437e5ec8aa8a0ef34446618d210a0a3db483b8aa5114e43045638751219143760208cc2a1ab004c37890d521c137f66fe8efea1ab00e41cd8a9d21da00748128ecd21e643741cd90d521be43ba86ac03921aa2432879c39b17ca32242ba86eb1b0e4304111890d186943b654e839b1a423444876850521e6437677390dd0e1d43ce1cd8be321e32c14877c6eb191143b654e8039176e43b486ac22321a9438e24281452099409600e801f02ba04948124e99887a059c7668e9920c2019412d8ecf1a47156c69150e1953a2a3c00990e10de12b2e5658aab15be08b487150ed813a10444538d2102ce1514766802721d9438e04484bb21c543b604e8415082e149410f86291be143ae30486050a4543a61168c7ea1c301042068cc28de3004c87483d707be0f64378897912ee29ac8708b24a06f058c706cd6b01c60202378c3df07b20f5c1d586f115fa383481b8a75212b42547ce50378876019c1e78493139203ac77f8081041640da706c43b00ce0f442be83cf092627241cd90eb1dfe38341218bd914cd43ae1cd80eb1a2a383404081651ad6429c4b546f187ae43ac033843b07a2180c53b80eb1a2a160c040820b0de143ae6528e19167d438607580810ede3bfc10590e0a1d32a7457b440f881e3222873c637023213c23bfc43b0efd36060ae8d80a1c3058c6ab4ea58c8a19c2643c203081a1bd682e84ae8de326544c98ce88027004c37890e10dea2eca38fc63109f91bd654b8685807232242ba822903ee1bd464386851d4911be237846d0e3d439611690e38c6e3b7a361c6af0d8543860098e86a1bf30d45828be2a1bb2edc5828b92a1b7190427c50c181124372856c52d157135262648d489e8f0dbc43546f18de2004c54e89b69d0f42b4222481188d63d1a378c0130736204486f8b27180a322437586f10e5a3a1c6198b0517c23e7c8608c309d0f0104504805b087a3a1c69a825921b636ea86fc013153934c62b485989023004c4088d30a1bb12ec36846f38de61d642d64bdb896a2f6a86dc43d1d0e3a646b548118082016c20688111e3a104404e90d98446435e01f90d58aea361a408c3ab0b961764677857b0aea2042869c5331869)) (q (ReplayFast.packedGroup 6 0x8e463a481190222f1401a9165011a1a1c042839b2331204686e8bc5006a0e6c11a808f0d0e1a2c87086ef10223a4286ecbc5177a08dc01a8cb721ba02328cccbd1200239d45e950e19cea43828cbc3d71f553ee62458fb89ae735cc1618257016946562d487590e2e35f28c9c03520f54646860870e898f1b5426346b9832a01c22cac1ef0b29074e35c81d2a31b140c3888ee6a3131c9c3b9860aa30b10048bbc46b1c410d8e74b83629f7302f47dc517382de02d28b5c4012271457e05e8e3086c70d8c1d5916b21460d8a872c5bd1d49428e1ec8e869efb0f6433c45618ad23df21b1d1770ac20d8c01b90a3046a088c01b82331f4a07bc89f8af8a1470f74222901d1f4a1c3c2b481ef0dee3dfc2be84010b7a165a1b1cba706c62bfa6dcc3b50776105c6dc5045885a11ec7c183b70af215dc00f8f899ae2153c2de84f90962129c31d80cb0bba03c47188acb85520b7470143638ac200dc8bb839d010a3e244e889cd17a23b54200868f0d0e1a2c34687590dee1a0c39683630da2400425984bb17a62e6c1c685bd0a8610f40b7866f0ce243948b985210ca2190c23b8c530bba15dc2ce436388022f444e689d1010a0e745de814322be1b447c68acb096612ec5e98b9b0a8610f40b78d2d0a4214941b18c5295972f4431b85bd159616aa7c4c037073a10b423d8f89177a27444e684011f0615dc1db8569003e08d48c2808f0d1e1a1c3ac90e10b5618c48224f8988f600dc1188f890d0e1a2c37b86830802153c8b94561a2ee428c2b05183803e38c2851c39d01de460c8c4892714d2248c53a918d2146088c12990b314ce3e461778f91231f08648bac4170b4200846ef476185de3e4410c841d0ec1428e29990a308821c5c2009174a1470f5c85191758eb21d8c2d485a70c6215a41c685bd22ea19a28c6ca7514d229b48c5c2330c6e16a43ac90a2a31303bc8c4803b046a2a348a1809119da1a243188711088e14ac1c685bd0ce146260778143205e461e2de8844a30703bc8c18a64a30b394c718863ea30711ec01d8085085a0e7411a9181021a3b842959088a30300ec11a809322ff1a3c3ac917d8b4e15a47c1517b87ba45e28bbc0ef152643648bb8bc515f645e611a907aa2ef0f745e251759b5e164a2b0c0ef152d06de0db8560a2e701442de84a70962121406b83c900e245c62be81ef0b3545ae8b590f51d2e03bc57f8a9722df0f6c33c516d84723e428b5d0f5178945a617781429fb3101c7ec4fab8b7a2b2a27ac63709e931d6267812f1f5509e60218403198503be63a827901dd459e3a885a684f309e44e04eb58d72169a63ac05b18e903be077805b1d6a3d4e1d1804319dd3ad613c89bc9d37106c0854ac3821e0214561808d002e41cc343480180763d4a3fcc5730ada1e0a12ac7f9038e2002077ce970106016c63a827915f6016c63a825504f22f1413c805b18ea4364104840d010203bc74d8ba3179208d475a906aa1b300ec57d5059882a3236325851e84f33a5c82c8c8d04f236a48b34c8d881a31dc86c8c8ca2cf432c57f4b1f8a6614b458f511789420202728cfc1010109562058254973b094c88b46e78dce04540908b9c991b39441298c8c84f319e482c8278a1e3393c0f7808084ab115412a8437041216fc040912508a6359424e90f69fb71914878463f8c7e3f6a13cc25304f1449630385c50b9e449213cc3d704f2016c63b80b1083a3ce28b2c11d17a13ce611c821a84f336a4129827907ae020c1d5805b016202b420e843d0b7a3ce2844cf15011d3ce6104808101ce31dc13e83850442153c829817b01fa3ce487f42798106094c2de9089041200f413c822320a615a404991638d1e1d642d35089996e2e84844811d07b230ea8a3c10b028140be8a38a8c998b331408e810f155136ae2148b5f0a7a1a1c3758daa9f7311d42344f8f84a23ee23c2c1470f0a3e3a1f9c06107e640ba8b0c1c710cd457e1188bbca2bb02f40844bbf823a2efa7d5c2ef1f55456e20e8f909f0316fc6b04b5f886a14f47c049a982962d7a4d2c9a5135217728acc1b90441455e0a38f8e8cff0fe41e74191830e064433f44ab891e12aa662ccc5156d45560a88e8ea2a715a48a94cb7996e2ef28a9c5bd20a545461c6827ea29f17047b9437d84a20df413a514d8c0e166a752c38d1d49452e3898444a293090c13b514782362a42350c12f0d4135862198d60a28b2a348a1c11d1531117e22f87829f530bbc7c8821908463ea287ac40721e94506203854108a5358e2df8407089d35861f88d608317023c34487110d0e31ac6b18ccf0316110a89fc25304ef16f413b45958b7a165289ec25318bd44ee2a78e02a27316f42ce4277871a09da89bc7110e1e1c4c3448c6b0d06338466781851c5144d62de838d04f544ce2a18da2a26315f47df512f818e03c2896c15d02153b76146828f04413b362de827a8723418412b854502ce43ac7668065087a3b3c6fd83911db944ae2d98eb98ec63ae2894c25320c1449e0b08da2992f169c64b83b298cf319c2d64cbb867e32ec19c51258af61662891c027004201ea890c06107a5447e8608750a23b16042cf467f809619fa276c4b509d93b167628444a2373b3c2574bd98aa22f6288cc28b051a0ce288bc23904e93e062648f80a22b0fd444b4d639a1e358c71451138c0a19ba888c161024e) (ReplayFast.packedGroup 6 0x90c6a886bf19aa0a34147821f04460a2c42685a6922f09cc12f82b30562016c12e430586de17642ea85cb0bb6354448b86bd0d8a31ac38b80a71f9a0c144d2485185620a9c1cc885a909b216c0e3887e909315a438d418b936a3cac0c589b2888711147e68305a36a26aa139c3a3008a33ba0c5c997060a08d4182818b021e024422181470d0e31ac052804905620ad4079817713b6010c424884b04e6214a424c5d90b9615ec145884d10a2071c42449db8f4633ba221c18b028e0c14087868718d602940248e8f0f0e3fe44a68e7312b9062e18289db073a015c2218e431a3600d41ee818a9a37346c49c4e4393b6015c1828eed0d0e31ac052830513b63df42218057073a46bc68d8eed0d12332c38891c29a37021c14682911d560434048868718d602940a291a0888708d41824191806a0f7489b8f430886064467049db860a346c721893913be44f44ed82350096343c343868918d61c4471989eb1992007472f91c29c87346c182808705620ad4755810d1ea61a1c3448c6b0e22390c4a69091009200448d28e7302fd469614682912343042c25986d0a1230a3414891a49c87012c7fc8e33028a390c7e691aa9ea7043467089309a373d4c4e283052122390c8d089db075619e468d83d7041244e2721c28d0522390a848c2b1056a39fc0bf4f53938a0c1404582b1051e0ad4146829113623aac0a18e7f02fe042c2118239043d346e2ec85cb0af50c162ec85cb060a25948dd91c1238a01046e98d1b0092015c7a98cef0af6424450f4d1b8082374c635828d052202947198145237e277c68d8a4ea37f31ac0528145238e46fc38886ed205237244ed51c7851a0a4408584151cb147168e091c5238e012c49851c798d60a3c1468291014a029c0a282431a3b347408551c5860a25948dd91c5238231ac147828d1272012c0538243027a08fc10c51c59d5626c28e0d1bb0e1e47028e1cfcd13d147067e689d4a37f01046e989e913be3c4c4ed91bd992a327411f813ca377259418291a913611e862188e58860b0c143d0898d236746cc8dbc53323711e8615882b501e605dc3d048bb8082374a3d0c147051e0a4445d80410f461e840188049014a1a544ea8f19810e3aca45dc9d51262213e0a38ccf0d2a012c04384bb0d4e005c382430585620ad407981771176051c78c828d0516213c42689b9060a08ec42548bb85620ad40798177236e25ec088814701e617642e591bb1cc2029449180491ea615ec09c897f0aea22ea8ddcc6b130a46e63878446930b31ac387869519aa14ac29889930992368c4c2844507b20f5c2b0897ea36f0ac415a80f302ee051c147828d0472086410f8243083a108c054869b18d61d8c38785b5088e41ac325852b0a4a264a8dac3d91996267a8d9cc6b0d461e128d8c145051a0a444af896b02a2042c26a89929d570ac415a828d0522040c755906ea35f0a341488145028e05444ed8d1b146d469671980a5234a25728d5c28d052227a468d8a5e9e573cac4d9504d87ba2712795cf2b136a46ac82689c4996332c44a483dd143d32c61ef8cb0a357019c73989d8a09b10fc1b14f2b936a10fc15882b50a0a3cac0bd876f06c62712795c9b501de46ac4ea8f2b1dce1c44344904d1d2e25928d6c4011c413cae74b8f2b12c9413676a89309e5703bc498811d01de0ad415380f107ae14c428285db19c20f74343868d0e0e1cb483a846b209a05143b78f2aa09b41342428f5d138946ae8cf812d087e11226e9c28f05220e946e951a9825a467a6adc4d51ab5469e02d8f52a34b051468d51a3825e467a8d0c0611ea517b62f68bd6a33f133c83741018202317a8cec2352337458c77650af822642ba005c00b00221b4289ec3df0cf144ee3a887290b4e13bc2b4846b077513d608f84f4926b05bc89e4811a0021a1a3c6cc53220111261b180ef10222a544088363089224d457e878d227646645e6478d8f1a3b528ccc035085a132423d853b1ca63464318810d227f08d46764561885a11ec2b08e52a2772f3c87bd06b208b1c446b9c6891dd9204622480671992204449a8449139203bc1f48931153614c48359045096a35cc54c504580ce10ec1e8857d21ee121438b870f0ec61c1c521c5b31486145a408c0670892332449a844900ce10ec4e480ef07d243dc1e884850afa20444b28b030a6241ac38b870f0ec61c1c2d9824318be05148268d7316012046033843b07d20f4487b89c901de00d44088eeb0a6614c45ea4811806a124c408852b1dd7111c38886891dd515862b08f50902316042458810926b03bc54b844906c62f2c57f806719920d8c5e5806708760fac87b8485006a2f4c49a916517a2023429786870e0e41340a280ae926b03bc1b18bcb00ce10ec1f583d10b0227344e889349f13314c6b24d7388024112408c3a3085a3e0c23d8579102124d61f58e5f085a3e0c23d801f0af23e22408c3cb01e20a9c6b885dd0c3e13e2224c81106c603bc2248a9301de0e6c54a8a65126a24c421d8067007a19e41eb90f707a2124c247857d0b062a6c56190b51516088c11b8d731522081c89f444990220d8c2248bc307be19e457e4449a1c22bec01a917900ce0e942248bc7006a26f421d89c907ae43dc1e884930b0639d45e48ac3172e35cc15483930b7a44ea870c3df1d0d20461b18bcb01de2a5c4088afea1bb)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c16b82c286f70d9c6ff434d869a32aa1bbc37b05420dda8efc2f91a9d477620d841d0c5d1b262f386c91cf52e565ca8e7aa24301841f680431bda01f424d8589224140367198c6b0e1e0f5c80651dba01a3b1c71951d99c663b1c8354fed885e360a63ec03703ee31f2707c55b1c1d113e215844e8bdb0c242f64e8192923a021bec23906f93dc62038f709eb30e74582474380521d0a29fc53f1eb11b0609886c09a370d3c68d4fb989ae3ee23aed1a70eb91dfe033877e93fb06244fe4e77884639da774c5bf228111c621a854108e13a1626a8e6e98c710d43a0400f83ee00d47ee8c630d16003c7f647399d0a1ce43438ee8a3af05743b751d5872e381a802d00517d5213642680729eb313247814ec980963b247ac45498a92119a8e9c08718d61b440088e329c1f0e5470751d1873a1b428e7c117028e36cc3438ed30002001435347858e221e1438751cd81d611dc03d805d122d472e206859aa3931ab40ac51c78802166a8e2d1c10b51470e67c91c18c6246fe1cb85bd1c0d46ee38884df088d46de74a85a6a36b169c8d8ccd717d5113e205844ea1df15a487751af87fa3dca7e4c4271f913b862358ee09a6f0fec80343f187e234da6eac0431ba9400e20585bb200520060908800a35700ec04751a598ae07ac2ec82c2a347007c012807c9e9f0d947a751a1896a021c74e519f86ca41728c0c7030ef532ee154837f06be32ea8bcc22916453f467e880a69f930fec7e44e6ba0ea0474735873100021a447695161847a149a89ec52d096a13bc39687151f3944de2b483bca1230924134505f828634b2815c4d5074a40aa802cc6b236d1e163528c6b0f093f5e03083d10b1201f27e7c03d0736021425d86d10d0e33c27a9c1371f9d3cae0988fce9dcb0f5c8034eb19992007472f4eab9f9a3a7e38886cb99aa4322355c11719c10a4e02d905e8247051c74740c98526048c35586ca818f031c06480ae9c8731ac6ec4e2b81620d940574d1b8c360b9a678c1170119119e2159004819f119c06780be99df153c7fa4451886e1142658c189144d28667728f7e93f708d44f9c03b20f5276e033843b07a11ae626a828d05221ae24cdd16110e526161ef84451d8e371a4b9c1f7192125261478291074a3f5a49fc129233d245e24b8dc4917711ac449c0eb081a37aa448c083031121fe07780128d830a34145823f0d81214621781251b05213624280d71b891b061c583388d73058408542738446094c10c418b9b6e1a3a0c4c18b031209cc7ee868f0d121d6438886c1109a3bfc43f889107ae1ae46be8447127e14cc83589590ac2257235cc6c104e6062c12f884d1dfe0a9c159820d03123f7434487110d161a0c34786c5007608bc4fd8851129a41ac1358a4f087a150c058885d00921ae2448c18b031200ec00a487f99621112426c1890316097c21f82730026469c4f98fdd0d121c448358a370d82016c21e80b08d83062c0c48fdd0d1e1d8c01d82730bb2172c1218c9103de1b048d3857b22f216cc1eb8e2a8d83062c0c48243192207dc7ee868f045e1b1413486890e22097c21f8273002624fc4a484471f9a064c8c08958831306244b242738312062c13986c10492257a360c18b0d8208bc4cd827304863b7420b8423109a1a3c34487590e22169c2d48fcd088e18c44d5852b09f211ec2ba899e909b3f740c546c184e609240c542739366062c12f827304461b044cb884d18a202a434786890d8a1c44134818d088d213634a869b18d61a24362870f012209a40c984468d83062c12f82730446062415882b512e6257c4268eaf01520dbc635897b0e1e3f34223898d0d822612426c95f028e46c2360d1a302ed062636088bb0312062c12f887f13e6287c426899f04e646bc02b823d014a2844445c69b0d8a09246a8484d93e6010412f82b1054e016c6788cef013a08f4426487f8bb2172c0c4818b0d8222ec43f857b04be10fc00982b1054e09cc11e839910b628542ba836f111522361ec8057110521fe0c586c1117627ec42dc3d9153921361cc8a1106de1eda360c84d047a062c12f86c104e521360c58189109a097c15882a707320acc106887f03ee216a441c2491ddd216e146828b10ae216417f885a90ff284443dc3df1539213612f82b1054e0e64159820d0bb2172c145893f128e0dbc426857b1115212618688e28d83062c12f8189087e110e00989bc83130624182c23d192909ce15982b1051e0a3412e82188313062c4d9825f05620a9c1cc8273009210bc159828f051a1b040c4887b1176016c12e8219044617642ea85cb0bb60c141248849134a169c3ac8717088521ee64a821103160dbc15382b304be083442d887f10f609240fb892a90ff0dbc13985d905660a3414580670b0a21ec43f8883111e223418485af11221964449485183ee25320c4c18b136609cc4288c950446251c0c5818903ee00dc1248fa5133a019c50a485184e6012412f82b305620a3c14688bb00b628544ce825d17d6092410c86951dde088c66a83d71d3e169a360c18b1366097c15882a7073209cc024828f051a087c11082230486245c0c4805b133a029c635870f1f9a332c50c41898316012412f82b3054e251c10681f7006e21441338fa50d822854341806700e226740c48eb0922f0a3c146822104be0acc1538917041a0dbc147828d0442) (ReplayFast.packedGroup 6 0x16a431888c70616090219cc189127e26c43ad8691123a2594185cd8503ee24c2180c18913aa025404b8965010a33dc4dc83010c6216a467c87510eb61d6400486910e2e1b4404884e1088d025e0c4828d0516025c4dc838f047a0ce204bc9d5031217542e582fd0c6e432432487510eb21c5c04b811913621ae47ce89d8812f1f8c3f290c10da226c4259906e812b27540c485d50b9604341858965024a04c44d886491372022425d863721923b7c3ab839b073a201c39689bd138a025c04a8e5d09e50c2e0868189010a33dc04889b90d1e1a1c34481270ec61c444d88f9d088a111c25d8db313b20f5c29591d1028a37444e24301851a0a2c1c7833c854326d42ea85cb139a0624150830105fa0c2c12081330c92179c31b89d48bcf228445688fc86170a3414588dd11b60bfc18488ad11bd0c060c4830106163d141218249132e004c4de8189024e04c4147828d0442469c20e80b100ce179c4ac89391246253425d80891fba17b68e886868bcf00dc7d289c48617090c124899d00263b74508841d234e02c44a38067006e0c2a180c30113710c2e7d28a148603324408681891e8a04c4093838f131a25ac04484bb0312060c13386bf0d7a33543828db30b521fc477a87f685430a84146828b0602230445685e706120c2c45e45e7851a0a2c4718317117d0a86146828b0fea0a8447788e3117e1974330866511ee23cc47a88f10c26179c73d84e91fed0a863fa861b0bda1fbc36d82a1069e1b2447d865d120d1fbe31886610cb216a43f887ef11fe23ec3a88f011cf641cc3b346db8fea186c2f686db195623f236dc65d1a3632ac48445ed8db61b743ba878b1cf623ec33088fb1186241433285ed09d2240230dc28b11ca22f432e86610cca23b447488eb11ce186c1a785e109d20b9c79986388feb06240c1828d05161fd4471834511d20b3c1ba86e50eea183a3fac18903060b1c424834506ea1b9437187750dae1e3c73d88d70c6219642d487f50fee241c3a88f0120e63fca46bccab120921261b5818903060acc15882a7056a0a3414588dd117e212447a833d1236235c50d491b86d60a340c4818310921554146828b067a1754158866b0cae3374218824091af0a340c484e90ab623c2424c2c70cb223dc4798b951df50c06146828b11ae0c0442448d7851a0a2c45e82ff117d234e02b88c584923f42458c4e90c710b2616486c8915b0bf415882a7051a0a2c32e86610cca0e6448488f511d6241448183071cf623143b881a10f1e3fc446b48a1851a0a2c692828d05160c0c18788e290df04c464e471f8d1e0cbc3ac846b0e3e16b2434c3df007207147d346e786a2030436645a38b7e3502252c4170b42377a1d6cc0923ea301a197c03d199a0eca18fc2d9196a0c7a196ccaf10d22c0218fcf3d063d0cae2ba8b36863f3f04196832b05b222c4078878922ca0c7c5808fc1065a0cac19786e7094a0b6445880f11f820cb41958789115a0c7c19788a10b460eb457d45a38b46199448d84eb11a521a657a811315e51e260208098863f3f04197832d06560c7c11a86e790f220dc275886e863f3f0417e832f063e0cac11a878889cb178c69f8538894b1b9c7e0832f065a12942728bd706560c7c17e82290f1321cc43c887710d217a43c487750c152f5e4588fc1065e459419682d917ae317603680f097af129420684e5158122c61c78fc091430cb419784e490d321e443488770bc22f5a44ccc5d0b390eb645088b1075a2262901c041119545962a7916498bb31742c951659f820cb41978f3d09f9367615f8d9c908f45945d344e5908e1392900cc21168a043c5ff507d87be41f239dc6130a1e0d5439d51ff8a1e0d547fd51fd86162f5a8fdc60b1a7e14d28fcc05b015947de5de8ac507ba30da8fac52f0a5a301244ecc150a62310a3b3c7671fe5211e086889d108d47ce5de81191735338e5548a75022a2b22487c411082a1492373c2d9072e243a07fc6e701fe2be2487c40d01e11c7606285150e3922b667180f081ff1b9c5798119160101960dc806501fd227627584e9113920fe032890e89cb211c42084e5107d211e42388a109ce22b28f8c49f07a2125a378c1e50de145de1eb91769b6303ac6d84e8b81d63a2a8b3d0c122cd3c8e075806107ee3c8a7bcc7111f991d4e3a984449ec713240998da49b3301142188d989e4f10dc3a04f199a7a39da6e7c48f1b4605a46e74ed7810e31ac36880a509663c9a70ac03d1c2a38ca6f8c4351ef136ae2648daa8a8f133c2a34dcf9c4a446a6c9c1470d4e029400b8f190d291dde020809c8deb054474146f183c200c21c1c1e304b905f629d84c9091e180c6d18f6300d205f2102d163012107fe0758dcf040a07fc1c181690de90e0e6e780eb21d606c46c9838300f61bc43bb462d8caa0d9429241d5882e3b5a0e7c03700e1001e0ea8007039d17063168df088cf170423345d18b8e17442bd4547874a10cc21244678a8e119a8f7c2b7055208323c2c78519cd1ce608e87389ebf043c7af4ac3807a2b0a8dcc6d123713d7e3c386871ebd449e2a284d5224d3d5e21383fb1ead47b63a984469c2f03ac70b51eb8aea46728f4ce371ba1479e2158fc6a3cb1054749402b844200ac08551e3810201f48f0c05f1c9d3a4e1d18e931bbd467e16b829886f3078c8cf42cb8c020b2c0ed83789bff)) (q (ReplayFast.packedGroup 6 0xe0a4efc337005e277a2fcc5f90af5286e1d18a09846a45e207fc0ff0f3d202e2f9848284ab09540e181c5101527ae302861d1a5127a608b8be693cb054471649df8652087a4eccfc10f6127163db87d9061e1ec24dccecf05c126ce0758d6e80f307bc06b80788cff018433f4621885a11ec7ad40dd8c4203724acc1611a590d264ac83490236047c5804469803a007c245846908360f3a279ce2118b611ac2b48d6d09e526c6021840323c522c62f0861311610d6e1ad81a1073126be00585a892b32e8457a434986922efc4ac8b3086932e8458b40c181820d2436647e384da1f8a4cbcfff0ee11566167860e86c313dc65040fd81fa0d842ac4989868e0dca4bfc4c909fd25ee23d84fc92ef100c67f496b9e8602424b2cd6b081a363205ace3f01691b9e30081df0dcd257630381eb0585256608f8af8928f08fc63249399cce351a48fc0870a063de248dcdc7122b0924732490b86de046c647490980863572483c5590441241630484ae889b106c20a844c91ff386c7ce417d9e4a05f247ec03d1c4523ee1c78e0691ef11ec5ec48f58aaa3fd2479c411083633ba478cf151fb923be78a8e2291db3a2c475c163206123a663586d10022320a323cf370c8e11d431f48e791ba239630484a691c7182430383cc91bf388c6368c828997369426584cd11bb366c7c148d7885a132c2668d9b076a120446b400f844e003a46dc5510992373a46bc41b084635c42c08567004e0f42154c2ad055205fa064c4e70191235616f84ae918f0e8c5b283a516ce104c20c83d90e822da2461d1ef1ad11a4e0fb80370d2523061ee8ce6917f04ac11f852688f30fac23c8f50917b032c8f848ad86b605fa450c3471de522460be8e7308721d0a0ffc4030a8a07fa424c22f0b4e1d443ad8c6b0d22320c0008e22900f08a45d647f784521fd60fb8fd28fe314ac8f647ef87ba35da3f2c3df1e690bd617a82511a391f8e16d81e304191cde39b8f5485e3134c32891dd0a4906ee10d821d03760bc46fa476d9c5605ea37fc43d212511066a284408db7137c794469380963cb43498c828d9315a464546c1846a343a35cc0870da117b616781931de2242a2f3c3651cf11766269851e81a7034c79f455986523a8a225c2091f750ff6235913681c7038c02f805d1c19038e03d807d0406038a180c103137a0a061408291812a101c7b94281939a26d40c4910b036e0a048708922850306240db8103136a17642ea85cb04761b042bd890d0c92438404a828d0516251c2ba8914836f26d4147828d036e08ec2f341b7820617642e589b50af60a44180839b00da0254159828107fa021433c910b07ae062448f85ed1dda15d4104832f0d1e1a1c34885970eb21b442be85850b5611640db83bf0bd6185439386ff07c90ff61808989112226d2180c1030b9626d404a840b041243fa148c9bd020726d4081827384e6020c3b6427380860ffc6ae809508a6082488b41039262040c04a8559052209cc4d94291854e0ad40784273936a1ae40818273056a0ac4180817f0d920ad44da810304e60ac435c830102fe0ff42138095051a0a44295844b0836042c36d8ed50a5e1a1c4d789eb18d6398236dc6db02051b2636486db93aa0ff404a85db056a15346bd847b1ece12a2364ced50d1a1cb4364846b1ee11b2608e828d052241d427784b30976042c4f5430187fa109c180433b886a357a180c435012a357a139c427012a1b22081c9b502060a3c1468273136a1ae401d81030602062436d833b011e1a1c344871104a636a483087e31eb235f44ae47e3810a025452787d120e50cee49c8da922f6277a180c6b901160a3c1468953006a094c10c8223011e0cec34386db06022792221c28d052213547b2430184a636a48308a3f1eb2296a081c9b50eda0c0435c803b020624fc22187e3071608e488c47e3812a17542e5864923822352221c08d0d1e1d64045812708864712081c28d0522043408181451262265c6f38eec860326d43b686b9139a0c043f189b1022e27523f1ceed046a45fa180c9b50d7200ec046868706021f8c3f887e50116110c3f78f828fcb26ac4f487870fca297a3f8c9b50d7227ec82689308fdf15a410247e59d622752180c38b051a0a2c3f2863106011f9635c803b227d1f8e2ea84db0b96192404a91d48f2704d46d2476d831227323abc5431a011b6e0ae8dbd051a0a4489646c987f632022acc55907f6114a35ccdc912c902562dd86b90b7a28240c48095044608d41198977175a04c41c791188d7308a404a461b8262149a2f6c2351311179e7db8e58888708d4119897a867711244fe43398eda343a180c2390675077626f91d0812b16f404a40978bda330204ac5bb139a077415982a70b1e08340c4833908860c046c289b5012a025a180c281060225dc4af897f09c3002c8234301850226d48d5868f0d0e1d6436287630b520c2c180433985660ac48d3871b04ba105c76e400b8ea21c24879875b0d8e31ac1248781190602a41348fe30696002c2898fef0c321e4a185d0f318d609243c08c83015209a47f186130696002c2898fef0f250c06823899e8543412434a85691cd907764e689b5054206241808f45127e0c2c0868133137226c44b28339123a081434485690e2211141eb81f71262077482389bc8617062415089b506023d140c489b90672) (ReplayFast.packedGroup 6 0x32b42ee87a30fba18243e1871d0fad00b60e180230c761904322802c805f008c0e1841f08261e7c27d85f30c8a18ec01487b1061a00b614d83108053070c011863b0c8219141d483a70516177415782988047070c01184130192027404d833704de107c01783a70052106401683a50f6e3fac3e987d70cb217f407f87b105a20a0c73d862301fa083c3b883610f4614943d78ca70f7e038406087c30f32127c3a240ff81921f4c0e184130046026c04e86590fba09bc3db83370fae00bc01680291fd617d477b82970c921e643df861103b20b4a064c0c9005e00b401180291fd609bc12f81c301fe1ec414585f513d6369a07fc26f0f6e1f5c16781c31cf61df433d8c590dd21e8c3d980fd0f3e064c186837681931f4c08480c90386196407f82550b160b6c13781c3083e0e9c014841905a203f40d8852505aa22f43eb87dd0f461efc18187c285a300bc0118029005a0b447f542db83860cd48cf425585b6070c08480c904de108401782551dee06c407e821e84ab0b6c0e183a90746429c12a4303859e1c7216dc1c301920cdc12041d986961dc43c781d90c9d042606481c3028610844ef40c984de070c1d180c905b606cc08486430be20d243f085751745042613780c905b606cc18181c3083e10644f587c90f3e1f7408481d91a0e2812084c3a9074e33f408485dc8607025487c89fc81ff09bc3db40c9819203fc14dc0950fa503fe017802d004600a47f580ff04de1edc3cf82fd038627ac3ee87d7069617b418187be81ff190c0e140c984de070c20f802f004600a401680ff01e641bc70587b70f3e3fac0c9829b0f620b1c18683110bbe17cc06487be862300bc016802300523fac0e1841f07520e9c20c89eb0bba1f7468381d917810a6e017802d004600a47f581c3083e0ea41d38419053617d43df89eb0bba139c3ee8d0703b22982181c3a3074e120a084c41f005a188c31d81090a190b463ee87b103b21ecc3b382d085ab17cc14b42d19cf61f5a14bc3a3074e13dc241426f838619843e941d9862e0e620e1c26f0f5207643e987d9052e1ebc0e187b704c61eb410787d70bc20d1a0e1c7d70fb2178413787a905a218343b8878f0fa62f640178023005200b432e86650fba3fac8ff87a3062e3fcc3d9820f0f5a070c18c82fd062a1e7c1ad82d50f61070e30985e105a218343b9870b0386318445887b10f7e1da43cf4297805e008c014802d04c21edc32e86650fba3fac3eb835305a2178430687710f1e47fc7fd83170f4507f626f870483b31f4c2dd87d904de1ea43e9802f004600a401687d705a2183c3b887790ee61df43c786bb0e1619ec0ec81fd06063fac188865d0fba47fc3d182970f663fcc18bc5050a160d7c3e142978fb21f4c32e87dd17b20a5c5d688b106410a5e13783a305fa0a5c28783170ba20bea14bc2d5052d0c46017802d004600a47f5826f0f521f5c16887d917b21edc3358c590f4628fc3d98325138a0c441b987ac864b2eb41bb898903261ebc3cf820f064a1eb40e187b086e7104c011862906460bec04d824086071f643e98bd90746199432d87b70fba0d2c1b989c506220c0c1bc87ad0f661f2c6408c6d041e1ebc2d78a18862f1f643d883170f3d143e3d487b1038e1f2a1ccc50f0f450de61d483a30bf10d1e1a387b684df09bc3e9435f874e0e94068849686430c843cf434f83c6413a16dc02f004600a401687b71fd606543cc426f84de0b6c32e87dc85b709bc1a783570b162f6416d83830f9a16bc3d742db8fb209bc1a7835705b616ec04a8bd90826008c0148419016202bc00981e306f2083c04e835f073237ec0ae85cd1aa90d7e332841f0832197428f8413071e286c19082ef0ff61ffc3ef84ff0a1613a4900434f84de0b6c2c7858b012a199432e87dd069e2084411881f101e206c2f187710f1e16bc7f98ff11012142c3f4837910290d3e2c7826f05b6199432e87dd0c26162c04a802f004600a401687cd0fae1f2c3d98feb069e178c3b8878f0b5e193c8ff87af0a161e8c1bc87c284df2f6420980230b7609bc04e87ad08420e8c0178a090026389a137c02908321edc13780b1041e1f6440e834685cf185c1a2830305cd0d1e3eb87b3059e18341a28303132d09be3db858f0b22162c5ec802f004600a40168c650fb21f343dd87d70f962074167860d0ee21d1c36b826f0f5e077c1a385af0abe1f7412483c10cb61f0c7f5851d0f46063477988c705fa0c3c4ec81b084df078c137825d06be1f7462b87b298cb164463287ba990315d46124c658b1e2f646328c6d0f9531963db858b0f9a2f641e087d90fae1f0c40e82cf18ca147430691ef0f461df41c1867b0f5e16bc62c87dd0cb61f22636c3a3074a15d4611451d874e0e9406884970a861472632c6090b16025401183a7005210647ef8203117a393c24e86550cd5315e1818d1a83b30ea41d281d903b61ebc62b87cc97b316f43e9481d87520e8c2ef85e90bc215ec40e4a3f868a0c0c1b948f5826a23d2032c25900c924262188f528ed714ec3b543ff87fe24224a2c1b7128909be1378a3e97af082c6434bbf882e39da5d0d14d1ac92e5630391a48893060c22447f3a352426a3f6c39d0e091fae49f8d9e84ab09543f987ed03961faa52fc15517211b9e1ef8ad681830b3406086e703b21f342c587a894b717ec2414a3f86ce))) (q (q (ReplayFast.packedGroup 6 0x1b54392848708ba474228ec88b17d514461818e9716a90c0e1818a988a1f1c4466a82291d42169a181c3dd06061a0c8a5430386062ed2285cf130e221bb481444fb803e3ab227bc3d91e2600fc82a431f911e0c7c44044eb98d645521e2c46b1b990ea6250849b11450d362e1834c85e7230475f830284ef0c0c549424d823e044c55041dd81123aca0dec569109101d603a8ba482b310f402d81890416080c72480ae81ef0bcc8ee4075875201d407b81dd1dda08d434787590412169c2b4916a81ef0ea403a81bd03ba25d4104818901ee09444d840f7837a0ea403a81dd19962c744ba84050412010c1ce818901ee45ac2de91c70ad215e45d09167037200c45c880bd23be366a07bc22301ee082413b40c580ae021c1ce844508263bbc8c687110e1e09343f68c6b0dee12dc74783c5018a056203ac075075206f4534808500760f547768235156e1a1c8448cf9085a11ec8e8852b1b11139e6f284f88047008c49c40d38046034a241c0230de11096011861e8833008c7334351804610920eec1dd00ea0ea41a88a8d1996301c1eac085007608d47768cf90d0e1a248dd91d083bb01d41d48351151a332c117803b175202144778e2319f2077434343b39fca090c14943a986a23df45d143739f56169a1a8c1bd15e909be6bf8e5083a3082424141bd84de06f403a84311cb22a320dec26f03a2332c03a8ab3037a29f402b81d104de3b944418aac83a32e94137843106a2360c09b81d1076509be1378dc904de325411e8b9f06e60d42137c35104de0ea41ea8ba485eb05c417a43d5810e0f5420c823f0f1204ac5c884bb0fda1a5463782092291106602083d50312428c4fb8c0b0c6e082411d9027027a10641eb848398ee01f40408f8f23c11066222871119aa08cc2d44413a32211121ead0a3182909be1a883d504de2e7a1eac35106e610621bcd0150ea10d4603a8a8c861f3f2c79d863b197a13ea0e8c1bd06a20ea4116885b13e22fac12488d30016169c34d81ef0ad21d8c2d9857d218d006600c8eb503a109be18783790906021c13783d5082623a21eac9f90e1e11141eb83d518b509be137830f0906131e25d8398890706f45b3826f073a10bc38d85690452459a1bcc30f06f2108468f8c11010e43b45c844218732104e25d826e8733021c1cc4379837a2d9c5b2839d20da0de4387430f837a27fc5b5830f085e104a20ccc030767428c600437387660ea41b989f9181a0e8c60d4373875210bc0de8373083208b4217871b0ad2107c34a8bea883f335463f4419885e27b4209c71b07ab15a41e3c22905310ece0de830f07660f1c4fc83a318190f1e0de83b306a222344f883a287672d9c5b18b651d3e41b2187c30f18350ea60de8b48874f08b431b84f2874b1e1c38743a3a19208b4005439981922faa0f8c22d03e10dce4ff8b6b181e08b438d856905310d7e2e0821e86a32d8c4468c0a861f30544468b6a837b3a5c0de4007861e001a0f8c637080613ca0dec1bd03e2332c0f88c95047a06f4022835106be39c464a823d193a04341118045031210141b9863709e612d45028e4c86e727bc726435f94020d6e0c48e4c86a304f464e41bd83e201d45568ab3037a395c55b41f1887e004c5d141c58ad236620dec023085e0e744a18189037a11147ce83d71572316c710843d1cce37720dec7110e1e335486090c91722347c55740f7846a08cc58b407580ea2e941ee89fb15e901d601b8ba500a20f741ce81bd09b60d7c03a90d7088a465480e8fa514321c443878713037e07c40fc860118d61bdc3418f0f00e6030c0e280871dde3a3c3f683230ce6093422e80f70a22185426341c59cae2d9203ac3dd044608cc7438445038a232c022807516c9071672b8c0a837b00dc1ad8ba506be06f480e8569143215f42ca8fa4837b00dc02883dd073a08cc2228fa514321c44387871303e207e40e281bd0c02335463586f70d061694787807301860d441bc80871dde3a3c3f6801b0646093422e80f70a2218541b984c686f32dac860826e86a3303c4f6837316c50a9658f8b1c80eb021c01b805107ba0e74387871318d61bdc191868318de3a3c7bf8f0f00ea077c1a880c50c0207e415287230da21174288848686e7021c01b83dd073a1c443878c6b0dee31bc7478f0f1f4a092c12680c503f21c148008675097647221afce9706b505661af815886c337a45c8435f8d5a1c84243435b973e406c5d2435398d62faa1a3c4b1062e12ba199c36317490c962d9908f04cd0c8e14382890ce50b5e2fd82d705390c861998ea68633332c5c243178bee352a18ac21d06230be46ef430d80720eca183cc2900262dda002c0570d4e001471741ed9d8e1bd20f4c885108a0c1c4404031804607a40f6803086070f7463e42ff810a1b6c368410f85fe043c66842ff99be2e4216dc0671dfe10ec1218be107a90b56177812720ce0882169c2210646086a168c233100d0b1e09b8cee853713ac0cb42998016169a14bc6891fc909be68f8b9084ab40b417441d9823a27920e1c3dd152504267838ebd078d03fe3c08ac081fb08cc86b40e1844647b2064c7ed0d290306124803d1c3d00be5e08bbd227a30ea016cd6b0b3900a68628e908047070c011865f0fa5008e13787b70046070c01784f70f7e0ea41d386410c7600a43d882c7005a0bfc3d9828d01fa) (ReplayFast.packedGroup 6 0x82429d85bd22720b1c7528667239615a4596864b0afa08cc2d8908b0b4d0ece851818915f60ecc2958531078310b423d8ccb08023e0c1db88e50ad215dc2bc801f1ae213e431885a50eb21c5c6be8a771c6218ec46e43b3887e3e0c2b491ed04522bdc1b18ae085e710f41d94293887a082c1018e49052614846ab42c7881a082488042898446232c16841c98e36101403b8e20837f00ac8518e5700ea0b1c22e84311526396426d8baf0037015c043839d045209245f5851d118a46d47d88695039215b42b981bf0bfe33543f6801b0b521864144845e858f01d41638e57073a062454989c1169e3e7c2068b970dfe2c845e442c7887e406c16383631cae2d3a163ce57175d0a6e11e920283bf10c4163414d83ee3dba091c4c9087a0d42040c2c1057605dc87540658466107a015c12300ea077c032818905e600ac03a814d00ae364c299839d03121004040891f088e29dc58989950e22010c2528cd5053617d45e0408180ea053402b8d930a66021c0c484470e221c3c66a87ed18d617d42598e8f18de051412183c101020ff44be8d0b0472456a1fec20900861004252829b028634b408282f9017a366c89c4081808606244b78b09094a08e479c821d004e06e417580808783299c4938a6d04723e42015c14d1f9a1c443878c6b1d1e31bc0a2824319aa015c6c98087200a1fb44bc8b0714d617b4259804305de129401542f38a16015c6c98533073a0bcc802891f088e2c8c59c87110e1e135466a8c6b0bea3a3c6378b2d028a090c1adc23905de3e8a091c06502462b8214dc2ef047231dc10f41238536019409180ef15ed048e14d835b00ca0f044b38122878301d40ef829b06b6019429984470e223354395839d216610144b68969045216a42d386330c6a15a42b68f9b08d60cb409d8df309de2c4c25b85430e4e23443b985e286b7077c032807506b6142c574435b80ca10fc14d887f15f50a6e0328ae100ea077c032829a85e7142c585429b887e0d8c57b82f314c9077e0328b008247010c1ad410980b6042206acdbb1c9e35ac24880bb01a904260c4815902de421c14940818312393c6dd8ed91ad5019603a81df00ca0424040842f0a661c6c2b481231cb2347c13fc2d123d9048e09191bd200a2e4a0cbc72d0e2a111a040c10900ca077c03a85330102065c13f842f1cb22d2a13fceab1a3e2d320cbc4051c4211ac29984470e221cac85e8b46821301d403281df032e0a6c084827f1a3e462c0cb8533175a284c0208e590476105c223870f18d60f0463783d70486392a13fc075032e015c6c9853317ba08241fe827f17cd0ff603a80571b26010411f809d082e08244ee818906fa0f041eb91e28537401403a4197832e142c14d83fd08de2dbc1d48b791f1a1cbc3ac85f488df142c0778a0700820d6a1fec29b0a1614cc1fe8b6f041211bc13fc2330c6e08ec43c88710cc6197c13f43fd81de39c4614429b8a160a6c285839d21662d6a14dc39d01de42cc5ee41979d5608a442d819708de0ff429984470e321ac43888cd50e1e010402d84b50a6616a48e887cf0f8a3f7c32d849d01ae12843ed87c10f7a145414d446f817239c41fecd1f16f1065e42d8533088e1c3c1ce90c1172d01e6020805b1a6a3454121814504ce01e40cb41238a661e148bb81231cd242f21d4c23f02561e22084cfcd0e1e31ac7d986f700ae47640438533073a0f6427b803f021241a478b856f0646180423784b91f6902062028e21085e1c6c020805b1a6601ec2c483a880cb077c03a8065010210bc72c8bb5085e1c6c2b48229236902e668f8bc0810302e40208189214628cc61382091cb208ec20b83c107ae31dc03e80810436017c1288e4e8783082402b81891dde090c10e821b04ea0d5c01381b91b7502e642d8a2d146208a402b8087073a2fac005851d0532231434a87050b5230e42b68573039206fc30a8d1f003602e45f84385870a407a032c1df00ea0194217871b080a38845aa80778082016c1e04065808206248518a33170603bc02d8c270452019403b823d18720ff4222906b07ae311c21e8e8887fb1c5c3628f6f03de434203bc05b00821ddc43a84111fbe345469a8e8900ee179c2c6885505b2266a1e0cd3300f616242c7849b1166225c1e088a483bf01d485184870a6614440a681df07fa13d480284470e2233546e485ec89eb04ac64e43fd80ae364c2998189200a111c388870f19aa31ac63782430bea2a7c11d893b154207e6022842f0802377c71085a10375077e03a80571b2614cc55184470e22347c66a85f51589061631b84f507fa16920a6c8c10e1e31ac63786f71efe077c30083dd1e1e1c4c34187110e563b0c0a6814f00ae476c0438533073a00dc7968e29064607e40c28e3c8a2301d4243853321460e742888a932166111c3888cd50b8217c453f8a7b117e2a042fac2331ab117c666a843f06c62a7c68f85ed85a235645d645c180ea16be299850f8a1e111a2caca7b1a3e2a022c8d18521791446299839d087e0f7446087110e560bcc2c8859506c6104c5a38401117e38842888b4c8b2b011421783dd05e60e742098b9308020ee42b48d1f05a240722c8cbaf1d2e2d3a288c46b09e9121e03a8511153211761ee844507ba015c8ed8037010e0e74387871318d61bdc191868318de3ecc7c98f7f1e1e3cb430081df03f2)) (q (ReplayFast.packedGroup 6 0x43fc2be85f71b860f22084cad30412454c2d340df80b20efc03a803113f600ec047868f0eb201dc21f83d701be11241d940df84120dca02cc03113f60f5c02c842d04be0c040f2405987ba020c549403180b2037c7be803080b301dc02c901b14ca00c402c83bf003600fc1ec88bb1e19016601883d9081d00c603b83bf006201640ac801b021229ac200803700a20f74222870f0e261bdc341884d1e1d042603b81f5165225e44da839d04f22b9c043820b165615140758279080a010c084420b8a0641920fac077199629ac03b8979136a3e0c2b485790aee40746b8879305a105660ac803107aa2ed20acc15900b200c47c18569046a407454741758ad247b20accccb00b32ebc018c3c1006205d414984db1fba1a2438884470a56089c01d907b07ae1a1c6358beb010a0e741df86d109660b4c105807517922d3c21e8d0702b2089c7ee868f0eb216a431885a70ae615a41ce8687010a1b4430a84b30ec643cc3448711088e14ac37b86df0d8a431c2be85b30b62091c122864b0c9e147c33587910f2a12141b5870b079209ac31c805903ea0c6c36a420b8a5603ac5a789051c3228dc18c8e8b03de082c1018c9119d209da169c3c1044e3f7434787590b4e15cc2b685a9073a1a1c04286d10c2a1d8c87980310526136c01d907b00ee42d425e83c3064619f43c1877105fa178c120887685270f545e34277848647e20bac3c11fba00c4345868304ed05ce07680e51acd00c61e080311fba089c8bf4031806215ba084cdeb1db211fc08483870caa05a4337866b121e32fc38d8ddf0b1e134c31e82f709f6451a084c043094a03ac4b28d6b05560e54170897704ba0a7c01382d28063089c01d907b07ae3f7434787590b4e15a47cd839d0d0e021436884b307aa010c3448711088e14ac6358beb077e11dc2c68075031241ac5ea8b5513ae042414982f300b605d40b98dbb218e02fc018458d99862d522b7c7ef07aa2a6222ec63111f5107e299811d20c50f0622e841f077e006c66583c089cf355c8fc43c1a03608a403b839d12463e0c2a890130ad2299c2d38751160a0f0220fc41f08bb01dc57d441f883e0efc00d807720361172237c25b02ca47e222ec27914c9107e03b8b0100ee2b84114839d010e015c641869518d6335438785a903fa111a178c2f11be9079623d83b700663e0c2bb85790ad215444728d711a32043404682350d1e1d640f243038a5a2a620f8c64511f5079623d842d0aa2070e4728d7109cd037e03b8af6818b090443a4077818a01dc04583bf0266006a062c0c51b2a01da062c077077e022c0628d850035031606283d907ba2a4c1eb900700ed031603b846f077e022c00d818308ba01dc26d830301be3a1c5d7407780ee070c06283d9077e0f5c045801b07ba2b445178a33136601740758e8b03ca010424841c3877e03141eb808b003601dc02281c313aa275c07180eb05720adc24341c3818a01dc1ee8a9880ef022c1df80c5003601dc6e48083038501de0f8807701160efc062801b07b20f5c0e18041198603ac4d98e8b133e268420f4491890e038a20fc49101c507c603b808b077e031400d83d907ba0f5c0f88041083e251450389b31d16038c075849183ca0174243cdeb1a4637140b4908c883f07c404583bf003608a420f8e8a83e301dc06281c387b2070a0dfc4b50a5a350c7ce4077890e022c1df80c5003606fc1eb839d00ee3254111885118b615a413c916716b101de04583bf018a006c1eb8c5b1c4210bc6c18131021a214403b8b47097607c2243c0c501160efc00d81bf192a088c42883d718b615a41ce848722ce2e4a243c3d718b615a48da445f89760e9a0dfc0c507ae022c1df801b07ba06fc2438a8f10de117a243cd2114f106fe062808b077e006c1ee886f151e06fc06283d707ba117e5458a91097604641d341bf818a0f5c1ee808b077e006c62d81250a4e088c2b491b5151d031622e80c501160efc00d8e87037e34845a7445d81160efc00d81bf024a3272062c08b077e006c06281bf024a32747438bc683930be44ac41bf877e11740df8d91039106fe0df8487172506fe0df818308bd06fe1df8075092207240998487086210fc6c78b4b193e06fa248c1c9077e01d409984311b1e015c0e483bf00ea04cc2438431073a428c2228baf1d521c442938bb719aa088c6758cdc890f0efc22e81c91cae07246c2818309b6121c06fc4450e261a0c06f8276890f07246c2825f0607121c54941c981160efc00d8491060610bc0e4856f1cb22ed22b7c9d3192a088c217871b04f215a414c8b54860712446e481c9060512467438bc7039312446e481c88a433a5c54044919d0e12445cb45159d9e3dda288c23d0eed142e29980748393142c7438511073a104c5cb8b47085e07220f8c1f1169914461ce851108262e4a288c39d203613da1d2c3a51dcd142e02b839d08263bbc1248b9289ef104c545449d810629e2248c39d0825121e42d8a8e83f70e3c5e040df807201446be8fa51e1a415c387871303f617bc37b86831e1e037c7a6446f9b0a117e1df845d8116006a062c1830189107e0f788d287fb10f48b943b387b20f7454142c7881a478a0dfc013175d00ae2e4847d1ec1006e0df802b00ea428c1d9845d0312015c8ec801b199629dc29d83c08037015c8ec84db003629bc5918b39081a) (ReplayFast.packedGroup 6 0x12c124891b10fa3ec42be864b238e09b470042258b2e0fac23182248b2f0fac7ae89db1392160c249859713261a7a2cbc3eb13b615f4033843b0b2d199667e8e068b2f3f74347876306e616ca0fecbd302ea13840fe845d03fa0fe4112846313220c2c59c4463a07207bc124822f109215a42cb857d0b661d7c3b286890d3a314222ec3f900263bfc3b789c9146e096c12c903683fb1d7402182250a3e07bc04382290492117481c88c504ce26445a280110d7e07f44d7445d845223c4223899105071c5c332870e844b2e3c578822f007633dc67c845d178105ee59c801315e105d65db8bd302ea118c0bd82831cae08a443a8675049221f41078909110a2f04142830b044919d65c2828790f62a22141ce570cea2d5c5e481d38aea00fc185904705060a1c0e94675844608b49018bc089c318ec5e9417582ea2eaa185c22909c105d65e9846302ea0c2a331c2490b650c2e114830b0a66297462384e1171d0c2e114844723da1c4438b870f0aea33543628763170a28d418585a882eb2f4c0bd84630cc60fac62d856902ea280c1e38b6c82eb0fac62d82290ad205d42998a5d05322e3a331c075003631345c58eab178246cc68f8bf888c705ec00984631cae2f22231c01302f62f4c2318c47182e14cc11484471d561c445e080b9047a2fcc40281dc8b5f0104740446397a605ec0c485af062f10bc21d83eb1c42316c03383d10b023d7418b849b0af2109621284990cce189423183508b5f006c03a85af1899198611491ec82f705ec5db41db8e364484807417b97a606240bd81db063e18ec330863987ea225c31c822f0cc60f7c7a5895b15121a3c3438665935e1b143b1830a8cc708bc51a8b8515a626bc3278cc08cc30d1432ec54f04820b0c19888f28c9f1a3c3b186c50d0e28d41858b848c77006c5e743318c8a0cc4338431f80262f22165c5690595076e0bd8bd3063e1f440ed463996720f7c53b4381982e0f7c55c41db8452076c1c08b39132213821c0cfdd11e21a3c343875905fe47ac62342c387ea238c33f8fad0916160c2c08cfd0ce20e041c482c2863f004c60b8b39206a311a0bdcbd3031205ec216801b19960c7c1f583558a9e3e0c23d8e5f0aee15e406188e508d217721a2c22910e90c7e59f8ad9045e45fc66042cf9a723c120bdcbd3059e1f440bd822903b60c7c47887f514ed0c7e18f8b1f16890c7e7ee868f0d0e1d6463582ff1b8e2b7a0edcb8f16da40cc578417b97a6006c0c481db07d610ec0338f5d13b63bfc3b78e2b0b0603440bd905d01e622d4162822910ea090410782fd07122214447834505ca40b430741db83b601d2167cbd306aa0efc202806d0756225c6f680e707c622d4381877b0c1e39ec167831e86ab01d400d81db989a40d459f4053845e0924424903919061e045f58e831fc616cc0ed8f9500a60d5436746299d06189e34e85e68c3f00e41ef90568c33006c611461791da1dba309c3df19b1089656982250fe918466f38d0e8bfb12c48818c548b1b049c8ae4107824e041a130c861111e098443e4309910a22dc1848880891312242c645fb84be0b42087c08b021d17be1fa85ee8b9b174c2e6458d887a1632266c4390ead030e26680c28b93039c76c43178c120c5a1afc42306bd0d3e15985c884db09b41a745f9810e23a20ddcedd037517de1fa88da8be308ac48545ef9e4a22422f2c5e523f517362e691de8bdb0fac46b45e7810e1c322e4c2bd1b39170657e81171731168662486e7187d16360b38dbe8adf01d460c4387870e0e540758d8c88c7181431385dd08ca118c25640d381a6125a28fc06107ee32ca27dc29313522da2276c4ed170a305c0a38bf289db0a4c5b2814b16b50b0e03083c907ee0b0a24ec039007a2992207c8e305850eb61d6853121a50b0e71a8e8d05850f566a68bbc8793182483c43c38a622ada1e0cd1f17d9071e41c8843038e20d21d9c53321590dce12180b0869704845dd432383de01c218dc04b03b10c663b680ae85ef0f5c77342f3949646cc4f042e1985a46cc5ef42d3985a1e145ef42cb83de414a149c15114bd09f63188e0684ef35ac6dd41f599e23b4c5c841e58d0e14ac76b41879522048454c40318a9e00c2084c237045e2eb2081c22f12d5030e31d8e4080ef153c45440598a5a13b2028c4bb21cd00c6322897a803701dc01b805107ba0efc02c801b030600c412f839d088a28647d287170e1e1c4c0f787630dee1a0c7878073018616f41cb87cf04fa223c191824305960d2c2da407780620efc02c801b00ee020c53240599efa016206fc4b52371016608482350062037c02c810307aa00ec047868718d6455471781831d1e051463782430d121c4403b81e515522b7c26a85bd088e061c422835b028507962de82090076023c34787592032414a081c03100b20f541df807501062a6206fc10901be00c402c843f0206060c1b1805907aa2d52081c3bf020601d20c8c3971c09040e041825f02060e7424e839107aa021456f8eed0d0e1a243688b050e222aa4223815d0a1205662de885281bf016401880df030610fc1b183d51705037e02c8031077e01d404180df02130f744fd40df87aa2b4202cc23500b23e0c2b4919a80b301641df80750062037c4fd83d70076023c3438c6b00ae45540c886f70d1e1d64084853b152608242de90532396))))) (q (q (q (ReplayFast.packedGroup 6 0xef61de8b3714de08a40fb8f9d0e2e1b146fe43bd80ce10ec478852d15a20c6e0fb837319210bb63e782c98736082a0f0c00702ea07840098c4b15da46845a041e198862cd47ee81e10d0d0b161f685f8842b15f4242821483c3021416441db8bf21a1a062c3eb05d9025e23d842d0a9e030c4734031806a0c6a003c007199603140038031012e05d41628075003607840ed8bcc83c310bc28841dba0d61c4466a801b21922eea062c03103b6001a05fc52d0a6227fc1e38b6a800f00c472b80c50062025c0ba800700362f3403a906b0e2233543958531030a46b400d8bbb08d644f40869160800f05d404b8031018a006c05f84470e221c5c66a86b30d8a078456b822903ee09ac4378c3b0802316c2b480070b590786223871119aa006c86481e104fb21bc56341e1888e1c4466a84b50e2e1b1411481f704d60dac0f0856904fa16b20f0c3bd021a327205fc01b008a10bc2968ad7148e292c20081f71bbe174c2e382ad10c2083415e81e103c6120c2e680be8007000c004820a877b316c1de846b07ae1102062c031008a397c06244e1852605e442943ed8f02144c74140c58062025c0ba80c5192a088c1f48c5b0ad20fb48f64499a27a0434070852687db15a429683ed10c208a40fb895705322a1a212c22d05310fb62b481ef16aa0fb44ab83c687db08a47e940c583ce00c604b80c500620d5600d8afc818b031404b8175006201d429888f0806300c414fc06107da37b414f912109360d5482542a58036332c59e40c582ea025c01880c5054a09e4665801b167a2bac2ad852d096a021c212435588220f3a152c0c5054a111c38b870f0d8a1d8c635827900362d444e189c700a50a960628ccb003614b45e640c58086374c0af4031812e05d4062803100361f3c15280750a6241ac454870f0a9e0b2459e42a58f9e0a94534853120d622a4387854f059229d2152c3e903120a94176c42d06a90a961f487cf054a111c38b870f0ec631ac1769021204a0b2457742ed85922c72152c531054900c604b80c502ea08bc43a824105da0f0c2a7833100610f0e1a388f085db330401a868f11de1b1429581f7009e21841b582ec868f14b41e143219eba438c62f40c5812e05d406283450036156c1a383211679118e25a8817084b20648dc4347803608bc7ee82d70d1e2b5c3ac86c5009e0dac88440c582ea025c062834583e207f2062c3e9018a07f41f4855b071e444c70383170c7a15dc190898d03f637d488343218a5a22a2062c22f1fba1a3c3ac831f071e031218fc55b1c0e362c18bc59d05db47bc70142d78a5a23c2143c67106f619ba0afc0eb0ab60a1c798410782be0bb408342a388763d744ed84990936158c2128346853f403c208804307da3f5c1dd4225896a047429782a283430fac62d8579008a21bc64e829f0341079e0228949062d025e0ba8225012e2a5c2008e5718b615a45e88229096a00660fb80370032079a10ac7070e12290a04bc229012e0fac1df83ab116a225c43a821523020f82164c7d120010ab615680ed122d079e2d391b7214a1d5204bc22903ce025c7c185790aa2136c0c181f104820a7c438887710ce14e469f8e7a812f2f2c0ba822517a22a5c57f84b5010a025a0f3c40103ce0c7c114887504820bf42ce88b505ae0b2444041e7844a100418f85930b3a079c1068585055a0b7c85d431f844a0c7c5e8856902ea12d411487cf0fa246da18fc40108f6153c25384b101962b2c07842c5880a388402191cc858740e45c642878ab6224c021851f040601846658609092609dc6798e07050e377c650841105850a1e329866e844b101403683ab044a0f9c44b422584521c0c3bd8875116a08562f1860f0c1639ec2f088af058a220419088b682030854107810106a105d60ba8bb683f70e3c332417597a608940fd8175068a04cc6c28431063e118c2708287153a0f7c4ad830a850f361414344e187ea154451b8a3b170a2b4c18781f10b022f042cd822d03de3f4a231c01b0b2d0d165e9801b044a0d142318639167e2b6462084dd845e41f2231c4dd07f2118c4c88b3906162bc2231d1eb08c62e1226ec01b167e29345288b8b188208bc7a5845d8d1e1a1c362876318d6014a1a2cbd3003608940ba8013146e2ce451d8c41045e11745698cc10d1e1d64072877f0b0633cc884422583f6136c0ba81830aa211ec454889f0bca22d20fec2410689076e21781da83f7138411281fd02ea2f4c2c481fb171e311c4c28ade83f7006c2cb83f51536137402581fa89bb2e142ad839b07be00e44098ec51232137478640e587ea03942498dc483f709246418fb10d2a192c66a8e01219207ea2cbcad9171626146204589803601044d980eb1e46103402f805d149e294c24844e1844a2f4c0ba8013147628dc00d8c410876019c3b78e2b02c61dfc2ad85831a5d08960fe817517a60894270858907d6316c2b4863b0b2e2d5c6e3869519aa43a42d38bc10446186a31dc95b078e2a222cbca5d078e2e3a2c4c01b09c22b643fb8b8a89c310bc0ed863a844b01144378c9d0802316c2bc829f0c76068621d80671392252477f876f0efe38ac12c8ce9034216244dc41fd97a607f427082250c72089427081fd02ea004c4e48a3716722b4c660868f0eb20fd43bf8f5d0b06124c7948cf304f9089627081fd02ea165c1128af114ee) (q (ReplayFast.packedGroup 6 0x1c01581e102ea02fc0ad844117221304605822d156201d42a780190ad20fd418b88c30b390b5e2a7830e82b7078407281fd00f200ac05f800702ea039c54984cf003602ec21882d720d61c5c362815b029a30da16bc431099e006c05d807502b710ec69e87f281cf039c16b40e5817e07f403c802b000e07840728133003602ec5e1876f1dfe09641fa8e0f07da33a2072c0bf03fa03942aa8645071e19b421888f5026608f43a68c6881cb056c0f0800700f200ac05f81fd003604cc21885fb05ca03941a0c7f516fd0b9600d80e51599056e05f81fd086204cc0f0800700f200ac1de855520a219043188edb099e056c49f847509f60fd41f242bb960a2fb2109c129099e05740ad84e681772724511407983c200ac05f800702ea02ec0fe84311b0a3e7c6c18777021a04dc111801b042614c483587170e321b143588079087630dc1ac8bec842716bc03a41fd83c200ac05f800702ea0d1409788f115f504be2988ba2817702fc05d8d850056001c16b80bb1f3e02fa05ece830a2617e205dc1e1005602fc26d800704520d140c481fd10ea0bf416b80f3099e04bc1098d0305de1a844228885017a02ec0bf82bb06860d941728d2b1a9e1b7431f85df0f1647f445b42d782f213b442942618982055431441e180560b5a0a5ca7d029629ea015c1e1068200ac00980bf02ea098400d83610a9e0fd445488970a620f7c53e4261817e0984003801300560d040f0801b06c204cc218838286c321ec54241e1817e09840ba834106c2004c0f084e086c3001c05f802b04c20d04009813308620d841c1c4e501cb0fd41f684fb23de03940f885550706380c1ca820d11320afc2e88ddb061d13ee1fa859b220245342c08fca89cb0fd41f680e50aaa10c48288fb90c62190488083e5a3de07bc2aa83831c060dac1ca820d11320afc0dc85691a72086c1118f1086c3155400d808707360d8425990ab1d890d8600d8f0308d62a543f28f86868300ac13080bf02ea11046c2839b208e00a43a8846b160a153c1b0426182ea004c015826106820f9427280be89d7012c8ec44e58a9e22a42988075090629a21f2c22f007a023c477907d0d1e1a1c2988a7d0d8a1d8c635893d1282014a1a0c02b0026098405f817507ca0d0457284418a6201da1f2c02b04c205d405f83410a9e22a429883bf92e20c2a1a0c189045e00f484488750a62197403a433180362baa14ec01b152909861a280be83c3004c073402b8882078401580bf04c205d2137c22f08ba023a130c013053a09bc073c4311cfa04b400f809f1da2328c1548261057a08344848d5301cd0a76009839b04520a7427d833106823d7c754804b14e50d065878611154d0cc655a861116350a761148013053a05441988d0304c20334350426182fe22b48f7826086632ef4120836f10d6354c425429d963615d4424402b83c202fc003817500561102130c36504c1039e10782608057004c01580e7025a09be0bc84fb10a5039e2188d82805710342a7822900560efc073826f066221d2137c06d048209bc43b886d10ce39ec8c083e481cf153c0fe864509fa19c4333821508fa0e243a68657053a0d042ea865c805710342a7802b21fe15d4272846b11ca12c425380e70e8a175c2ed857b1ad621cc7a4821489cb15d4748832f0dd62c6c2758b3a863f1bcc74841e1888202fc0f88bbd045a078418f83f5123645c47e943ed854e0acc2e5820d21fd0c7e861868483c32a5c05f8d85002605d40f08aed010e3a74823875118d61c241f641e1817e08a42aa8d8509b607c412089110306224c489846b09ca0cba0b1cdc71d8e111a016cdc508c2202c10a8de3005902fe003817503c20c7c05f851102c63054835870f0e2e1b14114858515a207dc7b78c391a3e08f45f88805100641ca2c2cc15003630fc02081ed1d022e0a0b1c01b187e28cc114858515a207dc7e98b830876019c77f876f10ea21847158259041e1f8c0b1823d1bfe232461c458580363c8c61f45639d5646cc1e0c3c1186d14460ba84b5063e14b43e885108a7312d47ce85f90e1d0bb625a8f9d0d721c3a05fc013063e0bb405f887b12ae0c2c54340bf80260c7c0ba81e101a602fa0f6c1ed20d502fe1148575017e47b2176c31f05da05d2288c7cf2371120e1ef9114863f001c5e28bd1063e11060098b52863f05d425a831f152e0e6c3138dc6863f001c18f8bc481a73c8c069431f97a20c7c00981e102ea3c8c5a984b5174e0d761cd86270de90c7e5e8831f17950cae34a80a8863f05d40098b53096a0e6c18f42158ce20d7433340d38082156c075840d11263cc4891846101a507860f08215000e0cac1de43c380362cca1dec01b17850cae0f08175042a004c1aa822f007a006c7a588ef0d1e1a1c29686c50ec631ac5248a4500a62e2218fc62717d50b5e0038bc4842b001c10a801305ae0c7c195898b078e2bba18fc21503c242540ba42d7a3d6085618f81e102ea001c16b8b37096a3e7438782150bf22ba210acb371f3a1c3c25a852d08760fe433f821513b50b5e0f08175000e0b5c5e3431f83c205d400383bd063e0bb4195861f14e90c7e117803d1e9641f443a907b0d1e0f0c12083d70eb20e3c18f43bd83c2001c0ba83bd08822ba43fb8a6e888305d400381e1045e23c443a852d113a09041c78fdd13e61a3c1eb8759063d) (ReplayFast.packedGroup 6 0x22426082650d8e1c32071c1e108de38641698d85005a025443f8a0901c243641a5907b0036023c1eb80bb18821a1c071801f1b02039415d82410f550d2e43f8bc483c30784169834b1b0a2bea1a5c2d3069607841b4436586ca19fa1b4cd8514122d3c00d8d8500da4364047907b0d1e0f8c3b186fd0e8e212481c8f950cc50d967d684610b16160c3358e7f08fa32fc28f874d06d2008412e8d4e86970b4c6c281e1144a28a459a8b8105cb11747ee40e58aa203ac0168095026a385c0d9837f01c90b4e17282d28687006c61f42d3868600b404a80e106960ef41694361803631021a5c01306870d0c5e382d306860d2c574801b166614e473f8b3886970b4c1a1801b178608bc73f90d9011e4224347852d0eb2193c79441fb9c461a1c635868f0ec61b1452281fa868747ac570896306150cbe00d8313938e270c13742cb85962e22187c22d045e2cba176c65f1f850b960168095040726cc02e8e8b040610340758f230082156c482849085a707845e242cb844e27cc1eb80dc84570f648219028842715d403c40e581d62f5c745402d8456001c2a5802d04263274086886f10a2361470c80eb0806241407281b7133226ac22f899c8457001c01682130a96325411180eb080636c46ea890503de012407288c5036d084e109802c81bb09247ee8c910d0e07bc635807f0092320a016c02d01ba001c0edc01b1cfe2ec2016c0dd005a001c0ed82291cfe006c70c82a515d6260c00589af219218c447d8b2e83b7037401681db000d07ee524805283b7006c70c8e7f16a2332c73f801b179a33dc73f822f00362eec0fd85c11732024425d81da805b001c73f80dd1c32006c0168b33130607c61858aea805b037400d80071cfe2f0c003822b03e200b2115c22f007a0374003822b0a0a060c47785350e7a1dd4449846b065e178c12089128457001c26d802d8a8a03ac20689050bfa172c2a280eb081a224c2e4802c81bb001c06e854b01d6100c48289cd01c9037606e8213800e03ac2a58d850082103444985c9120a17f42e585f3081a381c10a8d6b070d07ee2a5816101d606b20f3c64b1f6105d63438c6b0d1e1d8c3628a3d1482014a06ecbb302ea03745a08ccb03c22cd206ec175000e386406e81e703e22e320f3c849059640e206ec0071c3239fc5de854501d614140c180dd171a332c5c081e1912606ae235802881bb08ac06e810d01221a3c34386c50ec631ac8798beb147a014a06ec06d01ba06ac5f58bca8357092411586950d3633543628f29062609a20bacbb3000e39fc70c81752222065e5cd8bcb098e2d4a06ec8cf01ba22e20bacbbd000e39fc70c8175177a04841158115012105d65768b3b2362432208ac68f0eb2432206ec0dd0a6d03a625d84b517f103864e48616817f02fc61c811517e102fe09089e880ef0d2c83140598252057410980e90355001e02c80bf00ee001c0f0801b03ce2ec202cc0bf00ee0164003817501c22ecc00d80451cbe332c8038b7100ea3cbc80640e1800e2ed403b80bf02ea001c02c81e1032e0fa462d8569075a038464a419780362dc403a80d3175a347c1698bdf07ae364c710800d0789032626091b880ef001c5d78175000e01640648bb3173e14c4009819700ee14c45ba83431581065e0098175000e02fc02c80c917662e7c5da8b4b0a9e14c40a88f9f02f22362064c059000e05d40648bb3032e004c600852d1f9a1c5c38787630e0e0fd43bf8d970641065e0ba8007017e01645d98197175a07ec1728b6f23b2004417642e587360adc8598d1f16b10ade1cd82ec83f714b425a8c0116c206fe1cd8344832f18dc0cb8b61023e06fa0cbc52d096a065c7c6872b1ef1065e0438c01073646e2069c4b51f1a474c39440c9856e01640038175180a3094615801316e6054404384b501923a3a02cc0bf000e05d40698bb300b2065c0228e5f1769065e00d8e57185901661808bb305ca0fa47108c5b08ee11ac2ad8059175a0e3c88981fa80b314b431b819700b1034e0698007061e2eba1acceff04b20d62187cbb3061e3a1a1acc76f1c1e33a21a2c08723710c3e1ef8a8e85cb07f45d940d381a602fa0fdc57703f502fe0038af705ca05d40f080bf000e0d14187434382a23b22187c1fd061e19142a78343085a11ec1f48e5f1c820074234841b07a20f3c24983cb0ce20e24078434386c230042418aac861f021418083ad061e0fa41a1835900ce3bfc4e4843b0ede3d744ed8e2b048605142428493091615f44ae83890b0233f4334864b0e6a14621acc003158213ac5ba4343980e12d41a1430f861e0fd40018cd3112d0c3e6008c07155a004c01e83df0c260c3c5b0434585ca07840ba80070689000e08e85310006418a1a2c1fd053e0d142a7835906c314c44544359a3d630021a2c3ad176a12d404283438fa246e218bd045088d0c3e4348cda85cb02fc0f88007017e05d40f0855b071e060c17e8bb50a5a22241bb86e50eea156445542b7800e07f600d8bb083c3001c5d9415f8822106c47a415b8c0e0f4a073c30101890396202804301c60adc15c80eb02be121a05fc007175a0904119887480f31c7c7a5402b810e2f6a003c02b017e001c0ba807903fa039465880e703c2056c172906b0e2214c40ef854f0966205c40c870485cb01d409b801b017610c42a786470b021dfa0adc0e500f2))) (q (q (ReplayFast.packedGroup 6 0x2b947e687110a6616f43e787d11152140c2a18af085e7129410f41bb85e6012c7e6870f18d606ec05343118c0e3efa179c97504720bcc223852b163e33242de838d00d20e1481142f38472012c3878c6b014e090c89a42eb847208d42de8874840331ac71b8e3a8377090c11c9134830b049c722410780a20c040c2806b020e2bc4296855b0b7a118a083c30100d606ec4ca85bd032208e412882eb020d06ee043855b0b7a0d9203bc5bd00ed0616180806b006a0e2c2ad91bf0b7a18c48898e0119f20dec3a682230705041e8209175043901de1c5855b237e0644889810680d70fac21c8cc9091e1514471806b06ee05a488d4051830a3a5c02883dd030a10fc1b1839d060201dc0dd8401072208048c68bc1132a094c1798b13223e17d2100c5bd102506ee02883dd030a10fc1b1839d060201dc1c8837f040202248c68995037508064b781ba80a30c040c280771d2e0c0421f844900ea261c1c88b3f0a5a094c1798b0d03762cbc2fa8cf500a106ee1298401071608e45ce827b040e08042c5858f19d2167c6dc8f971bea18ac0dd42f382ba02b40598025003a104420d8311021501de21f808b089201d401a8f9905e6006c1c88bc10a5a01da179c43f0116112403a838b04a608e476641f9815a02cc0128e9a830b0c041c0838700ea3f343888cd50e56006c28581f915d606145bd84f50b222d720fcc38700ea3f343878c6b0e223354395801b0a16012c427830f014a029c0a28243072a10bc022818503f22fa450b823b094a0c520fcc0750036136c11f84f505e607e21cacb0d167e13541ad85f5165d0e1e00d83871b922baa1c3c04b070e372401b84010036136c59783938bea0da43aa4387803621bc57e4383a31e08721c0c035083e09e403a42f78a5a1a1c34487070e220bdc190437f84a608e43b043698d060c8a083c63d020d0c8e8df85bd072e380430e8ca10c9237ac2bc80d7064645aa083c107190a10541b4437788721514664848f1b46007467291e486d3007c6ef43658a5a20641054355891e150c2534353894a10e474942c389aa10e44718e6e84272a4c109830105863a5c1aa835304762e5c1b28bb8857316f415c4365846617d43d5911e86ab3e8411f8131003a008404f8411082e0e2c00d8b4f0096410410d8243049e029c777869b18d60f5c3b1870f0b66111c2be852b07a206cc5118ece86a7049400d823b013e02642088415082e007c00e8021020a086c0a2824317862d3c02580a51dde1a6c1eb876317c20f42161c2131d2e0b0a18cc43b00ce124c247831885870b0c5d1434b8976111c8dc87110e1e0e841cf872b1b6a13c4655863506a50b0e180821305860d2a169c14505a50d4e31985c286970d2c4278b968697006c26d8b7f16b642bc0a282d309d90b0e74b82c2865f3f347ce80751cea305a161c4db0036347c18f804b05863f348ec871119aa17d45098c3702e22f02161c31f0096136c03a8c0b0bea1d443ac8c6b0e2e02942228f9d0b7a05141618380863f2d948c58b78861f12d48e941719ce601a403583f50b7a0b0c2a18c9b02e21e34338421384262bea169c5bd05850b2e1ad842305a90a9609382391f51084e10982a519ee2b1215cc3f51ce6123c15c42a584260a92161c54321d60e141fa848f1b46443c25384d10726202c33842b980d615146e283851d9d0a9601a827919ee107c6054279806a080a132c01b19ee30da109c2130076099420f8ab084cb00ec1014213806a021411a8eed19f21a1c3448711088e137c36882390f55080e11a910483f7051471d41e1887e11220cbd04719ae3a0a075d0c904921d6c3638d5081cb18dc071c575063d016601f8ccb005b00fc071886f00b200b4072835480b300fc071802d10de2bfa016c059005a03940fe4059976600b602c802d01ca03aa0bac1fb171103ae70c801b16a2037601d832e80b300b470c80dd01ca016206ec02d1c322d4c7ee83530d0d01665c381751fb900b601f827901ca038c437802d00362ec402c8b3f167a14e4575402d807e038c4378aff007e00b40728405112611dc1568043012a03ac2ad89051e62125c15c8d8d01c603440f781ad04f22ecc0cb82c280b3006c02180eb08060164478852d01ba2e2a071c0e304f200fa0afc01b1679038e07180e5807e010c01680e50a3d038e01f8ccb01c62eb40fe802d012a30c467b8203164d045621c841881cb162c2c78cfb0822412a071c03f008600b420180e30a3e162c2c78cfb082236b2071c02d007e03940718aff054a006c5978983061e2bac00590c881cb100c62d858f1b61038e01f80e300362eec0758ccb008633dc02c40e3807e332c5de8fdd022a2e3452b8a5508b9016600d82ca807f00fc43f8059175d00fe02c8baf005a025410180e501c600fc02c801b03c2057c59241e181ca00fc2a8813503c1057e20680eb0aa2241409a802d012a37ac1c7864502be0d920f0c23504250396071839b00b247ac5738b29010e006c0728b2481c701645d9403f807e038c02c8af7007a042483d403f87ae03ac6f5803f05a215d42358c9681cb39fc1058b2a81c70164593803d00b20424047868f0eb232042d340e19cfe30a202cc02d012a078407081e11c32038c05182d31b0a00b404a80eb0aa21034745890500b207bc475887f141205ec8fc81b116662c2c121836b073a) (ReplayFast.packedGroup 6 0x154405d8201071604d40b24201840230da0dac01b1b5230fa04bcb37087e025c2248b18812f260404b838b026a15440b2c1af221a05946298b9c812f260459685510fd62c2c1c88b39036a2ccc7ac8751012d06d61cb85bd00ce3db48408e02823701a4101811b05d62bea0afce7302be05f20bbc53b1f79046e57d801b006a05dc5bf8b6516f20fd411b811b1d6e33e483185690c6214ac2de913910ea09c4338417793f60f5c025843f036a302c8fb8177062906d61188035211214ac2de81b510e9080e034827915f5080611b91c283770c442fb41918b7a3802078ce630b61025e11991c480d30024180806903760644100840108f616f404b854f094e12c424680f10556081c5d04201a02611ec2a8842d08020edc129801d0042420463c841b083a368448384f8832310fc0c88035003611241018c1a8323080459e843f06c6263c10284110b7a0e5c8df8e0103221874840801d1bbd081621f83630b7a0e5c8df8e0103220dec7844201887e006c2249129183506ee6d4806880ef3d741eb8eb905b501a6004830100ee01a40ad81c903760cc20f2cf83080207920ddd199037507962bc83b7003e00847188d4f0c4623720ddc01b130e012c2168f83080211ec2b485791ca60edc00f80211c6206ec46e415b80362f32034c0770012056c18080691d6226b421c89fb046a3bb41eb8eb70d1e1a242b487630e22123c6648fbf088e00742be85810a560eec2d88df50c961762034ceb100d1057e01286a080d3056c180843900d627ec1eb88e3091e332400e802700d2057a0bbc04b006a1b0411a868f0d0e42243b18c6b0a5647a20afc4a51d2610540af82f320823ce4196817704860a5c670415f809600d411a83490286343c844879d03c9056e7588b0080ef0024180807702b6057c0e4cf830ad208d475b415f82b60cc4025801b130e2cfc8ec807520262c3475480170e6e0434265415b82be006c5c489fb046a0f5c0e4815a80ef002403b40519a061a84128805080ef0c040628076837718c431185a51a9e390c3a8407796aa06ec1f48077046a072601a8d0f21121a1c2958c6b1932090c0da913480ef2bbc0258b4523b22c741c585bd00ee46fc7008b110c7a3b8c0aa87e71d5106ee1f4815b82b600d42de8235211221d429581b58b7a00d467c8eb70c6215a433882712271056e5778b450096476458e8b31237e18c401b8233064631cc2d440cd8c12056a028c0cd02fd00260048051151d06c62008d9b076906b6830825b02e63dda0a9ccf7040a33e42f486330699047e09281c880a300240fe805100122eba028c00900a2272418083eb13b6047c2178c5b1c4215e42c382a2823f10fc180815309b6405c1d683eb1eba122c4ed85830b0215f421d806713923bfc3b78e2b0632090c82e811f021a0d2400382ef071233f42c5833f067a084414a82d90bba1364317865b112a20ac037885c82a70fac7ae848b202e276c2c185810afa068477f824302a63ff408f415384862724180815d02a62eb42ad81ad19fa06d4767411fa1523e7408f8b2a82a742a47ce81bb1655047e0c58ce0821f0e3c67e833e8137047c08c8b9080a30024028810f192a10bc022809b02a608f426d813c82a701442178c9506020b0c11184db087e0eb46f091ec821f0024028830107d6316c710856908d601ac5db81078a5a1262028c051020e0e5457b803503ea1a2438881b1021e3f345b0410f806a07d434487110d1e1d8c26d810f009638b40a2844707d214ac6e8410780a2041c01a8153083e2d820a9c03502a606c45cf811d03f63fe20d8c41f1811054e2968316820f01445738b15009614cc22391d90e1e0804595405187260c041ca838700a20e54180806b009600d40428183141a283c5f28f9909761aac08b8bad0d0e1a2c716810718d61b44341814502a614ac053838f0f6a06c46388d2680a301441cac52d15ee00d4831811717250e4e180806b072601445bb8cf7175a049c01a83170d8208d43488cf909d2137c3ce85e6872714b425a831715ce021c8dc855b0f8d0e1e0358b7680a30c040358b2a80130144004829c842711245344009842601446d480088707136c8a24381809233221bfc521155e46cc55040099b920022161c3e90586388218ad1d917810a961d984470e221cac5488a9b1f1a2a32004c301054a002418a436580923b5a18ac03b083e2a32004c06b00122a6c0018a8c82970a4c0a54009862a01dc83f8a9b010a14b47ce83650e1e00243684365888e1c443448cf115150a965318301062a0a9453b836514ce46cc1bbc06b14d10d9618a8a63054a29dc1b28a691f9a1c3c6358cc91c760da60248e3685e708e417782f286cb0a948888a76854b021c1058f9d00221c3c8ec8c6b14d238240538a6704860a9218aca6519ee2a42083c0852372002483140518426041c6d48050837700d47cc41079b92014408381bb062a00d41b28f99083e2d8a1b2c051020e06ec18a8035046a1b0467c90890d22137c2de87d10bcd0c56570804b062a2c5c4278fcd23b22c24387820117810c5618a8439091e0c542fa87510b7a150c3e88ed6862b2c7c223871119aa17d20ddc10700a20c040dd80351f3201ac5e0852d1dd506ee57083eb0096136c03581bb178200dc7ce83690e2506ee1f5804b09b600dc1c9410780a2041c18082eb0376)) (q (ReplayFast.packedGroup 6 0x5fc00d8013073600f40d48249020906a65429127150e2a2429688ee830304640bf801b03022b5c5388fcf1549060608c843f04be004c0bf81810492021c1cd849d035229d45338413097623fc1eb86d3226229da0d4c2490736041671188ef0d1e1a1c3ac86c50ec631ac17f810512ae014a0c0ca63150e3f3c53d417f887e05e612f801307be00e44c284450e221a247118ae082e33a5c13c4159955e2f040f68a80820b17fc30085b681bf00ac13c8105026a037a09fc24318e904d6322838d0b7a153c10a8e0281bf041404d827900d2002406f8a7514ee0ecc25a8135037e298a09ac43f0425037e0048069013604141cd803d01be04d41268adf068e450c8314135956e2ae41d984b5027d037e21f800900d209e404d8105089202141cd8ab715720ecc06f4105805609e4082811b8a764392082c09b005609e40348009020a0a8c21f83d71e4a3efc2be86030092009c247843902b2127471d814502e204d40528239023505c61c18f0b1c5a1a247bc8a7c82b310fc0ac8a69026a364c5334159873600f40fa8687083e43045c84105953203c624e8a651d762a32068c16f0edd026e015827900d20024180809b023208fc7d08131013e03c468f8131047e2a541158e9701a103c620b8021071615140d981af1a1205a470e8ece81a30e2c29581b3035e3d3c89a409b805609e400483010232347c7d0801d047e04c404f84111d0e0f5c1e783d107920e2c3018e970b06026c65d827b0b1609d204dc1811d9e06a2015c069053a0c0413c802b013605640788e97086204b4267823b1cb6007c00e8021020a382c7c785ef055205fc89782c101a20fd41e98581197a12b2078c069001203c400d817c81e300ac034800901e205e40b88bc10a6229b401e902f20c505c60048069005603c40bc817114ee41ac0f0c71119aa0a520bcd1eb14d103c60ac809b04f201a4078800882e347ac00440f1926a05c40bb876b0c96051473983f500923efc052857d01e105c68f58a6282b3002403482790056026c0ac801b02f205c454a41799d2e05e40f08b91155629ec14985310a9e16f446c41e1951a0e6c04481e11535056600d8069001205640bed1eb14e10566015817d04f201a4004839b02e20b3c1618159054a2a82167ca6714d22c8453b41e1898214c48dc415982f20e6c16190831e161a24388815920d62aaa0accac31512051c0ac4171801200ac04d81711d0d05f6015827900d200240be80a3073610fc09a81e1058702145578b9115721304708891c854b2b0c5e0417d805609e473a81e100e905c61eb817c813701a454c802b00d20a94180800900d209e40b8809a857331ac71d83690c0505c6743829d07ae0eac21c88e302e10a8e8f58a74849b00f420f41118c06123c1b2409b80d200ac13c800902220e6c04d8aa915be022426083472371026e04d8e9720fe0ecc1cd813f068a052e8598a7a827f0d1453e409b813604fc12681791066052c55c8aab028e2a22126c253013609340f08ab6849b0784534807515720bdc785411180d200ac13c8009054604441ec83d704763a5c04d83ab087e150c1268ab715522a1c2d082b7828e10e424786031f7e009c024857d02360292126c3d907360dfc31b82b7172229ec55282b91f99044674b82c28137026c5648ab702222aa204dc09b049a2aba161c01b0736150c1618ad7150e111415cc439091e0ae438742c380360e6c22284130e1e2a9453d8439091e0ae676b80491ce50a8e0158279027e14348c3402b805609e46c8811984f201a408c8008852b08cc72a4119a216299204cc3ab087e0f5c0dd8ca4805701a4548829504f201a400482a30056049408c82330aea0eac21f823b0132027c00e80210822105c86b85a704360f5c1ec85a10ea2090c1e8870917c104666908a9b073612d453c85f50d721d42015ca990c6e0e6c74b811905720adc53d802b15550ae608c8e9714f22a2c1d28a9a854709e414a82a3024a0584689801f1b950a8e034800915320a8c31b811915160ade1cd84bb21821d44394909d0b49046608c8a8a85470e6c27b429584f201a400482b905460a5416782c32216298c15b8a76858700240348279059e475c1618a7714e214b411542cfa2160a5e00d82968547442c5364295801201a413c830105720a8c1cd82c314ce29dc044829517b50b0e004910b04f10ae68858a748547006c8858927057229c214bd12714e10a566718117023229b2071c2d101c509e60348a8e84e3049476541b5891e14a2073c46b01ae12aa034d0e1001301a40da801b157a2aec00480e71581081e0998358839317dc2f741b580d22ebc0e48e57036908161f588e30bda0b3a0e4c1b500d2072400d8301018a2c920dac06900122ed2034c1b500d22a4a0dac069036a0a72101ca7d21ee2a220dac0690012039c54c41358426298a034c0691d2e01a40048135036a0ef2100c01b16fd06d672b815a826b01a400483010269059668f8c38826b37245e38b4f1b22012c09a81b502ca2e8a0dac12d099e3ee42188439091e14ec81587431a0e15945df41359b22012c2f784ed02f204d40b2d1d9179104d65c88c171d5216f43f3411b8d3631ac3b1870f0b6216cc223864b048614ac649821a812f11ec2168ddf23062372034c009060201a408d8097036a04d421f8449174504d66d4801b006a) (ReplayFast.packedGroup 6 0xae0c18001001208a400d802b09b6011c5998341006a33044778cf91d6e25cc34786870a5618c42b982450d8a1d8c027836b0cd6192c2d8855f0e921d3c3a386d90e7e1dc417385350c1614143a69085101a0aea023c02b00020024114801b008e00dc0fb8fd3133e2ba44d08cc111de33e475b89730d1e14ac3188573048a1b143b1804f0bee03e61b5866b0c961d342d8855f0e921d1c36c877105ce182c44340478002049457d402b8306000400482290036011c0158a21143a2ccc61f8085006a33044778cf91d6e0994343852d09d2137c2b686a318821b448888017073e2fb407d815301f1011e0008009045207dc7e98ae9170633dc01b81f71fa62ba40428cc111de33e44b9868f0d0e137c12386c50da2013c77987d480570004004843b00ce00ac18d8b3680572724051818300020024114825f087e00ac17e81f7008e25240928119071e0f5c4ed8f5d1cea1604245800702f6156c67e858b0a5a23e408089011142240a092c0670876000418d80088233000400481f718664332015c001001208a408c8b2d006a23bc8c9852d00562f0208cc0010012432467b87590e2e11147ce802b167104160008fdd00110406686844681bf090c19040c98e2e1b1405fc1f704cd026e21d810080f314b42998c1680d315e4102402b800201a401a8e75170600ac20f8b64805700040349127005501a673a8ae88057000400483d7017e07dc7df8141106a162c42240258a6614c45c7400180f200ac0648001004a041406440018192021c015825f087e004c04d800100d201e41cd80f1088e46e438b870f0ec631ac3c08e830a262b7c55c80eb20fe347c0ac40c9887e00ac12f801300d229e204dc02b01be026c06480788137026c082c02b000201a41858197126e05544ad40df813600ac03480df020a255c18541058056000403480790a72256c1d180b881bf00ac04d800100d20e6c06f8adf04c22aa206fc02b0136021c000806920fe3a7204dc43f0056097c009800100d22a2403c839b01362a1c85c8a7b019315440d58de88137082c7ce80890e221b2c2ca4025825a39f400f8ca3028a065a000c02b01360004012801b00d201e42f78104813701e421f802b04be00940008013003601a404d40018056009400d806900f20464064800107ae03d44a58ad70746347c56340018192009408c802b0492006c034844522561c3c3008c6b00023a0c0fd894a8193009408c802b003601a41cd80c907ae03d403a80df15ad0466015825f087e004c0348079023229f454380f31d561652012c02b00f20094052c1ab0a7d0096015806900f20294124801b025204940a583d7004a04120a5c1290056029400d824900d244ac3008001224e252a094c02b014a006c03480c907ae03d4082c94b061503d63018fbf009215f448a8c82819300ac124808700d20e6c22288831d8a44ac388870f001a18043528c6b00023a0c1428957126e03d407d40a5887e00ac12f801300d2029453d912700362a12052c43f0056097c009806921be2a1a04dc5ef150900ae052802b04f204d404d40a5805601e404d84c903bd026e01580791a3e026a012cfbf0c0615f47328025009238dc689409b820a00ac03c8279047e026c034839b0232021c74383d7014a2adc554812901e2032456f412980360adc56b40a580d2026c74383d7020a0464043801b0736082c09490b30a663f345528aab23721c5c387860308723efc24784b30ec631ac024857d014a391c2d8412980d23a1c04d81050232021c1cd820b07ae0c0413c83ab00ea2e4455c860303ba012434a82d301490466034839b14fa052c543410582e201e2078c34707662b7a06fd0b31549026618c807680d321ec0344079813201e421f801b01be097c009810514e2298c53480f102323a0c34d8c6b0ec61c3c3c0906b0c9605dc53b4119828a05443b58a7680030924043801b073611144418ec522561c5c00080550ec6415c78687810ae215ac2af84591b8103c604c8105087e037c12f801314c601e4534801b14e229d47e685390e2e1c3c53b876318d610e43318c830afa01246f780f0820b10fc06f825f0026006c04c80790736021401e822f002a388c47783d70d1e1a1c362876318d61b4487984b3020a092422e8e8304d2063449e4105950a29f42988a89099a36bc7df40df8036026406f817c813310fc0bc806880f310fc08c825f002604140bf809900f224841858a6280f3136c0c1803d037e00f40428129003610fc12f801307362a14494892d045e388c4778cf90d1e1a1c29587630da201e489386150ae215ac54484bd216a141c39385b50e9209142bf4099823210fc12f810502fe004c1cd8181124624944908a6714c6084c04c826114ed084e124808900360e6c4418ec52256000402a84c3098a415c2af8571217d060626d8183007a06040dfc22f1c4623bc67c868f0d0e1d8c63587810e763a0a0c0c03d003610fc12f8013073624ac5428a7b002a388c1eb8687160a06ec544417f803610fc12f801307560e6c1ef8039130a3c34235817f025213745758551224e0fd427e817b0f72225c44a8ec50cb2141c44d417f87be11143878985003610fc12f801307560e6c26e896115d6257c5718b050bee05ea082c43f0232097c009817f0302041453a8a63052e06a629c8a76820b060408c843f04be)))) (q (q (q (ReplayFast.packedGroup 6 0x15a403c8305017a255c2128ac8817b006400080090a5a256c1d18bc080f300645448079150d02ee00c80010012097c22387170e1e1d8c63580bb060a02fc56f80bd01fd02fe0008009016214e45e040bb80322a2454383e900f1026e758806f0136006453a80bb003201bc04d89230a660dda05dc06f0136006453180010012111c3878c6b0702320a04dc09b01730fac00c8001001201ac07a892a813710bc21c811503120fac62d8e2111c63772047c0891f0a0d2c0a48db280df0fa44ed89c908760064000800904be10fc80b80bf124629dc003858700de29d421685ed08f23d441a884811a7101be4ed857d1f3a14b438b870f0ec61c1c06f85b2805f11ec21684c90a76394c68c8631021a33b2015c22d0ea5006600c802b011e0004004822903ee3f4c570402b8056023c00d801915f900ae00c802b07d6276c2be8001001208a40fb8c330649006600080090fee00640178001169d00be04d801900de0004004801b1cae100462d802f0ad201e45c48a45078d026e72b83eb003201bc0008009005e01e411481f71fa62d5203cce2108d6316c2b48106805f0004004822903ee3f4c5ab4019803200bc00083bc805f1dfc2c083f50002006c00c80bb00de00bc2188079121a04cc484820701360a2c04a81e9142101e67ae84850afa000403c812f0002006c05d84470e221c5c3878cd50d661b146db87070486317c0a285190a2e17fc26084bf097a02e43f98b908173136c0008009045207dc0e685a90b4e3dbc3fc407980022f22017c3f51eba124c245877f0b0615f421d80670002002400d8019017601bc12f843f005e1dbc7158007012a162c6748ecf19e637ac52d89b8805f0004004802f0172305411481f700f20cbc080870f04861c1c19040b99eba121400080090a6241ac38b870f0d8a1c1c35a8db704860c845f8814d02c900be0008009188e28d451c8c1700f23aac11481f7017204045f982470112044c1a5401980de395c20080bf1c4211ac62d85690002002400d843f019234844378c95193a088c086802f01d231345fb84c1003103a6000800901d20e9a064c01b087e15bc064850b0a623132064c0010cc2002205fc40118b60004004825f087e1dfc2c3800680df023c06480bf1cea00ac75883eb0002002407a895f15de01ac1148ae50a663f348f687170a8615a43b1806e819302fc0008009019203ec1fa8fbf1cea17bc0dd857d1236267a07dc0bf1d62032207cc4bb0da5032606480bf0002002407c83f501ea2d3a07cc0c9017e0004004825f008a10bc1f583b90af203e443781150c92123c7df854500d638942c382b1095e097476e8ce50346381a07cc045017e0fac21783b90aee10e447183b7031204546fa40c99cea02fe047801b15fa03240008009003602fc1148340817f395c06480010012006c07c8b7f187e28740258dc702c609241d180bf0d2a14ac7d88c3719aa192c1c7866b0c6208a42d440f981920004004801b01f2100462d8e210ad215dc2bc847710de03ec61d8a45084a2e2207dc0010012006c11481f700323f4c25d89a5023e2d7207cc0010012006c64a82230802316c2b491ed0b4e142c522800b1711025e20c80968193023c00d8afd087a0004004801b087e032426484311a2e15bc0c480f9144608a469e8419197a42c47298c370c62053484f85a881f3395c064c43d0002002400d80c9187e288c50f82290a8603e40b381ac81f3006c0008009087e15bc2858eab186e347c11e8bed0ffa42ca064c43d00360114217840118b615a406481670a8a21bc8759061192a384c20c820f1aea377c04a83091429032600080090036062420c8ddf1496142c33040bf80022dfc004843f0ade364c75583c0816300040048e9f088d023e0008009011608bc01a808f00561a3c34487590e22111c29580b108020004004825f085a3e0c23d85690aee15e447285ad0c62032427c81891ae102c60458001001202fc1178035011e1a24388868718d61a3c3ac80b1003605d46e38001001208bc00d89a71346169c794844705fe17a431983a1073e46243ea40bf800200241178035011e1a3c3ac808b005645f40008009045e00d404786890e2202fc04580b1088e006c21f80f90ade142c8358c4c81f302fc0008009011602c41178035011e1a24388802b088e14ac200868f0ec61b143ac825f0b4e3ca44b9804f0c62090c1b5866b0c9616c42be8d310e9a47bc32b85d30c4a0ab48ac820c819310b423d83b70042404c2a888f709f209041af40bf811602c4000800919821a24388868f0ec61d64117802b0036464c75b8f29088e0f5c2b486310a5615844b98243017e142c5e640bf82ce43ac86a801d004e0ee41dd8417121e11dc23f864b0b6215f42b38593195a025417840b181620004004822f1d6e33043448711088e1a3c3ac8f290ec61b1429585e90c62006c4b9804f048a03e2058c02b07d600040048cc10d121c443478763045e3adc22385690a5601be21c8cc9091e3efc00e857d077241642d8404780de2092015c001001208a400d802b008e2ccc1a08075006a3304477897303ee14c4347868b048631043628683087a013c05881950092073a023c229008e00dc0fb8fd315d22d9447791930be2107c29883d716f22e0c0af8b84808f08a477f8243019211141eb89db0afa16cc3b286c7017d) (ReplayFast.packedGroup 6 0x310412482991d5e15a42768019a23a1fca005c01900120004077807f0082112c01f808f001601d45a885310455023e0008041089603bc0018200807f00040778041089608240018b8517160f642de803f01fa2f0201fc23f22a10066004807f0002010422582090032002c03a91d9009232a200cc0190002097c0db804108960824005801b14a63a1c1eb8c7723c6396411d902706fa10c47c7813c80330004020844b000600fc005807523b214c40088057088e00643878f9f057500fe0008041089600fa03fc0090006000421f807f10fe023c02c809115ca2b9c84c817a8123002403f808f0132021c1cd820b013641ac298815103da1c443878b2919aa31ac5828575052a02a458391ed01222eb204dc43f000201641df8b14813326441858b2a811f000421f807f10fe023c5704091844604fa047c07f0122021c1cd820b1602002409a807f011e024429884470e22335414a8af881230024581408f80162bd203fc00315f501de00183bc80cb41ac38c86b10e2e1b14298800107ee0184001836f1ede07bc03f80d7033605445a7403f80060d8200cc00101de000c03a8b7f187e01dc06983a9186d0026000843f001200fc032839b002639fc00c80910132023c21f800100b201d400d8eab16f642cc68f8b5c811f000421f80591cfe01d400d91b31d5639fc0478e7f177502660008e7f02b502460ed800080f315d43304065887e000402c8189000639fc03a803300ca006c5998a23219e01e2047cd1f173101e600d80030ac62dfa032c0011cfe000c30c403f807e000400c804104be06dc0778009000608242258083081a01d463b807d224a468c8f18079011e0f6403282f516a201246c9904117d101962ba80651ef1023e00080830082112c03a8c890dde1c4c673407980020104104840d00fa0124001912504be06dc8f18c770896020c03a807907b20004020844b179901e60008041089632243758c6b01fa01e41d4801b187501e600080ef00f241045be407980363b045fb4077800646cc00d8bec807f000400c804101de000c104844b00ee006c5bf8083081a01d403e80491b262fb41d4918b007d01de00080190082112c004803380060d0a00cc01b000239fc57e400b81060002004c0330012006400080411fc2000421f800b002639fc00d800100820a240fe81d316a101be09684fe8017000473f801b086200040208189000601d41448c371846288c50e836f081a1bfc5bf824900163abc2d481470c622fb40968d488033002400c4069845a2be200cc0011cfe000c21f801b164a2ccc4c1801303e1002608d800900021e8400c403f8006006c61b4019803200fc11990cb21ad019e23e90da807f000c1e140338002000c21f8083007d006600d8b2e80070004665801b0032000c5e6402d887a3c72001c01b0032000400180ef005a10fc02c807500ce00cc084903280cf000c00080ef087e016400c850b085e016c02184050e3601f403d8e210942163c4544033887e000402c8075164a3aac597402d80360064001802d000203bc21f800100b201d4819822f03f900b600c830515f9000e00c815b0006000421f801900ea020c016402f961a444459f402b871608e40c240038036000c2998019005600bc2878b70805f14cc217801b00021c6c2b491ed0446149c017812b05a100be11482e08057006c001801900562dc481a8aea8057000c00c8533088e1c443448eed00362c944c182290505000e00c802b1b92006c29984470e1e000c1878bce8007006c5c5800315d500ae6e480190a66111c3888689003600ac7768aea805746cc29984470e1e31ac3888cd5005600ec20f402b8036060c0c480010086261c58685f5165e00ac121824f04a202a4053814500920352015c01b05de08e44c381830312000402184a50439006614f8000801339fc000c0010012006454940098036006454a802f00020024015822f00ce02e40348e5f0c4200cc364406980de00641818a9a80cf0fa4017806f00560064000800900ce188475885691092080a033c001001208bc00c80f101ea29f48198a86805f006c00c8a9500de14ac00c89c900ce04340178d19126217b2017c06707d2276c2be8f5d0916124c80b8001001200ac4e4802f00de14ac00c825f087e001c04a85830b02061c6798cfd0cd6192c2d8875f0d120412033c43b00ce00ac1b98078805f01bc2958001001200ac00d822f003201a4559850b0a622b5c56c842d099211ec0178d19006604341db83d7020501a60c4806f0a56006421d8077013203c47dc80690c4101de21e8189005600644e48eff0ede01dc06882430a36125403c810d198a10b478c8f0480f30004004822f020602441eb868f13b61d8c5f0406f80020024478802b80de006400d8a710032006c03c8ad70056327c03a402b811e006400d807915ae0004004853115b2132480381df1b320f5c56385690055023e00c801b00f22b5c022800100123f84563822d038a47b203cc01b0032252c000800900f214b42858ad9011e2a141d1827c811f25444a68e9880f3006c00c894f088e02c4388870f158e1a944378d1f15662a94089808e80df01bc04d8079003202f453a8923018902fe38b870f0ec602ea05ec06f013601e400c8001001206a45314079808a397c03c40bb98d60b1203cc0190002002405d83e918b6)) (q (ReplayFast.packedGroup 6 0x82e23b915e8387100421685511f0611ec2b485770af2070a04bd03b012a10a421a8096840f0f6c6d54205885233ac729420385de41dc16a4201810607b208bc117015107fe02c827303fd07f666080bc83e30e0403b4113822602a20f6d00300b107a654d8a8d1ebe2a2a0f0d00315e9076e5db8739173d074e2158f2a839f016407e4165885205920e2c0791c5e02a20a7cb931ebe2eda02ac24906de08b428e8d511d5e1afc35e8151029e335463587090b52169c64185b30f0215ac02a8ffb0e9615fa0dfc9bb137e0b920ddc70901750496089811d024905d65f581751d0506e6177882680a3014486e41ad886a10620d4c1dd0d2a3b020d1c05901f5066e098823f1ed1063668f80908313347c0ad41878aea3a4411986f282bf0fd40af40e584660392033c54f00cd06160dc8e1c8303135c2c6417f89a212220bec2ab069d05ee05e80bf01aa09ba0bcd16d08460d6a0bbcabd129e252c13741719c461a3c343876318d61e0405d8e830c9605c454d4175828e01fa0b8c1451fa905962a98fda82c714f44bf400180020f520adc00120e10566000884682ab00048f94153800232da0a6c00113cd052e00089e2829300044a941418002255209fc00114b104d60008bbc825f00044e6412b800229ca094c001163504960008b0e823700041f0411980020f9a08ac001184904260008c30820f0004505410580022d02081c001189d04060008b4281ff000460f40fd80022b7207dc001159d03d60008c3c81e3000462140e980023112071c001182503860008bc481bf000451340dd800228aa06ac001139d03460008bd2819f00045e840cd80022a5a064c00115fd031600089d0818700045d340bf8002272a05ec001176502e60008c1c816300045f740a980022e6a04dc00117f902660008bfa81230004553407f80022fd203cc001179501de0008ad480eb000459d406f80023122032c001185501860008ada807f000455a403380022afa012c0011669006e0008b26802b00045a9400980022e32001c0411f41000600491eb002a000400180771cfe006c344871120d62f2200dc0091fba009200ac003087e0004012825f00b201d473f8c1707ee0024019803f00b610ec1e8857d13e227d400d822f00da00ec7ee80150d1e1d8c1f186fd233a42d42d885730ada0e7c326867c807f000c5a74033801200cc01f88fd0d0e31ac34786c5007a23bc1178061000201940048033007e23f4343868f0ec6097c73f80bb0121019600480dd006501861248e83031a09a201fc0330012000c000803b1c4623bc01f80610a6239fc51c8a3508b901860048003007600cc711843f0002097c02c89f513e2117201fc0330012388c00d8003143a288422e4033801247ac012c43f000200cc02c80250012000c6008eed0d121c4483580e080670094004800107f208247d5919c804b002400d8003004a47ac61140258012000410489fb232e467200cc29317221304314400b886201ba004c00900fe10fc000800b00b2006401f806100ca00cc43f802500f100ce21f800100b2019400d809b20d61c3c114843f0002016400180990b5e00cc7558c37047a347c3d582ba8133000c5c1831f1a3e13b48578b5a80cb000403a85af1691018601f80190012002c21f800100b201fc1d6806101320e6c43f857516ea42cc8f68b591a3e0b42030c43f0002016403a85af16c100fe004807f0016006401f806100ca4264000843f001201fc0058019007e0184032887f16ad019600d80030002026c03285af1785019600d80010082000c5bf8fe100ca2de204dc00300022e142d78c4080c3002403f800b003200fc000807f0082002c144843f0012000c18380610133000c5d7403f887e000402c8041000601d42d78b6116ca2db41cd8289005215d4823846b0ea22c145c887f11bd10066005807f007e006404c809b03da026c835870f23b200441878b051a3e2f8a04dc087087e000402c80a9000602fc29c844701363052054c001087e01640018c010592301a04cc01900020a6c03f40198016026401f8531088e1c4466a807f003207b414a8bac813301fc005803f003202642ba827e813301fc005803f0032026404dc087032e142474e40998002002c21f808f80b22e7a030c5310aea47b200cc2d10032018429884470e1e000c05f830f184d018621f800100b2000c60089f1182a0e8c605401980ee023c29891d9088e004400180010e1e14c41fc8061019a02fc8f68b050ad200645ee408f887e000402c8003174501be267806e807f0024005807f007e026c048808f0736021c04c844723721c4466a86ed0aea3a4482385a509c630d204cc43f000201642998098811f01fc047803e813710fc0008059000628d46148c170452023c62382831f99023e14d8000807f0024005807f178200fc048808f087e000402c81e1088e3f3404cc3ad14ba0c2a047c009001601fc01f8bc1011e0784223408f80fe10c4004800b007e00040478041013214ac21884cf1bd204b423584ff0c62038a04cc52b00020fe403080cd07362f04043843f00b206242ba82d1052a46dc3aa84b30dde019c748846b0186129c067848b1a75024621f800100b23024501830a811f002403f800b007e006c526830b185d00fe5e080a3087e000402c8003147628d46148c1705a23aac1b7801b188e) (ReplayFast.packedGroup 6 0x8c017828100561514028813502620e2c11f809f035e06cc062806b882e05a40c28ece80a312ec011839b010e1b443a88294806708cc87e402f806600bc03583d700a101ae0198dc70d2e1a0c34a86ed004600e4025802f075e039c0394067896632342dc40338056097c0f680cc805f097c0f6802b0046033434983db00f100ae0158001006643ec2038af700461514282802f00a33efc2be891a805f371c34a8cd50736000402883db219207740178b2e80a3371c34b86fb0d061a543768039009600041d7807308d6035c254848520122bf2019d0fb0002400c011839b0a8a021c5358249080e00cc8938fbf14ce15f407c403380023d0453883990002092421a84b30976299c0b081e70a49008e0118f57004600cc0248dc90fee02f2024c001019100ce01181ff029201ac03b839d000204ac022842f0282021c6e480330802377c62d82290ad246dc25d811f012100f602582491f6100c61cb82708047038401885450002400c2158a6f009643ec591824900463ec425d864b16160584487403181c2101c7e380e08057101c8f340238002246c1cc857d16660fbc7df4005887206d2000c023000200140158031017a033429d8035007a03841cd8679221645bc1eb8079087202dc0af868702a6023201ec005019a00d4015853b025e03142648505085a11ec68c8e53021a02343438c6b03e2090c0f240318002001401584350046025c01e8031175e081c1f88bb0806300d4002802b0002025c264853d086a341c2148049137a06b469e8351197a07540868ff9011a0514343876b178600c45af4049886a014201ec0050056000404b843500462a3c0288a9280470004002802b049208bc19c80cd012e020c0b84001800200140338a8f00ce008c01e8001000a00ac11788df01820124739817680cf0004011803d000a00ac0bd84350a82101c01e804b11be0e6c77686790d0e0f6c05b8bb08047001401580231eae00145498001009600d446f8bae8047008c00280cc8047043c000c0050056000401182390a8210d454c8bc7073619e48b783d7179a02dc34386c08047033c000c00500020334002802300ce029c8e78aa31e3e1a3c3ac8f7a816f0014088802a814f43ec0118067000a2e447e78ab080cf00147ab802a8047001401590fb080e16fc11e83830106019c046802305721a1a041c03d1525019e02b8005011a38b4343814518d6029c1218f9902f22a42011c0051529000603390fb00ce00d4002802b0116008c04680012222045a011c0050056019c12f8301221603840358079006a021c3438c6b23a2326466784bb0486051405482030045019e87a80350186056476a91cf1ff21a1c054814518d63264121817900473e6409a400580ce008c002808b010e033c01d808302b2030c126808d01a21a3c343868b1cfe1d6436f8c6b00f207147478c6f073a015c0a2824302f204d40a1905f0462344c17180b70cee18dc11b81c10639020e041800480cf008c66591eb01c1008e10a8005800a00f40bd900300463ebc2be83f3090a39fc219840900ce04740ed8bb480cf001401e817b2006008c7d7857d1cfe0fcc24584090866238c033811d8492062c47e4067807a05ec6b0809508522e7c0a784cf0a8e019c69c4023800a00f408e8121036e2e7c5d88e2f00ae2e4c11a84cf136e10a47a58e150d1e2edc3ac822b086a081423e8022823b001408e8121807a0914189411d8736021c5da8b9f023a3c2c34386d1198e15d411a84e318cd00160908157200606f466583ff084e049c0db8bb7173e2ed44db84351cfe2ec40028e851725049e0de812702ad06f60df8bae82af038409080d11996016473f80bd02b201e45f586950d123c82090c12100b2030c0ab812101c21bd46658695019e1a241178fe68303163c0034157817a04862829003005604840df802b024f06f477c4121973e2ebc1ff8ccb08d639ac5da4053880e453a028c67900630f5c805402ba1ea0344029802b1eaa1a5434486c0805702a4068802b0062014c01a80a3018605440bd8ff900a2054a018c053006a404c070910b02f500ae0678053006200ac09a80c300a600c40908ff9006a02343438c6b1b8e1a3439680bd19321a2c341869102ae12d40438397024e048425a910b0c6e4744070901100f20fac4534127817e035402580d700e231c43da85e6805700ac029810f806a05ea015c0530062043c0a2825f0602030c029802b0672090c165402b818a049c111802a821f014c08781591ff1043e0298ccf0d2a1a2468782231ff2043412f8301018a00ae01582ef0c8606040878d391bf1014e06681d9007a014c497893315362a5413783ef08662a3c8858a8d049a402c54c41d980a62a6c5498a95086607647e48a8c83b324cc497803b04de09345478f811531014e0ec8057073a021c497893315362a4c0f48a8d049e2a6425a90150e0a1af434a875f00a643ec547424fa0263aa454541e980ae38cc6b9869483b3015c051803d04a2093c54d81e9151a05440ec8e2d15320144817424f807a015c1274251807a015c87d824f91be2a3a126ced3061e1a1a122c22f018108f621383fb067508de11b8c7e8473109c1fd8470812f14f421a84c91a0e0fec04b422b88ea457a10ac409229d084e0488e7f013507ee0fd8cce83e332640538c6f03e203f2107c251207d))) (q (q (ReplayFast.packedGroup 6 0x2e017800b00360064264853b000604d409b8d190fee0a6c07d400b80360064001825f001600a40188f63034500c6014800b0036006472b800301f6038c73f851d01e900a6005801b0032000c69b8d7900722ac42f7851d1599006e00c801b0032000c0528031026a00a40614031800600640d590b0805f37c400cd0f5003100a602a80028033000c005825f002e073c07e80ff199603a400c80551781006600b800b053603f2005c7f70007005c0058bb70006015c005801701a1002e01880bd0006132400c81df026a14ec0518e570052181406e800500160202014c019060200bc06680190006395c26481df026a00cc0708233005100ce0018033006e015c03c40378006132429d80190872341c18081c88067000c00c89b50062041c0e48064803710d400d4031886a000c00c801b88621d0200cc0010032000c00d80171be22caa00cc04900ae000e001800100322ca40018001020a005c7748b448033005c0018bd50062006400183010212000c09f8017020600cc030802f808200ba019c003027e005c081823b006601bc21c848f1ce60fd404183cd003a009c078857d006e090c10c821b08ae105c21180a105f644ca01bc39b0006005c081808719321a5434d87050ec6150c0334033800608ec09a8233005232540784029806e01ca00cc003003200a401981d3180d00ce21580170006066c6318c2080530064180801700060424081813f017208fc2a281310716014200cc003003201040db8029021204fc11f809d082e083c10482c68053005c0018d79128e30d200ccd1f002e000c00c8bff0132119c5f14019802e000c00c8ac115be119c03040199cc21a5400b8003003200a45ea8f57019d00a60018bc680331bb464483d7002e000c5ea8fc5019d002e6f4800b08d618c40c34017802e0164000801700ea2bdc00c8afb19961fdc53240198002005c57b80c900ea1534034836b00320784532803d0c9601da00cc001002e032403a806906de0d7404b8af8802f43d400b8075017a395c0708d910065005e00b806d0122005c025807500d20dac1248fb10c96026a00bc25f00ea01a400b80cd199607b407080c306ba0dbc25981df0269005e03a8017030624341118028802f01d405b8a8d1a6e3bf47cf8017003102de03480750dea1a6c3b187810c960dac04dc54d00ef16ec3374075800643d40674069800600040348b01019e01dc5da8075153243ec5d4815120421a64357823b1ed204340cc852b0b4501d60018001160231ec06740698002026c064809f15f60e6c02c8af700ea07840348a64813f0004064854d199629943fb85a315ed026e87a809f21ea02dc6c28d91013502de87a80b700671e84061839b0862033402590211d521a540548cd50dda04b42678d1f1d2204d42358501006502de87a80c302a2065c05e40a7a1ea027e72b80e08137024405e407582a200040648003160218a403a84c1045a2bcc0b28af880d3026c0348074812f130404b409b800203240018b0100963aa404bc16515e502463fb80cc80ef08a403ad09103761af202cc0010192000c02b8b008053016421880870fee34dc2a68075151a2a4c099839b1dc200a203ac0591a6e021c6c28f9f174642dc5c840738aea0f6c6c34059800203240f08af514ca1fdc87d8af680af15342d1403f8006033a01cc42b1f8e1524099853f02c6128c17640318856318a011c4d30c4a0d4200bc39b073a3042001d0f5000500362ad85bd072e0a1a001c003009100161cb81908007008c00b8135031200e4002800d002e04d411f8131013e105c20880030062097c18080870da21bac64480cd07ae0f6c10781851c1e103c03c40238046003200bc00d004600e4043863701a212d400b4039800a37240704031800a37241cd80e0805f103410491e30a860242006c02f01860034054402f9a3e04d406180d301a2030c68f813500620014062803907ea00bc03c40319a3e04d406180d301a20014061825f0602100402b8074802f0e6c74a8032801b005c25d81a90bce00343549156800b00140188135017a03ac0614005806204d405e805921921d4463587090bf202ec6e38beb1d061e0425981cf00ee05143258004806300fc05e80a7012e39fc01884210add00c605e809700e600fc73f8229049200c468f8175054202c2039c0871d3a12ec03980a8812f00fc02080bd014e025c68f8229010e056c5c8809b1d3a17e4089852f081a44ec058403f817a029c3fb8249007e00c40c640a78fee021c02c8023039e12d474e830501f5025e12480c3006300c400bc011002e1a9a03fc40109e500e602b8073026a03ac180804900ea01e40708e7f019a15d401c869503f501d6062808300f1015e024823b00e604d407583010c6e015c062807f18b63884105856908fe34e411985ab1b361d4417c807480ff01cc09a80c5005f012428280eb060218dc05f80d501c20394019846d19aa00bc03f80cc812316f41c240739a3e012201cc6ed00720c34039846b06aa01e2041c42f008a0d4a03fc40d008208ec0e8407598d6376410e407387b60ec2035c21300fd00c60a381dd065500ae000801b1b8e2fac015402f87b600e402586810d2a1be40398fb318de3e4c80480db049638e2015c12b1cfe01d2011c02f005602f42a2802b0062008c0544051813e06bc03581b28047) (ReplayFast.packedGroup 6 0x5423d842d08020edc00e80190a9e12c44728f830aee007c003809505ae067c0d2803f00120152013ce57002b01c400a842901c1005600a80e0801b01c401380a700be038402d840108f610b402b81830a9e00ec2538f610962032c2328c5d001a0b74322813500ca012c7a3403b80ce14ec72981d50c8a00ea02dc06107d21884003858700b501c602f801280af01a402b40238b1e008a02bc07100e610a402b40738006030a038c54d00260384216804308f601bc1db403b807604e2035c2c1055e3174482405780d6015a036c01301c101260018128808f01b40244023808e008a037c403004501ae205802280d3080401140438086008a014c0290081002e26d800a80b3060c0ac4047808e01f2029c0010831010687a8050804f009c00c8050807700ec0008059042e0102013d0f500a500560138740801300540044017802e0022033c1230011001600281fc80cb0014168406383420022003c005000d018680b800880bf3f64004405d818e002202dc9db0011004e0048005002501666ad800880af3c6c0044055815a0022029c0050229014600280bc809700141204049800a0832023c05b001101060598008807f02bc004403b82de002201ac43b0011009e21b800880330064004400580a600246d48079007e00ec11a80272216038400280a9001200ec013825f060203bc0118035011600147ac87510d0e070c00d8092807f009c00f80d0804f00fc01380c2807f0024013803b0116112201bc841006e2092013c5bf004d00ee01d85bf007e157401d403f807600fc013c009086e45046b18417001210dc002825318f202cc013806320b6088201fc5bf007700ec0644031904a20ac0c98828801b11ec2168e40800b00240188005007611246d48332800b002400f815d000a00343a681f8807b00240b590a080773a5c0044039907a011c41a4037832a20ea018c5bf001236a40048437006600c400491af052210dc0be84071f120abc2e285cf0af62262019c00900c605ac0574031801210dc12b816d016500be004801f1ab645a4370402d845e3ada014ccc10d1e1b1402781f70d161a0c01a8071059a34141178267048e1d642d3856d0d6e411c67c86330c6a1a1c67b808506ea00a437284b70e02474408d402b896e0e7c01a808500e219cc0ca845b0e6500a601a81cd009e07dc33e807104ce1b8c166824706e9009667e8329066e37e2011d0f50199007e00480230522007a011c01f0602386404a82a70566097c106828d0026037c158828f056a008c1109017172a471a011c02304224182011c01f060208a400f8e190a960a9c159830104be083404a828f051a087c20b8451029207dc470401f8052059c2a590eb087a007c24d8f76803f008c8948025003d008e0bf81670a9643ac21e8401096200ac0d884d3004637da015c0ed080205fc0b3854b21d610f420a890f1fd2194476780b51b36078c0f585988053059c2a590eb087a3ddc0b3854b0a46195421e90eb02e500960b3854b21d610f48308f77005218b41b380250a4500a62a5816721d620fc21e8514804b127c226401f8026038200dc0c9022e033a00cc4271e4d005e6908e971e56056c00982d1026a055431b807f01d202c4044811521920de407a401584b602ac12c8f74800310f421a8000801343d40004003804a04d40668001000621fc18280e08007033401281350012000c000843d09aa05bc685805b07fa110c177825b04b24284085801f04ed000e06480cd0036000c00a846b00763b4c346872d20ea0342004c0cd0012006c001400981920494066801508d6005c0ad8009003213ba004c1830e621a4400440198a5e034200bc01701c200640664017819a141400b8085024a136c0c183ab080604ec01d808d0d1e1a1c3ac8029029601ac0a6822723a2169c79484b70972137c2b685730cfa1bf42a18119119900a60668e7f010a12ec8e88078802f005c066401b80360002012c0cd0002009400dcccb0035009606682fd005200940644029800203bc0c180291ce200640708403209206046994029800204f443f8fed01c100960668003002a11ac400868d0e5a41d4000801b0002010c8d38403018a00b4068401b90fe038200cc87f0001005e00080ef01790056000887f01c2375c00a8043080a0eec0648569000203bc01d8017011e3b4c11a9162802f3f74113868f0eb2406200acccb00da000a005c1590191002601d81f48003000400a40038016000c87a81088007000400180ef042a0022001c06100162b0400185a280172a6411480cf0016005c22a825900b610dc00c8455048638ac205801b208e1d6c34886c711fa099c4c6898f21e1006e121840b166e32447ee81ef0d1e1d6487785a68033102c0218ef9084e40f403e4017800200245778fdd0d1e1d642d390470ad23be45c1400b8002005c00489ab135a3e2c5be8019004e017c02e800b0b763bf4205844f111e10745d0801b1ad5002e000800906de002a00dc35704da088200cc00100123dac0868b7d0816010403e807b03de035c00c84530a56069c5b5836f04d61b0c0ce4019800216ec0044017819e10dc2dd844e8017400c5b540038aae0182000d0f5007e002c00b800304be000400d80190056425c34a40179be2000600b8001001643d4080401b8016027a00cc0010016005c59c8df10049)) (q (ReplayFast.packedGroup 5 0xc000806d00de010c03480490046316a000c0030002004c02880c901c2100462d822903ee15a4135909f0b4d000e00080510006330434786c5009d000e00180690185000600490f5002201441b7813500da0c140068001000e00142c7800f019e007c0644005a1ea0044036805106de04d4182800d08220004200841b006a002c00183b508ee007400280390032006c19a801680330024006801121ea01b4028836f026a0c14208800108020ed400e80cf000e196c32f80270191001600490f5002201441b78135030601b4182800d0002100420883b5003a0ee4010847708fe001c04a841d083600d400580030b1600642b38cfd0bba005c32d800501ee04ea00bc0090022060c1b58017095e19ac09d84970e9a00f200ec01121ea000c0c18f3d0936128400d88d518ba0af4023401b8012002c00881830036071c09d80f30051006e87a801100a20dbc09a836b0e9a19ac1938329106e098c41a400d801243d4008805106de04d40c1806d060a000c00d801d027603cc019802501ae003462e82d9001e0bbc014d0f50022014400181f721ea0044028836f026a217c42b8029066e072c42a400f801243d4008805106de04d40368305000615a400781f7020a04043d387a5096a08a48db4029802243d4028836d06de218c42b886510b2095473d4025803a43d4008805106de04d40c1806d060a006c0038095000600a4321865f080201ac25784b108c234e40124029803a00a400490f50022033c028836f026a01b418280c90036007a014c0090022060c87a805106de04d40368305027603cc1b68371105a20bc2f0860d0ee21b5c17481b8804f43d4008805100060db41b880851daa1a1c00f8797105a20c441785e10c1a1dc43c790011ff5007e00890f500063b54346872d0d0e0214028836f026a01b4182800b00260dc406c80d1045e089468885eb003e18343ea9000803f43d406a80bf0022000c76a868b0d061a3c362868700a20db41b887710ee61b340268cb903e6075c0158472803b43d4008805106de04d4036830500360014005c00921ea00440c1805900160412002c00921ea0044028836f026a01b418280030f3a1e6c06480cf01a22044002401b8012004487a800300a2060c1b58543003a006c09d8037001a07dc41a401d801200ba00bc01106d600c40c78036802343d400e8011019201b4004842f00c6033c00f80168023007400f80d1003a009c034805119821a1c04280d52002004401440278012033a00ed0f50185005621780450029006615782bf008d00560298dde801b017416f8c5c801300547c18569004e006402b800d0082002401681288013) (ReplayFast.packedGroup 0 0x10f500060004064812f018a00540364001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28346 : (runProg 6 (evenMask 217) (s28346,get4 s28346 0) p28346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 41] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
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
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h39 h54 h55 h56 h72 h74 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4348,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1022 116),Z6328,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7424,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z192 u72 72),(R (R (R Z4834 u8 8) u56 56) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1254,Z6737,Z1254,Z1254⟩,Z2160,Z3352⟩,⟨⟨Z660,(R Z5400 u124 124),Z660,Z660⟩,⟨Z1503,(R (R Z6911 u10 10) u74 74),Z1503,Z1503⟩,Z2380,Z3654⟩,⟨⟨Z776,Z6064,Z776,Z776⟩,⟨(R u128 Z1636 128),Z7129,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u116 Z2623 116),Z3868⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6535,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z7474,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z298 u69 69),(R (R Z4874 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z1363 27),Z6768,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2262 108),Z3439⟩,⟨⟨Z691,Z5953,Z691,Z691⟩,⟨Z1529,Z6971,Z1529,Z1529⟩,Z2430,Z3719⟩,⟨⟨Z806,Z6132,Z806,Z806⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7191 u10 10) u74 74),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u101 (R u85 Z2746 85) 101),(R (R Z3983 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4761 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1147 u82 82) u118 118),Z6571,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z7736,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u27 Z518 27),Z5077,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),Z6823,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u37 Z2291 37),Z3547⟩,⟨⟨(R Z722 u74 74),Z5971,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1551,Z7010,Z1551,Z1551⟩,(R u108 Z2466 108),Z3763⟩,⟨⟨(R u18 Z892 18),(R (R Z6196 u10 10) u74 74),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨Z1773,(R (R Z7243 u10 10) u74 74),Z1773,Z1773⟩,(R u128 Z2905 128),(R (R Z4017 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1206,Z6656,Z1206,Z1206⟩,(R u121 Z2093 121),(R u128 Z3305 128)⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z5323 u56 56),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1446 u124 124),(R (R Z6884 u10 10) u74 74),(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2333,Z3613⟩,⟨⟨Z754,Z6032,Z754,Z754⟩,⟨(R u91 Z1591 91),Z7070,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2511 u53 53),Z3823⟩,⟨⟨(R u91 Z964 91),Z6260,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7335,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z2947 57),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4416,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 Z1034 116),Z6462,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1862 108),Z7429,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4852 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6743,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u108 Z2197 108),Z3373⟩,⟨⟨(R Z669 u69 69),Z5417,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1507,Z6921,Z1507,Z1507⟩,Z2386,Z3665⟩,⟨⟨Z783,Z6070,Z783,Z783⟩,⟨(R u128 Z1645 128),Z7139,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u116 Z2677 116),Z3876⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4740 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u54 (R u18 Z1108 18) 54),Z6539,(R u54 (R u18 Z1108 18) 54),(R u54 (R u18 Z1108 18) 54)⟩,⟨(R u101 Z1933 101),Z7647,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R (R Z4885 u8 8) u56 56) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u91 Z1379 91),Z6773,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2271 108),Z3449⟩,⟨⟨Z701,Z5957,Z701,Z701⟩,⟨Z1536,Z6976,Z1536,Z1536⟩,Z2434,Z3742⟩,⟨⟨(R Z824 u72 72),Z6136,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7196 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R u54 (R (R Z2777 u38 38) u53 53) 54) u56 56),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4768 u8 8) u72 72),Z88,Z88⟩,⟨(R u55 Z1158 55),Z6579,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7770,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u91 Z546 91),Z5090,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),Z6833,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u101 Z2304 101),Z3564⟩,⟨⟨Z727,Z5990,Z727,Z727⟩,⟨(R u27 Z1559 27),(R (R Z7038 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2470,Z3786⟩,⟨⟨(R u18 Z899 18),(R (R Z6200 u10 10) u74 74),(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R Z1791 u39 39),(R (R Z7252 u10 10) u74 74),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u121 Z2933 121),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4801 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6716,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2112,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z608,(R Z5349 u124 124),Z608,Z608⟩,⟨Z1470,Z6891,Z1470,Z1470⟩,Z2345,Z3620⟩,⟨⟨Z760,Z6037,Z760,Z760⟩,⟨(R u91 Z1598 91),Z7074,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2541,Z3833⟩,⟨⟨(R u91 Z977 91),Z6270,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1846 108),Z7344,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2951 57),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4568,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1072 85),Z6494,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1889 101),Z7444,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z3105⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4857 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6753 u10 10) u74 74),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2203 108),Z3380⟩,⟨⟨Z674,(R Z5490 u56 56),Z674,Z674⟩,⟨Z1515,Z6926,Z1515,Z1515⟩,Z2395,Z3690⟩,⟨⟨Z790,Z6081,Z790,Z790⟩,⟨Z1649,(R (R Z7173 u10 10) u74 74),Z1649,Z1649⟩,(R u116 Z2692 116),Z3882⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4750 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u18 Z1112 18),Z6547,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 Z1940 101),Z7661,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z3158⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4892 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u91 Z1383 91),Z6783,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R u108 Z2275 108) u124 124),Z3475⟩,⟨⟨Z711,(R (R Z5962 u10 10) u74 74),Z711,Z711⟩,⟨Z1540,Z6986,Z1540,Z1540⟩,Z2444,Z3749⟩,⟨⟨(R Z828 u72 72),(R (R Z6170 u10 10) u74 74),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1735 u38 38),(R (R Z7229 u10 10) u74 74),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R u55 (R (R Z2827 u39 39) u53 53) 55) u56 56),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4778 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1176 85),Z6583,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R Z2061 u72 72),(R u128 Z3240 128)⟩,⟨⟨(R u91 Z557 91),(R Z5175 u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),Z6842,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u101 Z2313 101),Z3577⟩,⟨⟨Z733,Z5996,Z733,Z733⟩,⟨(R u27 Z1570 27),(R (R Z7044 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u108 Z2474 108),Z3810⟩,⟨⟨(R u18 Z906 18),(R (R Z6204 u10 10) u74 74),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1814,(R (R Z7266 u10 10) u74 74),Z1814,Z1814⟩,(R u121 Z2939 121),(R (R (R Z4035 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4806 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1238,Z6722,Z1238,Z1238⟩,(R (R Z2140 u10 10) u44 44),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R Z612 u74 74),Z5356,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u85 Z1482 85),Z6896,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R Z2353 u38 38),Z3637⟩,⟨⟨Z766,Z6041,Z766,Z766⟩,⟨Z1623,Z7109,Z1623,Z1623⟩,(R u54 Z2558 54),Z3858⟩,⟨⟨(R u18 Z992 18),Z6309,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u116 Z1850 116),Z7356,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2977 121),Z4271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4659 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6510,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1894 101),Z7453,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4866 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1355 u82 82),(R (R Z6758 u10 10) u74 74),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u108 Z2250 108),Z3386⟩,⟨⟨Z681,(R Z5770 u56 56),Z681,Z681⟩,⟨Z1520,Z6936,Z1520,Z1520⟩,(R Z2407 u39 39),Z3696⟩,⟨⟨(R Z801 u8 8),Z6106,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1653,(R (R Z7179 u10 10) u74 74),Z1653,Z1653⟩,(R (R u116 Z2697 116) u124 124),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4755 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1123 85),Z6551,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1995 101),Z7691,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z424 1),(R Z4917 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1388 91),Z6788,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u37 Z2284 37),Z3496⟩,⟨⟨(R Z718 u74 74),Z5966,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1547,Z6996,Z1547,Z1547⟩,(R (R Z2461 u44 44) u64 64),Z3757⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6190 u10 10) u74 74),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1761,(R (R Z7238 u10 10) u74 74),Z1761,Z1761⟩,(R u55 (R (R Z2832 u39 39) u53 53) 55),(R (R Z4009 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4787 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1186 85),Z6608,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u57 Z2070 57),(R u128 Z3292 128)⟩,⟨⟨Z570,(R Z5294 u56 56),Z570,Z570⟩,⟨(R u91 Z1423 91),Z6851,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 Z2322 101),Z3591⟩,⟨⟨Z747,Z6006,Z747,Z747⟩,⟨(R u91 Z1584 91),Z7056,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u108 Z2479 108),Z3816⟩,⟨⟨(R u27 Z941 27),(R (R Z6214 u10 10) u74 74),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1819,Z7299,Z1819,Z1819⟩,(R u121 Z2943 121),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4811 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1250 u72 72),(R (R Z6731 u10 10) u74 74),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2148,Z3322⟩,⟨⟨Z640,Z5366,Z640,Z640⟩,⟨(R u85 Z1493 85),(R (R Z6906 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2376,Z3644⟩,⟨⟨Z772,Z6056,Z772,Z772⟩,⟨(R Z1631 u64 64),Z7118,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u116 Z2581 116),Z3862⟩,⟨⟨(R u18 Z1003 18),Z6313,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u116 Z1854 116),Z7365,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2981 121),Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4353 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 Z1025 116),Z6329,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1859 108),Z7425,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z193 u72 72),(R (R Z4838 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6738,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2168 u74 74),Z3353⟩,⟨⟨(R Z665 u69 69),Z5401,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1504,(R (R Z6912 u10 10) u74 74),Z1504,Z1504⟩,Z2381,Z3658⟩,⟨⟨Z777,Z6065,Z777,Z777⟩,⟨Z1640,Z7131,Z1640,Z1640⟩,(R u116 Z2630 116),Z3873⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4724 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z6536,Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z7643,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z300,(R (R Z4876 u8 8) u72 72),Z300,Z300⟩,⟨(R u27 Z1365 27),Z6769,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 Z2264 108),Z3441⟩,⟨⟨(R Z694 u10 10),Z5954,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1531,Z6972,Z1531,Z1531⟩,Z2431,Z3722⟩,⟨⟨Z809,Z6133,Z809,Z809⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7192 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u54 Z2771 54),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4762 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z6572,Z1148,Z1148⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z7742,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u27 Z522 27),(R Z5085 u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),Z6824,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u37 Z2294 37),Z3548⟩,⟨⟨(R Z723 u74 74),Z5972,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1553,Z7011,Z1553,Z1553⟩,(R u128 (R u108 Z2467 108) 128),Z3764⟩,⟨⟨(R u18 Z894 18),(R (R Z6197 u10 10) u74 74),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1775,(R (R Z7248 u10 10) u74 74),Z1775,Z1775⟩,(R u57 Z2929 57),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4796 u8 8) u72 72) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1212,Z6713,Z1212,Z1212⟩,(R u121 Z2096 121),(R u128 Z3306 128)⟩,⟨⟨Z596,Z5340,Z596,Z596⟩,⟨Z1447,Z6885,Z1447,Z1447⟩,Z2335,Z3614⟩,⟨⟨Z755,(R (R Z6033 u10 10) u74 74),Z755,Z755⟩,⟨(R u91 Z1592 91),Z7071,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2516 121),Z3824⟩,⟨⟨(R u91 Z967 91),Z6261,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1842 u44 44) u52 52),Z7337,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z2948 57),Z4181⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4448,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u116 Z1035 116),Z6464,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1863 116),Z7434,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z247,(R (R Z4853 u8 8) u72 72),Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6748 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2198 108),Z3375⟩,⟨⟨(R Z670 u69 69),Z5431,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1510,Z6922,Z1510,Z1510⟩,Z2388,Z3668⟩,⟨⟨Z784,Z6077,Z784,Z784⟩,⟨Z1646,Z7140,Z1646,Z1646⟩,(R u116 Z2680 116),Z3879⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4744 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,Z6540,Z1109,Z1109⟩,⟨(R u101 Z1935 101),Z7652,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z346,(R (R (R Z4886 u8 8) u72 72) u124 124),Z346,Z346⟩,⟨(R u91 Z1380 91),Z6774,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R u108 Z2272 108) u124 124),Z3456⟩,⟨⟨Z705,Z5958,Z705,Z705⟩,⟨Z1537,Z6977,Z1537,Z1537⟩,Z2435,Z3743⟩,⟨⟨(R Z825 u72 72),Z6146,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1712,(R (R Z7197 u10 10) u74 74),Z1712,Z1712⟩,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R (R Z3991 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4769 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u55 Z1167 55),Z6580,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2058,Z7771,Z2058,Z2058⟩,Z3211⟩,⟨⟨(R u91 Z548 91),Z5100,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),Z6834,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u101 Z2307 101),Z3569⟩,⟨⟨Z728,Z5993,Z728,Z728⟩,⟨(R u27 Z1560 27),(R (R Z7041 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u128 Z2471 128),Z3787⟩,⟨⟨(R u18 Z901 18),(R (R Z6201 u10 10) u74 74),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1799,(R (R Z7257 u10 10) u74 74),Z1799,Z1799⟩,(R u121 Z2934 121),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4802 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6719,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2117,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u108 Z609 108),Z5350,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u85 Z1475 85),Z6892,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2348,Z3632⟩,⟨⟨Z761,Z6038,Z761,Z761⟩,⟨Z1606,Z7076,Z1606,Z1606⟩,(R u54 Z2547 54),Z3835⟩,⟨⟨(R u91 Z980 91),Z6274,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 Z1847 116),Z7347,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2952 57),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4573 u56 56),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1073 85),Z6496,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1890 101),Z7445,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z272 u38 38),(R (R Z4858 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1330 u10 10),(R (R Z6754 u10 10) u74 74),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u108 Z2205 108),Z3382⟩,⟨⟨Z675,(R (R Z5503 u56 56) u124 124),Z675,Z675⟩,⟨Z1516,Z6927,Z1516,Z1516⟩,Z2398,Z3691⟩,⟨⟨Z793,Z6082,Z793,Z793⟩,⟨(R u128 Z1650 128),(R (R Z7176 u10 10) u74 74),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R (R u116 Z2694 116) u124 124),Z3883⟩⟩,⟨⟨⟨Z35,(R (R Z4751 u8 8) u72 72),Z35,Z35⟩,⟨(R u54 (R u18 Z1113 18) 54),Z6548,(R u54 (R u18 Z1113 18) 54),(R u54 (R u18 Z1113 18) 54)⟩,⟨(R u101 Z1985 101),Z7662,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u54 Z3166 54)⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u91 Z1384 91),Z6784,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2276,Z3489⟩,⟨⟨Z712,(R (R Z5963 u10 10) u74 74),Z712,Z712⟩,⟨Z1544,Z6992,Z1544,Z1544⟩,Z2450,Z3750⟩,⟨⟨(R Z829 u72 72),(R (R Z6174 u10 10) u74 74),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1737 u38 38),(R (R Z7230 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R u55 (R (R Z2829 u39 39) u53 53) 55) u56 56),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1177 85),Z6584,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R Z2062 u72 72),(R u128 Z3241 128)⟩,⟨⟨(R u91 Z558 91),(R Z5179 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1404 27),Z6843,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u101 Z2316 101),Z3578⟩,⟨⟨Z735,Z5998,Z735,Z735⟩,⟨(R u27 Z1571 27),(R (R Z7045 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u128 Z2475 128),Z3811⟩,⟨⟨(R u18 Z908 18),(R (R Z6209 u10 10) u74 74),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1815,(R (R Z7267 u10 10) u74 74),Z1815,Z1815⟩,(R u121 Z2940 121),(R (R (R Z4036 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4807 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1240,Z6723,Z1240,Z1240⟩,(R (R Z2141 u10 10) u44 44),Z3317⟩,⟨⟨Z618,(R Z5360 u124 124),Z618,Z618⟩,⟨Z1483,(R (R Z6901 u10 10) u74 74),Z1483,Z1483⟩,(R Z2354 u38 38),Z3639⟩,⟨⟨Z768,Z6042,Z768,Z768⟩,⟨(R Z1628 u64 64),Z7110,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u54 (R u18 Z2559 18) 54),Z3859⟩,⟨⟨Z995,Z6310,Z995,Z995⟩,⟨Z1851,Z7357,Z1851,Z1851⟩,(R u121 Z2978 121),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6512,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z7455,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4867 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1356 u74 74),(R (R Z6759 u10 10) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u108 Z2253 108),Z3388⟩,⟨⟨Z685,(R Z5803 u56 56),Z685,Z685⟩,⟨Z1521,Z6938,Z1521,Z1521⟩,Z2421,Z3708⟩,⟨⟨(R Z802 u8 8),Z6110,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7180 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R u116 Z2698 116) u124 124),(R (R Z3977 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4757 u8 8) u72 72),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u85 Z1124 85),Z6552,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1997 101),Z7699,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u65 Z443 65),Z5067,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),Z6819,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u37 Z2285 37),Z3512⟩,⟨⟨(R Z719 u74 74),Z5968,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1548,Z7001,Z1548,Z1548⟩,(R u108 Z2462 108),Z3758⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6193 u10 10) u74 74),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1762,(R (R Z7239 u10 10) u74 74),Z1762,Z1762⟩,(R u128 (R u116 Z2902 116) 128),(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4788 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1188 85),Z6610,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u57 Z2074 57),(R u128 Z3298 128)⟩,⟨⟨Z582,Z5314,Z582,Z582⟩,⟨(R u91 Z1425 91),Z6857,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2329,Z3593⟩,⟨⟨Z751,Z6009,Z751,Z751⟩,⟨(R u91 Z1585 91),Z7058,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u128 (R u108 Z2480 108) 128),Z3817⟩,⟨⟨(R u27 Z945 27),Z6254,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1822,Z7301,Z1822,Z1822⟩,(R u121 Z2944 121),(R (R Z4045 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4815 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1251 u72 72),Z6732,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u108 Z2154 108),Z3339⟩,⟨⟨Z643,(R Z5370 u124 124),Z643,Z643⟩,⟨Z1496,(R (R Z6907 u10 10) u74 74),Z1496,Z1496⟩,Z2377,Z3645⟩,⟨⟨Z773,Z6058,Z773,Z773⟩,⟨(R Z1632 u64 64),Z7119,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R (R Z2592 u82 82) u118 118),Z3863⟩,⟨⟨Z1006,Z6314,Z1006,Z1006⟩,⟨(R u108 Z1855 108),Z7371,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2982 121),Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4355 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,Z6332,Z1032,Z1032⟩,⟨(R u116 Z1860 116),Z7426,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6739,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2170,Z3359⟩,⟨⟨(R Z666 u69 69),(R Z5415 u124 124),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1505,Z6917,Z1505,Z1505⟩,Z2382,Z3661⟩,⟨⟨Z778,Z6066,Z778,Z778⟩,⟨(R u128 Z1641 128),Z7132,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R Z2646 u119 119),Z3874⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4733 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1106 18),Z6537,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7644,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R (R Z4879 u8 8) u56 56) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u27 Z1377 27),Z6770,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u108 Z2267 108),Z3443⟩,⟨⟨Z699,Z5955,Z699,Z699⟩,⟨Z1532,Z6973,Z1532,Z1532⟩,Z2432,Z3724⟩,⟨⟨Z815,Z6134,Z815,Z815⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7193 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R u54 (R (R Z2774 u38 38) u53 53) 54) u56 56),(R (R Z3985 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u55 Z1155 55),Z6577,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z7743,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u27 Z531 27),Z5086,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,Z6829,Z1394,Z1394⟩,(R u37 Z2296 37),Z3550⟩,⟨⟨Z724,Z5982,Z724,Z724⟩,⟨(R u27 Z1554 27),Z7022,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u108 Z2468 108),Z3774⟩,⟨⟨(R u18 Z896 18),(R (R Z6198 u10 10) u74 74),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R Z1787 u39 39),(R (R Z7249 u10 10) u74 74),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u121 Z2930 121),(R (R Z4021 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4797 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1223 u56 56),(R (R Z6714 u10 10) u74 74),(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u121 Z2102 121),(R u128 Z3310 128)⟩,⟨⟨(R u108 Z598 108),Z5341,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1468 u21 21),Z6886,(R Z1468 u21 21),(R Z1468 u21 21)⟩,Z2341,Z3616⟩,⟨⟨Z758,(R (R Z6034 u10 10) u74 74),Z758,Z758⟩,⟨(R u91 Z1596 91),Z7072,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2525 121),Z3825⟩,⟨⟨(R u91 Z970 91),Z6262,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1843 u44 44) u52 52),Z7338,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u57 Z2949 57),Z4183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4503 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1036 u82 82),Z6473,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7435,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4854 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6749 u10 10) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2200 108),Z3376⟩,⟨⟨Z671,Z5441,Z671,Z671⟩,⟨Z1512,Z6923,Z1512,Z1512⟩,Z2389,Z3670⟩,⟨⟨Z787,Z6078,Z787,Z787⟩,⟨(R u128 Z1647 128),Z7146,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u116 Z2685 116),Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4748 u8 8) u72 72) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u54 Z1110 54),Z6545,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u101 Z1936 101),Z7654,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4887 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1381 91),Z6781,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R u108 Z2273 108) u124 124),Z3463⟩,⟨⟨Z706,Z5959,Z706,Z706⟩,⟨Z1538,Z6982,Z1538,Z1538⟩,Z2437,Z3746⟩,⟨⟨Z826,Z6148,Z826,Z826⟩,⟨Z1726,(R (R Z7227 u10 10) u74 74),Z1726,Z1726⟩,(R (R u54 (R Z2779 u38 38) 54) u56 56),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4771 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u55 Z1168 55),Z6581,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R Z2059 u72 72),Z7782,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u55 Z3225 55)⟩,⟨⟨(R u91 Z550 91),Z5150,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),Z6839,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u101 Z2310 101),Z3572⟩,⟨⟨Z729,Z5994,Z729,Z729⟩,⟨(R u27 Z1565 27),(R (R Z7042 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u108 Z2472 108),Z3789⟩,⟨⟨(R u18 Z904 18),(R (R Z6202 u10 10) u74 74),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1812,(R (R Z7259 u10 10) u74 74),Z1812,Z1812⟩,(R u121 Z2935 121),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4803 u8 8) u72 72),Z141,Z141⟩,⟨Z1232,Z6720,Z1232,Z1232⟩,Z2122,(R u128 Z3314 128)⟩,⟨⟨(R u108 Z610 108),Z5351,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1476,Z6893,Z1476,Z1476⟩,(R Z2350 u38 38),Z3633⟩,⟨⟨Z764,Z6039,Z764,Z764⟩,⟨Z1614,Z7077,Z1614,Z1614⟩,(R u54 (R u18 Z2548 18) 54),Z3841⟩,⟨⟨(R u91 Z982 91),Z6305,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1848,Z7353,Z1848,Z1848⟩,(R u57 Z2953 57),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1077 85),Z6498,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1891 101),Z7447,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z290,(R (R Z4861 u8 8) u72 72),Z290,Z290⟩,⟨Z1346,(R (R Z6755 u10 10) u74 74),Z1346,Z1346⟩,Z2207,Z3384⟩,⟨⟨Z679,(R Z5639 u56 56),Z679,Z679⟩,⟨Z1518,Z6934,Z1518,Z1518⟩,Z2401,Z3692⟩,⟨⟨Z796,Z6084,Z796,Z796⟩,⟨(R u128 Z1651 128),(R (R Z7177 u10 10) u74 74),(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R (R u116 Z2695 116) u124 124),Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4752 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u54 (R u18 Z1114 18) 54),Z6549,(R u54 (R u18 Z1114 18) 54),(R u54 (R u18 Z1114 18) 54)⟩,⟨(R u101 Z1986 101),Z7673,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u54 Z3175 54)⟩,⟨⟨(R Z352 u69 69),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u124 124),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1385 91),Z6785,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u37 Z2278 37),Z3491⟩,⟨⟨Z713,(R (R Z5964 u10 10) u74 74),Z713,Z713⟩,⟨Z1545,Z6993,Z1545,Z1545⟩,(R (R Z2458 u44 44) u64 64),Z3755⟩,⟨⟨Z830,(R (R Z6186 u10 10) u74 74),Z830,Z830⟩,⟨Z1759,(R (R Z7232 u10 10) u74 74),Z1759,Z1759⟩,(R (R u55 (R (R Z2830 u39 39) u53 53) 55) u56 56),(R (R Z4007 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4784 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,Z6605,Z1180,Z1180⟩,(R Z2063 u72 72),(R u128 Z3247 128)⟩,⟨⟨Z560,(R Z5188 u56 56),Z560,Z560⟩,⟨(R u91 Z1421 91),Z6848,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2317 101),Z3579⟩,⟨⟨Z739,Z6000,Z739,Z739⟩,⟨(R u27 Z1572 27),(R (R Z7047 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u128 Z2477 128),Z3813⟩,⟨⟨(R u18 Z909 18),(R (R Z6210 u10 10) u74 74),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1817,(R (R Z7278 u10 10) u74 74),Z1817,Z1817⟩,(R u121 Z2941 121),(R (R (R Z4039 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1248 u72 72),Z6725,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u108 Z2144 108),Z3319⟩,⟨⟨Z622,Z5361,Z622,Z622⟩,⟨(R u85 Z1487 85),(R (R Z6902 u10 10) u74 74),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2355 u38 38),Z3641⟩,⟨⟨Z770,Z6044,Z770,Z770⟩,⟨(R Z1629 u64 64),Z7112,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u54 (R u18 Z2560 18) 54),Z3860⟩,⟨⟨(R u18 Z1000 18),Z6311,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7362,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2979 121),(R Z4301 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4684 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6533,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z7462,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4869 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1357 u74 74) u82 82),Z6764,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,(R u108 Z2256 108),Z3390⟩,⟨⟨Z686,(R Z5858 u56 56),Z686,Z686⟩,⟨Z1525,Z6940,Z1525,Z1525⟩,Z2427,Z3716⟩,⟨⟨(R Z803 u8 8),Z6126,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7182 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R u116 Z2699 116) u124 124),(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4758 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1129 85),Z6569,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1999 101),Z7733,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u65 Z450 65),Z5075,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),Z6820,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u37 Z2287 37),Z3545⟩,⟨⟨(R Z720 u74 74),Z5969,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1549,Z7003,Z1549,Z1549⟩,Z2463,Z3760⟩,⟨⟨(R u18 Z884 18),(R (R Z6194 u10 10) u74 74),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1763,(R (R Z7240 u10 10) u74 74),Z1763,Z1763⟩,(R u128 (R u116 Z2903 116) 128),(R (R Z4013 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4792 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1199 u119 119),Z6653,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u57 Z2076 57),(R u128 Z3299 128)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z5315,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1426 91),Z6858,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2330,Z3596⟩,⟨⟨Z752,Z6010,Z752,Z752⟩,⟨(R u91 Z1586 91),Z7059,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u128 Z2481 128),Z3818⟩,⟨⟨(R u27 Z947 27),Z6256,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1825,Z7333,Z1825,Z1825⟩,(R u121 Z2945 121),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4822 u8 8) u56 56) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1252 u72 72),Z6733,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u108 Z2155 108),Z3341⟩,⟨⟨Z647,Z5371,Z647,Z647⟩,⟨Z1500,(R (R Z6908 u10 10) u74 74),Z1500,Z1500⟩,Z2378,Z3652⟩,⟨⟨Z774,Z6060,Z774,Z774⟩,⟨Z1634,Z7122,Z1634,Z1634⟩,Z2594,Z3864⟩,⟨⟨(R Z1014 u52 52),Z6318,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1856 116),Z7372,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 (R u27 Z3003 27) 57),Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4363,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1033 116),Z6456,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7428,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z4846 u8 8) u72 72) u124 124),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6742,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2193 u44 44),Z3372⟩,⟨⟨(R Z668 u69 69),(R Z5416 u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1506,Z6920,Z1506,Z1506⟩,Z2385,Z3663⟩,⟨⟨Z781,Z6068,Z781,Z781⟩,⟨(R u128 Z1642 128),Z7137,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u116 Z2674 116),Z3875⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4739 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1107 18),Z6538,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1932 101),Z7646,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4884 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u91 Z1378 91),Z6771,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R u108 Z2270 108) u124 124),Z3446⟩,⟨⟨Z700,Z5956,Z700,Z700⟩,⟨Z1535,Z6974,Z1535,Z1535⟩,Z2433,Z3741⟩,⟨⟨Z816,Z6135,Z816,Z816⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7194 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R u54 (R (R Z2776 u38 38) u53 53) 54) u56 56),(R (R Z3987 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z4766 u8 8) u72 72),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u55 Z1157 55),Z6578,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z7754,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,Z3203⟩,⟨⟨(R u91 Z544 91),Z5089,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),Z6830,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2299,Z3551⟩,⟨⟨Z726,Z5986,Z726,Z726⟩,⟨(R u27 Z1558 27),(R (R Z7037 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u128 Z2469 128),Z3784⟩,⟨⟨(R u18 Z898 18),(R (R Z6199 u10 10) u74 74),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1788 u39 39),(R (R Z7251 u10 10) u74 74),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u121 Z2931 121),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4800 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6715,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u121 Z2106 121),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R u108 Z600 108),Z5345,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1469 u21 21),Z6889,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2342,Z3619⟩,⟨⟨Z759,(R (R Z6036 u10 10) u74 74),Z759,Z759⟩,⟨(R u91 Z1597 91),Z7073,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2537,Z3830⟩,⟨⟨(R u91 Z971 91),Z6263,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7343,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2950 57),(R Z4239 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4508,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1070 85),Z6475,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R (R u37 Z1888 37) u38 38) u39 39) u53 53),Z7438,(R (R (R (R u37 Z1888 37) u38 38) u39 39) u53 53),(R (R (R (R u37 Z1888 37) u38 38) u39 39) u53 53)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4855 u8 8) u56 56) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6752 u10 10) u74 74),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2201 108),Z3378⟩,⟨⟨Z673,Z5452,Z673,Z673⟩,⟨Z1513,Z6924,Z1513,Z1513⟩,Z2392,Z3689⟩,⟨⟨Z789,Z6080,Z789,Z789⟩,⟨(R u128 Z1648 128),Z7158,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u116 Z2686 116),Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4749 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u54 Z1111 54),Z6546,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u101 Z1938 101),Z7655,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z3155⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R (R Z4890 u8 8) u56 56) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u91 Z1382 91),Z6782,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R u108 Z2274 108) u124 124),Z3472⟩,⟨⟨Z707,(R (R Z5961 u10 10) u74 74),Z707,Z707⟩,⟨Z1539,Z6983,Z1539,Z1539⟩,Z2439,Z3747⟩,⟨⟨(R Z827 u72 72),Z6150,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1734 u38 38),(R (R Z7228 u10 10) u74 74),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u55 Z2824 55),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4772 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1175 85),Z6582,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2060 u72 72),Z7803,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u91 Z554 91),(R Z5174 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),Z6840,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u101 Z2311 101),Z3575⟩,⟨⟨Z732,Z5995,Z732,Z732⟩,⟨(R u27 Z1566 27),(R (R Z7043 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u128 (R u108 Z2473 108) 128),Z3791⟩,⟨⟨(R u18 Z905 18),(R (R Z6203 u10 10) u74 74),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1813,(R (R Z7260 u10 10) u74 74),Z1813,Z1813⟩,(R u121 Z2936 121),(R (R (R Z4033 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨Z161,(R (R Z4804 u8 8) u72 72),Z161,Z161⟩,⟨Z1234,Z6721,Z1234,Z1234⟩,Z2134,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R u108 Z611 108),Z5352,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u85 Z1481 85),Z6895,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R Z2351 u38 38),Z3635⟩,⟨⟨Z765,Z6040,Z765,Z765⟩,⟨Z1620,Z7108,Z1620,Z1620⟩,(R u18 Z2551 18),Z3854⟩,⟨⟨Z989,Z6308,Z989,Z989⟩,⟨(R u108 Z1849 108),Z7354,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2954 57),Z4269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4657 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1083 85),Z6500,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1892 101),Z7448,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z293,(R (R (R Z4864 u8 8) u56 56) u72 72),Z293,Z293⟩,⟨(R (R Z1354 u74 74) u82 82),(R (R Z6756 u10 10) u74 74),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,Z2222,Z3385⟩,⟨⟨Z680,(R Z5694 u56 56),Z680,Z680⟩,⟨Z1519,Z6935,Z1519,Z1519⟩,(R Z2404 u39 39),Z3694⟩,⟨⟨(R Z799 u8 8),(R (R Z6102 u10 10) u74 74),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u128 Z1652 128),(R (R Z7178 u10 10) u74 74),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u116 Z2696 116),(R (R Z3975 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4753 u8 8) u72 72),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u54 Z1115 54),Z6550,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u101 Z1988 101),Z7688,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u54 Z3178 54)⟩,⟨⟨Z406,(R (R (R Z4899 u8 8) u56 56) u72 72),Z406,Z406⟩,⟨(R u91 Z1387 91),Z6787,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u37 Z2281 37),Z3495⟩,⟨⟨Z717,Z5965,Z717,Z717⟩,⟨Z1546,Z6995,Z1546,Z1546⟩,(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R (R Z6188 u10 10) u74 74),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1760,(R (R Z7233 u10 10) u74 74),Z1760,Z1760⟩,(R (R u55 (R Z2831 u39 39) 55) u56 56),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4786 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1182,Z6607,Z1182,Z1182⟩,(R u57 Z2067 57),(R Z3263 u119 119)⟩,⟨⟨Z565,Z5206,Z565,Z565⟩,⟨(R u91 Z1422 91),Z6850,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u101 Z2320 101),Z3589⟩,⟨⟨Z742,Z6005,Z742,Z742⟩,⟨(R u91 Z1580 91),(R (R Z7048 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u128 (R u108 Z2478 108) 128),Z3814⟩,⟨⟨(R u27 Z938 27),(R (R Z6212 u10 10) u74 74),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1818,Z7296,Z1818,Z1818⟩,(R u121 Z2942 121),(R (R (R Z4040 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4810 u8 8) u72 72) u124 124),Z187,Z187⟩,⟨Z1249,Z6726,Z1249,Z1249⟩,(R u108 Z2145 108),Z3321⟩,⟨⟨Z631,Z5362,Z631,Z631⟩,⟨(R u85 Z1488 85),(R (R Z6905 u10 10) u74 74),(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2374,Z3642⟩,⟨⟨Z771,Z6054,Z771,Z771⟩,⟨(R Z1630 u64 64),Z7113,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u116 Z2570 116),Z3861⟩,⟨⟨(R u18 Z1001 18),Z6312,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u108 Z1853 108),Z7364,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2980 121),(R Z4303 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6534,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z7463,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4872 u8 8) u56 56) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1358 u74 74) u82 82),Z6767,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,(R u108 Z2258 108),Z3433⟩,⟨⟨Z687,Z5923,Z687,Z687⟩,⟨Z1527,Z6941,Z1527,Z1527⟩,Z2429,Z3718⟩,⟨⟨Z804,Z6130,Z804,Z804⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7190 u10 10) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u101 (R u85 Z2745 85) 101),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4759 u8 8) u72 72),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1135,Z6570,Z1135,Z1135⟩,⟨Z2011,Z7735,Z2011,Z2011⟩,Z3194⟩,⟨⟨(R Z455 u74 74),Z5076,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1391 91),Z6821,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u37 Z2290 37),Z3546⟩,⟨⟨Z721,Z5970,Z721,Z721⟩,⟨Z1550,Z7004,Z1550,Z1550⟩,Z2465,Z3762⟩,⟨⟨(R u18 Z887 18),(R (R Z6195 u10 10) u74 74),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1765,(R (R Z7242 u10 10) u74 74),Z1765,Z1765⟩,(R u116 Z2904 116),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4793 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z6654,Z1201,Z1201⟩,(R u57 Z2083 57),(R u128 Z3304 128)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5316,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1428 91),Z6869,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2332,Z3603⟩,⟨⟨Z753,Z6030,Z753,Z753⟩,⟨(R u91 Z1590 91),Z7060,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2490 57),Z3820⟩,⟨⟨(R u27 Z954 27),Z6258,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1831,Z7334,Z1831,Z1831⟩,Z2946,Z4132⟩⟩,⟨⟨⟨Z191,(R (R Z4827 u8 8) u72 72),Z191,Z191⟩,⟨(R Z1253 u72 72),Z6736,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u108 Z2157 108),Z3351⟩,⟨⟨Z656,Z5372,Z656,Z656⟩,⟨Z1501,(R (R Z6909 u10 10) u74 74),Z1501,Z1501⟩,Z2379,Z3653⟩,⟨⟨Z775,Z6062,Z775,Z775⟩,⟨Z1635,Z7128,Z1635,Z1635⟩,(R Z2618 u52 52),Z3866⟩,⟨⟨Z1021,Z6325,Z1021,Z1021⟩,⟨Z1857,Z7383,Z1857,Z1857⟩,(R u57 (R u27 Z3012 27) 57),Z4344⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28346 ok28346)
