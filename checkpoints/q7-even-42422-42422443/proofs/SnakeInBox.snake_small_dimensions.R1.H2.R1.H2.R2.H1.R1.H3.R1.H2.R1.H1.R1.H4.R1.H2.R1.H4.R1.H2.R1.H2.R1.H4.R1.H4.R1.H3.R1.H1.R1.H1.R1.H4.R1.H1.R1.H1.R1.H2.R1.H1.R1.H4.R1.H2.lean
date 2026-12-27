import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s27163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 1144001177240715294) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 990866690986868744) (lf 1581121) (lf 1581121)) (lf 139104127590605)) (node (node (lf 11610988677) (lf 3482023) (lf 11610988677) (lf 11610988677)) (node (lf 101716168319113) (lf 1080966175753977886) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714383) (lf 693632413309550606) (lf 16040714383) (lf 16040714383)) (lf 8121131061)) (node (node (lf 1677910023) (lf 1135014319085289502) (lf 1677910023) (lf 1677910023)) (node (lf 11215908654132681343016) (lf 9298185939426093072448) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725718605909) (lf 792718202181648410) (lf 68725718605909) (lf 68725718605909)) (lf 1153060609606975708)) (node (node (lf 121506572181645) (lf 1035944475614822484) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515577) (lf 573491) (lf 1515577) (lf 1515577)) (node (lf 141302345490593) (lf 8781650068370359042084) (lf 141302345490593) (lf 141302345490593)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 837768497206870068) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231119008) (lf 8781289767206029213708) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13503584176538449985582)) (node (node (lf 9597722761) (lf 3416479) (lf 9597722761) (lf 9597722761)) (node (lf 3288703013) (lf 6862999537914772619308) (lf 3288703013) (lf 3288703013)) (node (lf 14295916693) (lf 78070694854670) (lf 14295916693) (lf 14295916693)) (lf 1040503)) (node (node (lf 18143619768329) (lf 954870334929666092) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 12013600776) (lf 132504104607917) (lf 132504104607917)) (node (lf 8265136760400524181660) (lf 1153006175592775706) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358887615)) (node (node (lf 52228882915351) (lf 1035953271707844708) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526425) (lf 129749620490291) (lf 12953526425) (lf 12953526425)) (node (lf 7315693605) (lf 130853695766576) (lf 7315693605) (lf 7315693605)) (lf 3178773))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 1116998271174115392) (lf 125905692565637) (lf 125905692565637)) (node (lf 876623) (lf 8191093036038052151308) (lf 876623) (lf 876623)) (lf 132507192107185)) (node (node (lf 1812111379) (lf 878304192119652376) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 9371954890327439704108) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711868629) (lf 8707863079980758712334) (lf 16711868629) (lf 16711868629)) (lf 2056315)) (node (node (lf 101715094446217) (lf 1135014320159031342) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557072917) (lf 81369229582356) (lf 3557072917) (lf 3557072917)) (node (lf 105785658228184424664121374) (lf 999887084515360800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889590881)) (node (node (lf 122606218076311) (lf 810733705034629144) (lf 122606218076311) (lf 122606218076311)) (node (lf 8389091381) (lf 630578719991365640) (lf 8389091381) (lf 8389091381)) (node (lf 1108016365720846502) (lf 15838576710) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440927))) (node (node (node (lf 747680011046158471) (lf 3359079) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11745419399) (lf 1144050655263965304) (lf 11745419399) (lf 11745419399)) (node (lf 14832738445) (lf 999876089399083020) (lf 14832738445) (lf 14832738445)) (lf 2056437)) (node (node (lf 10182981059645083369476) (lf 116561320050772) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11879702671) (lf 7896071253637961613364) (lf 11879702671) (lf 11879702671)) (node (lf 6376104027) (lf 1071938082557181972) (lf 6376104027) (lf 6376104027)) (lf 8658067573)) (node (node (lf 102815008776339) (lf 131954483085370) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123072213014) (lf 90164651515940) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329681) (lf 8781442902787499622436) (lf 70925010329681) (lf 70925010329681)) (lf 141304224751809)) (node (node (lf 53330676293657) (lf 8412553050711841521688) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341807) (lf 720650712538939400) (lf 4228341807) (lf 4228341807)) (node (lf 1925347) (lf 15972810832) (lf 1925347) (lf 1925347)) (lf 3522857)))) (node (node (node (node (lf 90119) (lf 3277117) (lf 90119) (lf 90119)) (node (lf 15101075617) (lf 1035920283741765672) (lf 15101075617) (lf 15101075617)) (node (lf 4362477601) (lf 1071931485487497224) (lf 4362477601) (lf 4362477601)) (lf 9298240007368016167084)) (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 828759099802173576) (lf 9371954882630858309662) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167571) (lf 87970459942926) (lf 5839167571) (lf 5839167571)) (lf 7852433461)) (node (node (lf 5838725143) (lf 878307491728326696) (lf 5838725143) (lf 5838725143)) (node (lf 1369129474381414440) (lf 9372081002112122585152) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1567320846489067610) (lf 84667764621338) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 2089087)) (node (node (lf 990878240020267148) (lf 1144030866671910996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8120639541) (lf 140749501890630) (lf 8120639541) (lf 8120639541)) (node (lf 17248821409) (lf 11811733552) (lf 17248821409) (lf 17248821409)) (lf 3211529))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1008905283047260212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 6493947545257412608012) (lf 1728707) (lf 1728707)) (lf 132507192058031)) (node (node (lf 11879440521) (lf 3441023) (lf 11879440521) (lf 11879440521)) (node (lf 7315267629) (lf 9371756731943835041836) (lf 7315267629) (lf 7315267629)) (node (lf 16443416725) (lf 1062927584633339918) (lf 16443416725) (lf 16443416725)) (lf 2089207)) (node (node (lf 10330320810210796666888) (lf 131954482970668) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16174686377) (lf 135799081926668) (lf 16174686377) (lf 16174686377)) (node (lf 9298167940976408625308) (lf 738678305187987488) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445881521099734106334)) (node (node (lf 86440483642843358226989070) (lf 1144039662764933220) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16711622809) (lf 130849266335795) (lf 16711622809) (lf 16711622809)) (node (lf 134706081079461) (lf 655430) (lf 134706081079461) (lf 134706081079461)) (lf 3375385))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 1135023664799907924) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695949) (lf 792710504929165324) (lf 1695949) (lf 1695949)) (lf 132507124990128)) (node (node (lf 10403094675) (lf 1008913529116033048) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693858444) (lf 7084360467899201519662) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711868569) (lf 84672327663636) (lf 16711868569) (lf 16711868569)) (lf 8523833403)) (node (node (lf 12416458905) (lf 1008913530995081268) (lf 12416458905) (lf 12416458905)) (node (lf 828761849185206420) (lf 738675004706947098) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 140202699612319) (lf 1153009474127659040) (lf 140202699612319) (lf 140202699612319)) (lf 14167680482238421270592)) (node (node (lf 122606218043535) (lf 131951865561112) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140525) (lf 6493893499862860808200) (lf 8389140525) (lf 8389140525)) (node (lf 7449976939) (lf 1153051255569743942) (lf 7449976939) (lf 7449976939)) (lf 3277089))) (node (node (node (lf 10268778631) (lf 3539303) (lf 10268778631) (lf 10268778631)) (node (lf 1384489) (lf 6641602572536254922782) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 1152998479011381260) (lf 5436465223) (lf 5436465223)) (lf 2056439)) (node (node (lf 99516339658901) (lf 136352529350776) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745419407) (lf 1080987067951611956) (lf 11745419407) (lf 11745419407)) (node (lf 6376087579) (lf 9932767252) (lf 6376087579) (lf 6376087579)) (lf 8389566573)) (node (node (lf 981886983952629915) (lf 954870336271843392) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515671) (lf 96761721282608) (lf 1515671) (lf 1515671)) (node (lf 53332555735073) (lf 11006427172) (lf 53332555735073) (lf 53332555735073)) (lf 141303956250817)) (node (node (lf 1297089473536073752) (lf 756691609286148126) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 8523341871) (lf 8781388844198808289288) (lf 8523341871) (lf 8523341871)) (node (lf 59930565189677) (lf 1153052355081388112) (lf 59930565189677) (lf 59930565189677)) (lf 3244337)))) (node (node (node (node (lf 9518673074317735018500) (lf 3440961) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 6644080675) (lf 864785696924631084) (lf 6644080675) (lf 6644080675)) (node (lf 70922862469153) (lf 122054918258696) (lf 70922862469153) (lf 70922862469153)) (lf 9298240007367613317292)) (node (node (lf 9961593097067773902854) (lf 3449251) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12550774947) (lf 6862972514117985091624) (lf 12550774947) (lf 12550774947)) (node (lf 1744981) (lf 8117306060842591354894) (lf 1744981) (lf 1744981)) (lf 16712114357)) (node (node (lf 10671546515) (lf 1026927928699289640) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 1144046261780856928) (lf 11879702697) (lf 11879702697)) (node (lf 139103053766869) (lf 1062934181703106586) (lf 139103053766869) (lf 139103053766869)) (lf 115457138711704186634747966)) (node (node (lf 18144022454287) (lf 1135024766928781398) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825541145) (lf 120954265763920) (lf 3825541145) (lf 3825541145)) (node (lf 15504023779) (lf 11811815472) (lf 15504023779) (lf 15504023779)) (lf 3260685))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130211) (lf 1144013271868620852) (lf 125905424130211) (lf 125905424130211)) (node (lf 178127595274244) (lf 720652910891106316) (lf 178127595274244) (lf 178127595274244)) (lf 140203773452463)) (node (node (lf 11879587981) (lf 3309953) (lf 11879587981) (lf 11879587981)) (node (lf 59926403915789) (lf 7822284272944942678060) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672278) (lf 999877188910710798) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1693423836756623476)) (node (node (lf 10330428900450345582600) (lf 878300895061114926) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 483379) (lf 78070694699022) (lf 483379) (lf 483379)) (node (lf 53332690001999) (lf 87966299504672) (lf 53332690001999) (lf 53332690001999)) (lf 9408965512754617893054)) (node (node (lf 88521357615255) (lf 136355549569144) (lf 88521357615255) (lf 88521357615255)) (node (lf 11585104751532957909018) (lf 140746078945331) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1099008066820260004) (lf 999920069864292422) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490073))) (node (node (node (lf 2617368583) (lf 3211615) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 131956428996704) (lf 1368103) (lf 1368103)) (node (lf 1695939) (lf 76971183226892) (lf 1695939) (lf 1695939)) (lf 974965)) (node (node (lf 14161240211) (lf 1116999920173121560) (lf 14161240211) (lf 14161240211)) (node (lf 34637904994319) (lf 1080969475362652206) (lf 34637904994319) (lf 34637904994319)) (node (lf 16711950489) (lf 792714902975676436) (lf 16711950489) (lf 16711950489)) (lf 16980598971)) (node (node (lf 32437673615379) (lf 1116999922052169780) (lf 32437673615379) (lf 32437673615379)) (node (lf 1098977826827436180) (lf 135800021450778) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9371954918371161194654) (lf 122056528871456) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304359002353)) (node (node (lf 8191210140627843104918) (lf 6862945483724127797272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1423205656265441324) (lf 8781289765007005958152) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 8255299691) (lf 1062970465587003472) (lf 8255299691) (lf 8255299691)) (lf 3195173))) (node (node (node (lf 106507) (lf 3260781) (lf 106507) (lf 106507)) (node (lf 26940786647049) (lf 1080958479172468766) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 8781650055176219508748) (lf 6375989319) (lf 6375989319)) (lf 2056371)) (node (node (lf 6641530511650192507012) (lf 878297595452440606) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452239) (lf 9298023806540972556346) (lf 16040452239) (lf 16040452239)) (node (lf 14832853203) (lf 120956211920916) (lf 14832853203) (lf 14832853203)) (lf 141304224768221)) (node (node (lf 88521223397517) (lf 1035935129564659776) (lf 88521223397517) (lf 88521223397517)) (node (lf 1466519) (lf 990888681219186736) (lf 1466519) (lf 1466519)) (node (lf 12987084341976450695200) (lf 999889283538616356) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9482770506747171569856)) (node (node (lf 10805829785) (lf 864778000343236638) (lf 10805829785) (lf 10805829785)) (node (lf 12953575583) (lf 8781442887394336833544) (lf 12953575583) (lf 12953575583)) (node (lf 1639378441399517228) (lf 9445732885811436437596) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 1859747) (lf 131952939335724) (lf 1859747) (lf 1859747)) (node (lf 141300197695649) (lf 639588117598289932) (lf 141300197695649) (lf 141300197695649)) (lf 69826438291535)) (node (node (lf 11745353871) (lf 3187075) (lf 11745353871) (lf 11745353871)) (node (lf 128655344124076) (lf 1080987067146305576) (lf 128655344124076) (lf 128655344124076)) (node (lf 6241820693) (lf 8117360104038119899150) (lf 6241820693) (lf 6241820693)) (lf 16443547861)) (node (node (lf 14429642887) (lf 1144021519011135528) (lf 14429642887) (lf 14429642887)) (node (lf 16174686383) (lf 74772159815688) (lf 16174686383) (lf 16174686383)) (node (lf 123709890928797) (lf 999883785980477466) (lf 123709890928797) (lf 123709890928797)) (lf 141304358985967)) (node (node (lf 34636831121423) (lf 131956429316192) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416622761) (lf 655411) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 120958090969136) (lf 1876069) (lf 1876069)) (lf 3211535))) (node (node (node (lf 172037) (lf 3342673) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 954868684588482624) (lf 125905692598437) (lf 125905692598437)) (node (lf 581641) (lf 6493992581253686394892) (lf 581641) (lf 581641)) (lf 9372026984762365821102)) (node (node (lf 96767761825932) (lf 878288798956634136) (lf 96767761825932) (lf 96767761825932)) (node (lf 15906250925) (lf 9298023798844391161900) (lf 15906250925) (lf 15906250925)) (node (lf 14967038103) (lf 1152999578523009038) (lf 14967038103) (lf 14967038103)) (lf 1693423836756623416)) (node (node (lf 10268893321) (lf 1008913530592428078) (lf 10268893321) (lf 10268893321)) (node (lf 1532083) (lf 9529876494) (lf 1532083) (lf 1532083)) (node (lf 69825498701855) (lf 1062937480237989920) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841345)) (node (node (lf 122606352326807) (lf 1144050657881211000) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362559541) (lf 14899634270) (lf 4362559541) (lf 4362559541)) (node (lf 13208400242012121219110) (lf 14898937926) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244315))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 11745435815) (lf 136355549249656) (lf 11745435815) (lf 11745435815)) (node (lf 1925315) (lf 1062926485121712140) (lf 1925315) (lf 1925315)) (lf 811091)) (node (node (lf 10182836929063844724740) (lf 107214061928494) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11142112670088899641358) (lf 7084387492795500675124) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 136353804877976) (lf 81369229738004) (lf 136353804877976) (lf 136353804877976)) (lf 16846119099)) (node (node (lf 10404369013426299748362) (lf 954870335869190202) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 417831) (lf 87966299349024) (lf 417831) (lf 417831)) (node (lf 1843297) (lf 792723699739787300) (lf 1843297) (lf 1843297)) (lf 141304358904033)) (node (node (lf 1318945) (lf 1080959578281459736) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 693629114103578632) (lf 4362592315) (lf 4362592315)) (node (lf 1941739) (lf 1062971565098647632) (lf 1941739) (lf 1941739)) (lf 3375401))) (node (node (node (lf 147335430619140) (lf 3211631) (lf 147335430619140) (lf 147335430619140)) (node (lf 10920724719606218145800) (lf 1080962877219045406) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6375989263) (lf 666610815545278478) (lf 6375989263) (lf 6375989263)) (lf 2007157)) (node (node (lf 7822230220957683957892) (lf 954870333990141982) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 1080981571198697536) (lf 1450033) (lf 1450033)) (node (lf 16846151899) (lf 720660608143589402) (lf 16846151899) (lf 16846151899)) (lf 141304224653533)) (node (node (lf 121506572230797) (lf 1144021520621748288) (lf 121506572230797) (lf 121506572230797)) (node (lf 1368215) (lf 5369282611) (lf 1368215) (lf 1368215)) (node (lf 141302345490653) (lf 1153011673150914596) (lf 141302345490653) (lf 141302345490653)) (lf 3162371)) (node (node (lf 10805813401) (lf 1035914786183626782) (lf 10805813401) (lf 10805813401)) (node (lf 17114325179) (lf 9127378952) (lf 17114325179) (lf 17114325179)) (node (lf 132507057823949) (lf 130856782774366) (lf 132507057823949) (lf 132507057823949)) (lf 3408183))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 90117) (lf 90117)) (node (lf 12953329817) (lf 783718704608559144) (lf 12953329817) (lf 12953329817)) (node (lf 4362592305) (lf 999873890375827464) (lf 4362592305) (lf 4362592305)) (lf 139104127590573)) (node (node (lf 11611119757) (lf 3359091) (lf 11611119757) (lf 11611119757)) (node (lf 101716705222793) (lf 8265006123018195828766) (lf 101716705222793) (lf 101716705222793)) (node (lf 130856783569038) (lf 84671925010446) (lf 130856783569038) (lf 130856783569038)) (lf 8389566565)) (node (node (lf 5838675991) (lf 1144021518340046878) (lf 5838675991) (lf 5838675991)) (node (lf 1369121227842879528) (lf 1117024661869101120) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 68725987057749) (lf 8191147086930162090010) (lf 68725987057749) (lf 68725987057749)) (lf 1153060609606910172)) (node (node (lf 720662262378037388) (lf 131955624009812) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362543157) (lf 1466438) (lf 4362543157) (lf 4362543157)) (node (lf 17248821469) (lf 96762392526896) (lf 17248821469) (lf 17248821469)) (lf 3358983))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 864790094971142196) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231053472) (lf 666609715362562060) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 13503584176538181550126)) (node (node (lf 10805698701) (lf 3441021) (lf 10805698701) (lf 10805698701)) (node (lf 26941055082509) (lf 7084360466799689891884) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785941) (lf 990869989521670158) (lf 121510330785941) (lf 121510330785941)) (lf 974951)) (node (node (lf 18143619751945) (lf 963877534184423468) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686381) (lf 16577003528) (lf 16174686381) (lf 16174686381)) (node (lf 9298167940976811344028) (lf 122056126218266) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358756543)) (node (node (lf 34636696870927) (lf 131956697751652) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711688377) (lf 129754385449040) (lf 16711688377) (lf 16711688377)) (node (lf 7852564517) (lf 140749300564016) (lf 7852564517) (lf 7852564517)) (lf 3195157))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 1135012669683630144) (lf 125906229436549) (lf 125906229436549)) (node (lf 647179) (lf 90169349013516) (lf 647179) (lf 647179)) (lf 141303419363505)) (node (node (lf 5570207763) (lf 878307490654584856) (lf 5570207763) (lf 5570207763)) (node (lf 130304007577765) (lf 1080989266438029356) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150809) (lf 8781650056275731136526) (lf 14430150809) (lf 14430150809)) (lf 8523849851)) (node (node (lf 10268876937) (lf 878304193998700596) (lf 10268876937) (lf 10268876937)) (node (lf 93091568007182266614972436) (lf 81371847065620) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 140202833862871) (lf 10738073632) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590849)) (node (node (lf 105014032031887) (lf 864776900563173400) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389091373) (lf 76974940848136) (lf 8389091373) (lf 8389091373)) (node (lf 135255434215590) (lf 15972810822) (lf 135255434215590) (lf 135255434215590)) (lf 3178785))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 1144052854287220860) (lf 15503581351) (lf 15503581351)) (node (lf 15906480269) (lf 9395896332) (lf 15906480269) (lf 15906480269)) (lf 2007267)) (node (node (lf 10182981059645284720644) (lf 123158389817440) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16040468655) (lf 1080969475765305396) (lf 16040468655) (lf 16040468655)) (node (lf 6241869851) (lf 1153002877057810452) (lf 6241869851) (lf 6241869851)) (lf 70926889492573)) (node (node (lf 120409073901723) (lf 1116999922454822970) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515699) (lf 90165322604580) (lf 1515699) (lf 1515699)) (node (lf 53332689952801) (lf 90165322760228) (lf 53332689952801) (lf 53332689952801)) (lf 141304224686305)) (node (node (lf 1297071879269629976) (lf 9150422813661565763608) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4228341791) (lf 8781370829800298774536) (lf 4228341791) (lf 4228341791)) (node (lf 2056427) (lf 17180917840) (lf 2056427) (lf 2056427)) (lf 3440943)))) (node (node (node (node (lf 155655) (lf 3309885) (lf 155655) (lf 155655)) (node (lf 8265006124671624773784) (lf 1116985077034582056) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8657575985) (lf 1152996279988125704) (lf 8657575985) (lf 8657575985)) (lf 8855504637150434525356)) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 828759099802157192) (lf 1135039058096914462) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14430150867) (lf 6493992582353198022670) (lf 14430150867) (lf 14430150867)) (lf 16980582645)) (node (node (lf 10671562903) (lf 954870334661230632) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783085) (lf 1080987070233313366) (lf 106114751783085) (lf 106114751783085)) (node (lf 1567320846287716436) (lf 990876586591436826) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 70927023726687)) (node (node (lf 990879889489035404) (lf 1008923977362178134) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362543145) (lf 140754065293382) (lf 4362543145) (lf 4362543145)) (node (lf 1153045214564941984) (lf 1071953475719970864) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178765))) (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 1035926880811532340) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1859779) (lf 693631313126834188) (lf 1859779) (lf 1859779)) (lf 140203907735759)) (node (node (lf 11879587983) (lf 3506559) (lf 11879587983) (lf 11879587983)) (node (lf 59926672416781) (lf 7084387488397454164012) (lf 59926672416781) (lf 59926672416781)) (node (lf 134705007206549) (lf 1071934784022298638) (lf 134705007206549) (lf 134705007206549)) (lf 2023655)) (node (node (lf 10330428900450345598996) (lf 1116999921515298860) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16174817457) (lf 999876089398845452) (lf 16174817457) (lf 16174817457)) (node (lf 1826911) (lf 792721500716531744) (lf 1826911) (lf 1826911)) (lf 9445881521099734106302)) (node (node (lf 86441664369572614550798358) (lf 131956831969382) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 130853897093200) (lf 1531963) (lf 1531963)) (node (lf 134156258156770) (lf 129749620490310) (lf 134156258156770) (lf 134156258156770)) (lf 3408153))) (node (node (node (lf 1006706695) (lf 3293533) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 1008923974744932438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679555) (lf 792710505600253964) (lf 1679555) (lf 1679555)) (lf 1153054011731837104)) (node (node (lf 14161191059) (lf 1026927927625547800) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 9297969756748374245422) (lf 1433647) (lf 1433647)) (node (lf 16711950549) (lf 720657309608706068) (lf 16711950549) (lf 16711950549)) (lf 17114833147)) (node (node (lf 12416393353) (lf 1026927929504596020) (lf 12416393353) (lf 12416393353)) (node (lf 1098979476296319140) (lf 792718200235491354) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202699579551) (lf 8191345248612301635616) (lf 140202699579551) (lf 140202699579551)) (lf 14167680482238152835136)) (node (node (lf 122608365592719) (lf 1116978479696379928) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389042221) (lf 639585918575034376) (lf 8389042221) (lf 8389042221)) (node (lf 7315742819) (lf 1153052355081388102) (lf 7315742819) (lf 7315742819)) (lf 3293473))) (node (node (node (lf 11342520455) (lf 3178861) (lf 11342520455) (lf 11342520455)) (node (lf 26940786663461) (lf 7084324430306089467934) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 8191345237617185357836) (lf 6376005711) (lf 6376005711)) (lf 2023635)) (node (node (lf 117108525703317) (lf 138551552606332) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 9371954894725486215220) (lf 16040452263) (lf 16040452263)) (node (lf 6107586587) (lf 1062930883168305172) (lf 6107586587) (lf 6107586587)) (lf 8389501021)) (node (node (lf 981886983818403986) (lf 963877535526600768) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023609) (lf 96762392371248) (lf 2023609) (lf 2023609)) (node (lf 70925010313249) (lf 1062939679261245476) (lf 70925010313249) (lf 70925010313249)) (lf 141303419248833)) (node (node (lf 88521357631641) (lf 774706007795662878) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341855) (lf 792708305905909768) (lf 8523341855) (lf 8523341855)) (node (lf 68726792478765) (lf 122060555403356) (lf 68726792478765) (lf 68726792478765)) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 954857689472204844) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268019740704) (lf 140746616209416) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1957999)) (node (node (lf 9961593105863866925062) (lf 3473785) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12550791331) (lf 6862999535715749363752) (lf 12550791331) (lf 12550791331)) (node (lf 6241820755) (lf 8781388847497343172622) (lf 6241820755) (lf 6241820755)) (lf 16980549861)) (node (node (lf 14429642899) (lf 131954482937896) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 1135043461646352504) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510733455517) (lf 1071941381092065306) (lf 121510733455517) (lf 121510733455517)) (lf 115457138711704186634616894)) (node (node (lf 52229017165851) (lf 1144031966183538774) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639529) (lf 135804450734160) (lf 8120639529) (lf 8120639529)) (node (lf 15772459235) (lf 1062946276331094064) (lf 15772459235) (lf 15772459235)) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 864793393506025530) (lf 125906229436579) (lf 125906229436579)) (node (lf 6912925767) (lf 720652911562194956) (lf 6912925767) (lf 6912925767)) (lf 9372026984762366017742)) (node (node (lf 11879587977) (lf 107214463729675) (lf 11879587977) (lf 11879587977)) (node (lf 7315234829) (lf 8265006130714777223212) (lf 7315234829) (lf 7315234829)) (node (lf 12618104419007622332438) (lf 9530114062) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 13872528070710259515448)) (node (node (lf 84122774184073) (lf 878304193596047406) (lf 84122774184073) (lf 84122774184073)) (node (lf 417827) (lf 98415820800014) (lf 417827) (lf 417827)) (node (lf 69825498701911) (lf 990879885126320160) (lf 69825498701911) (lf 69825498701911)) (lf 2105473)) (node (node (lf 88521357615247) (lf 138554572824700) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325083) (lf 140749501890640) (lf 12819325083) (lf 12819325083)) (node (lf 134156258156708) (lf 14764703814) (lf 134156258156708) (lf 134156258156708)) (lf 3522841))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 3154452519) (lf 1144037461124431968) (lf 3154452519) (lf 3154452519)) (node (lf 1794255) (lf 990868890010042380) (lf 1794255) (lf 1794255)) (lf 958563)) (node (node (lf 7748434236364146507923) (lf 1135014318682636312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61027123601455) (lf 1080987067548958766) (lf 61027123601455) (lf 61027123601455)) (node (lf 136354475983060) (lf 792714903646765076) (lf 136354475983060) (lf 136354475983060)) (lf 17114816747)) (node (node (lf 10404224882845061103626) (lf 1135014320561684532) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 466995) (lf 10335182874) (lf 466995) (lf 466995)) (node (lf 9371954918371161129118) (lf 8707863089876363362336) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304359002305)) (node (node (lf 8191210140627843104910) (lf 8412490000317058220056) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1423205655862738988) (lf 81372987424776) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 16040960235) (lf 1071977664975962192) (lf 16040960235) (lf 16040960235)) (lf 3227941))) (node (node (node (lf 122891) (lf 3309933) (lf 122891) (lf 122891)) (node (lf 31339370061833) (lf 9371720695450234617886) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449731143) (lf 130851279847436) (lf 7449731143) (lf 7449731143)) (lf 1859763)) (node (node (lf 7822122132367603810436) (lf 878300893987373086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403384938639) (lf 9371954898024021098554) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846135515) (lf 122055723565076) (lf 16846135515) (lf 16846135515)) (lf 139105067180253)) (node (node (lf 121506840682651) (lf 131954483134528) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564839) (lf 999895880608145456) (lf 1564839) (lf 1564839)) (node (lf 12987084341976450596896) (lf 11006509092) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9482770506746634698944)) (node (node (lf 12953329823) (lf 963857192145567774) (lf 12953329823) (lf 12953329823)) (node (lf 17114341567) (lf 74772159971336) (lf 17114341567) (lf 17114341567)) (node (lf 13429788191944845590572) (lf 130856648556636) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1135001674567352364) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 639588118269378572) (lf 141300197630113) (lf 141300197630113)) (lf 69826438291503)) (node (node (lf 13892837519) (lf 3219847) (lf 13892837519) (lf 13892837519)) (node (lf 128655344107682) (lf 9371954888128416448552) (lf 128655344107682) (lf 128655344107682)) (node (lf 7852433429) (lf 8191147080333092323342) (lf 7852433429) (lf 7852433429)) (lf 16443547829)) (node (node (lf 7895918115861830975622) (lf 878300894926897196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 98415418146824) (lf 106114751766697) (lf 106114751766697)) (node (lf 139103322218653) (lf 10335420442) (lf 139103322218653) (lf 139103322218653)) (lf 141304358985951)) (node (node (lf 52229017165839) (lf 1117015865977405536) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622745) (lf 1466448) (lf 12416622745) (lf 12416622745)) (node (lf 7315693667) (lf 8781641067768174051376) (lf 7315693667) (lf 7315693667)) (lf 3260687))) (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 963875883843240000) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436399625) (lf 738667309400621068) (lf 5436399625) (lf 5436399625)) (lf 9372026984762097385646)) (node (node (lf 96767761825928) (lf 878296495538143256) (lf 96767761825928) (lf 96767761825928)) (node (lf 11611185293) (lf 9371810775139363586092) (lf 11611185293) (lf 11611185293)) (node (lf 122609976631447) (lf 8191345238716696985614) (lf 122609976631447) (lf 122609976631447)) (lf 17249018101)) (node (node (lf 88520954912905) (lf 1026927929101942830) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466531) (lf 12013649934) (lf 1466531) (lf 1466531)) (node (lf 69825364451359) (lf 1071944679626948640) (lf 69825364451359) (lf 69825364451359)) (lf 70927023808609)) (node (node (lf 122606352326799) (lf 1144052856904466556) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362559533) (lf 16577708126) (lf 4362559533) (lf 4362559533)) (node (lf 13208400238163494748198) (lf 1062971565098647622) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277083))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 15503532199) (lf 138554572505212) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 1071933684510670860) (lf 1925339) (lf 1925339)) (lf 679987)) (node (node (lf 10182981044251920580612) (lf 107214464581684) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11142328850567594819598) (lf 8412553066105004310580) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136354475983000) (lf 999880487445512212) (lf 136354475983000) (lf 136354475983000)) (lf 9372081034554964132026)) (node (node (lf 102815008792731) (lf 1008913531397734458) (lf 102815008792731) (lf 102815008792731)) (node (lf 417815) (lf 87968916832288) (lf 417815) (lf 417815)) (node (lf 53332690051153) (lf 8191147092427720228900) (lf 53332690051153) (lf 53332690051153)) (lf 141304358904001)) (node (node (lf 35736342749209) (lf 7896017195049270280216) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 693629114774667272) (lf 4362592303) (lf 4362592303)) (node (lf 16040943843) (lf 1071978764487606352) (lf 16040943843) (lf 16040943843)) (lf 3424553))) (node (node (node (lf 1206988890263601156) (lf 3285391) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 92919941079177) (lf 9150395795362336374814) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731087) (lf 81373390077966) (lf 7449731087) (lf 7449731087)) (lf 8389599349)) (node (node (lf 7822230220957885309060) (lf 963877533244899358) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 26941189365801) (lf 1080987068756918336) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967070875) (lf 87971265249306) (lf 14967070875) (lf 14967070875)) (lf 139104664527069)) (node (node (lf 88521223348365) (lf 963886881576763476) (lf 88521223348365) (lf 88521223348365)) (node (lf 2023591) (lf 12013142086) (lf 2023591) (lf 2023591)) (node (lf 123710025212065) (lf 8191345250811324891172) (lf 123710025212065) (lf 123710025212065)) (lf 3195139)) (node (node (lf 123705863938201) (lf 131951999811614) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 1062924286098456584) (lf 12819226783) (lf 12819226783)) (node (lf 132507057823917) (lf 140752387571806) (lf 132507057823917) (lf 132507057823917)) (lf 3424567))))) (node (node (node (node (node (lf 155653) (lf 3178813) (lf 155653) (lf 155653)) (node (lf 15100813465) (lf 810740302372831272) (lf 15100813465) (lf 15100813465)) (node (lf 70922862583857) (lf 9127460872) (lf 70922862583857) (lf 70922862583857)) (lf 130307497500845)) (node (node (lf 13758603405) (lf 3391859) (lf 13758603405) (lf 13758603405)) (node (lf 828759099802173604) (lf 1080969474288910366) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6510223439) (lf 720654010402734094) (lf 6510223439) (lf 6510223439)) (lf 8389566517)) (node (node (lf 2080563219) (lf 878296496611885096) (lf 2080563219) (lf 2080563219)) (node (lf 1369129474381430828) (lf 1135039060378615872) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12839492374438441861204) (lf 96767358402586) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1139548161054703836)) (node (node (lf 990879889489084564) (lf 1117009268907638868) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 3825639465) (lf 974918) (lf 3825639465) (lf 3825639465)) (node (lf 15101304993) (lf 990888681219342384) (lf 15101304993) (lf 15101304993)) (lf 3383707))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 954862087518715956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933327044768) (lf 666609716033650700) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 140203907735787)) (node (node (lf 11879440525) (lf 3359103) (lf 11879440525) (lf 11879440525)) (node (lf 59926672416805) (lf 8412526040109193527340) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482325) (lf 999877188910628878) (lf 16443482325) (lf 16443482325)) (lf 974935)) (node (node (lf 31338296188949) (lf 1008913530458210348) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953460905) (lf 98415686582284) (lf 12953460905) (lf 12953460905)) (node (lf 9298167940976811278492) (lf 8707863086577828479002) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 140204578824415)) (node (node (lf 52228882915343) (lf 1117018065000661092) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416524441) (lf 129750358917200) (lf 12416524441) (lf 12416524441)) (node (lf 13134604257418382426148) (lf 120952453726278) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3227925))) (node (node (node (lf 11074117765) (lf 3178845) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 1144019868938387520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876635) (lf 8707601870102859120652) (lf 876635) (lf 876635)) (lf 141303419347121)) (node (node (lf 1812127763) (lf 954870333587488792) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577741) (lf 1135039059036438572) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711950551) (lf 129751902421006) (lf 16711950551) (lf 16711950551)) (lf 8389615675)) (node (node (lf 101715631349897) (lf 878307492533633076) (lf 101715631349897) (lf 101715631349897)) (node (lf 101716973625493) (lf 9932529684) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862815) (lf 1062937480238071840) (lf 140202833862815) (lf 140202833862815)) (lf 70926889394241)) (node (node (lf 122606218076303) (lf 1008892088639291416) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362510381) (lf 8781280757807751200776) (lf 4362510381) (lf 4362510381)) (node (lf 1108016365720846502) (lf 17180917830) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211553))) (node (node (node (lf 2751668233) (lf 3424615) (lf 2751668233) (lf 2751668233)) (node (lf 15503515783) (lf 6862945487022662680606) (lf 15503515783) (lf 15503515783)) (node (lf 129757137707148) (lf 1062926485121794060) (lf 129757137707148) (lf 129757137707148)) (lf 2007251)) (node (node (lf 99516339626131) (lf 125357413072996) (lf 99516339626131) (lf 99516339626131)) (node (lf 131404458762415) (lf 9298023803242437673012) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376087635) (lf 990873288056635412) (lf 6376087635) (lf 6376087635)) (lf 8658067565)) (node (node (lf 837756402579759250) (lf 1135014320964337722) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 98417297195044) (lf 1564857) (lf 1564857)) (node (lf 70925010329633) (lf 990882084149575716) (lf 70925010329633) (lf 70925010329633)) (lf 141304224686273)) (node (node (lf 1297089471455674392) (lf 9371954879332323426328) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 8523341883) (lf 738665111048454152) (lf 8523341883) (lf 8523341883)) (node (lf 1941613) (lf 1071986461069115472) (lf 1941613) (lf 1941613)) (lf 3178801)))) (node (node (node (node (lf 286727) (lf 3326269) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 810742501396086828) (lf 1335331) (lf 1335331)) (node (lf 8657575969) (lf 120955406614536) (lf 8657575969) (lf 8657575969)) (lf 9298240007368015970476)) (node (node (lf 25840603750407) (lf 3408249) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745468579) (lf 1144046257351671838) (lf 11745468579) (lf 11745468579)) (node (lf 14430134419) (lf 738668408912248846) (lf 14430134419) (lf 14430134419)) (lf 16712114405)) (node (node (lf 10268893319) (lf 963877533915988008) (lf 10268893319) (lf 10268893319)) (node (lf 11879702701) (lf 1117024664016584800) (lf 11879702701) (lf 11879702701)) (node (lf 1567320846489067604) (lf 999883785980395546) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 70927023726655)) (node (node (lf 1302559) (lf 1026938375871692886) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 120952453726259) (lf 4362543129) (lf 4362543129)) (node (lf 6913040483) (lf 990888681219424304) (lf 6913040483) (lf 6913040483)) (lf 3195149))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044227608580) (lf 131953476206644) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 827477) (lf 693631313797922828) (lf 827477) (lf 827477)) (lf 140203907735727)) (node (node (lf 10805682313) (lf 3211649) (lf 10805682313) (lf 10805682313)) (node (lf 3020201997) (lf 9297996777246626889772) (lf 3020201997) (lf 3020201997)) (node (lf 1098999269653364884) (lf 1152999578522927118) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023639)) (node (node (lf 10330428896601853558792) (lf 1135014320024813612) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827497320616) (lf 78070023610382) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 69825498701915) (lf 96767761055776) (lf 69825498701915) (lf 69825498701915)) (lf 9445881521099733975230)) (node (node (lf 86441664369572614550798350) (lf 1117019164512288870) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341787) (lf 130849870561360) (lf 4228341787) (lf 4228341787)) (node (lf 129757741858980) (lf 130849266335814) (lf 129757741858980) (lf 129757741858980)) (lf 3424537))) (node (node (node (lf 4764803079) (lf 3342685) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 131955757908054) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794253) (lf 8191147079233580695564) (lf 1794253) (lf 1794253)) (lf 140753663541424)) (node (node (lf 10403111059) (lf 1035935126880305176) (lf 10403111059) (lf 10403111059)) (node (lf 26941189316623) (lf 8412553062806469427246) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101239449) (lf 738671707447132180) (lf 15101239449) (lf 15101239449)) (lf 16980599019)) (node (node (lf 6789122479188201341064) (lf 1035935128759353396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098979476296319124) (lf 84667764465690) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9371954918371161194702) (lf 120957017227296) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 14167680481138641207360)) (node (node (lf 7010483411371519295630) (lf 1134992878205894680) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1423172670513905708) (lf 639585919246123016) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 8255283307) (lf 999920069864292432) (lf 8255283307) (lf 8255283307)) (lf 3326241))) (node (node (node (lf 11342651529) (lf 3195245) (lf 11342651529) (lf 11342651529)) (node (lf 26940786663433) (lf 8264916051025648255006) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 8781641047976964751372) (lf 7449747535) (lf 7449747535)) (lf 2056419)) (node (node (lf 117110136316053) (lf 878294296917508126) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226767) (lf 1144046258828066868) (lf 12819226767) (lf 12819226767)) (node (lf 8255135771) (lf 1071938082557263892) (lf 8255135771) (lf 8255135771)) (lf 114852675792889672658419804)) (node (node (lf 981886983952621714) (lf 1008913531800387648) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564851) (lf 98418102501424) (lf 1564851) (lf 1564851)) (node (lf 70925010214945) (lf 1071946878650204196) (lf 70925010214945) (lf 70925010214945)) (lf 9482770506747171700960)) (node (node (lf 10805829789) (lf 810734804814692382) (lf 10805829789) (lf 10805829789)) (node (lf 12953575611) (lf 792708306576998408) (lf 12953575611) (lf 12953575611)) (node (lf 68726792429613) (lf 8707863122861712195676) (lf 68726792429613) (lf 68726792429613)) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 963864888726962220) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 6051171644292049518604) (lf 106115691323553) (lf 106115691323553)) (lf 69826438324327)) (node (node (lf 9961593105864873598986) (lf 3506553) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 102266259734690) (lf 7084360464600666636328) (lf 102266259734690) (lf 102266259734690)) (node (lf 5704933397) (lf 792711604440793102) (lf 5704933397) (lf 5704933397)) (lf 16980549845)) (node (node (lf 10671546503) (lf 1116999921246863400) (lf 10671546503) (lf 10671546503)) (node (lf 12953460911) (lf 1144050660901109880) (lf 12953460911) (lf 12953460911)) (node (lf 139103053766813) (lf 1153006175592693786) (lf 139103053766813) (lf 139103053766813)) (lf 115457138711701987074490430)) (node (node (lf 18144022421519) (lf 1026943873429831776) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639513) (lf 122057803939920) (lf 8120639513) (lf 8120639513)) (node (lf 15504007331) (lf 1071953475720052784) (lf 15504007331) (lf 15504007331)) (lf 3326221))) (node (node (node (lf 106501) (lf 3260753) (lf 106501) (lf 106501)) (node (lf 99517413531813) (lf 1035930179346415674) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504854511622) (lf 87970325725196) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9372026984762366017710)) (node (node (lf 87970460827784) (lf 116561319460875) (lf 87970460827784) (lf 87970460827784)) (node (lf 11879686309) (lf 8412580083304722071596) (lf 11879686309) (lf 11879686309)) (node (lf 12618104422856248573974) (lf 1062927584633421838) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 13872528070710259515448)) (node (node (lf 88520954929289) (lf 878307492130979886) (lf 88520954929289) (lf 88520954929289)) (node (lf 417811) (lf 78073312182286) (lf 417811) (lf 417811)) (node (lf 53332690001951) (lf 999887084515278880) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841401)) (node (node (lf 105014166282395) (lf 139654084452478) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845856923) (lf 140746079264848) (lf 16845856923) (lf 16845856923)) (node (lf 1892455) (lf 1062970465587003462) (lf 1892455) (lf 1892455)) (lf 3162395))) (node (node (node (lf 79187223900077411688054791) (lf 3375457) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 6912548903) (lf 131956697432164) (lf 6912548903) (lf 6912548903)) (node (lf 1925327) (lf 999876089399001100) (lf 1925327) (lf 1925327)) (lf 958515)) (node (node (lf 1220629) (lf 1144021517937393688) (lf 1220629) (lf 1220629)) (node (lf 61026184060943) (lf 9371954891426951331886) (lf 61026184060943) (lf 61026184060943)) (node (lf 123159665344664) (lf 8191147083631627206676) (lf 123159665344664) (lf 123159665344664)) (lf 17114816731)) (node (node (lf 10404368998033136959498) (lf 1144021519816441908) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 466967) (lf 12013748250) (lf 466967) (lf 466967)) (node (lf 9371954918370892693662) (lf 9445732852826087604256) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358969585)) (node (node (lf 8191210140627843072142) (lf 1080958478769815576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1423205656265392172) (lf 8781316786604770230280) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 15906726115) (lf 1153042459476590672) (lf 15906726115) (lf 15906726115)) (lf 3309861))) (node (node (node (lf 221195) (lf 3342701) (lf 221195) (lf 221195)) (node (lf 10920724719606218145828) (lf 6862999530218191224862) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5302181903) (lf 5682263785514463297550) (lf 5302181903) (lf 5302181903)) (lf 1728691)) (node (node (lf 7822230220957885309074) (lf 878304192522305566) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131404458745999) (lf 9150611983537613340730) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832853147) (lf 129752305074196) (lf 14832853147) (lf 14832853147)) (lf 141304224719085)) (node (node (lf 86322065875085) (lf 1116999922857476160) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564823) (lf 11811577904) (lf 1564823) (lf 1564823)) (node (lf 12987084341976316379168) (lf 1062939679261327396) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 9482770504547611443392)) (node (node (lf 15100813471) (lf 1008893188419354654) (lf 15100813471) (lf 15100813471)) (node (lf 12819325103) (lf 990866690986786824) (lf 12819325103) (lf 12819325103)) (node (lf 1639378441399468076) (lf 140752253354076) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 1144008873822109740) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194036617376) (lf 8190993956846249820172) (lf 869299194036617376) (lf 869299194036617376)) (lf 13503584176538450182222)) (node (node (lf 13892968591) (lf 3375485) (lf 13892968591) (lf 13892968591)) (node (lf 128655344124066) (lf 1080989266169593896) (lf 128655344124066) (lf 128655344124066)) (node (lf 12544308438262509879316) (lf 96766553096206) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16443416757)) (node (node (lf 1253401) (lf 878304193461829676) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 74774777298952) (lf 11879686313) (lf 11879686313)) (node (lf 139103053717661) (lf 1062934181703188506) (lf 139103053717661) (lf 139103053717661)) (lf 141304358985919)) (node (node (lf 52231030448159) (lf 1135030264486920288) (lf 52231030448159) (lf 52231030448159)) (node (lf 16711622837) (lf 974928) (lf 16711622837) (lf 16711622837)) (node (lf 6778806309) (lf 122057602613296) (lf 6778806309) (lf 6778806309)) (lf 3293455))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 125905424130181) (lf 1008911880117026880) (lf 125905424130181) (lf 125905424130181)) (node (lf 663561) (lf 738667310071709708) (lf 663561) (lf 663561)) (lf 9372022478413690945710)) (node (node (lf 96767761809544) (lf 878297595049787416) (lf 96767761809544) (lf 96767761809544)) (node (lf 15906218149) (lf 8412724198492798189612) (lf 15906218149) (lf 15906218149)) (node (lf 1108007568553951382) (lf 120955809267726) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249018041)) (node (node (lf 101715631349909) (lf 131954482987054) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466515) (lf 16577052686) (lf 1466515) (lf 1466515)) (node (lf 69825364418591) (lf 1153009474127577120) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808577)) (node (node (lf 122608365609119) (lf 756690509506084888) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389140539) (lf 15972810803) (lf 8389140539) (lf 8389140539)) (node (lf 13208400242012120989734) (lf 1071978764487606342) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3326235))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 11745419427) (lf 139654084132990) (lf 11745419427) (lf 11745419427)) (node (lf 1053962173398220994) (lf 1152998479011299340) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 111830139851395718072385586)) (node (node (lf 10182981059645284720658) (lf 107214867234874) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 11879702695) (lf 9150422829054728552500) (lf 11879702695) (lf 11879702695)) (node (lf 136354475966616) (lf 9932685332) (lf 136354475966616) (lf 136354475966616)) (lf 2072701)) (node (node (lf 102814874558611) (lf 1026927929907249210) (lf 102814874558611) (lf 102814874558611)) (node (lf 516135) (lf 135800424103968) (lf 516135) (lf 516135)) (node (lf 70925010329693) (lf 96768029491236) (lf 70925010329693) (lf 70925010329693)) (lf 141304358772929)) (node (node (lf 53328528793625) (lf 8412526029114077249560) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592287) (lf 84671522357256) (lf 4362592287) (lf 4362592287)) (node (lf 16846282987) (lf 1153043558988234832) (lf 16846282987) (lf 16846282987)) (lf 3457321))) (node (node (node (lf 147337511018506) (lf 3309935) (lf 147337511018506) (lf 147337511018506)) (node (lf 97318121824393) (lf 9297969747952281223198) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845519) (lf 8781316789903305113614) (lf 16040845519) (lf 16040845519)) (lf 8121131109)) (node (node (lf 1237015) (lf 1008913529518686238) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 9298167925027583557696) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846119067) (lf 738675005982015514) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131228)) (node (node (lf 121506840682645) (lf 1008922877850550356) (lf 121506840682645) (lf 121506840682645)) (node (lf 2023575) (lf 7986610246) (lf 2023575) (lf 2023575)) (node (lf 17248821471) (lf 8781641061171104284708) (lf 17248821471) (lf 17248821471)) (lf 3227907)) (node (node (lf 12953329821) (lf 1116979579476443166) (lf 12953329821) (lf 12953329821)) (node (lf 17114325167) (lf 1071931485487415304) (lf 17114325167) (lf 17114325167)) (lf 139104396091565) (lf 3473719))))) (node (node (node (node (node (lf 286725) (lf 3195197) (lf 286725) (lf 286725)) (node (lf 123708011454617) (lf 1026913084487008296) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362543153) (lf 1062924286098538504) (lf 4362543153) (lf 4362543153)) (lf 9298240007368016167116)) (node (node (lf 13758734477) (lf 3506547) (lf 13758734477) (lf 13758734477)) (node (lf 792726454291169416) (lf 1080987066475216926) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 184724396580942) (lf 720654011073822734) (lf 184724396580942) (lf 184724396580942)) (lf 7852564533)) (node (node (lf 2080563207) (lf 878300894658461736) (lf 2080563207) (lf 2080563207)) (node (lf 1369129474381430824) (lf 1144046259633373248) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1567305453124927572) (lf 8781442897289941483546) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 1153060609204256988)) (node (node (lf 990879889489084556) (lf 1135023667417153620) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3825639449) (lf 2023494) (lf 3825639449) (lf 3825639449)) (node (lf 141302345474209) (lf 999895880608301104) (lf 141302345474209) (lf 141302345474209)) (lf 3424519))) (node (node (node (lf 873787397950718084) (lf 3162443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044227608610) (lf 963869286773473332) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027619828400288) (lf 81373255860236) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 140203907735783)) (node (node (lf 10805698697) (lf 3383707) (lf 10805698697) (lf 10805698697)) (node (lf 3288702989) (lf 9297969755648862617644) (lf 3288702989) (lf 3288702989)) (node (lf 14832803989) (lf 9530032142) (lf 14832803989) (lf 14832803989)) (lf 2040055)) (node (node (lf 84626873552489231146975240) (lf 1026927928967725100) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132504104607913) (lf 76973800554508) (lf 132504104607913) (lf 132504104607913)) (node (lf 9298154428528259072156) (lf 129752707727386) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140203773386943)) (node (node (lf 52228882882575) (lf 1135032463510175844) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622825) (lf 135805524607056) (lf 16711622825) (lf 16711622825)) (node (lf 130307497681061) (lf 122052099571782) (lf 130307497681061) (lf 130307497681061)) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3195229) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 1117009266290393172) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1486246157188972554) (lf 8781388846397831544844) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 1153054011731837104)) (node (node (lf 10134659219) (lf 963877532842246168) (lf 10134659219) (lf 10134659219)) (node (lf 130303739076749) (lf 9372080991117006307372) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101255833) (lf 693635711844433940) (lf 15101255833) (lf 15101255833)) (lf 8523833435)) (node (node (lf 10805780617) (lf 954870335466537012) (lf 10805780617) (lf 10805780617)) (node (lf 134702591025317) (lf 12013699092) (lf 134702591025317) (lf 134702591025317)) (node (lf 140202699612375) (lf 1071944679627030560) (lf 140202699612375) (lf 140202699612375)) (lf 70926620958785)) (node (node (lf 122608365592731) (lf 1035913686403563544) (lf 122608365592731) (lf 122608365592731)) (node (lf 8389140533) (lf 5682236760618164142088) (lf 8389140533) (lf 8389140533)) (node (lf 1925227) (lf 1071986461069115462) (lf 1925227) (lf 1925227)) (lf 3244321))) (node (node (node (lf 9740061028098481635332) (lf 3457383) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486285992611741450374) (lf 8412471989217083588638) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 1071933684510752780) (lf 1695823) (lf 1695823)) (lf 2007219)) (node (node (lf 117110136283283) (lf 16107724956) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403519221903) (lf 9371810779537410097204) (lf 131403519221903) (lf 131403519221903)) (node (lf 8255168603) (lf 999880487445594132) (lf 8255168603) (lf 8255168603)) (lf 8658067549)) (node (node (lf 981871590655615122) (lf 1144021520219095098) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515687) (lf 16577232932) (lf 1515687) (lf 1515687)) (node (lf 70925010313297) (lf 999889283538534436) (lf 70925010313297) (lf 70925010313297)) (lf 141303956250849)) (node (node (lf 1297089473536073758) (lf 1144046256949018648) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 4228243487) (lf 90169080578056) (lf 4228243487) (lf 4228243487)) (node (lf 68726792478821) (lf 1153051255569743952) (lf 68726792478821) (lf 68726792478821)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 837764099160358956) (lf 2617548835) (lf 2617548835)) (node (lf 35737953509409) (lf 8781641045777941495816) (lf 35737953509409) (lf 35737953509409)) (lf 9298226494919463764140)) (node (node (lf 9961448981879698046982) (lf 3424633) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12550791341) (lf 6641602578033813061672) (lf 12550791341) (lf 12550791341)) (node (lf 8043744303020015894674) (lf 738668409583337486) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114389)) (node (node (lf 14429659287) (lf 1008913530189774888) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783081) (lf 1135039062526099552) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709890978005) (lf 10335338522) (lf 123709890978005) (lf 123709890978005)) (lf 115457138711704186634747998)) (node (node (lf 18144022454295) (lf 131955758227542) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120705081) (lf 120958292295760) (lf 8120705081) (lf 8120705081)) (node (lf 7181492323) (lf 999895880608383024) (lf 7181492323) (lf 7181492323)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552483) (lf 1135006072613863476) (lf 95119098552483) (lf 95119098552483)) (node (lf 827397) (lf 84671790792716) (lf 827397) (lf 827397)) (lf 132507191861423)) (node (node (lf 11879424137) (lf 3277185) (lf 11879424137) (lf 11879424137)) (node (lf 7315234853) (lf 9371783753541599313964) (lf 7315234853) (lf 7315234853)) (node (lf 1761367) (lf 990869989521752078) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 10330428900450345598984) (lf 1144021519279570988) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 434227) (lf 78073312100366) (lf 434227) (lf 434227)) (node (lf 53332690034719) (lf 8781442900588476366880) (lf 53332690034719) (lf 53332690034719)) (lf 9445881518900173848766)) (node (node (lf 86441664369572614550765582) (lf 1135033563021803622) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8254873627) (lf 135805658841168) (lf 8254873627) (lf 8254873627)) (node (lf 134155788370084) (lf 140746078945350) (lf 134155788370084) (lf 134155788370084)) (lf 3473689))) (node (node (node (lf 1543626759) (lf 3162463) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113757855876) (lf 1144031963566293078) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925325) (lf 96766418878476) (lf 1925325) (lf 1925325)) (lf 140753663525040)) (node (node (lf 14161207443) (lf 131954482806808) (lf 14161207443) (lf 14161207443)) (node (lf 61026184060967) (lf 9150422825756193669166) (lf 61026184060967) (lf 61026184060967)) (node (lf 16711852185) (lf 738671708118220820) (lf 16711852185) (lf 16711852185)) (lf 16980599003)) (node (node (lf 1269787) (lf 131954483036212) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 98416626106394) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8265145767599913156766) (lf 9445723845626832846880) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304359002361)) (node (node (lf 8191075032088930599054) (lf 6346391613663047041048) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900736126495391788) (lf 78074452492296) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 7449960547) (lf 14764703824) (lf 7449960547) (lf 7449960547)) (lf 3178789))) (node (node (node (lf 756688309476966532) (lf 3244397) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 31339370061861) (lf 8412490003615593103390) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465167) (lf 122055186694156) (lf 5436465167) (lf 5436465167)) (lf 2056403)) (node (node (lf 117110136348821) (lf 878296495940796446) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 1080969476167958586) (lf 16040583343) (lf 16040583343)) (node (lf 14967087323) (lf 1153002877057892372) (lf 14967087323) (lf 14967087323)) (lf 141304224768237)) (node (node (lf 88521223397525) (lf 1026927930309902400) (lf 88521223397525) (lf 88521223397525)) (node (lf 1466535) (lf 135801497845808) (lf 1466535) (lf 1466535)) (node (lf 12986944728738600452128) (lf 990882084149657636) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 9482770506747171700928)) (node (node (lf 106113677910173) (lf 837756402578964510) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 8117360100739585015816) (lf 12953575599) (lf 12953575599)) (node (lf 1639370194860933164) (lf 8781650099156684619868) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1008900885000749100) (lf 1368227) (lf 1368227)) (node (lf 141300197744801) (lf 6493893502061884063756) (lf 141300197744801) (lf 141300197744801)) (lf 69826438324271)) (node (node (lf 81605370723245044522893318) (lf 3539321) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 128654538801314) (lf 9150422822457658785832) (lf 128654538801314) (lf 128654538801314)) (node (lf 7852499029) (lf 792711605111881742) (lf 7852499029) (lf 7852499029)) (lf 16980549813)) (node (node (lf 14429708439) (lf 1135014319756378152) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607919) (lf 1144052859924365436) (lf 132504104607919) (lf 132504104607919)) (node (lf 139103322218709) (lf 990876586591518746) (lf 139103322218709) (lf 139103322218709)) (lf 115457101795695841518534718)) (node (node (lf 52229017165847) (lf 1035951072684589152) (lf 52229017165847) (lf 52229017165847)) (node (lf 12953526453) (lf 135804584968272) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 8191345257408394657840) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162383))) (node (node (node (lf 2483200005) (lf 3293521) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 1135009371148746810) (lf 95119098552453) (lf 95119098552453)) (node (lf 663623) (lf 8781370831999322030092) (lf 663623) (lf 663623)) (lf 8855513644349823500462)) (node (node (lf 96766553849992) (lf 125357412614155) (lf 96766553849992) (lf 96766553849992)) (node (lf 11879686285) (lf 1080969475228434476) (lf 11879686285) (lf 11879686285)) (node (lf 14967038163) (lf 1071934784022380558) (lf 14967038163) (lf 14967038163)) (lf 1693419988264583224)) (node (node (lf 10805780631) (lf 954870335063883822) (lf 10805780631) (lf 10805780631)) (node (lf 1482931) (lf 135799216144398) (lf 1482931) (lf 1482931)) (node (lf 69825498701903) (lf 10737991712) (lf 69825498701903) (lf 69825498701903)) (lf 70927023841377)) (node (node (lf 122606352326811) (lf 1135043458626453624) (lf 122606352326811) (lf 122606352326811)) (node (lf 1126004372998078618) (lf 14764703795) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029808136231) (lf 1071977664975962182) (lf 61029808136231) (lf 61029808136231)) (lf 3195163))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 6912598055) (lf 1117019161895043174) (lf 6912598055) (lf 6912598055)) (node (lf 1794243) (lf 9395814412) (lf 1794243) (lf 1794243)) (lf 1007667)) (node (node (lf 46732801155093) (lf 107213927710764) (lf 46732801155093) (lf 46732801155093)) (node (lf 61027123585039) (lf 1144046258425413678) (lf 61027123585039) (lf 61027123585039)) (node (lf 1117015867253227672) (lf 96766955749396) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114816699)) (node (node (lf 10404369013426501148682) (lf 878307492936286266) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516147) (lf 16577151002) (lf 516147) (lf 516147)) (node (lf 9371950412022486253726) (lf 792723699068698660) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358969537)) (node (node (lf 8191210140077751713934) (lf 6862972505321892069400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 6493947543058389352456) (lf 1564735) (lf 1564735)) (node (lf 16846266603) (lf 14898937936) (lf 16846266603) (lf 16846266603)) (lf 3326245))) (node (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 10920724715757726105608) (lf 7084360459103108497438) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449862223) (lf 666610814874189838) (lf 7449862223) (lf 7449862223)) (lf 9224480056518695862450)) (node (node (lf 7822230218758660702340) (lf 878307491057238046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959783715618958) (lf 9371900858127027437632) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967070931) (lf 720660607472500762) (lf 14967070931) (lf 14967070931)) (lf 141304224719069)) (node (node (lf 121506572230805) (lf 1135014321366990912) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023615) (lf 16577331248) (lf 2023615) (lf 2023615)) (node (lf 15101321437) (lf 1071946878650286116) (lf 15101321437) (lf 15101321437)) (lf 9482761497348356702400)) (node (node (lf 123708011454623) (lf 1026907586928869406) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 999873890375745544) (lf 12819325087) (lf 12819325087)) (node (lf 139104396091621) (lf 129757271130206) (lf 139104396091621) (lf 139104396091621)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 1035923582276649006) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231119024) (lf 78074720927756) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 13503516619794991923246)) (node (node (lf 927837191354310790) (lf 3391869) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1417261) (lf 1080959579623637036) (lf 1417261) (lf 1417261)) (node (lf 14832804051) (lf 8781442890692871716878) (lf 14832804051) (lf 14832804051)) (lf 991351)) (node (node (lf 18143619768341) (lf 878307491996762156) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 9127223304) (lf 12953460909) (lf 12953460909)) (node (lf 9298167940976811344076) (lf 1071941381092147226) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358887647)) (node (node (lf 17044242358287) (lf 1144037463741677664) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953526441) (lf 2023504) (lf 12953526441) (lf 12953526441)) (node (lf 7852630117) (lf 8781650074967428808752) (lf 7852630117) (lf 7852630117)) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 131954281513024) (lf 125906229502117) (lf 125906229502117)) (node (lf 745551) (lf 8117306059743079727116) (lf 745551) (lf 745551)) (lf 141303419363565)) (node (node (lf 1204243) (lf 878300893584719896) (lf 1204243) (lf 1204243)) (node (lf 15906218125) (lf 1080987067414741036) (lf 15906218125) (lf 15906218125)) (node (lf 15101255893) (lf 122055320911886) (lf 15101255893) (lf 15101255893)) (lf 1153058410315284664)) (node (node (lf 10805780629) (lf 1116999921649516590) (lf 10805780629) (lf 10805780629)) (node (lf 1482805) (lf 792714901700608020) (lf 1482805) (lf 1482805)) (node (lf 105784551419033653416149022) (lf 990879885126402080) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023611969)) (node (node (lf 87421577519247) (lf 774704908015599640) (lf 87421577519247) (lf 87421577519247)) (node (lf 3959857197) (lf 630578719320277000) (lf 3959857197) (lf 3959857197)) (node (lf 135255904018658) (lf 1153043558988234822) (lf 135255904018658) (lf 135255904018658)) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3457381) (lf 11208351879) (lf 11208351879)) (node (lf 15503515811) (lf 1135043456009207928) (lf 15503515811) (lf 15503515811)) (node (lf 15906611405) (lf 990868890010124300) (lf 15906611405) (lf 15906611405)) (lf 2023669)) (node (node (lf 83418980840614172431630340) (lf 107215269888064) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819243183) (lf 9297996781644673400884) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 1062930883168223252) (lf 1794139) (lf 1794139)) (lf 8389615709)) (node (node (lf 120409073885339) (lf 1035935129162006586) (lf 120409073885339) (lf 120409073885339)) (node (lf 319511) (lf 10737836064) (lf 319511) (lf 319511)) (node (lf 53332690051105) (lf 8707655926492527198244) (lf 53332690051105) (lf 53332690051105)) (lf 141304224751857)) (node (node (lf 53330676293663) (lf 7896044216647034552344) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523358271) (lf 720650711867850760) (lf 8523358271) (lf 8523358271)) (node (lf 1958123) (lf 15838576720) (lf 1958123) (lf 1958123)) (lf 3506473))) (node (node (node (lf 1206988890263601156) (lf 3342703) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318121808009) (lf 7084387480700872769566) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966972559) (lf 693632412638461966) (lf 14966972559) (lf 14966972559)) (lf 8121131093)) (node (node (lf 2080579607) (lf 1026927928028200990) (lf 2080579607) (lf 2080579607)) (node (lf 35737416605737) (lf 9371954901322555981888) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810525) (lf 738675006653104154) (lf 1810525) (lf 1810525)) (lf 1153060609606975724)) (node (node (lf 121506840682637) (lf 1026937276360065108) (lf 121506840682637) (lf 121506840682637)) (node (lf 9076653869361316282518) (lf 16576544838) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101321377) (lf 122056797306916) (lf 15101321377) (lf 15101321377)) (lf 3514795)) (node (node (lf 15100813469) (lf 1134993977985957918) (lf 15100813469) (lf 15100813469)) (node (lf 17114325151) (lf 1152996279988043784) (lf 17114325151) (lf 17114325151)) (lf 132507057627309) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p27163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34f469a8d3b1dee1c7c6998bcb89de2bf62bc855295672acc1548ca895670a7c15082a91ad6371c3a6c2f10bbe1e9a357cc85186202845ef450588823c2c2f8846f05f23c54559840b0a0a2f2c35780ad19091abe237846b194a21c443d884910da226c4568467087e15b43a487090d5e142465146af89de3c1a282c46f08d632942368cab10e221ec424886d113622b43998467087e018c05d857f1e36328c2d985670a0a1d3457e84910d5e080c26e4f1b88c205fc27785530a42149439286950dfd2ace78a84411e1617c4438887b10921ccc17c843d0146108c21f840b01422f7c2b68ab30a122fd2559cbdf0ada11ac5fb8577156539fe0848e7e95672acc0418a3c9e2b110478585f110e6214c3c9846f08863c5403e8c189e2b110478585f110e6214c3c9886d11361f9c23384431e363c54053807d177d3c8606487029e2b3c7402b8f15013d3c6e2208f0b0be221c443d880910da226c3f3846d08ce3c1462d840b060a0b2c04f801d1e353c7e25380f29e0b00ac7824f1d85f202f278ac2cb08160c12785c46d08de371c654840b1e3a028c2368dc708de32a420584671e3a3c542358dbb0e660be42118d390ada212c4b68ab31b6a021c2778f0a9e3b119c62c8f1711361f9c18282cb013e007402b8bfb005601ec3c9885310163c6e1e883ab1e33177c14e4f1798b2110c3c6807c9e2b102c2358dbb0ab2212c2bb8db49e2713ec0b3484b9c6631642378ca9087e1424425884710a6226c43987eb0f8a0c2405080a317f63c3c03281e89c67110c21f8e329e23020c55c4f0d88823c346dd4f0f888234e4786c2a90be13c2e2a98afb1d8e192a784ced1106d3c1e2bb85529e0b11047744f03889a1124780c6ad0d52153277fc443087e112c77ec155017e3bee10a80269df301ec3c9885310e61b942f84ef79a723b946184cf78376071467b4ef59d96030475147bb90f61eea779c21505913bc632186388517055c0ac8105051606ba777c21505393bb638f85529dd708541244ea590d621cc44c88530f6a1e4c7524ee99dba01ea773c46b1b713b9637582b31dc717c4707807c9dc3105c20c837e9dbf0cf419d80269dbb383c2f84edb84e2089276cc6eb0a153b5e178809e9dab09a41844ed38eee18b43b84ed190a61faa767c0151d9b118c0444e2b88be38aa765c071006201e26ffc2551bfd3b26018807f1c1e17ba2aac85310e515462aa84530aa13b1e315862508b9396635483f91cb11cb6354872c9d8b1b4437f4ec3874e0a22074c33701d20e6c1a64ec186d20d940eb4ebf8af61492417c82f088d3af63ca880f10713aee1f9841e9cf739ec4524eb98f323ade44d886c9d6b136c26a87550d1e1afa759c4a703053ac61b4836503993abe45388a48d7f1a9c1d386be9d5b13a40d281549d5708042114ea983fa108a753c0c102a93a9603c800502a9206e44d881a9d470554750ce130f153a7e3ca880f10453a761bc81cc9d371a8c6ff4e99865202e274bcd911d2b10dc6c44e9384b6170a748c37502993a3e084848909653a3635386be9d17051c1054e89893e19da743c13f01e11ec635383a70f613a1633787009d070ff431b4e698d2639a2740c39f07e60c9c20f4e7f8d3e19fc70486b7107f39ec41f428b86c20a2c3e04e6f84a639ba73ec6a90d961ca2738ce710259396e3558e5a9cf7229c4454e6f87261a7c73747dd91021f7273cc397083d39de2fe85b29abb22444474c439aba0a9c6214e758d261c02739c12f1ce31dfc44a4351866e0d42737c2790d6e39b63ee8881112539ae19b8397069939a62fb86fe83a71fbc44641cf839e0dd40e94e678646193a732c78d1cc7226c3e246fd8d2617dc2d5866d0df9205634b87008f031e0440a47ad91221eb2433c88110cd3986353868d1cb60d9c35f48838d4e1a441ce86be8f0b1e14441865c9cbf394c3d44e5d8fde1eaa72dc5910b851fbe45087ee9cb31b5c39647f78f0a1fdc1b047db91221f6a430c8a710c12f4e0328bd28f631a2c35f46718ce20dfa3d7c39104f204bc3ee88810f5d1dfe3bf87b09caf0ce435486d70ced393e351858d1c9d0d2e19b834a869f0cdc1a74e55828601ba729c8a7107d3946365872a9c9f10cc2dd4a958bb21e9e10a82968e0f21ec3d3470389ea059a1a4c337069116ce38386610e0516b61c783891529109e2d686630b65108e213836508452c4e5818b130e722c52726c1b71c9703240b34e498d3216aa723c75d07e61cb21d2c3a505113916437881d91122072721c373083d12d635284b49c830d8471fc7e3051722443fd4287850e0d9c1454e3d80660a8c03d8e3b860638e63c6889b0fcd38de17186369c6b0e5c2104e3380fa1424718c7911c5f21ec4244e2d84be097431b4e2b8bb21172714c5d308b9389e15f860a9c4b20843eac8530fa9388e27b86769c430b540494e1f8bb20afc3064e1d89f61172114c033045201ea70dc6eb0be501ee038807a812701cc04948259132209270cc0530125385e3c5879791321e5a70ac13506fd384e44c87b49c231edc44d87989c1f21cc4298792845308a4706c78f1c1722243e9485990b62162704c4890961381e1fc86d7076d3816240809e847b08c411e80269c070f740ef84128b8b098c2e2410f897a043c26e4e01810607e40c54dff8b1a16e26fec22f046e009a358c69f0d61) (q (ReplayFast.packedGroup 6 0x22243da87a51dfa2bf46718ee71a293bf6221843f19c2344c773c0c11d6705641e080e097f73b9c50b8da908de3acc65480a7087a2fea759c46d08de15ec22682730dba119c3728eb3195632b4776871f03da07cc2a685231def13043b84eb3814e3aca76bcc5d1dda316a759c46708da14ac13986e5037610f47834c2b889e092c19f83cd07560a7250bca171dcd2efe1cb841c942f36a417c8a17017a34e43ca8c5908de32a402b8bbe942f09cc372846d142e1e5436e82f908ce02e405e805718562efc2778c5d18b615e457e85250a3e30c60e28eb2977f10242338bbf0fc530ae2368ef7186234ec3f1878b11323caa50bcee71b520be405c80bd00ae1e5423384431e9611b417c80b91e9202f402b87951dfe3b5c0c681c5185634dc2048efd00820b2450c8a11090a108c3b58a169dfb015c3ca8efc9e933d24773cee71b513d3e7a68dad08ee369a7a6c46d08d636f27a4c2f9017202f402b879508ce110c7a48dab1e9734e462c840900fa2efe3c9878d10a6226c3f587c5060a0b2c5df809e9e930be405c80bd089e1e547a48eff00ae1e5417c8ed7031a07140c18c2b007e3bf668784410bde112c221843f0b4235a462b807d0f1622643da8efc9daf119c76b4f4985f202e405e805708ce110c220843f08da3144698807d08121e4c3c58853113221cc3f587b50bde0c142d082cb1ac6027c0c681c5042a342414e83ab02ad3bfe17c80b9017a015c23384411a76316c20487e30f261e2c429889910e61fac3da85ef060a16841658d6d013e01040c681c51dfe344a7a3c1b71e2509ce1398da89e8b13ec0b44f4384320a72776c5811dd91c9e39385529e833b946e04f3f8e3e18e279ec68b0e09212e022884a9e7710ac33b4f398bbe3cd279bc11d00cd35ae5fd8dc704e2177c6b58f3585761e9a799c21504893cc63da8ea49e5f384c43548079136201a787c3a108393c362ae85089de70e7c20f4ea7888610fc43588731132214c3da879302aa001403f4ea5888610fc7534c2b888621cc779885318561e4c03e4e338922142a6e4c045042a3c8a685c2bb0529321643d88088f2b0aa41538c588a0b203c3ca4273888211bc2368ab30a0a09cc65485f110e6214c3c9887110f6212443588990f6a11bc6858c850fc63064237846b194a06dc63f846d195606342338443087e05540608c770bbe38cc6e48ca29c6705ec27784610d5e11740f98cad0816237a6e4c43f1b91342e204886d11361f145dfc18d090a079a3f1c44300f909ce282818d08d6110c21f8273037606cc7868d0d01463a9462a46af89de11840c085791e3d09ce237846d156611ac22182731e1a21cc42987930d5e2fdc050807d18a91abe139846b1a6a3c34438887b10921abc6d8840908de11b4559886d11361f9c18488090f8a36ec282818d1e0a09c462a8d67008a1f8a425c2bb01111f8e0f183d5023a048c19f8cdb0302129c07d427384e61f8a3e4c87b0f911f8e237846d156614140c681c5177e212c68587e301422f626dac7e706091f8e22087e30be202845fd47e3881211b42378443087e21ac43688711132226c43d87b50f8a1f9c404815702aa078c182830907aa0eb406080c504a60e1416d812d0f5a1f8a685c4090a0a0634237846d15660be422184411e1e36d42f88ef318563b946854db598b236d42b48e329e1f110c2208f0f18563b8c6884f0f8886110421f8ef30be231645fd8ef500fa337c3c9878b0f1a00fc42988991136202c3da87c507aa05540f1833f017e047425380f69de7110c21f886b1a6722643da815705e233de1d58bdf8bbe0a747798298909714140c68443087e3c3c5ef8cf701423a94618427384e6212c6994f2d9136211a699c43f1e1e34cc438887b10923726242850884e714140e28dc908de11b4559818d177e110413985f11b811fc62ef863884e711840c6886b10da21c444c889b10f61f143f388091e561024182830904a609cc13881e307a20f54091812106620f84328c65111221f8c16d46518ff61fc41b0865106853cae3da84ef031a119c221843f19ee0bc478e81569e3f129c2904f1d87563c2e2ef829d004a11726e4c0631e392efe2368443088210fc6e38d3b1e5a344c2f884091d4a21ac4368c5b1132226c3da87c502aa078c05f80c1023a33840c080431e3d14162378505194d1abe21f8f2e8a0b11bc2368ab30a0a11ac233844308821abc0538dc917f63c1c5fa8ee501462efa432c865112222a26e4c46d08de2acc35780a31b823c1462b46af88de11b4559850508d6119c220843f1e1601dc0508dc90d5e2fec78385f11e562fd26e4c46b1b7234dc6e4884b888211bc2368ab30812212c79885f0909736d42b4884a9e6310fc438887b109236cc797c5690a11212e237846d1566212c6da4f2d88da110421f8dc71b6e17c4795c5691e4b21c471785089b9334dc204846f08da2acc2828f0b08ce110423084ef1e4a372c6e485f110da226c3f3830505963ca604f801f1e4f177c22e4f2588ce10242208bcb0e3e371c2f8886d10e2226c43d87e710120c1418482cb04d209c404f8d6d00260074791833f07a93c8e15d82449e3715f42a94f0b85f2119c77b84091e16226c3f3830505963c5e04f8f1580ae02f2785c44110da17c478b4f0797ee2ff45ff8afd89de1c7c57e4ef788d611b423384430882) (ReplayFast.packedGroup 6 0x1abc63c8ea507a232041d5817902d6149401180d10dee31623a9c7531a7534d620480a118060c1418482cb04d209c404f8d7100260074791475388c2110415485f110e221ec404886d11361f9c3e2886b11321ed4239846909de34e469a8ca90ea535ae1788f0a9953102418282cb08ce3c741e847538812119c221843f0612028460482711aee01143a9818d038a347c654815507aa078c67680bf067e04740c080f08ea72f2c3a887531acf2adc0418a3e9a6b11cc23484671a8e2bf40c681c519f21abc7528cca9863110415487c70be221cc429879304e611d42348d1518621f8c60d4d1588e211a43f18c60986309cc15484410f8e17c443988530f263454436889b0fce11a417c846718622bf4378818d0396071469a84090fc60c1459282cb076e2f7a69ec443087e1f8c6168ea502aa0f540f18c25017e0cfc08e80f49a6b30cc7538cf89a2b11cc23487e318cd30c6154827308e611a468a8c308f8f09cc239847508e211a423386dd1a6a118469e8cb1196e13bc3e34d3d9a6a1b741398d391a7711c42348dd69a73118417c846717fa11cc23480a10872302269ac27308ea11a465982731a6a1b74154847308e211a46eb8c3185f2119c27785250a3e2ff463382f908ce351c20487e30f26214c3f58305059630c478b4d3588ea11a4659847108d2375c68ac46918c611cc23484671a6a2bf40c681c508d20aa42218441087e00d403d879310a621cc3f5880b0bde16642d08d431a3635cc2048ef5060a0c2467482cb04d2345269ac2a905f2119c2218441087e351c20487e30f26214c43987eb101617bc18283090b32168416582691aee3c5c0c681c51a3e3bd46768d15808e08546154d119e5a20ca686c86d113620ca671c2cb06092ff657e81cb17f9338655b82c905e2177c10a829d1e2e18e40e28e068f47226c3d14cdf86ea1072656cdb908f2329a5ffc3ab0799285e07087e991121e923e5cd5d10ad14c610a824a895710ac2f0845c890b178c2f0867684e709cc36e8a17090a36ac66f82a90dca36bc2558da708f232840518da708c21b742988bff031a34c420484791942118468480a117e632a466c81811dfa15645fd87cb10a61fac18482710fd132a60918ea51713078c536c7b511321f0a298c46117fe119c6d38479194202845f98d3108123d3c2308b7f1a12064c178809f00ba14c42ac8bfb0f8a1f2c44d88530f6e1fac752830919b209c40c087e99096358a298c4610fd2020c29289f509e214c425e89f28fd329ac5368a710a6e1d6c53944ab9b5e118427785790a3e14940bf81790fd215e42778467194211ec6d68afd0e3e12ac2a647e99b5e15e423084ef0a4a05fc698840902f234240c08cd90a3e124423387e9031a3a943da88990f86078c09180a117e51fa60bc8d0903023364060817f1a622dec0508bcb17e6381c091802d01b61e9444487e9060a0b2c04f8083003a0a52242c273090a2e246e04ca585e21fc25c4c6eb1b652ace38f8f1a890b11ac2378a1704e61b74230848502fe1ee40518ca48f7313bc75f4485942e1184237846d156611ac13986dd090a34d46dd86e51b7e1ee40c68ca9081211bc2358ca508c22e2475287b511321f0c0f1812301422fda3dcc46b0dca36fc69a84610dba1ee4654cd0d17ff05e427a8b8b8b0614923dcc46b08de32943728dbf1e9e118436e87b91713336c0c085831df91f3640787cc8f73119c0508bf70812110c220843f0182048c01687b911121e9406c833f07820d040ac8d670f6a011444c886b0fca17bc18283090b320b2c1348eb304951ee63f487b90bbe3b9a242ca1708c211b423782730dba119c2778485195232ac3728cad0af21f1e57e871f0a4a147c2a681790957045c0e683f11ded1216237846d1566285c13986dd090a06340e581c509561b942058d391b8e15b41788bfb0f96214c3f58309014235aa255c4ef08c20be423387c717fa108c69e8b89171634542048bff19c6060429388df0956128c62cc5db08b92ffe75287b511321f0c0f1812301422ffa5fec4ef0af21c7c28f854d0d5a122c26084a50ee210741b183670bb6117421585c305e218f22edc5dd0bb619da3e3c4ef08c2372c69d8d130af21024292818119c23a943da88990f86078c09180a117f9121613986dd142e11b424286e51b8e13bc3e3448589de12143e3c46108ce0bc4794448588ce11b423580a11e0e13bc2308dcb1a7615e420485250a3e06040bc849119c2344c09180c1005a036c3d288890f8e12140f44a1784e6110c2208a1718b23d046d94cdf9b561bac6d24c5998b21bac6294bfb8812079a50bc273142e2fec66f8da90f2a1b74221846f08d6329462a8dbb0dca36fc2c38d1108b613d4686807d0f261e2c42988990fd61ed47738cdb02fa3bf625385289dcf119c221843f01823a940ac818d07560ef418282cb1daf0a74759c01d013d344636e8443087e149428f817d02e6124403e8cdb1d66343266fc7950dba110c21f84ef0af6149428f817d02e6124466f8c5119b23b9c6844cdf89de1e54233844308de11b466f8ca9183232ac63f8c770dca01f4656878b1dda22640c68f3099bf11b43ca8443087e3b5c3728c5919be3444773c07d1d6700c4060878b0f1e226444487b50f4a3aca76bc4670376029c277852b088610fc76b8f0700fa00ac3c5878f1132))) (q (q (ReplayFast.packedGroup 6 0x377a16dc7530d5e09cc239847508d2110421f82a90cf210243f1818d05b632bc65b86eb0be221ac43688711132226c43d87b50f8a202442483d507a2142c284833f092215ac65c871f07c2194463c885581ae078a328c04302ea032407c43e1875611cc23a8469196e2cdc0c68467088610fc64081551d4a02fc63c80430bbe03dc42a810b07f6073216dc7e3038a063420482a908d2110421f88a5111e17c4435886d10e2226444d887b0f6a1f143f3880910920f44530850b024310241ea83d108e611d423483050612078c06b80a102422c7416d8bda82430e141f08253065e0484138865094c30eac20482f10bbe0a6405082bb180235bc1388308914b1024154847308d2110c220843f1ba6347c37585f110d621b44388899113621ec3da87c510122124618815507aa142c02180bf067e124407b811d03c51f8e20482a908e611d42348467088210fc3f18b37195e32dc37585f110da21c444d887b0fce202442483d10a120eac2ac856b19721c7c2a9845b19c6215631e829d0432085c2e147e388ce1024154847308d2110442a87e308d2223e3758dce90ab119c0508409055211046e98c090dd617c44368871113621ec3f38809060a0c241e882cb04e20eac04f8d77003a342a3f1c5f110e221ec40487e28fa70074124467985521d4c357827308e611d42348443088210fc69f8c871a8e1bac2f8886b10da21bc43888991136222443d87b50f121f4c40488490cf206340e28cf91d4a055c0aa850b19960eac05f800f000a124402182f10bbe0a6405082bb17c234a41388083044a0cfc07c467984e611a42398d4708ea321c23386790fc70f443e3c3ab0d6b0bc42ef8ed68cf309cc23484731a8e102c6a4871f0806101c5ad86af1a7e1d4c2388467087e142c28484910ab2154c22d84fb09f21f1c2b9885710aa2244453888f114a1c545318a5d0ebe1c1453086790d691f1e2348cf90806101c23a8c8701422f8402684731a8e2d645ad8471088610fc0c280430f8e0f4c1458159067e09b405f80051e6e03da3e3c3ab05e2020c14c47538d5e09cc2388469088611043a98dcd18c23b946ec47538d5e09cc23a8469088611043a98c1b195e3b9465a475384e611a423a86af0f8e102423982f908ce2e8413984690d5e11d43e3840908e6110421f82a90fc606340e281870ea61bac2f8886b10da21c44398899113621ec42987b50f8a202442487931c6634f23a9cb91171a317c3a98d168fc709cc23484730d5e1f8c17c846705e23c5a3f1c4430882374c7728c668f8f110c2208d451a7e3b9461946af84e611d4238846908ce110435785590f8e1f8c5d98ddd1bb232c46a086e508160aa42f8886d10e2226c43d87c50fce20245d2818d03cd2ece2bb86ae964f347c7908cec8fc7160c35747c785f202e42ac8b270af211a417c846717fa10245d98c65054e1f1c3f14bb388d211cc2ac8b270af22ff4204847505f2119c22082a9176606340e28bb50dca17c4436889b0f8a2fea5d9c4231e2e0bc46f4864b0dca28fc28d8b04964f11d4238846905f2119c6308dd91962350415584091a2a1f1e3c9878d10a6226c3f587c5060a079c165818d1e2d1abe139847308ea11c423482f908ce110435784230f8e2c9c6588cb7196a321c65c82a908121b942f8886b10e2226443d87b5101231640c6847108d211d465884ef08e632dc5998b3708c2119c1e883ab19522ecc6404ca988e211a423a8cb109de11cc65b846108ce3a9463c85df0302237c22e4c5989de154c1e884610756177c785845d0c5a25ca593c7c705f2108c238846908ce11045938ddd1bb23504372840b055217c4435886d10e2226444d887b0f6a1f9c4048ba5031a11c423984691bb6119c221843f07a20f5419f8c5909ea3464752815519ce02fc021818101f214445214c59875611846b54bb382f2290c46f816b0a42117406886950bb52e961ea833f1a692c9e3e38b2717491d3614f82a10e9a35d25d2c469087202846034b2789de1f1c17c842308820aa45938ba50be221b4438889b10f61f9c4048bb2986311cc2348d1f1d4a33b25d9c40908c20be46b38ca90c952e9623486e5087202846054b2788d2350a3e3c47508d211045d28b27183632d43e38cb8974b11c4234844118c237746ec82ab0dca3b7468a4b2788e611d423482f908ce13bc5fe8409164e2e865d08ba518ca0a9c3f1879310a61fac18282cb1e2e06340e287531a392c9e204847308ea11a422082a9176606340e28bb50dca17c4435886d10e221cc44c889b10f6214c3da87e710121e4c3f18309060a2c9c61682db84a611cc23a8443087e0f441ea8331070a0f840aa80c505b52ed66348bb517621d4c6904bb38552102417c847308d2119c2208f170aa60b2c5d986e50be221b444d8db49767108c6f48bb30c5a33825fec4411a8a352461987c785521b942f8887310a61e4c3f146af84e611cc23a847108d20be423386af17422e8c6ec8ba5196a37946a284ef15fa06340e581c51a3a1d4c632846117fa1bc41db8d6a8ea71024221843f054e1f8c3c9878b0f1a214c44c889b0fd61ed43e28305061205540ab81e304a60f84062839105b70d8471f82da8d5f09cc239847508e211a4233844105521f1c2f8886b10e2226443d87b5101230c42308753166e2ccc6588cb7190e13bc57e8409031a) (ReplayFast.packedGroup 6 0x2c7278fc0c110bd3c7610c85ae9e37091412485a906993c460c687029e0f298433b85d708b93c16178829c9dff1ffc4284efd8c16183c37c864c89fb13f41da816a9df70ae43054ed788f23b5a07dc021049103d607d801501e93bd615e82489ddf13cc27a87889ddb176415c82969dbb117c2d485a71db93b9e1788a9490db1bec3798a6110da19da771c1b31a753b7653085250a421bcc7444d3d8ba60b0c69e4ed7834a0242764c2bd0c153afe3c6807a9d670e641a64ead8b121dda753ce1700f53a960f6809e9d470fe436b87309d27112422a860a9d1f219c3fc4d3d8c82182a3ddc47b1a79111e3dd84469d030b8454a47bd89d220bc3de81549cc7138c0ac4e1589c2141a0a2c1451c29394628280789c8f0b2c54a4e3f87ea1e22719c6950e012c9e1068b269c3b1c7c2a64e198db20eda704c37f1c0f044408a80269bff1e5c0484de98f761e6c0484dcb818205526e3c799012136fe2c285249b6b0dcc14245e78bce142a2f4c499007217ac2f4850b103e22ba6d6c2b7163935ae23e8e1c9acf21142834d3d80963882431c2db10c534ee0b78e4a9a730b7c1bf4d358c7a1544699c5b5095f12bc21a4d1589c6055a685c03100f533e62f88ce3888a142257ec16f113122c627d887a915f1264218413d808e04f2453c4e301820562015c02b00f12286274807e913f012c048489b8096024a44cc0c901e5224603d80010125223e16a8ce09113069442f888780160242141c5c905aa188213ec27d05060dfa2eec6690bb922060388ec8821f1ab4087407f806201fa390c4810e4121ee23e8eec8e4f11f439348778d4a3a3a42fc0751d59216e3518dfe8b771a8c2dd45bd8d4616f22dcc6a30b710ec619883b089631a9425848178d4a382235cc69f0d711ace34f86b28d6f1a7c35b44b38d4a12ca389c6a10e251c5635087148e1f1a8438747178d421c5a388c6a10e21054e03a815282b301d40ac415780ea055a0aac07502a90256039809486870cbc1a1408f80e6023a04bc073012d0246039809080f301c403c407d80e201f2234c88f08d23d32407c47d15f91f8640b87e08f67205c3d9478791221e1a3bdc8910ef52036407880c8faf203c3eb47bd901e1ef23cfc80f0f3d1ffe44d87fe8023226c00847d191361f42420c85b108120f642d883c90a7220442f42db91420b6a427c8a1113d015645380548f7f229c3df482d90a622c2405c853101520ae43d88ae8efb22243be47fb91321fea3bcc8990ef120a644c8876904f2264427465d910e1972223c82b088d1ffe41484468ffb20b422347fb904e111a1b0c7ff06c11fe63fe83608f0f1fec1b047838ff20d8202ac78300a91dee3c3805480231dec008477d8efa00423bcc7790021338623a80731c3132a63558e92994b1aa47284c598eb63a02618c6a91c8d16b61c985ac8e531aa439447318d521cc2395c6a90e55123e214848e8e5f1aa439740d3867a034a1a6c3370699170e35585c28b8b1aac2e245bf8d5616fa2e0c6ab0b81165e2158596897b1ab425e4c2b8ebe1ec254ac2bd152901fe03880c11d4601fa605c021052205aa5fec2b50f4d04f61bf813d068a03c25e5c2b504912ed6122869b1cd529862798a609767010477d487d90a621f25d7c2b5048d2ea63858620974b1b4414d4ba180b2016c1bf4b9188fa13bc2bd854e966f05cc3814b2785960a5a58ec5df05c60a5a127c6eb0a11091e1278017048d298e20e8397074203c20dfc1bf06fd29862788676914b381c652488f9e9e11c42398dda90030d8440b8800910b1dcc79e87748f6f226c3db48738bc23d0a423ce63108d1e3644d878c90db10a422e48558672381a424c96d12f21cec4ba481f909221ec40f48098daa1cb23f6c6eb0be11fae71c83048fc70bb41bf47218e420bd431c474d87e21d340ea47c790a60b2c3f58304876f0ce41fb83b68f6b0bc470246af888210fc37586ae8bbb19b42ee85c30c791e962b585088f130ce41db474d86d21072221c7c903c509ce20483048377178c33b404d84e601340dd428b88160f420ddc46908ea32ca090c2bb00bb085414d404d8242028c090827308e211a4026828b031a06ec0d98d1900ba318417c8443087e01f4699878a88cf177c14c4347901e1fb2145c121014e09cc234804d00ba11c4221844105162f046018c07068e3b94600434788ce029c221844115fa302c3728ee2851710e4139405d85521d32026c44108d211cc6f282a918ce119c2388ddb0376029c604802b00f61e4c42988730bde16643c788890f4a1e3444d87890f1622643da880b0fd63c143728de908863b946e98bcb0e361c8c277857b0a9e1b745d78bab009a0c1418482cb04d209c404f8d770026007402f805d049630ac1bf83470a3e12ac033c48b0ced0136238847308d2376c2bd804d17522eb40ec8475088610fc2008407077a100c1e387c70516056413680c100ce33b408e817d04151f1e68f81730e06082c59380bf023a03623a9c5771e3d1abe79285f087c30bc42ef8eee85b7221432e412184e611cc23a847108d2119c220843f0d5e1d4c16d8dcd1bb637646588d410dd60aa420485f110d621b44388899113621ec3da87c50fce202442483d507a2142c19f84910f8e0634090865110aa339a090c47108d211d40908cb085b709cc16d83e08cf33c4452143e188d2)) (q (ReplayFast.packedGroup 6 0x30be37b86990a45020622d844d08a6313c31c8fcf05c60202613cc2f16ce03046134cc587f60fdc78c4c4f8c8618fc0404c43894a2982040c0810592010405b4bdd86ee0fec8194bbb88de02525dcc03f008602da04bc05308ea025a53cd02b0a46129453c4b3d88b6113431f860694f340ac10584f509e63fbc20d84170832113453c863f1fce0afc15e8b4720660bac1658b3c96ef1a047d24b3d816e18fc5a3844d1fce0a7c22d86070b32148c14285af0ce6129c248902d0052208e218881910461e5c282807b167a338462b4b67985e307c81b8c6e96af34246288cd91b4e3d346504b4788b6114c591c6ab0d5218ca53cd02b0a46082c20d84170832116c2298a79168e1d6c31e82cb094e082c27a84f31fde10045aa8b5709de137c22d8cc5164602b45b3829f053608541578c4296cf2d9c1828c9d1b3a335c7a68c4e96cf1f9c3f2878d0f2e2cf46708f431b712cf660f8d0b18f52c8e2778cc508b6113405b884b084e3d3c5308b2316ee2d9c5dd8b3d04e20aa40d284791f812d5e27a845b1a4e2d5c6828d1b19062984154846f04323d3c182829b0fca2ee43cb80ad0126012c5ee4bb9816e0b245d08041047201ba5aac4f509de2cea5a3c20b14f240ac6fb8cf496772d5459d8bb920762d1a817c04701e133d61058cf509b537de67a876d0d5213d42798fef083613c4277845b08ae12f41b881190226298410c829b0b2e009c1208081059133d622d84530eae1da43194a79a056148c10584f509e63fbc355903320621304355820b0802106420d84f509e63fbc815845b082e40cc817829b053e1aac81986290596148c253834d14f127fe4ff89ed078227ba662ccf51bee40ec6624a7989ea13bc53c503d996633a46eb903b818240da53cca8b14f234146879039860a3efc6704a799d2e0c143f28a790f2e338253ccdb9034a29e2545cca7150310dc6594a79951629e41e08a80a06f3d0c81ace1110bd40ce78c887306762982818c6310c521db2815c20b0a221d8481584d6a05f115c010801d002e046c12e4fb3808e03d407983371f6540b65d0806ea05713c4277810e998311c4660502989e613d422982f101561ad470c80a317bd1ad61058fef0d6910ee21d8d68a04f172423687fa9bff37fc3c54ef18e3e3bc2812c2ab0be1221e4438154a047138c0aa50218f1a3fea80fcecb203b38c4283501ba00a3b2a80cc4990a0e38bc41a8486a02f138423587fe8a5335cc21b8d688a47148c2268528a02b1b447f450138e161502808c0e10782142a807c4e31b95403615f900b8bb20a6a804c81f0a15401e406884ca00b3af424350038f261e7403d800101214006010829a9fff02442718ffd801605527fdc03500f13fe644182448c2319f435846098c12113c30845c58c521712618c5431861217612c82848f671ecc42e425d804e3b7c12e837e8d9f03fc0ee812e8d9b1b34367845c9fef07c404c81d487d30fa43884ff588c205fc2904ff38bbe2ff27f8c6810d6d3fbe1f68788840308042104fed8d861c427f5c75107fa18b4652412b81ae04aa7f4c15b076d3f9e2e9860c9fcb1b2c3964f0d89c23c327dac073034a13a47da80909fc713bc23e845c9fc30ad410a845b09ea13cc3d3829b05be1e227efc2c101113f262c18fc890c7218c2dc4f9f8b8e1b7430647f38ff621ac2f847dd8fba1fca725cf9f1c953f760b98fdb89ea14827ecc5791c393f5e021818101113f5627d8fd382ea392a0a4c149026e0dfa70ec47d1c3939360b78e4c9fa31df43c74fcf8df2161c292845b0c0d3f363cf8838802303040084fcb832202423ebc7d710e93f2637c851e9f8f3af403c4fc58bde383e707807a9f87138c3ff47bd81821ef27e0c303012a3efe3cb87e49f7b11e40cd80949f771e5c7d64fb9803601ba7dbc4fb03a93ed63cf882e9f531a6c7d44f058bbe3c127d9c0c706fd1ff615285c90ffa3e4a7cbc4f91f2d1ff62aa87fc9f6300ec2d084309f5f08547954fad80a611d40484fab9106135a3a9c4ef03021d4a7d4c23f06953e9e16a80949c4311ec710450d8dc615ac2864fa587121aca7d1c0c11efd3e8636b83f90e553e7e1fb816a9f3b3e0c7cdcf6d1f331e7c4264f978bc611727cac191113d371e15b8088802301d402981910022371a7c9c5a11eb93e462bb851e9f1f117c3054f8d829604e41bf4f8b89de38aa7c4c4770ff53e1e1cd834c9f0b10b44b74ef585e60bd41bf47e3842a3bd2174c2e90fc53e0e2af8e149f0308cc0134f7f83263df62748154907b160c28f44ed85ea3c5a0dfc1c3037d13ae27584ed093a197641e865c9ef7138c0c88de902a93de63fb8f778fb209e27bac18d01213dce3e4879a9133050c44c4e55807e39527b8c04100de09fc05c4f6d88f23db27b7c0c101b53db60cd80909ed703247b4c03f1ecb129c7b24f67807e3d960a180f29ec712dc2474f6180a611d40c88f5f8122385c03c4f5d8b9217ba5e5c21517953d6e2e98d6a9eb3177c6b54f57852e0a6c12c83f505ed3d4e2318f529eab118c163804501113d4e15f80889d3f3a7c45747078e0e1e427a8c2a300f53d3e10c85969e9b069403f4f4b9d4e33827a4c2dd052d3d0e23c81a501293d06078869d01e53cf63fb87a9025d3cde25380f49e63161c2924efd88be3bf2795c0f101e63ca634e834a9e4b1a6c1a84f238572) (ReplayFast.packedGroup 6 0x102c6934e6d87360d226c3cd8701250a561d982949ca30eac0904d119a2214226fbc459004d1f4e02781950121004e00987d29b0f1e7443e86209aff01045e54d5f85aa38ec03e4d278dce0f42047c19103ce1f143e187b70f2e0254047843f1ff906c606681b102cd34161cc834899eb13ec559c47d1565084e13d82130489335e718807c999316a42d38676998b156c660c46b090d31ee1c48342988b1bac617c5c91dd1309e19883e310012f7612a858d0b752f662368486977316a42d38a6080bb0af402e48a991521c4a5d1c40906112db62af84e1049d2d96155807a969f1424728884c967b3a8403c4b3ba03a01f2590c4ef06ab117c7e4412b870e04aa098c109102d04a6098835502512c6e66281d4955b05e47ed4aab88361e2a553cddf154310dc6e04a798ada15946ec4a6788c2212a507c3251de5208e08784d284eb09d473686b68a6314c416447dd8656108a355c489093918a63ee834289e30fc40e8836908410e9623a8cc087430e84748842083a7074c1a14291863e108a146c19102a504de0d2889e826b0ab403d41158a8a0ffc397410d941e28341dc8a1081a70b0c7f34081851a0452034c06915722a9c1dc8aac80d301a455583c1154501a61de83c7154100a60148a670dee02041488629026e144458d84f109ea13bc2298069016e0bc404f810d0749020627a84ef1c322f7441182f1164101a609d813500d2034c040429194ce1bdc31481370df200a41648291028e02da318cb9f086e2e1a314c4f508b6114c1718643104613ce42a8638826f299c2888b1b09e213cc27a84ef026e1e241ba83a5897a134a09bca670dee0e9458d802910460bac53c86ab0c6218a409b877494f3299c37b8515089a2c6c42586f90a220e9422d8a7914c2109c7a74b218216075a53cc6ad09a5299e014820316362ee427a84f314f23b4c2528822826f04dc7704889994e069468743a58cce0ce419d845b053619cc45286670672208c171836f005222240a383a491130ce4333882305e20b2c19b84f509de222429880471675222644484ef06e213d41b686670672208c17881d705c600a40a38a67087a2c8258dc029027e2cf2533cba316362ccc5ca8b4f16ca2db413881a50b42299a59ec6a70d7600a41d484f508b6114c09b84cf167a29845d9887310aa18e43af8bb9805207e42914bb385d60bbc1bf4b3d8d760ce427784f510460bc41658b3a914b16ac15e85ae91131be459e428d85560a32040c457176500a601486bb0101106e709879708f22222040c8a509ea13cc040817f0a2a106c53c8bdf03fa3b4a53cc8551fde1dc220dc41b0c861dda452c0290102145431f8b3d0d1a07f43bb405f8c7e3f9a014c45308b613d4279808102fa05fc02f8513114a208c1208c4500520a6c15e829f0a2a05f40bf84ef09ea0b2c6138a7915152d5e21b8ca694f329e4165807d0f161e5c27a8cd694f30b2c53c8b5700622cf41658a7916ae1664277807b0f261e2c3ea8797207a0b2c2378093001a35fc5b3c34104552d5e2778cf294f33d0c81b8799000a3afa120c6ad0d4e135a014c8a510460b8c040817f08b6311414d82c9005208e412082ef08a613d4279817d00be145428984f109de07f405b8ed314f22d5635e902c8227044c0134029914a208c171808102fe116c622829b05920a7c28a817d17720b2c22984f509e6017c5b38c2f049600a45aa8f4f0c6218a43b9840109ea13bc61384f509de137c03d87930f163b443cb8c7b19c22d5c237889b012a2f640d28bf698f70c1464e4b55859605f45aa8a60985f0b8c175845b185e29841b18288985f0b8c1758f4f1d8640c25b3c8a510460b8c040817f08b6311414d82c90a2a05f45dc8b67185d311619d821914c130be10a804104952ee6735834d073a3b4a5b3c28104d2114c22b845b09ea13cc040817d02fe017c02088a5042a0a6c14f851310460bbc17182cb0a2a13bc5dc86731e9e2e843188629004e1dcc05f840116ce13bc6228cf3006201ec3c98ed1185e1e2c3cb87931da20c046708d86988b13d46228cc9006a01ec3c58e1310be31ea622c4f509be00c4622807b0f161e5c66bcc8319c2343a622c03100f63d343c98ed1185f0c0464e4bb989e213bc5308a7986e21ad2411c8232065229627a84f30102144c27884ef0f120dd435ac4bd09a9017e1788ea50156004c00e805700be0a5c78c833910aa1e24452863d06ca18fc72d82c90b860a2412586630699020627984f508a60204178882320521ad437c8b3d1c3230bc819482388b6114c35586a90c790a4617884f508b60a5c14c801d1c323812146c2a7055a357a08ac2a905423112040ca7909ea13bc22b8081177204541fb82911c0e075a08acbb9010229e441184f509de115c5ee81d706fa04540889033051a009a5dcca7909ea13bc22d8e1905360a6419d821905de075c1be8bb8810313d453c845b002e020470c829a989f33a42c8c43719b902062c8808114f213bc27a8017198a075c1be837108b6386478c86311e9e2ee653088238dee1294291459189de29e427a8017198a075c1be8371185e29842c884530b320a7c22d8c4f0c6e0b2c1718cd70df20afc291849100522ee44114cd78482109a627c241189d02062778a7909ea005c66281d706fa0dc422d8453010209046178a610b2218cc627c63f084d)))) (q (q (ReplayFast.packedGroup 6 0x3ca5b1c4991f052d7e27a816896b3160c58f435980ea0d625a9c4fb21312d362d082a50bdd2d2621e843717f2028462b4b3f8b561a6c12243f787e210720b0c3f702c2074259cc55f16da211c5fd4b1f8a4a310c2914b198ad6285e20681e6939f015c0208ede8487090c7c040fb802a03ea451c18b2132061a44ece3100f520ee226845b0c191dee21b8db28caf176477d46558ab6159c6aa449d886e34da1e9c45f1e0d0d6e224908486b313a43fd4357980a10e46d4433589c6138468c41b389d2064c0ab4159867a0ce40b540558ac615b46f8402f9fa22ce402a829f006a01ec3c987d5139e0564858849d005e0af45b1415980aa0a7c01a807b0f26202c5b48055053e00d403d807106660cd43c587791c261e4c40587d50366117c27f8fd106b6195c1ac83570caa0cc419785e5142e07641e983cd08161bb4451889d0f7e20ec0ac82bd169200bc21b877a82b305640a984e9035d20ee0b9883a8367273c02a829f06620cbc01a807b0f26202c58c8b1f171a3a8483a9041169a2d0437383cd027e06cc0b78bb1080216241054b1f814e2c7a58cc9cf142f015414f8035167d273e5ba82b900ab01547da483b89ea36fa32dc07b1e9e0f3224ec0a716310d4e10a8b4a80ab2e6484681d9142e16648478fd10cb60d6c1a9833506b20d5c32a8333065e00d40388b75087a10dc153807b0f161e3c3bc87e9103a1dec02a84310f821ea441d812f139e2d4c27f80d90939273e0ec814f036606a453489cf0d3604fc7c34b5396a63a845db4b3f80f61e4c405901f16bd285e8478b3f16b2285c22f8035054e01ec3c9880b21562da61538331065e1b741e94b4b853638fc14b4a1788be0cd41988035142e2d2c03c878b1c26054c0ac818d09be13a45b9847f2079285e0a7817309ea428c8408a1696b32cfc847803516d22dac8508b5896d313fc8478fd106b60cd432b83590caa0cc4199832f0bca00d40388b69054e01ec3c9878b10161de41e683d308161bb421b88a3087a1dea5b4c43716d12d162b18cc0967f423c8468b3f16d62e348208ea120ea1b745a68b4121523b8a59fd08d211e2cfc5db8ea116a641d45a28ee3089a116c30786dd20812cfe01a8b71215a2cfc72690a700f142ce3c690a4a11b423c8468b6b21632d647fd8f4f203d42be2b48bfa967f2cfc83a8b70a15b2d2c7508b70a157176430750a9889a116c30750a78f1a2dcc852c83319894106198832f006a4102851cb4b1dc62cfa820c2a720814286153901f1e9e01ea84fd00500f1427600c80250489426e23f809ea13303240b650978cc219b42d750958d5a045c1bf5093872e4112847d08f17322c7e21e8b1ea123176414d805d1e392ea623b8ba8a11f3f440548b38a11b10dc5c04fb59fa22ce275ecffb1d7a3a92622c2b318893d3623c8fb4802311d4008489188de2242772c4e91e9917a622285e89db701c4772402f805e3b6a837c2b320dd1c8e2c08722a11719f435b5089856601f2014c587005108061cb82009fef0fec7fb48af807222ba109c0410425412e1ef904aa0930f948244c7b8d0231ea7f8c3891fe13d8e27b8f628ea711843a948b1836e22c27ebc4611fad01762ec805ca10f1a5c074508588aa18327b5c1771ed540f62ec857b08be0cc41978f8b0aa6215446e805d128605f41a886fb2079420e27a81730a49420624885850a41285e01a8335065e285c7fd507f87de0bda83ec5d90c19185e30b8540a03f0a9c80f507b8d3616aa7e8cb8100e6014c7e8507982863dc2750cffb1d4241e244cc03f11312bf601f813b15f941e619a83311cc53f4619a8333006a3f447fd4e839d0618ca827c041209d41de2bd8520a0eb00d419a832f1d96126450b4e9f806a3a7c76550738ace121a50bca170f1d41c609180d89e4305dc7904edb86660cbc76d506f86620cbc37583d2a0db0ccc19780330449407e198832f08120f327c9c2a51f253e462778f908b6b138480f44af8b6a12bc2a7506b85aa38f2834c2c9052d3d960a18f6490af3a9475e807c8f0f1e1c42b85709f1f17647c7506780963db279dc4e10a1119462148f3a873711847eb81810086032427a865101e6149c34b839b05760d2a832c2c70c1d418e27084710ff541862a2872c9c9b13ec7264e198bb20a5a556c4611559058e0b18e189f130a7c14b463b89c23e2231ac63b08aa18d282fc0c902c9417625c854e9fe70b8c7f9505b8a6a04c2076c69d01da3e1a82cc11703ad415e0328278a0ab19ec3595053872e414634b834aa09f09fc124504d87fa1cba825c7390e271b0c3894d8788f6361a706ce0d04554126364871281a719040695047809e01443c3504587e2108221fc39d06990406080843ea0870e74348834aa08301ec1e98f4f990a1e4221fc0ff1e9e10fc048503f9d5e1f6281ec69d0a3d3aee1d187571d7540ee00281549c730c2471c807ca067098c17b47238e4606f42a950318d1a1afa12dc25b05093d9601f8fb91ec940ae04a8fbf060940a620586e70e9140760c880950f321e343db8079000a054a7fec5590aa53f6e181838b06093f3e15082729f9305e40444fc1854e01f27a8c0331ea13e9613882a306113d3e06280ff02a93bce2ac8b3a9dd30b2c79c4ec38f760b5475f413788f204da75fcfbf0605176e33b85db08563f8a752c569090d3a4622c863c9a4f) (q (ReplayFast.packedGroup 6 0x191437c8608901b0d0415786e510193e2e23f8f8aa19b10e40548c049c7707145a9452f89c614ba1abc0a906ad203671d880d0be9432e34b8350826b00cc09a50c98ada121a863c91b0442249a862c03721870d0406c4e0d8682383403d4d0d9a1a3d72860c4371b850b861708eec886320742184e859c62318a332c6651d0942c62c28b10a15314543075099894e0d52842c0171dd901562b48054a0ef15ac6e646718cd219c2834d00500f506260b681888947128c06580f2a0a73edc0b54bb584fe010410a8bb517450a5616f82949fff06447ff4261841a1de212ec25d04c20dfa81fc56d1b892e965d28b4aa04b0ae4306501389de05f483b489d806a22747e2c6e71e193e1e0c98c809e7703240b780f09e0b11ec27481a520253be61f986389c6f177c71b4ee3866e430276cc57d1c391fc638f82e30fe13a261d184209c771b9420683d49be337c45cd413d82de04f213ac39304e9304e60984391b89383e2d085ee9aff17442fa4d698dca407a275c2b3006a14a42d084ea99ef17442f74bb18d363e1a5d1c27f1afd0c0e0be8302969304fc0be84a721520c0a09ec0c902792cf62e48ef88aa312e40dc85509143168437285f490e71a9c35487748f4b02cc30ec87906ad174601a8e0e8b6f1294744459f8326310a297c6e30f4913b635086a30c3906ee14e8873037513ae2e48fc489cb157c79d415385963f3a03fc07f02a63642239c17316bd103e24c84e11db10f86063908486071614253852282a701fc6d4843902a50bce09f858502fa148c105905301e908a606384bc82a7054c03f8c04839704fc25390b0839333a46eb88a11a3506fe1648ac282a7029c0a94155967a3dfa0a9c07f1a86054c5a480350ba22d943c887c90f2621f42aa878b055601fc03b8071037e050c0aa818d0326346c6d48b9f17362e745cc8ce908e207246f085c91eba4264273859f0b36139416d81ca8393015c2408e0505e613b20aac5d102a606fc08e8155169106fe5a4803516ca1e4c76885550556015c03f81bf1dc607241348ba2839706740cb853b0a5e18841678783081e04940f441bf9692015c03f81cb037e1ed20e5cb490556015c03f8077039635cc17885df060609a4114820d20d10c0e2ef806f002e41a20e5c5a11ae506fe01a8b650f16384c02b8b9f1736072413d8281037e346c0d983ab07c10726020806e82a72d242e8806300fe01dc0a98da91bae11fc78b82cb03920bc46f041c9806a2d943c9887d1da2155415585c908e63e4c31090251fb60c1430f8303209616dc81f827682a72d242e8818d02a604740aac03516ca1e443e4840903c5054e5a485d100fe054c01a8b650f26155402b8b9f1bae2e6c77181c9039601047c0806e82a706345a4803516ca1e3c40e878b1c261e4c3ea82ab00fe2ec41348153173e375c5cd8b9d173207240e281cb1a363e046b985a11f6208a4116800f04221a240aa902309d5054e134818d006a2d943c58e1305562e7c6eb8b9b039207140e58d1b1f0203046b981530b420eac114820d1e092ec65a4805700fe2ec472a8ce89763063401a8b650f16384c02b8dd7038a346c0608153075601bc04c8bb08ba301fc6ef44e78ba2139c3fd4bf989ea05b203fce95087a10dc03f80a717f1220671d8b6480ff01fc43cc43705eb10f45fc407f80ae2d2401a8aa116ca1e34419878b1c261e4c2aa843700ee12745a28db900fe35a45a68f93088a370c1788e05031a07146878cf702ad01fe21b803516ca1e34419849d168a36e423f8b871706015c3c787e90f263b441558077008201fc78b82cb10f20c0c23682691b860bd40374879906610dc2438ea50ada1dec6e284ef101e21e46e1407f80822e1c5c18057006a06340e481c50396343c7c08e5500de337408e80c100fe036c222842d110143061cb837ea17f15ec2778726a17b05ec07850bb8b92187a85cc4e30a0f126428350b7868a03d285ac2a90dd617d2858c17d01e542b61f7841ea1571a9c26d50a9a0a203d2853ce450be5428e2058d48a1431b742914a6d94da3c1a5c4c19317123e8a728c5c71ca142662e484730ff5423e15486eb0fe542061f9872e8def128484045db8de21bdc2ed508d8a3e13043b6508581920742840c0cb1ec533e67968eb719f141d62278f34a0831bdc28f503d8ac63c1a355c4110e161d2232ec4890cba1aaa817c2a90dd6407e2e485f09dd7011415d8eea9ffb171c79a4cf985521bac67c4fd188c206042934fc990c23d3e44586b68f0b1e14445414182823d3a682c8210aaa17d23dec0750f79033606680268ce708d46824667866e0cec33386730b56092a099c03f0266031c0794fb580ae1ed27c0c28104f60dfa1e7c40b0dca0f3a7a7c345205d09ce154827285d3009c06382e882c304cc063811a822304440b04f0783262fea77dc54b0ee12dce020828116e53a86010824496933a845a483568fdb0aa43f64ee39ae63e4c6f04ea181422d246314e31886e315a6f8c4371705155e2ab84c70aa51fce2e487f2901b203443a4dbf82f2212a6aac4a7073533062308fc885eb0bd41798f8c988710442b281e69763005c78c4b8da0c621145b648798b9220cc43c8bd90c421c247fe4b7582f213d429344ed82963e340df84ec96e70d141224b718aaa17ca223c07509d2111c7d14b6b8e162c1a5b4c0c902ea) (ReplayFast.packedGroup 6 0x8c76385ff0c9d0fde75883f684c718cc1318638a2eb16542e1842b004d15e62378579090d3de61ed825307163de28b9c2390f4d38e62048e38a1571ab485551718dba41f2834c46f20d145be5868b0f0e862bea802d0051ea145b68028b64910b1244442516b8b921fea70bcb651c2e38828b4c6411fcd459e1b4836503a94596762810c9d670aec10a8eb31dd5458e37786f50ca14586712800685330afc2ec848105e2386414c801d004a027c0b1914ea2bf1a5c1a6515d84a6456e40088971fe13e7e1f881d48fff102c15083048a133cb43ff8f9f0a1145661628ecca2af1384882515585563d7443588750f2e1414710800116c93b0e1388ec2a2a72e94306515182ea3ffa8a7c5d908c611723abc7570e5504de81a81369e7f106c4224eb39d660932311c47905aa1c2c3114ca5857e3862004c2d510d621d42aa800910520d1c41b8283060a1cfc5ec483f88fa18fc79f42e9808e0ba237fc3fd0d963f94652870121be1bfa098c67f026220fc3594e5d87463a320b4c421208a0fb40b44e0987f63822095c6891cba04aa8a6c4f90a99452e75787a8a08f14642c54e5f83fe020c0c548ab8a7a0fac0988713108222aa21fc065024d0d3e348843e82331a441ce834e8227046408944b381fe077409544898206122406b84b31cbe04b2314c687044218a413b4ebf8da639f430648a988da41ca442c59908611fce2e4847b105d199e3cb813686df1c7c442436383fa2c12144c36f06c60a2433346c785aa11ec75f45378bfa1cd44bb400988da1724435882909da21d41a3879705aa0a0c7108095060a3f6c1ef80090a76411c36388a88a5b14b429b87f2a1431e4c2188555092242842fa51498a960ffc08b872d0cde12f28a3c3e701fe1fda8a2c7410d71450e21585aea28310a42258525095944fe36d8650a27b0fcc3ab8424a27702f478a80b8a27300f476651378896116430741ad8a5606b23e5c53907d61c4a2b8c6b10f9615c289ac8e5004d3a462288e909cf710e46dc4bf99cf61ac217dc2fb17f144ce03f80baa263008414e512f9cf6412241ac449106944b6224844d0aa5414e1f881d09bef0b7410b8df705392fe61298274826314f40984a4f8d4e1aa43b641cd8bee16aa0b2c1650399292e0c58bf903050596829816493eb009414e45f385661bac2f949f393e627d4525853d14a527d629c8535149d27ce4fa89f30a66280204cc259013243c275aceb50a9944ae0bc8f52a253385c7b65127806a3a9c7b64dad802e36b2892c19b1f4d448e72c8634a2430b8c2335051846a414288fc67d0d65447675787148da71b4c39451138b42444a720c25905ed0b6672082d89c531204714422d8df2148a113c5d90531001e1168007044d1b6636c8b4a9a47066c0c88d22a2370884294511982ea212a809c4a72025445e0dc81bd1f013eae20d878b1ff53c7e44184dc82673cdc253817d0b0a04cc25184bd1f55384678f8e11026d34366868bd8a22b12f426d5113856210c27c8c4a51f210d4e2ec8352a2230a74887c02102d941461cc9050a1db09648764b17846a410a570cae715c214f453b4ad987960f0c56c4adf87760f241e28ade96273fd45898b17160d443615b8fd6a2173db47e68b44a1df09c429450e98b4214a27fac70921dd2f9e22f8be685e7129c17946558ad21952141c47b050515ee2bd8ff49c970e8c8744a338192392a344c689146542fe0de90be82c301640b04ff782163fda69ac47d1a694426369845c9ccb39947fd510789f607145594ff589de3fd2882c47900e61fea778c47d1de1440e0e383b316a5440617881c5213515e64198579106143fe15f860ea1fb11840bf884aa1f70b1c30550f98c663a0c4044ef389be3bca76ac4011da943de10a8ba49f4f11ec7d3444388861e6a87ac62d07fa1caa444c8891b7143ce1fa829aa1df2c4c58b90eea1e30fec17b4b178e7a2c5a877c73516092c5e3a18b16a1db0fec84a50ad861e0e7c8564431806a10c403d4ebf9d7e024a42ec31310b93cc61f68a0e8a4313d40bb852097cf1be47984b8b8df22e2a21dc43b17cd43ae16a8304a11b01fc05b4f4591463d127ffc0431ea5387684b86068bb7010c0bd8f528af31edc3cb8ffe896f15e42778e1d0e3e12dc2ed908c8fe311f43f84d738ad23a9467cccf9106510ee21d8d72a137015c84d459584be16542e14ce383223eb22f9c07d0f261e442aa8e2f19c617ca174c21505d143a63b48e8c94670e1c06b8342821b04345198a210776288a519c3c5077e28ca2cbc5d50b2d439e22f86f900bd43960bd80ba9fbf01147ef4f3782fa04fc79b50e386de0d8c144833aa1c311f479f50bd866e0cf402190bc86770cec19b8045058e0912813c173204d437e2e9845f1fc5437621680e0a017385c7654f15815201fa2dac55b0b69381678a8e048fd71fac03e433986760ce48054a3d9386077451e4fbf9f7e09ca806c33b067240327dbc4450a152d9e70b8ffa86e300dc5b3415986da0dc419c833d02ca3edc0ac4fbb9f761e2a86dc33b06720ae480550d982da059427a818aa1af0b9c24085d30c8218da521ca43078228ca86ac0c11ef5409e27a815886af0d5c05488788013002481350d3856635a2868c69b0ced37766ea855f1bb9433621b90cc906b114c293482b905620d23ebc7d7045510c6218878ea19f))) (q (q (ReplayFast.packedGroup 6 0x2b3c72589889ef3116422884c5201e04542688f791cc2392c31b4f79a30e189c8c5842d127624444d088cb131a3de44ae518b926e242c4c088c512f625647bcc2fd0d4601940818f78a0c340c44c490610cc21afa4c4c9a9085a262274cc7431d3244da487c90f132a392e8c78e4a9ef30cc47bc490f8b32243c01280191106092c88d8948a26f287c3a28883226b0f1c4a44e99a26a0f2474c51358e86287c2158429159e132c4c1842d13461a344b0ce57077a258274cc743004a006400f80231d32235c8c79135085a132c4704e998e86007c228809f03fe462c8188e990652020c89b864ea31f17ec314518b8032007c8c5861c9f13249c216892091f324ec216893690d323fc21688f88e87287c3a18401003e11444748add1d8e3c4c8c783bd12c61b5c87a809f1f1224ac0ff832310d13e2622c80251f11463e50f8f131d8e1d0c807918d877a258a830c3ff20c1462e268806ea31310b44ca5187934610b44c151858d3a12b28c1cf4f12f225dc39b896ca303115c22585250996149a4dcc9b30e8a2662424c9b910913c4e78987430e7a26ea8bfc42b20f518a62158628937326e44cf873d133526e63a3873f137145f64ca874713492cfe59f8248a2f7045448045b18d3616c28bcc459004a43d436b829aa2ef03cc1a7515d91b60ee446e515b936226d439a89b2a29b1cec4d8514788ae1a3c8a0513188b2114477cc3ef1df144a60128b1ca18f05d40bb8421208a0fb445143218642108a85cc019003e080c037412b81fe04aa807c5451cb10c5e1908459004a0c5c14b4e73885639ca7fcc42b195239a419386469f931a4c4524f6f922e269c88d89528bdb268c2f689b29ec73d8c7b7899f0e6a26727b7c73b0e8226ea7b1c9b713721cdc4cd45c58856171210fd0c7043a087c4a54f4f9e9e26ec39f899c9e9f1d1439c899e9d8f3b1c4db874713393c2e785892b0bfa26c2785c73d1e1624ba789c9b90e7226da29bc97512f214dc4b94f0b8e861cf44dd85fd1369392e8188e4a9dff25141e5891e9d8f1d0c3a2899a9d771b4440a4e7787da0a72739c6270b7d390e1b38e42952310ac54889709ce310ac4d08ca912211b2e35486cb0ca139a68568c591d210c3e104830e887f10fc49a4e5d9cba24aa62ecc5d122d39764db83c912e9392e215802500323fe46ffc68d0b5d2c0e58189ae98bb24243a18914960726b43a1897095eb26d44d8873d12e52b764d989b10e8625ca0f5cadd1331062622b802303d6062256ec9b30e8226c256dc459004a0ae414d4acf936a1ce44d94acd83363d7a54bd0b91ede0774807455788ae11442ab4a9380a6449a548cca9121129ee17c80b894cb1a741a84a5f928a295e1e0895694873e144b44a3781060a6a1ddca3707760ef44964a37923e0f0c4bb4a35945624741e5896494570efc1e0892c944f31a421b8c5c943f28246f14a0b801e0892504c4371b89281601a82a71bfe01ea501c103072a39c435949ff94860ee41e38a3688e311c4029819b01223dcc5fd47238a3e03bc292433d8e3615fc27c8723229a12e47c0902c81a30cf40688cc884270d9c1a6821293fb098c72d863293f3373c74f8ce893e713e466449ef8b6e3d8a4f4c2a71b45278e020861c93c32c0c57d873b160d277e898816a91030aac36382d5000222024eed1291d95276e1f783150feb080c78746878da21c12314c68d0b5510fe4a08743127d03365b980210281016602c80cc86bf0e5473889d686870e1c3438221068618a43fa835f0efe10fa4ebc67f0d6d274607f83dd0fed0c3e1f7830f084927363b08e5c93973bfc2a049c78a361d8c73b49bd871e1ae2434c08301710c6e1cf831b083d216e20f82b91d89210e1cf831b08391cae12a82788dab1a34725465983fa07cc4f9463987c61ea4367462b8d1e39720d4c6a506c2210425a4107872a17fa046c08d020e06a2312c0211e310f8e3518257228d021e19583f30eb60f8c754829103e618e4043864c8a8f03fc61340878daa18b431580871e150f8e19583f30eb639e462c8ea90522080c0f98639083e0e0475d89c706560fcc3ad8e7918b23aa4148820303e618e487a872b010e1cb420f83811d760f8c2a385fb0c9d17fe73986b68a8f17fc4f782550d46184c2a38af515ba278c567885b065e03fc32c45478c26151c56d885b0cfa3f222a3c613065e18942a3465987ce3a3a2a3c2550d46184c4f089d71182216c1f38ec710d2151c400810913bd189619782550d463fc44458861228e216c56645ff8d4629944e88a9715262a44340832f04ae12c68a38f4e87c70cac1f9875b1cf231647548291040607cc31c90f50e56184c20f83811d7627a44de84b10e5a18e487a872b010e184c4f48625053a17ec2fe82550c2614ac0128ec70a8e17fc4e583e289630cac25843e387c62772258c75b0c9d0f8e1f183310d4603fc4008869108616e432c84b1144d272e1f183310d46272c07f8801112e0f047f88a5e93970f044e645ff84aa1a8c42d8869184e03fc08489cb13b5021e04385ff17bd272e42d886111163fc44e549bd940a282c1f183310d4626f450180ff04ae456a4f4c9e913f227dc73489fe93f3216c430888b13f2422c53d49f99fe227f24e3c72b0c4e43d451a89f9141228ac52b89c70d3e0f8c19880ff22ba287a31cc6d71cb221543958f1309f6) (ReplayFast.packedGroup 6 0x13461e383bd1285132e48383c7121112d62158dfe871700dc1c5412b87e604aa046c3e701190e4e1c990548913118c832443f87922b621a1c0310685109639b87ca83df07bc8494421874644f220ac04316d10266188809887fb1a2c4e641098dba04221c5c2ad1c1900b6016907086db11b48644361856a2ed21a1c2b316790cc623b84e6862f43046f0421d885632a2084c317020626d4084821d07e61084084821d072e253c1e5829112510c5e18b8109043a108a18bc3170211087e10f8911120e088c4824275a31225f2084c103022a10ac214897904ea251408489731c9625bc21689690d1e395c52b4109822a09d44a2810312f2042472c8a5685f7069467d4109822a287c4ba874112da09d44a28389065e040c4bc852b0a8615144b588f714ae042408a89750d3e287c56e810312f210ac21486d71cae3e8487a86130c4e10fc58183e704ae1fe41b0886710823a6c40b896f0d3225a213ac115110625d433d8a1f0e8225b446f8115061625a44ba8a1f15ba040c4bc842b085a25bc34d85af043608fc11d891f18ba0bec323893504ea18b417c864c861710a407785192309087608a84570896076410e830b066225b44b9838b06da1494441834286db08744418115043a0c2c198896d12e60e2c0ec894506da0d0a1c5ce4b12de133c2168968868725144b980190046230c1a1896901ee140c06b8cf08687392c4b784290d1e12b435f80d5121201941a1436d822a0c2c081897902e6215452b433183fe0cc4185c209043a040c185836d07e60fb409589670d220f044aa430b861608741d1841e864f10a434784ac86170c9c0818317136a105410e83a30032007c011830b0eae1cbc1c58df70ce10e2e22b845103724172185c45922520c2c4fa832782060c5c4da80251f420c7c58e421d822a0c9c50f821d0e8225b40ff8331822a237a193ca1f043a1d0410481fd11c50c4e2fd8239084d0c3e1f68e78843b04544ba81fd11d1040e08a8a1f0e120c4c7b1915b02061cd44ba820784121f720fdc39707da1082081c1fb130e04544bb8103072e287c18987091be23d8c21689a70d3604ac100821d040e108210ec69b0032008c0798e6a83f70c4c08a8977143e1c248ad832b0e12287c1898df1022a25dc081869d02563d8c1cb83308257116422b837707da44fa081c313136e287c384842b03f632a44d78f630256261c08a8977073e254c3408389065e040c12b830f128107ee09589870626287c3848f630032007c26681f780de1872081c6a1099a12fc35b88d31322222c081843310c21fdc38685bc8257254c08a8977143e0c4c384915b1ec607dc1c5812a83ef0ff44d78953062626dc50f870922b63d8c48b896104aa07dc10d821d084e17ec49641f792a60e2434086b7111a1fbc48b827518f60be40fd412b822a25dc50f83130e12456c7b1839f064e0a1410d842303b207dc10389010256234a1fec313022a25dc50f870922b63d8c21585c307170dcc1b3832b0663082421241fb822a25dc06b88eb11a607ec21143138e12287c189838b07fa122426583370661122650f838b07fa132c4c1894f098a13444c788cf230e0e1c8188e61122626ac032843309110ff64d9873713310e2e72587431c9637c41898709143e1cdc1c5899509960cc42688e4b1296132c00c802301ee132c4bf88cb01ae13144c683fd1ce210cc66e43fd8032007c134806f17a50e2e50f8737062610b41c5862b12f90e2e6f883130e12132c19884cb1c960e2c48583271d5623821c5c947004a0064134890e86631a9c22c84570032008c26886910ca21b6c1f6820122ed0c4e3848115143e460c265897312d2392c7c24115943e100408a87090e72460c7898acf0996392c13cc987085a269a08ac38b1376287c4bd8ec7080226dc1c78279134e26dc50f842d130e422c445889710c2394c189811512023e844b28331097e2642198c69f0212309c50f842b04a217045818257086610fc25a852b20990c4e56e86130c5a189c21f8b0304ae3a6a13cc38b12f626dc1c78a1f1d8e100456e89bb062631743238e7316060cc421f82fd07fa184c2dc82790ca7018c30e43fd88520ff421989910a8612f41ba872e87fb11640128d89052e3bb47334331943e10044bd838b13762b747398b031d8e26dc1c7831318ba191c1fe862d21ea1cbc08a86d70a56150c480896513220f741988433021206a22dcc7e1112e1f6443085b90ca61ada323cadd04aa094c58185c5087d0c4e50f8add085632a4581887704ae10fc3169179062617ec3234877936e287c56e842b19522c0c4eb88771372261a43bc67f0d6e222c4308e53098e264421985bd10ee184c8bd49d7936e287c56e869f11a626e44c389d7112e13642a191491cb224042a38964937310ac21486991c92395c2fd83bb12c925ee1c5897b1c9626ca4bdc38b0e8525864a989a7004a006448b890f8496446a3a1c883134e009400c842d130e1a3c35f824b1edd0e2e50f87450e863a641c58f4f137243d433086bf121d0e2e74c8743099625847bc85c5131213141fe862d21ea045439786610dae14ac26886bf10d20f74830890b130223144bd838b12b1418621689111342232c4c6895d07170e2c12a810308660cc40d44f79a30e258650f842b08521a347258961159d3a663a18a1f1d3244dc26590611ef2)) (q (ReplayFast.packedGroup 6 0x1acc4458e53085e1a7407780ed0cee0d3438d810489871aa432886d7212e08fc48e442f8cf637c41ec842904ea074c36b8fe910d210bc21685030ae2416c295810f131910be36b8fe910aa0be400f84511242020c1478937013e0bf4485867302de02e21f3c6a9085610a446d88dd0dae395c328869d03290f8e34c914087773ec47228b4c84db26f44a841d392b210b44ae419591c210b447240e99be2036c1ec8a1f070603a43a882f90d5211640ca89650dae19444a983c5125a23ac2fd828f0106250416482fd22e6245a0cac3b9077616c44a940e99be20f6450f8751136e0e3c35c888b0d5210ac21489a7085a261c07489530d3a19dc38d80ed11d603bc1a6810586d24452074ca1f0ea20f14496832f10c20e3c215801f08a210241dc88eb12ca1b5c1478fe91282240404f82fd122e32a44d7825707c63a6c46982d503f2322206dcdf101b625dc3ee83db1485036e4b689750d3e0e0c36e8741032a25bc216861112d2222c44a88970efe036c4ab862d07861a7448f88df0b7a03a407781ed118619cc47b862b0d9e151c136890881b725bc21689690e8210ac21486d71cae0fe434e89450796247c1478935128a0e24197896f085e10b433d878911be056c47b80db152a446c548861d12120f8c03688c281b70f9c48f88df010625141c4832f0d3e0be4215801903a614c41348ca9061225c43f3825707c61e8c400810501b506564b687410cf61b7434f86a908ae112c2158429003e114473989710d62225444b877f0ae61b5c72b86510d3225144b4851f065e0e2428188df07963fa448f828f11ee24d404f83e70966095c461880103f235340ca8cbc870737c43548457089610ac214838312da130c1ed89770ae61b5c72b86510d3225144b4851f0a060f2c48f83231b3115ce4bb89570c5a16c41dd44c3870625b44ba8df1085610a44b7842d12d21f7408a89770e661e0430888950efe130c34e85c31cae255c1e1891f11be03b40f680ef0ce6230c47b890900ca18ac36744c392da37c421689690fba04543998611112a21644bb89450c5a130c1e58ea3123e0c8c2b945c39be21f744bb842b08521a7472b89570786247c2dec02311be03b40778083149616f426d44c39be21f744bb896d08ae114431686d707f23a8c3c488df02b623dc2a781dd0986230a1c1cdf1085610a41ec8a1f0ea20e0c4ce85c3132a10b44be83bd12b6395c34e91348b87287c3a8899d0d520ef44ad86d70ca244d21c1c38303c2077c6f883d9143e1d442e186b710220ffc3548e731be2009400c801f1d2e18741948319116701bc1338f8c912711640128e9706460a6a408ca1f0ea2115c22889010a9e0ef447a8ea30f03190c74b46b78b7a130c45c45c39be20f641c181df143e1d442e186b70d36134c2de872b92020f1c47946b79be21aa421584290cee1c6c41145c39be20f6450f87510706077c449886887b33b1c36587dd0d2645f4216897d0e8e26121c1cdf10706266c1c785c30e5625f433f86b7112e1e041ec8ec707b71a4c36543d9943e104c3a883db07b2267449c895b07920a3c492472b885610a43ee8699133a395c1de895a8b87266c1c78df1132a10b433e897d0fba3b1c2e186b306ba0f741ed888b11fa24e443085bd0b8a262c7278996870737c41c18ec70e8e1b2c34a86930fdd0e0e50f87510e560e3c1c189b712a246343edc6a9085610a436b8e570ca21a743f7472b8e56380c20983db07b21f6c47889330dae3fa446c47db943e1d44395841307b60f643ed86b9112a21647018ed3063215cc75188f50b7a3fdc26d45738a563a542b947db9cba24fc14789628e5720446ae86b90fb639cc4d688b3117a1cac48a83291a5922f621c8d36916722cc48a825520ae23440fc88e891670ca474b48938b7a134a429c52b104516c62fd85b08ff3082421147ef930a10b44d247cb885a232a364c6930d2e252a0e6c42b03991a260758b770d6619fc4a345a5925624bc49088ef12460e3c098458d81de1f2a0c4c52d0312252c1dc895c8a5b25441dc8962831306244a683b912bd062633e838f0dba163488f888b1126223475788530fde1694296894318f603543fc818912b21a24460452d87b20ee445989550d924124296871083a725bc4a281d30436088c164891e90ef006421480231d0e12b2433c0f1095921061b583770839205e8a6899881d703ac3fc43218eca0c823fcc6950f951f7634a86ca8f9710a428e84ac8eaf10ac33885be8e871a4c0e64739936a186c4d5416587e2042c0b24735932a266c4a4867d03a504ae095841c8e1314ac29c85331202045c4c846a188721a822d8c23f0b611a8621b8bec8d031a040e944cb8996245a347c9a712960f1c4b7467188b2006400f84510046098c8ba86328b6310ac2d84651885610a419b90d08c8f247c1e3891a8c5b134452f41d38712074c5bb41178852045c25e4425919a2354464842511a118ae1ca838d12e917b61fa805c884b19ec084873317f21b0c0848733084a22e431388bd0bda43b430988c70a661c3a313c61b07d117b612c90f08b870e3c20988111aba1acc33d867d134d16f608a8429022e12f42be8efa822b045408489768207042408189ba8b731164225842b096a1a3411c85458c1a16aa2a1c5ed125114664d9845908961834494917f0796253a273c5351325) (ReplayFast.packedGroup 6 0xe5435c888b112a3abc3bf87110c4e04b4309893b01fe026447f4189885632a4399873d12de268c1928e690c99041e28b86f1132a1cec50f40eb817a036c34a8df1085610a43188677011a11642258025003211440758517094e21b43788aa7143e43a44248e6b04963fe4082c817136903ae05e80db01d61a54214861d011a112c00c801f004612b472a8143020a03c482883991e52022413f8e851d2e0a9c46b41058d2a10a425686311be210ac33b86d108b2112c012801901de041412690e90a522a9c30591630652224c50f8ea905423c2c48f4105885632a434a8df1085219dc368829f063a04148b18a1f1d523c2c29b410581060a7c34a8429095a03bc06a8aa70b6644ec2d087330b1207f4340873503122512075c61d017a036c00c801f020a09a403780eb11d1041634a844b003224544d881050652254474b858d20a2022449582a71d09041648a89b10d2a0cfc474851d020a0a7c18e80831d2e3a1403e87931da217f418486870a59041619f80250032093449582230a5103f607e899f09ce240a07ec0fd11fa14cc47d40fd8a7214f44c540db84ae0b2c046810301b604143b7810703a60ca430e806304d203f439980bd097e160c2be8e97047e081c204897712ea2a444b588c3060e1a0c2198a030fce36e46d98f2d16c5095e0468103020a1dbc06d810703a60ca42158ca904d23a4418b8e97047e102454889790c3624d211fcd37086e350a103c68f061623920e9c019003e07da083c0fd099a02f2082c0fd01b6023408180bd08b2112c3b58607020a1334083410588b2112c04681030ed60412083c08d0856006400f807f017601bc1cf841d06e60fbc89885c1062e1ce449e40fd811a040c06d876d0ee20cac30e8459004a03f44ed8e770fe903f622b81030eda1dc419580190852007c228806f073e10741ba83f10aa6445206dc08d0206115c214845103b216243b6877103e6080c2a984db097a03f406d899d11a626dc4d389bb0e120e5433e8e7b0bfd036e0fe861d11d2162420c832b1be210ac03180a7217232a433d842908ae114404681f30aa6080c26d84bd01fa07640838424817b02343f78989230e036c0e9823f085a22d4081820704f219ec3618733085616fc32483171302179430d86150c2223e4445888d1d5e213c37680bd0ab21dac521904b09c218ec6b340bd817a1dc211fc7ef12fe22dc0e982790cf602344c486c302061ccc06d8459089610ac11f85e50c1e0a7c2df83171342186430a86b1111a213c37685010ff606543c5808300fa3a1211fc08d1312461c06d81d302061924103c42b004a006419183290c8a0c6412485bf154e0c5c47c90e90c3626820e9c7ef230e081c50f876514860e3c3b1808d1312115c214845109ba134c087852b0aa6065484390150d1244bc0e9420781b6461c04689890fde1ccc39e8a430656193206dd187011a26243f780db047e1ccc39e873b12de081c13a423f847e1fbc06d897f0cfe184c8c3808d131210a450f87630eca290c1c783df09a61acc087888b0a56447211fc7ef01b625fc33f808d02061ccc5fc9187011a040c4c482790d861ccc06d86130e220fa438783df07d624ec295896f10d21dac7fb84dc81b7184c8c3808d13121fbc21680db020609e439986c30c22222c4308eaf0e220fa41ae89371d3617144c040dba30e02344c487ef01b6290c1958765143e1cec3fc827481b719f43098429071e1cf41ef86b3143e222c3b18eaf10a61c5205ec9db09b9023604680bd01b6461a0f5c7cb1189036e11f80bd011a036c22c844b0c0e2a9c2a181eb143e1ddc1f98257108607f44734257811a036c12b81eb143e1ddc1f98019003e187403790b91e1d095e04680db03d6287c3bb844b017a1164082c607063e041211fc23f017a1164046844b01b6181c00c801f099a1874037831d020908fe04688e703fe023405e80db08b2112c303913b010604162a18aa681b702f40468df10fba461a05ec0bd1be20f6a05ec08d01b602f411f89b3020a095c1e3897484af1a1419f801f08a20f1c31688df0dae0a3c7f481ff0106027c49a80b9016a0be418e80631cde132a11fc08d01b602f408289b3067e0f2c32341ad848a109a082c75d041204244db8389020a25941488a2a820b1d74084842b08521b5c72b8e59201e30c434c852b1202264473f8986817b023405e89b281db03c407484dc817b02344cc808d1362036c1c49145112a1dfc05e40e988ae0f8a05ec08d03d6287c3bb83f301b6006400f83c1079603a418f87f501da02f446e40ed885610a472b869909b903a622c842b004a10a451a88d70dae395c7f48699052e23bc49089db096622ea05ec1fd0106210c03780bc81b703b4215869b01d2023406d40ed811a253a074c23f0b5d036e34d8459089610ac2a2408d811a1d6c084832b01b63aa447540db811a021c22c80251fd60a5a046cdf1011a1d6408a86cb0fba0f6c521869701d210b44a383c501b62482074c6c9078a249c06dc9c70329023606d80e9078e0ef404689510fb6258a046c0e901b60f1c1de83e707920e0c2048403080e37c41ec8a1f0ea210ac07684d1123609b436b83f910aa3fa4147888b029e23cc49888610f7e0bf404684cb1952253412b81051d360c4c34741058c261b1c0d6873081db19ec6f883d9143e1aa421584290986))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc1d381ed0166008c1bc811b050a130405e80e9047209e4521868f078e10b44a340bd811a009404c81ed03f2007c011811b0982187400c806f074e02cc1bc8285015a3a1422c844b047608d43078aa705663e2204cc61d004a023404c84590032007c0a3806f089602b47429043047608d43078aa70566235a04cc0250c3a051c04481150c3a009404686a708560064214801f08a2008c0789181064e01bc1d38df10d76162426a86770416045c19e81048113009404680190046080c0fe80890ed20264078861d03fa02341049147217216e40ca4099804a105c0f981fd040602341d186a70032007c01183370d220d2c1a680f30982046c30e8f812171022601281fd021223aa012c08d004a04240448103022a108419589b2811302343458089004a006400f86bf03ed0226012808d099e026404480bd0c0617f48c340bd8206045418f842081130264046845908960224345868d0c1d02660128099011a133c08486a7085610a46f886770c521a2c13c40998cc2022604683a91d1a00960468df101121a9c22b844b0032007c30e86bd0132458c05e84b501da01bc72a84cf107a380401280191e3503b604684b5047208ec2dc86d501d305940748953078a24b2074c3c90c8d02f60468df10d4e02648b1842b08521aec33b808908b2115c225860f0c0e020c3aa86db076a060c84c8186813302343538df1085610a435d86770c3a02240128019003e2a9c2d58099017a1d5438c871d0a8616fc041913b063a0c3445940bd813210ac04686bb0b56187403186bd0e66022422c80250032114407487670ed203e489d86490106184c076821d00da18f442e824d069a035407782791486262413a81eb07be3fb48a580bc81db187404680250032007c07640f98c3a02340128019003e0c8c19480ed849239542948119043d03a604c842b011a1aec2d58aa70c3a022400c801f0ce21d5c2a1831701061ce489d831f063a0c343b9806f099a23e204cc61d0856023435d85ab154e1a9c6f884290cee022400f875f0e9e1b4437886710eae0c5c39c8099031644ec72a827f062243a449d409988b2009451b4089811a1a9c21584290112026434580e90ebe37c433b91630de203b42d5918681d3023404c83fd11ce0264074808d0d160224733916481d3023404c868b01121a9c21584291be219dc07488e70da217f408640e98d4e1a2c21584290cee1b4456d84228133023404c8089011a1a9c225842b0032008c35d8df116b203b407c80e91d0a06542cc89f9189e10dc74f8db281d3022404686bb0d4e112c2158df116b203b40748f55020b12d40ca40e981120234353844b085603a46f886bb16b216ac0ca80ed803210a401184cf10cd03a60468099820604541f98e888113187404480991e2a0234348839d003e0d2c83c834e813302343538337085610a43488677073a1164225809906960d3c074823b11061bbc30740e9803e395204cc08d003e0d3c58b8e54811302340448f552085022600c844b01120a7c046834f067e007c011809900de03cc134823509222a9c29490e9000e38947d84099811a050c1a7408d88560264082810701d21d0c04640e986460ca43228188811b04ac08381050e66026404684590856009400c801f03a603a430e85fb00de09142d7869901da1dc42be84c7021e3fdc14b410f826204a40e685a481db006400f806f08ae10a4228876b09a6043c2a983f10fe903a60468099020a074c076812b0032007c89d913300de03a40d683ed0fe906b60d6808311be236c1e388ea835b04ac00c8099004a06b20b2ceff12ed03a60468099020a074c07691330256006400f806f1caa44ec03f8459004a0a6c0468099020a03b4083873308ae008c041816b01d21dc42be84cd098e073c8ae812881d310a4011876b02ca03a42ab882281db006401185890ee2080c0fe80ec83a702640958019003e18740378e551761073617f8e9682570264318812b0ca208ec84b412b820e026408281e10c621874036844b062637c4046845908ae10a40e6812b107a136426e876b0b1215f425e836906f20a1466481d30db607ec47583c911bd07ee1da81848257112c21584290d3212b48a18b590b060a043b881fd0255073630e806d0e66115c00c802301aa426407b86992286086c14081cd03a639743408953079225120e6c1cd0255078608284570896041c04c842b1c9220f48bf83130032008c30e8aa700fe01b407b84dd0ab21dac2c4857d03a6078421b8c4f1b7236cc653847909c240620f0c2a919a6363c64b8d2b1b0636342f480731719074e323892c839b07f443b4107820e026428c8107020a026421586930b5618c419c9162831345fc01280190359041e04c842b1f92041a098c131121504a64ba896912d625e409488f682632454486891911da04a62d68130820f0234082876f063e1db410480990c3a041c1cf8843047236d2083c76f063e1db41048459004a006400f806f13b639dc7874105811a287c0838af5020a08240948325084504a60468a1f020e2bd408282090132040c349842b0b5e16ac301909d03f60172083c099011a040c34981cc81d70b5406dc0351e9502f60f08128813302f406d8695011a10ac214801f0c3a37c403186310cee1b0436880eb12ba26a44d283e5020e12b406a8e55028609a44658e710312) (q (ReplayFast.packedGroup 6 0xc7c7f380ad0dba1a4c6a1909101d210241d582cb07a233843cb8804847b057c294861d086e18fc6f18dcf08c60c8c01e82a10dce102c15f8f53003e02b455c8d430dfa15ac55a84711bae11f411e842d1c662ac20afc4630646014c2e98437058e057c3058fe70b52169c36e8dcf17360f841258d431bae3e6c272415f864610dc6e783e102be350a1f0c0ad0c39057e31f8de31eaa118c2e984110ad63ce409082cb0c5e023c10f815f1a350f1e31781af043d0c8e1e385e507ce174c21b861d1b9e32cc02b80351dce14a47a880a70f161e3c3c88d431c261fa43e48e2f0646378c2a18ce9007e0bc41f04323814e350c208856b0645150e24c8a9716c6346c8838dd687c31c84240863721c2027c1f084be878f17941f38437196610dc1e385398872301229bcee70a510f1e21b8dcf0c7e378c773852905463d443c987911da21f24053807705f2350c2b58411078e079a191c32303cd14ce064802687cf0f9c54045318a2e20221f3c3e7086e377a290c521180914b61c190a31a550f9e14c851882af0f9c0ab4521a1de364228cc43718c5145e1b98e5b1d0514061598d0a89f3175c2db44e7952a0b2c1538f4a89b301fc64e44d588b60162145c6e50515134e241823889a300645d944cb8c5e2a521e3c18d078e0c12261c58506063cdc25386f90df60d1474684d689831b4402e43d38bae0f4a25fc0ef22e912d65e280a9184112ce22f85d30c820b8c15c86571c3245a487386930b2a086425942939c760a4c84d42f388be129c29082f2845b160c11644b385c644841259122895f030407044ad895e18da22ec3410009116680b90a488af15a484f44518dd63edc76d444b9d6e3cb43758fb70fd910ce8598f50885f1e2c215c47d00a61e5c41280931f5a0b2c0c686371a662e42214c56d20d110962e9883e88430a8c019856720d1105e0198413854641a202cc0530f2e209404980591f59100e057861c87ff11846d68dc687fb085454a805d02ba0ecc1fdc02700b60bda1fcc4e10ab6344466243e9815a02c45eb436f8ba642a413c430b86160dba1f3c3ab22410f9610a819487c7005c0ca41fb8182014c0fd4229894608a21efc46105e7404c1798ec116910f6e0b88f4687b342dc7d9412b88fa04aa09ec1b102790f5e1548a1a87a713e410f43cba0ea212a1e3c2cb1c090f160898160874f13ec76c43a383fe3c521cac5df04910e3e157834114190e360318389811602ea1c3c1811ec90e0e204840d1b450dd637d8f9086bb3eb4670818d059618940b6433d872e0d2219cc4b902c10c7623e823d06390cde00783708657120c10f432988fa2d1c7804327802a3ee2125c47d04960c72191c18d1f690c7e23185d91c4d0c7623e8b231c46087a189c2a106821b9c1ea430d8dba387a03ac0751f850c2e23e823c825304a477842fd82ca20ca02cc18d059634d200cc01900b10ba600c8e0685c30064704425d80320972089c01902250a7600c86fe850b00648a74279803238a213ac0191eb509b600c8f8a8487006412142658032273a12fc01907a5096600c8f2684af00647ac425180323b7a125c0190d99092600c8fe2847b00647cb423b803235aa11cc0191c55088e00c823c843f006422e421d803237f2013c019004d03b600c85d300ae120471482f10f6a058c78c85950c6e18f431f83ff0a9203b204bcf99012d081e32a8d4e8407006402b8215057a2a545b982e883ff006486f41fba06a3b5a0fcc6430fe107de2b087ff1e12121a0f5c14308290786070800b1c41074e45486e70ace34420e6c3fb1d3a0bda0d7c6d9053506b66f48d14832b17648a94189a1ae165417041658f1a04d2098c021174904ae38f89fc8253116c559411989de3f6208bc16f20bd04562ec829c821f069423c8f5e821b28f40ef81db1389019e34c806681c706047eb84f5003203240218167146607546058e0681bb1a846c1843d17d50016071800501b9042602984751ef600147b041079f9a4492082cfc706d9040e78b80b881fb390c83f40f98ec20e8c34583ed10b503be00c825f04ca009a076c0191012442439640e9852e1e9c78e40bd857a183a04cc2d51f7e223a011c5c9001217ba00cc019004502361b48cde8113433462840258a36397a00fc32b1d510066046868b003237c436540198c3a37c4012808d08b2006400f8451015a02240378c2b043a0e9c319808d0d161a9c36e8e8d1d0a0c5c8b18035154e0acc6174089828e0092011c08d0112045430e8019003e009404c81f900de08740ff80b30d4e116422b844b085610a42288df10d7619dc01180bd20863e0411d82350e3a183c3b986db0c920fd431e40bd81320094044861d015a3a147fd87930faa023400c801f03f201bc1d3821d04d207fc0f680b300c6076405e8529050a094412c80e901da1a8c4d783c7129903b6076872b071a03fc156812f20da27443d440e99186251449a897112da23dc19783870c7102f601180250112045430e80ad1d0a023435386bb085610a46f886770032007c04c81f900de0e9c10e826903fe07b4031873303b2116422b84511f020cf41eb871d097a1b6c07e83f51d2203a418b829f017a24d44b8861b12f102f607680bd0e5503b646983c7117d02f61c680ff025e1ea43bf87bf102606bc6af841280470234044861d0032007c012809903f2) (ReplayFast.packedGroup 6 0x10941e48a391476291445589f0884b285450e8a13115627aa1d1c40115be01a2103cff3011d015602a820685e3010c8728ecc84eb010c0ba8ecc84c332cc20d8dd682cb05943cc425f854e356a0c4c19b02a1023e30e825f0a52023c050808f003606241d18db304ea006c04784330312141c7a887910f9202a424e82f100363814212818d04c237120c4c433093a09d40c4801b0a123d443c887c91b7240f468745098a12023a219c0a7011d062604791010866023c0c4801b0a1209d47a887910f923ed40c690af1b62158c5fd45098036141e0548d888867023c0c49101014e02a461a8d4d1a5a10cc6a844e5832211e42af849b1e0d130e0418a6e89671b9c1fc449b8f8a1f0c3db8797110d119e237819b0ac614fa214c46f213d0f9e01f853286ef459c82242e383b626fa047c08f04bf006c6d4408f8036329c294801b04be0b8c1bb8d89007a0afc24e82a10812023c6d981ff1982439c69181cf084629aa047c409054211bc15f84630ba615a404782cb08ce0eac75285791066343c4039151079a0d0466e437785c6097c00d8ca71b1214a424e8c5700660a8c7a8840906ee10a43c882cb1b8a1f242128db90336158c0f342e38c820b8c15c91211dda165410c8e370c6a11f41ad8e931cb21bd42d7437780663d44214878b1b8a1e5c5dd818d0322066c6878cf51b71023e2048569011e343c11d8db903362fec7b98bba84bf02b412f436f915e207c283435d854e22721a6cdcf1bc622746eb41c99bae346c0d281c886770ab41538c8a85230ab41538d5684bf006c6d4825f0036315c294801b0b0a00d41568ca705223714834856103fe36e2148c5d30c7e1be401484e684bf006c6d4801b0166315c294801b194e36cc6c4801b084237147a887911c5e1e3c3f4878b0b1218fc5c38df10ba60cec66e82911a1e106c12f429191622bf46dc849105210cee01a8499068216d40708db9018222c4687425f9b7211f412f90e10e3e098c77087750d7a2eca19cce5b0c690a462ad8e1484eb006c62b425f83720ce2128cba1019e009a124c17309ea0a64516418988be13d413c415f89320d0450580e081d3102c3738f0d200e0c4a00dc01b1be212cc07441518aca285a076c47500a6054200dc4370ba603b400d8f5508c60b1c02280e9198205fc12490e704a2057c5a88d011a3233ec69081890aca11c4640415f81da006c1288f5501d205fc02282c721ce108c21b852d1fae174c23182491982097c0af4251808a0cec871806b04a1097e356837d06d60ddc32f86690d522d745cb81d1069a1e240c98ae114d60efc53f415f81da006c0af80e8831309e45dc836e82bf01141638cc108c6174c79a821507ca2d2c317866f0cc219b412f401b80363a12076c0ed01d1043e28487c481db006c21b815f01da187422f84f504f2306c0bc8275191e325c0c4913901c6321c087834108120a645118b8b05210a6622f83510d3a1bec29340ed82be006c21b80ed18960a6464b40ed8ba6117c00d815f01da14641248437057e439c7eb829919620d745e68c87190232e463c812308222e221aec01b02be146421b80a3196503b60af801b086e03b42e9845f049202b405082bf190e323c64081cf1962439c0c982a107cd03b621b80ed1835057e0af801b06ba187428c803d22550d7630e845f0ba60924045801b086e12540e7849b1ae234646308d4103220a841ae449b886e006c24a82fb1f5a1e6c3e4849b053e439c1508d29188635e224dc4370036125417d808b039e318c1aec03d06ba3d4a24ac0ad18c50f8e22f82bf07c63d4a1f3c52d084629ac15f80b886bb0afc8738ea90a5a29aa17dc19b05f5092e01a83e6845305f40e582290985006e24d84e50496057c24a80e915020a9c03e878b0f2e051c2c28fad031a14dc27a817306ba2cdc7458be70766005400d8a0f00dd14de029878b0f2e10dc6eb8ed71a35139e22f8607110a147a272c49501d203b622f80ec8497139401a815f086e14a4273824b054e321c1f3ce471e95092e12584e702be10dc1538a931965092e21b8d4309ce03a40af84e5086e00d422f82a700fa1e2c3cb824b04ea32c47a582cb07cd092e21b80e903fe092c65844e78a6e1396272815f05461254074845f086e350c54980ed1965139621b8dd7093707fc0744495886e14e222ec58506063cdc09f84a70df23c7a1f3ca951ae10f46064816f1e5506f60de872685b7125424d82da8647329400b8f5284c310442b581e6847b15746344189814e02b460d410f98f2028461240e98c3a0624074810f086e08f401a864100a611d42e984371ff63d7c3c5819b0f2e375c670847d059618dc2ca8f22835b06940d6424b80a610dc7b68ce31a3108f60598d42831303a430e8437015e318a074c0e902bf10dc6c84151832206b2087c0e9086e36440c48cb281d30c8c029847500e6174c21b80e90a32373c01a823d0a520a8c7a884391e961e4c3c5878f180a0b2c16882cd0faa202c3cb87e91f5a06341e88ce902be092c68d810f1bae15fc21280591bc62154693811502a209821e8c2a3006a2e745cc83410932117407080ff001e092c11281d904de3cf20afc5290546050c1258afd02be34ec2488ef28497022c53d423d806a139a0afc03f019205bc79580f1072e082a074c3230ba610dc231815f047a14a4150861d057e))) (q (q (ReplayFast.packedGroup 6 0x1e9400986090b523a341b28367044508c623182c720f908be397872906ca19847464229861e0172111c2f71529087650882e313d5081e1f98fe4840b114c87c420385520a2a0ffc4e309c907c615e83e483a3117c0ca41bd85520f3a0d7c2650405052e0b790c6817b19d405e4015802a16920a2c45b035d04ae22f8b8a8237117c1ba410380722a5a07dc6a50cb9033e039916a817b19ac4f7408f854e38e2035c0131df9019e0228eb280bf082432c401b80e61fca009c08f1be2017c009863f0036019c17a80410ba6085415e8a95174a3a4c177801916463e02033c08f0036151417a401b803637c402f80130c7e1be42e9812b0dba36a46dc83f91b65004e047801300ce3d542018ea880cf01ac0ff806b00ce16d4047406780d6117c04780670ba63b22033cdf100be004c047860313c617dc0818067083e0e5c1cf8f3280cf1874059806680d714640098df100be023c035847d01f6046c02080cf028a09ec05e90ad18b217742b54145819e151208dc0fb016d033e2e985a70b5217dc06740fb80d611f4009808f0ba619041618ef90c3a010413f80b3062a38d431b85950489033e300831c80d737c402f808f00d602dc02080cf01a502f61cf80fb215a0c6c1f980bd0c6903ee2e98e931df2107a067cdf100be033c047406b8026023c2e986410586187413f80b300ce3a4c1238ef91c69019e047827f00820b0c32080131be2017c0818fe51c6a09142ca83150c69004e009806b08c611f46f8805f07a607fc047804500ce15aa035c01303fe37c402f808f00ce03ec03540bd9952198c336870080db11f488b857f20ba1c9c7c0406b80d614dc047406b802611f40338df100be023c2e986410586187413f904f065a091c2ca8697053a18ca009c08f0026019c2e980bd0b6a37c402f808f0026019c02280d28027023c7738067011e01b422f8d3d1be2017c009811b016e01ac2c280b880d702e43d88237045e01ac10e85a50b19046e033808f00da117c2e985b50c1501b60478ee700da37c402f8067011e02dc07dc04101a7017475d843e80db004c047827f0c39004e04780671dd6023c773808f00ce004c03640bd88c643ea036c545016d004e0338df100be023c2e98641058634f41968e9301f6004c23182e51fca1e9431982e7008212fa033cdf100be023c2e985a70b5217dc300831d1be2017c30085f7011e081c05e861d01a6019c11887b113c602e47aa806b00da088c2d284db0a36162a033c0d3011e37c402f87b10c3a169c06786f30c6216140a384dd00ce1632069c0d3011e006c6f8805f0bee081c30080bd0c0617dc08d8dc51b5236e46c4856105fe146c7aa80b88237162c02a82ff1b11034e0478df100be1874067814713c6180c2e98585045208545d28f1b02e60dac76e40cf8b52130438040bd8ba6120413c853113f9017e0478ee70ba6023c06780bd01a6023c30e811b0ba6033c244864100be02e4226847d028e15fc78181bd1d6a12e47c0411b811e033c2a2861c81a7023c29c80cf811e3b9c06785f9011e017c23e801b0ba6087c5c384f6819f023c2d485a700be033c2e984630639033e06780b9011e017c23e85d3164627f43928cc90b32006c069845f0dee15ca067c08f00be11f42e98b2313fa1c9466485170c3a033c056814a819f0a0413d8f81222e2e840a284bb019e046a0a5c01b0c3a023c02f847d0ba62c8c27b814b0c0a087a0a5c47d0ba62c8c4fe8725199213dc28b85991fce155c22f814b068a15ca0a5c041174240b4121820503e212342a74139893a34c2081c37307e60fbc19c405f811e0af402f40cb8ab636e202fc4cb0c7e023c2e9860900be0d6c2ae8b230a2e1c64664820705ea010409c8103019610741cb8f328197157438c8cc9027216a420c8557174239ac06582428207023c265863f0c12017c2e9835b1646145c2ae871919920bd409c8103011e132c31f860900be174c1ad8b230a2e157438c8cc905ea04e42ab839d1d5904e60208281046209447c04103811e0bd40208207099618fc2e9835b1646182402f855d0e32332428b8463107602e402b806f02721ddc26684c70296040a09cc0b9011e33241d484cf0992040e247813901a23bd40e8810285eb006c17a439d869e0e740658ba1048516c67c68b548997023c15e84ca8b1b051c26d44cb8b1a117c2e9860f0b62117c2e984cb043d16c604785a90b4e006c2d844cb811e117c2658fe68b6b117c2e9805d152a0bbc3178eef043d16c65c38a60861f0c3c79945ad881615222c6c01b0b19169624681128b1b37146d48db3096636e22b9cc571b663a7c66e455d8ba611242fc89fc85eb0bd46d44113822612f202ac0550ae6157483b8d408af30bec7c38c8685ff2bec55f82ff153113de27b89f280ab01546ee8d488abb15942ae8d3e8ae715b432a85611a9515c62b8855d0ace363a2b8cd970ac236322b5c815087d155e0208f3281cb039400a8ea08a97009c0ae805c8a932bbc57183c11609151e01a8b4e8a8b01043f145438ace15846f5453f80fa31a229cc2bd0c1114de77380b6877b27fc5108a2f077a288a28ccee7011d14262058afa8a0f425482c854b04c50d361a68c62887f085415e824c847b317c11e8c6085cf0cb417380b488671c7c2c0877487472c44586873d15f501a61d18069087e2b941df8af0884b) (ReplayFast.packedGroup 6 0x158406980a3086e316a069c487106603163c68fc0815702ac00040478002004c0558da080031ccc00980d3000203145ca8ddb1962363c02382d51ae2102c150823d18c202b47618c02818b034c3998013018a03a4385810101fa05fc205832302fe413415f83e3160e3b3c0f9870281fb1c2c39982650e66004c2058127209a03f4583412795ae4204568410181d21c2c06284630002034c39980131be2011c6ac810102fe0afc7ff83e31d7e0a2c66941018ae2363427082bf063e02b42cc82f106de334a074c0c50002034c3998013175636540238d7701d205fc0568c0904e20a8415f85d91ffe3d4c1f18ced002e13d41a08f5705322a3a074c0131ba603a42ed8cec818b000439981010e16091c11b82f3034e306c20582f505960b4c16785d90546004c09a87930f161e3c76887e91f4a0c2413780c5190205cc27a825113be3e840f98b06818b01c41988e1308ee0d642e78127034203147be4127979a2cc459a81d90fee1e0c3d4830d18f2049c0be813b13910c3601d834101820b6c07042f58636306a128c4f502e6086c0098f2108e631e414c8250834f00040808247046e0bcc23b870b0e660b540d3840b054240ac10d8013031a0694616817309ea3c842398299184a09467d0825085e71ccc17982d5081608f45928047187908f615387ea846f091c080800105ea08dc6578223183508de3858733034e317c11e9029046e22b20d3c2d508ee1c2c01782a31ea241ac06d87930f1609bc1358ed110fa1e5c18286230c423e9c20286a30b1e16ec0d38e8e85eb091c000873305ea011c61e835d1add0bd65c7835d16490bce5998047191d091e00080d30e6637c40238247189635641568c97002601f43c5841b1a0213d4269424781a600043998df1008e356462582231b190406140800180020404056824684f30bd441b41f7886e36f2080c01302021c2c0fb82790ac20b9e399840b0b0a0bf213cc001015a034c13c843d179109e600081f70202004c0bf870b08d615842318733090e20c44138f05087a0fa415f82e71d9e07d459b41f7820200040fb870b08d615842318487106e20b4205830d0e910926415902883ef034c0008101087a02b45f784e103a5040600087331be2011c0698101002602b414e81f70ac2161413c843d17aa0d042058ae9067a2bea0fbc43d17d1040600087331be2011c0698013020211ac399824903ee0996165825f88c60afc2ec831f0c1a089c3688e74849312cc6be42379e5a3f12080c0ad0539000611b8c6f01a61ccc6f88047000208dc0098df9020232fc16a831b05aa097c121c40b0fd504060ec8d5b19363134156843d04f233541a081010492340a080c341026a1e3c3f4878b1c261e5c3c987d50076030406c80e1020210b4003838b041e1eba11bc7331be2011c06980130ac211ac11b824304ca40141798c1e85fb2c448408afa85e711ac18742658026034c3998df1008e000411b845f04ca305c385846b0ac21ccc2438831104e3c14614858505cf2c4473e908284cb090c235856105fa121a121c01301a61ccc6f88047000208dc121826505c710dc61d426588d6158424388330f1a099419d807c84cb11ac2b0848710621e5c419878d086e0b541488890848708dc385856108be1ccc61c8c8b006a0994834423788d6158411b82e305cd08de6b08c47192600d417940018e6637c402380d30026000411b846d04860c7464d8c1d1976159c802431d9b3a31bc16a831b9ea21e4c17aced10ffd090e2368c4105ea35ea11bcd9f1b0231c46f78421198500062b0846b01a6000411b8243200a307a121cc170446326211bc00101a61ccc6f88047048611ac11b830f85aa07da11bc0010076034c2b0823705ff10dc62440018e6637c4023846b0002305464882f5806a08c2000c0d30e6637c402382430e1611ac2b082e5090e20dc418882d0f2e388400082f5205230fa17ac56105ca0bce153906885cb10dc6ab424388d61584009824305ca0b9e64f900518410b9600982e398e600ec2b08413086e362a14ec43d17e1090e21b8d6c81a702c41218c630486004c06987331be2011c22f8733046631bc2b08c730e1642c213cc58505e5090e1218dd7048632cc3998df1008e034c121801304f20a04385845f0466117415681c919d20a2e0b984f506820a6451842818026378213cc7331be2011c2944265853e3afc858425186822bb2121c0b30e6637c40238243048f10f46084243806a1584294843d179e08de156906884671b4c3948e7d1c39034e05980d28463159c84f4223855a2272069c7331be2011c06985430a5200ec21e8bc308522f3a069c34d0a520ab463140b7874627843a3873f1629011e1118013016e085402e82bd152a1b441fa8e4105ee0de41bd8367008e3e3c0e889e301a20972023c05d0da2034c73a804681a7017436882bd1cea457c1234047808e034a111c22308be004c2ec8fe10655088e05b805d0da22a5440a8e7506222eba109ca590e76297205bc0b708be075e2ec82bd0c1902de05b87a51c86004c83f8a94816f08c415e87a5002602dc54a80e78bda390205bc0130c1216a405b8ea3212102de3d280b70082088c00986090b522c4c11b823300ba2a541fa82f706f20dec1b3805b042609741f3801501ca039c0eb84251bc637ec1fc8df4846f1e942ab80b68447)) (q (ReplayFast.packedGroup 6 0x5a451140e99a8202bc60181230026376c68c80e903c635040c88cb1219a369a074c7c30f2e035c0528cb081bb02ac0158025002603741628fd7015e10340fb856d086e0db441c87cd03d22fdc0918cda81bb000424e40ab804a02ac6eb40d788f63e52055c0250112004c6fc80a3086e3152051c035020900ae000873300aa162c01580890e66103457d831504bd00ae0128dd7011200ac00087330b16015401280131bf211b420682fd014631ac59586e714a22c3c0c5866514a21c342068afb0e6610dc1b681d310720c9418a84df0f9a2a64569814b163207a41298369070203fc25e81a91615028e01a909e811300040128d5080570004399858b00aa061c528402580021ccc05180e90056022401284230156034e15f817909ea44e476780bb0e06026c14240ab8e660e0c15f845f0e66004c75f8fd716d615946ca8d1f19da29b47d1402581460004074802b0112009405587330706108c385845f00262c1c36987291cfa181c330866d114902ae012870b08be1ccc0098ebf08460e0c58340258aca1ccc0098d9518ce10440558d1f09ea034c06e829f00fa1e4421187c903ce07a40c68f2119da03f40128ea30da6413488840258e662914012904716262bdc1a780d715cd03f657f86d31cfa139a06ec45f00263afc21182a71575034e0098d950156347c20885650e66034c14f807d0f221f2421181e7031a14f479080dd147e2be401284c51fe9034e208873308460a9c55b40ab9cca167a044c02b01d2159405180010e66004c2068089015e062438580a508be004c1628ebf015605e4767870322ce411452240ab802615e40e782330445022615c802b0002028c07480d301fa004c0eb808908be1ccc0098ebf219a1c2c2068565005e06cc05581ef038608dc55d8a1d0402146c0ad8aa9158e0f0455741ef846e29ca055cebf01562bfc5298a8902b607bc57983bf15d506ce22f873300263afc866870b081a15940c6819d032e3c840d9822f14b908de1568e811ac506ce0098ebf0152022c17c8aff07422794192831515362b54129839116fa0b6207ec2b90026075c86684770e16103422f85650e663afc11b80fd185a13a40c985410466214427887b7148a2aec0d9851b07862c2207ec733219a11dc385840d0aca004c0388d0908be3afc0c980fd0466171c278860d0a36291211bc0131d7e2bfc2788a8903263422069c0a301d2034c631423388be3afc500822f8a3641f2111c579039e088c8408a8281a7034c65942238af2073c54441d7881a159463380d3196e02a46048ffb0f221f240f381e9031a064c0918d1f1e4233b207ec4e90326272a015c0e90aca0004399858b020203a405180010e66162c0158733002610342b280fd015e004c0c4cc090312029465b402b81d2028c6e781d708ee1c2c2b284e11f8a211442688270a0a15040cd822f011202a47e2884d0a0a088c0158e8117c908be7fd8c1a83af15940098dd318ce138437385468313066c8338f7302a103f638582fc81d300040518d4281573afc56040a380021ccc00980a305f202ac23180e908220624385842301f9062605180e9086e104405582f90ac2000439980130312108c5a288390f9a3c1c68981a782f228fa0c4c0a301d20be42b080010e66049e2c5810081d303a438580010156028c399801308160be4211846301fb2c1c15f8ebe81d3000405580a3002603a405080fc81d3118c17c85610e6603a4211840b15f602ec01e85d9057e3d4c087c51b0c1903a617c87330b16108c28440ab81460be42b080010e66004c055845f093a10445a28837105a03a438586ab0dba075c2118233160d03a65a288330f1a10dc0098fc118b5037639981008157000439980130b1612745a280ab10661c2c3c68ffb18e5028e000873300260374051845f01d20bfc24e8189021e004c093410f893a117c3998013021e0626385842307062c1c3978ea30da639f475f83650c0e3ea412340e986ae028c22f80010e66004c11780af058a3f5c75f80e90e16062420681a7160e064c0cd83a113ce29740bc8c7502462f1a0c4cc890ac211ac243870b1062209c7828a5d02f233ea074c2c51fae02bc235856101fa121c41c87cd081a06245e880e918f908be05180dd0002004c1178c35057208da123c40d0a9102ae2b08733015508de22f870b0ac211ac2438837105a10348b88748845f11ac2b08c371842121c0cd88390f9a05420d3ca8d06ee2c1a093c0a10539043e697846b193e10f45f882bf007a066c6608d0702a213a424d40e9824607a2051c0dd0ac2000439980130b16028c074849d0203108c1c18afa81d31584399849d01d21c2c055c40d05f9028e2b08733015611ac2b080a31b36327c697819b090e20e43e68b188147028c61b80af01fb10f45f140e9811610f405284b4814710f407480af18da30840cd80a3163103a62358561178a303c5e8840d08c60b1427080730336043c0f340dd806a11ac2b0909e81a739940c440ab8e162c448408e7d045e45ba051c8471f8900060008dd70002011e21b8db88003011c000840b0e161ccc00980a30e5e3a8c84087291cfa0d9402e8661069616b2051ca5d03fa2c1a000c0ab1b22011c38580130ac2028c17380a3008e0004053843d0ac21c2c21b8bd904922fd2051c0010156029c06e40478502011c000801308d6) (ReplayFast.packedGroup 6 0x343c2ec816d1b6613bc37c82a709cd05b627188a709324042027c2d50a560764031814f09f606dc1538d0b1abe1e4c3c582691da21e5c19383051fb638847d3816d07ba013c0d587c10f5a04bc4ea828f13b106e60658e4d03c610dc0558013014e0c5c653845d086e36cc08cc4371a1e3fec3c587971c263884024800b1caa398c13483ab1abe017414840ab83ee078c55081e31412078c21b8c57055601f43c587970f2621f476881e3086e032c2bf814703de029c8558db3194e2e0c5c28b81015608046e18449089e1c7c45890bf101e046413181b884032e0c5c28b81096e02ac6e141ef83c62a840f18a09019615fc0f1843718ae13fc23282ab03de11f4458807d06161e4c0eb84010f8d07be02680711db611140f741f79d2a078a0f7c4371b8210dc8478dc283c702b46c88c63054e078a0f3c40704de0c020f1c1e30502029c65980eb1b5106ee38f858108ea06ec03e818d0f16135443d41e39b22318c0f182a7014e37840f38cb501d636aa0f3c0a71bc2013465985c9054e01f43c9878b1da221f43cb84ed111e2de405541e383c6032c2ef81e703c6032c0538da31bce37546d78c6919720aac23a842f0a7d079e2ef847d014e1c7c45890e104c60bbc0f3880f023237c40dc41e78e3e15fc6e88c5f1b1a2e3c6d28caf03ce0aac896818d0375016623a8058837306e42bf832908fa141c77086bd0865078e06580a708fa13fc23285df0476075c16582eb05de37c40f38c6913d2078a0f3c57f06521c7c18584190aa20dfa0f1cdaf18d2036c65c41d78bbe13cc5ef40cb815a032a0e9ccb71a3e106c6ed41c384c2346a065c0cb1412070a065c05b0386032c74b8e310b12117c37c9083060610dc6878db919ba0a9c77280a7194d032e718801308d200d421b8db30196427a0e1c1c300b5072615180ea8387004c0538c631b2236a47fd878b0f2e0c5c4478cb283773eec03e40df801e037a001c56308d6215c84f83f90bd6000a02dc05b1d2a016c6c841a9a14201f2093ced110fa1e5c05541118556342a082c41b0f16422202dc10500b62a82083c563020d016e30e81a900b62824082405b81ba049c03f81050222016a0dacf391b8504462c180ad1be200f4230846b0366158c0cd8b4522162a1c4188049039e1e5c27a817919822ab404a85250d2a127c165874d181621cc0138111037506ce056849c80b701fc05c805b0353041403f8b5680b7423408280dd00b60aa47188437006a01ec3c5841b1a1d016e0d4810500b6049a0bec173166e082c76a832680b710dc02d8dc48227051c2c28173166e11cc7458f31064d016e0d88b37036a051c2c29027008207cc439821502fa009c02d85b1022506c60a38585204e42ac0be8326835314a415485a1036104160828dde82972aac03d4105829644cc06e81270296041208fc0c10b420d041b890c5079a083c1088125023e0ebc1d6830d0f05041608281a882d317241dd4105836605a4154804100fe299c041810482d3070c6a1816918c5070e1558c62836701fc21390e922760aa40d98a54837f34147d841b382f2073c2bc84c282d32a4c6d4414b8296049c0d9816921fa318a0d9c0772119052e0a58de28363109c0df417d84f6161c0b984f503623e0477081b51d15052e03f8cb3024e161c05680dd029605f463182a9039205cc528417d8b0e05f4528414b815a318c01a8b650f161e5c20d8d1b02e636a47d6818d0a6a293407e8b3682932a046504107820e2f62093c149024e2a820a4cddf024f052406e812700fe052c0d981c3197a11ac6a68b45033620c43cb9125012a3ba46f941c38366052409380ad087a30320d9c14901ba156c67c8cc48297049c21390e90a520a94561808314a9044e26e811309b505266e7814b226605240d4c07f1965052606e8127035201140a58289180a2e7c02582bb08f201cc27082a90dd6423c6f08f390bbe0bbc17582cb0242052404987991e5a103c674817b07b212a43438ac48353052c0b4c521050e109c8748a9c8037006c892414b9b9e037403f814b1966043c6a1414b815a049a089c48b0225049e09380dd1c6211ac01a8437029645b2093cc631b9e0374155807d00fe01c43c5850502d236a415585cb0b9a172422084e1024e0aac03e84e10f2238bc3c588250f2e1e4c40586eb20de142c24b84931966036c0298fad059a14d421a86a310c505a62709063195a20ba067c169019d062627082ab00fa1e44717878b196644146748e9f0932179a001c00308b105a6141853b1f4d056e1b382f68297156c6d9413d946604f2093ccd7049d043e0cd8b38820b33042bc81cf14e10406270855f167503fe4238f8281fb008400a40e988de35ca06ec0471bad008e2d0803b00463e4c19783330fad034e19b90c480470a942d0802281570aac2e482d508f645544408e210506223c7d38fdb0c3e09545ee804f07d63a3a052cfa700371e7c00d4089832229c202ac503086100ae0098dc2804b1ccc0008025005602ac0448d411b1e104402a842301a6118c15f81f1156e0a846b840559a8201540934089815600ac00080a501a61ccc00080ab00560294044856d0202118c2ec82bf021e0f8a052c0010e66162c044856d020200ae01280010e6600ac22f80ab058a3f5c06e8d4119ce103407484f502f23f7c7678703053235c405291670682)))) (q (q (q (ReplayFast.packedGroup 6 0x109c053808313ed029e21390e914dd021e81782d510ea0d1c1394081810a2842036c6eb0b423ec40368821088a2dc2036d0091f6101ae02b81c505260f9a026c1c5009a0a3c84d405f87da0fc45a94055842a017402083b5003203447c087e2809b13ec7a24029858e3d540208a95042a0ff407385ed030a03941fd4015886e3612000c0011d2a3644000c001015a38c424a8001814e0154020804d0002017c00a8b57009a000407c8029002a11bc0098055042a10dc01a8041015a37c4550879516ca2e1c3c98ed1028e01ac5028049004e01bc0d8806d1a1e04146dc406b828e161c0c68ab302fa222202fc2151be203e4324858700bd005602a804d042a01040008df101f2161c00a864900bf117c2ec82bd152a1be40358f570bda0bdc2d485a71e660dec1b38a610e463c6a00ac2a7196601f43c58797002a0b2c6708da8802b01f43c585df0f4e1e5c0148587042a36a47d6818d101e375c0d28d1b02e6059c7458015010e017a02ac0a701020154065c0ad1c6102ae0b983b5200213f202ac0ab010201540268001005e117c21b80f90e66161c37c9083052213fc0ec8529060600d403d878b0f2e1e4c7688437194e2e146e18d0f19ba41a47d382d520d63b940cf81a31fb609ac3c340ab80aa044a040c05501d6125202ac01300aa2a840568055086e315c02a80ab009a161405680130102000421b80f921d2329c68781a9020a07b44078db8815701342c280ad002602040b98aa1086e315c87481a880ab013405680130592020402a80cb0156177c0098c65196a34746758dab00e200d403e80c101b6014c3c78b270ef902ae0268585028e02b4009808105920004031801309fe076407c8427015643a439981ed03fa2ad44e98abd14de101c2ba87b30d9d032e0268013015a02046ef858502e602b4055d0e90352318a02ac5df007e3dac0e581310605013605680a70222013471880aa809f0aac065807a809b02ac0268055009e004c5ab8041086e370c66e82a71d3e357c2cc82690fc5013e0558b57015611bc21b8795009d0156055804d00aa004c21b8ca7006a10dc7e0878b0f1e14a48608cdd0f2e1fa41a0849903c1044e3248000809b02ac21b8db3009a02ac0098e31054e01f43c68833198a011c7268b5702324302026c0ab086e36cc05584370f2a0134718804f806a013c550909f0a0610b46bf41118ef602aa02ac437009a38c45508795006a01548b640ab815a02aa033c6610cda16ac03340f98c9e004c32640cb8f26049c3c540ab814e318c05582a71966004c075824b1b5102ae0008649014e02ac63180010c9e0a9c65981bb1b5102de87490b48157318c6e782a700fa1e2c01a804f092212640558cb51bb2052c6758afd1a3902ae0c48afd0385015687480551afd013e03e87911c5e1144553400180023a546c880018196004c0278001015604440538437194e117c39990c1016e044c0f840b785aa10dc05680b7187600ec15087ff0fce1f943d187d10f2e3884006800b2026308c1a090dd06e102de16a84370522090a055c0cb0026013c00080ad0156010405380b68157044421b804f0196029c00980ab183232346518cab0ace03e2055c111086e013c065801308de02ac08b8c531876316c83982d504f1045e21b811705aa04cc18d8d64826711bc21b85672036108466640ab807e04ec7188437022e02ac6b2803508de08c208bcd6d084236da088c0cb0222013c00080a70196004c020804f016f1ccc54a805d042a0af42bf80e71f4209141148883016d044605680cb014e004c63180eb829236a429481c91bc1032e05680cb1d2a03aa065c0cb154203aa07cc46d2009032e15480eb1c6203ac78a8437194e03ac03e87930aaa10dc01a804f01961ccc83485611b72044c20590d3047a0c5c16581168197013c39985b301d61dec2b386e3161e102c06540eb9b2202b407580a7196503ae07c81111b5605b46758c6508ea04cc1538ecb01d61e2c6f282570bbe10ac232416d822236ac07c8e4d0267319415380db01d60b2c6f2811788fa075a088c11118c5044e0db81128223013c39980f908160aa437281ab09fe14ac0ec806300fa1e4c2aa8ed1101620b486985f10bea0c2418283d50b9a088412982d1070a09dc3ec87df0fc23abc42c88970e2e15bc7f8874a81f3051c02787330372045c07c8c651ba237646d58ceb0b0a04440fd8d1c822336ac029808b074a37640b98a05031a082c59b8b5f01fa396402f40f9822e013c07c8133022230b463081fb18a10446099840b011604441a1823d0f261e2c0e982cb10162f7c1d582028267339c6128105198d03e602781330b0a05cc3998a5101f2296c3a28737147e29740f98e5916bd03e60b9873308160aa451f8a1903e6081c5af80f9042504ce39985b308161b940b641178372013c39981331ba2013c3998117026700fc0a38132822f00fc0dc8147009e317c6d28dcd006a2d9402987930f16202c3cb8ed71f5a345c0c68f3b022e0cfc1d581bc8313339c0c48c248373013c20586e709fe1ccc0d5c5b302db0d8c52d40cb84122c12027c0ad03c628240f184371b12078c0278e3081570b547a88e3d0f1609a43cb806f00923882027c1e3086e032c05580130372164401c8147014e0c5c653804f00f21e2c3cb8e21001601e43c88e2f0f1e1fa43c58e130b02) (ReplayFast.packedGroup 6 0x93e0018b5a8497000c5e04249800630ca123c003185909160018b5c8487000c603423b800635d211cc0031b5508de0018dd88467000c6a24231800633aa117c0031b2508a60018d94844f000c6c6422380062dba110c00318bd084e0018dd08423000c6e7420f80063752105c00318c108260018d40840f000c601420380062d0a100c00319cd07f60018cec83f7000c67241f9800630920fbc00319dd07c60018cca83df000c5a041ed8006334a0f1c003181107860018dd283af000c6c741d5800634aa0e9c0031a3507260018d3e838b000c66341c3800634720dfc0031a3d06de0018cfe836b000c68b41b3800634820d8c00317b506ae0018d088353000c68041a5800630120cfc0031b4d06260018cd882fb000c5f941618006358a0a5c0031b5104ce0018da48263000c6c1411d80062dfa089c003180104460018be0820f000c5f640fb800635c2074c0031ab1039e0018d7881b3000c5f240cb800634a205cc003199d028e0018c3c8113000c6bb406f8006312a015c0031651005625581108013000c0008d2a8007000c00990c10012005401a802b086e21e417c800108da36cc22b849c8013005401a802b086e21e417c800108da12740048db90ac6427a004c015005610dc5c3887905f2000424e800308be00246f8847f09de0f4c10f806f0baa16dc590402b90f200240548e94802b21e400480a11c61002621b8ca7086e00ac05180b903b2022c0448e31002a000c0048e31058e032a00ac0030012028c05c81d910f2022c00a40cb9fae028c43c80090082022c001801301cd028e0d280b908de00d405184570ef5028e0d2800300120b0c05c84371be2117c099806f8146371201dc0af1d0900560098028801712e40e081608013032c037800b007602e421b846f002a002407d401588de3af400a406f817201bc005803b086e11bc06c81a9090d03662b4877a80df0b8c06c82d510f200f400580b9086e11bc6b285691d4a20dc41888391da21e5c3e68e210812012418381e904d2047403740d980760b92005c03b017210dc00580d90012362206cc00b007602e417282d502f9002e05c846f0006036416a81070a5238c4074840905423f3c81587e70fca3b443d18797106e3884243800b03ba431467991511a4503a671880b90a5203643a982d5086e11bc20482a11f9e40ac3f387e51da21e8c3cb88371c42121c00581dd218a337206cc03b1d29002620b8f5105461e4c3c58ed10f2e002201dc0b9086e036407481a508de00ec22b8db281d3036405c843708de03a407dc03508ae3592074c879015e0b8a06cc879015e02e421b846f01b2121c419878d086e06aa06cc00308be044c81f40d388be04ca065c437005700ac00140b9893a21e4007c0b30001000e21b80031b8100161a08035000a0364216800f0715000e21b88791e2a000c653400985aa3e9c0ef830480070024001887905f20296000808b011301dc05c40039d2a000c43c80091fe62e8c2cc90c10b920acc67b40039d2e002421b8089014a1e943bd823f000636e2052c43708de21e43d2849d1b7214a48748fab03360ac46879003224e3dac3ea800d06e23372044c7a5093a13ac21b80350a52430415881f9207e41a2023ccfb09d20292011c46109ea06fa004c00910f23c5471880230112011c06580d309b203a45a288390f9a158c2308f071b7e320a069c0cb001238c40118047168a20c43cb819b17760b2c21b80891d2a041c0da40cb9c6206cc43c4089804621e478a80d30196022426c80e9833e32f2044c023008e14a40698b451062032c4198f2d1d6e1f44413881b1f6214a48748b6d176e0222065c52910f2008c0008f15008e034c5a2883310363ec42488eb7086e43a423082af0bea1b745ba81cf0196329a069c1b710f1032e0cd80a680db0abc24c806c8113442c00682af029604c41b884450b96173437480fb08cd01fe23082bb042a3ce42ef8cc1078d002643c81a50002002403f849d0ef63a5421b80e9194d008e0578878801313bc004847d031238c2004c0cb034a3a148608e95001201fc154843710f200f415d8cc10c92329c24e843705aa2a7c68781cd0111002603f84370b9213bc24e81b10aee1d4c0698009191a2cb45978c770812052c0b4886f10e212443f48e0b190a2ab408f8c7e8013008c16a843708da11845b08409001240ac80f81910dba33f40dfc1790a49034e21b85c908da355c64a8cd10b42052c686886b10de1e5c3f48e0b06e2034c00681dd012106f625290408197032c43c41bb84fe01045d182b517623cca0dcc2af114106de000849c83630abc1548d568357315c09a8528835320dc7688d8905aa3f3a0d2c43710f202bc62b41a38e1604ea067c797019d067e2b482a90d5e35ca0cac47d042a0aec12c82570289039e10a8a9501ce17b40adc15b1e350626230825882fb102411e41738bb243fa0b6c05d152a08e41fa8eee8217010c06481751b8e11347e98a3322ce07540858faf05d1059e77683190329052e1578e0e8293124436e8147855e16840df413b8c92016a099c6450df2433c2c1860d1076293c28f859309f104c687485f4824f2a5418c81f08233018429941179e5e217a089c6f90c8a0412088cbcb20f63cca082c5d9204903ae10c829681cb0b148428ecc81b70ae411340d19f263ae47d340a7a1d2)) (q (ReplayFast.packedGroup 6 0x5ec00082110dd6177c15d8f39042a43dc16582eb05de2d2c33483d90922021405383d703ad029e02582790dd611e404987991e5a142a042c6eb07ae041a03fc13f02f6010c2c284a70396128c06386b480eb00ec07980f109220cfc03a85290b423ec4152827122c101d607481a905fa3ec2003c0d90b42041c15280f301e2124419f8fb110421f54001800680db00ec09f84150942010c0bd80c91e8242f4000808b00da0f441b4836b06ce13f433b8219023101b601d8043027e05ec0648f41039642f400985df09fa3ce4425870505d61124226813d1a761a9c59181f503e63b4c07c405f80da0166009807f014e3a14553807500be00ec3a980ef0afa1c7c74b82110bbe02dc4358059029501d602f803b0ea602140e18213047201d411940858ea608fc23e80ed010a0ba2076c0ed055203f437582f481fb0aa4204808b036a064415d827281db06a4098822700eb11d402980ed1ca201d2077c23f01fe0aa409880fd044d017e01d80ef084e44cc27d80c902ea05ac021875302863d04078805f0d0e410c0948aa721d2043a094c57d0e3e1dc2087c27b041e2c02077c03b02ea022c0ac913308fa44642278fd50382071c27d80c902ea05ac0218753028607ac0a08f4100be1a1c07780f90afa1c7c77b83a681df2c8c7c0837f174209740778e2d04cd03fe13d81a681fb06a46d18ce31f3214ba066ceb105c1029e3298e85015e069203fc013047e3a1403f838d0076037455390670f323cb48868b6d042101fe009807f01163a1407e80bb019a029c11b8233038608bc0ff8212814f08fc06e80cd014e043c5b68f3f0351029e23c808b039e0aac1138409055240ac1658f39014d033601d81eb0922033411b8233045e084c0cd855f01fe2fea066c03b03d61244045817502b2010c094824503921bac0a380cb05760f2c10a80cd09a104a606e803b03d61244108810f1f3a042e029813081fb00ec05781110486081c089819b01fa06c42708b6d108a384c15b815681fb022c085407f8076129c03f8e8503020ffc89981431ed203e407e85830a461d7c26b407f80763a140c083ff2266016c399807e812f09ec1ea407f8302050c25380f51fae0e1c11a839920a23f4412d82048077004c01d406d81623a1201dc65300760692033c4611fba0524011403b989e00ec033806d000208fc0a5807708ca00d40298f6113ba074c12b80dc80db2a9c3d2806d0392126488982f080db052c76587911c5e1e2c3cb8ce11f5a0b2c0c6821100da1264094819880cf00ec03f8001047e052c765878b0f2e00d40298f611f5a27740e9818d01ba13d423e8577101e177c07c806680ff00ec3d2823f02962a9c03f8ecb0f161e5c3c985551f5a06344078a1f1fe606e4294407f829601b602989dd01b9019e02984750f2e20947d68ce1031a0b2c256403b80763a140338aa7189e000403f8097019601b40e4409780fe025c099806d02c1025e03f800108ea014c108849900da1bac07490d51f3a0aa40db80fb09f6025c2258798834f16cc211820f0cf101fe000807f047d0206000823e80ff01fc0a5800105763ce416582ef05d63a5c670879d1da206541548409060202041348841011a3b8c6e4419f81820a3204bcfad031a2acc2d98423070619e203fc07f026204cc087819e80ff3ce4165807f1f7e338203fc1d7044e066c04b8b6280cf3a14000846100ce08e4119805300fe0e5411d8001046608bc118808b046e066c7b687990f6e3e8c0e18179052610241a089ed0e9a0c1203fc461032a08bc11b847114f201fc02d4067989e3a14000823f08c20e5403381a70b06069c399805b000200f417f830b01163a5c2048307060a0c84011430b81163304183cd23039e029a033c03d0bbe0aec79c81211982019c71f41a78002022c07c84230706069c69181cf15090c1601e808b02f213d466082931816288c00c8341163603ec0cd89f08557348c15542ff85520abc07442fd8cce206217ac5df057643dc50d420f8dca1bac10742f38002041a178cff30195087e27a821e80bf010c064805f02ea298a174c2bb042a212c12c81750289042669281091b7509ce50883f713d506662868a1e8133172416a847b08120aa404c827320561f9c3f2819b03323adc3cb88290be235a47ae8e2121760a0c2cd80510e2621942dd42e7829614a444780331d4d033e41480ce8523223c1488fa6851f2ff415a828e80eb01d43cc8fca85cb01040adc5d9057a017454a82151eae0fd40ad42e38b423ec415790a6823f0abc08f40cf88f6033a0b3c2b902cd0b2686d82c883cf0a840f342d988160c4a169c5650d5501fe022807e837b160c0de4217857a0d4a055c5e30155081622d8204817b19bc05e41ad842e3d220b9c46302e5057e01c815e82df11e40d6413d82de04f2081c49902050b466708138859b03a43dd80d88593176415c8e191e9234e2161c18d1e420bea155c2fb04110a7609a870700090a6601990c2852b02fc0608b3703a50a4e23083510d2e1a745ba4291832206aa147c5e1042a2cfa00ac2b500290a2e1f3829517410a2602e83b300a9037e157834101be08aa140c84b01b1000e001852084f7000c296427980060cd213bc003175909ae0018de484cb000c5d3426380062e4a130c00318cd097e0018b7c84ab000c5bd42538006351a128c00316f1) (ReplayFast.packedGroup 6 0x1840088a6900ca29dc13d83c90df229f2008c00301160734652820d002204c2032c42307ee1be43078a7d212e0f0c7f78a7480c30a842048a6907ee2a8a02fcf25219605ca018c179030205fc00f800304a607c40ea8cfb006e0d0416a82a1018240dc10484ef0272223c3cc87a3095e00a4248835504f5007e00f80b1047d007e0018317003e0b147eb8c4e803f086c0188061068205e41628df101a63f5c23180030116059c010821900be05cc0828f250b5e007c330811b00d20edc6918a7d14d20f2453b406188f60b148ac8ecf002e3bb41658319012a3c440e840318f321edc01882cb01ca05e406d83ab033e074a018c7d1006e022c0018341006205e41628df101a63f5c231821b02ce0084106821900be05cc08285991e4a007c18c822b15960f24564405f858a3f5c6f880b1015e1bec37985150a361474142805f0cee0df41b5814d0481017e05e848280630d041628fd70162086c8ac801700620a4c7768319145901562948aa7000a3a1402a8059801e084202ac2c7008a3f5c001808b00aa02bc0ad4055858e01146608f5502fe118c04581270175014e33685e116950146385800a801f00140078e84806717245d4400f8806003a013c2d50f763e9c7a181b100020bea007c02707c23a5c019886b0f2e003c3cb80a705aa021c1684033814e40bc0194049890a03ac33b4033954e009e329802680630afc2318ecd2272005c0194027806208fc01381a50a52003405780a700920a8474b4049801a02bc024804f88123a5a024c00d015e3a5c0a5802985aa40e2013c00d058e118c018800309fe022c0138275042a00a4019c1670175009e0068031000613fc0458f55030a0b1c02285d91e6a017410a802902b60b74188815d1e36009c1b48060805302bc0144031800a0f84742401d81623a5a00ac005000631ca006c0051d09002e02582d51b0d001e0b88ecf07b5001630e80a7000a14a40278211000e00cc018800b047d001e00380050a51001e003804f0421001e003800b81660292003c007009202946f8814b001a18c406e805f0016440c13e400d814a395400e8eed059605946704007954e00cc6224005814a02cc003804f014a001400681fb036a098c6f882b5042a0052006c007014a37c400282b5042a00340f8824519f600565b9828a801b02945d18599042a0ad4003847b1be2018c00a8b73001a01445b3805480a337c4132828b0385003615985d1001900560528ba30b32013c23d8df100c6001403b81890376062c1b090210f323eb402a810d046215642f94007800a313c0528ba3056a010413f8f330d3608540a78df101162dcc00386f7002a121402880b3035a033416f83c506fd005605282b5029e085413f8145008219a410b8b4b08aa113c00a4007814a013c0038263023a138c02c80b30489001e0a78077014a0ad410a8b730082022c0598187039e0aac4f582b3078a0b247d5800680a312145fe404f8092052c05280b300d901260028c4e806301e43c588270f2e11ec032400d8b920acc70d4005801a029c002803105460b9a018c005014e00340428160800b003400280c50f31001610a800d014e01fc0188e21111e0124002825504a205f408e825f0082013c0138289001d0016053800d111e00141488138801b000c18b800d000a08fa006c00d00a637c403f800301aa022c0288ecb0f161e5c23d807f0a52015654a805d042a0b2c16f83ab0126338480e804902fa04740d5804100aa009a028c10705ca03a2006ce9704363b2c3c9880b00a6001406a8077055a0d0405a829d001a0ae42ec80c6801b3b2c029829d024a0d04156847b0f161e5c3e987930faa00bc03f80311f5a024404a825f001a014416b87f71eee0892063c18d03b62ffc14d802121b102d600280d500ee022c0c182b9141a0d247368eb1072e0872029c07f000a01dc76587930aaa031c02980b51d2e14a40d2804901aa022c0764053818e014c11c40ed83763dc2063caa708f63b2c3c5879701261e4c2aa807f016a0b2c0d28e970a52010413f828e816b17241588e0e80ff022c002807700c602d2032c55f09c2066c8ab86171f79003e001826b05aa33846e04005818e03b405382d508f60b2c007804b006201cc7658e970f161e3c7768a950f2e1fa41068529113e1de40c6829500fe019400240ed801e012c0188003154e1e9418b8e171d2d031e00780a708f6226c3cc878d018e140455340c780260c5c007847b2016226a05bd10f0229029e0018316801f003c0d2408596ce223a03fc135055a1e4c3c782110faa1fa40af40758002078a02cc1911f5a1e643db903b1ec1000e0a5800300771e94000861c8007016423e8003002601dc01d805f0c3a3dac27d846504b10166001847500b101b67b5805f806a08fc7b081d280b300d402980dd159a08fa003cd53021237b2001c0590026001c02f8e85154e01b401d817b0002004c2138287000643a4503406d807604fc85e817b008615fc726847d0026177c0ca82bb1e720854090844d1e060bbc1758b4b10aa15342a983d90cda425472483450499001e02c805f1d0a00ec0bd8043002604fc036807f010a2a9c000803b027e084406e800700ea02fc09b81d2800f00ec10381070362036400385a1017e045c85a40858002004c04282370426090c0e1804b1e9a39440b740858076))) (q (q (ReplayFast.packedGroup 6 0x1ec3c887c90f2620b422f826d001a07c40fe8201001e1b7437c82d303ed003e41a8523043e156478381c4801b001c0018f15054e00d403d879310161e2c005845f0f221f243c787e91da2015c1a0800d106a148c293821f0ab2137c0078bfb031a054c04f400f8682384c01a80031e2a00bc03880a90002015c031824f04a6082423b833119f61fec6e580c1095e173c0c681a105320b6c04f87ab0596079c097400d800602a400086dd0df2025a005c0031e2a001c1538009001607f404482bd001a284c24c8210801b2a5404e816c8017001c15380350012000c054800100f61e44717878f0fd21e2c7098793105a3c54002800b019602e4006821109322d8c0818a1301f601340db400d88be09b407d8fa3036e13d429386dd0df20b4c073400b80063c5400382a700122a5415e8c4f1426126404e816d042100260028e851132074c03180090422001c1538035000602a403d814301ea3d9c01080bf0f16384c00584091e2a03540009023031e0a9c01a833f0cb60eac02e811520860bb45df89c314720d7c520400b800602a40404009800602a4000823f00063c5400288991ece02fc13680090416091c7bf8e130f86064c0028151045a289a004c0031e2a02a444c8f67017e09b401a800b02aa08b400481b28017000c78a800304da0372004c0f90049001e00180a91d2d001605080039516016400680a7000611840028007001202b40bf857b0f72124436e81690552001417c80308013029c11f80050132001a002c0050007000c06e40059d2e003402c8753014e001400380090b42002c21d40098016052c004843901b10026005814b001a016400380a70b92002400784390221003e230817f0af601543dc40098012003402c8753000e313c4068a1e801702bc006400980b200343a980a70012001602282c1015e02c46608c4f034a08fc00281d2801314a4005805909de003423081bd0ea60d440048c4e801743a400340098682001c157800d0bca0adc2138aa4800b030409180d7000a1e643d187b7005a0ee40cf40058322110c06b4003802a001417c801100c60024001800f0116002c0f084610302129c05d839b06060f7c36e821b00a5005600a800b8022001400385c900161c2c17c852b00bd00160028e8500b23a5c88680088023003c1088009001a010c008852b000e000c04581810066038c00b80af045206a42e4810b1e99005e2308dc7020d004600882f90012001c001800f000a0984110824b1ed60004123801b0491004617c80090006003c0458011022602ec0f184610302129c09f84150095004617c8009001e0004008819b05860722008c009002e00647b580108033005c004801d0302006200ec0070006003c0f0801b03690066045852b05f200040e780070bca000c32489fa802f001c17c80010012000c00781c904a635540234011801e000c00f81e08013003c1088007001a00746278003004e00f400882530b92018466080af053e002400b803704f61b742c180228023066c0138007003a003462784790a56000c01c8bbd04ee02bc1148409055240ac1658011037e111c20d8ffd0f421f3c402811f011100460038003015e08a41548409007a1184045817909ea33044258c0b01120a4c00c834113da3e7c0084039989e066c0068027000e007423c85c9088e00e400f80af08c206a46df80e8803f007c0034039800e1724057803901a206a201cc2af0436016c149858304f6108c0084027800e0034230801d189e11e400180490072078c08885c9088e06c40bc8fdf004e036201ccc4f003a000c02882530246419c3cc879b0f461edc3e887c91f4600e2028c051003a08fa030c4790a560aac3de8cfa80b72ab4011805589221b741714051800e172462784790246419c22387990f361e8c3e887c90073066c6278039001a118400381e50ab2074c0bc8aad1fbe124487480df0a51012600e8388803f0b5400f4027856e0a4c1c7401d801a009c00e4033815a02c4083402785f2001c2f2852b000600cc02481a3004d012e17c800108f2001c03981b109d21ff41404027800e0be4141887f0f3e009a024c00305f200cc62780751c2206fa019c00d0a56001c00185e502e2015402480010c9600cc02d804b08c216147ee908309221b74028806710960222028c00100961184003816900a5012e0038003001e0142024c0b1001900ce6f8800708f2179400782f3044e368c02584610b0a3f74841849f094a1b740198ec51eea11ca019c007000608a42e4800f044e088c3cc879d1d6e21f42f88033053e0b2c055804880a3078408985c900a1017e00185e502750156295800d0e66001c00185e5016204ea029c007055200c64258030806f001c80f80cf10d500c6003800301120b3475c901e803f3efc892401b89d2006a00bc00721d6033c3f240118682288c0418aa2800f003402a8aa700b2007c00885d9057e3d4c00b82970116000c87982f706f640cc231913901763b3c8068585006213d427e90831fba001c5f385b70b2e17dc0128c12806316142ec82bf1ea6005c806846300a62e9458f40298846288a008c03102f2060400f8003002207f40f681c508f60b541508409032240aa008c03102f2007c0018011037e06a41508409005206aa008c341006e086c0c0805f0bb20afc018817902fe007c231808b0322) (ReplayFast.packedGroup 4 0x400180131e29000600180a9000208fc0018057000a00240548001001a062c0c3806b000e002c15380c9007e050c07b833f00c60844204807d0f261e44768880b0f920f341ea86c501ba0eac20482a7030e053c0c580d50abe2fec0f4818d033a065c45183b108a6200c04f87ad059604b41c88300801b000c0068009001e001400180a9000203540c184f51e2a0d5407c8025143d003e00180a9000208fc0048005002a003c0fc8177048d003e0048015000a004400180a90002015c00d8183001e02e402082150a95003e00180a90002001c0048ffb0f221f240078201002a005c3c9882d1da20014008818309ea080c0f7840906aa07dc2b2870b05a6054437087ff011e07a43a582cf04de12c200dc17703a5005e0fe8177037d005600280070012004400180a90002053c0c18017002900667fd8e84802f000c15082a7014600ac0d7401580163fec3c98ed1000a000c05480010012053c0c180070812015c18482691ca9004678a8002801f000c006c26d1e29002e0028e8480130014742800b0436001c15380350012000c03d878f103a1fa43c9880b0faa3c54017800d0422003c1a082d902be126445780e1144a168c2ce80c32196410c5248a470dbe1a7c3c28392801f0024627400d80063c542ec8007054e00d400480a90002)) (q (ReplayFast.packedGroup 3 0xc0508003001e3c542ec800d001207640c180031e2a117c10f809b013a000c0ec8f150012060c00085130152002c05b83ab00220f3440587930031004600180a9009d002600181d91e2a086c0008a6500ae02a4136800d0012114c28884f50a1e28a40088a23077a077c0b189ec802307640469053013e27b44ed81dd1381003e10881a5001e000c0508e85000602a402b8e5504d2023c74b400f834a00042488003015202840058e8502023a1409a87911c5e1e3c3f4878b1c2607640c580030152002c0078c4f0206074c02680dc801f086c0008a65141a00361a08c4e80170ab4150806e801304ac13d80288003) (ReplayFast.packedGroup 1 0x3b047e194c0d2800100063c540028e850a52001c2048e47047900060078009094e00040d24009834a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27163 : (runProg 6 (evenMask 217) (s27163,get4 s27163 0) p27163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h14 h30 h34 h36 h38 h52 h56 h72 h85 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s27163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z819,(R Z5072 u14 14),Z819,Z819⟩,⟨Z1606,(R Z6857 u104 104),Z1606,Z1606⟩,Z2796⟩,⟨⟨(R u72 Z285 72),Z3830,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1029,(R Z5254 u56 56),Z1029,Z1029⟩,⟨(R u101 Z2000 101),(R Z7060 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u27 Z520 27),Z4248,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R Z1222 u8 8),Z5741,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2335,(R Z7335 u104 104),Z2335,Z2335⟩,(R Z3207 u94 94)⟩,⟨⟨Z715,Z4604,Z715,Z715⟩,⟨Z1394,(R (R (R Z6585 u52 52) u99 99) u116 116),Z1394,Z1394⟩,⟨Z2471,Z7559,Z2471,Z2471⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,(R Z5115 u14 14),Z898,Z898⟩,⟨(R Z1655 u94 94),Z6899,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R Z2830 u56 56)⟩,⟨⟨(R u72 Z380 72),Z3875,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u30 Z1106 30),Z5431,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u108 Z2147 108),(R (R Z7137 u99 99) u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z570,Z4336,Z570,Z570⟩,⟨Z1242,(R (R Z6014 u52 52) u116 116),Z1242,Z1242⟩,⟨Z2377,(R Z7376 u104 104),Z2377,Z2377⟩,Z3246⟩,⟨⟨Z737,Z4676,Z737,Z737⟩,⟨(R u91 Z1426 91),(R Z6617 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u34 Z2560 34),(R (R Z7683 u52 52) u116 116),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,(R Z5145 u14 14),Z928,Z928⟩,⟨(R u37 Z1880 37),Z6954,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2889⟩,⟨⟨(R u1 Z411 1),Z4076,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1133,Z5493,Z1133,Z1133⟩,⟨(R u108 Z2252 108),Z7164,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3105⟩,⟨⟨Z605,Z4416,Z605,Z605⟩,⟨(R u30 Z1324 30),(R Z6201 u104 104),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2406,(R Z7463 u104 104),Z2406,Z2406⟩,Z3276⟩,⟨⟨Z763,(R Z4908 u14 14),Z763,Z763⟩,⟨(R u30 Z1507 30),(R Z6723 u104 104),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2642 u116 116),(R (R (R Z7791 u52 52) u99 99) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3463⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3784,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u91 Z979 91),(R Z5191 u14 14),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1940 101),(R Z7011 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z484 u14 14),(R Z4156 u14 14),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u85 Z1177 85),Z5600,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z2278 37),(R Z7263 u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u30 Z3171 30)⟩,⟨⟨Z656,(R Z4500 u56 56),Z656,Z656⟩,⟨(R u27 Z1377 27),(R Z6365 u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2443,Z7510,Z2443,Z2443⟩,Z3303⟩,⟨⟨Z796,Z4996,Z796,Z796⟩,⟨(R u27 Z1564 27),(R Z6785 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u72 Z823 72),(R Z5083 u14 14),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u30 Z1620 30),(R Z6861 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2801⟩,⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1040 u116 116),Z5297,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u57 Z2067 57),(R (R Z7078 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z531 27),Z4272,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5752,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z7362 u99 99) u104 104),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3211⟩,⟨⟨(R Z722 u94 94),Z4620,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1398 27),(R Z6598 u99 99),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2480 108),(R (R (R Z7656 u52 52) u99 99) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3352⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨Z906,(R Z5120 u14 14),Z906,Z906⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6920,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2839⟩,⟨⟨(R u72 Z385 72),Z3883,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u30 Z1110 30),Z5442,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u108 Z2159 108),(R Z7142 u99 99),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z587 u44 44),(R Z4356 u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u72 Z1246 72),(R Z6072 u104 104),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2381,(R Z7403 u104 104),Z2381,Z2381⟩,Z3258⟩,⟨⟨Z745,Z4692,Z745,Z745⟩,⟨(R u91 Z1430 91),(R Z6621 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2585,(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),Z2585,Z2585⟩,Z3432⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨Z932,(R Z5163 u14 14),Z932,Z932⟩,⟨(R u101 Z1889 101),(R Z6973 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u65 Z437 65),Z4096,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1147 u94 94),Z5510,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2259 108),(R (R Z7184 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z610 108),Z4444,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1354 u94 94),Z6237,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2424,(R Z7467 u104 104),Z2424,Z2424⟩,(R Z3288 u56 56)⟩,⟨⟨Z768,(R (R Z4917 u14 14) u56 56),Z768,Z768⟩,⟨(R u30 Z1515 30),Z6736,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u37 Z2703 37),(R Z7795 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3472⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3792,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z989,Z5209,Z989,Z989⟩,⟨(R u37 Z1959 37),(R Z7015 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2935 121)⟩,⟨⟨Z497,(R Z4180 u14 14),Z497,Z497⟩,⟨(R u85 Z1186 85),(R Z5634 u56 56),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2291 37),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u30 Z3176 30)⟩,⟨⟨(R Z668 u69 69),Z4520,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1381 91),(R Z6457 u99 99),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2450,(R (R (R Z7535 u52 52) u99 99) u116 116),Z2450,Z2450⟩,Z3308⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z5057 u14 14),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u27 Z1571 27),Z6804,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2760,(R Z7817 u104 104),Z2760,Z2760⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3616,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u1 Z840 1),(R Z5091 u14 14),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1626,(R (R Z6874 u52 52) u116 116),Z1626,Z1626⟩,Z2805⟩,⟨⟨(R Z322 u8 8),Z3861,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1073 85),Z5328,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2117,Z7089,Z2117,Z2117⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z550 91),Z4292,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u72 Z1233 72),(R Z5849 u56 56),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2361,(R Z7367 u99 99),Z2361,Z2361⟩,Z3233⟩,⟨⟨Z726,Z4644,Z726,Z726⟩,⟨(R u27 Z1402 27),(R Z6607 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2516 121),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z913,(R Z5126 u14 14),Z913,Z913⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z6937 u99 99),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2850⟩,⟨⟨(R u72 Z393 72),Z3891,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1114,Z5455,Z1114,Z1114⟩,⟨(R Z2193 u44 44),(R Z7147 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R Z591 u44 44),Z4372,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6137 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2387,(R (R Z7453 u99 99) u104 104),Z2387,Z2387⟩,Z3263⟩,⟨⟨Z751,(R Z4712 u56 56),Z751,Z751⟩,⟨(R Z1473 u21 21),(R Z6625 u104 104),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2592 u98 98),(R Z7782 u99 99),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3752,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,(R (R Z5174 u14 14) u56 56),Z936,Z936⟩,⟨(R u101 Z1894 101),(R (R Z7001 u99 99) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1156,(R Z5538 u56 56),Z1156,Z1156⟩,⟨(R u108 Z2268 108),(R Z7229 u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z630,Z4460,Z630,Z630⟩,⟨(R Z1358 u94 94),(R Z6264 u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2431,(R (R Z7479 u52 52) u116 116),Z2431,Z2431⟩,Z3292⟩,⟨⟨Z773,Z4940,Z773,Z773⟩,⟨(R u30 (R Z1524 u14 14) 30),Z6746,(R u30 (R Z1524 u14 14) 30),(R u30 (R Z1524 u14 14) 30)⟩,⟨(R u37 Z2714 37),(R Z7805 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3489⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3814,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1001,(R Z5218 u56 56),Z1001,Z1001⟩,⟨(R u37 Z1969 37),Z7029,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z506,Z4200,Z506,Z506⟩,⟨(R u85 Z1190 85),Z5661,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2307 101),(R (R Z7279 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3187⟩,⟨⟨Z699,Z4536,Z699,Z699⟩,⟨(R u91 Z1385 91),Z6469,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2458 u44 44),(R Z7541 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3313⟩,⟨⟨(R u72 Z808 72),(R Z5062 u14 14),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1585 91),Z6827,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7836,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z5098 u14 14) u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1651,(R Z6892 u99 99),Z1651,Z1651⟩,Z2823⟩,⟨⟨(R u72 Z334 72),Z3866,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5399 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u34 Z2135 34),Z7112,(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z558 91),Z4312,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u72 Z1237 72),(R Z5997 u104 104),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2368,(R Z7372 u104 104),Z2368,Z2368⟩,Z3239⟩,⟨⟨Z732,(R Z4660 u56 56),Z732,Z732⟩,⟨(R u91 Z1422 91),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2541,(R (R Z7674 u52 52) u116 116),Z2541,Z2541⟩,Z3384⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3696,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z922,(R Z5139 u14 14),Z922,Z922⟩,⟨(R u36 (R u34 Z1822 34) 36),Z6947,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,Z2856⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z4056,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨(R u85 Z1125 85),Z5462,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u108 Z2203 108),(R Z7151 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u108 Z600 108),Z4396,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6153 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2392,(R Z7458 u99 99),Z2392,Z2392⟩,Z3268⟩,⟨⟨Z757,Z4728,Z757,Z757⟩,⟨(R u30 Z1501 30),(R (R Z6674 u52 52) u116 116),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2616 u52 52),(R (R (R Z7787 u52 52) u99 99) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z967 91),(R (R Z5187 u14 14) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1899 101),(R Z7006 u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z480 u14 14),(R Z4136 u14 14),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1169 u21 21),Z5587,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z7257 u99 99) u104 104),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z643 u14 14),Z4480,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u27 Z1368 27),(R Z6317 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2435,(R Z7504 u104 104),Z2435,Z2435⟩,Z3298⟩,⟨⟨Z777,(R Z4975 u56 56),Z777,Z777⟩,⟨(R u27 Z1554 27),(R Z6770 u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7809 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3508⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3820,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R Z1014 u52 52),(R Z5243 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1973 37),(R Z7045 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2946⟩,⟨⟨Z510,Z4220,Z510,Z510⟩,⟨Z1201,(R Z5728 u56 56),Z1201,Z1201⟩,⟨(R u101 Z2316 101),(R Z7299 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3198⟩,⟨⟨Z706,Z4552,Z706,Z706⟩,⟨(R u91 Z1390 91),(R (R Z6569 u99 99) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2464,(R Z7545 u104 104),Z2464,Z2464⟩,Z3317⟩,⟨⟨(R u72 Z814 72),(R Z5068 u14 14),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1592 91),(R (R (R Z6852 u52 52) u99 99) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2791,(R (R Z7844 u52 52) u116 116),Z2791,Z2791⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u72 Z820 72),(R Z5074 u14 14),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u30 Z1608 30),(R Z6858 u104 104),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2797⟩,⟨⟨(R u72 Z287 72),Z3833,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1032,Z5261,Z1032,Z1032⟩,⟨(R (R Z2009 u99 99) u104 104),(R (R Z7064 u52 52) u116 116),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u27 Z522 27),Z4252,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5747 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2341,Z7338,Z2341,Z2341⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z718 u94 94),(R Z4608 u56 56),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1395 27),(R (R (R Z6586 u52 52) u99 99) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2473 108),(R (R Z7652 u99 99) u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3340⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,(R Z5116 u14 14),Z901,Z901⟩,⟨(R Z1656 u94 94),(R Z6908 u99 99),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R Z2831 u56 56)⟩,⟨⟨(R u72 Z381 72),Z3876,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1107,Z5432,Z1107,Z1107⟩,⟨Z2150,(R Z7139 u99 99),Z2150,Z2150⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z576,Z4340,Z576,Z576⟩,⟨(R u72 Z1243 72),(R (R Z6016 u52 52) u116 116),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2378,(R (R Z7388 u52 52) u116 116),Z2378,Z2378⟩,Z3247⟩,⟨⟨Z738,(R Z4680 u56 56),Z738,Z738⟩,⟨(R u91 Z1427 91),(R Z6618 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u34 Z2561 34),(R (R Z7684 u52 52) u116 116),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,(R Z5146 u14 14),Z929,Z929⟩,⟨(R u37 Z1881 37),(R (R Z6955 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2894⟩,⟨⟨(R u1 Z415 1),Z4080,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1134,(R Z5495 u56 56),Z1134,Z1134⟩,⟨(R u108 Z2253 108),Z7165,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 Z606 108),Z4424,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1331,(R Z6203 u104 104),Z1331,Z1331⟩,⟨Z2414,(R (R (R Z7464 u52 52) u104 104) u116 116),Z2414,Z2414⟩,Z3277⟩,⟨⟨Z764,(R Z4910 u14 14),Z764,Z764⟩,⟨(R u30 Z1509 30),(R (R Z6727 u52 52) u116 116),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R (R Z7792 u52 52) u99 99) u116 116),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3469⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,⟨(R u91 Z980 91),(R Z5192 u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1941 101),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z485 u14 14),(R Z4164 u14 14),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u85 Z1178 85),(R Z5604 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z2285 37),(R Z7264 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3172⟩,⟨⟨Z660,Z4504,Z660,Z660⟩,⟨(R u91 Z1378 91),(R Z6369 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2444,(R (R Z7531 u99 99) u104 104),Z2444,Z2444⟩,Z3304⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4999,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u27 Z1565 27),Z6791,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3603,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z826,(R Z5085 u14 14),Z826,Z826⟩,⟨(R u30 Z1621 30),(R Z6862 u104 104),(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2802⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨(R Z1041 u116 116),(R Z5308 u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2093 121),Z7083,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z544 91),Z4280,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1229,(R Z5819 u56 56),Z1229,Z1229⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z7364 u99 99),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3219⟩,⟨⟨(R Z723 u94 94),Z4624,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1399 27),(R Z6600 u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2485 u104 104),(R Z7658 u99 99),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R Z5122 u14 14),Z908,Z908⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6923 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2840⟩,⟨⟨(R u72 Z387 72),Z3885,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1111,Z5443,Z1111,Z1111⟩,⟨Z2162,(R Z7143 u99 99),Z2162,Z2162⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z588 u44 44),Z4360,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u72 Z1247 72),Z6081,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2382,(R Z7426 u104 104),Z2382,Z2382⟩,Z3259⟩,⟨⟨Z747,(R Z4696 u56 56),Z747,Z747⟩,⟨Z1447,(R Z6622 u104 104),Z1447,Z1447⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z7773 u99 99) u104 104),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3747,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,(R Z5165 u14 14),Z933,Z933⟩,⟨(R u101 Z1890 101),(R Z6974 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1148,Z5519,Z1148,Z1148⟩,⟨(R u108 Z2261 108),(R Z7194 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z611 108),Z4448,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1355 u94 94),Z6245,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2427,Z7474,Z2427,Z2427⟩,(R Z3289 u56 56)⟩,⟨⟨Z770,(R Z4918 u14 14),Z770,Z770⟩,⟨(R u30 Z1518 30),(R Z6739 u99 99),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u37 Z2706 37),(R Z7796 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3473⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3810,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z990,Z5211,Z990,Z990⟩,⟨(R u37 Z1960 37),Z7022,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2937 121)⟩,⟨⟨Z498,(R Z4184 u14 14),Z498,Z498⟩,⟨(R u85 Z1187 85),Z5637,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z2294 37),(R Z7269 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z669 u69 69),Z4524,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1382 91),(R Z6461 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2451,(R Z7536 u99 99),Z2451,Z2451⟩,Z3310⟩,⟨⟨Z804,(R Z5058 u14 14),Z804,Z804⟩,⟨(R u27 Z1572 27),(R Z6820 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2762,(R (R Z7833 u52 52) u116 116),Z2762,Z2762⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z859 65),(R Z5093 u14 14),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1631,(R (R Z6880 u52 52) u116 116),Z1631,Z1631⟩,Z2806⟩,⟨⟨(R Z323 u8 8),Z3862,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1079 85),Z5340,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u34 Z2122 34),Z7093,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z554 91),(R Z4300 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,(R Z5869 u56 56),Z1234,Z1234⟩,⟨Z2362,(R Z7368 u99 99),Z2362,Z2362⟩,Z3234⟩,⟨⟨Z728,Z4648,Z728,Z728⟩,⟨(R u27 Z1403 27),(R Z6608 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2519 121),(R Z7664 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z918,(R Z5127 u14 14),Z918,Z918⟩,⟨(R u36 Z1773 36),(R Z6938 u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2853⟩,⟨⟨(R u72 Z396 72),Z3922,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u30 Z1115 30),Z5457,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2194 u44 44),(R (R (R Z7148 u52 52) u104 104) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R Z3074 u52 52)⟩,⟨⟨Z593,Z4376,Z593,Z593⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6138 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2388,(R Z7455 u99 99),Z2388,Z2388⟩,Z3264⟩,⟨⟨Z752,(R Z4716 u56 56),Z752,Z752⟩,⟨(R u85 Z1487 85),(R Z6626 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R (R Z7783 u52 52) u99 99) u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z941 27),(R Z5177 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1895 101),(R Z7003 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2916 57)⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,⟨Z1157,(R Z5568 u56 56),Z1157,Z1157⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z7230 u104 104),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z639 u14 14),Z4464,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u27 Z1362 27),(R (R Z6277 u52 52) u116 116),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2432,Z7480,Z2432,Z2432⟩,Z3294⟩,⟨⟨Z774,Z4960,Z774,Z774⟩,⟨(R u30 (R Z1525 u14 14) 30),(R (R Z6760 u52 52) u116 116),(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨(R u101 Z2729 101),(R Z7806 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3491⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3816,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1006,Z5221,Z1006,Z1006⟩,⟨(R u37 Z1970 37),(R (R Z7032 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z507,Z4204,Z507,Z507⟩,⟨Z1193,Z5692,Z1193,Z1193⟩,⟨(R u101 Z2310 101),(R (R Z7283 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3192⟩,⟨⟨Z701,(R Z4540 u56 56),Z701,Z701⟩,⟨(R u91 Z1387 91),Z6473,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2460 u44 44),(R (R (R Z7542 u52 52) u104 104) u116 116),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3314⟩,⟨⟨(R u72 Z811 72),(R Z5065 u14 14),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1586 91),(R (R Z6848 u99 99) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2778 u38 38),(R (R Z7838 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R Z5100 u14 14),Z883,Z883⟩,⟨Z1652,(R Z6893 u104 104),Z1652,Z1652⟩,Z2824⟩,⟨⟨(R u72 Z335 72),Z3868,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5402,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u34 Z2137 34),Z7113,(R u34 Z2137 34),(R u34 Z2137 34)⟩,(R u121 Z2981 121)⟩,⟨⟨Z560,Z4320,Z560,Z560⟩,⟨Z1238,(R Z5998 u104 104),Z1238,Z1238⟩,⟨Z2371,(R (R (R Z7373 u52 52) u104 104) u116 116),Z2371,Z2371⟩,Z3240⟩,⟨⟨Z733,Z4664,Z733,Z733⟩,⟨(R u91 Z1423 91),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u34 Z2547 34),Z7676,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3386⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3707,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z924,(R Z5140 u14 14),Z924,Z924⟩,⟨(R u36 Z1825 36),(R Z6950 u99 99),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2857⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z4064,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨(R u85 Z1127 85),Z5463,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2209,Z7158,Z2209,Z2209⟩,(R u108 Z3090 108)⟩,⟨⟨Z602,Z4400,Z602,Z602⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6154 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2398,(R Z7459 u99 99),Z2398,Z2398⟩,Z3270⟩,⟨⟨Z759,Z4732,Z759,Z759⟩,⟨(R u30 Z1502 30),(R (R Z6676 u52 52) u116 116),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2618 u52 52),(R Z7788 u99 99),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z971 91),(R (R Z5188 u14 14) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),(R Z7007 u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z481 u14 14),(R Z4140 u14 14),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1174 u21 21),Z5592,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7260 u99 99),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3155⟩,⟨⟨Z647,Z4488,Z647,Z647⟩,⟨(R u27 Z1369 27),(R Z6319 u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2437,Z7507,Z2437,Z2437⟩,Z3299⟩,⟨⟨Z783,Z4983,Z783,Z783⟩,⟨(R u27 Z1558 27),(R Z6771 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2738 101),(R Z7810 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3510⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3823,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1018,Z5244,Z1018,Z1018⟩,⟨(R u37 Z1974 37),(R (R Z7049 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z511,Z4224,Z511,Z511⟩,⟨Z1202,(R Z5734 u56 56),Z1202,Z1202⟩,⟨(R u101 Z2317 101),(R (R Z7303 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3201⟩,⟨⟨Z708,Z4592,Z708,Z708⟩,⟨(R u91 Z1391 91),(R (R Z6570 u99 99) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2465,Z7552,Z2465,Z2465⟩,Z3319⟩,⟨⟨Z816,(R (R Z5069 u14 14) u56 56),Z816,Z816⟩,⟨(R u91 Z1596 91),(R Z6853 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2792,(R (R Z7845 u52 52) u116 116),Z2792,Z2792⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u72 Z821 72),(R Z5075 u14 14),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1615,(R (R (R Z6859 u52 52) u104 104) u116 116),Z1615,Z1615⟩,Z2798⟩,⟨⟨(R u72 Z288 72),Z3835,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1037 u116 116),(R Z5264 u56 56),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u36 Z2016 36),(R Z7073 u99 99),(R u36 Z2016 36),(R u36 Z2016 36)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u27 Z524 27),Z4256,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5748 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2350 u38 38),(R (R Z7339 u52 52) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z720 u94 94),Z4612,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1396 27),(R (R (R Z6587 u52 52) u99 99) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2474 108),(R Z7654 u99 99),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z904,(R Z5118 u14 14),Z904,Z904⟩,⟨Z1657,(R Z6909 u104 104),Z1657,Z1657⟩,Z2834⟩,⟨⟨(R u72 Z382 72),Z3880,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1108,Z5437,Z1108,Z1108⟩,⟨(R u108 Z2155 108),(R Z7140 u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z577,Z4344,Z577,Z577⟩,⟨(R u72 Z1244 72),(R Z6070 u104 104),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2379,Z7389,Z2379,Z2379⟩,Z3251⟩,⟨⟨Z739,Z4684,Z739,Z739⟩,⟨(R u91 Z1428 91),(R Z6619 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2563 u52 52),(R (R Z7770 u99 99) u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z930,(R Z5147 u14 14),Z930,Z930⟩,⟨(R u37 Z1885 37),Z6956,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2900⟩,⟨⟨(R u1 Z417 1),Z4088,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1137,(R Z5504 u56 56),Z1137,Z1137⟩,⟨(R u108 Z2255 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z608,Z4428,Z608,Z608⟩,⟨Z1347,(R (R Z6217 u52 52) u116 116),Z1347,Z1347⟩,⟨Z2418,(R Z7465 u104 104),Z2418,Z2418⟩,Z3280⟩,⟨⟨Z765,(R Z4914 u14 14),Z765,Z765⟩,⟨(R u30 Z1511 30),Z6729,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2646 u99 99),(R (R (R Z7793 u52 52) u99 99) u116 116),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3470⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3787,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u91 Z982 91),Z5196,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z7013 u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,(R u121 Z2933 121)⟩,⟨⟨Z491,(R Z4168 u14 14),Z491,Z491⟩,⟨Z1183,Z5606,Z1183,Z1183⟩,⟨(R u37 Z2287 37),(R Z7266 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u30 Z3173 30)⟩,⟨⟨(R Z665 u69 69),Z4508,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),(R Z6370 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2445,(R Z7533 u99 99),Z2445,Z2445⟩,Z3305⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z5041,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u27 Z1566 27),(R Z6798 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2753,(R Z7815 u104 104),Z2753,Z2753⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3604,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z830,(R Z5089 u14 14),Z830,Z830⟩,⟨(R u30 Z1622 30),(R (R Z6870 u52 52) u116 116),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2803⟩,⟨⟨Z317,Z3859,Z317,Z317⟩,⟨(R u85 Z1069 85),(R Z5309 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2106 121),(R Z7086 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z546 91),Z4284,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u72 Z1230 72),(R Z5847 u56 56),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z7365 u99 99),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3220⟩,⟨⟨Z724,Z4628,Z724,Z724⟩,⟨(R u27 Z1400 27),(R Z6605 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2490 57),(R Z7661 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R (R Z5123 u14 14) u56 56),Z909,Z909⟩,⟨(R u36 (R u34 Z1726 34) 36),(R Z6924 u104 104),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,Z2841⟩,⟨⟨(R u72 Z390 72),Z3888,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u30 Z1112 30),Z5452,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2168 u98 98),(R Z7144 u99 99),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z589 u44 44),Z4364,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1249,(R Z6133 u99 99),Z1249,Z1249⟩,⟨Z2385,(R (R Z7430 u52 52) u116 116),Z2385,Z2385⟩,Z3260⟩,⟨⟨Z748,Z4700,Z748,Z748⟩,⟨(R u30 Z1450 30),(R Z6623 u104 104),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z7774 u99 99) u104 104),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z934,(R (R Z5168 u14 14) u56 56),Z934,Z934⟩,⟨(R u101 Z1891 101),Z6977,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1154,Z5526,Z1154,Z1154⟩,⟨(R u108 Z2262 108),(R Z7206 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z612,Z4452,Z612,Z612⟩,⟨(R Z1356 u94 94),(R Z6261 u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2429,(R (R Z7475 u52 52) u116 116),Z2429,Z2429⟩,(R Z3290 u56 56)⟩,⟨⟨Z771,(R Z4919 u14 14),Z771,Z771⟩,⟨(R u30 (R Z1521 u14 14) 30),(R Z6740 u104 104),(R u30 (R Z1521 u14 14) 30),(R u30 (R Z1521 u14 14) 30)⟩,⟨(R u37 Z2708 37),(R Z7803 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3475⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3811,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z995,Z5215,Z995,Z995⟩,⟨(R u37 Z1961 37),Z7025,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z501,Z4192,Z501,Z501⟩,⟨(R u85 Z1188 85),(R Z5649 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2296 37),(R Z7270 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3179⟩,⟨⟨(R Z670 u69 69),Z4528,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1383 91),(R Z6462 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2455,(R Z7537 u99 99),Z2455,Z2455⟩,Z3311⟩,⟨⟨(R u72 Z805 72),(R Z5060 u14 14),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1580 91),(R Z6821 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2771,Z7834,Z2771,Z2771⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z5094 u14 14),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1640,Z6887,Z1640,Z1640⟩,Z2817⟩,⟨⟨(R Z324 u8 8),Z3863,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5341,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u34 Z2126 34),(R Z7109 u99 99),(R u34 Z2126 34),(R u34 Z2126 34)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z555 91),Z4304,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u72 Z1235 72),(R Z5870 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2365,(R Z7369 u99 99),Z2365,Z2365⟩,Z3236⟩,⟨⟨Z729,Z4652,Z729,Z729⟩,⟨(R u27 Z1404 27),(R Z6610 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2529 121),(R Z7665 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3692,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z920,(R Z5133 u14 14),Z920,Z920⟩,⟨(R Z1791 u33 33),(R (R Z6942 u52 52) u116 116),(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2854⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3938,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u85 Z1122 85),Z5458,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2195 u44 44),(R Z7149 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R Z3075 u44 44)⟩,⟨⟨Z596,Z4380,Z596,Z596⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6139 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2389,(R Z7456 u99 99),Z2389,Z2389⟩,Z3265⟩,⟨⟨Z753,(R Z4720 u56 56),Z753,Z753⟩,⟨(R u85 Z1493 85),(R Z6627 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2594,(R Z7784 u99 99),Z2594,Z2594⟩,Z3441⟩⟩,⟨⟨⟨Z113,Z3758,Z113,Z113⟩,⟨(R u27 Z945 27),(R (R Z5179 u14 14) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1896 101),(R Z7004 u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2918 57)⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,⟨Z1158,Z5571,Z1158,Z1158⟩,⟨(R u108 (R Z2271 u100 100) 108),Z7233,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z640 u14 14),Z4468,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u27 Z1365 27),(R (R Z6278 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2433,Z7482,Z2433,Z2433⟩,Z3295⟩,⟨⟨Z775,(R Z4962 u56 56),Z775,Z775⟩,⟨(R u30 (R Z1526 u14 14) 30),Z6762,(R u30 (R Z1526 u14 14) 30),(R u30 (R Z1526 u14 14) 30)⟩,⟨(R u101 Z2732 101),(R Z7807 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3495⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3817,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1011 u52 52),Z5235,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1971 37),Z7037,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2944 121)⟩,⟨⟨Z508,Z4208,Z508,Z508⟩,⟨Z1194,Z5695,Z1194,Z1194⟩,⟨(R u101 Z2311 101),(R (R Z7287 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3195⟩,⟨⟨Z702,Z4544,Z702,Z702⟩,⟨(R u91 Z1388 91),(R (R Z6477 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2461 u44 44),(R Z7543 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3315⟩,⟨⟨(R u72 Z812 72),(R Z5066 u14 14),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1590 91),(R Z6850 u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7839 u52 52) u116 116),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,(R Z5101 u14 14),Z894,Z894⟩,⟨(R Z1653 u94 94),Z6896,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z2827 u56 56)⟩,⟨⟨(R u72 Z336 72),Z3873,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5404 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z2140 u44 44),(R (R Z7114 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z565,Z4324,Z565,Z565⟩,⟨(R u72 Z1239 72),(R Z5999 u104 104),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2374,(R Z7374 u104 104),Z2374,Z2374⟩,Z3241⟩,⟨⟨Z734,Z4668,Z734,Z734⟩,⟨(R u91 Z1424 91),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u34 Z2551 34),(R (R Z7678 u52 52) u116 116),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z925,(R Z5141 u14 14),Z925,Z925⟩,⟨(R u36 (R u34 Z1831 34) 36),(R Z6951 u104 104),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,Z2858⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z4068,(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨(R u85 Z1128 85),Z5488,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2222 u99 99),(R (R Z7159 u52 52) u116 116),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u108 Z3097 108)⟩,⟨⟨Z603,(R Z4408 u56 56),Z603,Z603⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6156 u52 52) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2401,(R Z7460 u99 99),Z2401,Z2401⟩,Z3271⟩,⟨⟨Z760,(R Z4905 u14 14),Z760,Z760⟩,⟨(R u30 Z1504 30),(R (R Z6693 u52 52) u116 116),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2619 u52 52),(R Z7789 u99 99),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z973 91),(R (R Z5189 u14 14) u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7008 u99 99),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z482 u14 14),(R Z4144 u14 14),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u85 Z1175 85),Z5595,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R (R Z7261 u52 52) u99 99) u116 116),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3158⟩,⟨⟨Z650,Z4492,Z650,Z650⟩,⟨(R u27 Z1371 27),(R Z6320 u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2438,(R (R Z7508 u52 52) u116 116),Z2438,Z2438⟩,Z3300⟩,⟨⟨Z784,Z4985,Z784,Z784⟩,⟨(R u27 Z1559 27),(R (R Z6775 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2740 101),(R Z7811 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3512⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3824,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1021,Z5245,Z1021,Z1021⟩,⟨(R u101 Z1998 101),Z7051,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z512,Z4228,Z512,Z512⟩,⟨Z1206,Z5736,Z1206,Z1206⟩,⟨(R u101 Z2322 101),(R Z7311 u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3205⟩,⟨⟨Z710,Z4596,Z710,Z710⟩,⟨(R u91 Z1392 91),(R (R Z6571 u99 99) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2467 108),Z7555,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3321⟩,⟨⟨(R u72 Z817 72),(R Z5070 u14 14),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1597 91),(R Z6854 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2794,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3599,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z822,(R Z5082 u14 14),Z822,Z822⟩,⟨(R u30 Z1617 30),(R Z6860 u104 104),(R u30 Z1617 30),(R u30 Z1617 30)⟩,Z2800⟩,⟨⟨(R u72 Z289 72),Z3840,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1038 u116 116),(R Z5294 u56 56),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z7074 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u27 Z529 27),Z4264,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5749 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2351 u14 14) u38 38),Z7341,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z721 u94 94),Z4616,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1397 27),(R (R (R Z6588 u52 52) u99 99) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2477,(R Z7655 u99 99),Z2477,Z2477⟩,Z3343⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3661,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,(R Z5119 u14 14),Z905,Z905⟩,⟨(R Z1658 u94 94),(R (R Z6913 u52 52) u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2837⟩,⟨⟨(R u72 Z384 72),Z3881,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u30 Z1109 30),Z5441,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u108 Z2156 108),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z586,Z4348,Z586,Z586⟩,⟨Z1245,(R Z6071 u104 104),Z1245,Z1245⟩,⟨Z2380,(R (R Z7392 u52 52) u116 116),Z2380,Z2380⟩,Z3257⟩,⟨⟨Z742,Z4688,Z742,Z742⟩,⟨(R u91 Z1429 91),(R Z6620 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2574,(R (R Z7771 u99 99) u104 104),Z2574,Z2574⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3743,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z931,(R Z5162 u14 14),Z931,Z931⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6957,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R Z2907 u116 116)⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1140,Z5508,Z1140,Z1140⟩,⟨(R u108 Z2256 108),(R Z7180 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u108 Z609 108),Z4436,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1348,(R (R Z6218 u52 52) u116 116),Z1348,Z1348⟩,⟨Z2420,(R Z7466 u104 104),Z2420,Z2420⟩,Z3283⟩,⟨⟨Z766,(R Z4916 u14 14),Z766,Z766⟩,⟨(R u30 Z1513 30),Z6732,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2700,(R Z7794 u99 99),Z2700,Z2700⟩,Z3471⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3789,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z985,Z5202,Z985,Z985⟩,⟨Z1958,(R Z7014 u104 104),Z1958,Z1958⟩,(R u121 Z2934 121)⟩,⟨⟨Z495,(R (R Z4176 u14 14) u56 56),Z495,Z495⟩,⟨Z1184,Z5607,Z1184,Z1184⟩,⟨(R u37 Z2290 37),(R Z7267 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u30 Z3174 30)⟩,⟨⟨(R Z666 u69 69),Z4512,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1380 91),(R (R Z6388 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2449,(R Z7534 u99 99),Z2449,Z2449⟩,Z3307⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z5053 u56 56),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u27 Z1570 27),(R (R Z6802 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2758,(R Z7816 u104 104),Z2758,Z2758⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z833 1),(R Z5090 u14 14),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1623,Z6872,Z1623,Z1623⟩,Z2804⟩,⟨⟨(R Z321 u8 8),Z3860,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1070 85),Z5314,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2112,(R Z7087 u104 104),Z2112,Z2112⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z548 91),Z4288,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1232,(R Z5848 u56 56),Z1232,Z1232⟩,⟨Z2356,(R (R (R Z7366 u52 52) u99 99) u116 116),Z2356,Z2356⟩,Z3232⟩,⟨⟨Z725,(R Z4636 u56 56),Z725,Z725⟩,⟨(R u27 Z1401 27),(R Z6606 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2499 57),(R Z7662 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R Z5125 u14 14),Z910,Z910⟩,⟨(R u36 (R u34 Z1728 34) 36),(R (R Z6928 u52 52) u116 116),(R u36 (R u34 Z1728 34) 36),(R u36 (R u34 Z1728 34) 36)⟩,Z2842⟩,⟨⟨(R u72 Z391 72),Z3890,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u30 Z1113 30),Z5453,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2170,(R Z7146 u104 104),Z2170,Z2170⟩,Z3052⟩,⟨⟨(R Z590 u44 44),Z4368,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6135 u99 99),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2386,Z7432,Z2386,Z2386⟩,Z3262⟩,⟨⟨Z749,Z4704,Z749,Z749⟩,⟨(R u30 Z1457 30),(R Z6624 u104 104),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z7775 u99 99) u104 104),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3750,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z935,(R Z5171 u14 14),Z935,Z935⟩,⟨(R u101 Z1892 101),(R (R Z6978 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R u65 Z447 65),(R Z4108 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1155,Z5529,Z1155,Z1155⟩,⟨(R u108 Z2265 108),(R Z7207 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z618,(R Z4456 u56 56),Z618,Z618⟩,⟨Z1357,(R Z6262 u104 104),Z1357,Z1357⟩,⟨Z2430,Z7478,Z2430,Z2430⟩,Z3291⟩,⟨⟨Z772,Z4922,Z772,Z772⟩,⟨(R u30 Z1522 30),(R (R Z6744 u52 52) u116 116),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u37 Z2712 37),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3488⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3813,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1000,Z5216,Z1000,Z1000⟩,⟨(R u37 Z1962 37),(R (R Z7027 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z504,Z4196,Z504,Z504⟩,⟨(R u85 Z1189 85),(R Z5659 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2304 101),(R Z7271 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3186⟩,⟨⟨Z698,Z4532,Z698,Z698⟩,⟨(R u91 Z1384 91),(R Z6464 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2457 u44 44),(R Z7540 u104 104),(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3312⟩,⟨⟨Z806,(R Z5061 u14 14),Z806,Z806⟩,⟨(R u91 Z1584 91),Z6823,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7835,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5095 u14 14),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1642,Z6889,Z1642,Z1642⟩,Z2821⟩,⟨⟨Z326,Z3864,Z326,Z326⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5360,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u34 Z2134 34),(R Z7110 u104 104),(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z557 91),Z4308,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1236,(R Z5871 u56 56),Z1236,Z1236⟩,⟨Z2367,(R Z7371 u104 104),Z2367,Z2367⟩,Z3237⟩,⟨⟨Z731,Z4656,Z731,Z731⟩,⟨(R u91 Z1421 91),(R Z6612 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2537,Z7673,Z2537,Z2537⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z921,(R Z5136 u14 14),Z921,Z921⟩,⟨(R u36 (R u34 Z1819 34) 36),Z6944,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,Z2855⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3950,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u85 Z1124 85),(R Z5460 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u108 Z2197 108),(R Z7150 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u108 Z598 108),Z4388,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6140 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2390,(R (R (R Z7457 u52 52) u99 99) u116 116),Z2390,Z2390⟩,Z3267⟩,⟨⟨Z754,Z4724,Z754,Z754⟩,⟨(R Z1496 u94 94),(R (R Z6657 u52 52) u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2613,(R Z7785 u99 99),Z2613,Z2613⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z954 27),(R Z5184 u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1898 101),(R (R (R Z7005 u52 52) u99 99) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2925 57)⟩,⟨⟨Z475,(R Z4132 u14 14),Z475,Z475⟩,⟨Z1168,(R Z5583 u56 56),Z1168,Z1168⟩,⟨(R u108 Z2272 108),(R (R Z7234 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z642 u14 14),Z4472,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u27 Z1367 27),(R (R Z6280 u52 52) u116 116),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2434,(R Z7503 u99 99),Z2434,Z2434⟩,Z3297⟩,⟨⟨Z776,Z4967,Z776,Z776⟩,⟨Z1553,Z6767,Z1553,Z1553⟩,⟨(R u101 Z2734 101),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3496⟩⟩,⟨⟨⟨Z247,Z3818,Z247,Z247⟩,⟨(R Z1013 u52 52),Z5236,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1972 37),(R Z7044 u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2945 121)⟩,⟨⟨Z509,Z4212,Z509,Z509⟩,⟨Z1199,Z5724,Z1199,Z1199⟩,⟨(R u101 Z2313 101),(R Z7298 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3196⟩,⟨⟨Z704,Z4548,Z704,Z704⟩,⟨(R u91 Z1389 91),(R (R Z6480 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2462 108),(R Z7544 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3316⟩,⟨⟨Z813,(R Z5067 u14 14),Z813,Z813⟩,⟨(R u91 Z1591 91),(R Z6851 u99 99),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2790,(R (R Z7843 u52 52) u116 116),Z2790,Z2790⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,(R Z5110 u14 14),Z896,Z896⟩,⟨(R Z1654 u94 94),(R (R Z6897 u52 52) u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2829 u56 56)⟩,⟨⟨(R Z352 u69 69),Z3874,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1095,(R Z5427 u56 56),Z1095,Z1095⟩,⟨(R u108 Z2144 108),Z7116,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z566,Z4328,Z566,Z566⟩,⟨(R u72 Z1241 72),(R (R Z6013 u52 52) u116 116),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2376,(R Z7375 u104 104),Z2376,Z2376⟩,Z3245⟩,⟨⟨Z735,Z4672,Z735,Z735⟩,⟨(R u91 Z1425 91),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u34 Z2558 34),Z7680,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,(R (R Z5144 u14 14) u56 56),Z927,Z927⟩,⟨(R u37 Z1879 37),Z6953,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2887⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,⟨(R u85 Z1131 85),(R Z5490 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2250 108),(R (R Z7163 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u108 Z604 108),Z4412,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1307,Z6185,Z1307,Z1307⟩,⟨Z2404,(R Z7462 u104 104),Z2404,Z2404⟩,Z3274⟩,⟨⟨Z761,(R Z4906 u14 14),Z761,Z761⟩,⟨(R u30 Z1505 30),(R Z6722 u99 99),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z7790 u99 99),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3780,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z977 91),(R Z5190 u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1939 101),(R Z7010 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z483,(R Z4148 u14 14),Z483,Z483⟩,⟨(R u85 Z1176 85),Z5596,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2276,(R Z7262 u99 99),Z2276,Z2276⟩,(R u30 Z3168 30)⟩,⟨⟨Z654,Z4496,Z654,Z654⟩,⟨(R u27 Z1374 27),(R (R Z6333 u52 52) u116 116),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2439,Z7509,Z2439,Z2439⟩,Z3301⟩,⟨⟨Z787,Z4994,Z787,Z787⟩,⟨(R u27 Z1560 27),(R Z6784 u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3514⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z3825,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1027,Z5247,Z1027,Z1027⟩,⟨(R u101 Z1999 101),(R Z7059 u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u27 Z518 27),Z4232,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1212,Z5737,Z1212,Z1212⟩,⟨Z2329,(R Z7312 u104 104),Z2329,Z2329⟩,(R Z3206 u94 94)⟩,⟨⟨Z712,Z4600,Z712,Z712⟩,⟨(R u91 Z1393 91),(R (R Z6572 u99 99) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2468 108),(R (R Z7557 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3337⟩,⟨⟨(R u72 Z818 72),(R Z5071 u14 14),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u91 Z1598 91),(R Z6855 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2795,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27163 ok27163)
