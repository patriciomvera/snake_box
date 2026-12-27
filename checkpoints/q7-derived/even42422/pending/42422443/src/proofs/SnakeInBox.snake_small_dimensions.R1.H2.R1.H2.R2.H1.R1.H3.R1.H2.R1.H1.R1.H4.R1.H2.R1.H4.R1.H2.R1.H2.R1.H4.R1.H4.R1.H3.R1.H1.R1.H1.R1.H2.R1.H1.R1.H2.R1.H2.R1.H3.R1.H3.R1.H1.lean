import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s19026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307490654584856) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 114358605185036) (lf 11745435815) (lf 11745435815)) (lf 14027399305) (lf 14020102025499227619388)) (node (node (lf 9740205143286557491204) (lf 954873085252239432) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62125695688745) (lf 108862389141536) (lf 62125695688745) (lf 62125695688745)) (lf 14430134471) (lf 3195139)) (node (node (lf 10268893331) (lf 12886310976) (lf 10268893331) (lf 10268893331)) (lf 1531963) (lf 130307497681093) (lf 3375413)) (node (node (lf 2214846487) (lf 1117015864433901664) (lf 2214846487) (lf 2214846487)) (lf 96718788228421268288241696) (lf 16174948529) (lf 3260781))) (node (node (node (lf 1204363) (lf 1080971123556745246) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 96766553096206) (lf 92919941079177) (lf 92919941079177)) (lf 5436465223) (lf 16980484285)) (node (node (lf 17985404941) (lf 1008923977362178134) (lf 17985404941) (lf 17985404941)) (node (lf 1080969475564880040) (lf 129753378816036) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 16711950489) (lf 3178765)) (node (node (lf 10330428900450345598996) (lf 123157785346106) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11658630518499585720348) (lf 15503777959) (lf 3522881)) (node (node (lf 53330676293661) (lf 8707502788712033533960) (lf 53330676293661) (lf 53330676293661)) (lf 7121298999747529801888) (lf 8121131093) (lf 3506553))) (node (node (node (lf 4630683653) (lf 126456924831846) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 87970862596116) (lf 97318390243469) (lf 97318390243469)) (lf 1080987069898670280) (lf 70927023743073)) (node (node (lf 1543675923) (lf 1135033563021803622) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675520925844) (lf 114361826410556) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 16980385949) (lf 3408153)) (node (node (lf 6789122479188201341064) (lf 138551887888456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9298023808194401697948) (lf 1639378441399517284) (lf 3342667)) (node (node (lf 1008911880453062808) (lf 107761266884616) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 11953868501719538221060) (lf 16443547829) (lf 13087522846))) (node (node (node (lf 4764803079) (lf 1080971125033140276) (lf 4764803079) (lf 4764803079)) (node (lf 3288719399) (lf 8707800032884510294036) (lf 3288719399) (lf 3288719399)) (lf 14295916741) (lf 141304358904001)) (node (node (lf 83418980840616371656237074) (lf 123155772080156) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120639541) (lf 129755660517446) (lf 8120639541) (lf 8120639541)) (lf 17248821457) (lf 3309861)) (node (node (lf 18143888187405) (lf 7084387479601361141788) (lf 18143888187405) (lf 18143888187405)) (lf 12953575583) (lf 17114652847) (lf 3318163)) (node (node (lf 99517413531813) (lf 8707529812508821061644) (lf 99517413531813) (lf 99517413531813)) (lf 7896134315035445444742) (lf 8389615675) (lf 15033524320)))) (node (node (node (node (lf 286727) (lf 1026927927625547800) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 140746884644876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 876635) (lf 17249050875)) (node (node (lf 110512261243017) (lf 1035937878545055816) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369155863667154984) (lf 140748226822176) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 16711950551) (lf 3318163)) (node (node (lf 10671546515) (lf 16912842876) (lf 10671546515) (lf 10671546515)) (lf 12752224443) (lf 134706081079461) (lf 3359031)) (node (node (lf 105014166282383) (lf 1144052855360962684) (lf 105014166282383) (lf 105014166282383)) (lf 106115691323553) (lf 1153054011597390000) (lf 3441009))) (node (node (node (lf 1597587) (lf 954870334661230632) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 107761669537806) (lf 101716168319113) (lf 101716168319113)) (lf 1712335) (lf 210015311880254)) (node (node (lf 94567463469188) (lf 1144031966183538774) (lf 94567463469188) (lf 94567463469188)) (node (lf 11363716799950966136868) (lf 107763951239216) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1117010369560772760) (lf 3293453)) (node (node (lf 88520954929289) (lf 109964048269376) (lf 88520954929289) (lf 88520954929289)) (lf 106115557187765) (lf 893035) (lf 3227973)) (node (node (lf 10625756967207516225564) (lf 81372987424776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9445602264933327044768) (lf 8389566517) (lf 3375485))) (node (node (node (lf 11074084997) (lf 954870335063883822) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 96766955749396) (lf 130304007577741) (lf 130304007577741)) (lf 131956429430984) (lf 70926889590881)) (node (node (lf 14161191059) (lf 1144046259834699888) (lf 14161191059) (lf 14161191059)) (node (lf 466967) (lf 7674737355146901635140) (lf 466967) (lf 466967)) (lf 138553499271324) (lf 3195163)) (node (node (lf 6107389971) (lf 125359358771296) (lf 6107389971) (lf 6107389971)) (lf 4362592315) (lf 132507057823917) (lf 3293521)) (node (node (lf 811043) (lf 114358336749576) (lf 811043) (lf 811043)) (lf 954873085387358340) (lf 206716776947828) (lf 1597612))) (node (node (node (lf 9597689991) (lf 878307492936286266) (lf 9597689991) (lf 9597689991)) (node (lf 3154436111) (lf 129752305074196) (lf 3154436111) (lf 3154436111)) (lf 2007253) (lf 141304224686305)) (node (node (lf 117110136316053) (lf 109961766567966) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 129756331606096) (lf 3825541145) (lf 3825541145)) (lf 6913040483) (lf 3424553)) (node (node (lf 88521223348365) (lf 900814494748966952) (lf 88521223348365) (lf 88521223348365)) (lf 17114325179) (lf 1144042963649282222) (lf 3375461)) (node (node (lf 99517413499013) (lf 87970325725196) (lf 99517413499013) (lf 99517413499013)) (lf 44535120453701) (lf 16980599003) (lf 15436636262)))) (node (node (node (node (lf 1138821) (lf 1144021517937393688) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 6936642382528994508814) (lf 26940786663433) (lf 26940786663433)) (lf 1925327) (lf 141304224719085)) (node (node (lf 7379454317793297612932) (lf 1144024269602144328) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607919) (lf 103365099356196) (lf 132504104607919) (lf 132504104607919)) (lf 15101239497) (lf 3547567)) (node (node (lf 14429642887) (lf 105565196386356) (lf 14429642887) (lf 14429642887)) (lf 16778772667) (lf 1099008066820260004) (lf 3522871)) (node (node (lf 104464343359630) (lf 9372081002112122585152) (lf 104464343359630) (lf 104464343359630)) (lf 106115557171361) (lf 2056437) (lf 3473779))) (node (node (node (lf 872488965) (lf 1135014319756378152) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 114358739402766) (lf 828755251310133384) (lf 828755251310133384)) (lf 1695887) (lf 2105473)) (node (node (lf 1216014782356905990) (lf 1135030264486920288) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 103916265447573) (lf 114361021104176) (lf 103916265447573) (lf 103916265447573)) (lf 1007707) (lf 3244303)) (node (node (lf 101715631349909) (lf 126456722931776) (lf 101715631349909) (lf 101715631349909)) (lf 106115557138589) (lf 16846266603) (lf 3211591)) (node (node (lf 123708011454623) (lf 87970057289736) (lf 123708011454623) (lf 123708011454623)) (lf 680003) (lf 16980582645) (lf 3539325))) (node (node (node (lf 13221601413) (lf 1080971124630487086) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884109) (lf 7674728321559367811092) (lf 130304812884109) (lf 130304812884109)) (lf 102157552558725185994768402) (lf 70926621089889)) (node (node (lf 46730922074131) (lf 105563317338136) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515671) (lf 9445669822222513602628) (lf 1515671) (lf 1515671)) (lf 70925010214945) (lf 3326235)) (node (node (lf 1270064576834273298) (lf 131956697071716) (lf 1270064576834273298) (lf 1270064576834273298)) (lf 4228341807) (lf 1080994218402152620) (lf 3490133)) (node (node (lf 55528088969251) (lf 140746616209416) (lf 55528088969251) (lf 55528088969251)) (lf 1630279) (lf 206716776947768) (lf 12483387450))) (node (node (node (lf 10134610055) (lf 954870336271843392) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155279) (lf 96767761055776) (lf 105015240155279) (lf 105015240155279)) (lf 16443416725) (lf 141303956250817)) (node (node (lf 7822230220957885309074) (lf 102265856147496) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622761) (lf 2097280) (lf 12416622761) (lf 12416622761)) (lf 8634112179769926238370) (lf 3195179)) (node (node (lf 10805813389) (lf 864790096044884020) (lf 10805813389) (lf 10805813389)) (lf 1581121) (lf 62129722499121) (lf 3408231)) (node (node (lf 8412490009117514285188) (lf 7231970430594467725324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1477224663142154248) (lf 17114816699) (lf 16644595832)))) (node (node (node (node (lf 1138823) (lf 954870333855924252) (lf 1138823) (lf 1138823)) (node (lf 31339370061833) (lf 87970459942926) (lf 31339370061833) (lf 31339370061833)) (lf 1794187) (lf 17249050813)) (node (node (lf 1171595) (lf 1035944475614822484) (lf 1171595) (lf 1171595)) (node (lf 864788446912544936) (lf 108862657576996) (lf 864788446912544936) (lf 864788446912544936)) (lf 14295834777) (lf 3227913)) (node (node (lf 18143619751945) (lf 138550545711156) (lf 18143619751945) (lf 18143619751945)) (lf 68723570860085) (lf 1099008066820014244) (lf 3309885)) (node (node (lf 35736342749209) (lf 5460875831733246869512) (lf 35736342749209) (lf 35736342749209)) (lf 106115288670369) (lf 2056403) (lf 3408249))) (node (node (node (lf 1409392645) (lf 102266124656698) (lf 1409392645) (lf 1409392645)) (node (lf 163834346455074) (lf 129751902421006) (lf 163834346455074) (lf 163834346455074)) (lf 1513271052884099144) (lf 70927023841345)) (node (node (lf 927837190347636870) (lf 1117018065000661092) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134702859460757) (lf 140749300564016) (lf 134702859460757) (lf 134702859460757)) (lf 14698586269) (lf 3178773)) (node (node (lf 101715631349897) (lf 123158724870216) (lf 101715631349897) (lf 101715631349897)) (lf 139101174472861) (lf 62129722712165) (lf 3195211)) (node (node (lf 1008894837821505688) (lf 96766150443016) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1728707) (lf 16980549861) (lf 13087473688))) (node (node (node (lf 1105927) (lf 900827139937992756) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025420) (lf 108861583835156) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 46734814781461) (lf 141304359002305)) (node (node (lf 46732801155093) (lf 98966515908636) (lf 46732801155093) (lf 46732801155093)) (node (lf 104465954029718) (lf 140750642741316) (lf 104465954029718) (lf 104465954029718)) (lf 1843361) (lf 3293473)) (node (node (lf 4093911069) (lf 139654620758136) (lf 4093911069) (lf 4093911069)) (lf 8523341871) (lf 16175161519) (lf 3424599)) (node (node (lf 10773348927598900822020) (lf 6936642381429482881036) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 98530627489893313900199942) (lf 140754200461496) (lf 13423370312))) (node (node (node (lf 13356032135) (lf 1080971125838446656) (lf 13356032135) (lf 13356032135)) (node (lf 12819226767) (lf 103364830920736) (lf 12819226767) (lf 12819226767)) (lf 134704470204565) (lf 9482770506746634698944)) (node (node (lf 2080579607) (lf 125355600674856) (lf 2080579607) (lf 2080579607)) (lf 12953526425) (lf 64328745918533) (lf 3440943)) (node (node (lf 12684861589) (lf 1008911881190768704) (lf 12684861589) (lf 12684861589)) (lf 70922862567473) (lf 16175177937) (lf 3539303)) (node (node (lf 2751782947) (lf 107761535320076) (lf 2751782947) (lf 2751782947)) (lf 114912455614601) (lf 2072701) (lf 17047249022))))) (node (node (node (node (node (lf 155653) (lf 900827138058944536) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 8707800028486463782924) (lf 15503532199) (lf 15503532199)) (lf 936859236700815496) (lf 14020102025499227553852)) (node (node (lf 9740205152082650513412) (lf 963880284506996808) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62126769446953) (lf 114359947362336) (lf 62126769446953) (lf 62126769446953)) (lf 14430036119) (lf 3227907)) (node (node (lf 10671562903) (lf 13423181896) (lf 10671562903) (lf 10671562903)) (lf 4228358203) (lf 130307497681061) (lf 3391797)) (node (node (lf 2214846479) (lf 1135030262943416416) (lf 2214846479) (lf 2214846479)) (lf 96718788228421268019740704) (lf 141303419347121) (lf 3309933))) (node (node (node (lf 1335435) (lf 1144021518340046878) (lf 1335435) (lf 1335435)) (node (lf 97318121824393) (lf 8707655914397899292686) (lf 97318121824393) (lf 97318121824393)) (lf 5436465167) (lf 9445872513900345131196)) (node (node (lf 147336437276676) (lf 1026938375871692886) (lf 147336437276676) (lf 147336437276676)) (node (lf 1080969475564863656) (lf 140748495257636) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 16711753881) (lf 3195149)) (node (node (lf 10330428896601853558792) (lf 136351925076026) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11658900736126696767516) (lf 127008761233574) (lf 3547567)) (node (node (lf 53330676293657) (lf 6936642379230459625480) (lf 53330676293657) (lf 53330676293657)) (lf 9445602264933595545776) (lf 8121131061) (lf 3539321))) (node (node (node (lf 4630814725) (lf 131954482970736) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 7231862348601457147924) (lf 130304007577765) (lf 130304007577765)) (lf 123159329751240) (lf 70927023743041)) (node (node (lf 172051) (lf 1144040762276560998) (lf 172051) (lf 172051)) (node (lf 1098979476296204436) (lf 1540156) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16980287645) (lf 3490073)) (node (node (lf 3959676957) (lf 139651399532616) (lf 3959676957) (lf 3959676957)) (lf 9298023808194401632412) (lf 1639378441600868452) (lf 3178833)) (node (node (lf 1335331) (lf 107761266884616) (lf 1335331) (lf 1335331)) (lf 11953940559313576148996) (lf 16443416757) (lf 11275427880))) (node (node (node (lf 1543626759) (lf 1116999922052169780) (lf 1543626759) (lf 1543626759)) (node (lf 4228259887) (lf 1212436) (lf 4228259887) (lf 4228259887)) (lf 14295916741) (lf 141304358772929)) (node (node (lf 83418980840616371656237060) (lf 136349911810076) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543145) (lf 129755660517446) (lf 4362543145) (lf 4362543145)) (lf 15101206689) (lf 3326245)) (node (node (lf 33537319477269) (lf 8265006121918684200988) (lf 33537319477269) (lf 33537319477269)) (lf 17114341567) (lf 1144046262452797646) (lf 3490145)) (node (node (lf 95119098552453) (lf 7231844329804901122060) (lf 95119098552453) (lf 95119098552453)) (lf 8486430125394151096454) (lf 8523833403) (lf 15033983072)))) (node (node (node (node (lf 286739) (lf 1080971123154092056) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 129751768203276) (lf 1384489) (lf 1384489)) (lf 1486246157188972610) (lf 16980599021)) (node (node (lf 756688309476966532) (lf 1080973874818842696) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524526761) (lf 129753110380576) (lf 97318524526761) (lf 97318524526761)) (lf 15101255833) (lf 3326211)) (node (node (lf 14429642899) (lf 17047060606) (lf 14429642899) (lf 14429642899)) (lf 137451705696443) (lf 130307497435301) (lf 3408183)) (node (node (lf 855771900802154638) (lf 8412724209487914467392) (lf 855771900802154638) (lf 855771900802154638)) (lf 141300197744817) (lf 1007733) (lf 3482023))) (node (node (node (lf 1597603) (lf 1008913530189774888) (lf 1597603) (lf 1597603)) (node (lf 101716705222793) (lf 107761669537806) (lf 101716705222793) (lf 101716705222793)) (lf 14027448463) (lf 17249067259)) (node (node (lf 94568470126730) (lf 1026943873429831776) (lf 94568470126730) (lf 94568470126730)) (node (lf 11363716799950966136852) (lf 107763951239216) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 1117015867118911640) (lf 3326221)) (node (node (lf 10805780631) (lf 117660629778496) (lf 10805780631) (lf 10805780631)) (lf 106115557187741) (lf 876643) (lf 3293509)) (node (node (lf 10625756967207516225560) (lf 8707529810309797806088) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 9445602263833815416992) (lf 7852564565) (lf 3391869))) (node (node (node (lf 13221568645) (lf 1008913530592428078) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 8707655917696434176020) (lf 103915460010125) (lf 103915460010125)) (lf 5839167571) (lf 70926889590849)) (node (node (lf 115458788458643) (lf 1135043458626453624) (lf 115458788458643) (lf 115458788458643)) (node (lf 1396149973103722518) (lf 108864805060676) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 138553096568988) (lf 3244315)) (node (node (lf 1270046982769180690) (lf 136354475212896) (lf 1270046982769180690) (lf 1270046982769180690)) (lf 4362592303) (lf 139104396091565) (lf 3342673)) (node (node (lf 15235063971) (lf 1114120) (lf 15235063971) (lf 15235063971)) (lf 1026930679425286276) (lf 1693423836756607032) (lf 13087653934))) (node (node (node (lf 10134560903) (lf 1080971125435793466) (lf 10134560903) (lf 10134560903)) (node (lf 4228243471) (lf 140747421515796) (lf 4228243471) (lf 4228243471)) (lf 1745045) (lf 141304224686273)) (node (node (lf 117110136348821) (lf 125354929586206) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639529) (lf 129756331606096) (lf 8120639529) (lf 8120639529)) (lf 106993846205060452603936802) (lf 3457321)) (node (node (lf 103914654638229) (lf 1080958479844114472) (lf 103914654638229) (lf 103914654638229)) (lf 12819226783) (lf 1974385) (lf 3391845)) (node (node (lf 125906229502117) (lf 90169349013516) (lf 125906229502117) (lf 125906229502117)) (lf 40136939708425) (lf 16980598971) (lf 16107266160)))) (node (node (node (node (lf 1204357) (lf 94568469520412) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 7231790287708884205582) (lf 31339370061861) (lf 31339370061861)) (lf 1794243) (lf 17249050869)) (node (node (lf 900812294652502150) (lf 963886881576763476) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030833321) (lf 7674728330355460833316) (lf 132503030833321) (lf 132503030833321)) (lf 16711950549) (lf 3383707)) (node (node (lf 1253401) (lf 109963242962996) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 1062975421309026468) (lf 3178813)) (node (node (lf 104464276177038) (lf 9372081032898448162936) (lf 104464276177038) (lf 104464276177038)) (lf 106115557105825) (lf 2007267) (lf 3506547))) (node (node (node (lf 1409359877) (lf 1144021519011135528) (lf 1409359877) (lf 1409359877)) (node (lf 828759099802173576) (lf 1163278) (lf 828759099802173576) (lf 828759099802173576)) (lf 1712209) (lf 70927023841401)) (node (node (lf 1216014783430647814) (lf 1144037463741677664) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 101716973625493) (lf 1441840) (lf 101716973625493) (lf 101716973625493)) (lf 1794259) (lf 3260687)) (node (node (lf 10805780629) (lf 136352327729216) (lf 10805780629) (lf 10805780629)) (lf 139101174472885) (lf 1925347) (lf 3227975)) (node (node (lf 106113677893785) (lf 90169080578056) (lf 106113677893785) (lf 106113677893785)) (lf 811075) (lf 16712114405) (lf 3359103))) (node (node (node (lf 11074183301) (lf 1144021519413788718) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 107762072190996) (lf 846773498580074636) (lf 846773498580074636)) (lf 14430134419) (lf 70926621089857)) (node (node (lf 46731190509587) (lf 125354526933016) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564839) (lf 1605700) (lf 1564839) (lf 1564839)) (lf 193522637217824) (lf 3178785)) (node (node (lf 1286173) (lf 136355548954736) (lf 1286173) (lf 1286173)) (lf 4228341791) (lf 1135039063399415980) (lf 3539285)) (node (node (lf 55528894308389) (lf 7305550241306580729868) (lf 55528894308389) (lf 55528894308389)) (lf 56630687899719) (lf 17249018101) (lf 13087752250))) (node (node (node (lf 11208351879) (lf 963877535526600768) (lf 11208351879) (lf 11208351879)) (node (lf 12819243183) (lf 96767761055776) (lf 12819243183) (lf 12819243183)) (lf 16443416773) (lf 141303419248833)) (node (node (lf 7822230218758660702340) (lf 105564391079976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12416622745) (lf 1876069) (lf 3244331)) (node (node (lf 12684894365) (lf 1135006073687605300) (lf 12684894365) (lf 12684894365)) (lf 70922862583869) (lf 70926083956785) (lf 3424615)) (node (node (lf 8412526037914533249156) (lf 103363488743436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13490512069) (lf 16846250171) (lf 16912572540)))) (node (node (node (node (lf 1204359) (lf 963877533110681628) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145828) (lf 90169483231246) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1925259) (lf 16980549869)) (node (node (lf 1155085) (lf 1080980471888609364) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320616) (lf 114360215797796) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 16711852185) (lf 3260681)) (node (node (lf 31338296188949) (lf 139650057355316) (lf 31338296188949) (lf 31338296188949)) (lf 35738221977629) (lf 1892455) (lf 3350935)) (node (node (lf 53328528793625) (lf 6493893499862860808200) (lf 53328528793625) (lf 53328528793625)) (lf 141300197695665) (lf 1859795) (lf 3424633))) (node (node (node (lf 2483134469) (lf 109964250415176) (lf 2483134469) (lf 2483134469)) (node (lf 163834346553390) (lf 140747018862606) (lf 163834346553390) (lf 163834346553390)) (lf 1513271053890756686) (lf 70927023808625)) (node (node (lf 927837191354310794) (lf 1135032463510175844) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 134702322458773) (lf 107764756545596) (lf 134702322458773) (lf 134702322458773)) (lf 16980336797) (lf 3195157)) (node (node (lf 10805780617) (lf 125357748158536) (lf 10805780617) (lf 10805780617)) (lf 103915996946589) (lf 68727060930661) (lf 3244363)) (node (node (lf 8265006124671624773784) (lf 96766150443016) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1859779) (lf 16980549845) (lf 10470121500))) (node (node (node (lf 1006706695) (lf 954870335466537012) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 108861583835156) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 64327135043605) (lf 141304358969585)) (node (node (lf 46732801187861) (lf 102265050841116) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 114362497499206) (lf 4362543157) (lf 4362543157)) (lf 17248821457) (lf 3326241)) (node (node (lf 1946329101) (lf 139654889193596) (lf 1946329101) (lf 1946329101)) (lf 8523341855) (lf 17114734823) (lf 3473751)) (node (node (lf 10773348927599102173188) (lf 7231790286609372577804) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 98531217785703672605851654) (lf 2056315) (lf 14228217940))) (node (node (node (lf 1122313) (lf 1116999922857476160) (lf 1122313) (lf 1122313)) (node (lf 855780697969049742) (lf 7674728328156437577760) (lf 855780697969049742) (lf 855780697969049742)) (lf 1761367) (lf 9482770504547611443392)) (node (node (lf 1677910023) (lf 131952670539816) (lf 1677910023) (lf 1677910023)) (lf 16711688377) (lf 59930162274341) (lf 3178801)) (node (node (lf 12684861581) (lf 1116998272247857216) (lf 12684861581) (lf 12684861581)) (lf 70922862567457) (lf 16175177905) (lf 3178861)) (node (node (lf 3154452519) (lf 9445615748240659480588) (lf 3154452519) (lf 3154452519)) (lf 13490512009) (lf 70926889607277) (lf 878287699444989976))))) (node (node (node (node (node (lf 286725) (lf 954870333587488792) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 1146892) (lf 15503515811) (lf 15503515811)) (lf 745551) (lf 14020102025498824900668)) (node (node (lf 9740205152083657170950) (lf 1008916280780783688) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369155862660497448) (lf 1310752) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 118211594469526) (lf 3252619)) (node (node (lf 10268893319) (lf 15302230116) (lf 10268893319) (lf 10268893319)) (lf 4228358203) (lf 125909316706469) (lf 3473717)) (node (node (lf 18144022421519) (lf 1080989266438127716) (lf 18144022421519) (lf 18144022421519)) (lf 106115691421873) (lf 132507057660081) (lf 3342701))) (node (node (node (lf 1597579) (lf 107213927809064) (lf 1597579) (lf 1597579)) (node (lf 101716705222821) (lf 103363622961166) (lf 101716705222821) (lf 101716705222821)) (lf 5302181903) (lf 2089087)) (node (node (lf 774704907278172292) (lf 1080981571400237142) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 103365904662576) (lf 1482805) (lf 1482805)) (lf 1008923978503880856) (lf 3244301)) (node (node (lf 10330428900450345598984) (lf 138550948364346) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11658900734477227950108) (lf 1925227) (lf 3178821)) (node (node (lf 10625612834976808796184) (lf 7231790284410349322248) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9445602264933595545760) (lf 8389566565) (lf 3187075))) (node (node (node (lf 9463472261) (lf 138551552737404) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 90169885884436) (lf 103915728511117) (lf 103915728511117)) (lf 131955422773448) (lf 70927023611969)) (node (node (lf 188435) (lf 1117024662070427760) (lf 188435) (lf 188435)) (node (lf 1098981675319459988) (lf 129754989428796) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 138553499271380) (lf 3522841)) (node (node (lf 6107389981) (lf 123159530176596) (lf 6107389981) (lf 6107389981)) (lf 9298010295745849426076) (lf 139104396091627) (lf 3211601)) (node (node (lf 303139) (lf 8707745983091911983112) (lf 303139) (lf 303139)) (lf 11953940565910645915652) (lf 9298276040562678857908) (lf 13087604776))) (node (node (node (lf 4764852231) (lf 1135014320561684532) (lf 4764852231) (lf 4764852231)) (node (lf 3288719375) (lf 129752305074196) (lf 3288719375) (lf 3288719375)) (lf 14295916693) (lf 141304224751857)) (node (node (lf 99516071190675) (lf 138548935098396) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543129) (lf 140750776959046) (lf 4362543129) (lf 4362543129)) (lf 17248821409) (lf 3375401)) (node (node (lf 33537319477261) (lf 8855301933377975222302) (lf 33537319477261) (lf 33537319477261)) (lf 12819325103) (lf 1080992568866095278) (lf 3514795)) (node (node (lf 125905692598437) (lf 7674566187574735667212) (lf 125905692598437) (lf 125905692598437)) (lf 8486466157489704943750) (lf 17114833147) (lf 15301959780)))) (node (node (node (node (lf 9518817198302440767492) (lf 1116999920173121560) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 140746884644876) (lf 26940786663461) (lf 26940786663461)) (lf 1695939) (lf 139105067180221)) (node (node (lf 900803497552822404) (lf 1117002671837872200) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783085) (lf 140748226822176) (lf 106114751783085) (lf 106114751783085)) (lf 14430052505) (lf 3416479)) (node (node (lf 10671546503) (lf 102266258800686) (lf 10671546503) (lf 10671546503)) (lf 137451705696443) (lf 134705543946405) (lf 3424567)) (node (node (lf 87971601760398) (lf 9298276011418640646208) (lf 87971601760398) (lf 87971601760398)) (lf 141300197744801) (lf 811091) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 1026927928699289640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099802173604) (lf 8707745986390446866446) (lf 828759099802173604) (lf 828759099802173604)) (lf 1695943) (lf 17249067199)) (node (node (lf 1171471) (lf 1035951072684589152) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741415444) (lf 8707746005082144538672) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1794139) (lf 3162383)) (node (node (lf 10268893321) (lf 123158187999296) (lf 10268893321) (lf 10268893321)) (lf 139101174472891) (lf 1941739) (lf 3342661)) (node (node (lf 106113677910173) (lf 6051252706886319079432) (lf 106113677910173) (lf 106113677910173)) (lf 565315) (lf 7852564533) (lf 3416479))) (node (node (node (lf 10000375941) (lf 1026927929101942830) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 7231970434992514236436) (lf 130304812884133) (lf 130304812884133)) (lf 6107603027) (lf 70926889525313)) (node (node (lf 1220629) (lf 1144050657881211000) (lf 1220629) (lf 1220629)) (node (lf 1564857) (lf 108864805060676) (lf 1564857) (lf 1564857)) (lf 138553499222172) (lf 3277083)) (node (node (lf 1270064574955225106) (lf 138553498501216) (lf 1270064574955225106) (lf 1270064574955225106)) (lf 4362592287) (lf 139104127590573) (lf 3227987)) (node (node (lf 124255955353763) (lf 129751499767816) (lf 124255955353763) (lf 124255955353763)) (lf 8412670170696942895236) (lf 1693423836756607032) (lf 12080734260))) (node (node (node (lf 11208302727) (lf 1144021520219095098) (lf 11208302727) (lf 11208302727)) (node (lf 11142112670088899641358) (lf 90170691190816) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 16443416773) (lf 141304224555201)) (node (node (lf 6641530511650192507012) (lf 138549069316126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639513) (lf 140751448047696) (lf 8120639513) (lf 8120639513)) (lf 15504023779) (lf 3506473)) (node (node (lf 10805813397) (lf 9298275998224501112872) (lf 10805813397) (lf 10805813397)) (lf 17114325167) (lf 70926084186193) (lf 3539301)) (node (node (lf 6641602578041397330052) (lf 96766418878476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 44535120453641) (lf 17114816747) (lf 16107724912)))) (node (node (node (node (lf 1335429) (lf 107213927710748) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 81373390077966) (lf 26940786647049) (lf 26940786647049)) (lf 1925315) (lf 17249050861)) (node (node (lf 900812294652502148) (lf 1008922877850550356) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132504104607917) (lf 8707745998485074772004) (lf 132504104607917) (lf 132504104607917)) (lf 15101239449) (lf 3178761)) (node (node (lf 13745439023113) (lf 123157382692916) (lf 13745439023113) (lf 13745439023113)) (lf 35738222026805) (lf 1099004218327990436) (lf 3195197)) (node (node (lf 1318945) (lf 7305541231908302716936) (lf 1318945) (lf 1318945)) (lf 141300197728433) (lf 2007251) (lf 3252619))) (node (node (node (lf 2483101701) (lf 107214062059566) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802157192) (lf 129751902421006) (lf 828759099802157192) (lf 828759099802157192)) (lf 62128917192777) (lf 70927023841393)) (node (node (lf 96217938911367) (lf 1035953271707844708) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 129754184122416) (lf 134702591025317) (lf 134702591025317)) (lf 2056411) (lf 3293455)) (node (node (lf 101715094446217) (lf 138551351017536) (lf 101715094446217) (lf 101715094446217)) (lf 106115557073053) (lf 2056427) (lf 3457353)) (node (node (lf 123705863938201) (lf 90169080578056) (lf 123705863938201) (lf 123705863938201)) (lf 1614019) (lf 16712114389) (lf 3383707))) (node (node (node (lf 13221666949) (lf 878304193998700596) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877965025444) (lf 107762072190996) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 8043744303020015894674) (lf 70926620958785)) (node (node (lf 29139004497941) (lf 138548666662936) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564823) (lf 129755526299716) (lf 1564823) (lf 1564823)) (lf 1843409) (lf 3211553)) (node (node (lf 2214830101) (lf 139654083887216) (lf 2214830101) (lf 2214830101)) (lf 8523341883) (lf 1135037413930598572) (lf 3359063)) (node (node (lf 10773132748219717271556) (lf 78074720927756) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 56630687948871) (lf 16712114361) (lf 12886040640))) (node (node (node (lf 13355835527) (lf 1008913531800387648) (lf 13355835527) (lf 13355835527)) (node (lf 11879702671) (lf 7231970441589584003104) (lf 11879702671) (lf 11879702671)) (lf 14295802005) (lf 9482770506747171700928)) (node (node (lf 7822230220957683957892) (lf 109962437656616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16711622837) (lf 59930162520133) (lf 3260715)) (node (node (lf 103914386137229) (lf 864793394579767354) (lf 103914386137229) (lf 103914386137229)) (lf 35738356162593) (lf 1657395039200706608) (lf 3457383)) (node (node (lf 8412526040113556504708) (lf 7305793435686459179020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 110514274869385) (lf 16846119099) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 1116999920441557020) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145800) (lf 8707601871202370748430) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1053962173398139018) (lf 139104664527037)) (node (node (lf 147336437276676) (lf 1135023667417153620) (lf 147336437276676) (lf 147336437276676)) (node (lf 1080961229026328744) (lf 8707800041680603316260) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 16711950537) (lf 3293449)) (node (node (lf 31337759285257) (lf 105565599039546) (lf 31337759285257) (lf 31337759285257)) (lf 68723839311925) (lf 196819494387750) (lf 3375425)) (node (node (lf 53330676293663) (lf 6936615357632695353352) (lf 53330676293663) (lf 53330676293663)) (lf 141300197695649) (lf 137455329886418) (lf 3449251))) (node (node (node (lf 4630618117) (lf 116561320181844) (lf 4630618117) (lf 4630618117)) (node (lf 163834346553378) (lf 7674566191972782178324) (lf 163834346553378) (lf 163834346553378)) (lf 1513271053890756680) (lf 70927023808609)) (node (node (lf 7600842271574514024582) (lf 1144039662764933220) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 846777897163456660) (lf 108864268189756) (lf 846777897163456660) (lf 846777897163456660)) (lf 16980386005) (lf 3227925)) (node (node (lf 12416458905) (lf 131954818023496) (lf 12416458905) (lf 12416458905)) (lf 7084401006900703232156) (lf 1639371844329750628) (lf 3260747)) (node (node (lf 1008911880453079196) (lf 7231970428395444469768) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1613893) (lf 16980549813) (lf 13087506460))) (node (node (node (lf 1543577607) (lf 1008913530995081268) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 114359142055956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1531287650685304852) (lf 141304358969537)) (node (node (lf 83417800140907063963435012) (lf 105563585773596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639465) (lf 8707800060372300988486) (lf 3825639465) (lf 3825639465)) (lf 15101206689) (lf 3195173)) (node (node (lf 4093878293) (lf 8412426952121298173980) (lf 4093878293) (lf 4093878293)) (lf 12953575611) (lf 16175128751) (lf 3490135)) (node (node (lf 95119098552483) (lf 7305577262904345001996) (lf 95119098552483) (lf 95119098552483)) (lf 127008023060679) (lf 8523849851) (lf 14228676692))) (node (node (node (lf 40134926082057) (lf 1135014321366990912) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 107762877497376) (lf 1450033) (lf 1450033)) (lf 188022327492630) (lf 9482761497348356702400)) (node (node (lf 5838675991) (lf 139649252048936) (lf 5838675991) (lf 5838675991)) (lf 12416524441) (lf 64328208785445) (lf 3211569)) (node (node (lf 846764701413179532) (lf 1135012670757371968) (lf 846764701413179532) (lf 846764701413179532)) (lf 70922862469153) (lf 17248952529) (lf 3195245)) (node (node (lf 6912548903) (lf 108861046964236) (lf 6912548903) (lf 6912548903)) (lf 14027399365) (lf 70926889492541) (lf 878297595049787416))))) (node (node (node (node (node (lf 155655) (lf 1008913529116033048) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 129751768203276) (lf 15503581351) (lf 15503581351)) (lf 876623) (lf 141304224768237)) (node (node (lf 9740205152083657170948) (lf 1026930679290298440) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1369155863667154990) (lf 129753110380576) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 15101255881) (lf 3293443)) (node (node (lf 14429659287) (lf 16644407416) (lf 14429659287) (lf 14429659287)) (lf 499771) (lf 134706081079493) (lf 3522869)) (node (node (lf 88521357582479) (lf 1135043457082949752) (lf 88521357582479) (lf 88521357582479)) (lf 106115691421857) (lf 141303419117745) (lf 3285391))) (node (node (node (lf 1335443) (lf 900827139132686376) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 7305793436785970806798) (lf 97318121808009) (lf 97318121808009)) (lf 14027448519) (lf 1720445434923532350)) (node (node (lf 85771370446980) (lf 1135024766928781398) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661720085) (lf 103365904662576) (lf 33538661720085) (lf 33538661720085)) (lf 1117015867253227672) (lf 3260685)) (node (node (lf 10330428900450345582600) (lf 139650460008506) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11658900736126696718364) (lf 8255283307) (lf 3195205)) (node (node (lf 10625756950164884652056) (lf 81372987424776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9445602264933595480224) (lf 8389566549) (lf 3219847))) (node (node (node (lf 10000343173) (lf 878300895061114926) (lf 10000343173) (lf 10000343173)) (node (lf 130304812916909) (lf 96766955749396) (lf 130304812916909) (lf 130304812916909)) (lf 131956429430990) (lf 70926889590897)) (node (node (lf 10134659219) (lf 1135039060579942512) (lf 10134659219) (lf 10134659219)) (node (lf 466983) (lf 140750105870396) (lf 466983) (lf 466983)) (lf 123159933780124) (lf 3162395)) (node (node (lf 6107389983) (lf 138552693194836) (lf 6107389983) (lf 6107389983)) (lf 9298023808193998979228) (lf 139104396091621) (lf 3244369)) (node (node (lf 319523) (lf 108860778528776) (lf 319523) (lf 319523)) (lf 1026937276696404162) (lf 2039929) (lf 1409163))) (node (node (node (lf 4764917767) (lf 1144021519816441908) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 140747421515796) (lf 26941189316623) (lf 26941189316623)) (lf 1745093) (lf 141304224751809)) (node (node (lf 99516339658901) (lf 105563719991326) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120705081) (lf 1704016) (lf 8120705081) (lf 8120705081)) (lf 141302345375905) (lf 3408169)) (node (node (lf 33537050976269) (lf 837764099965665320) (lf 33537050976269) (lf 33537050976269)) (lf 12819325087) (lf 1144046262452601006) (lf 3309923)) (node (node (lf 125906229469349) (lf 87970325725196) (lf 125906229469349) (lf 125906229469349)) (lf 1646665) (lf 16980599019) (lf 15302418532)))) (node (node (node (node (lf 1106053) (lf 1135014318682636312) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 9445795892225754628108) (lf 22542605918217) (lf 22542605918217)) (lf 1794255) (lf 16980598973)) (node (node (lf 900812293645844612) (lf 1135017070347386952) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751783081) (lf 96768029491236) (lf 106114751783081) (lf 106114751783081)) (lf 16711868569) (lf 3514795)) (node (node (lf 14429708439) (lf 102266661453876) (lf 14429708439) (lf 14429708439)) (lf 16778756283) (lf 1099008066820260036) (lf 3506487)) (node (node (lf 104464343359638) (lf 9372062987713613070400) (lf 104464343359638) (lf 104464343359638)) (lf 106115557171377) (lf 1666398940121808978) (lf 3391859))) (node (node (node (lf 1089541) (lf 1080971124227833896) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 108861181181966) (lf 792726454291169416) (lf 792726454291169416)) (lf 13893165199) (lf 140754603163838)) (node (node (lf 1215997190170861574) (lf 1080987068958376032) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 103916265447589) (lf 108863462883376) (lf 103916265447589) (lf 103916265447589)) (lf 745555) (lf 3211535)) (node (node (lf 88520954912905) (lf 125357211287616) (lf 88520954912905) (lf 88520954912905)) (lf 103916399599773) (lf 15906726115) (lf 3162439)) (node (node (lf 123705863954589) (lf 87970057289736) (lf 123705863954589) (lf 123705863954589)) (lf 581699) (lf 7852433461) (lf 3441021))) (node (node (node (lf 11074117765) (lf 1035935128356700206) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 103364025614356) (lf 130303739076749) (lf 130303739076749)) (lf 6107619411) (lf 70926889394241)) (node (node (lf 29138736029715) (lf 1144052856904466556) (lf 29138736029715) (lf 29138736029715)) (node (lf 1515687) (lf 114362363281476) (lf 1515687) (lf 1515687)) (lf 1843297) (lf 3293467)) (node (node (lf 1270064576834289692) (lf 139653010145376) (lf 1270064576834289692) (lf 1270064576834289692)) (lf 8523358271) (lf 1135039063399416036) (lf 3391829)) (node (node (lf 1351717) (lf 129751499767816) (lf 1351717) (lf 1351717)) (lf 1026937276495052932) (lf 206716307144760) (lf 13087703092))) (node (node (node (lf 13355786375) (lf 900827140743299136) (lf 13355786375) (lf 13355786375)) (node (lf 11879702695) (lf 90170691190816) (lf 11879702695) (lf 11879702695)) (lf 14295802005) (lf 141303956250849)) (node (node (lf 7822122132367603810436) (lf 11544100904) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526453) (lf 1933420) (lf 12953526453) (lf 12953526453)) (lf 15504007331) (lf 3162411)) (node (node (lf 103914654638221) (lf 837768498280611892) (lf 103914654638221) (lf 103914654638221)) (lf 17114325151) (lf 70926084186161) (lf 3359079)) (node (node (lf 8412526040113757855906) (lf 96766418878476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 44535120437257) (lf 17114816731) (lf 16644137080)))) (node (node (node (node (lf 1597573) (lf 878297595318222876) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 8707529813608332689422) (lf 31338833158153) (lf 31338833158153)) (lf 1925339) (lf 141304224653501)) (node (node (lf 1155211) (lf 1026937276360065108) (lf 1155211) (lf 1155211)) (node (lf 132504104607913) (lf 108862657576996) (lf 132504104607913) (lf 132504104607913)) (lf 16711852233) (lf 3211529)) (node (node (lf 18143619768329) (lf 131953475846196) (lf 18143619768329) (lf 18143619768329)) (lf 68723839311931) (lf 9003074083391570215076) (lf 3277117)) (node (node (lf 18144022470681) (lf 76974940848136) (lf 18144022470681) (lf 18144022470681)) (lf 141300197728417) (lf 2056419) (lf 3375481))) (node (node (node (lf 4630585349) (lf 107214464712756) (lf 4630585349) (lf 4630585349)) (node (lf 163831125229602) (lf 140747018862606) (lf 163831125229602) (lf 163831125229602)) (lf 1513262256791076936) (lf 70927023841377)) (node (node (lf 927828394254614662) (lf 1080989267981631588) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996881045) (lf 129754184122416) (lf 103915996881045) (lf 103915996881045)) (lf 16980386011) (lf 3326223)) (node (node (lf 10268876937) (lf 139650862661696) (lf 10268876937) (lf 10268876937)) (lf 139101174472877) (lf 1941613) (lf 3162443)) (node (node (lf 123708011454621) (lf 7231916385199915925512) (lf 123708011454621) (lf 123708011454621)) (lf 1630403) (lf 16712114357) (lf 10201686040))) (node (node (node (lf 13221798021) (lf 878307492533633076) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 8707745989688981749780) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1744981) (lf 70926084087873)) (node (node (lf 46731190542357) (lf 86871887822876) (lf 46731190542357) (lf 46731190542357)) (node (lf 1368215) (lf 129755526299716) (lf 1368215) (lf 1368215)) (lf 2105569) (lf 3277089)) (node (node (lf 2214830093) (lf 138555109113976) (lf 2214830093) (lf 2214830093)) (lf 4228243487) (lf 1135039063399366828) (lf 3408215)) (node (node (lf 10773348921001831055364) (lf 5903624713299868942348) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 98531217821735768226848834) (lf 17249018041) (lf 13087801408))) (node (node (node (lf 13355901063) (lf 1026927930309902400) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 103364830920736) (lf 11745419407) (lf 11745419407)) (lf 16443416725) (lf 9482770506747171569856)) (node (node (lf 7822230220957885309060) (lf 123156577386536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953526441) (lf 55531981545509) (lf 3309867)) (node (node (lf 10537312397) (lf 1135009372222488634) (lf 10537312397) (lf 10537312397)) (lf 35738221944865) (lf 17248952557) (lf 3506535)) (node (node (lf 8412526040113757855876) (lf 7674728317161321299980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14027399367) (lf 9372081034554964132026) (lf 17046790270)))) (node (node (node (node (lf 1597575) (lf 1008913529518686238) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 96766553096206) (lf 97318121824421) (lf 97318121824421)) (lf 1695823) (lf 16980549821)) (node (node (lf 17985282052) (lf 1144030866671910996) (lf 17985282052) (lf 17985282052)) (node (lf 1080969475564880044) (lf 1343524) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15101141145) (lf 3326217)) (node (node (lf 10330320810210796666888) (lf 109963645616186) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723839311901) (lf 15504007367) (lf 3440961)) (node (node (lf 53328528777241) (lf 78074452492296) (lf 53328528777241) (lf 53328528777241)) (lf 141300197630113) (lf 8389599349) (lf 3473785))) (node (node (node (lf 2483200005) (lf 125357413204068) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 87970862596116) (lf 103915728511141) (lf 103915728511141)) (lf 132506252353737) (lf 70927023808577)) (node (node (lf 1204243) (lf 1080990367493259366) (lf 1204243) (lf 1204243)) (node (lf 1098981675520925860) (lf 108864268189756) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 15101239453) (lf 3375385)) (node (node (lf 12416393353) (lf 136352864600136) (lf 12416393353) (lf 12416393353)) (lf 9298023808194401697964) (lf 1639378441600868458) (lf 3293515)) (node (node (lf 1008911880453079192) (lf 103363220307976) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 55531042054213) (lf 16443547861) (lf 10604339230))) (node (node (node (lf 2617319431) (lf 1026927929504596020) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 114359142055956) (lf 1433647) (lf 1433647)) (lf 1745107) (lf 141304358904033)) (node (node (lf 83418980732527781374738436) (lf 109961632350236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825639449) (lf 1622086) (lf 3825639449) (lf 3825639449)) (lf 17248821409) (lf 3227941)) (node (node (lf 4093878285) (lf 1116987276057837596) (lf 4093878285) (lf 4093878285)) (lf 12953575599) (lf 17114734767) (lf 3539287)) (node (node (lf 99517413499043) (lf 81373255860236) (lf 99517413499043) (lf 99517413499043)) (lf 127007083520135) (lf 8389615707) (lf 14362894422))) (node (node (node (lf 9740061028098481635332) (lf 1144021520621748288) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416622121) (lf 107762877497376) (lf 35737416622121) (lf 35737416622121)) (lf 1540278906820018198) (lf 3162371)) (node (node (lf 5838725143) (lf 12483657786) (lf 5838725143) (lf 5838725143)) (lf 16711622825) (lf 13134604257418382426148) (lf 3309873)) (node (node (lf 1302559) (lf 1117002670294368328) (lf 1302559) (lf 1302559)) (lf 96716463925156082222497824) (lf 17248952497) (lf 3244397)) (node (node (lf 6912598055) (lf 8707754992490189996044) (lf 6912598055) (lf 6912598055)) (lf 13490495625) (lf 114852675792889672658419772) (lf 878300893584719896))))))
set_option maxRecDepth 524288 in
private def p19026 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c29f85fd15e12fb65fe8a8506ee09f420f84470afa2fb25edc09717b530261bb83071239165e2cb85350a4615a2603c937125a18f449945eb816e02ec00f85ea92030ddc13e8900980b044c15280f28f3b0ddc14347738f3a1dca0dec1bd03720be41d14c0382a2002c11e478f8f1e163a600c3070e2710143894bff803a07c25f8c15917e11c4e191814f16061c4a5fecadf08422b9a3bec77d0f4e1d1235dc697010f1e9c35d4085810e00040424bf7822606fa231c3b5098a11cc2318bf68d7b1e5435e4bfb8d96030c0a84bf98f4a1c923acc79d0eb12f6604b817117b11b1e08c8bdd034a1b1c3d286d297b32f645e346db8e361b6a5fbc41d17eb14d4299859c97e7026405d4bf186ee06a25f7c46b09992fb61d3890184b224025f5c0c301b92fa626e844296f713745bd45eb8ab21072185c5eb06152f9e1dd859c97cb011405347158f4e1c525f1c2f907412f461838bd106461bbc3d2871297a3101c5e84be1964e1dea368c6d10a7e1c6c3c24bdf89ce2d925eec40517392f6e0538bd98156013c12a478780d22cba3c0c78106461c5e3c387168d571c6c35546d78f0e1b5a5ebc46b01e52f561bb8159060e0c8a5e5c09917952f4e203825f17a30c1c11d4bcf8b76188a5e4c09717912f3604c8bc8979702dc0078bc6979301a405b4bc781322f160b880a6978700c404f4bc1880e2ee25dfc4cf09912e5e0ad8b96977b0a940f94bbb8062020a5cac1571762030c5ca46cd8f0e1b325dccbb7013d0e7623780ee871b0e341ce82d8976f2bfc29f4bb5965e157449e46ff8ec21bfa5c9c03d17252ece02a847507912ec601c816101392ebe0c3818905b12eb60fe8af2975700e40518aff0a792ea63b08782879b012c1ff83cc974f177431a86269743039c5cfc2f305812d962be844695fb071457e4b5781322a9616882cd03251d063a0840a94e31c9c3a247f7807a1c1e04f84370b9b1aac38d874a86cf0d9c184441b94e213643f9841b157210643f085cd0c6e0bec3fb836307461c1c26447ab813e1a9404186998f2a1a622e6c7ef0c921f8220dca71072e2d5c20d80970fe61f445b28ba1035a1efc3d583190f9a1f1c129825903d6153c33885cd0fdd1eae1cb8aa48b9b167c1cb8b570fa2178431881430f7606cc3db82ed0b9a1e643d687ab060e18025b2cb570fa206dc0d887bb02861efa538cb9f14e11ece5b287b2974b1e9c3be4ba386c619841d44ba1883213225cfcb9f0f7e06545b147b58f6a1eca5cfc0990306287a5cec0c302992e6e5c8809e97331abc393c7a70e4d2e5e061809d172b053458186a0972702741e08b918d561c6c3964b8f8e661e5435847218e421c8c3d84b8d826e02325c5c0d914d52e2606c82aa970f025c4f34b678faa2d9c3f742038406148a5bfc35f16fd2e1607f844b08fd2e0e0c882aa970318bc16a848496ff0804147827a803300640088b7d827602325bdc40108852de622f859c96930bfc5a44b7786da15925bac2d3059a08ca5b9c2f706c60a5c1d14b718832131a5b7c2d304592db617f85d89623086c1658b110dc91c1e19a87c68d231a44383474f8f5a1d3a5b5c0ff15f12da65b0812296cf18fc3fb4b398bca2ce25b2c7b50f2d2d7e1758b5e96c702640c645f18be20c423cdc097052a096404b802300220a542a481f304a51c7e38f879d0f352d8634787a096bf0874375c5cf0dd61e2c3cf4b5d85de0b020c8c7030f31062e081836f031506360c682d503212d6e1838a7696b313542634b5786ba0c223c6c08b08051d6e3ad87758f161dd2167c5b316a60b3c2ec46c18b6e0bd42ec46938d261e342c746bf8eaa1afa346c6c10d1a1d3c22e4b558e061b025a9c4ed0a451c0e3d687028e131a4c38482ca96a31c7c374c79d0dd11dbe3da876e969f01f44d44b4d82422d2e1658b110d7d2d262d885d8968f1794317471d8b820b0a1bfc71d06fd1b0e13782d88d1f1a3c3614b458be216725a1c13701212d063b787b50dc92cfe294853e8eab1ed43aa451989b204cc0b681c08a2717ac18743ab8a26164c28c43a787560b341d34b3d82e201440534b3b8b7e143a59cc663166f0d8c317439b809e2ca20b4c169012e0134053438b87360e2c16c40a9812e093c02780a88eff1dfc394c7950e512cd617b823305a60e8a386c04d02ee029a37cc051079509b613682cb0df21e7438643e3876e0f8a599c09700a202a2598c2f705fa06fa11ac241015108be11782cf04692cbe04c80b8965b00ec04f82850d461e9c37e4b2b813202dc05c808f011a043c1b582fd06d106be0d7818e9653025c0544b278f4a1bba342c09f0d4a1a1439483c2964b0eb427d83c28def0eb427d804307851a2634486f6964714b420e4b2180860eb41e181d9163f1cac370c7610dc11bc63d386f096032c043784afd80762bf404f4b1d808608541f58b1b80c2020a58cc2fd04592c5e23e858f0eae1eb43c7472f8f4a1cba36ec6dd0f4e1a5a58ac5290a792c4e165870116231ed43844b0f844e023a586c6ef0f4a1a82585c06501652c262148444960f02cc2038238960b1a84356c7a50d5904a609482d896071e943634b018f4e1aba57fc7830ec21aa257ec1d70dbf1a943ca86de95f710ac05c47638eca1d8a57cc44b08f90da610182d8861b0da42f8830c95ef10c405e4af589d213fa579c4e90a39) (ReplayFast.packedGroup 6 0x16c63586970d2a1b243568c72990f060c5884c8588ce0fcc3c14c838e520f0209fc13f025a0b62288c5b90a2109de13b827905b102f60bf80bc9903135c2624c4382c2310c6354c7f886202da63ec4af096211743a6858e968307f45a08bac98f7112c23e845d0e9e1d5a63cc7090dca0872586c529047a2c34050475f8e221d7a632c3b718c91ace36b86b29687011c5a14c778092023263ac07905b131ce0c18bdd97ba02c2638c04708d604dc0774b0580ca10940c18157160a02c223bc61b08ee132a637c05b010131b662e809c98d704640404b8f87b62e3c0584b0784ca07145834c698d121a1a633c24f009e0292632c52d181d318e12480aa98b7316c5854c6185ee08b25e6c43101722ebc5e64b2b88622caa62fc09f18bb2e441e14c5b8d5e3166351809e8a6314c4297859c98af261c2ce8531083931561da841c98a72d4c2b24c5189021152627c20b01050e7602a839c989b082c0fb4c41819211521e5c50b079503de10a8c4103ed03c607b801301e1312e10a8c4997861bbc5dd4c478c161672622c54f0bd7186c30589870bd61672621c6ef01391eb629682430f5931063778bc29813015c2858c08987f10c45e446118c22167261ec009016504e61218138987730d461cc6af0d46028261bc67f18552c1658280a2986b09945854c33961a08e2618c0b700e20b62617c52d0f5b15ec2a8446d8a6214bc230846d0b3904e6024857b044e0a741c482a304de1eb4094c139025130b639686ab013930ae350809c8d971a0c365814a9853155426183ce984f00240574c25809e0904052468b8d161cb2086c109021a00b2611c0511811308600d808c983f071411c4bf786e22fda3a0c529038a1a2c3a04c1398260f0a5e5c4311795307609d809297b72f6c0454c1b80a2029a60cc73f0ee13046217807504be02f25fec39f0afe0a825f6c5050a1a1672276c5b309da1442098c05302612f7e024822701152ed6018809c972f015423a83ce965709d45974b1180b602c23d6cbfd01151e9e21683e08f4b09d43cac43117e51e4e02d80b28f2310bc03a80bc8f1f001c0584223844608ac16c478b885e01d405b476b80b61a8435680b28ecf00c4588476588622ed23b0c06916551b1e0aa86c68d0b00f4342475d80722e5a04ac42101291c8e1d68bec8e3710a45ef46cf88621b3a11ac09704690f061d683c0878b0eb41e243c3875a0f0a1ebc3af07ad0f6e1d783da87b30ebc1ec46c58e461b12345c71b0d151b8e38d86e28d6f1c6c35b47378f4e1cda006c7a700191d463b2875c8e9b1d943a847358f161cd239fc7ad0f1d1cf63d6876a89d71d8427547198ec21c62228c79508a11a0e3ca86828e671e54399470b8f4a1c2a33fc7a50cfd163e3c9858e8e771e442c744eb8ece13aa228c74d08a1102e39e840a8e731cec20547378e72102a387c73f08151c2e39b840a85971c3c16546818e160b2a006c68100191a2e345800c8d0f1a1c00646838d06003233fc67f00192c2e2128b0a879b0ed41e64ba786b22e9a5b9c66116e50f961db83e495ef026457b40bd813202f222ac3b908a902ae04b80aa814b025c05243e1876e0f82278c3bb09e10f1e1da83c6879f0ed41e740b7813202da57dc09915f5029e04b80a697670ed460840b9886202e25a4c3b5176519963328b488e1b025c38646f9876a1be260bc06f025e011c60ac3fb011904c616c8131056603b2609c7270d2d304602b84730a1a0f3a607c42d0839261e25a8986981b0edc1f98bb29817103c2634c09876a119c1e74c01886209d42b243c980960ed423383ff07912f460978bd097fb0e645ed4bf980ca0ebc34b86af0e62020404180b101660f6407e835703f62c425f6c03d09f61a125f2c6970d5e0204058811302fe06e25edc06b17b50e261c4827305412f6e03682d897a32f440774bc5812e2f12588cbbb01020ba45884bd9895a13125e8c01b01152d065a0821a967b1dfc29e4a89812e05c45f249cd87d200f44e684388d3f1c6c34f49e5812e2cf24e6c7450d46027204ac3ed0871024e049800f012926261da846700ae0f220fbc061177507be0fb801503dd02e604c807304ee02e24c3c4b30b3902ee05d8ae7084215c4570492b82b2057c4f2471185961c8c38846c98f4e1b22468c02701e51e0e1da83c8817702ec56146ef8d2e1a8e3d386a28bdf079411745eb877210721e5c3b500ae0f2a1eac37d158d02ee56f80bb084a28ca05dc27d0176054c5ed815f140902ee5fe80bb07a906f62f7862e81772bbc20f84dd088e15f405d817f15e20de42fe8c008177107c13e8bd9013202ec2f582790abe09640de84bb15e209f41bc85fd12fa26244c183a30c7a0bec4c346d997f21bba368c069008e022a367c62d04f2159a1eac3d502b22a121eacbfd09aa0f522f5c0990bd50f5656f842514662b7c5fe827d083e2fb45ed8177088e110c2be83a711a205fc1ea8a8714ca0ddc363840113990f560bf857d083e1b441bb83d50f0e1e0c36787610db2069408c8a6287ab15f40bf86d106ee09e42ae818f021e0f52367c7830ec21b3c5ee89a687ab24c41ea892a8da3101c51f8a8917ba17f436848d184fa107c223857d074e110c04c80bb04be09e42ae830911a2302454348d197a20ddc473892d1262066c1ea88d1091a24aa5e8ca8906f217f45e84783880e)) (q (ReplayFast.packedGroup 6 0x3c5ff4d2d80de0f8a68ac4271a2934ae05f80829a531a2411e4d2785e20af2692c2b703d9348e13280b29a43089c1514c638a12140c2ce47118842318a1a9c3530e211c3e29681bd0839102e294830708161c3c366868902a2002c66240ab84a202aa68fc37705110b262008045084e32bc164477d8efa14f268ec03707de0f02666c787192a333268dc03d0781346623383c68a4f13a42938c1915e532a66548af2888313542204545882e15142654d17884e135468ac3f7088532ae03083da98eb2c4c65842c987f2110a136c26d0479049e16f8caa823f049c164811e80ef01dc63a42d785ae08ca3d1c7a30b9d344e5758d1187d22b8a687c3ef00b6108c35086a50d5a1a6405980b1010633fc07c835703f62d361748b4c9a1b01441e74d0b80c20fac0404d0980be1c22468c05311a207d2375c6eb04351176225845c981f0edc6074d0780ea10bc1f04d0583a60c9a681c05301e6009c0f94949884a324221bc423086d25160b3809c927324e44a283bf129134060b880aa99d305e40784bed8b42172a4beca1b145613ec51c40a582f602924bbcbed12eb015c1e7497384861eba4b8c0c3007233a40a8496f92de25f44b9831512ed25be4b78975063225c24b7c317063a25ba673c30d0acd304e01b8c1319fd03a60748ce699ff0fbc01b808099fb00f404f4cfb884602ca67cc17319ef18642664cf582a61332679c743087133c63518745087133be2bb87ae98db00f46364ced8e520f0a675c10b005933a636686a70145339e2e182c2815f016c057421d869609fc0fd821c99cb108c21c4ce380820f02670c9a914aa0fbc52f47638b461d8a3d8c6910f61337e01e8b9b07813376210843899b7016c0414685875a1a125cccb9916150f7624283dd09553366214857d0881335e3c7814c99ab14e43854cd3808a0232668c6a50d461ca43a283c1086e115c26784cc999f01941ed4c2784ca0a1c37e86fb0de21ab46138c92991305546444b19811a023c1008b18999b02340478201027d32360228c8c999710ac2214cc982f609140554bb7976e028a648c06507b10fd602583f51921331e272839703813316294823c998701841ec4c7394e20f025a8c03d01391ae608c81550186037c35c86ad160631ca10ec2e30439123e1fd8091091e0f822f4c6c103d90e0e03e8b5e843b08745a883828bcf179c2f4841c99830d643134cbf84f206245f94cbd87d210da65dc3ad07de1a1265cc4dd088d32de2d185ce866306dc19883a4996b01d42178b2e996717743134cb18b4e0b9418e8b88995f01bc1f0848b01192d862d0812116c2172a5d0c5bd174132ae06c81208e3f192c17385cb0e3e0e025a0c4070e8e10e2592c57101291ebe29685528f131a943518729164a2d041e147798076027a3b9cc5301291ba637487ae8ebf135c3af4759895a1de211ac04f046915d62ba87890ee61d642c6c51d0b1a11f2654c1c703fe08e2635c1c50392071c27f4b4180c21a5c398808101060f6c1748b408dcf30645d644ff84361b9c27f4c6380c22af401b83ad0d2e1cc43a2808107b210dc08b819f013a2e4c3528c7b0e5216ac1e14c43882e1542373c73d0dcd30de20b84c6809b01340bb80a4980b00cc635453188be11a42984a9182e2318a3c2c13d02560b623bcc5f909911b8e0e28c368d6f105c2a740ff838a003202ac0550e1a03fa236c6b70e9503fe201805500a20f9c55f8aa7137e293c1d780610066279453c8c6b0d2e08d454881c501860032067c183016103063718784817f1a7c3a5405588060f9c56080bf001e00bc02a805713e626fc55f8aa7149e2a441d7842100c2071404f86a90d421a9437086ad0e5e19fc34c83db018207dc04081fd042e033c0ec8af316561de4512871104d61e4a05fc40307ce03fc236846f079e13cc56289f3157e26fc28583af00c200c454881c5013e1aa435086a50dc219fc34c81d9017e30140404abd8062310a3afc615098911b607f840307ce2b0455e8ac513e62afc55389bf149e0ebc018806119521d7c350856b08da2a440e280c30cfd11b62858243079e11b42a841d7838a075a629c7330e8d3136296857b04ea10c405c8c530aa103fe20183e7158203fc23783cf09e627cc55f89bf075e10840188529013e1aa435086a317521c2c3a28541095a10dc2fc84cf098931066208bf495ff2bfc04f45cd8b9a027a07fcac1195627cc55f8aa7137e293c53c842101fe1d7c6548a250ada1a94563869904ea31345fe4abd88422af2656c7a504ea2ebc1cc8225053132ae4f98abf137e293c4d1c03919520184352869918d51d7e21c87450d46268a07fcac1084627cc55f89bf075e01840188bc30a521a8435286a30d5a1cbc385869917f22c2c05883d903ee09ac13480ff089e085c3af49a39786268c654c039013d1d7e3af847c994f002464946d980861b645924ca58d5a326a651c01b012132860f580f09933170464c4c9f87861cac39686e10d3e075c58fc00901052c761f58037163902f612f80bc86a32c7c0eb426d86a209b258ecb1d09f6304a64ec04309f60f1264dc065084a02c264cc1eb057d325e2948736992b2f241b58786992714a411c4c91885e01bc1f1876107c11d8e17085ca8dd31ba410e458f8ec6163a647c371054132361248b2899171404283859c98e7016c6394c898066) (ReplayFast.packedGroup 6 0xa1c005814d834205321ebc7450e8e1bc434c83d700a6329c39bcc0513bd0f5e01b87450e4e0f0c27985710e921bfc3a386990de2324c14280090386082c60287a913bd05160a28b2513f9051601b84310ae20eb43a287490e8e1d2c5d286f10e4e1bfc34c86db1a3a0f0c3ce85ab09ea14a4649823b0a7e0a1c0048c0519fe068c1eb800f00a602dc4ec89dd028a108439b43d7806e1d1439383c309ea13cc68e85ab0e8e1a643a1872f0de22e942b883ad0a52324c29f800903861d8421083d70e6d113e09684311416333465a8b2f00b2113c3a689fc8ec3301404189dd04161ea23a6c57108421d32227c571075a26542108d930a521d143a1870b174a1bc43978b150a7e0f641ed84f909ea177c227474d806e025469587450e861d1c10887270e5e1a641e083c31956330c60285ab15e611743a687768db32bd4579876f0ed104b60968ae684c71b646dc412d999a1d84131812d15dd1dee5d485428d0314a458a8b3d0ef600145938c928b37166c287449989f629ba23ec49f09321312096cab3025a0ac62108ade825b04b4218857108721d2437f820b0f0e097c142412d80d20114045812d086232540c78bc8826b04d41588ce884c711f4505426184c2098c34047a983e207cc15b82588eaf040c16c41458626177c0bf84af028a1a4c0d487a906fa357223ec9ef0ec227f421085711b261d0c3978745199a1c9c3788ba5075a14a458a87370a7e177c27a84f907ae0f0400083d907b6113e2278c1919510f5e2ef844d00cf1cfc3b8875719520f6c1eb806708f936e62948c1e96831bdc02184fb0e522d0459e476187f610bc3b04c1182fe30426dbc2b719d136d627d8daf975214a46d78b149b67030c183814a9b6313ec0eb4b9d82aa2e726d7c6890dc2075c1408c1e9b5b0fa44fe40c18a52075c06085408f0315bc2fe87810a7d2f862948be09b4f0a9c1934be19b4e2f8460f440b82b2102a6d5c37702b20c1c14381510df5369e27d853c9b4b070c0f84ccd886236941f38da7140233346d4cadb07d627226d3c3e707de0fa44e389fd199b01a40228ccc8ec301d41f183e10ec228126d2c3e700ea32d43c5836b07c2043c0c74da387de272a30fcda1098e187c4c34da1899213342348986947b05940b38a3c84e309c45f98361053d313e02c8c4f17fd367e1db84030fb136761c983468aaf105c2a945458aae15142aa4b9181462e441e04d9b84e2062457b46d1825e1b42667c247199d366601e8d8d8b9a10e26a7c6211b1a091c6a74d978a9e105c26248d1856e23440f78113041602126cac119180a001c06e42af844a0aba6c9c3e9087136461f48cdc8e2f028c38b83209b1f08a40454d8d882e13225cdcb9b078929c61e08a710879333e3108556855f0abc0f743e5995e0f92618cbaf186132be08782d88c2f185c5a34231853a0a7c17b823099230adc0f7435180860d42371c03b0dc51d8602287608703192c1c04c1387de304a247c06f091d25c60ad897096c30bb45b0494587f632ba35cc42519210646170819089d701044a2445180661ae2198c2ef06610ece1d984ea87630ec42284237869e08da2f1c425199d0d561aa85e299f3137c67c4cb785c232da65fc431197d2cf659e83c29ab30ccc6ac4d8b80a21e0a074c2f301d136262d98b6c9b0f1884123857b0aa5256e4ac89370c96256a6c1cd8308710a8e1c982a29b0b19fc34a80829b0729c41e14d8186fa0a1a5bbcb770ac534960298d2497270eb45c94d7f80c233fa6bec42107da32aa6bdc4d5199535e61288b289aef16142224d75825e2f7a587c049161d357e2c08d5e96fb01a45be4d7387d21bda6b8c7430d5a1d143788265194e348a6b7c6ef01092f9602d8be4896f12dc20e4d6d88ae337a6b5c4d5088d180634987a90c012f9e1dc8be69ad31a4c3d44d67849e15523bec77d012935962c08b0881671c9439687290d5a1a7c3a380b301060a0421c435186a20f0a583c21500b600d458380829ac71bc46494c9187d632426b0c05108ce1e0a583c6950d5a1a5c3788b069abf138c2244d5b80d22caa0c8cd5b03221d8a6aec5e10c0116b62d682aa836b039c0da4bed85d6172a390c2ed17d917fe2d482aa87030b9c2cf83170bc20e0439085fe9ab7168c1544d5985de1c7e2de82be846f18e46594151964e2c0c11d82370812002c0a846df8dbe0762313c59f0e3d178e2f1862692e715ec4b94d5785e217040f382c29aab13cc6364b4b9696049207dc2f50581031607d80c49aa70bd42db82be864b057c18380a3064a1c5e38b86a69aa3160465c40c581f2031420280b09743097c150436586ca0c220dac09702fa06d45d04d4f8c42154a5d0c0e708320bcc0b982c11742170c26247e18fc61f840164b8d808e2e326a6c335074d352e02482af045207b26a4c6131a75351e30f859c813b055c04e4d45842a0a22062c0c501f20532684c05d1a11350e241852105b135066918cf38d5a33ca359c15d03060ddc08c86c7034a1acc5884d3f84ca0a12125c04f04962ca269ec4150ad1258e26889629a7718242ce4d2b80c20fb469580949a7319ac0e04d3785e60af269ac2850dfa1bfc37887490472101c21c4d338186021c364871501ba052c0cc8320969b1e4c0fd805b016200c404080f906ae2d32698c2751969018e0318185016134be09b809297ff))) (q (q (ReplayFast.packedGroup 6 0x2c7c22684b10b1e134a03fc05f007a14dc1de897d07861cac34486e1173a286a02fc05d073e089c150805f00fe0e7c690823f1582089c150825f007a054203fc25f007a2de202fc39f00ba089c150825f1a4208fc5d0405d8afe017c02e807e827b00f457f412b885a19f433c85d70c5a02be03b83e11a860f8a03fc39f007a02bc1f3821d13922f0c27286a10d4a1ab4581869900b6146452f829f022604ac09e807f04160a841c486c2853f07040df815302fe2f72057c39f053e139c4e5803d1786016c057429f873e00f44e48bc300b6137c057c6a10d4a1ab434c80810106044c10580ae843b161c5c8405f80ba1c6c518405d80be017401e8537077a0eac1cf8631032a0a7c1f789b509f6139404f86a90dc22ea42948b7903ae14f410e843513150a7e2bf803d013e1a8c211839f0e462c344da405f80be017208ec05b0162020407c876680bf00f404f86a116061aa45d4857f08660e7c1de84df023a0f9c1f783e9138e2de428c842d04be33845fe829f043e079411f89bf02ce017c3c2862d0cf6159c24d853f086a24e208ec03d013e1a8c2bf8423073e2c344e5405f8d9a06fa02ec05d0e5a1aac67e405d977a0e7c13e803d0782267c22b852919f2027c51286a90d4a1a2434c8519142a2f241058083010a002402e805f023a09b46494bc997fa097c0a84bbd87de267a5d0c03d02a228925cec529183e075c12f820b17f92e46273844896f3108c5b0c09f0d521a8434486ad187a324a5a0cc7308712cf60948bda963f108c66a8ce4815f06fc150817f04be02ba0d5c03d03550546183815f02a230aa586c05b0d2e1abc5dd879314df082c5d049eb881a111a29fc525082e14cc29a853f0bf213144eec46916f1136e26d8cd8876700f426284c908ae054c5c841c983920eca4ecc2151ade1de24ddc20b054a07ba4d9c17919ed265623580f0865b13645f7430b865a0c2a3bbc44b01fa1a3634681208c0304cc26c816d099a06ec6ac80f08b9b04cc235877683ef0fac0fb40d181a2020221ecda9083f0a1434243b18136095c482428589f62a6a130c56f1b01001e0038ae681bf13640dc40079566001c05dc57115dd001e00380bb07de0f9c06f89cb0276024c1058069007a027c35486ff050a097c2188b2e81bf02ec06f8da282370fa41f789c681bf001c57780df007a027c3548db5153d037e5428007007a2bbc04f80bb083e012421783e700d20f8423d86a50d7a1a8458186a90dfe2ea41d68529167e2c540ab85a509e60efc27a843d15861804202877f14c6030c4b88b9d0b9a037c1d885e101f20df408d873f04c20a1a3bfc13702591736061897107621732300c6a30e8a1a8421d870b09a212c42578600887b055c04d83131a3e0c1c12c820b1b4a2c3220fc0bb07d22b7a05dc0bb156506ae21087888177001c5778571007a027c3518745087a337c21c8bc10d521a2422b81ab0bf2133c20f80bb00ea1d945978bd3158502ee2fc84cf01761d960b984cc8357001c57787650ae200f404f86a30e8a10f466f8439178217e42678cdd0d4e1b5c35286990d521a2437f845713962b7c65a825f150a06ac3ce84cd14c605e4561476595661dfc5778571085e0fec034876507c51dfe5598007007a2bbc2b8809f0d461d1466e8ade8b9b35742f08d6884c7173466e4007800e1dfc131496180922df23d4c15d06e9098e1318a008f0311c415d80f284c7001c502826307ce0fbc3c087a9008a26ea3d4cb7d13751e061f7878107ce273c0228b7c84c7001c1318a048f3f03e45b0469d84aa3402131c43115de1a745e3800f009e2cbc12f82628eff02e465f84310efd098e1318a8e8d3b2bbc5e3804f0d391e1e1d589508f032a242b88431178e003c0278b2f04be1e023bfcc310f0a1dfa3c0cbe113651dfe5e38d0109b205c402781c1072209523bbc16d01dd1da61af83a28ec301a409d8049011608a45e647518e3e03c2003c00715cd1d360ac8119054e2faa3a5c3c30efe150239bc1c317791a7e01b86f709f6085439683510d3e2c7a389c75116d5113e04080830226082c681412d88d636da003c12d199a113c00346f5992e1d12227c44f15651b6e57c875b19511b360bf8db28d8f17cc187444f950a113c577869d828a2a7a340c5711a3d06ae08c8c05010a0024649825f04fe06ac3c8444f95de272c1258571089e10e421e80bb099e2b0c1bb830702b236ac340825f14c61e440bb846b02fe13342fc87128d030ddc6d58c110d8d113e3a287271a3a115c227824b0e8a2b0c5d28571167e17e42fe8a6302ee133426b8af0889f1d143938d1d08ae1d2c36d87470d321bc45d2857102323014042800900b214a4649853f04be09fc2fc8af7035705fc0d581a5099e33d21ebc30702b225821bac3790f01053607a802703e90346068867e800f27bc003814d141506863ba879e829b33344f581458ae22d02003c9e9025a073c5058571199a113c12f8997006e05143c5817f07ae10e421e8405000e1a0402984f90d3a0682003c571087a10e4202817f006e073c34084f90d3a06841ba8009000e324c37a8b270d9a1bec0a6828686eb15c434084f3006e33fc04181a304160a1c3d486fd0386358a0d0c5710e6e00246498d350de62c9c10c86bd0df61e7414383750342277c6ca82a91a121c0234ec6970d3a1b2437886ff1926) (ReplayFast.packedGroup 6 0x2160fc803d013e1a9434c8cdf08ae1a14279827d010a0874111811d0b1e2b7a08ec03d013e1a9434c86a116061aa43448723144a04740a84223803a09f450c858f15010876036842707ee11042c0806c835703f463d4181885604f62c08d6a80db01b4573411d827a0c1c1ab8181198a00240e38766810b08fc468406d93960874036827d007a027c0d58085023a1e4456f411d83f200f404f86a116061aa4344827d035605fc09e823f196a2afa042c03d013e04740fc86a50d321a8458186a90d12337c22b8cbb09e6313c0428af7044605fc09e8ac284472344531411d807a027c13e81ab003a32d4540406d807a01b40f78a3280db00f404f86a50d321a843568723003a09f450c842300da09a4135811c843b07e401e8cbb09e61c8c00e825f00da09d404f86a50d321aa4344827d143214a411d82390012071c55e87ab01022854105811709ce1d9c1818a2483f31c8c54f41ef813e1a8c3a286a10d5a108c29f819b9622066c21b40f580a60adc2738d25004e072c59d80f4810b00f40b08119176231b435284f30d321af404289bb1b29045608a8ce483b71cbc3504197803a1c8c4d6413d82be04c61838cc50016052a094c3950535045621187450e861d1c35186ad0d322ed4588819718dd03061bd832680db00f4211876b013d01763128c070c7e19144a5401d803a03041f3811500ba01a46cd8af7030e088c60e405d803a045465a80c107ce017408d8da9043a01b208ac2750039030600e8d5b003a2cac02c87a5030e09d465f80b901820e7c2bf8bfd022a089416c4115841600f4366803d0f5626d2060caf100bb007402e842b1aa1017600e8d5b0182007413a8431017232fc65a843d00ba15ac6188399044a0a8202ec0c1003a09d465a843d007a02e46568529047e0172060c01d0182356c1f783e91a62271a060c56d003a09d465a82b11b3101fe27d874a80bb134c560401d803a0f9c6af805c80db27441f58ae480bb2b9c036801d07ce01741f7807f083e274203fc01d07de01b41f3805d007a15b420f807f013e108c29486a90d462ea43a2853d167e10ec27985f90bfa192432789bf072608fc4c5846912f60abc2ec406d80ba0454576806d022a0a1401e812902622b042fe820b018104c608a8a9a825301b41058115050a00f454d8129193a1134395412988ae04540368a9b04160a1401e8129018101b600e83e700da307408a89c880db0454142805d15362bb409e8bc30d4a1ca464e845703b601b409841db825204c62948540822b00741f3805d0a6e0ef41f483ef0756045426f89c715ca04ec2b6890501260a4c4a84115807a027c35287290d521b845d48537077a0eac00e83ef07ce017454f84fb193a115c08a813b182e241404988d30526082c4a881db0ada2e2a08ac9d10ada150c2fc85fd131626fa03fc3ef086a267a035c77b0d51007657f801d00d611ec0e7805d04fa00f409881f900fe15ac0f784a515da2b1c0518b790d4a1a14134826b0d3214ec137805b022a14fa0f7c03d03f201fc2b581cf04fa0eb4377806d15822cf405186a90d421a9438c86990e520f040f7826f867a089c19141ef80b60dcc29f407f853e2b0403f8aec826328ec50a8a31144a29bc03fc5290d85007657f813108f608fc035805d04fa00f400e833d02e607ba00ec23f0726089c14c826f04e6007403f433d93921bbc4e841f994be1bbc53541ef839e00f41d6805b178614fc3428cdf0d421a9435184f309f21a643a2808304160ba40f786c1067a035c068895f03f21baa19eca5f172229aa098caff00ba28c4537803d1b32337c5e08457025317e44c5401d825200745ef407f8092089c03f406b88f601745ce806b0d0a04c457f8aec826313d427c8529019a00f41d68423013e337c3508c7d0e1501ae19e803d0dde01ac036c5fd15fe2b02035c16d007a1bbc19e80530c5a2e841138d7517a2006c036806b08ae0f043958ba9167e15ac1c481308c5b00f45e1853f19be1aa40898457175203c41528b3f0ad618b41928ac097432bfc4e44b9d80ba28ec5ce8a250a5200f42698a3b0ad615b458f8a30973b11ec19ec03d072608fc0b582b71b3a0cf42fc830100a614a43a584f303ea009c0e180f5047a115c64186f2972315b46724b0d89ba132223dc05d12fa2c3423d8684967b2b040b38a5e894b2b1c0b38a6a88f709f401e84fb050a337c04f84570d421a8c26e872f1a2e2a642128bf9129226d423d813b0802129258fc42919712c3601e87230dde2a8a57fc4291aa129be2b68a3a92fb14dc1de897d0d09262e26c87649273133c21b4115822a1d9a1b9c167022a03640688327038e0dcc3b34751826605b423587510659163e01e858e8f1305b45e846ef8ada0a7a366c4fb0dee1cac37086891b7229bc0eb46c38bfa059c5db432381461aa438c8151060e097c64783228cf71bc411c4679860e195c191462d89ba32e40b68c0a8b1f10943c4453f97861bbc63744e7847e3242269c5fd02be2eda02fc4f318bd017602f805d02760e7c1f38435007a024c27281c102a6028c35486e109a5137e27d828507d22a62269c20b007a36c454f444d8dc2075a21ac3e7083f089c60e405f80be0174200821c853f108c6c6407f9a962cf202fc57f00be01fc318841f032a00f41d6809f08461a84351868519be1fdc3a284f909ea)) (q (ReplayFast.packedGroup 6 0xc9601e83e906490cf630a8d96864f135c30a8d970a62153a192cc590e210c8e2798d968607030c37142cb87da2b3a15fc3eb13450ac62de82c4855f057c01d80a28547134421d429f906e074c41f426f8b32188a135c2a703b108f601d8039148508ee0b382a70dbe028a111cdad1401087e69b809283f327cc0ac89e8829f10046bd414d82f231c20a5c161175504563078d468193119406480ee8017052c0a7800b0183102411e409d844a087c16c408588d626ca02fc46b16b1011e02f8a3304d6011c01e80850af6045404f86a90d4a1c6439483c309e6333c5318c2f048614b42a785f90c2a0adc541809d15822a6c0608aec822b011c1358a3300be15ec042803d0846027c66f87f70d4a115c2678729078613cc6cb8615150a13445784085807a298c2bd826f013e1aa435287190e520f0c279814d010a059c08a82430a5a2bfc2a78a9b0bf2186c30a84d9054e0b145768327122a195c48b414d8af600f404f86a50e520f0c27986a90e32298c66f845704de108c14f87f7099e365c2fc86151586059c08a824303f2053455141f98bf219e20a6c2a70649045601e809f0d4a1ca41e184f3185d02161578ac080bf011c1358a33010a018c01e827d022a07e402f809f19be26c4354845702c20534370871918da1d7c27989d1199e26fc1bd852d0f5a153c4da85f9054e071468281d483f3021408a803d135208ec52f809f19be14fc35086a50d5a1cbc34c82b1023a296a08ac063007a09f42b58585022a0a8c02f89c8822b26a4520811514bd0216031827d010a2bfc4e4805f14bd0216031803d04fa108c26c82a30ad60afc042809f03f2337c3fb86a90d4a26fc22b87190e52059c1e184f31b2e1eb42fc8615136a088c4e84085848e021215fc23b13510a8e01e829e85370f0c1e084f308ae1512137c1730726091c3108347199e355c151422b884232f2060c2a70181017e01e83ad013e337c352805f19d9088e32b8da683f300f404f86a50e520f0c66f83ad0476017e2d5809f0d4a1a6402f86a0810b333c11181f880bf14fc02d8cdb05d231ac0684047807a09ac519829b00be09bc2c2804719be115c09b80850802089c1158d77171a240c208801b048e153c38f80f2856f100458442af89c61004224426f84de15ec667803d013e1aa435086890d5a2c0c15b8a831582059415742b799be115c023842303021fdc2678d970c36185409b82b71502134457242b780de0fec0488b6d095509be2bd8d6d02da333c097826f01e2089c11582bf0e3e1adc23b429b807a017c519826b05360b2c2c28ccf023a0adc01e89c7160a26c215bc03d013e1a9434c86a10e5e2c0c35686a90d12337c29f82b115020adc55f42cb853609ac51980cd007a027c66f86a90d421a9434486ad16061ca41e185ab0af6333c6178243059626c44df89b5060e05940c184f718fa053a165c23b15062b0415bc165190e0c1c14c429b88d609ac0b684d9056e131c14d82430af6310a15bc24703850ac601e8cdb05d2109435c8cab19362c2c07e81fd06ae1c4c16542af860e060c14c878f02950a6e3a88aa50c010a6620284071805060601e809f0d4a1ca41e186a10e5e1ab40c08cde850b1ab4397818084df011c3c4426b80c62bba11dcbc3007a07bc687422382a635520fcc03d03f213cc1e187290e8e10dc67284cf0ad6353a0fcc621199e07c40e1856b082e115c5df8a7083e318842aa41c38c4215120cbc6f7153d01b601e8b0480c701b46ad8223007a027c35486a10d122c0c0318165032e28ca031c063158506062f1894919362c2c0ff8af30eb62daa094c3630acd027651e8ac080c701b46ad806d04fa06040248227047e04a4519868509e62ffc0f881c303f2027401e809f0d421cbc35686a90d121a1427c8cdf00f614a4649806304d22b6c1fd842d12d2123c5af897e83f306040368227047e28cc01e829f0dde15ac57883950536097c5bc4129830208fc0368227003a1a142798bff025202745414129803a01b40c08049044e1a14279803d013e1aa4344823f03e2070c649825f03f20a7c377856b02522a320fcc01d1431060603681f9007a06044be87230b022c241fc8b05153107e601e83ad0e46027c3428a1b15361a8414f86ef084614e4551870b09ae186425683b28303007424c8684813b10045874085880234ba036c06d030202144cf803d003a02144d8809f0d421cbc35686a90d122ea466f868500da02744d484d5029a0ecc2fc8529167e15ac03189c7023b109c08e4063884a178c4a480630db5053625681830eb9027601e801d010a26c404f86a116061aa43448cdf08ae1a14279809d029a26fc0b28196829b014c11f82b702f205320cbc1830261027601e819703f21bdc39686ab013907e604289b4832f065c042c06d007a1a1466f809f09f213d435486a10d4a2ea43448699010a10ac0fc823b04d62af4531426b977600f404082e90e46007413e83ad1482116406881c709aa086c22386e50ad6161c3498b3f0bf62a320fcc06d010a10ac0fc803d013e1a9434c86a90d12337c22b868509e608ec5dd844f04160acc2c0827501722cac5f982a100e20d8416c423b8012016457d825f1925088e00e8a84810b00f404f806d04fa02141118d170476016c55e858f14b508ee50a89a3145d088e111821d884e160408ec3f70881) (ReplayFast.packedGroup 6 0xab607c82ac888b10344f5849d08892c4612c87c8961f2b5c2b68ace961320c445d860510c9286600f840d143122ce45988cf0c8a22c2459c64f0c7222ca465c8cd0c72232a556cd8915592c0632587f0916b0eec1db88b5040620b257bc5e517cd0bd616d82f4957f105420687b105ee25a42b44abd8806127c0454aad87760ed401580170bd214562d985149193128c045458f882a104c17d858f0749191e32387ec8c872324321864d119d23264648639118d191e3f886470fe92a8e01e826518b52a662128000826304c43574a798056005c00f80290fc121a642b831910d111b61f4846d16a1187620a82470c391d7e0e282150ebd07a61da83b70236367a0efc1df03d200b2469c0fd05da2da42e5426f8b2a09ba064c13308d605b40644455840e2d4c2b143e1801e004c2408455081e0f8223fc8d314410bf617e847e94e303642ff47b185ee0a5c5d145a385da03542d1434d81f20d34384428f86be0a3c1d4458b8cce1afa154c58b0f620aa2093c0fd024d29be67880a094d716d435f41218d1e04822ffc2df0bfd1ae606d80d70ffd08e60218b40840f158c1038566840b081429183bb005900161a581fb05c631e2000c2650d7214a4002800104722c046914a5f97ce261c3b54a418d521de223fc20108fd28f625a85e709951b6e1fd851f1a59187e61887850db5117e6d0861f08be0452512c57b0f5d0aae06d82aa835f0b440d740c9930e032462384ca9437071414183508c3b154c306861d17cd1aae2b884230d551e8e1f78037193d070e0bd81c28eeb179c5e740e781ce34da3abc1070f45189e1a586268e830c441a040f787da03da059c05b084600dc1f780b28a43183c0c7407980f214841f1472b8ed612d42598c8b184512fe21884be8de71b646be44bf897e12e4261846284e314b46c3409d965e01c414e827101391afe17d85d888ff0dac3ab42f58b520c7415442ad855a2d54093412581fa049207dc5b701f50b0e2db82f5058504460888cea824703f422580d908fe1afc09140ab82f602aa1abc4291ad5051e0e284fb0a521bdc03f8b210e560c643ba40bf99120d5c22840b1838a1d0405f86830d5e1bcc0588147198928660d880b6885f0fdc21749c7809e2f124ddc7f9136b18fc3f849b388522dea4d6c4010dc5268e0b78c1a8f1f108c35c431592320c54492459986de043c3178599090907be02d8423013e07bc3c78c48817f1bc40e280bf192d265602d8c128ba319242e8498b807a2e6a4bfc96917461624214856892fb17dc5f3497b852e2dbc1d44517876a154c28b495f8f2e257a4b4c35f05220ea24afc2eb0b9d1e0e3c1851492a30d8c32e83a8929f13ec55b494b800e2ab2495c4b301950d6e1ad8cb2922b103469e491183c208b2481c63d0b921ecc1aa42f398fe09ea072c2f301ca240a468cd5b13aa150c51542cb92562b020fcc1f902be055c53c411b823623441658acc920b0ed42a3c5470a1d240e16085950195234e0238a2a91a3046c4e147ab8aa6143a3d1c48d07c612121abc3e706ad1e4e02780a68f1f1a9434c86a10d5a2d323c4c13b07fe024a3c0c06f027630523bdc13b00de0fec6694629806e31745e143598c760d642e587b30c511dd62948d288ee70fa4031476b813210c459141318d921bc40984767860e2aea03fc04300fd18160e98a9e8a330c1c563446d972618146364333993611b411541b982da04cc2c2832d09b214640dc833305de0d841d147639b1212aa375c0fd162d037e09d80de8c0b0a14350427984f22bda301c2010dd5162e301858b0c09168e2d18b830ec51d7e1d7806107da36123a5c035042a2c6a39dc215153d180627d8a9e87330c641cc44ef885213ba295c0530f01149e23586008237046c6d4438186920e020e5c50303950ab62d782ac847b00f411e41c98a560722196c16d065913e627c85268e6b058c69945ed8bda1072396c3fb17191c8e21880b9197e30c20c0c3e90301098e01e83e904c514be05484c6810700d410a80828397072c28f852e8e3f2cac03a8c4c83df00c40f7444d842a1132389c42916c91c162b18b7703791bbe0098c208dd70dac65743c5807a30b41e246e7954a2cc20bac17501551b8e26a84428dbf10a45f446db87220702068c03301a11b3613a8bfc8d7309945b046b78dfe0a1a1b2c36519cd1aae6b884388d270df461344ef8af2111a102c20509de148a33fc18319350d4e07c83530f450ab616f80d9055919e627486e6820b040c08280b68c5b01744a7452f8a5e13c2307cb2f06d602da2fec61519dd042e229810b019517ee3b98d7c8b1f0d8c1ae85f6885f01d421783e28b0b05b409989948a8b108c3c945439ab6011a29fc6210ec914e60b780aa89cf016c6a044df88b61b62269c22d0115131e6ad8006894b248448a8319129912661f98d18891f003c595447b8eea1c1223bc03d18da027c0a98cd0828b0fa40a2446584ca2f82227c21511dd0f5e1bb83d6812b0fb404a444d8ae234aa224c3ed180910f6488891d063224d221bcc69198910d61f4804684d7071401f826a884f3294350441f80a23212208c3ef008d0e7e13a84310a5a15ec2b243998b5235721cac3ef00c5015e02b8c8487271cd439d43898b8216720a4c1490cfd0dce1f38d61138502fe6628149001902560308095017e30121abc4571b15)))) (q (q (q (ReplayFast.packedGroup 6 0xb7c0f4807b16bd07ee00282e303f61fc2171c017003e19c422281e9051b232404741fb800a18c43e2827d0b3e2fb43cb87b50f920a5414687ed0f9607ec5d38b5f0ff201ec33189eb03d10b7e0fd81fd0f9615843f442cf863a0c5c42a42ab89c227aa14fc3bb076a145211dc03f04750a461f58710851f00dc68542098b4211720e1c2510385074e2d782aa836300f41e141998c6e0d6a080c42d0db5039608080e4824f16c42c54079885a01e2002c5f90009040e01c86c281f310844e640ef806a1d32048c3bb076e080a002caf101de00140158017003e00a43f886490fc1001607c849f01221fe40028103024e03e43d8843f076a005c00f83b70f1903e607c810395e203bc32340f981de00140938091119e10541dd83b702060bdc14b87b104060a3c1d488cd1186214c1b0835d01f2167c0ff882310da06c416d85c310ce0b841a9819883630a5c17b897b0a1225fa081c0ef000a049c0e987c50fb2156c1b188cf0056007c14882f9091625a45d1820904fa0b6408187f10b3e12540d8829f0eaa257a14fcb5f07d61f7c3e08b850fb90a462ad87f10b3e0bac14881fb053e2e8c1d382ef0f72173c3cc870306261f3c3e485ff066a03543de429f84fa0e0c3dc42918b3e0a7c13e82910ffa213c0fe8382853f0bac2cf8ba3074e0bbc189855f108e1ff42e78799106a1c0c19a85ff01aa205a0ccc495102103be4678199092603bc0fac37f093a06da077c1990926001417d81270122233c077858f074a0d8c5f385b3093a0b6a077c199093a03ba091c29f104903be0cc8493000a024446783b703ea03bc4a182db113e219c6c482cf0912128441988c31152204416e812283eb049c002819905f62544467861d0926143c0dbc7e70fb20efc3ee4199833200120d8c1fb03fa213a093c005024e104c0d88493036e132a0e9c0910ff106c6093819994d6104c2624005800a1f5a093c0050fae2bc43f88649012200ac00b801f00521f845788649033206c43e087f90286049c3e9419994f206dc3de412786c617c2048c0910fea2bc431987f081f31054209835d12f902463128af105c6024407c8493024e03bc0cc8865119e0edc244849d0942229c447880f077e0b7c45d8d89059e20c409188c081df124c077419995e218d404880f90926049c46783b710c2122424e84a1114a222c4058b0105be3624167882f117e048e03e83d30245049e44e8635113503e607c86350c6e22ba07cc8c70c8222c2048c41303320dfc04880f9111d02461bf82e30c4a2bc431b81271156124c07784a106fe217c24e8493002e00a40798493112e202406c8887076e12244518091116a0f4c52d4091802e007c1058091169d049e20981270333127424b412795e218dc171812706520664535889483330b8c312849301de1284249885b002e007c0cc81cf03a620f44148295011a08ba0ccc4930912224c00b802901e60dfc1dd802b076e06644148297040622641e98a9f14b607d435c8819036e35320ccc85b0056005c1058198865322142498880824f2bc431b82e3119e0efc093888481df10542098017005212842db8be70bee0d74194833101de03ea093c8cf077e169425086c10912200c42c888301b2049c3a9845c824f233c1df86910d8a29c4093883b0626065458b42e38c4a00144678af110fa21d431a849310f221c41bf849d10ee0efc4374005919e2bc41b880050c4a18e443a88cb0c861274249837f111e22741df88ba800b00143fa419983e6181207cc6c11176233c0158017077e22742da8b6d03e62c22002caf1000a03e4459855f0cad03e6002887f119e124c07c8199093a157c16d419981f22bc432688cf16022d5207ccaf10c9a0eec1dc83b71b1216cc16784a106fe190c44d882f101622fc2448b450b4e0b8c0fe88a510d603f41a483170e121c045c486c110c1001643f8af1119e03e40cc849306960014321849d06fe0b6a002caf10c9a233c20a840d076e122459885db0942127400282cf06fe1592002c0051116209c44088871106156c2d3844b0cf22222002c34d077e21344168809000a228a1a6c84910522014449800584fe01f407e80048697233c6c4849d05b62cc42c88b6c85b7224445e83bf113d0666578864f119e0eec1db88b3109616641a588a1033236243608b6d040622ac42e85b5115a0b6c44a81ff077e2214251880701fa31d20cccaf1069a195a07cc87f15e2193c0cc86571096207c07c834d869a22ac1bfcb3b15590d36279882b0056005c36081f30c0a217207cc34b15e2193c46783bb076e36243608b6d040622ac42e85b5115a0b6c44a81ff077e221425180f9100d06665a6819881f332c407c8b12833321fc578864d07760ee432188511042124c1a5889b16b222dc6c485b3105e12845a282e303f609fc405886b03320c5c1a6837e96b32bc432688cf077e2d5624e888a969b21fc59ec49d0fb2124c46787c90fba0efc3f38b3b8a92143a598c36f0c5d2c0645b83bf113521fe5808af08d731ae442d80d5100921d6459887f10fa18dc43a49db93b6056c0ae89f093b729340af89da8caf2cc4463865711612cc6326864f115d2c8e2de8af6919f0ed456948cb9196192c31f88ce8a1f0eec1da850e892f125c262429385261f22287c5b30a1d2c8620a840d02530d7c0944b1b8a7620fa58bc295074d) (ReplayFast.packedGroup 6 0x12a2012c091002e1274243849f004a0b94173880c804b001401480250b721f9a012c091003e03b4578800507760ed4012863f0a8e22e2012c00515ee009445e4029802e0014014802b01b6036426087fa805700a400b80050056203406b84c1103900ae04880ed15e218fc01580050ffe2c8c408402b802e001406b84c10f7900a600280290fe200ac06a8af6805703b457880910c7e1fe2014c7f10b56024400b80050b9e1e64381874f0b5a0c6c10484c11035009600f80050776241200fc0ed15e2009400287d70fda023432987f10b622bda00bc0250fae00ac00b801f00521f8408f8005011219540ce411f95e203b600286090c262f9a06ac5bd0f9d024601287d6811300943eb80050c8a0682012c0d5000a02440448017014e10541dd8025081a17ac58840d5824a0012044c089000a0eec1dc80d50fba16ec69d40d5800a047c2dd8af70ff2067c0cc8297052a001408f8af1002e024401580290c7a1fc41bf849b0bd2356409180ed0f721f3c3de80d51489067e0cf87e28333068c0cf8af103321f8a0d1c005023e16ec0d0caf70ff1067e0448005097a1f720ccc6410fd905be3358b16823f02243ee4091800a022426187dc8113022400283bb0056005c1dc801f00520244578811f0bca05bc3f081990fda19442ce819d8b621fc20ccc0050bca0eec1dc855b0b3a1fa42dc85b10b7a1f9c3f887cf175a068465b416f800a2ce408f4125866e1f2208fc09115e200143fc81250fda18ec08f4125800a0eec1da81250b72151a092c457012204943f188cf0112082c1da8017003e0edc0db843f1579049e0fa88ce824b2bc4002863d023f049c3f84091811200140158017003e00a433586590cda199c3f687f90fc21fc417585a106b2240c3e587d306be0c2a044c7c5000a0eec1db8091040619ac3328abf15e21fc408f808915ed047e3fc89150c7a2dfc50c87e2812302345908005011719645a34089800a16f42dc83bb076e080c5b9855f06260ce419b8841106e20d440a883f05c207fc0e9847b15e500160448017003e022c04887f5000a15f40f440918fea00140448017003e0a2c045c08b011e104c23e408d882a005c012801f081a00a41db8207040a158a044c0890fea023404887c903ca0672048c091011a14dc0fd811f04ba1f2208fc091011a14dc0fd801704aa2ca2048c091033208040fd8c60812302343fa808901220a4c0ce4091823e0b440928091067e066404487f5000a19d41b6808d0a6e08040fd801f081a09ec0b780b6824b023429b81fb058e1f2208fc199040207ec116409181120234048841507760a340f385c10a2d02461788199040207ec488408d8112105415e854f0aa606bc04682f1193102360448415057a1fd4002811f0a9e0a4c33a81af061a0aac0d781fb154e1fd40448415057a153c149808d023e0664002867506da154c27980910c6208041dd83b5002e0ee400f82f303460a7c315859d0bde2c642df807b07ce067c0928a9f14362aea0d7c19901121fd4002811f082a0af42a782930cea0db433e80910c6208040fd801f06260bcc31581af059e068c3f887cf0f72168c3de42cf87760ee41c441af835e08b2092c80110ae21ec439812510e10af608f8091033208040fd801f057a0b3c16882cd05e20bcc3e4816f83f60b1c12b834102de063a167c199040207ec048822c858f005c19780a704ad0af604881fb04aa1f22155c2cf10d1047e0cc820103f63184048c09103ca1f22048c7f5055602440e787d70fce1fa42d28af50eda1a4417a811e8557073c3fa80890fce02442d28005082a00ac00b801f081a00a42b187e90cba198c57a87f10fc21b6439e82c70f3217420d1c201003e0bf4179419f918a22944058861024a226a0cec7e70a761fb20ccc089081a10540488564811302243fa418b85a20b5a092c0d911a5047e3e781e10f910226002857d011102362d4859f10c502260468125023e189400284130112125c33b4089823e04943eb834f011a02243dc80050c6219bc24887f10fba1c843cb87b5196502361dd83b70406005c00f87d903d202343f483b9003e10341db87570fbe0f4c56f4125823e177400286310056005c00f80290ce219cc09281e9011a1fc43f0859f0b921e5c3da819919821f0417e87ca824b0014339867105ee047c2ee8631076e07ec1da802b002e007c0148403011201ec3f887e10f720bb42e887970f421ed4347819919821f043e583610c061f7c0928355032a067c3e983a106561ef208fc00505560b7c002811f0ff2197c0d187d7032a00ac00b801f00521f840ce818b0f8102261da83b70111068e0158017003e00a40d140898112100a08fc7f9000a0ed41db865b0cbe157c1718403011201ec0158017003e00a43f887d70fc21f2c3dc82e70c4e1744189831d0f421f243e7868f03c20bc415e80cd023d0b8e2af80050cb6005c00f81e9011a1fc43eb87cb0c4e0c4c18f831d0f921ef43e781e101cd0b7e206801f165e157c3fc41a38fae1f840d187b8855719843fc429f87720edc0878484852710541dd83b5053e16cc0f287aa851b211458d884285170aac0f441fb83f60edc1dd820305260a3414587c8851b1054206856483f71fd400281fb0fe20a340f4858708890a3600b801f051907ee3fa81fb000a1f1413e85c70b3e15fc33e867509c2)) (q (ReplayFast.packedGroup 6 0x1d2437f87430d5a0094052870d0866019c2978a5480cf01fc0068a850e1a10842b884390e861ab433f80671425029629b8a8504fa1c3421980d7049615c4542827d0e1a055433f8185010f14dc2198087000e02920c2c04f0ae2058e1bb8681028b082c58a80e7860e13cc66287370641035e4d2867f000e266203fc07f004a2bbc059c05118ce142c127852d185100961e8800d004901fe006818504fa10cc05980a900fd02ce51983d1001a2a1433f86af0de21b2404d80430496002e0058ac2801b279400685711512065438680b30472051406b804f178e06bc50940d7884215c421c87470d3205140e340b3884200340b88a890e1a0ebc2b884390e8a1c9c5d281d3167e12b42fc84cb134e115c67189c0801b27940b880b318ce2b5406b81710166319c0278bc70186003451c40b381ae030c544827d0866058c0598bc7000e00bc4e2875f152902ce0b180d701862a2405989c501ce28b2059c04103561d7c0598a1c835700344d0416381ae05c4544843307a214e413e8403153e08bc46f88f502ba08544df40d782e22a2438680d7039e013c6338bc7135606ac52b40d784fa1c3421980d702c6001c52b416381ae1c3421983d10a722a245e58a4f08060d9c0b140d78e1a2854544870d186a1ac434c81c71352035c05942b1807e347c15383070e6a1bf214bcbf5045908e601980610a5210841d78b250ae2074c3a287430e8e17ec3be84b1095e2e94397869909d22cfc66180810b4a1baa10cc687081234a20ffcb3307fe1e240f286f883b7170468640ff807e03fa0e9c5710dea10e20e3ca4301ae26920e1c76f0eaa16320d5c0b3142d068e0ae80c3038a0c1c3418bfa83431c34524400d808201941d78c350d5e1ac4393800d0e66338c1e181c5038e137c2f1418587a20092005c183060e056400540b3806e02cc61a8d1d07861ac42d586990e66047c66d4145806e01842108571164a34ac5a08d830e861d1c10c85ab0e5e1a64661877719fd03be2938aa50ea1039e5838a9481c3266c00389b6817f133c5f240a5933a02545084087949a02544de40678ae236443a1872f0e8a1bc45d28421075e14a464b8b3f162a12bc25885a509ea019a03fc00715ad010e5028025950a010c0128a9f059e1c341d78061047200d403f80511ac2021c05282451565021e11c807b08660154030808714c501fe5558cc900fd021e22486bb01dd01fe52a8abb060e030c0e28436804b10841d783e9010e2a7c0128d73099e1ca429481db0e7201fc0bd8758810f0fa429b8433153e05140708cc903a5010e54280430e1a021c1678ad3017e298a043caef010e2a7c01284d1030a15ac4e58af1191a0c9c55984f3038a068a043c1ff14c5010e0218aef146606845694043950a2a7c1d784330e1a021c07381ab008628e20d5cc8d1395058e183891e8087010c2638b2b0f4a33244d5805902fe2b140e2816301860c1c36540e788660a144e5819f1465021e1f483bd086601ec15884cf09a2021c0d58a35165633240078a6908062b1405382a701cd06ae14b82bd146d021e15881ab1b2215ac26884cf00c20fa416880870d2e301406b8a46810f010c04387271a3a0f0c22b84f303860cf456180ef14cd0b462198285800e28d211cc035089907fe03283e9180a046434b869518261c9c1428ce2830b0fa421082391b220b441428742804b0fa40328043066608ac01281850e8a1d0c39386ad0e5e0f041e18b0b129213dc0ff8af90eb61472168c42107d2010c6c140f381e62ae41bd8aa6859f272c163c3c915a50af626b86150492160c2ab85530a621312158c1ab04550aae4cf83c914550a7e1de86010756100c49d429d8026328a14bc2490e3d06ae01b806107d210843a287430e8e1c9c39786991a3a0f0c6618d7f180a13f40d540f386ee0f52025c3ff009603ca14ac57b048e18343d7427391ca0ac446c41df84e60a74150838504b503ce2378137079a024c37781e701e5001600281de8527001451e428f800a1dd2146c005096d0436002810c82230014088428b800a1daa140c00518ad09b6002870e846f00142f3422d800a1072016c0050059087e1ff83ca84230dbc06d42098ae23632102c621040710841318cdf0fee11dc2b58457099e0c8a0fdc2530aa107d6693821e83d3051c53640e781ce244a0edc3e903a7051c56140e7858a354c0738469095506de2798b14835f10846798c34834710841f4804306a2360c1e1828117310686002872a833f10c464a8069008a30fc05c80a9031e0b4408284d2833b17d41874199848a0292045c3630115049e21083ed1b062d046c885fb1a5613a42d5874703fa1a6427f82e9051d0496026847502ee32845cb4123838a14a41368db8823f084437940ed8c0e1842071caa901c3001c50f400381c6000c07040db800a06f42f6862e81af0fb43a540d5987219fa048c73b1565023619d80fa81131cec555402b9afa00a60ed8bc2803f167c00f4025884208ac62983da803f0b9c2e587b3046d005e01e8c5a800b007c00b8b3d004a1f7400285bb15ee024407689bb15e1009622b88cf004a005c01484a1005606da014c025002e00a424480890056115c04880ed119e2bc43f382db077e18fc446408981da00141dc83b70bca2e02015c09101da2bc44da80050b720682014c02508ae007c0768017024e) (ReplayFast.packedGroup 6 0x13c021877301f1010e027806708da054c025803107da108404a87450522010c115406780960fb40278029039e1084033827d01be025434b8731052207dc6bf8cc319560ba40fe80fd0436056c0594095813a013a033c0670096013c04a809d8d4633f204ac3ed009e00a40e784210d2e1cc414881f71afe330c65580fd05d207f404e8aa7012a086c27580b382421bb204ec04f0052073c06b406780ce013c21a82750862012c13e80310052073c093856b047e0272033c04f01ce012c01481cf0866035c033404b8096013c0c0804f07d2003421080e10166018c4e740b3807a10cc06a80b281c303841f4804f0406186c305800d00521eb42818a5f133d038600689b907d2013c1018615001a098c2b989d081bf013c01481cf012a2d4206ac20901c102ce00389a08097270c006c3c9001900e611f80f4801b013c00680390ee62b4a01cc0b30052012c01c40b381aa02cc0a38aaa81ab02cc00685370866038a059c04f001a1084000803901aa04bc0598153009e00342b882630052058c06f8a2a81ab02cc06a804e8167013c006857104c601ec014842102720f9c059896118760aaa059c039009e00342b88263084204e41f38029150a30ec05085710d521bfc5d480b308de06dc1e640b394561dfc03480b282c70ffc237839d02c60f340f3829c80730f240b28aab001a013c2108001007105960a3803881f310841f480f8827315c45374039801a00e41f48ad28073013c21080f9155600e452a40f98a6e10cc01e8007041211fa006c3c9009e03e46ad800d086a2b5a006c029043e0034014804f027203560ab8a84801b013c014800d02720354542400d801a356c46883e9145503e61e480f882c711bc09b80f081f303e456940df8da208a41108baf01bd03e60a380f882a32a8c55b41478302013a07cc433028e0fa4027802901ce080c30a80f914422a9c55c80990ec210c4145852d150a0e9c14684bb01e605944b140f987d2013c1018615005203e454281510ec228ea0a8c57304c503e60ca83e9009e080c30a80e7001a07e407c81498ae62bc20a3c28515ad051623a898718823152091c24d03e103de05c87a50d9a08945d740d18aee0c9a014c029009d02561f484210d421a9439786990e5232ac0fb8d7f1a3606c40fe82e909d216ac27f4029953e03dc014832501ee00a467e809501ee0fa43b985430d4a1a8c3948745036208ac6c884f309a215ac4e7832713a100a607b812319fa00a41f4842100c20f641d786a10d4a1a6439481f71afe346c0d8821703a203f422584fd01a21a32091c09501ee0fa42a189ca81ef03dc54f411f8436070c372411780762c1207bc0f7012a047c167806107da14dc542803b04fa108404f8c490e0e363435086a5041e134439786991956330c04081170ae9047e577803b08420ebc3bc86a90d421a240e28529198a1c2c1678061029103de091811f01ee0b3a08fc03b013e1a84091811f012a0b3c39784211956146c1cf8a3282472b4c1f383ed023e00ec04f86a90dc22d241e484d908ce26a429f83c7137e13cc135411f823e2b4c04a814500c200ec04f86a50d32020421086a10e5e0f6407e86a90d123124107821704fa03dc0918aee828b0f244e5411f87da0b3a001c2a702ce000a07bc06500760ebc0f7815b0605039e1f48204812b2acc04a804e81af33f435286990d421cbc1f48cdf0d0a16ac210803d0412047c0fb40bf82a22b0a04ac421012a0fa401e8209001a36340c086850ad613cc16882030c4214b40fd403980720822059cb431576082c34040a58ada0a8a04ac04f153e2acc07b82ce810f1494116407f88420fb40188208809f00345024043817e2a12006c00d07d20b1c00683e907da0dca012c6b504ca1ada006c02500fe0032020c537053d00961e88a85151200940068cc913ca05c42198ac302ba0102017c4d90c3d00360068ab2804b2a140b880250e1a00bc66489e5184a294c561814714890096012819501360f440218235009e00940ca83d10136010c00680b3156d013e012804f00ff0f440ca809b046a010a027c025032a0f4404d8043001a10cc02780a900cd013e0068025032a0f4404d804304962a9c386867f0d5e1b240c181591b662922012ca8513ca0092017c00d03410096542802502e200346128c6715690096542800d086600940278aa700fe00bc29c8066805f003455a8065018605c400683af0c4235e4128802f15522a3c0e2868b053501fe006804f154e1c3429c8a4a809f33245488ac4804b2a14027802480cf252c511404f82ba05c4544843307a2010620188de804b1c340068a85148e2a44532400d80fe15c40068041004a108421c87490dfe1d1438a86f1174a0f241e8809b0086092c2b88a85012a26fc1e8809b00862a140aa857100a2058a020c025084201fc2b884390e921bfc3a2800d0e2a1bc45d283d10e1a026c021824b149e0f44542809b008601442b88066804b108403f857108721d0c35687490dfe1d1438a86f1174a0034012804100f6092c0278571150a09f4386867f010e019e1bb868102b20512020c02504962b0c210807f0ae210e43a186ad001a2a1433f874500ce05545d286f10e2a1d2437f8025014a1c9c21983770d02082c020852f059d0106515804f0082039c1e14067801a01fc210857108721d145d286f10e2a))) (q (q (ReplayFast.packedGroup 6 0x18dc48d8319124d002e4c38b5d0f363192002c00302761eb40218b7505aa0594296812301a2065429b849909b200442ca85910c3611a4187832d098a032c20c80e501f60014005807707be024c1b68ac301ea038407c80ec8127024c578400b801603c407a80f901c10396001813b0f5a14b4091804316ea004430d8591061e032203bc91f125225041c0893e8087000c09d81650f5a0344216852d09b201dc0f0818b03c607742c280430dce064c09380af037e2d1c0de847c80ef136409d800302ca14b409183090022186c234832d098a008c03b84190192001449580e5021206fa064c07d1585008e2ea82b50b89004626c80030a5a048c0e5898718ca004401180c903e60b045cf8b57037d0596001852d039610b42aa87c70bd504ee00181cb085a073c29685370a1204ec0b38165048607940f5854d0a920d944c38c65083603f43f587c30f9a1fcc56082dd0b5215cc154401983960bbc4c38c65002200620b3c13b000614240e5842d0a5a059412181e503d615342a4804f86ca261c63280fd009e2a9a0b2c0030a12058e0e5815b930e1f1c6324149800614240e5842d0a5a25cc30585eb130e318c0a3c9dd0042314209fc17309b2117a09dc0030a12072c26c81730c42261c26441399452060c53e412f849a14b40978552815f10b4057405d980e0174316865512b104be30b809081e303c4576412796ea062c1198369040215a2090c003023f01243c0410b80920e845f18d8e8087026403a8043051503f63e887cd06321fca055c42d016e183c05540f98caa192449a40f5924224b418b894c8017002c560402d821600b2078cad907de2742076cab901da146449240ed8b3e03b417585cb0f2e1dbc078892f175a24c2078c27f062e2432076c8f1070223ca070c92312ae0c5c49940dd8f7e1fbc3ed87b716ce1e7a06cc8db11c623941c088dc8183260c4c0864b12f102f623880f0815710b465a80b90aba0f92049c05d12b50246103827b0acd02261ee84a680fb10f418a803b862e0c74487402b86de0dac2b34019804607b2005c9bf07de2aea001c00300760062001c003012e319425a852d001605d4128817b0c4207c4015831100560b341ae871d068d00ae1a2834305de1c72005c003012e31940ce803b1582002c03e802b045e024201dc07f15be00ec54f406782ba236a01dc00b1396000c0558003012e00ec1f780668077000c01d8089160e28ca044c07d156500ee001841f0006002c03e822f0076113c559403b8076000c04b8c65033a002c03e822f085a2acc10a808917961c8c0b88189017223c4136851911fa13643c2857311ee070447d86370c7a0bec2a5896c811302245618a8515e2298c2b982b081130e9c0bb8ac307ae2a1201dc0030016025c632819d00fa08bc01d8abb0112024618388f080770344279803b00fb025c632842d0a5a15ec1248a250bfa17ac28f8704807702443d1400395ce2a7c001800b1395000e50280e10006002c117803b00ce02443e14067885a14b411684b50966019a01dc0910075019e5698c8b093100ee1f7803515661de44ec8c4b0d5218a466f811300121bfc37084f308ae075406882a501b22bc4531857319d20a241bc8ac2800734c42088271158600ec0018ad280770abc3548689006a28cc0e280c103dd000e1f3803b038a30340338bc314c62b0c35486a5054e08ec37086bd03aa13cc03e8003078d019e1238295185e322c280850708c20f843c1400b80162b9a00cc07f15b5002e54f800b1ab602f400580691ab610c404c80e1140a00640ca83fb02021e9c03c848109062acc3bc86a90d4e1bfc36b81570502024c578857309a2019a049c4690a5a15dc36784d7031e037200cca050016038400c809315090376034879504f209dc09f85d50955031629080b6812701a41fd87a709061204080843102760374597809304be082c0a48b2c8033002c6ad8ab280172b9c51980e10a5a002c04b8c0f095a0114646842d0032108c6bc84b5031a03140c18ab315860ddc0ac80ed07ce34b428f89dd130e03d45f881a5099e13440898af10ba612aa07ac6d50da61b243568cd681db0fec47440e787f61e9a005ca33140a0b1c07080190a5a0634062818300161efc60784ad02ae2e5446b817914c5002e0fc8b510d521a843448b030015038e26b812a818b0064542409580de1cb200cca8915ce28cc070801902e61364080845e80330f240ca807b003202540778a05047a0b3c54f8cfd0d521a8435286ff0d5a2c0c35e8af115862acc0628a6280330384216806f0a5a15ec09d84d907f6040404987a7003217ac6d084830902319462280dd09721d8a06ec0790aee13941c680ed025503161bc8573054e059c06182890e2e0374109820d060a03145a540e180fe2b7a06fc07f1599035e03f89fc8007115c00140d58276331a060c307018225c201fc03f038a0c1c0d180c3043102f6544819e81672a24500409d851612d406885030a12297a04ac2530bf901fe0068ae6804b0094691406786fa0a1c05e81a8809f1f0c3f582830fa9012e2708712808724ac016402b93921cec558402985a62d4c5bb400d8052013c006804300fe00c403083ed039e10845e18c4900561a8435281fd0e5e1a64661808105d2012a021c04300523024577400d801a272a025c0fd023d010e569804f0302) (ReplayFast.packedGroup 6 0x133c5438157176a1a9c36b81a702322992071c2750f220fcc6838483031e0b340bf843100ea0f8c219800308ce1264606898909e6050427684ab099e135c0718bc30d522ea407284070a7a15b457840e597861a8c3a280a515e1038e07184050eba28fa071cbc30d461d1421d856d151900be21980031a6200ba057cad3140a01fc1f98499131213cc51980af0866000c57740af80f200c4219800317861aa43508a9f17521b84356854504be2c540eb856b041608c415081df04b60e3c057407f801a2b7a017cb2b001e02e423384d9079e2d4c01784170a6a14cc61b84c502e614442dc80f70c4500be65f82750862026462a8c010ad215fc03f402b82e600ba011c02b0045035e2198003139d03562198002813b17cc04e40cb80062b5a059cd31159902762fa822c812b18041d588ea81130f2404e800d012a02244f7877b155d022604480951555022604480951562003408f8aae81130224076809501662a9c67c8457153e000c4a7898a816702242b58a9f055e000c3548ab7129e2ea458a409d9562025604a87610166032c006809d1512035c4fa40cb812a047c04e800315ae02cc00680ca81672b3c04ec0fb0166027404a8a890006047c07240b38166027607d80d5012a027400680f8813b025406a8003013a022206ac0d501af047c04a40d59462000c07380e2812b03a404a8a8913f1025607480d7151202543c580d506ce094c3b388fe812b03a4075800315ae025451540eb959e03a654480890ad603ec0748003153e27542328a0a81d32a7c0018aef007a13ec6d78a4081bf03a425a874081af037c54480d701d603ee001800681d700f4075800d145e1e3c001809281d7000c07540d5811205cc06a80ec81f3047c517409d809215ac3c08423007a1e3c04e40e5801a03944ff40f18cd234e2076c0030b11036667e80d90d5103ae57580e781ce2b6a044c0030111039e54c8a3081130f2454480891565036637f8d3e813b34446cc408995de022404e89f881132b9c006809d01b2039c04480eb07f6258451440eb8ec2289a044c5730111039e04a8ae6813b027450240e58446003435589d2813b2b9c263809c81c72a8c56e40cb944e108c06540e187220e1c16c40bd857202f206ec00d1599036600180088143109c05040d180de039a066c3ef17c9032e0008a26819302840ab89e302be29d2055c60111f1024e0068ae280d708bc477401f845e23ea008c027002100265598aef0192002400f8ae680132b9c004806b001a1dec56f408981562b4a035caef15ce00340048adf00d601241fd8b7d013a2812035cae7001a022456f83fb07562b9c0068adf0ae200245788ad3140a1394300898500d609742fc839702550226573800d0012032c049857103fe268c56181690ef60ffc0fa808881972b9c577800d15be28141fa809c80132bbc0048a84803f2b4c4e5800707de1aac5194009803e0324573857115a6001c51984230196092c56183770a520994012879d001219ec37e40cb95a615c405540c9803e0144573800d190a2b7a00fcaef140a2b9c00f8ad3000e00f43c78a32815718043c3401f95ce281400f809d946602562118000803f2b9c1e48571001a02e42188af115be272c1f98075196a1e2c5e183e31a0e183c12f86a90ac232bc5d486ff12aa175c59f8287003e254a049c77b15c102260068917152e0a9c52c408589ae0212035c03d00d6027a03fc40f01b5004e20787048023004c008401f8c7e007a03bc33702dd013e04b857d0862157c1088bf28087026425f4023821a064a00cc907121218cc485401188a60042001c07f00062b7a008c1110909001636086bf12dd000e0118011000a01bc21680030a5a006402185770bfa04a4126810a8087000c0e5852d00860e9a011c01100ee008c02786150a260064044404f800a013c2bb809187f6038a027c0230832025c03b8003000a047c0088090804714b4001842d0396001403b85eb181e006425a84b318c6359c0248945012a05f46d04019824200160018005004600640e5842d039e14b402786310aee027406885fd0c2a04a4097850903d6261c18483a118ca0bec3f780fd03221f32027c003000a008c2968019074e048c284824d02c50066216852d0af6090c13887ad025217f428483a5044a0062011c0110006072c216852d004615dc06885fd0c2a142412681e503d6013a011c011000a000c0e5842d0a5a01dc01185eb0a2602263ea87d101e62d6a011c00300ee072c00280110a5a02246b38091130e12d42a789dd0046024c03a80aa8127000c002801100ee02240e5852d1ace02444c3819d0a6e063404982bb01f605f456180c901e6239c48e814311b9032606c815f02ba275a049c003000a004403b80890a5a359c048819d019102466328b630fe61f540798b8714ee057c18e83170f761f343e8817d0d8206d4075830d019a0372044c003039614244c38c650fe61f540798a77063a1f340f587c680ef000c0e5852d00870934091850902b5004600181490f59002e0948090800b000c29681cb085a001430d860b0bd6261c0a3859c800b136409d80030f5a14b409180d1000a2cd40b28195039610b40e7854f065a36840d981ad001616542c88469061e2cdc01183a30ed20b542b4808901f6010c56184a500222bc2021c8ed1232235415689468023)) (q (ReplayFast.packedGroup 6 0x5ac27181330b0a11ac02f8527010a1b0425984a70956043c1fb848480d728143868024807f0d5c0014025804a00e600184d501d100965698aef010e009401c8a991a2e2b7a01cc087004a02b40338ab2804b298c0438429004a00bc0568039007e01ac542818d03061acc228815519122b0c1df824b02f60eac4ae406b97d2271c1f3869f153d00fe68b89fc8073009401783eb163a281454f89c719122a12017c087005a2aca012c025139500b62c08356804b009401780ae804b00b4012803f007201ac52d80f11546292a01cc03f004a00b401c806b136603aa01cc02d004a00fc035803915c62ec435486ff0802136c5728aaf04ca098201cc025007e01ac0a8809b00722aca035c0ad00cf011c1f38d64807f0254012802d007e022403f805b17621a843568b0b04ca024a01fc025015a011c0168d13003a01fc036805a804b0094017c42913590096016802f019a0104044807f004a0224056806a804b022403f824b00b600fc31880090ad6019421280d701260ddc012403f811202b407683a701e6060c0c6896501f2024a017c3ad005a00bc06a80c3019e08d46648065007e034a017c08b0756022c30080ad00822a240c6804911d500b668b8091015e033401783ab005a019c30083b080cf00bc01680ad008e025400e807f085a0fec696851b0c020f445d881610d520f145d4868908b2116c06e8529038a072466285410bc20e4c05d402d805a01bc4e1802d00de273c017802d00de02b4083818d00ce26c2037c2c9140900b60178091015e0eac0164049830601fa016c0cd07f601e408081cd0c021f94068806f00820114016402f93962b4c024802f01fa2acc4d983f9023a136c2b58cfd0d521bfc132828715e20df45424049805e03f404880af019a012403783fb011e082c04980f901b100be07e808701fe265c017810789c63452017c11d049615ac4dc8265005e26ba07fc0ff0592281a07fc2c913da26cc16483f9023a136c2b589e71412060c34940fd843a021a045c235008100a622a802901b5002e045800a81f71b1c0ce822c81f315ac2b7800881ef14a45dc40f19532292201fc03f01ad03ae5458a81153229ca01cca99140900861138038803f01ec00f4013882e004a008c021002103a6277800281cf15e400140e58b2a164423c897681c702bc00e80cc8003000416540dd80022a6a06bc001158103560008a0281a7000454e40cf80022b72066c00115d1030e0008a60817700041f840b380022b22058c00115a102be0008ace814b000453d40978002294204ac00114b9024e0008ab0812300044e4408780022b9a03fc0011505018e0008aec80b7000456d405780022a4a028c00113ed01060008a00807728c4000c43300060002017cdab15850036161833e80032bbc00680570866131c519802f08460004559803b00fe00bc02b800d00de018c1f3801d18ee1e9c0838079007a108c542809f0d461d14052800d00a22bc201dcab3005e015c211801d001a01ec3008a9f0ef21a8c3a28a85014a1de435486890dc22ea401e8529007609a402040518afe0e2c068848102023524048402f80ae2814017805b086600342638087146601445594087886600340448a8480b708d4017c05b150a003421984c7146600bc035c18d00cf060c04a405b95120032028c24b00a22b0a02bc02f15a501462b882650f3a014437d403982f200e2028c6ad164e329c67d40418a82071457e8cc503b20b743748398805f0f24006c9cb00822b4c03f8051008200bc006853700ad014603f8041083e2b4a006c00d00a20354571405181ae014420f80d500a20104017805780ae015613e82570e7601aa028c04101aa2b5a00fc27d0e76007a020c9cb0082014406a842307de02ec273405181aa0104219827d000e28ca020c041156501360b6813301e101062198003005e01340288d31046a00340208ae080a310cc001802f009a34c40288092808310cc1f7804080a30e54502404d94660354033802f00a22bbc026824100a901361f7804d1912298a028c067005e02c41228241015e0904122805b006e0fbc1d6817102d2014426c80870782115c26685f9012e02cc5508ac5054e09cc06980fe816709040cb409782e20fbc02881690482025a058c0671a022a12057c3ef14ee07a4543409794ca1bdc5224087806e108c0664067805e0fbc0238a0480ab2a7c21183ef09f61bdc4ca87250e521ab43a3819a80a3108c01b83ef0e521c9c3a38939019900ee0e28c3319f900be55989cb005e019c01d80dc8087123c5e2403b8866000c049870d015e08d42198c2309e62794542800d00a2066404b80b3145e10c459587a500b2306c0bf836702a6010c6c583e700aa296c08c8c050d2e1a6c5d286d7034a0dc401d807d0a8212ec04340af80a210cc0cc8d6100aa2794542805b0846033a033c433000600bc20f8ad7005e107c6988a2b0e1a019c211805b015e092c0718a7e815f019c02d8423015e29fc52a8a9f01c6030c0aa80b1048a05ec40940e3819e2aea033c097199205c40718a5500ce2aea071c19d0d8e303a067c159030604c40674067860e019a059c2c508e6076a057c0350066290a017c00d005e02cc057402f940a02bc03f802f07e6341c24182750f2205fc218807507c610cc001818f059a038c2338499181a26240a084ed0956) (q (ReplayFast.packedGroup 6 0x9a015c0211419009e0ca8a05004300e400383bd000a00b439d83ab00c202aa00dca63000a0afc56f8039000e13541fb8cd915e1005e01c80148027004c0034005800a009a007c00f002601ac05c83e7002e044c05e807d006e030c02c80810d2e1a8c67e8a04802f003c03e8021002e002c009802b0042005c02580ad001e002c00d8045006204b4235852b013a1764253805300e22ffc023848480a701ac05d8caf00e900c605c801b008a00c402f404580a60acc5eb401b80d6006a009c01309ba03a4022405d80620bdc17f805c808b2bbc0ca800b002a000402a89e9163e039c0258019008a282a018c06900ed0006018819500010116026802f0a5227cc50689df060e1ea2018c06f003201bc00a809d002600d4018807b13e214a402689db06ea1c6c4fd403180d6031436f83e7163e15ac47f803517861a9434c86a90dfe2ea401880f7162a13cc627807304be0a1c18b8aba802b021c007c015001e01940164015801e02645948045005e1cec03088ee801f0d5c0bd80a7001e019c03980150016092c1d584d50ab213c422f407d80be02e200cc06b016202b400c4017816e157400b407b860e27c203bc07b0121018603d808e80bf10044e540138026272a022c0451395009605180248053028c014405580aa00ba01dc03b0069000e001809480b7000c04b404d809a000a027c0a30149007e4c4801e8037006c06380c2809b2c7c067804d065900d604f800b0125000e001805b181a01da001c0930006010403b804f153e01dc5a483e7172e13cc0138061006a085402f40038126000c00380af172e13cc03e86a9175203340648b1480fb2f0c0134077815e000c003406f800e02ba02fc1d70dba020a027c0a316922e5c282812501ca1234060402d8e1a0e6c12580a900d635ac26a806f005a01dc03580b3018a012c0278623017e16c402e8519123900b6037806b0496031426a8d6b0f26054c1cd804b009e02d401680bf00fa03d448e808d00be1462016c0bf158e24dc49a8637005901be005800114fd01b6045806e805b00b40364017885e005a032c02d00c90076016801c804b022c0124013805a004a067c02d0371032601680f88053022c01440c5811603ea004c02d0011013e0278016804700b401140c3818a005a060c08b028902fe01680f2817b041400b40bb8c1e005a003c017005a001a05ccccb002d02de65a8016816b00b46a640b3811608da058ccbf002d02b605c8016814b022c231407180e2005a051c431002d028601680ec813f00b45554093805a024a04ec02d04b102660168254812300b4119408f805a08ba03ac0b7002d01ce57d801680d710ac00b4069802e01cc1008afa8093022c00b821100922fca033c0170aba2bea02fc05f0c9218f432a899080bf017c322864f1325017e4c68637131d010e12b802d805a021a01ec467190100ae5028a8515a62b7c15f8a62800b005c0a789ca8003010c0008a85002e00f40028afb04be02fc00b8431197e02e400cc02b002d001600b843117d20f9c65c856b09ba2bfc02c80691396001412f80b500ce2aca002c08b002e10c45f4807100ea1c6c65f80db07ce137405c8597000a022c00b8431197e036c05c859701d215a420b802b01160ecc311828f04de16c42428785094d001600b808b086201d438d8af1197e036c26e80e901722bfc04d85230056164c12c8ac301f6188c0028018800301fc00180008087005c01c805f000e01fc021804080bf005c218813d0072281400b843101720ef45428cb91796271c5e28cbf00ca0eac0c3800f002a2bec2ae855909e201ac259805e8117026400b4055813601ec02a40898ade040a03cc30717aa20e414c85f917b2102a037c09d062101b64968d4d11c101ae04c842b0459003600680c080cf00c45e186a90d4a1bfc34c828717ee020200ec631004603b44b540018002033400e800680cb271c34e405f82e613740708115038205cc26e8b0d01be1d92024c36d01b5011e2ca859a804f009c048403f838a3314065403b8ade032a013c3c90002000c26380ae804b143414b4023800603342b780928003000401d4017946600060008011810e002e21483fd0dc500060438d1700162b34035800b0002039c56b8011153216045554011815e002e56f80010022005c01280ad01ce160400540178002004403585810852039c2b584d508860f9c00b803d160a2a2a00bc0171565004600080e70ad601ac00880e30112046c04980cd002f109401e83ad013e337c34280170d4216ac27a82670e5e25242f1844b15e613e43b88bb90e16177c39f4011802201aa000c03f06ae0002005c00b00da03ba005c133025a002a009c9b301110006000806b00b6033454c80928003000458f8012804310a4223401381c601aa008c03d160a01fa000c06b015a0044000801300ce04e4565809b19361abc35180c8802702b408d8047015d000604d82b70092000400980a10165004e024803d01461a843568c9b00b500460358025015a05e40428011004210a4033805f088204e400983e70a362b342128065171d0086201811b008e24f458780b0802302140bc846b015a04dc15b8021029a04d405e80110bb212a41f38047014a02cc08b80568017014c2718429026605b42c2846b065a173415d8c3716e20a4c31180270afa002c01181ba80db) (ReplayFast.packedGroup 4 0x5000200e400a800b000e02bc2338093001218c401180a10022007c4ba83f309e600a42928041019a000c0a5807e801700e400a800d00162b4a006c005005e00e426a80a3001218c4024800f00ba010c39d88ee8003028c0028039002600bc00b800d00162b5c0588001003201b402180550e76018403d8966801b00e4009801b019600140178039002601445e186a90d121bfc02d8033001200ec26c804d0002015c021852901ee00fc6a280890bf20c041b8864f001a035a00dc9e5005e004423389750a0a2ecc26c80090c6200e44c3813f009e09bc012401180720024002873b00c2010c00e400980222b4c01c801300122a3401c804b000d0026002801b004202bc2338017006a00e4013802b001201545d989750a0a00b44c3803c805b00e430c866b1202035a015c02100c5009e010801700810086005801b00962b6200dc195005e006c04d80210059006e0158039004e00dc00d802b805e009c0ca870d008a00c40ab802a808b1c340ca808503f100de0ab815513c100c601c8157141d00b601c80151415009e013803915dd009e578801b0e1a00bc013808508d62b0c5a886a116061aa438c86890072001c26a806b013a031403c40278e1a281200dc02f0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19026 : (runProg 6 (evenMask 217) (s19026,get4 s19026 0) p19026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h22 h38 h47 h52 h72 h77 h85 h102 h108 h110 h111 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6673 u47 47) u52 52) u111 111) u116 116)
  have u89 := (R (R (R (R Z6674 u47 47) u52 52) u111 111) u116 116)
  have u59 := (R (R (R (R Z6675 u47 47) u52 52) u111 111) u116 116)
  have u123 := (R (R (R (R Z6676 u47 47) u52 52) u111 111) u116 116)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s19026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4080,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),(R (R Z7012 u52 52) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z1862 108),(R Z3181 u46 46)⟩,⟨⟨(R Z163 u8 8),Z4556,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1208,(R (R Z7457 u52 52) u116 116),Z1208,Z1208⟩,(R u108 Z2198 108),Z3319⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1447,Z2573,Z3563⟩,⟨⟨(R u13 Z725 13),(R Z5491 u22 22),(R u13 Z725 13),(R u13 Z725 13)⟩,Z1629,(R u119 Z2895 119),Z3814⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4240,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,(R (R Z7114 u52 52) u116 116),Z1018,Z1018⟩,(R u37 Z1959 37),(R u110 Z3204 110)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4624,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1252 u72 72),(R (R Z7558 u47 47) u111 111),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u108 Z2268 108),Z3372⟩,⟨⟨(R Z588 u44 44),(R (R Z4842 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1521 u22 22),(R u119 Z2639 119),Z3619⟩,⟨⟨Z793,Z6745,Z793,Z793⟩,Z1653,(R u57 Z2949 57),Z3863⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4352 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,(R (R Z7198 u52 52) u116 116),Z1133,Z1133⟩,(R Z2058 u102 102),Z3272⟩,⟨⟨(R u1 Z408 1),Z4704,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1356 u89 89),(R (R Z7708 u52 52) u116 116),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u110 Z2371 110),Z3433⟩,⟨⟨Z612,(R (R Z4866 u8 8) u72 72),Z612,Z612⟩,Z1549,(R (R Z2778 u22 22) u38 38),Z3670⟩,⟨⟨(R Z829 u72 72),(R (R Z6843 u47 47) u111 111),(R Z829 u72 72),(R Z829 u72 72)⟩,(R Z1734 u38 38),(R u121 Z2981 121),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4456,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1149 21),Z7269,(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u108 Z2145 108),Z3299⟩,⟨⟨Z482,(R (R Z4761 u8 8) u72 72),Z482,Z482⟩,⟨(R u27 Z1398 27),(R (R Z7788 u47 47) u111 111),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u108 Z2478 108),Z3495⟩,⟨⟨Z682,Z5127,Z682,Z682⟩,(R u91 Z1585 91),(R u119 Z2850 119),Z3756⟩,⟨⟨Z920,Z6914,Z920,Z920⟩,Z1813,(R u57 Z3112 57),(R (R Z4022 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4100,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z985,(R (R Z7030 u47 47) u111 111),Z985,Z985⟩,(R u37 Z1885 37),(R u110 Z3187 110)⟩,⟨⟨Z187,Z4572,Z187,Z187⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z7482 u47 47) u111 111),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u108 Z2255 108),Z3326⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R (R Z1494 u77 77) u85 85) u89 89),Z2585,Z3572⟩,⟨⟨Z758,(R Z5508 u22 22),Z758,Z758⟩,Z1640,(R Z2911 u116 116),Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4280,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,(R (R Z7132 u47 47) u111 111),Z1029,Z1029⟩,(R u119 (R u101 Z1987 101) 119),(R (R (R Z3236 u47 47) u55 55) u59 59)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4648,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1329 u25 25),(R (R Z7647 u47 47) u111 111),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u108 Z2273 108),Z3378⟩,⟨⟨Z596,(R (R Z4849 u8 8) u72 72),Z596,Z596⟩,Z1527,(R u37 (R u21 Z2710 21) 37),Z3635⟩,⟨⟨(R Z801 u8 8),(R (R Z6760 u52 52) u116 116),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1657,(R u57 Z2953 57),Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4388,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R (R Z7234 u52 52) u116 116),Z1137,Z1137⟩,(R (R Z2063 u72 72) u102 102),Z3276⟩,⟨⟨(R u65 Z441 65),Z4720,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1365 27),Z7733,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u110 (R Z2379 u102 102) 110),Z3443⟩,⟨⟨(R u13 Z637 13),(R (R Z4883 u8 8) u72 72),(R u13 Z637 13),(R u13 Z637 13)⟩,(R u27 Z1554 27),Z2792,Z3694⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z6859 u52 52) u116 116),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1760 u102 102),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3992 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4472,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1160 21),(R (R Z7287 u52 52) u116 116),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u110 (R u108 Z2155 108) 110),Z3304⟩,⟨⟨Z501,(R (R Z4774 u8 8) u72 72),Z501,Z501⟩,⟨(R u27 Z1402 27),(R (R Z7809 u47 47) u111 111),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u57 Z2490 57),Z3510⟩,⟨⟨Z708,(R Z5317 u22 22),Z708,Z708⟩,(R u91 Z1592 91),(R u119 Z2858 119),Z3775⟩,⟨⟨Z926,(R (R Z6942 u52 52) u116 116),Z926,Z926⟩,Z1819,(R u121 Z3137 121),(R (R Z4032 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4120,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,Z7042,Z995,Z995⟩,(R u101 Z1896 101),Z3195⟩,⟨⟨Z191,Z4588,Z191,Z191⟩,⟨Z1236,(R (R Z7518 u52 52) u116 116),Z1236,Z1236⟩,(R u108 Z2260 108),Z3339⟩,⟨⟨(R u91 Z558 91),(R (R Z4827 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R (R Z1499 u77 77) u85 85) u89 89),(R Z2589 u116 116),Z3579⟩,⟨⟨(R (R Z774 u77 77) u111 111),Z5752,(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,Z1644,(R u121 Z2931 121),Z3839⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4308,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1039 u116 116),(R (R Z7148 u52 52) u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u119 (R u101 Z2000 101) 119),Z3264⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4668,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1345,(R (R Z7663 u52 52) u116 116),Z1345,Z1345⟩,(R u37 (R u13 Z2296 13) 37),Z3385⟩,⟨⟨Z603,(R (R Z4854 u8 8) u72 72),Z603,Z603⟩,Z1538,(R u101 Z2734 101),Z3644⟩,⟨⟨Z813,(R (R Z6789 u52 52) u116 116),Z813,Z813⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2973 121),Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4408,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,Z7249,Z1141,Z1141⟩,Z2086,Z3281⟩,⟨⟨Z463,(R (R Z4740 u8 8) u72 72),Z463,Z463⟩,⟨(R u91 Z1381 91),Z7747,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2455,Z3449⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R Z4890 u8 8) u72 72),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,(R u27 Z1564 27),(R Z2802 u102 102),Z3713⟩,⟨⟨Z887,(R (R Z6880 u52 52) u116 116),Z887,Z887⟩,Z1765,(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4520,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1182,(R (R Z7429 u47 47) u111 111),Z1182,Z1182⟩,(R u108 Z2159 108),Z3308⟩,⟨⟨Z508,(R (R Z4787 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1422 91),(R (R (R (R Z7845 u47 47) u52 52) u111 111) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2537,Z3519⟩,⟨⟨(R u110 Z712 110),(R Z5432 u22 22),(R u110 Z712 110),(R u110 Z712 110)⟩,Z1606,Z2875,Z3786⟩,⟨⟨Z932,Z6982,Z932,Z932⟩,(R (R Z1843 u44 44) u52 52),(R u121 Z3144 121),(R (R Z4040 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4156,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R (R Z7078 u52 52) u116 116),Z1006,Z1006⟩,(R u101 Z1902 101),(R u110 Z3200 110)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4604,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1248 u72 72),(R (R Z7535 u52 52) u116 116),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u108 Z2264 108),Z3353⟩,⟨⟨Z576,(R (R Z4836 u8 8) u72 72),Z576,Z576⟩,Z1507,(R Z2593 u116 116),Z3603⟩,⟨⟨Z783,Z6731,Z783,Z783⟩,Z1649,(R u121 Z2940 121),Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4323 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z7167 u52 52) u116 116),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,(R (R Z2034 u8 8) u38 38),Z3268⟩,⟨⟨(R Z349 u72 72),Z4684,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1352,(R (R Z7684 u52 52) u116 116),Z1352,Z1352⟩,(R u110 Z2362 110),Z3412⟩,⟨⟨Z608,(R (R Z4861 u8 8) u72 72),Z608,Z608⟩,Z1542,Z2754,Z3663⟩,⟨⟨(R Z825 u72 72),(R (R Z6824 u47 47) u111 111),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2977 121),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4432,Z88,Z88⟩,⟨(R Z1145 u85 85),(R (R Z7260 u47 47) u111 111),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2126,Z3294⟩,⟨⟨Z475,(R (R Z4755 u8 8) u72 72),Z475,Z475⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7765 u52 52) u116 116),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u110 (R u108 Z2474 108) 110),Z3473⟩,⟨⟨(R u13 Z674 13),(R (R Z4902 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,(R u27 Z1571 27),(R u119 Z2836 119),Z3719⟩,⟨⟨(R Z908 u22 22),Z6906,(R Z908 u22 22),(R Z908 u22 22)⟩,Z1787,(R (R Z3100 u116 116) u123 123),(R (R Z4012 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u119 Z1194 119),(R (R Z7440 u52 52) u116 116),(R u119 Z1194 119),(R u119 Z1194 119)⟩,Z2163,Z3314⟩,⟨⟨(R u27 Z518 27),(R (R Z4793 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1426 91),Z2558,Z3539⟩,⟨⟨(R u110 Z716 110),(R Z5457 u22 22),(R u110 Z716 110),(R u110 Z716 110)⟩,Z1621,(R u119 Z2888 119),Z3792⟩,⟨⟨(R u27 Z938 27),(R (R Z6997 u52 52) u116 116),(R u27 Z938 27),(R u27 Z938 27)⟩,Z1851,Z3158,(R (R Z4048 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4084,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),Z7013,(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z1867 u116 116),(R Z3182 u46 46)⟩,⟨⟨(R Z164 u8 8),Z4560,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1219,(R (R Z7464 u52 52) u116 116),Z1219,Z1219⟩,(R u108 Z2205 108),Z3321⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u21 Z1449 21),Z2574,Z3564⟩,⟨⟨(R u13 Z726 13),(R Z5492 u22 22),(R u13 Z726 13),(R u13 Z726 13)⟩,Z1631,Z2900,Z3816⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4252,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1021,Z7115,Z1021,Z1021⟩,(R u37 Z1962 37),Z3206⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4628,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R Z1253 u72 72),(R (R Z7563 u52 52) u116 116),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u108 Z2269 108),Z3373⟩,⟨⟨(R Z589 u44 44),(R (R Z4846 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z1524 u22 22),(R (R Z2644 u116 116) u123 123),Z3620⟩,⟨⟨Z796,Z6753,Z796,Z796⟩,Z1654,(R u57 Z2950 57),Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4356 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z7205,Z1134,Z1134⟩,(R (R Z2059 u72 72) u102 102),Z3273⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4708,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R Z1357 u89 89),(R (R (R (R Z7723 u47 47) u52 52) u111 111) u116 116),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u110 Z2374 110),Z3437⟩,⟨⟨(R u13 Z621 13),(R (R Z4867 u8 8) u72 72),(R u13 Z621 13),(R u13 Z621 13)⟩,Z1550,(R (R Z2779 u22 22) u38 38),Z3689⟩,⟨⟨Z830,(R (R Z6844 u52 52) u116 116),Z830,Z830⟩,(R Z1735 u38 38),(R u121 Z2982 121),(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4460,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1150 21),(R (R (R (R Z7283 u47 47) u52 52) u111 111) u116 116),(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u110 Z2148 110),Z3300⟩,⟨⟨Z485,(R (R Z4765 u8 8) u72 72),Z485,Z485⟩,⟨(R u27 Z1399 27),(R (R Z7791 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u108 Z2479 108),Z3496⟩,⟨⟨Z683,Z5141,Z683,Z683⟩,(R u91 Z1586 91),(R u119 Z2853 119),Z3762⟩,⟨⟨Z921,Z6936,Z921,Z921⟩,Z1814,(R u57 Z3118 57),(R (R Z4024 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4108,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R (R Z7031 u52 52) u116 116),Z989,Z989⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u110 Z3192 110)⟩,⟨⟨(R Z188 u72 72),Z4576,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1228,(R (R Z7483 u52 52) u116 116),Z1228,Z1228⟩,(R u108 Z2256 108),Z3327⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R Z1495 u85 85) u89 89),Z2586,Z3574⟩,⟨⟨(R Z771 u77 77),Z5732,(R Z771 u77 77),(R Z771 u77 77)⟩,Z1641,(R u57 Z2915 57),Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4288,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z7133 u52 52) u116 116),Z1032,Z1032⟩,(R u101 Z1988 101),(R u119 Z3239 119)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4652,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1330 u25 25),(R (R Z7648 u52 52) u116 116),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u108 Z2275 108),Z3380⟩,⟨⟨(R u108 Z598 108),(R (R Z4851 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1529,(R u37 (R u21 Z2719 21) 37),Z3639⟩,⟨⟨(R Z802 u8 8),Z6761,(R Z802 u8 8),(R Z802 u8 8)⟩,Z1658,(R u57 Z2954 57),Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4396,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,Z7235,Z1138,Z1138⟩,(R u57 Z2067 57),Z3277⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4724,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7736 u47 47) u111 111),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u110 (R Z2380 u102 102) 110),Z3445⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R Z4886 u8 8) u72 72),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,(R u27 Z1558 27),Z2794,Z3696⟩,⟨⟨(R u65 Z866 65),(R (R (R (R Z6874 u47 47) u52 52) u111 111) u116 116),(R u65 Z866 65),(R u65 Z866 65)⟩,(R Z1761 u102 102),(R (R Z3074 u52 52) u59 59),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1162 21),(R (R Z7289 u52 52) u116 116),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u110 (R u108 Z2156 108) 110),Z3305⟩,⟨⟨Z504,(R (R Z4778 u8 8) u72 72),Z504,Z504⟩,⟨(R u27 Z1403 27),(R (R Z7812 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2511,Z3512⟩,⟨⟨Z709,(R Z5323 u22 22),Z709,Z709⟩,(R u91 Z1596 91),Z2859,Z3776⟩,⟨⟨Z927,(R (R Z6955 u52 52) u116 116),Z927,Z927⟩,Z1822,(R u121 Z3138 121),(R (R Z4034 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4131 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,Z7043,Z1000,Z1000⟩,(R u101 Z1898 101),(R u110 Z3196 110)⟩,⟨⟨(R Z192 u72 72),Z4592,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1240,Z7523,Z1240,Z1240⟩,(R u108 Z2261 108),Z3341⟩,⟨⟨Z565,(R (R Z4828 u8 8) u72 72),Z565,Z565⟩,Z1500,(R Z2590 u116 116),Z3598⟩,⟨⟨(R (R Z776 u77 77) u111 111),Z5872,(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,Z1646,(R u121 Z2932 121),Z3840⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4312,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u116 116),(R (R (R (R Z7163 u47 47) u52 52) u111 111) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2011,Z3265⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4672,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1347,(R (R (R (R Z7678 u47 47) u52 52) u111 111) u116 116),Z1347,Z1347⟩,(R u110 (R u101 Z2307 101) 110),Z3386⟩,⟨⟨(R u108 Z604 108),(R (R Z4856 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1539,(R u119 (R u101 Z2738 101) 119),Z3645⟩,⟨⟨Z815,(R (R Z6801 u47 47) u111 111),Z815,Z815⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2974 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4420,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1142 u85 85),(R (R Z7252 u47 47) u111 111),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u121 Z2106 121),Z3282⟩,⟨⟨Z466,(R (R Z4745 u8 8) u72 72),Z466,Z466⟩,⟨(R u91 Z1387 91),(R (R (R (R Z7759 u47 47) u52 52) u111 111) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R (R Z2458 u44 44) u46 46) u47 47),Z3469⟩,⟨⟨Z671,(R (R Z4898 u8 8) u72 72),Z671,Z671⟩,(R u27 Z1565 27),(R Z2803 u102 102),Z3715⟩,⟨⟨Z898,Z6892,Z898,Z898⟩,Z1773,(R u108 Z3090 108),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4524,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u119 Z1183 119),(R (R Z7430 u52 52) u116 116),(R u119 Z1183 119),(R u119 Z1183 119)⟩,(R u110 Z2160 110),Z3310⟩,⟨⟨Z509,(R (R Z4788 u8 8) u72 72),Z509,Z509⟩,(R u91 Z1423 91),Z2541,Z3521⟩,⟨⟨(R u110 Z713 110),(R Z5441 u22 22),(R u110 Z713 110),(R u110 Z713 110)⟩,Z1610,Z2879,Z3787⟩,⟨⟨Z933,(R (R Z6988 u52 52) u116 116),Z933,Z933⟩,(R u108 Z1846 108),(R u121 Z3149 121),(R (R Z4042 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1011 u52 52),(R (R Z7091 u52 52) u116 116),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u101 Z1903 101),(R u110 Z3201 110)⟩,⟨⟨Z247,Z4608,Z247,Z247⟩,⟨Z1249,(R (R Z7542 u52 52) u116 116),Z1249,Z1249⟩,(R u108 Z2265 108),Z3355⟩,⟨⟨Z577,(R (R Z4837 u8 8) u72 72),Z577,Z577⟩,Z1512,Z2594,Z3613⟩,⟨⟨Z784,Z6736,Z784,Z784⟩,Z1650,(R u121 Z2942 121),Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4332 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z7169 u52 52) u116 116),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,(R (R Z2035 u8 8) u38 38),Z3269⟩,⟨⟨(R Z350 u72 72),Z4688,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1353,(R (R Z7693 u52 52) u116 116),Z1353,Z1353⟩,(R u110 Z2365 110),Z3413⟩,⟨⟨(R u108 Z609 108),(R (R Z4862 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1543,Z2764,Z3665⟩,⟨⟨Z826,(R (R Z6825 u52 52) u116 116),Z826,Z826⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2978 121),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4436,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1146 u85 85),(R (R Z7261 u52 52) u116 116),(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2137,Z3295⟩,⟨⟨Z478,(R (R Z4756 u8 8) u72 72),Z478,Z478⟩,⟨(R u27 Z1395 27),(R (R Z7772 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u110 Z2475 110),Z3475⟩,⟨⟨(R u13 Z676 13),(R (R Z4903 u8 8) u72 72),(R u13 Z676 13),(R u13 Z676 13)⟩,(R u27 Z1572 27),(R u119 Z2837 119),Z3721⟩,⟨⟨(R Z909 u22 22),Z6907,(R Z909 u22 22),(R Z909 u22 22)⟩,Z1788,Z3105,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4544,Z141,Z141⟩,⟨(R Z1195 u85 85),Z7445,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2170,Z3315⟩,⟨⟨(R u27 Z520 27),(R (R Z4795 u8 8) u72 72),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u91 Z1427 91),Z2560,Z3545⟩,⟨⟨(R u110 Z717 110),(R Z5461 u22 22),(R u110 Z717 110),(R u110 Z717 110)⟩,Z1622,(R u119 Z2889 119),Z3810⟩,⟨⟨(R u27 Z941 27),Z7000,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z1853 108),Z3160,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4088,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z977 91),(R (R (R (R Z7027 u47 47) u52 52) u111 111) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1879 37),(R Z3184 u46 46)⟩,⟨⟨(R Z166 u8 8),Z4564,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R (R (R Z7479 u47 47) u52 52) u111 111) u116 116),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R (R Z2222 u111 111) u123 123),Z3322⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u13 Z1450 13),Z2577,Z3568⟩,⟨⟨Z729,(R Z5495 u22 22),Z729,Z729⟩,Z1634,Z2901,Z3817⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4256 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1026,(R (R Z7124 u52 52) u116 116),Z1026,Z1026⟩,(R u37 Z1971 37),Z3211⟩,⟨⟨(R Z294 u72 72),Z4636,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1307,(R (R Z7638 u47 47) u111 111),Z1307,Z1307⟩,(R u108 Z2271 108),Z3375⟩,⟨⟨(R Z590 u44 44),(R (R Z4847 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z1525 u22 22),Z2700,Z3632⟩,⟨⟨(R Z798 u8 8),Z6754,(R Z798 u8 8),(R Z798 u8 8)⟩,Z1655,(R u57 Z2951 57),Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4364 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,(R (R Z7210 u47 47) u111 111),Z1135,Z1135⟩,(R (R Z2060 u72 72) u102 102),Z3274⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z4712,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R Z1358 u89 89),(R (R Z7727 u52 52) u116 116),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u110 (R Z2376 u102 102) 110),Z3439⟩,⟨⟨(R u13 Z628 13),(R (R Z4869 u8 8) u72 72),(R u13 Z628 13),(R u13 Z628 13)⟩,Z1551,Z2781,Z3690⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6845,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1737 u38 38),Z2998,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4464,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1151 21),(R (R Z7284 u47 47) u111 111),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u110 Z2150 110),Z3301⟩,⟨⟨Z488,(R (R Z4766 u8 8) u72 72),Z488,Z488⟩,⟨(R u27 Z1400 27),(R (R Z7793 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u108 Z2480 108),Z3508⟩,⟨⟨Z685,Z5264,Z685,Z685⟩,(R u91 Z1590 91),(R u119 Z2855 119),Z3763⟩,⟨⟨Z922,Z6938,Z922,Z922⟩,Z1817,(R u121 Z3132 121),(R (R Z4026 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4112,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z990,(R (R Z7033 u52 52) u116 116),Z990,Z990⟩,(R u101 Z1894 101),Z3193⟩,⟨⟨(R Z189 u72 72),Z4580,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1229,(R (R Z7485 u52 52) u116 116),Z1229,Z1229⟩,(R u108 Z2258 108),Z3331⟩,⟨⟨(R u91 Z555 91),(R (R Z4814 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R Z1496 u77 77) u89 89),Z2587,Z3575⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z5750,(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,Z1642,(R u57 Z2926 57),Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4292,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1037 u116 116),Z7134,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u119 (R u101 Z1996 101) 119),(R u119 Z3246 119)⟩,⟨⟨Z300,Z4656,Z300,Z300⟩,⟨(R Z1331 u25 25),Z7649,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2276,Z3382⟩,⟨⟨(R u108 Z600 108),(R (R Z4852 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1530,(R u119 (R u101 Z2729 101) 119),Z3641⟩,⟨⟨Z806,Z6779,Z806,Z806⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2955 57),Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4400,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z7238,Z1139,Z1139⟩,(R u57 Z2070 57),Z3279⟩,⟨⟨Z459,Z4728,Z459,Z459⟩,⟨(R u91 Z1379 91),(R (R Z7737 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u110 (R Z2381 u102 102) 110),Z3446⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R (R Z4887 u8 8) u72 72),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,(R u27 Z1559 27),Z2797,Z3701⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z6875 u47 47) u111 111),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,Z1762,(R (R Z3075 u44 44) u59 59),(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1173 u55 55),(R (R Z7406 u47 47) u111 111),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u108 Z2157 108),Z3306⟩,⟨⟨Z506,(R (R Z4782 u8 8) u72 72),Z506,Z506⟩,⟨(R u27 Z1404 27),(R (R Z7814 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2516 121),Z3514⟩,⟨⟨(R u110 Z710 110),Z5415,(R u110 Z710 110),(R u110 Z710 110)⟩,(R u91 Z1597 91),Z2873,Z3783⟩,⟨⟨Z930,(R (R Z6977 u47 47) u111 111),Z930,Z930⟩,Z1825,(R u121 Z3142 121),(R (R Z4036 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4132 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R (R Z7049 u52 52) u116 116),Z1001,Z1001⟩,(R u101 Z1899 101),(R u110 Z3198 110)⟩,⟨⟨(R Z193 u72 72),Z4596,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1242,Z7528,Z1242,Z1242⟩,(R u108 Z2262 108),Z3351⟩,⟨⟨Z567,(R (R Z4831 u8 8) u72 72),Z567,Z567⟩,Z1501,(R Z2591 u116 116),Z3599⟩,⟨⟨Z777,Z6722,Z777,Z777⟩,Z1647,(R u121 Z2933 121),Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4316 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u116 116),(R (R Z7164 u47 47) u111 111),(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2028,Z3266⟩,⟨⟨Z343,Z4676,Z343,Z343⟩,⟨Z1348,(R (R Z7679 u47 47) u111 111),Z1348,Z1348⟩,(R u110 (R u101 Z2310 101) 110),Z3388⟩,⟨⟨Z605,(R (R Z4857 u8 8) u72 72),Z605,Z605⟩,Z1540,(R u119 (R u101 Z2740 101) 119),Z3656⟩,⟨⟨Z816,(R (R Z6802 u52 52) u116 116),Z816,Z816⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2975 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4424,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1143 u85 85),(R (R Z7253 u52 52) u116 116),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2112,Z3283⟩,⟨⟨Z471,(R (R Z4749 u8 8) u72 72),Z471,Z471⟩,⟨(R u91 Z1388 91),(R (R Z7760 u47 47) u111 111),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u110 (R u108 Z2472 108) 110),Z3470⟩,⟨⟨(R u13 Z672 13),(R (R Z4900 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,(R u27 Z1566 27),(R Z2804 u102 102),Z3716⟩,⟨⟨(R Z904 u22 22),(R (R Z6897 u52 52) u116 116),(R Z904 u22 22),(R Z904 u22 22)⟩,Z1782,(R u108 Z3094 108),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4528,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u119 Z1184 119),Z7434,(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u110 Z2161 110),Z3312⟩,⟨⟨Z510,(R (R Z4789 u8 8) u72 72),Z510,Z510⟩,(R u91 Z1424 91),Z2547,Z3522⟩,⟨⟨Z714,(R Z5443 u22 22),Z714,Z714⟩,Z1614,(R (R Z2881 u52 52) u55 55),Z3789⟩,⟨⟨Z934,Z6992,Z934,Z934⟩,Z1848,(R u121 Z3150 121),(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4180,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1014 u52 52),Z7092,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R (R u101 Z1904 101) u102 102),Z3202⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4616,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1250 u72 72),Z7543,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u108 Z2266 108),Z3357⟩,⟨⟨Z579,(R (R Z4838 u8 8) u72 72),Z579,Z579⟩,Z1513,(R (R (R Z2616 u52 52) u55 55) u59 59),Z3614⟩,⟨⟨Z787,Z6737,Z787,Z787⟩,Z1651,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4336 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z7194,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,(R (R Z2037 u8 8) u38 38),Z3270⟩,⟨⟨Z352,Z4692,Z352,Z352⟩,⟨(R Z1354 u89 89),(R (R Z7700 u47 47) u111 111),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u110 Z2367 110),Z3415⟩,⟨⟨(R u108 Z610 108),(R (R Z4864 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,Z1547,(R (R Z2776 u22 22) u38 38),Z3666⟩,⟨⟨(R Z827 u72 72),Z6829,(R Z827 u72 72),(R Z827 u72 72)⟩,Z1712,(R u121 Z2979 121),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4444,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1147,(R (R Z7267 u47 47) u111 111),Z1147,Z1147⟩,(R (R Z2140 u44 44) u46 46),Z3297⟩,⟨⟨Z480,(R (R Z4757 u8 8) u72 72),Z480,Z480⟩,⟨(R u27 Z1396 27),Z7773,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u110 Z2476 110),Z3489⟩,⟨⟨(R u13 Z677 13),Z5067,(R u13 Z677 13),(R u13 Z677 13)⟩,(R u91 Z1580 91),(R u119 Z2839 119),Z3722⟩,⟨⟨Z910,Z6908,Z910,Z910⟩,Z1799,(R u57 Z3106 57),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z4548,Z161,Z161⟩,⟨Z1201,(R (R Z7448 u47 47) u111 111),Z1201,Z1201⟩,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3316⟩,⟨⟨(R u27 Z522 27),(R (R Z4798 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1428 91),Z2561,Z3546⟩,⟨⟨(R Z718 u77 77),(R Z5462 u22 22),(R Z718 u77 77),(R Z718 u77 77)⟩,Z1626,(R u119 Z2893 119),Z3811⟩,⟨⟨(R u27 Z945 27),(R (R Z7005 u52 52) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u108 Z1855 108),Z3173,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4096,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),(R (R Z7028 u47 47) u111 111),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1880 37),Z3186⟩,⟨⟨(R Z167 u8 8),Z4568,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z7480 u47 47) u111 111),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u108 Z2254 108),Z3325⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u21 (R u13 Z1455 13) 21),Z2584,Z3570⟩,⟨⟨Z755,(R Z5506 u22 22),Z755,Z755⟩,Z1635,Z2905,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4276,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z7128,Z1027,Z1027⟩,(R u101 Z1985 101),(R (R Z3233 u55 55) u59 59)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4644,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1324,(R (R Z7639 u52 52) u116 116),Z1324,Z1324⟩,(R u108 Z2272 108),Z3376⟩,⟨⟨(R Z591 u44 44),(R (R Z4848 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,(R Z1526 u22 22),(R u37 Z2708 37),Z3633⟩,⟨⟨(R Z799 u8 8),(R (R Z6759 u47 47) u111 111),(R Z799 u8 8),(R Z799 u8 8)⟩,Z1656,(R u57 Z2952 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4372,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1136,(R (R Z7233 u47 47) u111 111),Z1136,Z1136⟩,(R (R Z2061 u72 72) u102 102),Z3275⟩,⟨⟨(R u65 Z434 65),Z4716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1364 27),(R (R Z7729 u52 52) u116 116),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u110 (R Z2377 u102 102) 110),Z3441⟩,⟨⟨(R u13 Z634 13),(R (R Z4874 u8 8) u72 72),(R u13 Z634 13),(R u13 Z634 13)⟩,Z1552,Z2790,Z3691⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z6852 u52 52) u116 116),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1759 u102 102),Z3052,(R (R (R Z3990 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4468,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,(R (R Z7286 u47 47) u111 111),Z1154,Z1154⟩,(R u110 (R u108 Z2154 108) 110),Z3303⟩,⟨⟨Z497,(R (R Z4773 u8 8) u72 72),Z497,Z497⟩,⟨(R u27 Z1401 27),(R (R (R (R Z7808 u47 47) u52 52) u111 111) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2481,Z3509⟩,⟨⟨Z688,(R Z5315 u22 22),Z688,Z688⟩,(R u91 Z1591 91),(R u119 Z2856 119),Z3773⟩,⟨⟨Z924,(R (R Z6941 u47 47) u111 111),Z924,Z924⟩,Z1818,(R u121 Z3136 121),(R (R Z4028 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z7035,Z992,Z992⟩,(R u101 Z1895 101),(R u110 Z3194 110)⟩,⟨⟨(R Z190 u72 72),Z4584,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1232,(R (R Z7507 u47 47) u111 111),Z1232,Z1232⟩,(R u108 Z2259 108),Z3337⟩,⟨⟨(R u91 Z557 91),(R (R Z4826 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R (R Z1498 u77 77) u85 85) u89 89),(R Z2588 u116 116),Z3578⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z5751,(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,Z1643,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3835⟩⟩,⟨⟨⟨Z35,Z4300,Z35,Z35⟩,⟨(R Z1038 u116 116),(R (R Z7141 u52 52) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u101 Z1997 101),(R (R Z3260 u111 111) u123 123)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4660,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1344,(R (R Z7656 u52 52) u116 116),Z1344,Z1344⟩,(R u37 (R u13 Z2294 13) 37),Z3384⟩,⟨⟨Z602,(R (R Z4853 u8 8) u72 72),Z602,Z602⟩,Z1534,(R u101 Z2732 101),Z3642⟩,⟨⟨Z807,(R (R Z6788 u47 47) u111 111),Z807,Z807⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2956 57),Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4404,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R (R Z7244 u52 52) u116 116),Z1140,Z1140⟩,(R u57 Z2076 57),Z3280⟩,⟨⟨Z462,Z4732,Z462,Z462⟩,⟨(R u91 Z1380 91),(R (R Z7744 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2435,Z3447⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R (R Z4888 u8 8) u72 72),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,(R u27 Z1560 27),(R Z2800 u102 102),Z3708⟩,⟨⟨Z883,(R (R Z6878 u52 52) u116 116),Z883,Z883⟩,(R Z1763 u102 102),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4516,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u119 Z1181 119),(R (R Z7407 u52 52) u116 116),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u108 Z2158 108),Z3307⟩,⟨⟨Z507,(R (R (R Z4784 u8 8) u22 22) u72 72),Z507,Z507⟩,⟨(R u91 Z1421 91),(R (R (R (R Z7843 u47 47) u52 52) u111 111) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2529 121),Z3517⟩,⟨⟨Z711,(R Z5431 u22 22),Z711,Z711⟩,(R u91 Z1598 91),Z2874,Z3784⟩,⟨⟨Z931,(R (R Z6978 u52 52) u116 116),Z931,Z931⟩,Z1831,(R u121 Z3143 121),(R (R Z4038 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,Z7050,Z1003,Z1003⟩,(R u101 Z1901 101),Z3199⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4600,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1245,(R (R Z7534 u47 47) u111 111),Z1245,Z1245⟩,(R u108 Z2263 108),Z3352⟩,⟨⟨Z570,(R (R Z4834 u8 8) u72 72),Z570,Z570⟩,Z1504,Z2592,Z3602⟩,⟨⟨Z778,(R (R Z6727 u52 52) u116 116),Z778,Z778⟩,Z1648,(R u121 Z2939 121),Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4320 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z7166 u47 47) u111 111),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,(R (R Z2033 u8 8) u38 38),Z3267⟩,⟨⟨(R Z348 u72 72),Z4680,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1350,(R (R Z7682 u52 52) u116 116),Z1350,Z1350⟩,(R u110 Z2358 110),Z3390⟩,⟨⟨(R u108 Z606 108),(R (R Z4858 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1541,Z2753,Z3661⟩,⟨⟨Z819,Z6819,Z819,Z819⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2976 121),(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4428,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1144 u85 85),Z7254,(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2117,Z3284⟩,⟨⟨Z472,(R (R Z4751 u8 8) u72 72),Z472,Z472⟩,⟨(R u91 Z1390 91),(R (R Z7763 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u110 (R u108 Z2473 108) 110),Z3472⟩,⟨⟨(R u13 Z673 13),(R (R Z4901 u8 8) u72 72),(R u13 Z673 13),(R u13 Z673 13)⟩,(R u27 Z1570 27),(R Z2805 u102 102),Z3718⟩,⟨⟨(R Z906 u22 22),Z6902,(R Z906 u22 22),(R Z906 u22 22)⟩,Z1786,(R u108 Z3097 108),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4532,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u119 Z1193 119),(R (R Z7439 u47 47) u111 111),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u110 Z2162 110),Z3313⟩,⟨⟨Z511,(R (R Z4792 u8 8) u72 72),Z511,Z511⟩,(R u91 Z1425 91),Z2551,Z3524⟩,⟨⟨(R u110 Z715 110),(R Z5452 u22 22),(R u110 Z715 110),(R u110 Z715 110)⟩,Z1620,(R u119 Z2887 119),Z3791⟩,⟨⟨Z935,Z6993,Z935,Z935⟩,(R u108 Z1849 108),Z3155,(R (R Z4046 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4228,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1016,(R (R Z7113 u47 47) u111 111),Z1016,Z1016⟩,Z1958,(R u110 Z3203 110)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4620,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1251 u72 72),(R (R (R (R Z7557 u47 47) u52 52) u111 111) u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u108 Z2267 108),Z3359⟩,⟨⟨(R Z587 u44 44),(R (R Z4839 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1516,(R u119 Z2632 119),Z3616⟩,⟨⟨Z790,(R (R Z6744 u52 52) u116 116),Z790,Z790⟩,Z1652,(R u57 Z2947 57),Z3862⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4348 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1132,(R (R Z7197 u47 47) u111 111),Z1132,Z1132⟩,Z2054,Z3271⟩,⟨⟨Z406,Z4696,Z406,Z406⟩,⟨(R Z1355 u89 89),(R (R Z7701 u52 52) u116 116),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u110 Z2368 110),Z3432⟩,⟨⟨(R u108 Z611 108),(R (R Z4865 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1548,(R (R Z2777 u22 22) u38 38),Z3668⟩,⟨⟨(R Z828 u72 72),(R (R Z6835 u52 52) u116 116),(R Z828 u72 72),(R Z828 u72 72)⟩,Z1726,(R u121 Z2980 121),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4448,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z7268 u52 52) u116 116),Z1148,Z1148⟩,(R u110 (R u108 Z2144 108) 110),Z3298⟩,⟨⟨Z481,(R (R Z4758 u8 8) u72 72),Z481,Z481⟩,⟨(R u27 Z1397 27),(R (R (R (R Z7787 u47 47) u52 52) u111 111) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u110 Z2477 110),Z3491⟩,⟨⟨(R u13 Z679 13),(R Z5099 u22 22),(R u13 Z679 13),(R u13 Z679 13)⟩,(R u91 Z1584 91),(R u119 Z2841 119),Z3724⟩,⟨⟨Z914,(R (R Z6913 u52 52) u116 116),Z914,Z914⟩,Z1801,(R u57 Z3111 57),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4552,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1206,(R (R Z7449 u52 52) u116 116),Z1206,Z1206⟩,(R (R Z2194 u44 44) u59 59),Z3317⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1429 91),(R Z2563 u52 52),Z3550⟩,⟨⟨Z724,(R Z5470 u22 22),Z724,Z724⟩,Z1627,(R u119 Z2894 119),Z3813⟩,⟨⟨(R u27 Z954 27),Z7006,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z1859 108),Z3180,Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19026 ok19026)
